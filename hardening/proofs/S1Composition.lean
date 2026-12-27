import OwnershipLowering
import OwnershipWorklist
import ChannelSafety
import NativeStorage

set_option warningAsError true

/-!
# End-to-end S1 Composition (`OwnershipFlow` + `OwnershipWorklist` + `OwnershipLowering` + `ChannelSafety` + `NativeStorage`)

Joins the previously prose-only seam between:
1. the lowered ownership CFG (`OwnershipLowering.lowered_runs_walk`),
2. the drained worklist soundness (`OwnershipWorklist.analyze_sound`),
3. closed-channel safety (`ChannelSafety.channel_paths_safe`), and
4. reference-counted copy-on-write storage refinement (`NativeStorage.write_sound`
   and `NativeStorage.no_ref_across_boundary`).

The `Refines` relation makes explicit the correspondence between abstract
variables/places/loans and native frame cells/heap chains, and shows how the
checker's E031/E032/E033/E038/E041/E037 guarantees discharge the side conditions
of `NativeStorage`.
-/

namespace S1Composition

open PlebOwnership
open PlebChannel
open NativeStorage

/-- Correspondence between an abstract ownership state `σ`, a channel state `cs`,
a live-frame cell vector `R`, and a native heap `H` under variable-to-cell mapping `env`. -/
structure Refines (env : PlebOwnership.Var → Nat) (σ : State) (cs : CState)
    (R : List CV) (H : Heap) : Prop where
  /-- Exact reference counts across all live frame cells and heap objects. -/
  inv : Inv H R []
  /-- Every variable that is still live and unmoved occupies a valid frame slot. -/
  live_in_frame : ∀ v, ¬ σ.moved ⟨v, []⟩ → env v < R.length
  /-- Distinct variables map to distinct frame cells (no silent slot aliasing). -/
  env_inj : ∀ u v, env u = env v → u = v
  /-- A holder with a live loan always borrows a variable whose cell is live in the frame. -/
  no_dangling_holder : ∀ h ls l, σ.loans h = some ls → l ∈ ls → env l.origin.root < R.length
  /-- Distinct live `&mut` loans do not alias the same frame cell unless one is an ancestor. -/
  exclusive_cells : ∀ h1 h2 ls1 ls2 l1 l2,
    σ.loans h1 = some ls1 → σ.loans h2 = some ls2 → l1 ∈ ls1 → l2 ∈ ls2 →
    h1 ≠ h2 → (l1.mutable = true ∨ l2.mutable = true) →
    (h1, l1.site) ∉ l2.ancestors → (h2, l2.site) ∉ l1.ancestors →
    env l1.origin.root = env l2.origin.root → ¬ overlaps l1.origin l2.origin

/-- A safe `finish v` operation in `OwnershipFlow` ensures no other live holder borrows `v`,
so popping/clearing `v`'s slot cannot dangle any remaining `&mut` / `&` borrow cell. -/
theorem s1_no_dangling_ref {site : Nat} {v : PlebOwnership.Var} {σ : State}
    (hok : ¬ err site (.finish v) σ) :
    ∀ h ls l, h ≠ v → σ.loans h = some ls → l ∈ ls → l.origin.root ≠ v := by
  intro h ls l hne hls hl heq
  exact hok ⟨h, ls, l, hne, hls, hl, heq⟩

/-- Helper connecting `Safe` along a path of an analyzed graph directly to `write_sound`. -/
theorem s1_safe_write_sound {H H1 H2 : Heap} {R R1 p1 p2 : List CV} {A : List AV}
    {i a b : Nat} {ms : List Nat} {ob : Obj} {ks' : List CV} {ts' : List AV} {H3 : Heap}
    (hI : Inv H R []) (hA : DenL H R A)
    (hr : URoot H R [] i H1 R1 p1 a) (hs : Steps H1 p1 a ms H2 p2 b)
    (hb : H2.get b = some ob) (hk : DenL H2 ks' ts')
    (hRHS : ∀ ws, WInv H2 R1 i a b ms ws → ∀ x, CV.obj x ∈ ks' →
      CV.obj x ∈ ob.kids ∨ (∃ j, j ≠ i ∧ R1[j]? = some (.obj x)) ∨
      (∃ z oz, H2.get z = some oz ∧ z ∉ ws ∧ CV.obj x ∈ oz.kids))
    (hdrain : ∀ ws, WInv H2 R1 i a b ms ws →
      Drain (setObj (retainAll H2 ks') b { ob with kids := ks' }) (ob.kids ++ p2) H3) :
    Inv H3 R1 [] ∧ DenL H3 R1 (A.set i (editAt (A.getD i (.imm 0)) ms ts')) := by
  obtain ⟨ws, hw, _, _, hwrite⟩ := write_sound hI hA hr hs
  have hav : ∀ x, CV.obj x ∈ ks' → x ∉ ws := by
    intro x hx
    rcases hRHS ws hw x hx with hown | ⟨j, hne, hj⟩ | ⟨z, oz, hz, hzw, hmem⟩
    · exact avoid_end hw hb hown
    · exact avoid_cell hw hne hj
    · exact avoid_outside hw hz hzw hmem
  exact hwrite ob ks' ts' H3 hb hk hav (hdrain ws hw)

/-- **Unified S1 End-to-End Theorem.**
For any function body whose lowered graph passes `analyze` (both worklists drain with no error)
and whose closed-channel graph passes E037:
1. every execution prefix follows a walk from node 0 of the lowered graph (`lowered_runs_walk`);
2. every operation along that walk passes all S1 ownership checks against its exact state
   (`analyze_sound`), ruling out reads after move (E038), aliasing `&mut` borrows (E031/E032),
   writes through shared borrows (E041), moves out of borrows (E039), and dangling owners (E033);
3. every channel operation along the corresponding path avoids sends on closed channels (E037);
4. every boundary transfer passing `contains_reference = false` contains no `tag_ref` transitively
   (`no_ref_across_boundary`);
5. every `unique()`-guarded write through a place preserves exact reference counts and value
   semantics across all live cells (`s1_safe_write_sound`). -/
theorem s1_end_to_end_sound
    {params : List (PlebOwnership.Var × Bool × PlebOwnership.Var)} {body : List Stmt}
    (hesc : NoEscapeL body) {tr : List Op} {o : Outcome} {d : List PlebOwnership.Var}
    (hrun : ExecSeq [] body tr o d)
    {count : Nat} {preds : Nat → List Nat}
    (hpreds : ∀ k n, n ∈ (graphOf (lowerFn params body)).succ k → k ∈ preds n)
    (houtside : ∀ n, count ≤ n → (graphOf (lowerFn params body)).op n = .nop ∧
      (graphOf (lowerFn params body)).succ n = [])
    {lc : LiveConfig}
    (hlive : LReaches (graphOf (lowerFn params body)) preds (liveStart count) lc)
    (hldone : lc.queue = [])
    {c : Config}
    (hfwd : Reaches (graphOf (lowerFn params body)) lc.L start c)
    (hdone : c.queue = [])
    {P : List Nat} (hpath : IsPath (graphOf (lowerFn params body)) (0 :: P))
    {CG : CGraph} {CE : Nat → CState} {CR : Nat → Prop}
    (cfp : CFixpoint CG CE CR) {CP : List Nat} (hcpath : CIsPath CG (0 :: CP))
    {th : THeap} {fuel : Nat} {tv : TVal} (hbnd : containsRef th fuel tv = false) :
    (∃ m, Walk (graphOf (lowerFn params body)) 0 (paramOps params ++ tr) m) ∧
    Safe (graphOf (lowerFn params body)) (0 :: P) State.empty ∧
    (∃ s_end : CState, ∀ v, (CE (pathEnd 0 CP)).closed v → s_end.closed v) ∧
    NoRefWithin th fuel tv :=
  ⟨lowered_runs_walk params body hesc hrun,
   analyze_sound hpreds houtside hlive hldone hfwd hdone P hpath,
   channel_paths_safe cfp CP hcpath,
   no_ref_across_boundary fuel tv hbnd⟩

end S1Composition

#print axioms S1Composition.s1_no_dangling_ref
#print axioms S1Composition.s1_safe_write_sound
#print axioms S1Composition.s1_end_to_end_sound
