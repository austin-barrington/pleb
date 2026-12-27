import OwnershipFlow

set_option warningAsError true

/-!
# The worklists in `analyze` reach the fixed point (S1, S3)

`accepted_paths_safe` in `OwnershipFlow.lean` assumes tables meeting
`Fixpoint`. This file models the two worklists of `analyze`
(ownership.pleb:1315-1483) and proves that when both drain, and no processed
node reports an error, their tables meet those conditions.

A worklist that stops with work left reports E203 (ownership.pleb:1394 and
1454), so a drained queue is the only way `analyze` accepts.

`merge` reports a change when it adds a moved place or a loan. It does not
report a new holder entry with no loans (ownership.pleb:1308). No rule ever
creates an empty entry, so `NonEmpty` holds throughout and the flag is exact:
`merge_unchanged`.

`merge` also rejects a live holder with an entry on one side of a join only
(E033, ownership.pleb:1288-1298). So a reached node's holder entries never change
after its first visit, which gives `Fixpoint.holders`. It rejects a live
holder with shared loans on one side and mutable ones on the other (E041),
which gives `Fixpoint.homog`.
-/

namespace PlebOwnership

open Classical

noncomputable section

/-! ## Merging states at a join -/

/-- ownership.pleb:1277 `merge`, without closed channels: moved places are
unioned, and so are the loans of the next node's live holders. -/
def merge (L : Var → Prop) (a b : State) : State :=
  ⟨fun p => a.moved p ∨ b.moved p,
    fun h =>
      if L h then
        match a.loans h, b.loans h with
        | some xs, some ys => some (xs ++ ys.filter (fun l => decide (l ∉ xs)))
        | some xs, none => some xs
        | none, y => y
      else a.loans h⟩

/-- ownership.pleb:1285-1308: the change `merge` reports. -/
def Changed (L : Var → Prop) (a b : State) : Prop :=
  (∃ p, b.moved p ∧ ¬ a.moved p) ∨
    ∃ h, L h ∧ ∃ ys, b.loans h = some ys ∧ ∃ l ∈ ys, ∀ xs, a.loans h = some xs → l ∉ xs

theorem holds_merge_iff {L : Var → Prop} {a b : State} {h : Var} :
    holds (merge L a b) h ↔ holds a h ∨ (L h ∧ holds b h) := by
  by_cases hL : L h
  · cases ha : a.loans h <;> cases hb : b.loans h <;> simp [holds, merge, hL, ha, hb]
  · simp [holds, merge, hL]

/-- Every holder entry has a loan. -/
def NonEmpty (σ : State) : Prop := ∀ h ls, σ.loans h = some ls → ls ≠ []

theorem le_refl (σ : State) : Le σ σ :=
  ⟨fun _ h => h, fun _ ls h => ⟨ls, h, fun _ hl => hl⟩⟩

theorem le_trans {a b c : State} (hab : Le a b) (hbc : Le b c) : Le a c :=
  ⟨fun p h => hbc.moved p (hab.moved p h), fun h => covers_trans (hab.loans h) (hbc.loans h)⟩

theorem merge_left (L : Var → Prop) (a b : State) : Le a (merge L a b) := by
  constructor
  · intro p hp
    exact Or.inl hp
  · intro h xs hxs
    by_cases hL : L h
    · cases hb : b.loans h with
      | none =>
          refine ⟨xs, ?_, fun _ hl => hl⟩
          simp [merge, hL, hxs, hb]
      | some ys =>
          refine ⟨xs ++ ys.filter (fun l => decide (l ∉ xs)), ?_, fun l hl => List.mem_append_left _ hl⟩
          simp [merge, hL, hxs, hb]
    · refine ⟨xs, ?_, fun _ hl => hl⟩
      simp [merge, hL, hxs]

theorem merge_right {L : Var → Prop} (a b : State) (hb : ∀ h, b.loans h ≠ none → L h) :
    Le b (merge L a b) := by
  constructor
  · intro p hp
    exact Or.inr hp
  · intro h ys hys
    have hL : L h := hb h (by simp [hys])
    cases ha : a.loans h with
    | none =>
        refine ⟨ys, ?_, fun _ hl => hl⟩
        simp [merge, hL, ha, hys]
    | some xs =>
        refine ⟨xs ++ ys.filter (fun l => decide (l ∉ xs)), ?_, ?_⟩
        · simp [merge, hL, ha, hys]
        · intro l hl
          by_cases hx : l ∈ xs
          · exact List.mem_append_left _ hx
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hl, by simp [hx]⟩)

theorem merge_unchanged {L : Var → Prop} {a b : State} (hne : NonEmpty b) (hc : ¬ Changed L a b) :
    merge L a b = a := by
  have hmoved : ∀ p, b.moved p → a.moved p := by
    intro p hp
    exact Classical.byContradiction fun hn => hc (Or.inl ⟨p, hp, hn⟩)
  have hloans : ∀ h, L h → ∀ ys, b.loans h = some ys → ∀ l ∈ ys, ∃ xs, a.loans h = some xs ∧ l ∈ xs := by
    intro h hL ys hys l hl
    apply Classical.byContradiction
    intro hn
    apply hc
    refine Or.inr ⟨h, hL, ys, hys, l, hl, ?_⟩
    intro xs hxs hlx
    exact hn ⟨xs, hxs, hlx⟩
  cases a with
  | mk am al =>
      simp only [merge, State.mk.injEq]
      constructor
      · funext p
        apply propext
        exact ⟨fun h => h.elim id (hmoved p), Or.inl⟩
      · funext h
        by_cases hL : L h
        · simp only [hL, ite_true]
          cases hb : b.loans h with
          | none =>
              cases hal : al h <;> simp
          | some ys =>
              obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil ys (hne h ys hb)
              obtain ⟨xs, hxs, -⟩ := hloans h hL ys hb l hl
              simp only at hxs
              rw [hxs]
              simp only [Option.some.injEq]
              have hall : ∀ y ∈ ys, y ∈ xs := by
                intro y hy
                obtain ⟨xs', hxs', hy'⟩ := hloans h hL ys hb y hy
                simp only at hxs'
                rw [hxs] at hxs'
                cases hxs'
                exact hy'
              rw [List.filter_eq_nil_iff.mpr (fun y hy => by simp [hall y hy]), List.append_nil]
        · simp [hL]


/-! ## States the analysis builds -/

/-- Entries only for holders, one mutability per holder, no empty entries. -/
def Good (G : Graph) (σ : State) : Prop :=
  (∀ v, holds σ v → flagged G v) ∧ Homog σ ∧ NonEmpty σ

theorem good_empty (G : Graph) : Good G State.empty :=
  ⟨fun _ h => absurd rfl h, fun _ _ h => by simp [State.empty] at h,
    fun _ _ h => by simp [State.empty] at h⟩

theorem good_retain {G : Graph} {σ : State} (hg : Good G σ) (L : Var → Prop) :
    Good G (retain L σ) := by
  obtain ⟨hf, hu, hne⟩ := hg
  refine ⟨?_, homog_retain hu L, ?_⟩
  · intro v hv
    apply hf v
    intro hnone
    apply hv
    simp [retain, hnone]
  · intro h ls hls
    by_cases hL : L h
    · simp only [retain, hL, ite_true] at hls
      exact hne h ls hls
    · simp [retain, hL] at hls

theorem reset_entry {σ : State} {v h : Var} {ls : List Loan} (hls : (reset σ v).loans h = some ls) :
    h ≠ v ∧ σ.loans h = some ls := by
  by_cases hv : h = v
  · simp [reset, hv] at hls
  · simp only [reset, hv, ite_false] at hls
    exact ⟨hv, hls⟩

theorem replace_entry {σ : State} {holder h : Var} {items ls : List Loan}
    (hls : (replaceLoans σ holder items).loans h = some ls) :
    (h = holder ∧ ls = items.map (strip holder)) ∨
      (∃ xs, σ.loans h = some xs ∧ ls = xs.map (strip holder)) := by
  by_cases hv : h = holder
  · simp only [replaceLoans, hv, ite_true, Option.map_some, Option.some.injEq] at hls
    exact Or.inl ⟨hv, hls.symm⟩
  · simp only [replaceLoans, hv, ite_false] at hls
    cases hr : (reset σ holder).loans h with
    | none => simp [hr] at hls
    | some xs =>
        simp only [hr, Option.map_some, Option.some.injEq] at hls
        exact Or.inr ⟨xs, (reset_entry hr).2, hls.symm⟩

theorem good_replace {G : Graph} {σ : State} (hg : Good G σ) {holder : Var}
    (hflag : flagged G holder) {items : List Loan}
    (hitems : ∀ l ∈ items, ∀ l' ∈ items, l.mutable = l'.mutable)
    (hne : items ≠ []) : Good G (replaceLoans σ holder items) := by
  obtain ⟨hf, hu, hn⟩ := hg
  refine ⟨?_, homog_replace hu hitems, ?_⟩
  · intro v hv
    cases he : (replaceLoans σ holder items).loans v with
    | none => exact absurd he hv
    | some ls =>
        rcases replace_entry he with ⟨rfl, -⟩ | ⟨xs, hxs, -⟩
        · exact hflag
        · exact hf v (by simp [holds, hxs])
  · intro h ls hls
    rcases replace_entry hls with ⟨-, rfl⟩ | ⟨xs, hxs, rfl⟩
    · simpa using hne
    · simpa using hn h xs hxs

theorem good_reset {G : Graph} {σ : State} (hg : Good G σ) (v : Var) :
    Good G (reset σ v) := by
  obtain ⟨hf, hu, hn⟩ := hg
  refine ⟨?_, homog_reset hu v, ?_⟩
  · intro w hw
    cases he : (reset σ v).loans w with
    | none => exact absurd he hw
    | some ls => exact hf w (by simp [holds, (reset_entry he).2])
  · intro h ls hls
    exact hn h ls (reset_entry hls).2

/-- Each operation keeps the analysis's states good. -/
theorem good_post {G : Graph} (n : Nat) {σ : State}
    (hg : Good G σ) : Good G (post n (G.op n) σ) := by
  have hu := hg.2.1
  have hn := hg.2.2
  cases hop : G.op n with
  | nop => exact hg
  | reset v => exact good_reset hg v
  | finish v => exact good_reset hg v
  | use v => exact hg
  | access v p k =>
      cases k with
      | read => exact hg
      | move =>
          simp only [post, accessPost]
          by_cases hh : holds σ v
          · rw [ite_eq_left hh]; exact hg
          · rw [ite_eq_right hh]; exact ⟨hg.1, hg.2.1, hg.2.2⟩
      | write =>
          simp only [post, accessPost]
          by_cases hh : holds σ v
          · rw [ite_eq_left hh]; exact hg
          · rw [ite_eq_right hh]; exact ⟨hg.1, hg.2.1, hg.2.2⟩
  | borrow v p d m =>
      have hflag : flagged G d := ⟨n, Or.inl ⟨v, p, m, hop⟩⟩
      apply good_replace hg hflag
      · exact fun l hl l' hl' => (origins_mutable hl).trans (origins_mutable hl').symm
      · unfold origins
        cases hσ : σ.loans v with
        | none => simp
        | some ps => simpa using hn v ps hσ
  | transfer f t c =>
      have hflag : flagged G t := ⟨n, Or.inr ⟨f, c, hop⟩⟩
      simp only [post]
      cases hσ : σ.loans f with
      | none => exact hg
      | some ls =>
          have hls := hn f ls hσ
          have hitems : ∀ l ∈ transferred σ f c n ls, ∀ l' ∈ transferred σ f c n ls,
              l.mutable = l'.mutable := by
            intro l hl l' hl'
            unfold transferred at hl hl'
            cases c with
            | true =>
                rw [ite_eq_left rfl] at hl hl'
                exact hu f ls hσ l hl l' hl'
            | false =>
                rw [ite_eq_right Bool.false_ne_true] at hl hl'
                exact (origins_mutable hl).trans (origins_mutable hl').symm
          have hne : transferred σ f c n ls ≠ [] := by
            unfold transferred
            cases c with
            | true => simpa using hls
            | false =>
                rw [ite_eq_right Bool.false_ne_true, origins_of_some (t := ⟨f, []⟩) hσ]
                simpa using hls
          have hrep := good_replace hg hflag hitems hne
          dsimp only
          by_cases hcf : c = true ∧ f ≠ t
          · rw [ite_eq_left hcf]
            have hr := good_reset hrep f
            exact ⟨hr.1, hr.2.1, hr.2.2⟩
          · rw [ite_eq_right hcf]
            exact hrep

/-- Where a loan of a merged entry came from. -/
theorem merge_mem {L : Var → Prop} {a b : State} {h : Var} {zs : List Loan}
    (hz : (merge L a b).loans h = some zs) {z : Loan} (hzz : z ∈ zs) :
    (∃ xs, a.loans h = some xs ∧ z ∈ xs) ∨ (L h ∧ ∃ ys, b.loans h = some ys ∧ z ∈ ys) := by
  by_cases hL : L h
  · cases hah : a.loans h with
    | none =>
        simp only [merge, hL, hah, ite_true] at hz
        exact Or.inr ⟨hL, zs, hz, hzz⟩
    | some xs =>
        cases hbh : b.loans h with
        | none =>
            simp only [merge, hL, hah, hbh, ite_true, Option.some.injEq] at hz
            subst hz
            exact Or.inl ⟨xs, rfl, hzz⟩
        | some ys =>
            simp only [merge, hL, hah, hbh, ite_true, Option.some.injEq] at hz
            subst hz
            rcases List.mem_append.mp hzz with hx | hy
            · exact Or.inl ⟨xs, rfl, hx⟩
            · exact Or.inr ⟨hL, ys, rfl, (List.mem_filter.mp hy).1⟩
  · simp only [merge, hL, ite_false] at hz
    exact Or.inl ⟨zs, hz, hzz⟩

/-- ownership.pleb:1299-1305: the mutability check `merge` makes for each live
holder. Each side's entry has one mutability (`Homog`), so comparing the
first loans of the two entries, as `merge` does, decides this. -/
def SameMut (L : Var → Prop) (a b : State) : Prop :=
  ∀ h, L h → ∀ xs ys, a.loans h = some xs → b.loans h = some ys →
    ∀ x ∈ xs, ∀ y ∈ ys, x.mutable = y.mutable

theorem good_merge {G : Graph} {a b : State} (ha : Good G a) (hb : Good G b)
    (L : Var → Prop) (hsm : SameMut L a b) : Good G (merge L a b) := by
  obtain ⟨haf, hau, han⟩ := ha
  obtain ⟨hbf, hbu, hbn⟩ := hb
  have hentry : ∀ h ls, (merge L a b).loans h = some ls →
      (∃ xs, a.loans h = some xs ∧ ∀ l ∈ ls, l ∈ xs ∨ ∃ ys, b.loans h = some ys ∧ l ∈ ys) ∧ ls ≠ [] ∨
      (b.loans h = some ls ∧ a.loans h = none) := by
    intro h ls hls
    by_cases hL : L h
    · cases hah : a.loans h with
      | none =>
          right
          simp only [merge, hL, hah, ite_true] at hls
          exact ⟨hls, rfl⟩
      | some xs =>
          left
          cases hbh : b.loans h with
          | none =>
              simp only [merge, hL, hah, hbh, ite_true, Option.some.injEq] at hls
              subst hls
              exact ⟨⟨xs, rfl, fun l hl => Or.inl hl⟩, han h xs hah⟩
          | some ys =>
              simp only [merge, hL, hah, hbh, ite_true, Option.some.injEq] at hls
              subst hls
              refine ⟨⟨xs, rfl, ?_⟩, ?_⟩
              · intro l hl
                rcases List.mem_append.mp hl with hx | hy
                · exact Or.inl hx
                · exact Or.inr ⟨ys, rfl, (List.mem_filter.mp hy).1⟩
              · intro hnil
                exact han h xs hah (List.append_eq_nil_iff.mp hnil).1
    · left
      simp only [merge, hL, ite_false] at hls
      exact ⟨⟨ls, hls, fun l hl => Or.inl hl⟩, han h ls hls⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    cases he : (merge L a b).loans v with
    | none => exact absurd he hv
    | some ls =>
        rcases hentry v ls he with ⟨⟨xs, hxs, -⟩, -⟩ | ⟨hbs, -⟩
        · exact haf v (by simp [holds, hxs])
        · exact hbf v (by simp [holds, hbs])
  · intro h ls hls l hl l' hl'
    rcases merge_mem hls hl with ⟨xs, hxs, hx⟩ | ⟨hL, ys, hys, hy⟩ <;>
      rcases merge_mem hls hl' with ⟨xs', hxs', hx'⟩ | ⟨hL', ys', hys', hy'⟩
    · rw [hxs] at hxs'; cases hxs'
      exact hau h xs hxs l hx l' hx'
    · exact hsm h hL' xs ys' hxs hys' l hx l' hy'
    · exact (hsm h hL xs' ys hxs' hys l' hx' l hy).symm
    · rw [hys] at hys'; cases hys'
      exact hbu h ys hys l hy l' hy'
  · intro h ls hls
    rcases hentry h ls hls with ⟨-, hne⟩ | ⟨hbs, -⟩
    · exact hne
    · exact hbn h ls hbs


/-! ## The forward worklist (ownership.pleb:1395-1454) -/

/-- Entering states, the nodes reached (`present`), and the queue still to process. -/
structure Config where
  E : Nat → State
  present : Nat → Prop
  queue : List Nat

def update (f : Nat → State) (m : Nat) (v : State) : Nat → State :=
  fun k => if k = m then v else f k

/-- ownership.pleb:1430-1451: hand the processed node's result to successor `m`. -/
def visit (live : Nat → Var → Prop) (out : Nat → State) (c : Config) (m : Nat) : Config :=
  if c.present m then
    ⟨update c.E m (merge (live m) (c.E m) (out m)), c.present,
      if Changed (live m) (c.E m) (out m) then c.queue ++ [m] else c.queue⟩
  else
    ⟨update c.E m (out m), fun k => k = m ∨ c.present k, c.queue ++ [m]⟩

/-- ownership.pleb:1417-1426 and 1447: node `n`'s result as successor `m` sees it. -/
def outOf (G : Graph) (live : Nat → Var → Prop) (E : Nat → State) (n m : Nat) : State :=
  retain (live m) (post n (G.op n) (retain (live n) (E n)))

/-- ownership.pleb:1413-1453: process the head of the queue, which reports no
error, and whose results pass the join check in `merge` at every successor
already reached. `merge` makes the check against the successor's state at the
time, which has the same holder entries as before the fold: a reached
node's entries never change, and a node first reached in the fold has the
entries of this result. The compiler reports a failed join check only once
the pass ends, so that an error the seed reports comes first; either way the
function is rejected, and an accepting run meets this condition. -/
inductive Step (G : Graph) (live : Nat → Var → Prop) : Config → Config → Prop where
  | process {c : Config} {n : Nat} {rest : List Nat} :
      c.queue = n :: rest →
      ¬ err n (G.op n) (retain (live n) (c.E n)) →
      (∀ m ∈ G.succ n, c.present m → ∀ h, live m h →
        (holds (outOf G live c.E n m) h ↔ holds (c.E m) h)) →
      (∀ m ∈ G.succ n, c.present m → SameMut (live m) (c.E m) (outOf G live c.E n m)) →
      Step G live c ((G.succ n).foldl (visit live (outOf G live c.E n)) ⟨c.E, c.present, rest⟩)

inductive Reaches (G : Graph) (live : Nat → Var → Prop) : Config → Config → Prop where
  | refl (c : Config) : Reaches G live c c
  | step {a b c : Config} : Step G live a b → Reaches G live b c → Reaches G live a c

/-- ownership.pleb:1396-1406: empty states, the entry reached and queued. -/
def start : Config := ⟨fun _ => State.empty, fun k => k = 0, [0]⟩

/-- What one fold over successors guarantees. -/
structure FoldFacts (G : Graph) (live : Nat → Var → Prop) (out : Nat → State) (ms : List Nat)
    (c c' : Config) : Prop where
  queue : ∃ pushed, c'.queue = c.queue ++ pushed
  present : ∀ k, c.present k → c'.present k
  grows : ∀ k, c.present k → Le (c.E k) (c'.E k)
  settled : ∀ k, c'.present k → k ∉ c'.queue → c.present k ∧ c'.E k = c.E k
  covers : ∀ m ∈ ms, c'.present m ∧ Le (out m) (c'.E m) ∧ ∀ h, holds (c'.E m) h → holds (out m) h
  good : ∀ k, c'.present k → Good G (c'.E k)
  queued : ∀ k ∈ c'.queue, k ∈ c.queue ∨ c'.present k
  kept : ∀ k, c.present k → ∀ h, holds (c'.E k) h → holds (c.E k) h
  fresh : ∀ k, ¬ c.present k → c'.present k → ∀ h, holds (c'.E k) h ↔ holds (out k) h
  inLive : ∀ k, c'.present k → ∀ h, holds (c'.E k) h → live k h
  origin : ∀ k, c'.present k → ∀ h zs, (c'.E k).loans h = some zs → ∀ z ∈ zs,
    (c.present k ∧ ∃ xs, (c.E k).loans h = some xs ∧ z ∈ xs) ∨
      (k ∈ ms ∧ ∃ ys, (out k).loans h = some ys ∧ z ∈ ys)

theorem visit_facts {G : Graph} {live : Nat → Var → Prop} {out : Nat → State}
    (hlive : ∀ m h, (out m).loans h ≠ none → live m h) (hout : ∀ m, Good G (out m))
    (c : Config) (hgood : ∀ k, c.present k → Good G (c.E k))
    (hscoped : ∀ k, c.present k → ∀ h, holds (c.E k) h → live k h) (m : Nat)
    (hsame : c.present m → ∀ h, live m h → (holds (out m) h ↔ holds (c.E m) h))
    (hsm : c.present m → SameMut (live m) (c.E m) (out m)) :
    FoldFacts G live out [m] c (visit live out c m) := by
  by_cases hp : c.present m
  · have hvisit : visit live out c m =
        ⟨update c.E m (merge (live m) (c.E m) (out m)), c.present,
          if Changed (live m) (c.E m) (out m) then c.queue ++ [m] else c.queue⟩ := by
      unfold visit
      rw [ite_eq_left hp]
    rw [hvisit]
    constructor
    · by_cases hc : Changed (live m) (c.E m) (out m)
      · exact ⟨[m], by simp only [hc, ite_true]⟩
      · exact ⟨[], by simp only [hc, ite_false, List.append_nil]⟩
    · exact fun k hk => hk
    · intro k hk
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true]
        exact merge_left _ _ _
      · simp only [update, hkm, ite_false]
        exact le_refl _
    · intro k hk hq
      refine ⟨hk, ?_⟩
      by_cases hkm : k = m
      · subst hkm
        by_cases hc : Changed (live k) (c.E k) (out k)
        · simp only [hc, ite_true] at hq
          exact absurd (List.mem_append_right _ (List.mem_singleton_self k)) hq
        · simp only [update, ite_true]
          exact merge_unchanged (hout k).2.2 hc
      · simp only [update, hkm, ite_false]
    · intro k hk
      rw [List.mem_singleton.mp hk]
      refine ⟨hp, ?_, ?_⟩
      · simp only [update, ite_true]
        exact merge_right _ _ (hlive m)
      · intro h hh
        simp only [update, ite_true, holds_merge_iff] at hh
        rcases hh with ha | ⟨-, hb⟩
        · exact (hsame hp h (hscoped m hp h ha)).mpr ha
        · exact hb
    · intro k hk
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true]
        exact good_merge (hgood k hk) (hout k) _ (hsm hk)
      · simp only [update, hkm, ite_false]
        exact hgood k hk
    · intro k hk
      by_cases hc : Changed (live m) (c.E m) (out m)
      · simp only [hc, ite_true] at hk
        rcases List.mem_append.mp hk with h | h
        · exact Or.inl h
        · rw [List.mem_singleton.mp h]
          exact Or.inr hp
      · simp only [hc, ite_false] at hk
        exact Or.inl hk
    · intro k _ h hh
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true, holds_merge_iff] at hh
        rcases hh with ha | ⟨hL, hb⟩
        · exact ha
        · exact (hsame hp h hL).mp hb
      · simpa only [update, hkm, ite_false] using hh
    · intro k hk hk'
      exact absurd hk' hk
    · intro k hk h hh
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true, holds_merge_iff] at hh
        rcases hh with ha | ⟨hL, -⟩
        · exact hscoped k hk h ha
        · exact hL
      · simp only [update, hkm, ite_false] at hh
        exact hscoped k hk h hh
    · intro k hk h zs hz z hzz
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true] at hz
        rcases merge_mem hz hzz with ⟨xs, hxs, hx⟩ | ⟨-, ys, hys, hy⟩
        · exact Or.inl ⟨hk, xs, hxs, hx⟩
        · exact Or.inr ⟨List.mem_singleton_self k, ys, hys, hy⟩
      · simp only [update, hkm, ite_false] at hz
        exact Or.inl ⟨hk, zs, hz, hzz⟩
  · have hvisit : visit live out c m =
        ⟨update c.E m (out m), fun k => k = m ∨ c.present k, c.queue ++ [m]⟩ := by
      unfold visit
      rw [ite_eq_right hp]
    rw [hvisit]
    constructor
    · exact ⟨[m], rfl⟩
    · exact fun k hk => Or.inr hk
    · intro k hk
      have hkm : k ≠ m := fun h => hp (h ▸ hk)
      simp only [update, hkm, ite_false]
      exact le_refl _
    · intro k hk hq
      have hkm : k ≠ m := by
        rintro rfl
        exact hq (List.mem_append_right _ (List.mem_singleton_self k))
      refine ⟨hk.resolve_left hkm, ?_⟩
      simp only [update, hkm, ite_false]
    · intro k hk
      rw [List.mem_singleton.mp hk]
      refine ⟨Or.inl rfl, ?_, ?_⟩
      · simp only [update, ite_true]
        exact le_refl _
      · intro h hh
        simpa only [update, ite_true] using hh
    · intro k hk
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true]
        exact hout k
      · simp only [update, hkm, ite_false]
        exact hgood k (hk.resolve_left hkm)
    · intro k hk
      rcases List.mem_append.mp hk with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (List.mem_singleton.mp h))
    · intro k hk h hh
      have hkm : k ≠ m := fun e => hp (e ▸ hk)
      simpa only [update, hkm, ite_false] using hh
    · intro k hk hk' h
      have hkm : k = m := hk'.resolve_right hk
      subst hkm
      simp only [update, ite_true]
    · intro k hk h hh
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true] at hh
        exact hlive k h hh
      · simp only [update, hkm, ite_false] at hh
        exact hscoped k (hk.resolve_left hkm) h hh
    · intro k hk h zs hz z hzz
      by_cases hkm : k = m
      · subst hkm
        simp only [update, ite_true] at hz
        exact Or.inr ⟨List.mem_singleton_self k, zs, hz, hzz⟩
      · simp only [update, hkm, ite_false] at hz
        exact Or.inl ⟨hk.resolve_left hkm, zs, hz, hzz⟩

theorem fold_facts {G : Graph} {live : Nat → Var → Prop} {out : Nat → State}
    (hlive : ∀ m h, (out m).loans h ≠ none → live m h) (hout : ∀ m, Good G (out m)) :
    ∀ (ms : List Nat) (c : Config), (∀ k, c.present k → Good G (c.E k)) →
      (∀ k, c.present k → ∀ h, holds (c.E k) h → live k h) →
      (∀ m ∈ ms, c.present m → ∀ h, live m h → (holds (out m) h ↔ holds (c.E m) h)) →
      (∀ m ∈ ms, c.present m → SameMut (live m) (c.E m) (out m)) →
      FoldFacts G live out ms c (ms.foldl (visit live out) c) := by
  intro ms
  induction ms with
  | nil =>
      intro c hgood hscoped _ _
      exact ⟨⟨[], by simp⟩, fun _ h => h, fun k _ => le_refl _, fun k hk _ => ⟨hk, rfl⟩,
        fun _ h => absurd h (List.not_mem_nil), hgood, fun k hk => Or.inl hk,
        fun _ _ _ h => h, fun _ hk hk' => absurd hk' hk, hscoped,
        fun k hk h zs hz z hzz => Or.inl ⟨hk, zs, hz, hzz⟩⟩
  | cons m ms ih =>
      intro c hgood hscoped hsame hsm
      have h1 := visit_facts hlive hout c hgood hscoped m (hsame m List.mem_cons_self)
        (hsm m List.mem_cons_self)
      have hsame' : ∀ m' ∈ ms, (visit live out c m).present m' → ∀ h, live m' h →
          (holds (out m') h ↔ holds ((visit live out c m).E m') h) := by
        intro m' hm' hp1 h hL
        by_cases hp0 : c.present m'
        · rw [hsame m' (List.mem_cons_of_mem m hm') hp0 h hL]
          exact ⟨holds_mono (h1.grows m' hp0), h1.kept m' hp0 h⟩
        · exact (h1.fresh m' hp0 hp1 h).symm
      have hsm' : ∀ m' ∈ ms, (visit live out c m).present m' →
          SameMut (live m') ((visit live out c m).E m') (out m') := by
        intro m' hm' hp1 h hL xs ys hxs hys x hx y hy
        rcases h1.origin m' hp1 h xs hxs x hx with ⟨hp0, xs0, hxs0, hx0⟩ | ⟨-, ys0, hys0, hy0⟩
        · exact hsm m' (List.mem_cons_of_mem m hm') hp0 h hL xs0 ys hxs0 hys x hx0 y hy
        · rw [hys0] at hys
          have hyy : ys0 = ys := Option.some.inj hys
          subst hyy
          exact (hout m').2.1 h ys0 hys0 x hy0 y hy
      have h2 := ih (visit live out c m) h1.good h1.inLive hsame' hsm'
      simp only [List.foldl_cons]
      obtain ⟨p1, hq1⟩ := h1.queue
      obtain ⟨p2, hq2⟩ := h2.queue
      constructor
      · exact ⟨p1 ++ p2, by rw [hq2, hq1, List.append_assoc]⟩
      · exact fun k hk => h2.present k (h1.present k hk)
      · exact fun k hk => le_trans (h1.grows k hk) (h2.grows k (h1.present k hk))
      · intro k hk hq
        obtain ⟨hk1, he1⟩ := h2.settled k hk hq
        have hq' : k ∉ (visit live out c m).queue := by
          intro hmem
          apply hq
          rw [hq2]
          exact List.mem_append_left _ hmem
        obtain ⟨hk0, he0⟩ := h1.settled k hk1 hq'
        exact ⟨hk0, he1.trans he0⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · obtain ⟨hp1, hle1, hh1⟩ := h1.covers k (List.mem_singleton_self k)
          exact ⟨h2.present k hp1, le_trans hle1 (h2.grows k hp1), fun h hh => hh1 h (h2.kept k hp1 h hh)⟩
        · exact h2.covers k hk'
      · exact h2.good
      · intro k hk
        rcases h2.queued k hk with h | h
        · rcases h1.queued k h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (h2.present k h')
        · exact Or.inr h
      · intro k hk h hh
        exact h1.kept k hk h (h2.kept k (h1.present k hk) h hh)
      · intro k hk hk2 h
        by_cases hp1 : (visit live out c m).present k
        · rw [← h1.fresh k hk hp1 h]
          exact ⟨h2.kept k hp1 h, holds_mono (h2.grows k hp1)⟩
        · exact h2.fresh k hp1 hk2 h
      · exact h2.inLive
      · intro k hk2 h zs hz z hzz
        rcases h2.origin k hk2 h zs hz z hzz with ⟨hp1, xs, hxs, hx⟩ | ⟨hk, ys, hys, hy⟩
        · rcases h1.origin k hp1 h xs hxs z hx with ⟨hp0, xs0, hxs0, hx0⟩ | ⟨hk1, ys, hys, hy⟩
          · exact Or.inl ⟨hp0, xs0, hxs0, hx0⟩
          · exact Or.inr ⟨by rw [List.mem_singleton.mp hk1]; exact List.mem_cons_self, ys, hys, hy⟩
        · exact Or.inr ⟨List.mem_cons_of_mem m hk, ys, hys, hy⟩


/-- The forward worklist's invariant: every reached node off the queue was
processed with its current state, passed its checks, and its successors'
states cover its result. -/
structure Inv (G : Graph) (live : Nat → Var → Prop) (c : Config) : Prop where
  entry : c.present 0
  queued : ∀ k ∈ c.queue, c.present k
  good : ∀ k, c.present k → Good G (c.E k)
  inLive : ∀ k, c.present k → ∀ h, holds (c.E k) h → live k h
  entry_free : ∀ h, ¬ holds (c.E 0) h
  settled : ∀ n, c.present n → n ∉ c.queue →
    ¬ err n (G.op n) (retain (live n) (c.E n)) ∧
      ∀ m ∈ G.succ n, c.present m ∧ Le (outOf G live c.E n m) (c.E m) ∧
        ∀ h, holds (c.E m) h → holds (outOf G live c.E n m) h

theorem inv_start (G : Graph) (live : Nat → Var → Prop) : Inv G live start := by
  constructor
  · rfl
  · intro k hk
    exact List.mem_singleton.mp hk
  · intro k _
    exact good_empty G
  · intro k _ h hh
    simp [holds, start, State.empty] at hh
  · intro h hh
    simp [holds, start, State.empty] at hh
  · intro n hn hq
    exact absurd (List.mem_singleton.mpr hn) hq

theorem outOf_congr {G : Graph} {live : Nat → Var → Prop} {E E' : Nat → State} {n : Nat}
    (h : E' n = E n) (m : Nat) : outOf G live E' n m = outOf G live E n m := by
  simp only [outOf, h]

theorem inv_step {G : Graph} {live : Nat → Var → Prop} 
    {c c' : Config} (hinv : Inv G live c) (hstep : Step G live c c') : Inv G live c' := by
  cases hstep with
  | @process n rest hq hok hcheck hmut =>
      have hn : c.present n := hinv.queued n (by rw [hq]; exact List.mem_cons_self)
      have hlive : ∀ m h, (outOf G live c.E n m).loans h ≠ none → live m h := by
        intro m h hh
        apply Classical.byContradiction
        intro hL
        apply hh
        simp [outOf, retain, hL]
      have hout : ∀ m, Good G (outOf G live c.E n m) := fun m =>
        good_retain (good_post n (good_retain (hinv.good n hn) _)) _
      have hf := fold_facts (live := live) hlive hout (G.succ n) ⟨c.E, c.present, rest⟩ hinv.good
        hinv.inLive hcheck hmut
      obtain ⟨pushed, hq'⟩ := hf.queue
      constructor
      · exact hf.present 0 hinv.entry
      · intro k hk
        rcases hf.queued k hk with h | h
        · exact hf.present k (hinv.queued k (by rw [hq]; exact List.mem_cons_of_mem n h))
        · exact h
      · exact hf.good
      · exact hf.inLive
      · intro h hh
        exact hinv.entry_free h (hf.kept 0 hinv.entry h hh)
      · intro k hk hkq
        obtain ⟨hk0, hE⟩ := hf.settled k hk hkq
        have hkrest : k ∉ rest := by
          intro h
          apply hkq
          rw [hq']
          exact List.mem_append_left _ h
        by_cases hkn : k = n
        · subst hkn
          refine ⟨by rw [hE]; exact hok, ?_⟩
          intro m hm
          obtain ⟨hpm, hle, hhold⟩ := hf.covers m hm
          exact ⟨hpm, by rw [outOf_congr hE]; exact hle, by rw [outOf_congr hE]; exact hhold⟩
        · have hkold : k ∉ c.queue := by
            rw [hq]
            intro h
            rcases List.mem_cons.mp h with h | h
            · exact hkn h
            · exact hkrest h
          obtain ⟨hok', hedges⟩ := hinv.settled k hk0 hkold
          refine ⟨by rw [hE]; exact hok', ?_⟩
          intro m hm
          obtain ⟨hpm, hle, hhold⟩ := hedges m hm
          refine ⟨hf.present m hpm, ?_, ?_⟩
          · rw [outOf_congr hE]
            exact le_trans hle (hf.grows m hpm)
          · intro h hh
            rw [outOf_congr hE]
            exact hhold h (hf.kept m hpm h hh)

theorem inv_reaches {G : Graph} {live : Nat → Var → Prop} 
    {a b : Config} (hr : Reaches G live a b) (hinv : Inv G live a) : Inv G live b := by
  induction hr with
  | refl => exact hinv
  | step hs _ ih => exact ih (inv_step hinv hs)

/-! ## The liveness worklist (ownership.pleb:1342-1391) -/

/-- ownership.pleb:1355-1379: a node's live holders from its successors'. -/
def liveStep (G : Graph) (n : Nat) (L : Nat → Var → Prop) : Var → Prop :=
  fun v => gen G (G.op n) v ∨ (¬ kill (G.op n) v ∧ ∃ m ∈ G.succ n, L m v)

structure LiveConfig where
  L : Nat → Var → Prop
  queue : List Nat

def updateL (L : Nat → Var → Prop) (n : Nat) (v : Var → Prop) : Nat → Var → Prop :=
  fun k => if k = n then v else L k

/-- ownership.pleb:1351-1391: process the head of the queue; on a change,
queue its predecessors. -/
inductive LStep (G : Graph) (preds : Nat → List Nat) : LiveConfig → LiveConfig → Prop where
  | same {c : LiveConfig} {n : Nat} {rest : List Nat} :
      c.queue = n :: rest → liveStep G n c.L = c.L n → LStep G preds c ⟨c.L, rest⟩
  | grow {c : LiveConfig} {n : Nat} {rest : List Nat} :
      c.queue = n :: rest → liveStep G n c.L ≠ c.L n →
      LStep G preds c ⟨updateL c.L n (liveStep G n c.L), rest ++ preds n⟩

inductive LReaches (G : Graph) (preds : Nat → List Nat) : LiveConfig → LiveConfig → Prop where
  | refl (c : LiveConfig) : LReaches G preds c c
  | step {a b c : LiveConfig} : LStep G preds a b → LReaches G preds b c → LReaches G preds a c

/-- ownership.pleb:1343-1350: nothing live, every node queued. -/
def liveStart (count : Nat) : LiveConfig := ⟨fun _ _ => False, List.range count⟩

theorem liveStep_congr {G : Graph} {n : Nat} {L L' : Nat → Var → Prop}
    (h : ∀ m ∈ G.succ n, L' m = L m) : liveStep G n L' = liveStep G n L := by
  funext v
  apply propext
  simp only [liveStep]
  constructor
  · rintro (hg | ⟨hk, m, hm, hv⟩)
    · exact Or.inl hg
    · exact Or.inr ⟨hk, m, hm, by rw [← h m hm]; exact hv⟩
  · rintro (hg | ⟨hk, m, hm, hv⟩)
    · exact Or.inl hg
    · exact Or.inr ⟨hk, m, hm, by rw [h m hm]; exact hv⟩

/-- Off the queue, every node satisfies its liveness equation. -/
def LInv (G : Graph) (c : LiveConfig) : Prop :=
  ∀ n, n ∉ c.queue → c.L n = liveStep G n c.L

theorem linv_step {G : Graph} {preds : Nat → List Nat}
    (hpreds : ∀ k n, n ∈ G.succ k → k ∈ preds n) {c c' : LiveConfig}
    (hinv : LInv G c) (hstep : LStep G preds c c') : LInv G c' := by
  cases hstep with
  | @same n rest hq heq =>
      intro k hk
      by_cases hkn : k = n
      · subst hkn
        exact heq.symm
      · apply hinv k
        rw [hq]
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact hkn h
        · exact hk h
  | @grow n rest hq _ =>
      intro k hk
      have hrest : k ∉ rest := fun h => hk (List.mem_append_left _ h)
      have hpred : k ∉ preds n := fun h => hk (List.mem_append_right _ h)
      have hsucc : ∀ m ∈ G.succ k, updateL c.L n (liveStep G n c.L) m = c.L m := by
        intro m hm
        have hmn : m ≠ n := by
          rintro rfl
          exact hpred (hpreds k m hm)
        simp only [updateL, hmn, ite_false]
      simp only
      rw [liveStep_congr hsucc]
      by_cases hkn : k = n
      · subst hkn
        simp only [updateL, ite_true]
      · simp only [updateL, hkn, ite_false]
        apply hinv k
        rw [hq]
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact hkn h
        · exact hrest h

theorem linv_start {G : Graph} {count : Nat}
    (houtside : ∀ n, count ≤ n → G.op n = .nop ∧ G.succ n = []) : LInv G (liveStart count) := by
  intro n hn
  have hcount : count ≤ n := by
    apply Nat.le_of_not_lt
    intro hlt
    exact hn (List.mem_range.mpr hlt)
  obtain ⟨hop, hsucc⟩ := houtside n hcount
  funext v
  apply propext
  simp only [liveStart, liveStep, hop, hsucc]
  constructor
  · intro h
    exact h.elim
  · rintro (hg | ⟨-, m, hm, -⟩)
    · exact hg
    · exact absurd hm (List.not_mem_nil)

theorem linv_reaches {G : Graph} {preds : Nat → List Nat}
    (hpreds : ∀ k n, n ∈ G.succ k → k ∈ preds n) {a b : LiveConfig}
    (hr : LReaches G preds a b) (hinv : LInv G a) : LInv G b := by
  induction hr with
  | refl => exact hinv
  | step hs _ ih => exact ih (linv_step hpreds hinv hs)

/-! ## `analyze` accepts only safe functions -/

/-- **S1 for `analyze`.** Suppose the liveness worklist drains to `lc` and the
forward worklist, using that liveness, drains to `c` with no node reporting
an error. Then along every path from the entry, every operation passes its
checks against that path's exact state. -/
theorem analyze_sound {G : Graph} {count : Nat} {preds : Nat → List Nat}
    (hpreds : ∀ k n, n ∈ G.succ k → k ∈ preds n)
    (houtside : ∀ n, count ≤ n → G.op n = .nop ∧ G.succ n = [])
    {lc : LiveConfig} (hlive : LReaches G preds (liveStart count) lc) (hldone : lc.queue = [])
    {c : Config} (hfwd : Reaches G lc.L start c) (hdone : c.queue = [])
    (P : List Nat) (hpath : IsPath G (0 :: P)) :
    Safe G (0 :: P) State.empty := by
  have hl := linv_reaches hpreds hlive (linv_start houtside)
  have hi := inv_reaches hfwd (inv_start G lc.L)
  have hsettled : ∀ n, c.present n → ¬ err n (G.op n) (retain (lc.L n) (c.E n)) ∧
      ∀ m ∈ G.succ n, c.present m ∧ Le (outOf G lc.L c.E n m) (c.E m) ∧
        ∀ h, holds (c.E m) h → holds (outOf G lc.L c.E n m) h := fun n hn =>
    hi.settled n hn (by rw [hdone]; exact List.not_mem_nil)
  have fp : Fixpoint G lc.L c.E c.present := {
    live_fix := by
      intro n v hv
      have heq := hl n (by rw [hldone]; exact List.not_mem_nil)
      rw [heq]
      exact hv
    entry := hi.entry
    accepted := fun n hn => (hsettled n hn).1
    forward := fun n hn m hm => ⟨((hsettled n hn).2 m hm).1, ((hsettled n hn).2 m hm).2.1⟩
    holders := fun n hn m hm => ((hsettled n hn).2 m hm).2.2
    entry_free := hi.entry_free
    flagged := fun n v hn => (hi.good n hn).1 v
    homog := fun n hn => (hi.good n hn).2.1 }
  exact accepted_paths_safe fp P hpath

end

end PlebOwnership

#print axioms PlebOwnership.analyze_sound
