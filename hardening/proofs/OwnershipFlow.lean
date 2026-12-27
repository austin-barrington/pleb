import PlaceOverlap

set_option warningAsError true

/-!
# The ownership checker's dataflow (S1)

This models the analysis half of `compiler/ownership.pleb`: the operations it
lowers a function body to, the forward state of moved places and live loans,
and the liveness of reference holders. Each definition cites the lines it
follows as `ownership.pleb:N`.

An operation *fails* exactly when the checker reports an error for it. The
failure conditions are the S1 events:
- reading or borrowing a moved place (E038, E030);
- a mutable access or `&mut` borrow through a shared reference (E041);
- a new access or loan overlapping a live loan, one of them mutable (E031, E032);
- moving a field out of a borrow (E039);
- an owner ending while a live holder still borrows it (E033).

`Safe` runs those checks along one path through the operation graph, with the
exact state of that path: no joins, and a holder counts as live only if the
path itself uses it again. `accepted_paths_safe` proves that a table meeting
the analysis's fixed-point conditions makes every path from the entry safe.

Whether a holder has a loan entry decides how an access through it is
checked. Joins union the entries, so `merge` rejects a live holder that has
an entry on one side only (E033, ownership.pleb:1288-1298). With that check, the
analysis's state and each path's state agree on which live holders have
entries, and no assumption about lowering is needed for it.

Deriving loans through a holder uses whether any of its loans is mutable.
Every operation gives a holder loans of one mutability, and `merge` rejects
a join that would mix them (E041), so the analysis's state has one
mutability per holder (`Homog`). The path's loans are among the analysis's,
so both see the same answer.

Out of scope here, and recorded in `R10_SOUNDNESS.md`:
- closed channels (E037), which are not part of S1;
- that the worklist in `analyze` produces such a table, which
  `OwnershipWorklist.lean` proves;
- that lowering produces the operation graph of the program, in evaluation
  order.
-/

namespace PlebOwnership

open PlebPlace
open Classical

noncomputable section

abbrev Var := Nat
abbrev Selectors := List AbstractSelector

/-- ownership.pleb:23. A variable and its projections; `[]` is `anyIndex`. -/
structure Place where
  root : Var
  path : Selectors
  deriving DecidableEq

/-- ownership.pleb:130 `overlaps`. -/
def overlaps (a b : Place) : Prop := a.root = b.root ∧ comparePath a.path b.path = true

/-- ownership.pleb:143 `contains`: `a` names a field prefix of `b`, with no index. -/
def coversPath : Selectors → Selectors → Prop
  | [], _ => True
  | _ :: _, [] => False
  | x :: xs, y :: ys => x = y ∧ x ≠ .anyIndex ∧ coversPath xs ys

def contains (a b : Place) : Prop := a.root = b.root ∧ coversPath a.path b.path

/-- ownership.pleb:25. Origin place, mutable, site, and ancestors (holder, site). -/
structure Loan where
  origin : Place
  mutable : Bool
  site : Nat
  ancestors : List (Var × Nat)
  deriving DecidableEq

/-- ownership.pleb:29, without closed channels. `loans h = none` is a holder
with no entry; `has_loans` (ownership.pleb:283) tests for an entry. -/
structure State where
  moved : Place → Prop
  loans : Var → Option (List Loan)

def State.empty : State := ⟨fun _ => False, fun _ => none⟩

/-- ownership.pleb:33. -/
inductive Access
  | read
  | move
  | write
  deriving DecidableEq

/-- ownership.pleb:15. `nop` also stands for `send`, `close` and `assume-open`,
which change only closed channels (ownership.pleb:1195). -/
inductive Op
  | nop
  | reset (v : Var)
  | finish (v : Var)
  | use (v : Var)
  | access (v : Var) (path : Selectors) (kind : Access)
  | borrow (v : Var) (path : Selectors) (dest : Var) (mutable : Bool)
  | transfer (src dest : Var) (consume : Bool)

def holds (σ : State) (v : Var) : Prop := σ.loans v ≠ none

/-- ownership.pleb:1058 `check_moved` fails. -/
def movedHit (σ : State) (t : Place) : Prop := ∃ m, σ.moved m ∧ overlaps m t

/-- ownership.pleb:1069 `conflicts` fails. -/
def conflictHit (σ : State) (c : Loan) (ignore : Option Var) : Prop :=
  ∃ h ls l, σ.loans h = some ls ∧ ignore ≠ some h ∧ l ∈ ls ∧ (h, l.site) ∉ c.ancestors ∧
    overlaps c.origin l.origin ∧ (c.mutable = true ∨ l.mutable = true)

/-- ownership.pleb:1101-1105: a path longer than 16 selectors keeps its first
16. The result is always a prefix of the path, so the loan's place contains
the place the reference reaches, however many projections follow. -/
def capPath (p : Selectors) : Selectors := if p.length > 16 then p.take 16 else p

theorem capPath_prefix (p : Selectors) : capPath p <+: p := by
  unfold capPath
  split
  · exact List.take_prefix 16 p
  · exact List.prefix_refl p

/-- ownership.pleb:227 `insert_pair`, as a set. -/
def insertPair (x : Var × Nat) (xs : List (Var × Nat)) : List (Var × Nat) :=
  if x ∈ xs then xs else x :: xs

/-- ownership.pleb:1096-1107: the loan derived from a parent loan. -/
def derive (target : Place) (mutable : Bool) (site : Nat) (parent : Loan) : Loan :=
  { origin := ⟨parent.origin.root, capPath (parent.origin.path ++ target.path)⟩
    mutable := mutable
    site := site
    ancestors := insertPair (target.root, parent.site) parent.ancestors }

/-- A loan's origin `o` names the place `r` a reference reaches: the same
place, or a capped prefix of it. -/
def Names (o r : Place) : Prop :=
  o.root = r.root ∧ (o.path = r.path ∨ (o.path.length = 16 ∧ o.path <+: r.path))

theorem comparePath_prefix : ∀ {p q : Selectors} (r : Selectors), p <+: q →
    comparePath q r = true → comparePath p r = true
  | [], _, r, _, _ => by cases r <;> rfl
  | a :: as, q, r, hp, hq => by
      obtain ⟨t, rfl⟩ := hp
      cases r with
      | nil => rfl
      | cons b bs =>
          simp only [List.cons_append, comparePath, Bool.and_eq_true] at hq ⊢
          exact ⟨hq.1, comparePath_prefix bs (List.prefix_append as t) hq.2⟩

theorem names_refl (r : Place) : Names r r := ⟨rfl, Or.inl rfl⟩

/-- A borrow that overlaps the real place overlaps the loan's origin, so a
conflict with the real place is a conflict the checker sees. -/
theorem names_overlaps {o r x : Place} (h : Names o r) (hx : overlaps r x) : overlaps o x := by
  obtain ⟨hroot, hpath⟩ := h
  refine ⟨hroot.trans hx.1, ?_⟩
  rcases hpath with heq | ⟨-, hpre⟩
  · rw [heq]; exact hx.2
  · exact comparePath_prefix x.path hpre hx.2

/-- **The cap keeps names sound.** Projecting a reference keeps its loan's
origin a name of the place it reaches, however long the path grows. -/
theorem derive_names {target : Place} {mutable : Bool} {site : Nat} {parent : Loan} {real : Place}
    (h : Names parent.origin real) :
    Names (derive target mutable site parent).origin ⟨real.root, real.path ++ target.path⟩ := by
  obtain ⟨hroot, hpath⟩ := h
  refine ⟨hroot, ?_⟩
  simp only [derive, capPath]
  rcases hpath with heq | ⟨hlen, hpre⟩
  · rw [heq]
    split
    · right
      exact ⟨by simp only [List.length_take]; omega, List.take_prefix 16 _⟩
    · left; rfl
  · have hpre' : parent.origin.path <+: real.path ++ target.path := hpre.trans (List.prefix_append _ _)
    split
    · right
      rw [List.take_left' hlen]
      exact ⟨hlen, hpre'⟩
    · rename_i hle
      have ht : target.path = [] := by
        simp only [List.length_append] at hle
        exact List.eq_nil_of_length_eq_zero (by omega)
      right
      simp only [ht, List.append_nil]
      exact ⟨hlen, hpre⟩

/-- ownership.pleb:1087 `origins`, its result. -/
def origins (σ : State) (target : Place) (mutable : Bool) (site : Nat) : List Loan :=
  match σ.loans target.root with
  | some parents => parents.map (derive target mutable site)
  | none => [{ origin := target, mutable := mutable, site := site, ancestors := [] }]

/-- ownership.pleb:1092 E041 in `origins`. -/
def originsErr (σ : State) (target : Place) (mutable : Bool) : Prop :=
  mutable = true ∧ ∃ ps, σ.loans target.root = some ps ∧ ∃ p ∈ ps, p.mutable = false

/-- ownership.pleb:1116 `reset`. -/
def reset (σ : State) (v : Var) : State :=
  ⟨fun p => σ.moved p ∧ p.root ≠ v, fun h => if h = v then none else σ.loans h⟩

def strip (holder : Var) (l : Loan) : Loan :=
  { l with ancestors := l.ancestors.filter (fun pair => decide (pair.1 ≠ holder)) }

/-- ownership.pleb:1124 `replace_loans`. -/
def replaceLoans (σ : State) (holder : Var) (items : List Loan) : State :=
  ⟨(reset σ holder).moved,
    fun h => (if h = holder then some items else (reset σ holder).loans h).map (List.map (strip holder))⟩

/-- ownership.pleb:1142-1191 `access` fails. A write of a whole unborrowed
variable skips the moved check; a write of a field of one checks it only when
a moved place overlaps the field without lying inside it. -/
def accessErr (σ : State) (t : Place) (k : Access) : Prop :=
  ((k ≠ .write ∨ t.path ≠ []) ∧
    (if k = .write ∧ ¬ holds σ t.root
     then ∃ m, σ.moved m ∧ overlaps m t ∧ ¬ contains t m
     else movedHit σ t)) ∨
  (holds σ t.root ∧
    ((k = .move ∧ t.path ≠ []) ∨ originsErr σ t (decide (k = .write)) ∨
      ∃ l ∈ origins σ t (decide (k = .write)) 0, movedHit σ l.origin ∨ conflictHit σ l none)) ∨
  (¬ holds σ t.root ∧ conflictHit σ ⟨t, decide (k ≠ .read), 0, []⟩ none)

/-- ownership.pleb:1179-1190, the state after `access`. -/
def accessPost (σ : State) (t : Place) : Access → State
  | .read => σ
  | .move => if holds σ t.root then σ else ⟨fun p => σ.moved p ∨ p = t, σ.loans⟩
  | .write => if holds σ t.root then σ else ⟨fun p => σ.moved p ∧ ¬ contains t p, σ.loans⟩

def anyMutable (ls : List Loan) : Bool := ls.any (·.mutable)

/-- ownership.pleb:1242-1252: the loans a transfer passes on. -/
def transferred (σ : State) (src : Var) (consume : Bool) (site : Nat) (ls : List Loan) : List Loan :=
  if consume then ls else origins σ ⟨src, []⟩ (anyMutable ls) site

/-- ownership.pleb:1193 `apply` fails. `site` is the operation's node. -/
def err (site : Nat) : Op → State → Prop
  | .nop, _ => False
  | .reset _, _ => False
  | .finish v, σ => ∃ h ls l, h ≠ v ∧ σ.loans h = some ls ∧ l ∈ ls ∧ l.origin.root = v
  | .use v, σ => movedHit σ ⟨v, []⟩
  | .access v p k, σ => accessErr σ ⟨v, p⟩ k
  | .borrow v p d m, σ =>
      movedHit σ ⟨v, p⟩ ∨ originsErr σ ⟨v, p⟩ m ∨
        ∃ l ∈ origins σ ⟨v, p⟩ m site, movedHit σ l.origin ∨ conflictHit σ l (some d)
  | .transfer f _ c, σ =>
      movedHit σ ⟨f, []⟩ ∨ σ.loans f = none ∨
        ∃ ls, σ.loans f = some ls ∧
          ((c = false ∧ originsErr σ ⟨f, []⟩ (anyMutable ls)) ∨
            ∃ l ∈ transferred σ f c site ls, conflictHit σ l (some f))

/-- ownership.pleb:1193 `apply`, the state after a successful operation. -/
def post (site : Nat) : Op → State → State
  | .nop, σ => σ
  | .reset v, σ => reset σ v
  | .finish v, σ => reset σ v
  | .use _, σ => σ
  | .access v p k, σ => accessPost σ ⟨v, p⟩ k
  | .borrow v p d m, σ => replaceLoans σ d (origins σ ⟨v, p⟩ m site)
  | .transfer f t c, σ =>
      match σ.loans f with
      | none => σ
      | some ls =>
          if c = true ∧ f ≠ t then
            ⟨fun p => (reset (replaceLoans σ t (transferred σ f c site ls)) f).moved p ∨ p = ⟨f, []⟩,
              (reset (replaceLoans σ t (transferred σ f c site ls)) f).loans⟩
          else replaceLoans σ t (transferred σ f c site ls)

/-- The variable whose loan entry an operation consults. -/
def reads : Op → Option Var
  | .access v _ _ => some v
  | .borrow v _ _ _ => some v
  | .transfer f _ _ => some f
  | _ => none

/-! ## Over-approximation -/

def Covers (small big : Option (List Loan)) : Prop :=
  ∀ ls, small = some ls → ∃ ls', big = some ls' ∧ ∀ l ∈ ls, l ∈ ls'

/-- `A` over-approximates `σ`: every moved place and every loan of `σ` is in `A`. -/
structure Le (σ A : State) : Prop where
  moved : ∀ p, σ.moved p → A.moved p
  loans : ∀ h, Covers (σ.loans h) (A.loans h)

/-- Each holder's loans share one mutability. -/
def Homog (σ : State) : Prop :=
  ∀ h ls, σ.loans h = some ls → ∀ l ∈ ls, ∀ l' ∈ ls, l.mutable = l'.mutable

theorem holds_mono {σ A : State} (hle : Le σ A) {v : Var} : holds σ v → holds A v := by
  intro h
  cases hσ : σ.loans v with
  | none => exact absurd hσ h
  | some ls =>
      obtain ⟨ls', hA, -⟩ := hle.loans v ls hσ
      simp [holds, hA]

theorem movedHit_mono {σ A : State} (hle : Le σ A) {t : Place} : movedHit σ t → movedHit A t := by
  rintro ⟨m, hm, hov⟩
  exact ⟨m, hle.moved m hm, hov⟩

theorem conflictHit_mono {σ A : State} (hle : Le σ A) {c : Loan} {ig : Option Var} :
    conflictHit σ c ig → conflictHit A c ig := by
  rintro ⟨h, ls, l, hls, hig, hl, hanc, hov, hm⟩
  obtain ⟨ls', hA, hsub⟩ := hle.loans h ls hls
  exact ⟨h, ls', l, hA, hig, hsub l hl, hanc, hov, hm⟩

theorem originsErr_mono {σ A : State} (hle : Le σ A) {t : Place} {m : Bool} :
    originsErr σ t m → originsErr A t m := by
  rintro ⟨hm, ps, hps, p, hp, hshared⟩
  obtain ⟨ps', hA, hsub⟩ := hle.loans t.root ps hps
  exact ⟨hm, ps', hA, p, hsub p hp, hshared⟩

/-- Both states agree on whether `v` has an entry. -/
def Agree (σ A : State) (v : Var) : Prop := holds A v → holds σ v

theorem origins_mono {σ A : State} (hle : Le σ A) {t : Place} (hag : Agree σ A t.root)
    {m : Bool} {s : Nat} {l : Loan} : l ∈ origins σ t m s → l ∈ origins A t m s := by
  unfold origins
  cases hσ : σ.loans t.root with
  | none =>
      cases hA : A.loans t.root with
      | none => exact id
      | some ps' =>
          exact absurd hσ (hag (by simp [holds, hA]))
  | some ps =>
      obtain ⟨ps', hA, hsub⟩ := hle.loans t.root ps hσ
      rw [hA]
      intro hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨p, hsub p hp, rfl⟩

theorem reset_mono {σ A : State} (hle : Le σ A) (v : Var) : Le (reset σ v) (reset A v) := by
  constructor
  · rintro p ⟨hp, hroot⟩
    exact ⟨hle.moved p hp, hroot⟩
  · intro h ls hls
    by_cases hv : h = v
    · simp [reset, hv] at hls
    · simp only [reset, hv, ite_false] at hls ⊢
      exact hle.loans h ls hls

theorem replaceLoans_mono {σ A : State} (hle : Le σ A) (holder : Var) {items items' : List Loan}
    (hsub : ∀ l ∈ items, l ∈ items') :
    Le (replaceLoans σ holder items) (replaceLoans A holder items') := by
  have hr := reset_mono hle holder
  constructor
  · exact hr.moved
  · intro h ls hls
    by_cases hv : h = holder
    · simp only [replaceLoans, hv, ite_true, Option.map_some, Option.some.injEq] at hls ⊢
      refine ⟨_, rfl, ?_⟩
      intro l hl
      rw [← hls] at hl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
      exact List.mem_map.mpr ⟨x, hsub x hx, rfl⟩
    · simp only [replaceLoans, hv, ite_false] at hls ⊢
      cases hσ : (reset σ holder).loans h with
      | none => simp [hσ] at hls
      | some xs =>
          obtain ⟨xs', hA, hsub'⟩ := hr.loans h xs hσ
          simp only [hσ, Option.map_some, Option.some.injEq] at hls
          refine ⟨xs'.map (strip holder), by simp [hA], ?_⟩
          intro l hl
          rw [← hls] at hl
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
          exact List.mem_map.mpr ⟨x, hsub' x hx, rfl⟩

theorem anyMutable_const {xs : List Loan} {p : Loan} (hp : p ∈ xs)
    (hall : ∀ x ∈ xs, x.mutable = p.mutable) : anyMutable xs = p.mutable := by
  unfold anyMutable
  cases hm : p.mutable with
  | true => exact List.any_eq_true.mpr ⟨p, hp, hm⟩
  | false =>
      apply Bool.eq_false_iff.mpr
      intro hany
      obtain ⟨x, hx, hxm⟩ := List.any_eq_true.mp hany
      rw [hall x hx, hm] at hxm
      exact Bool.false_ne_true hxm

/-- A nonempty part of a holder's loans in a `Homog` state has the same
mutability as the whole. -/
theorem anyMutable_sub {A : State} (hA : Homog A) {h : Var} {ls ls' : List Loan}
    (hAl : A.loans h = some ls') (hsub : ∀ l ∈ ls, l ∈ ls') {p : Loan} (hp : p ∈ ls) :
    anyMutable ls = anyMutable ls' := by
  rw [anyMutable_const hp (fun x hx => hA h ls' hAl x (hsub x hx) p (hsub p hp)),
    anyMutable_const (hsub p hp) (fun x hx => hA h ls' hAl x hx p (hsub p hp))]

theorem origins_of_some {σ : State} {t : Place} {ps : List Loan} (h : σ.loans t.root = some ps)
    (m : Bool) (s : Nat) : origins σ t m s = ps.map (derive t m s) := by
  unfold origins
  rw [h]

theorem accessErr_mono {σ A : State} (hle : Le σ A) {t : Place} (hag : Agree σ A t.root)
    {k : Access} : accessErr σ t k → accessErr A t k := by
  have hiff : holds σ t.root ↔ holds A t.root := ⟨holds_mono hle, hag⟩
  rintro (⟨hk, hc⟩ | ⟨hh, hrest⟩ | ⟨hh, hc⟩)
  · left
    refine ⟨hk, ?_⟩
    by_cases hcond : k = .write ∧ ¬ holds σ t.root
    · rw [ite_eq_left hcond] at hc
      have hcond' : k = .write ∧ ¬ holds A t.root := ⟨hcond.1, fun h => hcond.2 (hiff.mpr h)⟩
      rw [ite_eq_left hcond']
      obtain ⟨m, hm, hov, hnc⟩ := hc
      exact ⟨m, hle.moved m hm, hov, hnc⟩
    · rw [ite_eq_right hcond] at hc
      have hcond' : ¬ (k = .write ∧ ¬ holds A t.root) :=
        fun h => hcond ⟨h.1, fun h' => h.2 (hiff.mp h')⟩
      rw [ite_eq_right hcond']
      exact movedHit_mono hle hc
  · right; left
    refine ⟨hiff.mp hh, ?_⟩
    rcases hrest with hmv | hoe | ⟨l, hl, hx⟩
    · exact Or.inl hmv
    · exact Or.inr (Or.inl (originsErr_mono hle hoe))
    · refine Or.inr (Or.inr ⟨l, origins_mono hle hag hl, ?_⟩)
      rcases hx with h1 | h2
      · exact Or.inl (movedHit_mono hle h1)
      · exact Or.inr (conflictHit_mono hle h2)
  · right; right
    exact ⟨fun h => hh (hag h), conflictHit_mono hle hc⟩

theorem accessPost_mono {σ A : State} (hle : Le σ A) {t : Place} (hag : Agree σ A t.root)
    (k : Access) : Le (accessPost σ t k) (accessPost A t k) := by
  have hiff : holds σ t.root ↔ holds A t.root := ⟨holds_mono hle, hag⟩
  cases k with
  | read => exact hle
  | move =>
      simp only [accessPost]
      by_cases hh : holds A t.root
      · rw [ite_eq_left hh, ite_eq_left (hiff.mpr hh)]
        exact hle
      · have hh' : ¬ holds σ t.root := fun h => hh (hiff.mp h)
        rw [ite_eq_right hh, ite_eq_right hh']
        exact ⟨fun p hp => hp.elim (fun h => Or.inl (hle.moved p h)) Or.inr, hle.loans⟩
  | write =>
      simp only [accessPost]
      by_cases hh : holds A t.root
      · rw [ite_eq_left hh, ite_eq_left (hiff.mpr hh)]
        exact hle
      · have hh' : ¬ holds σ t.root := fun h => hh (hiff.mp h)
        rw [ite_eq_right hh, ite_eq_right hh']
        exact ⟨fun p hp => ⟨hle.moved p hp.1, hp.2⟩, hle.loans⟩

theorem transferred_mono {σ A : State} (huA : Homog A) {f : Var} {ls ls' : List Loan}
    (hσ : σ.loans f = some ls) (hA : A.loans f = some ls') (hsub : ∀ l ∈ ls, l ∈ ls')
    (c : Bool) (site : Nat) {l : Loan} :
    l ∈ transferred σ f c site ls → l ∈ transferred A f c site ls' := by
  unfold transferred
  cases c with
  | true => exact hsub l
  | false =>
      rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
        origins_of_some (t := ⟨f, []⟩) hσ, origins_of_some (t := ⟨f, []⟩) hA]
      intro hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      have heq : anyMutable ls = anyMutable ls' := anyMutable_sub huA hA hsub hp
      exact List.mem_map.mpr ⟨p, hsub p hp, by rw [heq]⟩

/-- One operation: if the checks pass on an over-approximation, they pass on
the exact state, and the results stay ordered. -/
theorem step_sound (site : Nat) (op : Op) {σ A : State}
    (hle : Le σ A) (hag : ∀ v, reads op = some v → Agree σ A v)
    (huA : Homog A) (hok : ¬ err site op A) :
    ¬ err site op σ ∧ Le (post site op σ) (post site op A) := by
  cases op with
  | nop => exact ⟨id, hle⟩
  | reset v => exact ⟨id, reset_mono hle v⟩
  | finish v =>
      refine ⟨?_, reset_mono hle v⟩
      rintro ⟨h, ls, l, hne, hls, hl, hroot⟩
      obtain ⟨ls', hA, hsub⟩ := hle.loans h ls hls
      exact hok ⟨h, ls', l, hne, hA, hsub l hl, hroot⟩
  | use v => exact ⟨fun h => hok (movedHit_mono hle h), hle⟩
  | access v p k =>
      have hv : Agree σ A v := hag v rfl
      exact ⟨fun h => hok (accessErr_mono hle hv h), accessPost_mono hle hv k⟩
  | borrow v p d m =>
      have hv : Agree σ A v := hag v rfl
      refine ⟨?_, replaceLoans_mono hle d (fun l hl => origins_mono hle hv hl)⟩
      rintro (h1 | h2 | ⟨l, hl, h3⟩)
      · exact hok (Or.inl (movedHit_mono hle h1))
      · exact hok (Or.inr (Or.inl (originsErr_mono hle h2)))
      · apply hok (Or.inr (Or.inr ⟨l, origins_mono hle hv hl, ?_⟩))
        rcases h3 with h | h
        · exact Or.inl (movedHit_mono hle h)
        · exact Or.inr (conflictHit_mono hle h)
  | transfer f t c =>
      have hv : Agree σ A f := hag f rfl
      cases hA : A.loans f with
      | none => exact (hok (Or.inr (Or.inl hA))).elim
      | some ls' =>
          have hσh : holds σ f := hv (by simp [holds, hA])
          cases hσ : σ.loans f with
          | none => exact absurd hσ hσh
          | some ls =>
              obtain ⟨ls'', hA', hsub⟩ := hle.loans f ls hσ
              rw [hA] at hA'
              cases hA'
              have htr : ∀ l, l ∈ transferred σ f c site ls → l ∈ transferred A f c site ls' :=
                fun l => transferred_mono huA hσ hA hsub c site
              refine ⟨?_, ?_⟩
              · rintro (h1 | h2 | ⟨xs, hxs, h3⟩)
                · exact hok (Or.inl (movedHit_mono hle h1))
                · exact absurd h2 (by simp [hσ])
                · rw [hσ] at hxs
                  cases hxs
                  apply hok (Or.inr (Or.inr ⟨ls', hA, ?_⟩))
                  rcases h3 with ⟨hc, hoe⟩ | ⟨l, hl, hcf⟩
                  · obtain ⟨hm, ps, hps, p, hp, hsh⟩ := hoe
                    rw [hσ] at hps
                    cases hps
                    have heq : anyMutable ls = anyMutable ls' := anyMutable_sub huA hA hsub hp
                    exact Or.inl ⟨hc, heq ▸ hm, ls', hA, p, hsub p hp, hsh⟩
                  · exact Or.inr ⟨l, htr l hl, conflictHit_mono hle hcf⟩
              · simp only [post, hσ, hA]
                have hrep := replaceLoans_mono hle t (fun l hl => htr l hl)
                by_cases hcf : c = true ∧ f ≠ t
                · rw [ite_eq_left hcf, ite_eq_left hcf]
                  have hr := reset_mono hrep f
                  exact ⟨fun p hp => hp.elim (fun h => Or.inl (hr.moved p h)) Or.inr, hr.loans⟩
                · rw [ite_eq_right hcf, ite_eq_right hcf]
                  exact hrep

theorem holds_reset_iff {σ : State} {v h : Var} : holds (reset σ v) h ↔ h ≠ v ∧ holds σ h := by
  by_cases hv : h = v <;> simp [holds, reset, hv]

theorem holds_replace_iff {σ : State} {d h : Var} {items : List Loan} :
    holds (replaceLoans σ d items) h ↔ h = d ∨ holds σ h := by
  by_cases hd : h = d
  · subst hd
    simp [holds, replaceLoans]
  · simp [holds, replaceLoans, reset, hd]

theorem accessPost_loans (σ : State) (t : Place) (k : Access) : (accessPost σ t k).loans = σ.loans := by
  cases k with
  | read => rfl
  | move =>
      simp only [accessPost]
      by_cases hh : holds σ t.root
      · rw [ite_eq_left hh]
      · rw [ite_eq_right hh]
  | write =>
      simp only [accessPost]
      by_cases hh : holds σ t.root
      · rw [ite_eq_left hh]
      · rw [ite_eq_right hh]

/-! ## One mutability per holder is preserved -/

theorem origins_mutable {σ : State} {t : Place} {m : Bool} {s : Nat} {l : Loan}
    (hl : l ∈ origins σ t m s) : l.mutable = m := by
  unfold origins at hl
  cases hσ : σ.loans t.root with
  | none =>
      rw [hσ] at hl
      rw [List.mem_singleton.mp hl]
  | some ps =>
      rw [hσ] at hl
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hl
      rfl

theorem homog_reset {σ : State} (hu : Homog σ) (v : Var) : Homog (reset σ v) := by
  intro h ls hls
  by_cases hv : h = v
  · simp [reset, hv] at hls
  · simp only [reset, hv, ite_false] at hls
    exact hu h ls hls

theorem homog_replace {σ : State} (hu : Homog σ) {holder : Var} {items : List Loan}
    (hitems : ∀ l ∈ items, ∀ l' ∈ items, l.mutable = l'.mutable) :
    Homog (replaceLoans σ holder items) := by
  intro h ls hls
  have hmap : ∀ xs : List Loan, (∀ l ∈ xs, ∀ l' ∈ xs, l.mutable = l'.mutable) →
      ∀ l ∈ xs.map (strip holder), ∀ l' ∈ xs.map (strip holder), l.mutable = l'.mutable := by
    intro xs hxs l hl l' hl'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl'
    exact hxs x hx y hy
  by_cases hv : h = holder
  · simp only [replaceLoans, hv, ite_true, Option.map_some, Option.some.injEq] at hls
    rw [← hls]
    exact hmap items hitems
  · simp only [replaceLoans, hv, ite_false] at hls
    cases hσ : (reset σ holder).loans h with
    | none => simp [hσ] at hls
    | some xs =>
        simp only [hσ, Option.map_some, Option.some.injEq] at hls
        rw [← hls]
        exact hmap xs (homog_reset hu holder h xs hσ)

/-- Every operation keeps one mutability per holder: a borrow or transfer
replaces the destination's loans with loans of one mutability. Only a join
can mix them, and `merge` rejects that (ownership.pleb:1288-1305). -/
theorem homog_post (site : Nat) (op : Op) {σ : State} (hu : Homog σ) : Homog (post site op σ) := by
  cases op with
  | nop => exact hu
  | use v => exact hu
  | reset v => exact homog_reset hu v
  | finish v => exact homog_reset hu v
  | access v p k =>
      intro h ls hls
      simp only [post] at hls
      rw [accessPost_loans] at hls
      exact hu h ls hls
  | borrow v p d m =>
      exact homog_replace hu (fun l hl l' hl' => (origins_mutable hl).trans (origins_mutable hl').symm)
  | transfer f t c =>
      simp only [post]
      cases hσ : σ.loans f with
      | none => exact hu
      | some ls =>
          have hitems : ∀ l ∈ transferred σ f c site ls, ∀ l' ∈ transferred σ f c site ls,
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
          have hrep := homog_replace (holder := t) hu hitems
          dsimp only
          by_cases hcf : c = true ∧ f ≠ t
          · rw [ite_eq_left hcf]
            exact homog_reset hrep f
          · rw [ite_eq_right hcf]
            exact hrep

/-! ## Paths through the operation graph -/

/-- ownership.pleb:1038-1041: operations and successors, by node. -/
structure Graph where
  op : Nat → Op
  succ : Nat → List Nat

/-- ownership.pleb:1318-1322: the variables that receive loans. -/
def flagged (G : Graph) (v : Var) : Prop :=
  ∃ n, (∃ x p m, G.op n = .borrow x p v m) ∨ (∃ f c, G.op n = .transfer f v c)

/-- ownership.pleb:1369-1379: the holders an operation uses. -/
def gen (G : Graph) : Op → Var → Prop
  | .transfer f _ _, v => v = f ∧ flagged G f
  | .borrow x _ _ _, v => v = x ∧ flagged G x
  | .use x, v => v = x ∧ flagged G x
  | .access x _ _, v => v = x ∧ flagged G x
  | _, _ => False

/-- ownership.pleb:1369-1380: the variables an operation rebinds or ends. -/
def kill : Op → Var → Prop
  | .transfer _ t _, v => v = t
  | .borrow _ _ d _, v => v = d
  | .reset x, v => v = x
  | .finish x, v => v = x
  | _, _ => False

def IsPath (G : Graph) : List Nat → Prop
  | [] => True
  | [_] => True
  | n :: m :: rest => m ∈ G.succ n ∧ IsPath G (m :: rest)

/-- The path itself uses `v` again before rebinding or ending it. -/
def liveOn (G : Graph) : List Nat → Var → Prop
  | [], _ => False
  | n :: rest, v => gen G (G.op n) v ∨ (¬ kill (G.op n) v ∧ liveOn G rest v)

/-- ownership.pleb:1264 `retain_live`. -/
def retain (live : Var → Prop) (σ : State) : State :=
  ⟨σ.moved, fun h => if live h then σ.loans h else none⟩

/-- Every operation on the path passes its checks against the path's own state. -/
def Safe (G : Graph) : List Nat → State → Prop
  | [], _ => True
  | n :: rest, σ =>
      ¬ err n (G.op n) (retain (liveOn G (n :: rest)) σ) ∧
        Safe G rest (post n (G.op n) (retain (liveOn G (n :: rest)) σ))

theorem holds_retain_iff {L : Var → Prop} {σ : State} {h : Var} :
    holds (retain L σ) h ↔ L h ∧ holds σ h := by
  by_cases hL : L h <;> simp [holds, retain, hL]

/-- One operation keeps the states agreeing on whether `h` has an entry,
unless the operation rebinds `h`, which gives it an entry in both. -/
theorem agree_post (site : Nat) (op : Op) {σ A : State} (hok : ¬ err site op A)
    (hag : ∀ v, reads op = some v → Agree σ A v) (h : Var) (hh : kill op h ∨ Agree σ A h) :
    Agree (post site op σ) (post site op A) h := by
  cases op with
  | nop =>
      rcases hh with hk | hh
      · exact hk.elim
      · exact hh
  | use v =>
      rcases hh with hk | hh
      · exact hk.elim
      · exact hh
  | reset v =>
      intro hA
      simp only [post, holds_reset_iff] at hA ⊢
      rcases hh with hk | hh
      · exact absurd hk hA.1
      · exact ⟨hA.1, hh hA.2⟩
  | finish v =>
      intro hA
      simp only [post, holds_reset_iff] at hA ⊢
      rcases hh with hk | hh
      · exact absurd hk hA.1
      · exact ⟨hA.1, hh hA.2⟩
  | access v p k =>
      rcases hh with hk | hh
      · exact hk.elim
      · intro hA
        simp only [post, holds, accessPost_loans] at hA ⊢
        exact hh hA
  | borrow v p d m =>
      intro hA
      simp only [post, holds_replace_iff] at hA ⊢
      rcases hA with hd | hA
      · exact Or.inl hd
      · rcases hh with hk | hh
        · exact Or.inl hk
        · exact Or.inr (hh hA)
  | transfer f t c =>
      cases hAf : A.loans f with
      | none => exact (hok (Or.inr (Or.inl hAf))).elim
      | some ls' =>
          have hσh : holds σ f := hag f rfl (by simp [holds, hAf])
          cases hσf : σ.loans f with
          | none => exact absurd hσf hσh
          | some ls =>
              intro hA
              have hor : h = t ∨ holds A h → h = t ∨ holds σ h := by
                rintro (ht | hA')
                · exact Or.inl ht
                · rcases hh with hk | hh
                  · exact Or.inl hk
                  · exact Or.inr (hh hA')
              simp only [post, hσf, hAf] at hA ⊢
              by_cases hcf : c = true ∧ f ≠ t
              · rw [ite_eq_left hcf] at hA ⊢
                have hA' : holds (reset (replaceLoans A t (transferred A f c site ls')) f) h := hA
                show holds (reset (replaceLoans σ t (transferred σ f c site ls)) f) h
                rw [holds_reset_iff, holds_replace_iff] at hA' ⊢
                exact ⟨hA'.1, hor hA'.2⟩
              · rw [ite_eq_right hcf] at hA ⊢
                rw [holds_replace_iff] at hA ⊢
                exact hor hA


theorem homog_retain {σ : State} (hu : Homog σ) (L : Var → Prop) : Homog (retain L σ) := by
  intro h ls hls
  by_cases hL : L h
  · simp only [retain, hL, ite_true] at hls
    exact hu h ls hls
  · simp [retain, hL] at hls

theorem gen_of_reads {G : Graph} {op : Op} {v : Var} (h : reads op = some v) (hf : flagged G v) :
    gen G op v := by
  cases op <;> simp_all [reads, gen]

/-- What `analyze` (ownership.pleb:1315-1483) leaves when both worklists drain:
`live` is the holder liveness, `E` the entering states, `R` the nodes reached.
`accepted` is the absence of errors. -/
structure Fixpoint (G : Graph) (live : Nat → Var → Prop)
    (E : Nat → State) (R : Nat → Prop) : Prop where
  live_fix : ∀ n v, (gen G (G.op n) v ∨ (¬ kill (G.op n) v ∧ ∃ m ∈ G.succ n, live m v)) → live n v
  entry : R 0
  accepted : ∀ n, R n → ¬ err n (G.op n) (retain (live n) (E n))
  forward : ∀ n, R n → ∀ m ∈ G.succ n,
    R m ∧ Le (retain (live m) (post n (G.op n) (retain (live n) (E n)))) (E m)
  /-- The join check in `merge` (ownership.pleb:1288-1298): every holder with an
  entry at `m` has one on each edge into `m`. -/
  holders : ∀ n, R n → ∀ m ∈ G.succ n, ∀ h,
    holds (E m) h → holds (retain (live m) (post n (G.op n) (retain (live n) (E n)))) h
  entry_free : ∀ h, ¬ holds (E 0) h
  flagged : ∀ n v, R n → holds (E n) v → flagged G v
  /-- The mutability check in `merge` (ownership.pleb:1299-1305). -/
  homog : ∀ n, R n → Homog (E n)

/-- Path liveness is contained in the static liveness. -/
theorem liveOn_sound {G : Graph} {live : Nat → Var → Prop} {E : Nat → State}
    {R : Nat → Prop} (fp : Fixpoint G live E R) :
    ∀ (P : List Nat) (n : Nat), IsPath G (n :: P) → ∀ v, liveOn G (n :: P) v → live n v := by
  intro P
  induction P with
  | nil =>
      intro n _ v hv
      apply fp.live_fix n v
      rcases hv with hg | ⟨-, hf⟩
      · exact Or.inl hg
      · exact hf.elim
  | cons m rest ih =>
      intro n hpath v hv
      obtain ⟨hm, hrest⟩ := hpath
      apply fp.live_fix n v
      rcases hv with hg | ⟨hk, hl⟩
      · exact Or.inl hg
      · exact Or.inr ⟨hk, m, hm, ih m hrest v hl⟩

theorem covers_trans {a b c : Option (List Loan)} (hab : Covers a b) (hbc : Covers b c) :
    Covers a c := by
  intro ls ha
  obtain ⟨ls', hb, hsub⟩ := hab ls ha
  obtain ⟨ls'', hc, hsub'⟩ := hbc ls' hb
  exact ⟨ls'', hc, fun l hl => hsub' l (hsub l hl)⟩

/-- One node of a path: the analysis's state at the node over-approximates
the path's state there, so the node's checks pass and the results stay ordered. -/
theorem node_pre {G : Graph} {live : Nat → Var → Prop} {E : Nat → State}
    {R : Nat → Prop} (fp : Fixpoint G live E R) {P : List Nat} {n : Nat} {σ : State}
    (hpath : IsPath G (n :: P)) (hR : R n)
    (hmoved : ∀ p, σ.moved p → (E n).moved p)
    (hloans : ∀ h, liveOn G (n :: P) h → Covers (σ.loans h) ((E n).loans h))
    (hag : ∀ h, liveOn G (n :: P) h → holds (E n) h → holds σ h) :
    Le (retain (liveOn G (n :: P)) σ) (retain (live n) (E n)) ∧
      ∀ v, reads (G.op n) = some v →
        Agree (retain (liveOn G (n :: P)) σ) (retain (live n) (E n)) v := by
  refine ⟨?_, ?_⟩
  · constructor
    · exact hmoved
    · intro h ls hls
      by_cases hL : liveOn G (n :: P) h
      · simp only [retain, hL, ite_true] at hls
        obtain ⟨ls', hE, hsub⟩ := hloans h hL ls hls
        have hlive := liveOn_sound fp P n hpath h hL
        refine ⟨ls', ?_, hsub⟩
        simp only [retain, hlive, ite_true]
        exact hE
      · simp [retain, hL] at hls
  · intro v hv hA
    have hE : holds (E n) v := (holds_retain_iff.mp hA).2
    have hL : liveOn G (n :: P) v := Or.inl (gen_of_reads hv (fp.flagged n v hR hE))
    exact holds_retain_iff.mpr ⟨hL, hag v hL hE⟩

theorem node_step {G : Graph} {live : Nat → Var → Prop} {E : Nat → State}
    {R : Nat → Prop} (fp : Fixpoint G live E R) {P : List Nat} {n : Nat} {σ : State}
    (hpath : IsPath G (n :: P)) (hR : R n)
    (hmoved : ∀ p, σ.moved p → (E n).moved p)
    (hloans : ∀ h, liveOn G (n :: P) h → Covers (σ.loans h) ((E n).loans h))
    (hag : ∀ h, liveOn G (n :: P) h → holds (E n) h → holds σ h) :
    ¬ err n (G.op n) (retain (liveOn G (n :: P)) σ) ∧
      Le (post n (G.op n) (retain (liveOn G (n :: P)) σ))
        (post n (G.op n) (retain (live n) (E n))) := by
  obtain ⟨hle, hreads⟩ := node_pre fp hpath hR hmoved hloans hag
  exact step_sound n (G.op n) hle hreads (homog_retain (fp.homog n hR) _) (fp.accepted n hR)

theorem safe_from {G : Graph} {live : Nat → Var → Prop} {E : Nat → State}
    {R : Nat → Prop} (fp : Fixpoint G live E R) :
    ∀ (P : List Nat) (n : Nat) (σ : State), IsPath G (n :: P) → R n →
      (∀ p, σ.moved p → (E n).moved p) →
      (∀ h, liveOn G (n :: P) h → Covers (σ.loans h) ((E n).loans h)) →
      (∀ h, liveOn G (n :: P) h → holds (E n) h → holds σ h) →
      Safe G (n :: P) σ := by
  intro P
  induction P with
  | nil =>
      intro n σ hpath hR hmoved hloans hag
      exact ⟨(node_step fp hpath hR hmoved hloans hag).1, trivial⟩
  | cons m rest ih =>
      intro n σ hpath hR hmoved hloans hag
      obtain ⟨hok, hle⟩ := node_step fp hpath hR hmoved hloans hag
      obtain ⟨-, hreads⟩ := node_pre fp hpath hR hmoved hloans hag
      obtain ⟨hm, hrest⟩ := hpath
      obtain ⟨hRm, hfwd⟩ := fp.forward n hR m hm
      refine ⟨hok, ih m _ hrest hRm ?_ ?_ ?_⟩
      · intro p hp
        exact hfwd.moved p (hle.moved p hp)
      · intro h hL
        have hlm := liveOn_sound fp rest m hrest h hL
        apply covers_trans (hle.loans h)
        apply covers_trans _ (hfwd.loans h)
        intro ls hls
        refine ⟨ls, ?_, fun l hl => hl⟩
        simp only [retain, hlm, ite_true]
        exact hls
      · intro h hL hEm
        have hpost := (holds_retain_iff.mp (fp.holders n hR m hm h hEm)).2
        apply agree_post n (G.op n) (fp.accepted n hR) hreads h _ hpost
        by_cases hk : kill (G.op n) h
        · exact Or.inl hk
        · right
          have hLn : liveOn G (n :: m :: rest) h := Or.inr ⟨hk, hL⟩
          intro hA
          exact holds_retain_iff.mpr ⟨hLn, hag h hLn (holds_retain_iff.mp hA).2⟩

/-- **S1 for the analysis.** If the analysis's tables meet the fixed-point
conditions and report no error, then along every path from the entry, every
operation passes its checks against that path's exact state. -/
theorem accepted_paths_safe {G : Graph} {live : Nat → Var → Prop}
    {E : Nat → State} {R : Nat → Prop} (fp : Fixpoint G live E R)
    (P : List Nat) (hpath : IsPath G (0 :: P)) :
    Safe G (0 :: P) State.empty :=
  safe_from fp P 0 State.empty hpath fp.entry (fun _ h => h.elim)
    (fun _ _ ls h => by simp [State.empty] at h)
    (fun h _ hE => absurd hE (fp.entry_free h))

end

end PlebOwnership

#print axioms PlebOwnership.derive_names
#print axioms PlebOwnership.step_sound
#print axioms PlebOwnership.accepted_paths_safe
