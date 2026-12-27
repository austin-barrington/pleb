set_option warningAsError true

namespace TypedDone

inductive ValueSort where
  | int
  | bool
  deriving DecidableEq

abbrev Denote : ValueSort → Type
  | .int => Int
  | .bool => Bool

instance denoteDecidableEq (sort : ValueSort) : DecidableEq (Denote sort) :=
  match sort with
  | .int => inferInstanceAs (DecidableEq Int)
  | .bool => inferInstanceAs (DecidableEq Bool)

-- The two families allow arbitrary signed integers and Booleans independently.
abbrev Env := (sort : ValueSort) → Nat → Denote sort

-- Pleb's accepted integer literal syntax is nonnegative, even though the
-- values supplied to int binders may be negative.
abbrev Literal : ValueSort → Type
  | .int => Nat
  | .bool => Bool

instance literalDecidableEq (sort : ValueSort) : DecidableEq (Literal sort) :=
  match sort with
  | .int => inferInstanceAs (DecidableEq Nat)
  | .bool => inferInstanceAs (DecidableEq Bool)

def literalDenote : (sort : ValueSort) → Literal sort → Denote sort
  | .int, n => Int.ofNat n
  | .bool, b => b

theorem literal_denotation_injective {sort : ValueSort} {a b : Literal sort}
    (same : literalDenote sort a = literalDenote sort b) : a = b := by
  cases sort with
  | int => exact Int.ofNat.inj same
  | bool => exact same

inductive Atom (sort : ValueSort) where
  | literal (value : Literal sort)
  | binder (id : Nat)
  deriving DecidableEq

def atomDenote {sort : ValueSort} (env : Env) : Atom sort → Denote sort
  | .literal value => literalDenote sort value
  | .binder id => env sort id

inductive Term : ValueSort → Type where
  | atom {sort} (a : Atom sort) : Term sort
  | group {sort} (child : Term sort) : Term sort
  | add (left right : Term .int) : Term .int
  | compare {sort} (isEquality : Bool) (left right : Term sort) : Term .bool

-- isEquality = false represents !=. The Boolean comparison is ordinary
-- mathematical equality at the operand sort.
def compareValues {sort : ValueSort} (isEquality : Bool) (a b : Denote sort) : Bool :=
  if a = b then isEquality else !isEquality

def eval (env : Env) : {sort : ValueSort} → Term sort → Denote sort
  | _, .atom a => atomDenote env a
  | _, .group term => eval env term
  | _, .add a b => eval env a + eval env b
  | _, .compare equality a b => compareValues equality (eval env a) (eval env b)

def normalizeAdd (left right : Atom .int) : Option (Atom .int) :=
  if left = .literal 0 then some right
  else if right = .literal 0 then some left
  else none

-- The same-atom branch includes binder reflexivity. Distinct atom names or a
-- literal and a binder are inconclusive. Only two literal atoms may compare
-- unequal without needing variable assignments.
def normalizeCompare {sort : ValueSort} (isEquality : Bool) (left right : Atom sort) :
    Option (Atom .bool) :=
  if left = right then some (.literal isEquality)
  else match left, right with
    | .literal _, .literal _ => some (.literal (!isEquality))
    | _, _ => none

def normalize : {sort : ValueSort} → Term sort → Option (Atom sort)
  | _, .atom a => some a
  | _, .group term => normalize term
  | _, .add a b => do
      let left ← normalize a
      let right ← normalize b
      normalizeAdd left right
  | _, .compare equality a b => do
      let left ← normalize a
      let right ← normalize b
      normalizeCompare equality left right

theorem normalizeAdd_preserves (env : Env) {left right result : Atom .int}
    (success : normalizeAdd left right = some result) :
    atomDenote env result = (atomDenote env left : Int) + atomDenote env right := by
  unfold normalizeAdd at success
  split at success
  · rename_i zero
    subst left
    cases success
    change atomDenote env right = (0 : Int) + atomDenote env right
    exact (Int.zero_add _).symm
  · split at success
    · rename_i zero
      subst right
      cases success
      change atomDenote env left = atomDenote env left + (0 : Int)
      exact (Int.add_zero _).symm
    · contradiction

theorem normalizeCompare_preserves (env : Env) {sort : ValueSort}
    {equality : Bool} {left right : Atom sort} {result : Atom .bool}
    (success : normalizeCompare equality left right = some result) :
    atomDenote env result = compareValues equality (atomDenote env left) (atomDenote env right) := by
  unfold normalizeCompare at success
  split at success
  · rename_i same
    subst right
    cases success
    simp [compareValues, atomDenote]
    rfl
  · rename_i different
    cases left with
    | binder _ => contradiction
    | literal left =>
        cases right with
        | binder _ => contradiction
        | literal right =>
            cases success
            have differentValues : literalDenote sort left ≠ literalDenote sort right := by
              intro same
              exact different (congrArg Atom.literal (literal_denotation_injective same))
            simp [compareValues, atomDenote, differentValues]
            rfl

theorem successful_normalization_preserves (env : Env) {sort : ValueSort}
    {term : Term sort} {result : Atom sort} (success : normalize term = some result) :
    atomDenote env result = eval env term := by
  induction term with
  | atom a =>
      cases success
      rfl
  | group _ ih => exact ih success
  | add a b ihA ihB =>
      cases hA : normalize a with
      | none => simp [normalize, hA] at success
      | some left =>
          cases hB : normalize b with
          | none => simp [normalize, hA, hB] at success
          | some right =>
              have reduced : normalizeAdd left right = some result := by
                simpa [normalize, hA, hB] using success
              calc
                atomDenote env result = (atomDenote env left : Int) + atomDenote env right :=
                  normalizeAdd_preserves env reduced
                _ = eval env (.add a b) := by rw [ihA hA, ihB hB]; rfl
  | compare equality a b ihA ihB =>
      cases hA : normalize a with
      | none => simp [normalize, hA] at success
      | some left =>
          cases hB : normalize b with
          | none => simp [normalize, hA, hB] at success
          | some right =>
              have reduced : normalizeCompare equality left right = some result := by
                simpa [normalize, hA, hB] using success
              calc
                atomDenote env result =
                    compareValues equality (atomDenote env left) (atomDenote env right) :=
                  normalizeCompare_preserves env reduced
                _ = eval env (.compare equality a b) := by rw [ihA hA, ihB hB]; rfl

inductive ProofShape where
  | exactlyDone
  | missing
  | other
  deriving DecidableEq

def accepts {sort : ValueSort} (proof : ProofShape) (term : Term sort) : Prop :=
  proof = .exactlyDone ∧ match sort, term with
    | .int, _ => False
    | .bool, goal => normalize goal = some (.literal true)

theorem accepted_done_sound {goal : Term .bool} {proof : ProofShape}
    (accepted : accepts proof goal) (env : Env) : eval env goal = true :=
  (successful_normalization_preserves env accepted.2).symm

#print axioms normalizeAdd_preserves
#print axioms normalizeCompare_preserves
#print axioms successful_normalization_preserves
#print axioms accepted_done_sound

end TypedDone
