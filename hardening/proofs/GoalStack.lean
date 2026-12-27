import TypedDone

set_option warningAsError true

namespace GoalStack

inductive Node (Atom Op : Type) where
  | leaf (value : Option Atom)
  | group (child : Nat)
  | binary (operator : Op) (left right : Nat)

inductive Tree (Atom Op : Type) where
  | leaf (value : Option Atom)
  | group (child : Tree Atom Op)
  | binary (operator : Op) (left right : Tree Atom Op)

abbrev Arena Atom Op := Nat → Node Atom Op
abbrev Job := Nat × Bool
abbrev Apply Atom Op := Op → Atom → Atom → Option Atom

-- A finite witness of the reachable arena nodes. IDs may be shared.
inductive Describes {Atom Op : Type} (arena : Arena Atom Op) :
    Nat → Tree Atom Op → Prop where
  | leaf {id value} : arena id = .leaf value → Describes arena id (.leaf value)
  | group {id child tree} : arena id = .group child →
      Describes arena child tree → Describes arena id (.group tree)
  | binary {id lhs rhs op left right} : arena id = .binary op lhs rhs →
      Describes arena lhs left → Describes arena rhs right →
      Describes arena id (.binary op left right)

def recursive {Atom Op : Type} (apply : Apply Atom Op) : Tree Atom Op → Option Atom
  | .leaf a => a
  | .group child => recursive apply child
  | .binary op l r => do
      let left ← recursive apply l
      let right ← recursive apply r
      apply op left right

def cost {Atom Op : Type} : Tree Atom Op → Nat
  | .leaf _ => 1
  | .group child => cost child + 1
  | .binary _ l r => cost l + cost r + 2

inductive Result (Atom : Type) where
  | ok (unused : Nat) (values : List Atom)
  | rejected
  | exhausted

def Result.extend {Atom : Type} (extra : Nat) : Result Atom → Result Atom
  | .ok unused values => .ok (unused + extra) values
  | .rejected => .rejected
  | .exhausted => .exhausted

-- Head = top, so the left and right jobs here are the reverse of the
-- physical pushes in Pleb. At finish the top value is the right operand.
def step {Atom Op : Type} (arena : Arena Atom Op) (apply : Apply Atom Op)
    (job : Job) (pending : List Job) (values : List Atom) :
    Option (List Job × List Atom) :=
  match arena job.1 with
  | .leaf value => value.map (fun atom => (pending, atom :: values))
  | .group child => some ((child, false) :: pending, values)
  | .binary op lhs rhs =>
      if job.2 then
        match values with
        | right :: left :: rest => (apply op left right).map (fun a => (pending, a :: rest))
        | _ => none
      else some ((lhs, false) :: (rhs, false) :: (job.1, true) :: pending, values)

def run {Atom Op : Type} (arena : Arena Atom Op) (apply : Apply Atom Op) :
    Nat → List Job → List Atom → Result Atom
  | remaining, [], values => .ok remaining values
  | 0, _ :: _, _ => .exhausted
  | remaining + 1, job :: pending, values =>
      match step arena apply job pending values with
      | none => .rejected
      | some (next, updated) => run arena apply remaining next updated

@[simp] theorem run_finished {Atom Op : Type} (arena : Arena Atom Op)
    (apply : Apply Atom Op) (fuel : Nat) (values : List Atom) :
    run arena apply fuel [] values = .ok fuel values := by
  cases fuel <;> rfl

theorem extend_finished {Atom Op : Type} (arena : Arena Atom Op) (apply : Apply Atom Op)
    (fuel extra : Nat) (work : List Job) (values : List Atom)
    (done : run arena apply fuel work values ≠ .exhausted) :
    run arena apply (fuel + extra) work values =
      (run arena apply fuel work values).extend extra := by
  induction fuel generalizing work values with
  | zero =>
      cases work with
      | nil => simp [Result.extend]
      | cons job pending => exact False.elim (done rfl)
  | succ fuel ih =>
      cases work with
      | nil => simp [Result.extend]
      | cons job pending =>
          cases next : step arena apply job pending values with
          | none => simp [Nat.succ_add, run, next, Result.extend]
          | some state =>
              obtain ⟨work', values'⟩ := state
              rw [Nat.succ_add]
              simp only [run, next]
              exact ih work' values' (by simpa only [run, next] using done)

theorem run_described_tree {Atom Op : Type} {arena : Arena Atom Op}
    (apply : Apply Atom Op) {id : Nat} {tree : Tree Atom Op}
    (describes : Describes arena id tree)
    (extra : Nat) (pending : List Job) (values : List Atom) :
    run arena apply (cost tree + extra) ((id, false) :: pending) values =
      match recursive apply tree with
      | none => .rejected
      | some result => run arena apply extra pending (result :: values) := by
  induction describes generalizing extra pending values with
  | @leaf id value lookedUp =>
      have fuel : cost (Tree.leaf (Op := Op) value) + extra = extra + 1 := by
        simp [cost, Nat.add_comm]
      rw [fuel]
      cases value <;> simp [run, step, lookedUp, recursive]
  | @group id child tree lookedUp _ ih =>
      have fuel : cost (Tree.group tree) + extra = (cost tree + extra) + 1 := by
        simp [cost]
        omega
      rw [fuel]
      simp only [run, step, lookedUp, ih, recursive]
  | @binary id lhs rhs op left right lookedUp _ _ ihL ihR =>
      have fuel : cost (Tree.binary op left right) + extra =
          (cost left + (cost right + (extra + 1))) + 1 := by
        simp [cost]
        omega
      rw [fuel]
      rw [run]
      simp only [step, lookedUp, Bool.false_eq_true, ↓reduceIte]
      rw [ihL]
      cases normalizedLeft : recursive apply left with
      | none => simp [recursive, normalizedLeft]
      | some leftAtom =>
          dsimp only
          rw [ihR]
          cases normalizedRight : recursive apply right with
          | none => simp [recursive, normalizedLeft, normalizedRight]
          | some rightAtom =>
              cases merged : apply op leftAtom rightAtom <;>
                simp [run, step, lookedUp, recursive, normalizedLeft, normalizedRight, merged]

theorem run_success_iff {Atom Op : Type} {arena : Arena Atom Op}
    (apply : Apply Atom Op) {id : Nat} {tree : Tree Atom Op}
    (describes : Describes arena id tree)
    (fuel unused : Nat) (values : List Atom) :
    run arena apply fuel [(id, false)] [] = .ok unused values ↔
      ∃ result, recursive apply tree = some result ∧ values = [result] ∧
        fuel = cost tree + unused := by
  constructor
  · intro success
    have raised := extend_finished arena apply fuel (cost tree) [(id, false)] []
      (by rw [success]; intro eq; cases eq)
    rw [success, Nat.add_comm fuel, run_described_tree apply describes] at raised
    cases result : recursive apply tree with
    | none => rw [result, Result.extend] at raised; cases raised
    | some atom =>
        rw [result] at raised
        simp only [run_finished, Result.extend] at raised
        injection raised with unusedEqual valuesEqual
        exact ⟨atom, rfl, valuesEqual.symm, by omega⟩
  · rintro ⟨result, value, returned, spent⟩
    rw [spent, run_described_tree apply describes, value, returned]
    simp only [run_finished]

theorem successful_tree_exhausts_short_fuel {Atom Op : Type} {arena : Arena Atom Op}
    (apply : Apply Atom Op) {id : Nat} {tree : Tree Atom Op}
    (describes : Describes arena id tree) {result : Atom}
    (normal : recursive apply tree = some result) {fuel : Nat} (short : fuel < cost tree) :
    run arena apply fuel [(id, false)] [] = .exhausted := by
  cases status : run arena apply fuel [(id, false)] [] with
  | exhausted => rfl
  | ok unused values =>
      obtain ⟨_, _, _, spent⟩ := (run_success_iff apply describes fuel unused values).mp status
      omega
  | rejected =>
      have raised := extend_finished arena apply fuel (cost tree) [(id, false)] []
        (by rw [status]; intro eq; cases eq)
      rw [status, Nat.add_comm fuel, run_described_tree apply describes, normal] at raised
      simp only [run_finished, Result.extend] at raised
      cases raised

open TypedDone

inductive Value where
  | integer (a : Atom .int)
  | boolean (a : Atom .bool)

def box : (sort : ValueSort) → Atom sort → Value
  | .int, a => .integer a
  | .bool, a => .boolean a

@[simp] theorem box_int : box .int = Value.integer := rfl
@[simp] theorem box_bool : box .bool = Value.boolean := rfl

inductive Operator where
  | add
  | compare (equality : Bool)

def typedOperation : Apply Value Operator
  | .add, .integer a, .integer b => (normalizeAdd a b).map Value.integer
  | .compare eq, .integer a, .integer b => (normalizeCompare eq a b).map Value.boolean
  | .compare eq, .boolean a, .boolean b => (normalizeCompare eq a b).map Value.boolean
  | _, _, _ => none

def encode {sort : ValueSort} : Term sort → Tree Value Operator
  | .atom a => .leaf (some (box sort a))
  | .group child => .group (encode child)
  | .add left right => .binary .add (encode left) (encode right)
  | .compare eq left right => .binary (.compare eq) (encode left) (encode right)

theorem compare_boxed {sort : ValueSort} (eq : Bool) (a b : Atom sort) :
    typedOperation (.compare eq) (box sort a) (box sort b) =
      (normalizeCompare eq a b).map Value.boolean := by
  cases sort <;> rfl

theorem recursive_is_typed_normalizer {sort : ValueSort} (t : Term sort) :
    recursive typedOperation (encode t) = (normalize t).map (box sort) := by
  induction t with
  | atom a => rfl
  | group child ih => exact ih
  | add l r hL hR =>
      cases lValue : normalize l <;> cases rValue : normalize r <;>
        simp [encode, recursive, hL, hR, normalize, lValue, rValue, typedOperation]
  | compare eq l r hL hR =>
      cases lValue : normalize l <;> cases rValue : normalize r <;>
        simp [encode, recursive, hL, hR, normalize, lValue, rValue, compare_boxed]

-- Exactly the shape accepted by check_law: no pending work and one literal
-- Boolean true atom after normalization, followed by the sole done step.
theorem accepted_stack_goal_sound {arena : Arena Value Operator} {id : Nat}
    {goal : Term .bool} (describes : Describes arena id (encode goal))
    {fuel unused : Nat} {proof : ProofShape} (done : proof = .exactlyDone)
    (success : run arena typedOperation fuel [(id, false)] [] =
      .ok unused [.boolean (.literal true)]) (env : Env) :
    eval env goal = true := by
  obtain ⟨result, recursiveResult, output, _⟩ :=
    (run_success_iff typedOperation describes fuel unused _).mp success
  have same : result = .boolean (.literal true) := by cases output; rfl
  subst result
  rw [recursive_is_typed_normalizer] at recursiveResult
  cases normalized : normalize goal with
  | none => simp [normalized] at recursiveResult
  | some atom =>
      have sameLiteral : atom = .literal true := by
        simpa [normalized, box] using recursiveResult
      exact accepted_done_sound ⟨done, normalized.trans (congrArg some sameLiteral)⟩ env

#print axioms run_described_tree
#print axioms run_success_iff
#print axioms successful_tree_exhausts_short_fuel
#print axioms recursive_is_typed_normalizer
#print axioms accepted_stack_goal_sound
end GoalStack
