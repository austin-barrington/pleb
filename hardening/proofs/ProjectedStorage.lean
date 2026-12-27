set_option warningAsError true

namespace ProjectedStorage

inductive Container where
  | product
  | list
  deriving DecidableEq

inductive Selector where
  | field (slot : Nat)
  | index (offset : Int)
  deriving DecidableEq

inductive Value where
  | scalar (payload : Nat)
  | node (shape : Container) (children : List Value)

def resolve : Selector → Option (Container × Nat)
  | .field slot => some (.product, slot)
  | .index (.ofNat offset) => some (.list, offset)
  | .index (.negSucc _) => none

theorem distinct_resolved {a b : Selector} {shape : Container} {slot : Nat}
    (ha : resolve a = some (shape, slot)) (hb : resolve b = some (shape, slot)) :
    a = b := by
  cases a with
  | field a =>
      simp [resolve] at ha
      obtain ⟨rfl, rfl⟩ := ha
      cases b with
      | field b =>
          simp [resolve] at hb
          subst b
          rfl
      | index b => cases b <;> simp [resolve] at hb
  | index a =>
      cases a with
      | negSucc _ => simp [resolve] at ha
      | ofNat a =>
          simp [resolve] at ha
          obtain ⟨rfl, rfl⟩ := ha
          cases b with
          | field _ => simp [resolve] at hb
          | index b =>
              cases b with
              | negSucc _ => simp [resolve] at hb
              | ofNat b =>
                  simp [resolve] at hb
                  subst b
                  rfl

def readChild (value : Value) (selector : Selector) : Option Value :=
  match value, resolve selector with
  | .node shape cells, some (kind, slot) =>
      if shape = kind then cells[slot]? else none
  | _, _ => none

def setChild (old : Value) (selector : Selector) (replacement : Value) : Option Value :=
  match old, resolve selector with
  | .node shape cells, some (kind, slot) =>
      if shape = kind ∧ slot < cells.length then
        some (.node shape (cells.set slot replacement))
      else none
  | _, _ => none

theorem changed_child {old updated replacement : Value} {selector : Selector}
    (write : setChild old selector replacement = some updated) :
    readChild updated selector = some replacement := by
  cases old with
  | scalar _ => simp [setChild] at write
  | node shape cells =>
      cases key : resolve selector with
      | none => simp [setChild, key] at write
      | some resolved =>
          obtain ⟨kind, slot⟩ := resolved
          simp only [setChild, key] at write
          split at write
          · rename_i inBounds
            cases write
            simp [readChild, key, inBounds.1, List.getElem?_set_self inBounds.2]
          · contradiction

theorem other_child {old updated replacement : Value} {selector sibling : Selector}
    (apart : selector ≠ sibling) (write : setChild old selector replacement = some updated) :
    readChild updated sibling = readChild old sibling := by
  cases old with
  | scalar _ => simp [setChild] at write
  | node shape cells =>
      cases key : resolve selector with
      | none => simp [setChild, key] at write
      | some resolved =>
          obtain ⟨kind, slot⟩ := resolved
          simp only [setChild, key] at write
          split at write
          · rename_i inBounds
            cases write
            cases other : resolve sibling with
            | none => simp [readChild, other]
            | some resolved =>
                obtain ⟨otherKind, otherSlot⟩ := resolved
                by_cases sameKind : shape = otherKind
                · have distinctSlot : slot ≠ otherSlot := by
                    intro eq
                    subst otherSlot
                    have sameKey : resolve sibling = some (kind, slot) := by
                      rw [other, ← sameKind, inBounds.1]
                    exact apart (distinct_resolved key sameKey)
                  simp [readChild, other, sameKind, List.getElem?_set_ne distinctSlot]
                · simp [readChild, other, sameKind]
          · contradiction

abbrev Path := List Selector

def read (root : Value) : Path → Option Value
  | [] => some root
  | selector :: rest => (readChild root selector).bind (fun child => read child rest)

def replace (old : Value) : Path → Value → Option Value
  | [], replacement => some replacement
  | selector :: rest, replacement => do
      let child ← readChild old selector
      let newChild ← replace child rest replacement
      setChild old selector newChild

inductive Disjoint : Path → Path → Prop where
  | different {a b : Selector} {left right : Path} :
      a ≠ b → Disjoint (a :: left) (b :: right)
  | under {selector : Selector} {left right : Path} :
      Disjoint left right → Disjoint (selector :: left) (selector :: right)

theorem replace_checks_old_path {old updated replacement : Value} {path : Path}
    (write : replace old path replacement = some updated) : ∃ previous, read old path = some previous := by
  induction path generalizing old updated with
  | nil => exact ⟨old, rfl⟩
  | cons selector path ih =>
      cases readOld : readChild old selector with
      | none => simp [replace, readOld] at write
      | some child =>
          cases childWrite : replace child path replacement with
          | none => simp [replace, readOld, childWrite] at write
          | some newChild =>
              obtain ⟨previous, found⟩ := ih childWrite
              exact ⟨previous, by simp [read, readOld, found]⟩

theorem write_reads_new_value {old updated replacement : Value} {path : Path}
    (write : replace old path replacement = some updated) :
    read updated path = some replacement := by
  induction path generalizing old updated with
  | nil =>
      cases write
      rfl
  | cons selector path ih =>
      cases readOld : readChild old selector with
      | none => simp [replace, readOld] at write
      | some child =>
          cases childWrite : replace child path replacement with
          | none => simp [replace, readOld, childWrite] at write
          | some newChild =>
              have rootWrite : setChild old selector newChild = some updated := by
                simpa [replace, readOld, childWrite] using write
              have found := changed_child rootWrite
              simp [read, found, ih childWrite]

theorem write_preserves_disjoint {old updated replacement : Value} {path sibling : Path}
    (apart : Disjoint path sibling) (write : replace old path replacement = some updated) :
    read updated sibling = read old sibling := by
  induction apart generalizing old updated with
  | @different a b left right different =>
      cases readOld : readChild old a with
      | none => simp [replace, readOld] at write
      | some child =>
          cases childWrite : replace child left replacement with
          | none => simp [replace, readOld, childWrite] at write
          | some newChild =>
              have rootWrite : setChild old a newChild = some updated := by
                simpa [replace, readOld, childWrite] using write
              simp [read, other_child different rootWrite]
  | @under selector left right _ ih =>
      cases readOld : readChild old selector with
      | none => simp [replace, readOld] at write
      | some child =>
          cases childWrite : replace child left replacement with
          | none => simp [replace, readOld, childWrite] at write
          | some newChild =>
              have rootWrite : setChild old selector newChild = some updated := by
                simpa [replace, readOld, childWrite] using write
              simp [read, readOld, changed_child rootWrite, ih childWrite]

-- A frame is a resolved selector and the saved parent value.
abbrev Frame := Selector × Value

def collect (old : Value) : Path → List Frame → Option (List Frame)
  | [], frames => some frames
  | selector :: rest, frames => do
      let child ← readChild old selector
      collect child rest ((selector, old) :: frames)

def rebuild : List Frame → Value → Option Value
  | [], value => some value
  | (selector, old) :: rest, value =>
      (setChild old selector value).bind (rebuild rest)

theorem collect_and_rebuild_is_replace (old replacement : Value) (path : Path) (frames : List Frame) :
    (collect old path frames).bind (fun captured => rebuild captured replacement) =
      (replace old path replacement).bind (rebuild frames) := by
  induction path generalizing old frames with
  | nil => rfl
  | cons selector path ih =>
      cases state : readChild old selector with
      | none => simp [collect, replace, state]
      | some child =>
          simp [collect, replace, state]
          rw [ih]
          cases updated : replace child path replacement <;> rfl

abbrev Store := Nat → Value

-- Pure path failure preserves the input store. Earlier effects are modeled
-- by the caller and are already reflected in this input.
def assign (postEffects : Store) (root : Nat) (path : Path) (replacement : Value) : Store :=
  match replace (postEffects root) path replacement with
  | none => postEffects
  | some updated => fun key => if key = root then updated else postEffects key

theorem failed_path_does_not_commit (postEffects : Store) (root : Nat)
    (path : Path) (replacement : Value)
    (bad : replace (postEffects root) path replacement = none) :
    assign postEffects root path replacement = postEffects := by
  simp [assign, bad]

theorem other_root_preserved (postEffects : Store) (root other : Nat)
    (apart : other ≠ root) (path : Path) (replacement : Value) :
    assign postEffects root path replacement other = postEffects other := by
  cases result : replace (postEffects root) path replacement <;> simp [assign, result, apart]

#print axioms collect_and_rebuild_is_replace
#print axioms replace_checks_old_path
#print axioms write_reads_new_value
#print axioms write_preserves_disjoint
#print axioms failed_path_does_not_commit
#print axioms other_root_preserved

end ProjectedStorage
