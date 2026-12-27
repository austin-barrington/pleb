set_option warningAsError true

namespace PlebPlace

inductive AbstractSelector where
  | field (spelling : String)
  | anyIndex
  deriving DecidableEq, Repr

inductive ConcreteSelector where
  | field (slot : Nat)
  | index (offset : Nat)
  deriving DecidableEq, Repr

structure Key where
  root : String
  path : List AbstractSelector
  deriving Repr

structure Location where
  storage : Nat
  path : List ConcreteSelector
  deriving Repr

-- This is the comparison performed by place_overlap on split key selectors.
def compatible : AbstractSelector → AbstractSelector → Bool
  | .field a, .field b => a == b
  | .anyIndex, _ => true
  | _, .anyIndex => true

def comparePath : List AbstractSelector → List AbstractSelector → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => compatible a b && comparePath as bs

def abstractOverlap (left right : Key) : Bool :=
  (left.root == right.root) && comparePath left.path right.path

-- A location covers its descendants in the logical storage tree. Two
-- locations on the same storage overlap when one lies on the other's path.
inductive PathsOverlap : List ConcreteSelector → List ConcreteSelector → Prop where
  | leftAncestor {right} : PathsOverlap [] right
  | rightAncestor {left} : PathsOverlap left []
  | underSame {selector left right} :
      PathsOverlap left right → PathsOverlap (selector :: left) (selector :: right)


theorem pathsOverlap_iff_common_descendant {left right : List ConcreteSelector} :
    PathsOverlap left right ↔ ∃ a b, left ++ a = right ++ b := by
  constructor
  · intro h
    induction h with
    | @leftAncestor path => exact ⟨path, [], by simp⟩
    | @rightAncestor path => exact ⟨[], path, by simp⟩
    | underSame _ ih =>
        obtain ⟨a, b, heq⟩ := ih
        exact ⟨a, b, by simp [heq]⟩
  · rintro ⟨a, b, heq⟩
    induction left generalizing right with
    | nil => exact .leftAncestor
    | cons head rest ih =>
        cases right with
        | nil => exact .rightAncestor
        | cons other tail =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, tails⟩ := heq
            exact .underSame (ih tails)
def concreteOverlap (left right : Location) : Prop :=
  left.storage = right.storage ∧ PathsOverlap left.path right.path

-- The current concrete parent matters. For example, two different record types
-- can give different names to the field at slot 0.
abbrev Layout := List ConcreteSelector → AbstractSelector → ConcreteSelector → Prop

inductive Resolves (layout : Layout) :
    List ConcreteSelector → List AbstractSelector → List ConcreteSelector → Prop where
  | stop {parent} : Resolves layout parent [] []
  | step {parent a c as cs} :
      layout parent a c →
      Resolves layout (parent ++ [c]) as cs →
      Resolves layout parent (a :: as) (c :: cs)

def Represents (rootKey : Nat → String) (layouts : Nat → Layout)
    (key : Key) (place : Location) : Prop :=
  key.root = rootKey place.storage ∧ Resolves (layouts place.storage) [] key.path place.path

-- Different legal key spellings at a shared concrete selector must compare
-- equal, or one must be the index wildcard.
def CompatibleLayout (layout : Layout) : Prop :=
  ∀ parent a b c, layout parent a c → layout parent b c → compatible a b = true

theorem compare_of_pathsOverlap {layout : Layout} (hLayout : CompatibleLayout layout)
    {left right : List ConcreteSelector} (hOverlap : PathsOverlap left right)
    {parent a b} (ha : Resolves layout parent a left) (hb : Resolves layout parent b right) :
    comparePath a b = true := by
  induction hOverlap generalizing parent a b with
  | leftAncestor =>
      cases ha
      rfl
  | rightAncestor =>
      cases hb
      cases a <;> rfl
  | underSame _ ih =>
      cases ha with
      | step hHeadA hTailA =>
          cases hb with
          | step hHeadB hTailB =>
              simp only [comparePath, hLayout _ _ _ _ hHeadA hHeadB, ih hTailA hTailB,
                Bool.and_self]

theorem disjoint_of_compatible_layout {rootKey : Nat → String} {layouts : Nat → Layout}
    (hLayouts : ∀ storage, CompatibleLayout (layouts storage))
    {leftKey rightKey : Key} {left right : Location}
    (hLeft : Represents rootKey layouts leftKey left)
    (hRight : Represents rootKey layouts rightKey right)
    (hDisjoint : abstractOverlap leftKey rightKey = false) :
    ¬ concreteOverlap left right := by
  intro hOverlap
  obtain ⟨aRoot, aPath⟩ := hLeft
  obtain ⟨bRoot, bPath⟩ := hRight
  obtain ⟨sameStorage, paths⟩ := hOverlap
  have hAbstractPath : comparePath leftKey.path rightKey.path = true :=
    compare_of_pathsOverlap (hLayouts left.storage) paths aPath (sameStorage ▸ bPath)
  have hAbstractRoot : leftKey.root = rightKey.root := aRoot.trans (sameStorage.symm ▸ bRoot).symm
  simp [abstractOverlap, hAbstractRoot, hAbstractPath] at hDisjoint

-- Witness a sufficient layout policy. A field key is the unique canonical
-- spelling for that slot at its parent and an index key keeps no offset.
def canonicalLayout (name : List ConcreteSelector → Nat → String) : Layout
  | parent, .field spelling, .field slot => spelling = name parent slot
  | _, .anyIndex, .index _ => True
  | _, _, _ => False

theorem canonical_layout_compatible (name : List ConcreteSelector → Nat → String) :
    CompatibleLayout (canonicalLayout name) := by
  intro parent a b c ha hb
  cases c <;> cases a <;> cases b <;> simp [canonicalLayout] at ha hb
  · simp [compatible, ha, hb]
  · rfl


theorem disjoint_of_canonical_layout {rootKey : Nat → String}
    {fieldNames : Nat → List ConcreteSelector → Nat → String}
    {leftKey rightKey : Key} {left right : Location}
    (hLeft : Represents rootKey (fun storage => canonicalLayout (fieldNames storage)) leftKey left)
    (hRight : Represents rootKey (fun storage => canonicalLayout (fieldNames storage)) rightKey right)
    (hDisjoint : abstractOverlap leftKey rightKey = false) :
    ¬ concreteOverlap left right :=
  disjoint_of_compatible_layout (fun storage => canonical_layout_compatible (fieldNames storage))
    hLeft hRight hDisjoint
-- The maintained source instead retains the raw decimal tuple spelling in the
-- key while resolving the concrete member by its numeric value. Record just the
-- two verified spellings of slot 0 needed for the counterexample.
def tupleLayout : Layout
  | _, .field spelling, .field slot => (spelling = "0" ∨ spelling = "00") ∧ slot = 0
  | _, .anyIndex, .index _ => True
  | _, _, _ => False

def xRoot : Nat → String := fun _ => "x"
def tupleLayouts : Nat → Layout := fun _ => tupleLayout
def fieldZero : Key := ⟨"x", [.field "0"]⟩
def fieldZeroZero : Key := ⟨"x", [.field "00"]⟩
def tupleZero : Location := ⟨0, [.field 0]⟩

theorem raw_tuple_spelling_counterexample :
    Represents xRoot tupleLayouts fieldZero tupleZero ∧
    Represents xRoot tupleLayouts fieldZeroZero tupleZero ∧
    abstractOverlap fieldZero fieldZeroZero = false ∧ concreteOverlap tupleZero tupleZero := by
  have zero : tupleLayout [] (.field "0") (.field 0) := ⟨Or.inl rfl, rfl⟩
  have zeroZero : tupleLayout [] (.field "00") (.field 0) := ⟨Or.inr rfl, rfl⟩
  exact ⟨⟨rfl, .step zero .stop⟩, ⟨rfl, .step zeroZero .stop⟩, by decide,
    ⟨rfl, .underSame .leftAncestor⟩⟩


def tupleNestedZero : Location := ⟨0, [.field 0, .field 0]⟩
def fieldZeroZeroChild : Key := ⟨"x", [.field "00", .field "0"]⟩

theorem raw_tuple_ancestor_counterexample :
    Represents xRoot tupleLayouts fieldZero tupleZero ∧
    Represents xRoot tupleLayouts fieldZeroZeroChild tupleNestedZero ∧
    abstractOverlap fieldZero fieldZeroZeroChild = false ∧
    concreteOverlap tupleZero tupleNestedZero := by
  have leftSelector : tupleLayout [] (.field "0") (.field 0) := ⟨Or.inl rfl, rfl⟩
  have rightSelector : tupleLayout [] (.field "00") (.field 0) := ⟨Or.inr rfl, rfl⟩
  have childSelector : tupleLayout [.field 0] (.field "0") (.field 0) := ⟨Or.inl rfl, rfl⟩
  exact ⟨⟨rfl, .step leftSelector .stop⟩,
    ⟨rfl, .step rightSelector (.step childSelector .stop)⟩,
    by decide, ⟨rfl, .underSame .leftAncestor⟩⟩
-- Fixtures for both ancestor directions and index erasure.
example : abstractOverlap ⟨"x", [.field "pair"]⟩
    ⟨"x", [.field "pair", .field "first"]⟩ = true := by decide
example : abstractOverlap ⟨"x", [.field "pair", .field "first"]⟩
    ⟨"x", [.field "pair"]⟩ = true := by decide
example : abstractOverlap ⟨"x", [.anyIndex]⟩ ⟨"x", [.anyIndex]⟩ = true := by decide
example : Resolves tupleLayout [] [.anyIndex] [.index 8] := .step trivial .stop
example : Resolves tupleLayout [] [.anyIndex] [.index 11] := .step trivial .stop
example : ¬ PathsOverlap [.index 8] [.index 11] := by intro h; cases h

#print axioms disjoint_of_compatible_layout
#print axioms pathsOverlap_iff_common_descendant
#print axioms disjoint_of_canonical_layout
#print axioms raw_tuple_spelling_counterexample
#print axioms raw_tuple_ancestor_counterexample

end PlebPlace
