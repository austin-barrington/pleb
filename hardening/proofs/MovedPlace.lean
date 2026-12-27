import PlaceOverlap

set_option warningAsError true

namespace PlebPlace

-- A putative write to a wildcard path does not definitely name the
-- whole subtree denoted by that abstract path.
inductive NamedPrefix : List AbstractSelector → List AbstractSelector → Prop where
  | root {child} : NamedPrefix [] child
  | field {name parent child} :
      NamedPrefix parent child → NamedPrefix (.field name :: parent) (.field name :: child)

def containsKey (writer old : Key) : Prop :=
  writer.root = old.root ∧ NamedPrefix writer.path old.path

def covers (writer old : Location) : Prop :=
  writer.storage = old.storage ∧ ∃ tail, old.path = writer.path ++ tail

abbrev MovedFacts := Key → Prop

def clearMoved (writer : Key) (moved : MovedFacts) : MovedFacts :=
  fun old => moved old ∧ ¬ containsKey writer old

def blocked (writer : Key) (moved : MovedFacts) (overwrite : Bool) : Prop :=
  ∃ old, moved old ∧ abstractOverlap old writer = true ∧
    (overwrite = false ∨ ¬ containsKey writer old)

-- Distinct concrete roots in one local state cannot have the same key
-- spelling. At a given concrete parent, a named field determines its slot.
def DistinctStorageKeys (rootKey : Nat → String) : Prop :=
  ∀ a b, rootKey a = rootKey b → a = b

def UniqueNamedSelector (layout : Layout) : Prop :=
  ∀ parent name a b, layout parent (.field name) a →
    layout parent (.field name) b → a = b

theorem namedPrefix_is_exact {writer old : List AbstractSelector} :
    NamedPrefix writer old ↔
      (∃ tail, old = writer ++ tail) ∧ .anyIndex ∉ writer := by
  constructor
  · intro h
    induction h with
    | @root child => exact ⟨⟨child, rfl⟩, by simp⟩
    | field _ ih =>
        obtain ⟨⟨tail, heq⟩, hNamed⟩ := ih
        exact ⟨⟨tail, by simp [heq]⟩, by simp [hNamed]⟩
  · intro h
    obtain ⟨⟨tail, heq⟩, hNamed⟩ := h
    subst old
    induction writer with
    | nil => exact .root
    | cons selector rest ih =>
        cases selector with
        | field name =>
            exact .field (ih (fun h => hNamed (List.mem_cons_of_mem _ h)))
        | anyIndex =>
            exact False.elim (hNamed (by simp))

theorem concrete_prefix_of_named {layout : Layout}
    (hUnique : UniqueNamedSelector layout) {a b : List AbstractSelector}
    (hPrefix : NamedPrefix a b) {parent left right}
    (ha : Resolves layout parent a left) (hb : Resolves layout parent b right) :
    ∃ tail, right = left ++ tail := by
  induction hPrefix generalizing parent left right with
  | root =>
      cases ha
      exact ⟨right, rfl⟩
  | field _ ih =>
      cases ha with
      | step hHeadA hTailA =>
          cases hb with
          | step hHeadB hTailB =>
              have headEquality := hUnique _ _ _ _ hHeadA hHeadB
              cases headEquality
              obtain ⟨tail, heq⟩ := ih hTailA hTailB
              exact ⟨tail, by simp [heq]⟩

theorem clearing_covers_every_resolution
    {rootKey : Nat → String} {layouts : Nat → Layout}
    (hRoots : DistinctStorageKeys rootKey)
    (hUnique : ∀ storage, UniqueNamedSelector (layouts storage))
    {writerKey oldKey : Key} {writer old : Location}
    (hWriter : Represents rootKey layouts writerKey writer)
    (hOld : Represents rootKey layouts oldKey old)
    (hContains : containsKey writerKey oldKey) : covers writer old := by
  obtain ⟨writerRoot, writerPath⟩ := hWriter
  obtain ⟨oldRoot, oldPath⟩ := hOld
  obtain ⟨sameRoot, matchingPrefix⟩ := hContains
  have sameStorage := hRoots _ _ (writerRoot.symm.trans (sameRoot.trans oldRoot))
  exact ⟨sameStorage, concrete_prefix_of_named (hUnique writer.storage)
    matchingPrefix writerPath (sameStorage ▸ oldPath)⟩

theorem clear_preserves_unrestored_markers
    {rootKey : Nat → String} {layouts : Nat → Layout}
    (hRoots : DistinctStorageKeys rootKey)
    (hUnique : ∀ storage, UniqueNamedSelector (layouts storage))
    {writerKey oldKey : Key} {writer old : Location} {moved : MovedFacts}
    (hWriter : Represents rootKey layouts writerKey writer)
    (hOld : Represents rootKey layouts oldKey old) (hMoved : moved oldKey)
    (hUnrestored : ¬ covers writer old) : clearMoved writerKey moved oldKey :=
  ⟨hMoved, fun contains => hUnrestored
    (clearing_covers_every_resolution hRoots hUnique hWriter hOld contains)⟩

theorem admitted_overwrite_covers_every_intersecting_marker
    {rootKey : Nat → String} {layouts : Nat → Layout}
    (hRoots : DistinctStorageKeys rootKey)
    (hUnique : ∀ storage, UniqueNamedSelector (layouts storage))
    (hCompatible : ∀ storage, CompatibleLayout (layouts storage))
    {writerKey oldKey : Key} {writer old : Location} {moved : MovedFacts}
    (hWriter : Represents rootKey layouts writerKey writer)
    (hOld : Represents rootKey layouts oldKey old) (hMoved : moved oldKey)
    (hOverlap : concreteOverlap old writer) (hAllowed : ¬ blocked writerKey moved true) :
    covers writer old := by
  have hAbstract : abstractOverlap oldKey writerKey = true := by
    cases equality : abstractOverlap oldKey writerKey with
    | true => rfl
    | false =>
        exact False.elim ((disjoint_of_compatible_layout hCompatible hOld hWriter equality) hOverlap)
  classical
  by_cases hCovered : covers writer old
  · exact hCovered
  · have persists := clear_preserves_unrestored_markers hRoots hUnique hWriter hOld hMoved hCovered
    exact False.elim (hAllowed ⟨oldKey, hMoved, hAbstract, Or.inr persists.2⟩)

theorem wildcard_writer_keeps_every_marker {writer old : Key} {moved : MovedFacts}
    (unknown : .anyIndex ∈ writer.path) (hMoved : moved old) :
    clearMoved writer moved old := by
  exact ⟨hMoved, fun contains => (namedPrefix_is_exact.mp contains.2).2 unknown⟩

theorem ancestor_kept {writer old : Key} {moved : MovedFacts}
    (shorter : old.path.length < writer.path.length) (hMoved : moved old) :
    clearMoved writer moved old := by
  refine ⟨hMoved, ?_⟩
  intro contains
  obtain ⟨⟨tail, heq⟩, _⟩ := namedPrefix_is_exact.mp contains.2
  rw [heq, List.length_append] at shorter
  exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) shorter

theorem non_descendant_kept {writer old : Key} {moved : MovedFacts}
    (notPrefix : ¬ ∃ tail, old.path = writer.path ++ tail) (hMoved : moved old) :
    clearMoved writer moved old :=
  ⟨hMoved, fun contains => notPrefix (namedPrefix_is_exact.mp contains.2).1⟩

def root : Key := ⟨"r", []⟩
def listField : Key := ⟨"r", [.field "items"]⟩
def item : Key := ⟨"r", [.field "items", .anyIndex]⟩
def otherField : Key := ⟨"r", [.field "elsewhere"]⟩

-- Replacing the entire containing list discharges a possibly moved element.
example : containsKey listField item := ⟨rfl, .field .root⟩
example : containsKey root item := ⟨rfl, .root⟩
-- A write through an index retains even the exactly equal abstract key.
example : ¬ containsKey item item :=
  fun contains => (namedPrefix_is_exact.mp contains.2).2 (by simp [item])
example : ¬ containsKey listField otherField := by
  intro h
  obtain ⟨⟨tail, heq⟩, _⟩ := namedPrefix_is_exact.mp h.2
  have different : some (.field "elsewhere") ≠ some (AbstractSelector.field "items") := by decide
  exact different (congrArg List.head? heq)
example : ¬ containsKey listField root := by
  intro h
  cases h.2


-- An overwrite guard on the pre-write state cannot justify the same
-- operation if intervening evaluation introduces an ancestor move.
theorem precheck_depends_on_moved_state :
    (¬ blocked listField (fun _ => False) true) ∧ blocked listField (fun key => key = root) true := by
  constructor
  · rintro ⟨_, impossible, _, _⟩
    exact impossible
  · refine ⟨root, rfl, by decide, Or.inr ?_⟩
    intro contains
    cases contains.2
#print axioms namedPrefix_is_exact
#print axioms clearing_covers_every_resolution
#print axioms clear_preserves_unrestored_markers
#print axioms admitted_overwrite_covers_every_intersecting_marker
#print axioms wildcard_writer_keeps_every_marker
#print axioms precheck_depends_on_moved_state

end PlebPlace
