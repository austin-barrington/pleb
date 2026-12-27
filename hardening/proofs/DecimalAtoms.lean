set_option warningAsError true

namespace DecimalAtoms

abbrev Digit := Fin 10

-- Digits are least significant first. This makes a discarded prefix of
-- zero characters in source text a discarded suffix of zero digits.
def value : List Digit → Nat
  | [] => 0
  | digit :: rest => digit.val + 10 * value rest

def trim : List Digit → List Digit
  | [] => []
  | digit :: rest =>
      let suffix := trim rest
      if suffix = [] ∧ digit.val = 0 then [] else digit :: suffix

-- Finite decimal numerals other than 0 have a nonzero last digit in this
-- order. The internal representation uses [] for the value 0.
inductive Significant : List Digit → Prop where
  | last {digit : Digit} : digit.val ≠ 0 → Significant [digit]
  | more {digit : Digit} {rest} : Significant rest → Significant (digit :: rest)

def Canonical (digits : List Digit) : Prop := digits = [] ∨ Significant digits

theorem significant_positive {digits : List Digit} (h : Significant digits) : 0 < value digits := by
  induction h with
  | last nonzero =>
      simp [value]
      omega
  | more _ positive =>
      simp [value]
      omega

theorem trim_canonical (digits : List Digit) : Canonical (trim digits) := by
  induction digits with
  | nil => exact Or.inl rfl
  | cons digit rest ih =>
      by_cases discard : trim rest = [] ∧ digit.val = 0
      · exact Or.inl (by simp [trim, discard])
      · apply Or.inr
        rw [trim, ite_eq_right discard]
        rcases ih with empty | significant
        · rw [empty]
          exact .last (fun zero => discard ⟨empty, zero⟩)
        · exact .more significant

theorem trim_preserves_value (digits : List Digit) : value (trim digits) = value digits := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
      by_cases discard : trim rest = [] ∧ digit.val = 0
      · rw [trim, ite_eq_left discard, value, value, discard.2, ← ih, discard.1, value]
      · rw [trim, ite_eq_right discard, value, value, ih]

theorem canonical_tail {digit : Digit} {digits : List Digit}
    (h : Canonical (digit :: digits)) : Canonical digits := by
  rcases h with empty | significant
  · contradiction
  · cases significant with
    | last _ => exact Or.inl rfl
    | more tail => exact Or.inr tail

theorem canonical_injective {left right : List Digit}
    (a : Canonical left) (b : Canonical right) (same : value left = value right) :
    left = right := by
  induction left generalizing right with
  | nil =>
      rcases b with noDigits | significant
      · exact noDigits.symm
      · have positive := significant_positive significant
        simp [value] at same
        omega
  | cons x xs ih =>
      cases right with
      | nil =>
          rcases a with noDigits | significant
          · contradiction
          · have positive := significant_positive significant
            exact False.elim (Nat.ne_of_gt positive same)
      | cons y ys =>
          have xBound := x.isLt
          have yBound := y.isLt
          change x.val + 10 * value xs = y.val + 10 * value ys at same
          have xy : x = y := Fin.ext (by omega)
          have tails : xs = ys := ih (canonical_tail a) (canonical_tail b) (by omega)
          cases xy
          cases tails
          rfl

-- The retained source spelling for zero is the singleton 0.
def spelling (digits : List Digit) : List Digit :=
  if digits = [] then [0] else digits

theorem canonical_not_printed_zero (h : Canonical ([0] : List Digit)) : False := by
  rcases h with impossible | significant
  · contradiction
  · have positive := significant_positive significant
    change 0 < 0 at positive
    exact (Nat.lt_irrefl _ positive)

theorem canonical_spelling_injective {left right : List Digit}
    (a : Canonical left) (b : Canonical right)
    (same : spelling left = spelling right) : left = right := by
  by_cases leftZero : left = []
  · by_cases rightZero : right = []
    · exact leftZero.trans rightZero.symm
    · have rightIsZeroSpelling : right = [0] := by simpa [spelling, leftZero, rightZero] using same.symm
      exact False.elim (canonical_not_printed_zero (rightIsZeroSpelling ▸ b))
  · by_cases rightZero : right = []
    · have leftIsZeroSpelling : left = [0] := by simpa [spelling, leftZero, rightZero] using same
      exact False.elim (canonical_not_printed_zero (leftIsZeroSpelling ▸ a))
    · simpa [spelling, leftZero, rightZero] using same

def normalizedSpelling (digits : List Digit) : List Digit := spelling (trim digits)

theorem spelling_eq_iff_value_eq (left right : List Digit) :
    normalizedSpelling left = normalizedSpelling right ↔ value left = value right := by
  constructor
  · intro same
    have trimmed := canonical_spelling_injective (trim_canonical left) (trim_canonical right) same
    rw [← trim_preserves_value left, ← trim_preserves_value right, trimmed]
  · intro same
    have equalValue : value (trim left) = value (trim right) := by
      simpa only [trim_preserves_value] using same
    exact congrArg spelling
      (canonical_injective (trim_canonical left) (trim_canonical right) equalValue)

theorem zero_spelling_iff (digits : List Digit) :
    normalizedSpelling digits = [0] ↔ value digits = 0 :=
  spelling_eq_iff_value_eq digits []

#print axioms trim_preserves_value
#print axioms spelling_eq_iff_value_eq
#print axioms zero_spelling_iff

end DecimalAtoms
