import DecimalAtoms
import TypedDone

set_option warningAsError true

open DecimalAtoms

theorem decimal_key_equality_is_integer_equality (left right : List Digit) :
    normalizedSpelling left = normalizedSpelling right ↔
      TypedDone.literalDenote .int (value left) = TypedDone.literalDenote .int (value right) := by
  rw [spelling_eq_iff_value_eq]
  exact ⟨fun equal => congrArg Int.ofNat equal, TypedDone.literal_denotation_injective⟩

theorem integer_zero_key_is_literal_zero (digits : List Digit) :
    normalizedSpelling digits = [0] ↔ TypedDone.literalDenote .int (value digits) = 0 := by
  rw [zero_spelling_iff]
  exact ⟨fun equal => congrArg Int.ofNat equal, TypedDone.literal_denotation_injective⟩

#print axioms decimal_key_equality_is_integer_equality
#print axioms integer_zero_key_is_literal_zero
