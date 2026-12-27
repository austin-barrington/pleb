import Base

# (positive, negative) denotes the integer positive minus negative.
# Every mathematical integer has a representation. Cross-sum equality
# compares denotations even when a binder value has a noncanonical pair.
type Signed is Data:
  SignedValue{positive: Nat, negative: Nat}

def int_literal(value: Nat) -> Signed:
  SignedValue{value, 0n}

def add_signed(left: Signed, right: Signed) -> Signed:
  match left right:
    case SignedValue{lp, ln} SignedValue{rp, rn}:
      SignedValue{Nat.add(lp, rp), Nat.add(ln, rn)}

def equal_signed(left: Signed, right: Signed) -> Bool:
  match left right:
    case SignedValue{lp, ln} SignedValue{rp, rn}:
      Nat.is_eq(Nat.add(lp, rn), Nat.add(rp, ln))

def equal_bool(left: Bool, right: Bool) -> Bool:
  match left right:
    case False{} False{}:
      True{}
    case True{} True{}:
      True{}
    case False{} True{}:
      False{}
    case True{} False{}:
      False{}

# is_equality = False{} means !=. This is the result of comparing
# the literal-truth bit with the selected operator.
def comparison(is_equality: Bool, operands_equal: Bool) -> Bool:
  match operands_equal:
    case True{}:
      is_equality
    case False{}:
      Bool.not(is_equality)

law nat_eq_self:
  for +n: Nat
  {True{} == Nat.is_eq(n, n) : Bool}

def nat_eq_self(n):
  match n:
    case 0n:
      {==}
    case 1n+rest:
      nat_eq_self(rest)

law nat_right_zero:
  for +n: Nat
  {n == Nat.add(n, 0n) : Nat}

def nat_right_zero(n):
  match n:
    case 0n:
      {==}
    case 1n+rest:
      %nat_right_zero(rest) : {1n+rest == 1n+_ : Nat}
      {==}

law add_left_zero_sound:
  for +value: Signed
  {add_signed(int_literal(0n), value) == value : Signed}

def add_left_zero_sound(value):
  match value:
    case SignedValue{positive, negative}:
      {==}

law add_right_zero_sound:
  for +value: Signed
  {add_signed(value, int_literal(0n)) == value : Signed}

def add_right_zero_sound(value):
  match value:
    case SignedValue{positive, negative}:
      %nat_right_zero(positive) :
        {SignedValue{_, Nat.add(negative, 0n)} == SignedValue{positive, negative} : Signed}
      %nat_right_zero(negative) :
        {SignedValue{positive, _} == SignedValue{positive, negative} : Signed}
      {==}

# In this case both operands reduce to the same atom. A resolved binder
# is evaluated using a single assignment, so it supplies this same value.
law same_int_atom_sound:
  for mode: Bool
  for +value: Signed
  {comparison(mode, equal_signed(value, value)) == mode : Bool}

def same_int_atom_sound(mode, value):
  match value:
    case SignedValue{positive, negative}:
      %nat_eq_self(Nat.add(positive, negative)) :
        {comparison(mode, _) == mode : Bool}
      {==}

law same_bool_atom_sound:
  for mode: Bool
  for +value: Bool
  {comparison(mode, equal_bool(value, value)) == mode : Bool}

def same_bool_atom_sound(mode, value):
  match value:
    case False{}:
      {==}
    case True{}:
      {==}

# This is the distinct-or-equal literal path after decimal normalization.
law int_literal_comparison_sound:
  for +mode: Bool
  for +left: Nat
  for +right: Nat
  {comparison(mode, equal_signed(int_literal(left), int_literal(right))) ==
   comparison(mode, Nat.is_eq(left, right)) : Bool}

def int_literal_comparison_sound(mode, left, right):
  %nat_right_zero(left) :
    {comparison(mode, Nat.is_eq(_, Nat.add(right, 0n))) ==
     comparison(mode, Nat.is_eq(left, right)) : Bool}
  %nat_right_zero(right) :
    {comparison(mode, Nat.is_eq(left, _)) ==
     comparison(mode, Nat.is_eq(left, right)) : Bool}
  {==}

def bool_literal_code(value: Bool) -> Nat:
  match value:
    case False{}:
      0n
    case True{}:
      1n

law bool_literal_comparison_sound:
  for +mode: Bool
  for +left: Bool
  for +right: Bool
  {comparison(mode, equal_bool(left, right)) ==
   comparison(mode, Nat.is_eq(bool_literal_code(left), bool_literal_code(right))) : Bool}

def bool_literal_comparison_sound(mode, left, right):
  match left right:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

# Closure transports literal True{} through the semantic preservation equality.
law close_true_atom:
  for +normal: Bool
  for +goal: Bool
  for preservation: {normal == goal : Bool}
  for acceptance: {True{} == normal : Bool}
  {True{} == goal : Bool}

def close_true_atom(normal, goal, preservation, acceptance):
  %preservation : {True{} == _ : Bool}
  acceptance
