import Base

type ConcreteSelector is Data:
  Slot{number: Nat}
  Offset{number: Nat}

type KeySelector is Data:
  KeyField{identifier: Nat}
  AnyIndex{}

type ConcretePath is Data:
  CEmpty{}
  CNext{selector: ConcreteSelector, tail: ConcretePath}

type KeyPath is Data:
  KEmpty{}
  KNext{selector: KeySelector, tail: KeyPath}

def append_path(left: ConcretePath, right: ConcretePath) -> ConcretePath:
  match left:
    case CEmpty{}:
      right
    case CNext{selector, rest}:
      CNext{selector, append_path(rest, right)}

def key_selector(selector: ConcreteSelector) -> KeySelector:
  match selector:
    case Slot{number}:
      KeyField{number}
    case Offset{number}:
      AnyIndex{}

def key_path(path: ConcretePath) -> KeyPath:
  match path:
    case CEmpty{}:
      KEmpty{}
    case CNext{selector, rest}:
      KNext{key_selector(selector), key_path(rest)}

def compatible(left: KeySelector, right: KeySelector) -> Bool:
  match left right:
    case KeyField{a} KeyField{b}:
      Nat.is_eq(a, b)
    case KeyField{a} AnyIndex{}:
      True{}
    case AnyIndex{} KeyField{b}:
      True{}
    case AnyIndex{} AnyIndex{}:
      True{}

def compare_path(left: KeyPath, right: KeyPath) -> Bool:
  match left right:
    case KEmpty{} _:
      True{}
    case KNext{a, rest_a} KEmpty{}:
      True{}
    case KNext{a, rest_a} KNext{b, rest_b}:
      Bool.and(compatible(a, b), compare_path(rest_a, rest_b))

def overlap(left_root: Nat, left: KeyPath, right_root: Nat, right: KeyPath) -> Bool:
  Bool.and(Nat.is_eq(left_root, right_root), compare_path(left, right))

law nat_eq_reflexive:
  for +n: Nat
  {True{} == Nat.is_eq(n, n) : Bool}

def nat_eq_reflexive(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_reflexive(p)

law selector_compatible:
  for +selector: ConcreteSelector
  selected = key_selector(selector)
  {True{} == compatible(selected, selected) : Bool}

def selector_compatible(selector):
  match selector:
    case Slot{number}:
      nat_eq_reflexive(number)
    case Offset{number}:
      {==}

law prefix_keys_forward:
  for +prefix: ConcretePath
  for tail: ConcretePath
  {compare_path(key_path(prefix), key_path(append_path(prefix, tail))) == True{} : Bool}

def prefix_keys_forward(prefix, tail):
  match prefix:
    case CEmpty{}:
      {==}
    case CNext{selector, rest}:
      %selector_compatible(selector) :
        {Bool.and(_, compare_path(key_path(rest), key_path(append_path(rest, tail)))) == True{} : Bool}
      prefix_keys_forward(rest, tail)

law prefix_keys_reverse:
  for +prefix: ConcretePath
  for tail: ConcretePath
  {compare_path(key_path(append_path(prefix, tail)), key_path(prefix)) == True{} : Bool}

def prefix_keys_reverse(prefix, tail):
  match prefix:
    case CEmpty{}:
      match tail:
        case CEmpty{}:
          {==}
        case CNext{selector, rest}:
          {==}
    case CNext{selector, rest}:
      %selector_compatible(selector) :
        {Bool.and(_, compare_path(key_path(append_path(rest, tail)), key_path(rest))) == True{} : Bool}
      prefix_keys_reverse(rest, tail)

law canonical_place_prefix:
  for +root: Nat
  for +prefix: ConcretePath
  for tail: ConcretePath
  {overlap(root, key_path(prefix), root, key_path(append_path(prefix, tail))) == True{} : Bool}

def canonical_place_prefix(root, prefix, tail):
  %nat_eq_reflexive(root) :
    {Bool.and(_, compare_path(key_path(prefix), key_path(append_path(prefix, tail)))) == True{} : Bool}
  prefix_keys_forward(prefix, tail)

law canonical_place_prefix_reverse:
  for +root: Nat
  for +prefix: ConcretePath
  for tail: ConcretePath
  {overlap(root, key_path(append_path(prefix, tail)), root, key_path(prefix)) == True{} : Bool}

def canonical_place_prefix_reverse(root, prefix, tail):
  %nat_eq_reflexive(root) :
    {Bool.and(_, compare_path(key_path(append_path(prefix, tail)), key_path(prefix))) == True{} : Bool}
  prefix_keys_reverse(prefix, tail)

# The IDs 0 and 1 encode the two raw decimal spellings "0" and "00".
# Both raw spellings resolve to the concrete slot represented by Slot{0n}.
type ZeroSpelling is Data:
  SingleZero{}
  DoubleZero{}

def raw_key(spelling: ZeroSpelling) -> KeySelector:
  match spelling:
    case SingleZero{}:
      KeyField{0n}
    case DoubleZero{}:
      KeyField{1n}

def raw_address(spelling: ZeroSpelling) -> ConcreteSelector:
  match spelling:
    case SingleZero{}:
      Slot{0n}
    case DoubleZero{}:
      Slot{0n}

law raw_keys_compare_disjoint:
  {overlap(0n, KNext{raw_key(SingleZero{}), KEmpty{}},
           0n, KNext{raw_key(DoubleZero{}), KEmpty{}}) == False{} : Bool}

def raw_keys_compare_disjoint():
  {==}

law raw_addresses_equal:
  {raw_address(SingleZero{}) == raw_address(DoubleZero{}) : ConcreteSelector}

def raw_addresses_equal():
  {==}
