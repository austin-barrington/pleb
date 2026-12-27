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

def same_slot(left: ConcreteSelector, right: ConcreteSelector) -> Bool:
  match left right:
    case Slot{a} Slot{b}:
      Nat.is_eq(a, b)
    case Offset{a} Offset{b}:
      Nat.is_eq(a, b)
    case Slot{a} Offset{b}:
      False{}
    case Offset{a} Slot{b}:
      False{}

def covers_path(writer: ConcretePath, old: ConcretePath) -> Bool:
  match writer old:
    case CEmpty{} _:
      True{}
    case CNext{a, writer_tail} CEmpty{}:
      False{}
    case CNext{a, writer_tail} CNext{b, old_tail}:
      Bool.and(same_slot(a, b), covers_path(writer_tail, old_tail))

def named_same(writer: KeySelector, old: KeySelector) -> Bool:
  match writer old:
    case KeyField{a} KeyField{b}:
      Nat.is_eq(a, b)
    case KeyField{a} AnyIndex{}:
      False{}
    case AnyIndex{} KeyField{b}:
      False{}
    case AnyIndex{} AnyIndex{}:
      False{}

def contains_path(writer: KeyPath, old: KeyPath) -> Bool:
  match writer old:
    case KEmpty{} _:
      True{}
    case KNext{a, writer_tail} KEmpty{}:
      False{}
    case KNext{a, writer_tail} KNext{b, old_tail}:
      Bool.and(named_same(a, b), contains_path(writer_tail, old_tail))

def implies(left: Bool, right: Bool) -> Bool:
  match left:
    case True{}:
      right
    case False{}:
      True{}

law and_preserves_implication:
  for +head: Bool
  for +before: Bool
  for +after: Bool
  for proof: {implies(before, after) == True{} : Bool}
  {implies(Bool.and(head, before), Bool.and(head, after)) == True{} : Bool}

def and_preserves_implication(head, before, after, proof):
  match head:
    case False{}:
      {==}
    case True{}:
      proof

law containment_is_sound:
  for +writer: ConcretePath
  for +old: ConcretePath
  {implies(contains_path(key_path(writer), key_path(old)), covers_path(writer, old)) == True{} : Bool}

def containment_is_sound(writer, old):
  match writer old:
    case CEmpty{} _:
      {==}
    case CNext{a, writer_tail} CEmpty{}:
      {==}
    case CNext{Slot{left}, writer_tail} CNext{Slot{right}, old_tail}:
      and_preserves_implication(Nat.is_eq(left, right),
        contains_path(key_path(writer_tail), key_path(old_tail)),
        covers_path(writer_tail, old_tail),
        containment_is_sound(writer_tail, old_tail))
    case CNext{Slot{left}, writer_tail} CNext{Offset{right}, old_tail}:
      {==}
    case CNext{Offset{left}, writer_tail} CNext{Slot{right}, old_tail}:
      {==}
    case CNext{Offset{left}, writer_tail} CNext{Offset{right}, old_tail}:
      {==}

def covers_place(writer_root: Nat, writer: ConcretePath, old_root: Nat, old: ConcretePath) -> Bool:
  Bool.and(Nat.is_eq(writer_root, old_root), covers_path(writer, old))

def clears_marker(writer_root: Nat, writer: ConcretePath, old_root: Nat, old: ConcretePath) -> Bool:
  Bool.and(Nat.is_eq(writer_root, old_root), contains_path(key_path(writer), key_path(old)))

law place_containment_is_sound:
  for +writer_root: Nat
  for +writer: ConcretePath
  for +old_root: Nat
  for +old: ConcretePath
  {implies(clears_marker(writer_root, writer, old_root, old),
           covers_place(writer_root, writer, old_root, old)) == True{} : Bool}

def place_containment_is_sound(writer_root, writer, old_root, old):
  and_preserves_implication(Nat.is_eq(writer_root, old_root),
    contains_path(key_path(writer), key_path(old)), covers_path(writer, old),
    containment_is_sound(writer, old))

law contraposition:
  for +a: Bool
  for +b: Bool
  for proof: {implies(a, b) == True{} : Bool}
  {implies(Bool.not(b), Bool.not(a)) == True{} : Bool}

def contraposition(a, b, proof):
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      proof
    case True{} True{}:
      {==}

law uncleared_marker_persists:
  for +writer_root: Nat
  for +writer: ConcretePath
  for +old_root: Nat
  for +old: ConcretePath
  {implies(Bool.not(covers_place(writer_root, writer, old_root, old)),
           Bool.not(clears_marker(writer_root, writer, old_root, old))) == True{} : Bool}

def uncleared_marker_persists(writer_root, writer, old_root, old):
  contraposition(clears_marker(writer_root, writer, old_root, old),
    covers_place(writer_root, writer, old_root, old),
    place_containment_is_sound(writer_root, writer, old_root, old))

law containing_list_clears_unknown_element:
  for offset: Nat
  {clears_marker(0n, CNext{Slot{1n}, CEmpty{}},
                0n, CNext{Slot{1n}, CNext{Offset{offset}, CEmpty{}}}) == True{} : Bool}

def containing_list_clears_unknown_element(offset):
  {==}

law index_write_keeps_index_marker:
  for writer_offset: Nat
  for old_offset: Nat
  {clears_marker(0n, CNext{Offset{writer_offset}, CEmpty{}},
                0n, CNext{Offset{old_offset}, CEmpty{}}) == False{} : Bool}

def index_write_keeps_index_marker(writer_offset, old_offset):
  {==}
