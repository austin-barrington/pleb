import Base

# A sequence of resolved record/tuple slots or concrete list cells.
# Bounds resolution is modeled by an absent lookup.
type Slots is Data:
  EndSlots{}
  SlotItem{value: Nat, tail: Slots}

type Sought is Data:
  NotInBounds{}
  SlotFound{value: Nat}

def read_slot(index: Nat, slots: Slots) -> Sought:
  match index slots:
    case _ EndSlots{}:
      NotInBounds{}
    case 0n SlotItem{value, tail}:
      SlotFound{value}
    case 1n+offset SlotItem{value, tail}:
      read_slot(offset, tail)

def update_slot(index: Nat, slots: Slots, replacement: Nat) -> Slots:
  match index slots:
    case _ EndSlots{}:
      EndSlots{}
    case 0n SlotItem{value, tail}:
      SlotItem{replacement, tail}
    case 1n+offset SlotItem{value, tail}:
      SlotItem{value, update_slot(offset, tail, replacement)}

def expected_lookup(previous: Sought, selected: Bool, replacement: Nat) -> Sought:
  match previous selected:
    case NotInBounds{} _:
      NotInBounds{}
    case SlotFound{value} False{}:
      SlotFound{value}
    case SlotFound{value} True{}:
      SlotFound{replacement}

law unchanged_nonzero:
  for +observed: Nat
  for +slots: Slots
  for +replacement: Nat
  {read_slot(observed, slots) ==
   expected_lookup(read_slot(observed, slots), False{}, replacement) : Sought}

def unchanged_nonzero(observed, slots, replacement):
  match observed slots:
    case _ EndSlots{}:
      {==}
    case 0n SlotItem{value, tail}:
      {==}
    case 1n+offset SlotItem{value, tail}:
      unchanged_nonzero(offset, tail, replacement)

law slot_update_lookup:
  for +written: Nat
  for +observed: Nat
  for +slots: Slots
  for +replacement: Nat
  {read_slot(observed, update_slot(written, slots, replacement)) ==
   expected_lookup(read_slot(observed, slots), Nat.is_eq(written, observed), replacement) : Sought}

def slot_update_lookup(written, observed, slots, replacement):
  match written observed slots:
    case _ _ EndSlots{}:
      {==}
    case 0n 0n SlotItem{value, tail}:
      {==}
    case 0n 1n+later SlotItem{value, tail}:
      unchanged_nonzero(later, tail, replacement)
    case 1n+later 0n SlotItem{value, tail}:
      {==}
    case 1n+target 1n+other SlotItem{value, tail}:
      slot_update_lookup(target, other, tail, replacement)
