import Base

# The checks of compiler/ownership.pleb as list scans, mirroring
# OwnershipFlow.lean. The analysis joins paths by taking unions, so its state
# holds every moved place and loan of each path, and more. Each law below shows
# a check that fails on a path's list still fails once more entries are added:
# the core of step_sound.

type KeySelector is Data:
  KeyField{identifier: Nat}
  AnyIndex{}

type KeyPath is Data:
  KEmpty{}
  KNext{selector: KeySelector, tail: KeyPath}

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

# ownership.pleb:130 overlaps
def overlap(left_root: Nat, left: KeyPath, right_root: Nat, right: KeyPath) -> Bool:
  Bool.and(Nat.is_eq(left_root, right_root), compare_path(left, right))

type Place is Data:
  Place{root: Nat, path: KeyPath}

type Places is Data:
  PNil{}
  PCons{head: Place, tail: Places}

def append_places(left: Places, right: Places) -> Places:
  match left:
    case PNil{}:
      right
    case PCons{head, tail}:
      PCons{head, append_places(tail, right)}

def place_overlap(a: Place, b: Place) -> Bool:
  match a b:
    case Place{ra, pa} Place{rb, pb}:
      overlap(ra, pa, rb, pb)

# ownership.pleb:1058 check_moved fails
def moved_hit(moved: Places, +target: Place) -> Bool:
  match moved:
    case PNil{}:
      False{}
    case PCons{head, tail}:
      Bool.or(place_overlap(head, target), moved_hit(tail, target))

type Pairs is Data:
  QNil{}
  QCons{holder: Nat, site: Nat, tail: Pairs}

def has_pair(pairs: Pairs, +holder: Nat, +site: Nat) -> Bool:
  match pairs:
    case QNil{}:
      False{}
    case QCons{h, s, tail}:
      Bool.or(Bool.and(Nat.is_eq(h, holder), Nat.is_eq(s, site)), has_pair(tail, holder, site))

# A loan with its holder: the analysis keeps loans by holder (ownership.pleb:27).
type Loan is Data:
  Loan{holder: Nat, root: Nat, path: KeyPath, mutable: Bool, site: Nat, ancestors: Pairs}

type Loans is Data:
  LNil{}
  LCons{head: Loan, tail: Loans}

def append_loans(left: Loans, right: Loans) -> Loans:
  match left:
    case LNil{}:
      right
    case LCons{head, tail}:
      LCons{head, append_loans(tail, right)}

type Ignore is Data:
  NoIgnore{}
  Ignored{holder: Nat}

def kept(ignore: Ignore, holder: Nat) -> Bool:
  match ignore:
    case NoIgnore{}:
      True{}
    case Ignored{h}:
      Bool.not(Nat.is_eq(h, holder))

# ownership.pleb:1069-1085: one live loan against a candidate. A loan held
# by the ignored holder, or one the candidate derives from, never conflicts.
def loan_conflicts(ignore: Ignore, ancestors: Pairs, cmut: Bool, croot: Nat, cpath: KeyPath,
    +holder: Nat, lroot: Nat, lpath: KeyPath, lmut: Bool, lsite: Nat) -> Bool:
  Bool.and(kept(ignore, holder),
    Bool.and(Bool.not(has_pair(ancestors, holder, lsite)),
      Bool.and(overlap(croot, cpath, lroot, lpath), Bool.or(cmut, lmut))))

def conflicts_with(ignore: Ignore, candidate: Loan, loan: Loan) -> Bool:
  match candidate loan:
    case Loan{ch, croot, cpath, cmut, csite, canc} Loan{lh, lroot, lpath, lmut, lsite, lanc}:
      loan_conflicts(ignore, canc, cmut, croot, cpath, lh, lroot, lpath, lmut, lsite)

# ownership.pleb:1069 conflicts fails
def conflict_hit(loans: Loans, +ignore: Ignore, +candidate: Loan) -> Bool:
  match loans:
    case LNil{}:
      False{}
    case LCons{head, tail}:
      Bool.or(conflicts_with(ignore, candidate, head), conflict_hit(tail, ignore, candidate))

def loan_mutable(loan: Loan) -> Bool:
  match loan:
    case Loan{h, root, path, mutable, site, ancestors}:
      mutable

# ownership.pleb:1092 E041: a parent loan is shared.
def shared_parent(parents: Loans) -> Bool:
  match parents:
    case LNil{}:
      False{}
    case LCons{head, tail}:
      Bool.or(Bool.not(loan_mutable(head)), shared_parent(tail))

# ownership.pleb:1199-1212 E033: another holder still borrows the owner.
def borrowed_by_other(loans: Loans, +owner: Nat) -> Bool:
  match loans:
    case LNil{}:
      False{}
    case LCons{head, tail}:
      match head:
        case Loan{h, root, path, mutable, site, ancestors}:
          Bool.or(Bool.and(Bool.not(Nat.is_eq(h, owner)), Nat.is_eq(root, owner)),
            borrowed_by_other(tail, owner))

def implies(left: Bool, right: Bool) -> Bool:
  match left:
    case True{}:
      right
    case False{}:
      True{}

law or_preserves_implication:
  for +head: Bool
  for +before: Bool
  for +after: Bool
  for proof: {implies(before, after) == True{} : Bool}
  {implies(Bool.or(head, before), Bool.or(head, after)) == True{} : Bool}

def or_preserves_implication(head, before, after, proof):
  match head:
    case False{}:
      proof
    case True{}:
      {==}

law implies_true:
  for +left: Bool
  {implies(left, True{}) == True{} : Bool}

def implies_true(left):
  match left:
    case False{}:
      {==}
    case True{}:
      {==}

law moved_hit_grows:
  for +moved: Places
  for +extra: Places
  for +target: Place
  {implies(moved_hit(moved, target), moved_hit(append_places(moved, extra), target)) == True{} : Bool}

def moved_hit_grows(moved, extra, target):
  match moved:
    case PNil{}:
      {==}
    case PCons{head, tail}:
      or_preserves_implication(place_overlap(head, target), moved_hit(tail, target),
        moved_hit(append_places(tail, extra), target), moved_hit_grows(tail, extra, target))

law conflict_hit_grows:
  for +loans: Loans
  for +extra: Loans
  for +ignore: Ignore
  for +candidate: Loan
  {implies(conflict_hit(loans, ignore, candidate),
           conflict_hit(append_loans(loans, extra), ignore, candidate)) == True{} : Bool}

def conflict_hit_grows(loans, extra, ignore, candidate):
  match loans:
    case LNil{}:
      {==}
    case LCons{head, tail}:
      or_preserves_implication(conflicts_with(ignore, candidate, head),
        conflict_hit(tail, ignore, candidate),
        conflict_hit(append_loans(tail, extra), ignore, candidate),
        conflict_hit_grows(tail, extra, ignore, candidate))

law shared_parent_grows:
  for +parents: Loans
  for +extra: Loans
  {implies(shared_parent(parents), shared_parent(append_loans(parents, extra))) == True{} : Bool}

def shared_parent_grows(parents, extra):
  match parents:
    case LNil{}:
      {==}
    case LCons{head, tail}:
      or_preserves_implication(Bool.not(loan_mutable(head)), shared_parent(tail),
        shared_parent(append_loans(tail, extra)), shared_parent_grows(tail, extra))

law borrowed_by_other_grows:
  for +loans: Loans
  for +extra: Loans
  for +owner: Nat
  {implies(borrowed_by_other(loans, owner),
           borrowed_by_other(append_loans(loans, extra), owner)) == True{} : Bool}

def borrowed_by_other_grows(loans, extra, owner):
  match loans:
    case LNil{}:
      {==}
    case LCons{head, tail}:
      match head:
        case Loan{h, root, path, mutable, site, ancestors}:
          or_preserves_implication(
            Bool.and(Bool.not(Nat.is_eq(h, owner)), Nat.is_eq(root, owner)),
            borrowed_by_other(tail, owner),
            borrowed_by_other(append_loans(tail, extra), owner),
            borrowed_by_other_grows(tail, extra, owner))

# ownership.pleb:1242-1248 any_mutable. Every loan of a holder has the
# holder's mutability, so any_mutable gives that mutability whenever the
# holder has a loan (anyMutable_of_uniform in OwnershipFlow.lean).
def any_mutable(loans: Loans) -> Bool:
  match loans:
    case LNil{}:
      False{}
    case LCons{head, tail}:
      Bool.or(loan_mutable(head), any_mutable(tail))

def all_shared(loans: Loans) -> Bool:
  match loans:
    case LNil{}:
      True{}
    case LCons{head, tail}:
      Bool.and(Bool.not(loan_mutable(head)), all_shared(tail))

def all_mutable(loans: Loans) -> Bool:
  match loans:
    case LNil{}:
      True{}
    case LCons{head, tail}:
      Bool.and(loan_mutable(head), all_mutable(tail))

law shared_holder_derives_shared:
  for +loans: Loans
  {implies(all_shared(loans), Bool.not(any_mutable(loans))) == True{} : Bool}

def shared_holder_derives_shared(loans):
  match loans:
    case LNil{}:
      {==}
    case LCons{head, tail}:
      match head:
        case Loan{h, root, path, mutable, site, ancestors}:
          match mutable:
            case True{}:
              {==}
            case False{}:
              shared_holder_derives_shared(tail)

law mutable_holder_derives_mutable:
  for head: Loan
  for tail: Loans
  {implies(all_mutable(LCons{head, tail}), any_mutable(LCons{head, tail})) == True{} : Bool}

def mutable_holder_derives_mutable(head, tail):
  match head:
    case Loan{h, root, path, mutable, site, ancestors}:
      match mutable:
        case True{}:
          implies_true(all_mutable(tail))
        case False{}:
          {==}

# ownership.pleb:1288-1298 merge. A join unions a holder's loans from both sides,
# and merge rejects a live holder with shared loans on one side and mutable
# ones on the other (E041). Unioning two all-shared or two all-mutable
# entries keeps one mutability, which is the Homog invariant in
# OwnershipWorklist.lean.
law implies_self:
  for +b: Bool
  {implies(b, b) == True{} : Bool}

def implies_self(b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

law shared_join_stays_shared:
  for +left: Loans
  for +right: Loans
  {implies(Bool.and(all_shared(left), all_shared(right)), all_shared(append_loans(left, right))) == True{} : Bool}

def shared_join_stays_shared(left, right):
  match left:
    case LNil{}:
      implies_self(all_shared(right))
    case LCons{head, tail}:
      match head:
        case Loan{h, root, path, mutable, site, ancestors}:
          match mutable:
            case True{}:
              {==}
            case False{}:
              shared_join_stays_shared(tail, right)

law mutable_join_stays_mutable:
  for +left: Loans
  for +right: Loans
  {implies(Bool.and(all_mutable(left), all_mutable(right)), all_mutable(append_loans(left, right))) == True{} : Bool}

def mutable_join_stays_mutable(left, right):
  match left:
    case LNil{}:
      implies_self(all_mutable(right))
    case LCons{head, tail}:
      match head:
        case Loan{h, root, path, mutable, site, ancestors}:
          match mutable:
            case True{}:
              mutable_join_stays_mutable(tail, right)
            case False{}:
              {==}

# ownership.pleb:112 field_key. A tuple selector is spelled with some leading
# zeros before its index's digits; the key keeps only the index.
type Selector is Data:
  Spelled{zeros: Nat, index: Nat}

def field_key(selector: Selector) -> KeySelector:
  match selector:
    case Spelled{zeros, index}:
      KeyField{index}

law nat_eq_reflexive:
  for +n: Nat
  {True{} == Nat.is_eq(n, n) : Bool}

def nat_eq_reflexive(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      nat_eq_reflexive(p)

# Two spellings of one slot, such as pair.0 and pair.00, now overlap, so a
# second &mut borrow of the slot conflicts with the first (S1).
law spellings_of_one_slot_overlap:
  for left_zeros: Nat
  for right_zeros: Nat
  for +index: Nat
  {overlap(0n, KNext{field_key(Spelled{left_zeros, index}), KEmpty{}},
           0n, KNext{field_key(Spelled{right_zeros, index}), KEmpty{}}) == True{} : Bool}

def spellings_of_one_slot_overlap(left_zeros, right_zeros, index):
  %nat_eq_reflexive(index) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

law selector_alias_conflicts:
  {conflict_hit(LCons{Loan{1n, 0n, KNext{field_key(Spelled{0n, 0n}), KEmpty{}}, True{}, 5n, QNil{}}, LNil{}},
                NoIgnore{},
                Loan{2n, 0n, KNext{field_key(Spelled{1n, 0n}), KEmpty{}}, True{}, 7n, QNil{}}) == True{} : Bool}

def selector_alias_conflicts():
  {==}
