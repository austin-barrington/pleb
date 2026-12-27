import Base

# An independent check, at the level of values, of the facts the proof
# kernel's rules rest on (KernelRules.lean proves the rules themselves).
# Each law names the Lean theorem whose reasoning it mirrors.

type Ints is Data:
  Empty{}
  Cell{head: Nat, tail: Ints}

def pick(c: Bool, yes: Nat, no: Nat) -> Nat:
  match c:
    case True{}:
      yes
    case False{}:
      no

def pick_list(c: Bool, yes: Ints, no: Ints) -> Ints:
  match c:
    case True{}:
      yes
    case False{}:
      no

def append(xs: Ints, ys: Ints) -> Ints:
  match xs:
    case Empty{}:
      ys
    case Cell{+h, +t}:
      Cell{h, append(t, ys)}

def len(xs: Ints) -> Nat:
  match xs:
    case Empty{}:
      0n
    case Cell{+h, +t}:
      1n+len(t)

def sum(xs: Ints) -> Nat:
  match xs:
    case Empty{}:
      0n
    case Cell{+h, +t}:
      Nat.add(h, sum(t))

def keep(n: Nat) -> Bool:
  Nat.is_ne(n, 0n)

def filter(xs: Ints) -> Ints:
  match xs:
    case Empty{}:
      Empty{}
    case Cell{+h, +t}:
      pick_list(keep(h), Cell{h, filter(t)}, filter(t))

def insert(+x: Nat, xs: Ints) -> Ints:
  match xs:
    case Empty{}:
      Cell{x, Empty{}}
    case Cell{+h, +t}:
      pick_list(Nat.is_le(x, h), Cell{x, Cell{h, t}}, Cell{h, insert(x, t)})

def sort(xs: Ints) -> Ints:
  match xs:
    case Empty{}:
      Empty{}
    case Cell{+h, +t}:
      insert(h, sort(t))

# Logical operators (rep_and_false, rep_and_true, rep_or_true,
# rep_or_false): the right operand matters only when the left does not
# decide.
law and_false_left:
  for +r: Bool
  {Bool.and(False{}, r) == False{} : Bool}

def and_false_left(r):
  {==}

law and_true_left:
  for +r: Bool
  {Bool.and(True{}, r) == r : Bool}

def and_true_left(r):
  {==}

law or_true_left:
  for +r: Bool
  {Bool.or(True{}, r) == True{} : Bool}

def or_true_left(r):
  {==}

law or_false_left:
  for +r: Bool
  {Bool.or(False{}, r) == r : Bool}

def or_false_left(r):
  {==}

# `not` removes a double negation (notT_sound).
law not_not:
  for +b: Bool
  {Bool.not(Bool.not(b)) == b : Bool}

def not_not(b):
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# A conditional with equal branches is that branch (cond_sound).
law pick_same:
  for +c: Bool
  for +y: Nat
  {pick(c, y, y) == y : Nat}

def pick_same(c, y):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# A branch may assume its side of the condition (rep_ite, flow_ite,
# withFact_sound): `and` with the condition changes nothing in the yes
# branch, `and` with its negation nothing in the no branch.
law branch_assumes_condition:
  for +c: Bool
  for +y: Bool
  for +n: Bool
  {Bool.pick(Bool, c, Bool.and(c, y), Bool.and(Bool.not(c), n)) == Bool.pick(Bool, c, y, n) : Bool}

def branch_assumes_condition(c, y, n):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# Boolean cases cover every value when one guard is the negation of
# another (hold_bool_cases).
law guard_and_negation_cover:
  for +c: Bool
  {Bool.or(c, Bool.not(c)) == True{} : Bool}

def guard_and_negation_cover(c):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

# Equations chain in either direction (reach_sound).
law equation_symmetric:
  for +a: Nat
  for +b: Nat
  for e: {a == b : Nat}
  {b == a : Nat}

def equation_symmetric(a, b, e):
  %e : {_ == a : Nat}
  {==}

law equation_transitive:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  for ab: {a == b : Nat}
  for bc: {b == c : Nat}
  {a == c : Nat}

def equation_transitive(a, b, c, ab, bc):
  %bc : {a == _ : Nat}
  ab

# Integer addition commutes and reassociates (equal_sound's commutativity,
# arith_sound's reassociation).
law add_zero_right:
  for +n: Nat
  {n == Nat.add(n, 0n) : Nat}

def add_zero_right(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      %add_zero_right(p) : {1n+p == 1n+_ : Nat}
      {==}

law add_succ_right:
  for +a: Nat
  for +b: Nat
  {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}

def add_succ_right(a, b):
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ_right(p, b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

law add_comm:
  for +a: Nat
  for +b: Nat
  {Nat.add(b, a) == Nat.add(a, b) : Nat}

def add_comm(a, b):
  match a:
    case 0n:
      %add_zero_right(b) : {_ == b : Nat}
      {==}
    case 1n+p:
      %add_succ_right(b, p) : {_ == 1n+Nat.add(p, b) : Nat}
      %add_comm(p, b) : {1n+Nat.add(b, p) == 1n+_ : Nat}
      {==}

law add_assoc:
  for +a: Nat
  for +b: Nat
  for +c: Nat
  {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}

def add_assoc(a, b, c):
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_assoc(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

# The integer case split's replacements give back the value, and the
# predecessor is smaller (cover, hold_induct).
law successor_of_predecessor:
  for +p: Nat
  {1n+p == Nat.add(p, 1n) : Nat}

def successor_of_predecessor(p):
  %add_succ_right(p, 0n) : {1n+p == _ : Nat}
  %add_zero_right(p) : {1n+p == 1n+_ : Nat}
  {==}

law predecessor_smaller:
  for +n: Nat
  {Nat.is_lt(n, 1n+n) == True{} : Bool}

def predecessor_smaller(n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      predecessor_smaller(p)

# A list's tail is smaller (the induction measure for lists).
law tail_smaller:
  for +h: Nat
  for +t: Ints
  {Nat.is_lt(len(t), len(Cell{h, t})) == True{} : Bool}

def tail_smaller(h, t):
  predecessor_smaller(len(t))

# List `+` (append_sound): a literal list's cells move to the front.
law append_nil_left:
  for +ys: Ints
  {append(Empty{}, ys) == ys : Ints}

def append_nil_left(ys):
  {==}

law append_cons:
  for +h: Nat
  for +t: Ints
  for +ys: Ints
  {append(Cell{h, t}, ys) == Cell{h, append(t, ys)} : Ints}

def append_cons(h, t, ys):
  {==}

law append_nil_right:
  for +xs: Ints
  {xs == append(xs, Empty{}) : Ints}

def append_nil_right(xs):
  match xs:
    case Empty{}:
      {==}
    case Cell{+h, +t}:
      %append_nil_right(t) : {Cell{h, t} == Cell{h, _} : Ints}
      {==}

# `len` and `sum` fold a literal list cell by cell (listFold_sound).
law len_append:
  for +xs: Ints
  for +ys: Ints
  {Nat.add(len(xs), len(ys)) == len(append(xs, ys)) : Nat}

def len_append(xs, ys):
  match xs:
    case Empty{}:
      {==}
    case Cell{+h, +t}:
      %len_append(t, ys) : {1n+Nat.add(len(t), len(ys)) == 1n+_ : Nat}
      {==}

law sum_append:
  for +xs: Ints
  for +ys: Ints
  {Nat.add(sum(xs), sum(ys)) == sum(append(xs, ys)) : Nat}

def sum_append(xs, ys):
  match xs:
    case Empty{}:
      {==}
    case Cell{+h, +t}:
      %sum_append(t, ys) :
        {Nat.add(Nat.add(h, sum(t)), sum(ys)) == Nat.add(h, _) : Nat}
      %add_assoc(h, sum(t), sum(ys)) :
        {_ == Nat.add(h, Nat.add(sum(t), sum(ys))) : Nat}
      {==}

# `filter` on a literal list decides each cell (filterCons_sound, filt_cons).
law filter_cons:
  for +h: Nat
  for +t: Ints
  {filter(Cell{h, t}) == pick_list(keep(h), Cell{h, filter(t)}, filter(t)) : Ints}

def filter_cons(h, t):
  {==}

law append_pick:
  for +c: Bool
  for +h: Nat
  for +a: Ints
  for +b: Ints
  {append(pick_list(c, Cell{h, a}, a), b) == pick_list(c, Cell{h, append(a, b)}, append(a, b)) : Ints}

def append_pick(c, h, a, b):
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

law filter_append:
  for +xs: Ints
  for +ys: Ints
  {append(filter(xs), filter(ys)) == filter(append(xs, ys)) : Ints}

def filter_append(xs, ys):
  match xs:
    case Empty{}:
      {==}
    case Cell{+h, +t}:
      %filter_append(t, ys) :
        {append(filter(Cell{h, t}), filter(ys)) == pick_list(keep(h), Cell{h, _}, _) : Ints}
      %append_pick(keep(h), h, filter(t), filter(ys)) :
        {append(filter(Cell{h, t}), filter(ys)) == _ : Ints}
      {==}

# `sort_ints` on a literal list sorts it (sortInts_sound).
law sort_example:
  {sort(Cell{3n, Cell{1n, Cell{2n, Cell{1n, Empty{}}}}}) == Cell{1n, Cell{1n, Cell{2n, Cell{3n, Empty{}}}}} : Ints}

def sort_example():
  {==}

law sort_sorted_example:
  {sort(Cell{1n, Cell{2n, Cell{3n, Empty{}}}}) == Cell{1n, Cell{2n, Cell{3n, Empty{}}}} : Ints}

def sort_sorted_example():
  {==}

# Termination (S3). A capped loop ends by draining its work, by an error, or
# by its cap with work left, which the kernel reports as E203.
type Out is Data:
  Drained{}
  Failed{}
  Capped{}

# A loop doing one item of work per iteration.
def drain(xs: Ints, cap: Nat) -> Out:
  match xs:
    case Empty{}:
      Drained{}
    case Cell{+h, +t}:
      match cap:
        case 0n:
          Capped{}
        case 1n+c:
          drain(t, c)

# A cap above the work is never reached (run_ok_drained).
law drain_within_cap:
  for +xs: Ints
  for +extra: Nat
  {drain(xs, 1n+Nat.add(len(xs), extra)) == Drained{} : Out}

def drain_within_cap(xs, extra):
  match xs:
    case Empty{}:
      {==}
    case Cell{+h, +t}:
      drain_within_cap(t, extra)

# The worst case of a ticking loop: work never runs out, and each iteration
# ticks, failing (E203) when the fuel is spent.
def ticking(cap: Nat, fuel: Nat) -> Out:
  match cap:
    case 0n:
      Capped{}
    case 1n+c:
      match fuel:
        case 0n:
          Failed{}
        case 1n+f:
          ticking(c, f)

# Fuel, not the cap, ends a ticking loop whose cap exceeds its fuel
# (ticking_never_capped, kernel_ticking_loops).
law ticking_never_capped:
  for +fuel: Nat
  for +extra: Nat
  {ticking(1n+Nat.add(fuel, extra), fuel) == Failed{} : Out}

def ticking_never_capped(fuel, extra):
  match fuel:
    case 0n:
      {==}
    case 1n+f:
      ticking_never_capped(f, extra)
