import Base

# This independent adapter uses PairAtom as the binary operator's result.
# It is deliberately asymmetric so reversing the operands is observable.
type Value is Data:
  AtomNumber{value: Nat}
  PairAtom{left: Value, right: Value}

type Values is Data:
  NoValue{}
  HaveValue{value: Value, older: Values}

type Pending is Data:
  NoJob{}
  HaveJob{id: Nat, finish: Bool, older: Pending}

type Node is Data:
  LeafNode{value: Value}
  GroupNode{child: Nat}
  BinaryNode{left: Nat, right: Nat}
  InvalidNode{}

type Advance is Data:
  WorkNext{pending: Pending, values: Values}
  StepRejected{}

type Outcome is Data:
  Yielded{unused: Nat, values: Values}
  RunRejected{}
  RunExhausted{}

def arena(id: Nat) -> Node:
  match id:
    case 0n:
      GroupNode{1n}
    case 1n+tail:
      match tail:
        case 0n:
          BinaryNode{2n, 3n}
        case 1n+tail:
          match tail:
            case 0n:
              LeafNode{AtomNumber{42n}}
            case 1n+tail:
              match tail:
                case 0n:
                  LeafNode{AtomNumber{99n}}
                case 1n+tail:
                  InvalidNode{}

def merge_top(pending: Pending, values: Values) -> Advance:
  match values:
    case NoValue{}:
      StepRejected{}
    case HaveValue{right, HaveValue{left, older}}:
      WorkNext{pending, HaveValue{PairAtom{left, right}, older}}
    case HaveValue{right, NoValue{}}:
      StepRejected{}

def binary_step(finish: Bool, id: Nat, left: Nat, right: Nat,
                pending: Pending, values: Values) -> Advance:
  match finish:
    case False{}:
      WorkNext{HaveJob{left, False{}, HaveJob{right, False{}, HaveJob{id, True{}, pending}}}, values}
    case True{}:
      merge_top(pending, values)

def dispatch(node: Node, id: Nat, finish: Bool, pending: Pending, values: Values) -> Advance:
  match node:
    case LeafNode{value}:
      WorkNext{pending, HaveValue{value, values}}
    case GroupNode{child}:
      WorkNext{HaveJob{child, False{}, pending}, values}
    case BinaryNode{left, right}:
      binary_step(finish, id, left, right, pending, values)
    case InvalidNode{}:
      StepRejected{}

def drive(fuel: Nat, state: Advance) -> Outcome:
  match fuel state:
    case _ StepRejected{}:
      RunRejected{}
    case 0n WorkNext{NoJob{}, stack}:
      Yielded{0n, stack}
    case 0n WorkNext{HaveJob{id, finish, older}, stack}:
      RunExhausted{}
    case 1n+unused WorkNext{NoJob{}, stack}:
      Yielded{1n+unused, stack}
    case 1n+remaining WorkNext{HaveJob{+id, finish, older}, stack}:
      drive(remaining, dispatch(arena(id), id, finish, older, stack))

def run(fuel: Nat, pending: Pending, stack: Values) -> Outcome:
  drive(fuel, WorkNext{pending, stack})

law binary_schedules_left_first:
  for +id: Nat
  for +left: Nat
  for +right: Nat
  for +pending: Pending
  for +values: Values
  {dispatch(BinaryNode{left, right}, id, False{}, pending, values) ==
   WorkNext{HaveJob{left, False{}, HaveJob{right, False{}, HaveJob{id, True{}, pending}}}, values} : Advance}

def binary_schedules_left_first(id, left, right, pending, values):
  {==}

law finish_uses_operands_in_source_order:
  for +pending: Pending
  for +left: Value
  for +right: Value
  for +older: Values
  {merge_top(pending, HaveValue{right, HaveValue{left, older}}) ==
   WorkNext{pending, HaveValue{PairAtom{left, right}, older}} : Advance}

def finish_uses_operands_in_source_order(pending, left, right, older):
  {==}

law group_only_schedules_child:
  for +id: Nat
  for +child: Nat
  for +pending: Pending
  for +values: Values
  {dispatch(GroupNode{child}, id, False{}, pending, values) ==
   WorkNext{HaveJob{child, False{}, pending}, values} : Advance}

def group_only_schedules_child(id, child, pending, values):
  {==}

law exact_budget_produces_ordered_pair:
  for +older: Values
  {run(5n, HaveJob{0n, False{}, NoJob{}}, older) ==
   Yielded{0n, HaveValue{PairAtom{AtomNumber{42n}, AtomNumber{99n}}, older}} : Outcome}

def exact_budget_produces_ordered_pair(older):
  {==}

law one_pop_short_exhausts:
  for older: Values
  {run(4n, HaveJob{0n, False{}, NoJob{}}, older) == RunExhausted{} : Outcome}

def one_pop_short_exhausts(older):
  {==}
