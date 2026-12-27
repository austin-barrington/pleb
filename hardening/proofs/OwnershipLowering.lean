import OwnershipFlow

set_option warningAsError true

/-!
# Lowering produces the program's operations in evaluation order (S1)

`analyze_sound` in `OwnershipWorklist.lean` proves that every path through an
accepted operation graph is safe. This file closes the gap between that graph
and the program: every run of a function body performs the operations along
some walk of the graph `ownership.pleb` builds for it.

* `Expr`, `Simple` and `Stmt` are the language as lowering sees it, with
  names resolved to variable ids, so each binding has its own id, as
  `declare` gives it. Expressions cover places with index expressions,
  projections and indexes of temporaries, borrows, operators, short-circuit
  `&&` and `||`, tuples, lists, struct and map literals, `if` expressions,
  `case`, and calls with method receivers and reference arguments.
  Statements cover bindings and binding groups, reference bindings and
  reassignment, assignment, expression statements, `if`, all three `for`
  forms with their `init` and `post` statements, `break`, `continue` and
  `return`.
* `lowerE`, `lowerSimple`, `lowerStmt`, `lowerStmts` and `lowerBlock` follow
  the task machine in `lower` (ownership.pleb:548-1031) as structural
  recursion: each case cites the actions it follows. Tasks run last pushed
  first, so each case lists the pieces in the order they run. The builder `B`
  follows `new_node`, `link` and `emit` (ownership.pleb:382-411).
* `ExecE`, `ExecSimple`, `ExecS`, `ExecSeq`, `ExecB` and `ExecL` are the
  execution semantics, in the order the generated code runs: a temporary
  base before its index, a receiver before the arguments, arguments left to
  right, the right operand of `&&` and `||` only on one branch. They record
  the moves, borrows, accesses and uses a run performs, rebinding, and the
  end of each variable when its scope closes. Branches, `case` arms and loop
  exits are chosen freely, so this covers every run whatever the values. A
  run may stop at any point (`Outcome.stop`), which covers prefixes of runs
  that never end.

`lowered_runs_walk` proves that each run's operations are the operations
along a walk from the entry of the lowered graph.

The channel operations `close`, `send` and `assume-open` are `nop` in the
model (OwnershipFlow.lean), so they add nothing to a walk and are left out
here. `init` and `post` statements are simple statements, as the parser
gives them.
-/

namespace PlebOwnership

open Classical

noncomputable section

/-! ## Expressions (ownership.pleb:779-1026) -/

mutual

inductive Expr where
  /-- A literal, or a name that is not a local, such as a function: no operation. -/
  | lit
  /-- A projection of a local (`place`, `value-place`): its index
  expressions, innermost first, then the access, or a transfer into the
  destination. -/
  | place (v : Var) (p : Selectors) (ix : Exprs)
  /-- `e.f` where `e` is a temporary: the base, moved. -/
  | proj (e : Expr)
  /-- `e[i]` where `e` is a temporary: the base, moved, then the index. -/
  | index (e i : Expr)
  /-- `&v.p` or `&mut v.p` (`borrow-place`): into the destination, or a
  temporary holder that is used at once. -/
  | borrow (v : Var) (p : Selectors) (ix : Exprs) (m : Bool) (tmp : Var)
  | unary (e : Expr)
  | binary (a b : Expr)
  /-- `a && b` or `a || b`. -/
  | logic (a b : Expr)
  /-- Tuples, lists and binding groups, and struct values and map keys and
  values in entry order: each moved. -/
  | tuple (es : Exprs)
  | ifx (c t f : Expr)
  | case (s : Expr) (arms : Arms)
  | call (r : Recv) (args : Args)

inductive Exprs where
  | nil
  | cons (e : Expr) (es : Exprs)

/-- `case` arms: the names a pattern binds and the arm's value, or an arm
with no value. -/
inductive Arms where
  | nil
  | arm (bs : List Var) (e : Expr) (rest : Arms)
  | bare (rest : Arms)

/-- The callee: a function, a method on a local place, borrowed into a
receiver holder, or a method on a temporary. -/
inductive Recv where
  | fn (e : Expr)
  | known (v : Var) (p : Selectors) (ix : Exprs) (m : Bool) (tmp : Var)
  | temp (e : Expr)

/-- Arguments: one of reference type goes into its own holder; others move. -/
inductive Args where
  | nil
  | ref (d : Var) (e : Expr) (rest : Args)
  | val (e : Expr) (rest : Args)

end

/-- ownership.pleb:851-866: a place's access, or with a destination a
transfer of the whole variable. -/
def placeOp (v : Var) (p : Selectors) (k : Access) : Option Var → Op
  | some r => .transfer v r (decide (k = .move))
  | none => .access v p k

/-- ownership.pleb:867-880. -/
def borrowOps (v : Var) (p : Selectors) (m : Bool) (t : Var) : Option Var → List Op
  | some r => [.borrow v p r m]
  | none => [.borrow v p t m, .use t]

/-- The holders a call uses once its arguments are in (ownership.pleb:1009-1013). -/
def recvRefs : Recv → List Var
  | .known _ _ _ _ t => [t]
  | _ => []

def argRefs : Args → List Var
  | .nil => []
  | .ref d _ rest => d :: argRefs rest
  | .val _ rest => argRefs rest

/-- The ends of variables, innermost first (`close_to`, ownership.pleb:426). -/
def fin (vs : List Var) : List Op := vs.map .finish

/-! ## The graph builder (ownership.pleb:382-411) -/

structure B where
  op : Nat → Op
  succ : Nat → List Nat
  size : Nat
  cur : Option Nat

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun i => if i = k then v else f i

/-- `new_node`: the new node is `b.size`. -/
def B.newNode (b : B) (o : Op) : B :=
  { b with op := upd b.op b.size o, size := b.size + 1 }

/-- `link`: an edge from the current node, if there is one. -/
def B.link (b : B) (t : Nat) : B :=
  match b.cur with
  | none => b
  | some c => { b with succ := upd b.succ c (b.succ c ++ [t]) }

/-- `emit`: a new node after the current one, which becomes current. -/
def B.emit (b : B) (o : Op) : B :=
  match b.cur with
  | none => b
  | some _ => { (b.newNode o).link b.size with cur := some b.size }

def B.emitAll (b : B) : List Op → B
  | [] => b
  | o :: os => (b.emit o).emitAll os

def B.setCur (b : B) (c : Option Nat) : B := { b with cur := c }

/-- ownership.pleb:713-723 `loop-head`: the head, next and end nodes, an edge
from the current node to the head, and the head current. -/
def B.loopStart (b : B) : B :=
  ((((b.newNode .nop).newNode .nop).newNode .nop).link b.size).setCur (some b.size)

/-! ## Lowering expressions -/

mutual

def lowerE : Expr → Access → Option Var → B → B
  | .lit, _, _, b => b
  -- `place` then `value-place` (ownership.pleb:457-473, 833-866).
  | .place v p ix, k, d, b => (lowerEs ix .read b).emitAll [placeOp v p k d]
  -- ownership.pleb:787-790: the base, then the index.
  | .proj e, _, _, b => lowerE e .move none b
  | .index e i, _, _, b => lowerE i .read none (lowerE e .move none b)
  -- `place` then `borrow-place` (ownership.pleb:791-793, 867-880).
  | .borrow v p ix m t, _, d, b => (lowerEs ix .read b).emitAll (borrowOps v p m t d)
  | .unary e, _, _, b => lowerE e .read none b
  | .binary x y, _, _, b => lowerE y .read none (lowerE x .read none b)
  -- `binary-right` and `binary-join` (ownership.pleb:881-899): an edge to
  -- the join from after each operand.
  | .logic x y, _, _, b =>
      let b1 := lowerE x .read none b
      let b2 := lowerE y .read none b1
      ((((b2.newNode .nop).link b2.size).setCur b1.cur).link b2.size).setCur (some b2.size)
  | .tuple es, _, _, b => lowerEs es .move b
  -- `ifx-branch`, `ifx-no` and `ifx-end` (ownership.pleb:900-925).
  | .ifx c t f, k, d, b =>
      let b1 := lowerE c .read none b
      let b2 := lowerE t k d (b1.newNode .nop)
      let b3 := lowerE f k d ((b2.link b1.size).setCur b1.cur)
      (b3.link b1.size).setCur (some b1.size)
  -- `case-branch` (ownership.pleb:926-932), then the arms.
  | .case s arms, k, d, b =>
      let b1 := lowerE s .move none b
      (lowerArms arms k d b1.cur b1.size (b1.newNode .nop)).setCur (some b1.size)
  -- `call`, `receiver-place` and `call-arguments` (ownership.pleb:817-832,
  -- 973-1026): the callee or receiver, the arguments, then a use of each
  -- reference holder.
  | .call r args, _, _, b =>
      (lowerArgs args (lowerRecv r b)).emitAll ((recvRefs r ++ argRefs args).map .use)

def lowerEs : Exprs → Access → B → B
  | .nil, _, b => b
  | .cons e es, k, b => lowerEs es k (lowerE e k none b)

/-- `case-arm` and `case-arm-end` (ownership.pleb:933-972): each arm starts
at the branch node in its own scope, resets the names it binds, and ends
them before the edge to the join. -/
def lowerArms : Arms → Access → Option Var → Option Nat → Nat → B → B
  | .nil, _, _, _, _, b => b
  | .arm bs e rest, k, d, br, join, b =>
      lowerArms rest k d br join
        (((lowerE e k d ((b.setCur br).emitAll (bs.map .reset))).emitAll (fin bs.reverse)).link join)
  | .bare rest, k, d, br, join, b => lowerArms rest k d br join ((b.setCur br).link join)

def lowerRecv : Recv → B → B
  | .fn e, b => lowerE e .read none b
  | .known v p ix m t, b => (lowerEs ix .read b).emitAll [.borrow v p t m]
  | .temp e, b => lowerE e .read none b

def lowerArgs : Args → B → B
  | .nil, b => b
  | .ref d e rest, b => lowerArgs rest (lowerE e .read (some d) b)
  | .val e rest, b => lowerArgs rest (lowerE e .move none b)

end

/-! ## Statements -/

/-- Statements without blocks; also the `init` and `post` of a `for`. -/
inductive Simple where
  /-- `x := e`, `a, b := e` or `x: T` (`bind-declare`): the value, then each
  name declared and reset. -/
  | bind (xs : List Var) (e : Expr)
  /-- `r := e` for a reference (`bind-reference`): the value into the new holder. -/
  | bindRef (r : Var) (e : Expr)
  /-- `r = e` for a reference variable: the value into the holder. -/
  | assignRef (r : Var) (e : Expr)
  /-- `t = e`: the value, then the target with write access. -/
  | assign (t e : Expr)
  | expr (e : Expr)

/-- The variables a simple statement declares, newest first. -/
def Simple.decl : Simple → List Var
  | .bind xs _ => xs.reverse
  | .bindRef r _ => [r]
  | _ => []

/-- ownership.pleb:589-624, 655-666. -/
def lowerSimple : Simple → B → B
  | .bind xs e, b => (lowerE e .move none b).emitAll (xs.map .reset)
  | .bindRef r e, b => lowerE e .move (some r) b
  | .assignRef r e, b => lowerE e .move (some r) b
  | .assign t e, b => lowerE t .write none (lowerE e .move none b)
  | .expr e, b => lowerE e .read none b

/-- How a `for` loop tests: a condition or none, or a range with the names
it binds. -/
inductive Head where
  | cond (c : Option Expr)
  | range (e : Expr) (k : Access) (names : List Var)

def Head.decl : Head → List Var
  | .cond _ => []
  | .range _ _ ns => ns.reverse

def optDecl : Option Simple → List Var
  | none => []
  | some s => s.decl

/-- The loop scope's variables when it closes, newest first. -/
def loopDecl (init : Option Simple) (h : Head) (post : Option Simple) : List Var :=
  optDecl post ++ h.decl ++ optDecl init

def lowerOpt : Option Simple → B → B
  | none, b => b
  | some s, b => lowerSimple s b

/-- ownership.pleb:628-638, 708-712: a range is evaluated before the head. -/
def lowerPre : Head → B → B
  | .cond _, b => b
  | .range e k _, b => lowerE e k none b

/-- ownership.pleb:713-749: from the head, the condition and its edge to the
end node, or for a range the edge to the end and the names' resets. -/
def lowerTest : Head → Nat → B → B
  | .cond none, _, b => b
  | .cond (some e), stop, b => (lowerE e .read none b).link stop
  | .range _ _ ns, stop, b => (b.link stop).emitAll (ns.map .reset)

inductive Stmt where
  | simple (s : Simple)
  | ite (c : Expr) (t f : List Stmt)
  | loop (init : Option Simple) (h : Head) (post : Option Simple) (body : List Stmt)
  | brk
  | cont
  | ret (e : Expr)

/-- The variables a statement declares in its scope, newest first. -/
def declOf : Stmt → List Var
  | .simple s => s.decl
  | _ => []

/-- The innermost loop's `break` and `continue` targets, and the variables of
the scopes between the current block and the loop body, innermost first. -/
structure Ctx where
  loop : Option (Nat × Nat)
  pending : List Var

mutual

/-- One statement (`stmt` and the actions it schedules). `decl` holds the
variables declared so far in the current scope, newest first. -/
def lowerStmt (ctx : Ctx) (decl : List Var) : Stmt → B → B × List Var
  | .simple s, b => (lowerSimple s b, s.decl ++ decl)
  -- ownership.pleb:625-627, 671-707: condition, then-block, else-block, join.
  | .ite c t f, b =>
      let b1 := lowerE c .read none b
      let join := b1.size
      let ctx' : Ctx := ⟨ctx.loop, decl ++ ctx.pending⟩
      let b3 := lowerBlock ctx' t (b1.newNode .nop)
      let b5 := lowerBlock ctx' f ((b3.link join).setCur b1.cur)
      (((b5.link join).setCur (some join)), decl)
  -- ownership.pleb:628-638, 708-768: the loop scope; `init`, the range,
  -- head, next and end nodes; the test, the body and the edge to next;
  -- `post`, the edge back to the head; then the loop scope's ends at the end
  -- node.
  | .loop init h post body, b =>
      let b1 := lowerPre h (lowerOpt init b)
      let b6 := lowerBlock ⟨some (b1.size + 2, b1.size + 1), []⟩ body
        (lowerTest h (b1.size + 2) b1.loopStart)
      let b7 := lowerOpt post ((b6.link (b1.size + 1)).setCur (some (b1.size + 1)))
      (((b7.link b1.size).setCur (some (b1.size + 2))).emitAll (fin (loopDecl init h post)), decl)
  -- ownership.pleb:644-653: end the scopes inside the loop, then jump.
  | .brk, b =>
      match ctx.loop with
      | some (e, _) => (((b.emitAll (fin (decl ++ ctx.pending))).link e).setCur none, decl)
      | none => (b, decl)
  | .cont, b =>
      match ctx.loop with
      | some (_, n) => (((b.emitAll (fin (decl ++ ctx.pending))).link n).setCur none, decl)
      | none => (b, decl)
  -- ownership.pleb:639-643, 667-670: the values, then no successor.
  | .ret e, b => ((lowerE e .move none b).setCur none, decl)

/-- `stmts` (ownership.pleb:562-570): stop once there is no current node. -/
def lowerStmts (ctx : Ctx) (decl : List Var) : List Stmt → B → B × List Var
  | [], b => (b, decl)
  | s :: ss, b =>
      match b.cur with
      | none => (b, decl)
      | some _ =>
          let r := lowerStmt ctx decl s b
          lowerStmts ctx r.2 ss r.1

/-- `block` and `block-end` (ownership.pleb:571-580): a scope whose variables
end when it closes. -/
def lowerBlock (ctx : Ctx) (ss : List Stmt) (b : B) : B :=
  let r := lowerStmts ctx [] ss b
  r.1.emitAll (fin r.2)

end

/-- The body of a lowered loop, from its test. -/
def loopBody (h : Head) (body : List Stmt) (b1 : B) : B :=
  lowerBlock ⟨some (b1.size + 2, b1.size + 1), []⟩ body (lowerTest h (b1.size + 2) b1.loopStart)

/-- The loop through `post`. -/
def loopPost (h : Head) (post : Option Simple) (body : List Stmt) (b1 : B) : B :=
  lowerOpt post (((loopBody h body b1).link (b1.size + 1)).setCur (some (b1.size + 1)))

/-- The loop up to the end node, before the loop scope closes. -/
def loopCore (h : Head) (post : Option Simple) (body : List Stmt) (b1 : B) : B :=
  ((loopPost h post body b1).link b1.size).setCur (some (b1.size + 2))

theorem lowerStmt_loop (ctx : Ctx) (decl : List Var) (init : Option Simple) (h : Head)
    (post : Option Simple) (body : List Stmt) (b : B) :
    lowerStmt ctx decl (.loop init h post body) b =
      ((loopCore h post body (lowerPre h (lowerOpt init b))).emitAll (fin (loopDecl init h post)), decl) := by
  simp only [lowerStmt, loopCore, loopPost, loopBody]

/-! ## Execution -/

mutual

inductive ExecE : Expr → Access → Option Var → List Op → Prop where
  | lit (k : Access) (d : Option Var) : ExecE .lit k d []
  | place {v : Var} {p : Selectors} {ix : Exprs} {k : Access} {d : Option Var} {tr : List Op} :
      ExecEs ix .read tr → ExecE (.place v p ix) k d (tr ++ [placeOp v p k d])
  | proj {e : Expr} {k : Access} {d : Option Var} {tr : List Op} :
      ExecE e .move none tr → ExecE (.proj e) k d tr
  | index {e i : Expr} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE e .move none tr → ExecE i .read none tr' → ExecE (.index e i) k d (tr ++ tr')
  | borrow {v : Var} {p : Selectors} {ix : Exprs} {m : Bool} {t : Var} {k : Access}
      {d : Option Var} {tr : List Op} :
      ExecEs ix .read tr → ExecE (.borrow v p ix m t) k d (tr ++ borrowOps v p m t d)
  | unary {e : Expr} {k : Access} {d : Option Var} {tr : List Op} :
      ExecE e .read none tr → ExecE (.unary e) k d tr
  | binary {x y : Expr} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE x .read none tr → ExecE y .read none tr' → ExecE (.binary x y) k d (tr ++ tr')
  | logicBoth {x y : Expr} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE x .read none tr → ExecE y .read none tr' → ExecE (.logic x y) k d (tr ++ tr')
  | logicShort {x y : Expr} {k : Access} {d : Option Var} {tr : List Op} :
      ExecE x .read none tr → ExecE (.logic x y) k d tr
  | tuple {es : Exprs} {k : Access} {d : Option Var} {tr : List Op} :
      ExecEs es .move tr → ExecE (.tuple es) k d tr
  | ifxT {c t f : Expr} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE c .read none tr → ExecE t k d tr' → ExecE (.ifx c t f) k d (tr ++ tr')
  | ifxF {c t f : Expr} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE c .read none tr → ExecE f k d tr' → ExecE (.ifx c t f) k d (tr ++ tr')
  | case {s : Expr} {arms : Arms} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecE s .move none tr → ExecArms arms k d tr' → ExecE (.case s arms) k d (tr ++ tr')
  | call {r : Recv} {args : Args} {k : Access} {d : Option Var} {tr tr' : List Op} :
      ExecRecv r tr → ExecArgs args tr' →
      ExecE (.call r args) k d (tr ++ tr' ++ (recvRefs r ++ argRefs args).map .use)

inductive ExecEs : Exprs → Access → List Op → Prop where
  | nil (k : Access) : ExecEs .nil k []
  | cons {e : Expr} {es : Exprs} {k : Access} {tr tr' : List Op} :
      ExecE e k none tr → ExecEs es k tr' → ExecEs (.cons e es) k (tr ++ tr')

/-- The arm that matches. -/
inductive ExecArms : Arms → Access → Option Var → List Op → Prop where
  | pickArm {bs : List Var} {e : Expr} {rest : Arms} {k : Access} {d : Option Var} {tr : List Op} :
      ExecE e k d tr → ExecArms (.arm bs e rest) k d (bs.map .reset ++ tr ++ fin bs.reverse)
  | pickBare {rest : Arms} {k : Access} {d : Option Var} : ExecArms (.bare rest) k d []
  | skipArm {bs : List Var} {e : Expr} {rest : Arms} {k : Access} {d : Option Var} {tr : List Op} :
      ExecArms rest k d tr → ExecArms (.arm bs e rest) k d tr
  | skipBare {rest : Arms} {k : Access} {d : Option Var} {tr : List Op} :
      ExecArms rest k d tr → ExecArms (.bare rest) k d tr

inductive ExecRecv : Recv → List Op → Prop where
  | fn {e : Expr} {tr : List Op} : ExecE e .read none tr → ExecRecv (.fn e) tr
  | known {v : Var} {p : Selectors} {ix : Exprs} {m : Bool} {t : Var} {tr : List Op} :
      ExecEs ix .read tr → ExecRecv (.known v p ix m t) (tr ++ [.borrow v p t m])
  | temp {e : Expr} {tr : List Op} : ExecE e .read none tr → ExecRecv (.temp e) tr

inductive ExecArgs : Args → List Op → Prop where
  | nil : ExecArgs .nil []
  | ref {d : Var} {e : Expr} {rest : Args} {tr tr' : List Op} :
      ExecE e .read (some d) tr → ExecArgs rest tr' → ExecArgs (.ref d e rest) (tr ++ tr')
  | val {e : Expr} {rest : Args} {tr tr' : List Op} :
      ExecE e .move none tr → ExecArgs rest tr' → ExecArgs (.val e rest) (tr ++ tr')

end

inductive ExecSimple : Simple → List Op → Prop where
  | bind {xs : List Var} {e : Expr} {tr : List Op} :
      ExecE e .move none tr → ExecSimple (.bind xs e) (tr ++ xs.map .reset)
  | bindRef {r : Var} {e : Expr} {tr : List Op} :
      ExecE e .move (some r) tr → ExecSimple (.bindRef r e) tr
  | assignRef {r : Var} {e : Expr} {tr : List Op} :
      ExecE e .move (some r) tr → ExecSimple (.assignRef r e) tr
  | assign {t e : Expr} {tr tr' : List Op} :
      ExecE e .move none tr → ExecE t .write none tr' → ExecSimple (.assign t e) (tr ++ tr')
  | expr {e : Expr} {tr : List Op} : ExecE e .read none tr → ExecSimple (.expr e) tr

inductive ExecOpt : Option Simple → List Op → Prop where
  | none : ExecOpt none []
  | some {s : Simple} {tr : List Op} : ExecSimple s tr → ExecOpt (some s) tr

inductive ExecPre : Head → List Op → Prop where
  | cond (c : Option Expr) : ExecPre (.cond c) []
  | range {e : Expr} {k : Access} {ns : List Var} {tr : List Op} :
      ExecE e k none tr → ExecPre (.range e k ns) tr

/-- The test passes and the body runs. -/
inductive ExecTest : Head → List Op → Prop where
  | always : ExecTest (.cond none) []
  | cond {e : Expr} {tr : List Op} : ExecE e .read none tr → ExecTest (.cond (some e)) tr
  | range (e : Expr) (k : Access) (ns : List Var) : ExecTest (.range e k ns) (ns.map .reset)

/-- The test fails and the loop exits. -/
inductive ExecExit : Head → List Op → Prop where
  | cond {e : Expr} {tr : List Op} : ExecE e .read none tr → ExecExit (.cond (some e)) tr
  | range (e : Expr) (k : Access) (ns : List Var) : ExecExit (.range e k ns) []

inductive Outcome where
  | normal
  | brk
  | cont
  | ret
  | stop
  deriving DecidableEq

/-- Whether a block ends its scope's variables on the way out: it does unless
the run returned or stopped. -/
def Outcome.closes : Outcome → Bool
  | .normal => true
  | .brk => true
  | .cont => true
  | .ret => false
  | .stop => false

/-- A loop that leaves normally ends its loop scope's variables. -/
def loopFin (D : List Var) : Outcome → List Op
  | .normal => fin D
  | _ => []

mutual

inductive ExecS : Stmt → List Op → Outcome → Prop where
  | simple {s : Simple} {tr : List Op} : ExecSimple s tr → ExecS (.simple s) tr .normal
  | iteT {c : Expr} {t f : List Stmt} {tc tr : List Op} {o : Outcome} :
      ExecE c .read none tc → ExecB t tr o → ExecS (.ite c t f) (tc ++ tr) o
  | iteF {c : Expr} {t f : List Stmt} {tc tr : List Op} {o : Outcome} :
      ExecE c .read none tc → ExecB f tr o → ExecS (.ite c t f) (tc ++ tr) o
  | loop {init : Option Simple} {h : Head} {post : Option Simple} {body : List Stmt}
      {ti tp tr : List Op} {o : Outcome} :
      ExecOpt init ti → ExecPre h tp → ExecL h post body tr o →
      ExecS (.loop init h post body) (ti ++ tp ++ tr ++ loopFin (loopDecl init h post) o) o
  /-- A run cut off before the loop's head. -/
  | loopStop {init : Option Simple} {h : Head} {post : Option Simple} {body : List Stmt}
      {ti tp pre : List Op} :
      ExecOpt init ti → ExecPre h tp → pre <+: ti ++ tp → ExecS (.loop init h post body) pre .stop
  | brk : ExecS .brk [] .brk
  | cont : ExecS .cont [] .cont
  | ret {e : Expr} {tr : List Op} : ExecE e .move none tr → ExecS (.ret e) tr .ret
  /-- A run cut off partway through a statement that would finish. -/
  | stopIn {s : Stmt} {tr pre : List Op} {o : Outcome} :
      ExecS s tr o → pre <+: tr → ExecS s pre .stop

/-- Statements in sequence. `decl` is the scope's variables so far, newest
first; the last index is the scope's variables where the run left it. -/
inductive ExecSeq : List Var → List Stmt → List Op → Outcome → List Var → Prop where
  | nil (decl : List Var) : ExecSeq decl [] [] .normal decl
  | next {decl d : List Var} {s : Stmt} {ss : List Stmt} {tr tr' : List Op} {o : Outcome} :
      ExecS s tr .normal → ExecSeq (declOf s ++ decl) ss tr' o d →
      ExecSeq decl (s :: ss) (tr ++ tr') o d
  | exit {decl : List Var} {s : Stmt} {ss : List Stmt} {tr : List Op} {o : Outcome} :
      ExecS s tr o → o ≠ .normal → ExecSeq decl (s :: ss) tr o decl

inductive ExecB : List Stmt → List Op → Outcome → Prop where
  | run {ss : List Stmt} {tr : List Op} {o : Outcome} {d : List Var} :
      ExecSeq [] ss tr o d → ExecB ss (tr ++ if o.closes then fin d else []) o

/-- Iterations of a loop, from its head. -/
inductive ExecL : Head → Option Simple → List Stmt → List Op → Outcome → Prop where
  | exit {h : Head} {post : Option Simple} {body : List Stmt} {tr : List Op} :
      ExecExit h tr → ExecL h post body tr .normal
  | again {h : Head} {post : Option Simple} {body : List Stmt} {trc tr tp rest : List Op}
      {ob o : Outcome} :
      ExecTest h trc → ExecB body tr ob → (ob = .normal ∨ ob = .cont) → ExecOpt post tp →
      ExecL h post body rest o → ExecL h post body (trc ++ tr ++ tp ++ rest) o
  | brk {h : Head} {post : Option Simple} {body : List Stmt} {trc tr : List Op} :
      ExecTest h trc → ExecB body tr .brk → ExecL h post body (trc ++ tr) .normal
  | leave {h : Head} {post : Option Simple} {body : List Stmt} {trc tr : List Op} {o : Outcome} :
      ExecTest h trc → ExecB body tr o → (o = .ret ∨ o = .stop) → ExecL h post body (trc ++ tr) o
  | stopTest {h : Head} {post : Option Simple} {body : List Stmt} {trc pre : List Op} :
      ExecTest h trc → pre <+: trc → ExecL h post body pre .stop
  | stopPost {h : Head} {post : Option Simple} {body : List Stmt} {trc tr tp pre : List Op}
      {ob : Outcome} :
      ExecTest h trc → ExecB body tr ob → (ob = .normal ∨ ob = .cont) → ExecOpt post tp →
      pre <+: tp → ExecL h post body (trc ++ tr ++ pre) .stop

end
/-! ## Walks through a graph -/

/-- The operation a walk records on entering node `m`; `nop`s record nothing. -/
def opOf (G : Graph) (m : Nat) : List Op := if G.op m = .nop then [] else [G.op m]

/-- A walk from `n` to `k` whose entered nodes perform `ops`. -/
inductive Walk (G : Graph) : Nat → List Op → Nat → Prop where
  | refl (n : Nat) : Walk G n [] n
  | step {n m k : Nat} {ops : List Op} : m ∈ G.succ n → Walk G m ops k → Walk G n (opOf G m ++ ops) k

theorem Walk.trans {G : Graph} {a b c : Nat} {xs ys : List Op} (h1 : Walk G a xs b)
    (h2 : Walk G b ys c) : Walk G a (xs ++ ys) c := by
  revert h2
  induction h1 with
  | refl => intro h2; simpa using h2
  | step hm _ ih =>
      intro h2
      rw [List.append_assoc]
      exact Walk.step hm (ih h2)

theorem opOf_nop {G : Graph} {m : Nat} (h : G.op m = .nop) : opOf G m = [] := by
  simp [opOf, h]

theorem opOf_op {G : Graph} {m : Nat} {o : Op} (h : G.op m = o) (ho : o ≠ .nop) : opOf G m = [o] := by
  subst h
  simp [opOf, ho]

theorem Walk.edge_nop {G : Graph} {n m : Nat} (h : m ∈ G.succ n) (hm : G.op m = .nop) :
    Walk G n [] m := by
  have := Walk.step h (Walk.refl (G := G) m)
  rwa [opOf_nop hm] at this

theorem Walk.edge_op {G : Graph} {n m : Nat} {o : Op} (h : m ∈ G.succ n) (hm : G.op m = o)
    (ho : o ≠ .nop) : Walk G n [o] m := by
  have := Walk.step h (Walk.refl (G := G) m)
  rwa [opOf_op hm ho] at this

/-- Every prefix of a walk's operations is the operations of a shorter walk. -/
theorem Walk.prefix {G : Graph} {n k : Nat} {ops : List Op} (h : Walk G n ops k) :
    ∀ {pre : List Op}, pre <+: ops → ∃ m, Walk G n pre m := by
  induction h with
  | refl n =>
      intro pre hp
      rw [List.prefix_nil.mp hp]
      exact ⟨n, Walk.refl n⟩
  | @step n m k ops hm hw ih =>
      intro pre hp
      by_cases hop : G.op m = .nop
      · rw [opOf_nop hop, List.nil_append] at hp
        obtain ⟨m', hw'⟩ := ih hp
        have := Walk.step hm hw'
        rw [opOf_nop hop, List.nil_append] at this
        exact ⟨m', this⟩
      · rw [opOf_op rfl hop] at hp
        cases pre with
        | nil => exact ⟨n, Walk.refl n⟩
        | cons a pre' =>
            obtain ⟨t, ht⟩ := hp
            simp only [List.cons_append, List.cons.injEq] at ht
            obtain ⟨rfl, ht⟩ := ht
            obtain ⟨m', hw'⟩ := ih ⟨t, ht⟩
            have := Walk.step hm hw'
            rw [opOf_op rfl hop] at this
            exact ⟨m', this⟩

/-! ## The builder only grows -/

def Ext (b : B) (G : Graph) : Prop :=
  (∀ n, n < b.size → G.op n = b.op n) ∧ ∀ n t, t ∈ b.succ n → t ∈ G.succ n

structure BExt (b b' : B) : Prop where
  size : b.size ≤ b'.size
  op : ∀ n, n < b.size → b'.op n = b.op n
  succ : ∀ n t, t ∈ b.succ n → t ∈ b'.succ n

theorem BExt.refl (b : B) : BExt b b := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

theorem BExt.trans {a b c : B} (h1 : BExt a b) (h2 : BExt b c) : BExt a c :=
  ⟨Nat.le_trans h1.size h2.size,
    fun n hn => (h2.op n (Nat.lt_of_lt_of_le hn h1.size)).trans (h1.op n hn),
    fun n t ht => h2.succ n t (h1.succ n t ht)⟩

theorem Ext.of_bext {b b' : B} {G : Graph} (h : BExt b b') (hG : Ext b' G) : Ext b G :=
  ⟨fun n hn => (hG.1 n (Nat.lt_of_lt_of_le hn h.size)).trans (h.op n hn),
    fun n t ht => hG.2 n t (h.succ n t ht)⟩

theorem bext_newNode (b : B) (o : Op) : BExt b (b.newNode o) :=
  ⟨Nat.le_succ _, fun n hn => by simp [B.newNode, upd, Nat.ne_of_lt hn], fun _ _ h => h⟩

theorem newNode_cur (b : B) (o : Op) : (b.newNode o).cur = b.cur := rfl

theorem link_cur (b : B) (t : Nat) : (b.link t).cur = b.cur := by
  unfold B.link
  cases hc : b.cur <;> simp [hc]

theorem bext_link (b : B) (t : Nat) : BExt b (b.link t) := by
  unfold B.link
  cases hc : b.cur with
  | none => exact BExt.refl b
  | some c =>
      refine ⟨Nat.le_refl _, fun _ _ => rfl, ?_⟩
      intro n x hx
      show x ∈ upd b.succ c (b.succ c ++ [t]) n
      by_cases hn : n = c
      · subst hn
        simp [upd, hx]
      · simp [upd, hn, hx]

theorem link_mem {b : B} {c : Nat} (hc : b.cur = some c) (t : Nat) : t ∈ (b.link t).succ c := by
  unfold B.link
  rw [hc]
  simp [upd]

theorem bext_setCur (b : B) (c : Option Nat) : BExt b (b.setCur c) :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ h => h⟩

theorem emit_eq {b : B} {c : Nat} (hc : b.cur = some c) (o : Op) :
    b.emit o = ((b.newNode o).link b.size).setCur (some b.size) := by
  simp [B.emit, hc, B.setCur]

theorem bext_emit (b : B) (o : Op) : BExt b (b.emit o) := by
  cases hc : b.cur with
  | none => simp [B.emit, hc]; exact BExt.refl b
  | some c =>
      rw [emit_eq hc]
      exact (bext_newNode b o).trans ((bext_link _ _).trans (bext_setCur _ _))

theorem bext_emitAll (os : List Op) : ∀ b : B, BExt b (b.emitAll os) := by
  induction os with
  | nil => exact BExt.refl
  | cons o os ih => intro b; exact (bext_emit b o).trans (ih _)

theorem emitAll_none (os : List Op) : ∀ b : B, b.cur = none → (b.emitAll os).cur = none := by
  induction os with
  | nil => intro b h; exact h
  | cons o os ih =>
      intro b h
      apply ih
      simp [B.emit, h]

theorem link_size (b : B) (t : Nat) : (b.link t).size = b.size := by
  unfold B.link
  cases b.cur <;> rfl

theorem link_op (b : B) (t : Nat) : (b.link t).op = b.op := by
  unfold B.link
  cases b.cur <;> rfl

theorem walk_emit {b : B} {c : Nat} (hc : b.cur = some c) {o : Op} {G : Graph}
    (hG : Ext (b.emit o) G) (ho : o ≠ .nop) : Walk G c [o] b.size ∧ (b.emit o).cur = some b.size := by
  rw [emit_eq hc] at hG ⊢
  refine ⟨?_, rfl⟩
  have hsz : b.size < (((b.newNode o).link b.size).setCur (some b.size)).size := by
    simp [B.setCur, link_size, B.newNode]
  have hop : G.op b.size = o := by
    rw [hG.1 b.size hsz]
    simp [B.setCur, link_op, B.newNode, upd]
  have hnc : (b.newNode o).cur = some c := by rw [newNode_cur]; exact hc
  exact Walk.edge_op (hG.2 c b.size (link_mem hnc b.size)) hop ho

theorem walk_emitAll {G : Graph} (os : List Op) (hos : ∀ o ∈ os, o ≠ .nop) :
    ∀ (b : B) (c : Nat), b.cur = some c → Ext (b.emitAll os) G →
      ∃ c', (b.emitAll os).cur = some c' ∧ Walk G c os c' := by
  induction os with
  | nil => intro b c hc _; exact ⟨c, hc, Walk.refl c⟩
  | cons o os ih =>
      intro b c hc hG
      have hG1 : Ext (b.emit o) G := Ext.of_bext (bext_emitAll os _) hG
      obtain ⟨hw, hcur⟩ := walk_emit hc hG1 (hos o List.mem_cons_self)
      obtain ⟨c', hc', hw'⟩ := ih (fun o' h => hos o' (List.mem_cons_of_mem o h)) (b.emit o) b.size hcur hG
      exact ⟨c', hc', by simpa using hw.trans hw'⟩

theorem fin_ne_nop (vs : List Var) : ∀ o ∈ fin vs, o ≠ .nop := by
  intro o ho
  simp only [fin, List.mem_map] at ho
  obtain ⟨v, -, rfl⟩ := ho
  simp


theorem map_ne_nop {f : Var → Op} (hf : ∀ v, f v ≠ .nop) (vs : List Var) :
    ∀ o ∈ vs.map f, o ≠ .nop := by
  intro o ho
  simp only [List.mem_map] at ho
  obtain ⟨v, -, rfl⟩ := ho
  exact hf v

theorem one_ne_nop {o : Op} (h : o ≠ .nop) : ∀ x ∈ [o], x ≠ .nop := by
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  exact h

theorem placeOp_ne_nop (v : Var) (p : Selectors) (k : Access) (d : Option Var) :
    placeOp v p k d ≠ .nop := by
  cases d <;> simp [placeOp]

theorem borrowOps_ne_nop (v : Var) (p : Selectors) (m : Bool) (t : Var) (d : Option Var) :
    ∀ o ∈ borrowOps v p m t d, o ≠ .nop := by
  cases d with
  | some r => exact one_ne_nop (by simp)
  | none =>
      intro o ho
      simp only [borrowOps, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp

/-! ## Lowering only grows the graph -/

mutual

theorem bext_lowerE : ∀ (e : Expr) (k : Access) (d : Option Var) (b : B), BExt b (lowerE e k d b)
  | .lit, _, _, b => by simp only [lowerE]; exact BExt.refl b
  | .place _ _ ix, _, _, b => by
      simp only [lowerE]; exact (bext_lowerEs ix _ b).trans (bext_emitAll _ _)
  | .proj e, _, _, b => by simp only [lowerE]; exact bext_lowerE e _ _ b
  | .index e i, _, _, b => by
      simp only [lowerE]; exact (bext_lowerE e _ _ b).trans (bext_lowerE i _ _ _)
  | .borrow _ _ ix _ _, _, _, b => by
      simp only [lowerE]; exact (bext_lowerEs ix _ b).trans (bext_emitAll _ _)
  | .unary e, _, _, b => by simp only [lowerE]; exact bext_lowerE e _ _ b
  | .binary x y, _, _, b => by
      simp only [lowerE]; exact (bext_lowerE x _ _ b).trans (bext_lowerE y _ _ _)
  | .logic x y, _, _, b => by
      simp only [lowerE]
      exact (bext_lowerE x _ _ b).trans ((bext_lowerE y _ _ _).trans ((bext_newNode _ _).trans
        ((bext_link _ _).trans ((bext_setCur _ _).trans ((bext_link _ _).trans (bext_setCur _ _))))))
  | .tuple es, _, _, b => by simp only [lowerE]; exact bext_lowerEs es _ b
  | .ifx c t f, _, _, b => by
      simp only [lowerE]
      exact (bext_lowerE c _ _ b).trans ((bext_newNode _ _).trans ((bext_lowerE t _ _ _).trans
        ((bext_link _ _).trans ((bext_setCur _ _).trans ((bext_lowerE f _ _ _).trans
          ((bext_link _ _).trans (bext_setCur _ _)))))))
  | .case s arms, _, _, b => by
      simp only [lowerE]
      exact (bext_lowerE s _ _ b).trans ((bext_newNode _ _).trans
        ((bext_lowerArms arms _ _ _ _ _).trans (bext_setCur _ _)))
  | .call r args, _, _, b => by
      simp only [lowerE]
      exact (bext_lowerRecv r b).trans ((bext_lowerArgs args _).trans (bext_emitAll _ _))

theorem bext_lowerEs : ∀ (es : Exprs) (k : Access) (b : B), BExt b (lowerEs es k b)
  | .nil, _, b => by simp only [lowerEs]; exact BExt.refl b
  | .cons e es, _, b => by
      simp only [lowerEs]; exact (bext_lowerE e _ _ b).trans (bext_lowerEs es _ _)

theorem bext_lowerArms : ∀ (arms : Arms) (k : Access) (d : Option Var) (br : Option Nat) (join : Nat)
    (b : B), BExt b (lowerArms arms k d br join b)
  | .nil, _, _, _, _, b => by simp only [lowerArms]; exact BExt.refl b
  | .arm _ e rest, _, _, _, _, b => by
      simp only [lowerArms]
      exact (bext_setCur _ _).trans ((bext_emitAll _ _).trans ((bext_lowerE e _ _ _).trans
        ((bext_emitAll _ _).trans ((bext_link _ _).trans (bext_lowerArms rest _ _ _ _ _)))))
  | .bare rest, _, _, _, _, b => by
      simp only [lowerArms]
      exact (bext_setCur _ _).trans ((bext_link _ _).trans (bext_lowerArms rest _ _ _ _ _))

theorem bext_lowerRecv : ∀ (r : Recv) (b : B), BExt b (lowerRecv r b)
  | .fn e, b => by simp only [lowerRecv]; exact bext_lowerE e _ _ b
  | .known _ _ ix _ _, b => by
      simp only [lowerRecv]; exact (bext_lowerEs ix _ b).trans (bext_emitAll _ _)
  | .temp e, b => by simp only [lowerRecv]; exact bext_lowerE e _ _ b

theorem bext_lowerArgs : ∀ (args : Args) (b : B), BExt b (lowerArgs args b)
  | .nil, b => by simp only [lowerArgs]; exact BExt.refl b
  | .ref _ e rest, b => by
      simp only [lowerArgs]; exact (bext_lowerE e _ _ b).trans (bext_lowerArgs rest _)
  | .val e rest, b => by
      simp only [lowerArgs]; exact (bext_lowerE e _ _ b).trans (bext_lowerArgs rest _)

end

/-! ## Every run of an expression is a walk -/

mutual

theorem thm_e {e : Expr} {k : Access} {d : Option Var} {tr : List Op} (h : ExecE e k d tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerE e k d b) G →
      ∃ c', (lowerE e k d b).cur = some c' ∧ Walk G c tr c' :=
  match h with
  | .lit _ _ => by
      intro b c G hc _
      simp only [lowerE]
      exact ⟨c, hc, Walk.refl c⟩
  | .place hix => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_es hix b c G hc (Ext.of_bext (bext_emitAll _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := walk_emitAll _ (one_ne_nop (placeOp_ne_nop _ _ _ _)) _ c1 hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | .proj he => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      exact thm_e he b c G hc hG
  | .index he hi => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_lowerE _ _ _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_e hi _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | .borrow hix => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_es hix b c G hc (Ext.of_bext (bext_emitAll _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := walk_emitAll _ (borrowOps_ne_nop _ _ _ _ _) _ c1 hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | .unary he => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      exact thm_e he b c G hc hG
  | .binary hx hy => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e hx b c G hc (Ext.of_bext (bext_lowerE _ _ _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_e hy _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | @ExecE.logicBoth x y _ _ _ _ hx hy => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      generalize hb1 : lowerE x .read none b = b1 at hG ⊢
      generalize hb2 : lowerE y .read none b1 = b2 at hG ⊢
      have hG2n : Ext ((b2.newNode .nop).link b2.size) G :=
        Ext.of_bext ((bext_setCur _ _).trans ((bext_link _ _).trans (bext_setCur _ _))) hG
      have hG2 : Ext b2 G := Ext.of_bext ((bext_newNode _ _).trans (bext_link _ _)) hG2n
      have hG1 : Ext b1 G := by
        rw [← hb2] at hG2
        exact Ext.of_bext (bext_lowerE _ _ _ _) hG2
      obtain ⟨c1, hc1, hw1⟩ := thm_e hx b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      obtain ⟨c2, hc2, hw2⟩ := thm_e hy b1 c1 G hc1 (by rw [hb2]; exact hG2)
      rw [hb2] at hc2
      have hjoin : G.op b2.size = .nop := by
        rw [hG2n.1 b2.size (by simp [link_size, B.newNode])]
        simp [link_op, B.newNode, upd]
      have he : b2.size ∈ G.succ c2 := hG2n.2 c2 b2.size (link_mem (b := b2.newNode .nop) hc2 _)
      exact ⟨b2.size, rfl, by simpa using hw1.trans (hw2.trans (Walk.edge_nop he hjoin))⟩
  | @ExecE.logicShort x y _ _ _ hx => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      generalize hb1 : lowerE x .read none b = b1 at hG ⊢
      generalize hb2 : lowerE y .read none b1 = b2 at hG ⊢
      have hG3 : Ext ((((b2.newNode .nop).link b2.size).setCur b1.cur).link b2.size) G :=
        Ext.of_bext (bext_setCur _ _) hG
      have hG2n : Ext ((b2.newNode .nop).link b2.size) G :=
        Ext.of_bext ((bext_setCur _ _).trans (bext_link _ _)) hG3
      have hG2 : Ext b2 G := Ext.of_bext ((bext_newNode _ _).trans (bext_link _ _)) hG2n
      have hG1 : Ext b1 G := by
        rw [← hb2] at hG2
        exact Ext.of_bext (bext_lowerE _ _ _ _) hG2
      obtain ⟨c1, hc1, hw1⟩ := thm_e hx b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b2.size = .nop := by
        rw [hG2n.1 b2.size (by simp [link_size, B.newNode])]
        simp [link_op, B.newNode, upd]
      have he : b2.size ∈ G.succ c1 :=
        hG3.2 c1 b2.size (link_mem (b := ((b2.newNode .nop).link b2.size).setCur b1.cur) hc1 _)
      exact ⟨b2.size, rfl, by simpa using hw1.trans (Walk.edge_nop he hjoin)⟩
  | .tuple hes => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      exact thm_es hes b c G hc hG
  | @ExecE.ifxT cnd t f k d _ _ hcnd ht => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      generalize hb1 : lowerE cnd .read none b = b1 at hG ⊢
      generalize hb2 : lowerE t k d (b1.newNode .nop) = b2 at hG ⊢
      have hG2l : Ext (b2.link b1.size) G :=
        Ext.of_bext ((bext_setCur _ _).trans ((bext_lowerE _ _ _ _).trans
          ((bext_link _ _).trans (bext_setCur _ _)))) hG
      have hG2 : Ext b2 G := Ext.of_bext (bext_link _ _) hG2l
      have hGn : Ext (b1.newNode .nop) G := by
        rw [← hb2] at hG2
        exact Ext.of_bext (bext_lowerE _ _ _ _) hG2
      have hG1 : Ext b1 G := Ext.of_bext (bext_newNode _ _) hGn
      obtain ⟨c1, hc1, hw1⟩ := thm_e hcnd b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b1.size = .nop := by
        rw [hGn.1 b1.size (by simp [B.newNode])]
        simp [B.newNode, upd]
      obtain ⟨c2, hc2, hw2⟩ := thm_e ht (b1.newNode .nop) c1 G hc1 (by rw [hb2]; exact hG2)
      rw [hb2] at hc2
      have he : b1.size ∈ G.succ c2 := hG2l.2 _ _ (link_mem hc2 _)
      exact ⟨b1.size, rfl, by simpa using hw1.trans (hw2.trans (Walk.edge_nop he hjoin))⟩
  | @ExecE.ifxF cnd t f k d _ _ hcnd hf => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      generalize hb1 : lowerE cnd .read none b = b1 at hG ⊢
      generalize hb2 : lowerE t k d (b1.newNode .nop) = b2 at hG ⊢
      generalize hb3 : lowerE f k d ((b2.link b1.size).setCur b1.cur) = b3 at hG ⊢
      have hG3l : Ext (b3.link b1.size) G := Ext.of_bext (bext_setCur _ _) hG
      have hG3 : Ext b3 G := Ext.of_bext (bext_link _ _) hG3l
      have hG4 : Ext ((b2.link b1.size).setCur b1.cur) G := by
        rw [← hb3] at hG3
        exact Ext.of_bext (bext_lowerE _ _ _ _) hG3
      have hG2 : Ext b2 G := Ext.of_bext ((bext_link _ _).trans (bext_setCur _ _)) hG4
      have hGn : Ext (b1.newNode .nop) G := by
        rw [← hb2] at hG2
        exact Ext.of_bext (bext_lowerE _ _ _ _) hG2
      have hG1 : Ext b1 G := Ext.of_bext (bext_newNode _ _) hGn
      obtain ⟨c1, hc1, hw1⟩ := thm_e hcnd b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b1.size = .nop := by
        rw [hGn.1 b1.size (by simp [B.newNode])]
        simp [B.newNode, upd]
      have hc4 : ((b2.link b1.size).setCur b1.cur).cur = some c1 := hc1
      obtain ⟨c3, hc3, hw3⟩ := thm_e hf _ c1 G hc4 (by rw [hb3]; exact hG3)
      rw [hb3] at hc3
      have he : b1.size ∈ G.succ c3 := hG3l.2 _ _ (link_mem hc3 _)
      exact ⟨b1.size, rfl, by simpa using hw1.trans (hw3.trans (Walk.edge_nop he hjoin))⟩
  | @ExecE.case s arms k d _ _ hs ha => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      generalize hb1 : lowerE s .move none b = b1 at hG ⊢
      have hGa : Ext (lowerArms arms k d b1.cur b1.size (b1.newNode .nop)) G :=
        Ext.of_bext (bext_setCur _ _) hG
      have hGn : Ext (b1.newNode .nop) G := Ext.of_bext (bext_lowerArms _ _ _ _ _ _) hGa
      have hG1 : Ext b1 G := Ext.of_bext (bext_newNode _ _) hGn
      obtain ⟨c1, hc1, hw1⟩ := thm_e hs b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b1.size = .nop := by
        rw [hGn.1 b1.size (by simp [B.newNode])]
        simp [B.newNode, upd]
      exact ⟨b1.size, rfl, hw1.trans (thm_arms ha _ _ c1 b1.size G hc1 hGa hjoin)⟩
  | .call hr ha => by
      intro b c G hc hG
      simp only [lowerE] at hG ⊢
      have hGa := Ext.of_bext (bext_emitAll _ _) hG
      have hGr := Ext.of_bext (bext_lowerArgs _ _) hGa
      obtain ⟨c1, hc1, hw1⟩ := thm_recv hr b c G hc hGr
      obtain ⟨c2, hc2, hw2⟩ := thm_args ha _ c1 G hc1 hGa
      obtain ⟨c3, hc3, hw3⟩ :=
        walk_emitAll _ (map_ne_nop (f := Op.use) (fun _ => by simp) _) _ c2 hc2 hG
      exact ⟨c3, hc3, by simpa using hw1.trans (hw2.trans hw3)⟩

theorem thm_es {es : Exprs} {k : Access} {tr : List Op} (h : ExecEs es k tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerEs es k b) G →
      ∃ c', (lowerEs es k b).cur = some c' ∧ Walk G c tr c' :=
  match h with
  | .nil _ => by
      intro b c G hc _
      simp only [lowerEs]
      exact ⟨c, hc, Walk.refl c⟩
  | .cons he hes => by
      intro b c G hc hG
      simp only [lowerEs] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_lowerEs _ _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_es hes _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩

theorem thm_arms {arms : Arms} {k : Access} {d : Option Var} {tr : List Op}
    (h : ExecArms arms k d tr) :
    ∀ (b : B) (br : Option Nat) (c join : Nat) (G : Graph), br = some c →
      Ext (lowerArms arms k d br join b) G → G.op join = .nop → Walk G c tr join :=
  match h with
  | .pickArm he => by
      intro b br c join G hbr hG hj
      simp only [lowerArms] at hG
      have hGl := Ext.of_bext (bext_lowerArms _ _ _ _ _ _) hG
      have hGf := Ext.of_bext (bext_link _ _) hGl
      have hGe := Ext.of_bext (bext_emitAll _ _) hGf
      have hGr := Ext.of_bext (bext_lowerE _ _ _ _) hGe
      have hcr : (b.setCur br).cur = some c := hbr
      obtain ⟨c1, hc1, hw1⟩ :=
        walk_emitAll _ (map_ne_nop (f := Op.reset) (fun _ => by simp) _) _ c hcr hGr
      obtain ⟨c2, hc2, hw2⟩ := thm_e he _ c1 G hc1 hGe
      obtain ⟨c3, hc3, hw3⟩ := walk_emitAll _ (fin_ne_nop _) _ c2 hc2 hGf
      have hedge : join ∈ G.succ c3 := hGl.2 _ _ (link_mem hc3 _)
      simpa using hw1.trans (hw2.trans (hw3.trans (Walk.edge_nop hedge hj)))
  | .pickBare => by
      intro b br c join G hbr hG hj
      simp only [lowerArms] at hG
      have hGl := Ext.of_bext (bext_lowerArms _ _ _ _ _ _) hG
      exact Walk.edge_nop (hGl.2 _ _ (link_mem (b := b.setCur br) hbr _)) hj
  | .skipArm hr => by
      intro b br c join G hbr hG hj
      simp only [lowerArms] at hG
      exact thm_arms hr _ br c join G hbr hG hj
  | .skipBare hr => by
      intro b br c join G hbr hG hj
      simp only [lowerArms] at hG
      exact thm_arms hr _ br c join G hbr hG hj

theorem thm_recv {r : Recv} {tr : List Op} (h : ExecRecv r tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerRecv r b) G →
      ∃ c', (lowerRecv r b).cur = some c' ∧ Walk G c tr c' :=
  match h with
  | .fn he => by
      intro b c G hc hG
      simp only [lowerRecv] at hG ⊢
      exact thm_e he b c G hc hG
  | .known hix => by
      intro b c G hc hG
      simp only [lowerRecv] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_es hix b c G hc (Ext.of_bext (bext_emitAll _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := walk_emitAll _ (one_ne_nop (by simp)) _ c1 hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | .temp he => by
      intro b c G hc hG
      simp only [lowerRecv] at hG ⊢
      exact thm_e he b c G hc hG

theorem thm_args {args : Args} {tr : List Op} (h : ExecArgs args tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerArgs args b) G →
      ∃ c', (lowerArgs args b).cur = some c' ∧ Walk G c tr c' :=
  match h with
  | .nil => by
      intro b c G hc _
      simp only [lowerArgs]
      exact ⟨c, hc, Walk.refl c⟩
  | .ref he hr => by
      intro b c G hc hG
      simp only [lowerArgs] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_lowerArgs _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_args hr _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | .val he hr => by
      intro b c G hc hG
      simp only [lowerArgs] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_lowerArgs _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_args hr _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩

end

/-! ## Simple statements and loop pieces -/

theorem bext_lowerSimple (s : Simple) (b : B) : BExt b (lowerSimple s b) := by
  cases s with
  | bind xs e => simp only [lowerSimple]; exact (bext_lowerE e _ _ b).trans (bext_emitAll _ _)
  | bindRef r e => simp only [lowerSimple]; exact bext_lowerE e _ _ b
  | assignRef r e => simp only [lowerSimple]; exact bext_lowerE e _ _ b
  | assign t e => simp only [lowerSimple]; exact (bext_lowerE e _ _ b).trans (bext_lowerE t _ _ _)
  | expr e => simp only [lowerSimple]; exact bext_lowerE e _ _ b

theorem thm_simple {s : Simple} {tr : List Op} (h : ExecSimple s tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerSimple s b) G →
      ∃ c', (lowerSimple s b).cur = some c' ∧ Walk G c tr c' := by
  intro b c G hc hG
  cases h with
  | bind he =>
      simp only [lowerSimple] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_emitAll _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ :=
        walk_emitAll _ (map_ne_nop (f := Op.reset) (fun _ => by simp) _) _ c1 hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | bindRef he => simp only [lowerSimple] at hG ⊢; exact thm_e he b c G hc hG
  | assignRef he => simp only [lowerSimple] at hG ⊢; exact thm_e he b c G hc hG
  | assign he ht =>
      simp only [lowerSimple] at hG ⊢
      obtain ⟨c1, hc1, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_lowerE _ _ _ _) hG)
      obtain ⟨c2, hc2, hw2⟩ := thm_e ht _ c1 G hc1 hG
      exact ⟨c2, hc2, hw1.trans hw2⟩
  | expr he => simp only [lowerSimple] at hG ⊢; exact thm_e he b c G hc hG

theorem bext_lowerOpt (s : Option Simple) (b : B) : BExt b (lowerOpt s b) := by
  cases s with
  | none => exact BExt.refl b
  | some s => exact bext_lowerSimple s b

theorem thm_opt {s : Option Simple} {tr : List Op} (h : ExecOpt s tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerOpt s b) G →
      ∃ c', (lowerOpt s b).cur = some c' ∧ Walk G c tr c' := by
  intro b c G hc hG
  cases h with
  | none => exact ⟨c, hc, Walk.refl c⟩
  | some hs => exact thm_simple hs b c G hc hG

theorem bext_lowerPre (h : Head) (b : B) : BExt b (lowerPre h b) := by
  cases h with
  | cond c => exact BExt.refl b
  | range e k ns => exact bext_lowerE e _ _ b

theorem thm_pre {h : Head} {tr : List Op} (hp : ExecPre h tr) :
    ∀ (b : B) (c : Nat) (G : Graph), b.cur = some c → Ext (lowerPre h b) G →
      ∃ c', (lowerPre h b).cur = some c' ∧ Walk G c tr c' := by
  intro b c G hc hG
  cases hp with
  | cond c' => exact ⟨c, hc, Walk.refl c⟩
  | range he => exact thm_e he b c G hc hG

theorem bext_lowerTest (h : Head) (stop : Nat) (b : B) : BExt b (lowerTest h stop b) := by
  cases h with
  | cond c =>
      cases c with
      | none => exact BExt.refl b
      | some e => exact (bext_lowerE e _ _ b).trans (bext_link _ _)
  | range e k ns => exact (bext_link _ _).trans (bext_emitAll _ _)

theorem test_walk {h : Head} {trc : List Op} (ht : ExecTest h trc) {b : B} {c : Nat}
    (hc : b.cur = some c) {stop : Nat} {G : Graph} (hG : Ext (lowerTest h stop b) G) :
    ∃ ct, (lowerTest h stop b).cur = some ct ∧ Walk G c trc ct := by
  cases ht with
  | always => exact ⟨c, hc, Walk.refl c⟩
  | cond he =>
      simp only [lowerTest] at hG ⊢
      obtain ⟨c', hc', hw⟩ := thm_e he b c G hc (Ext.of_bext (bext_link _ _) hG)
      exact ⟨c', by rw [link_cur]; exact hc', hw⟩
  | range e k ns =>
      simp only [lowerTest] at hG ⊢
      have hcl : (b.link stop).cur = some c := by rw [link_cur]; exact hc
      exact walk_emitAll _ (map_ne_nop (f := Op.reset) (fun _ => by simp) _) _ c hcl hG

theorem exit_walk {h : Head} {tr : List Op} (hx : ExecExit h tr) {b : B} {c : Nat}
    (hc : b.cur = some c) {stop : Nat} {G : Graph} (hG : Ext (lowerTest h stop b) G)
    (hs : G.op stop = .nop) : Walk G c tr stop := by
  cases hx with
  | cond he =>
      simp only [lowerTest] at hG
      obtain ⟨c', hc', hw⟩ := thm_e he b c G hc (Ext.of_bext (bext_link _ _) hG)
      simpa using hw.trans (Walk.edge_nop (hG.2 _ _ (link_mem hc' stop)) hs)
  | range e k ns =>
      simp only [lowerTest] at hG
      have hGl := Ext.of_bext (bext_emitAll _ _) hG
      exact Walk.edge_nop (hGl.2 _ _ (link_mem hc stop)) hs

theorem bext_loopStart (b : B) : BExt b b.loopStart :=
  (bext_newNode _ _).trans ((bext_newNode _ _).trans ((bext_newNode _ _).trans
    ((bext_link _ _).trans (bext_setCur _ _))))

theorem loopStart_ops {b : B} {G : Graph} (hG : Ext b.loopStart G) :
    G.op b.size = .nop ∧ G.op (b.size + 1) = .nop ∧ G.op (b.size + 2) = .nop := by
  have hsize : b.loopStart.size = b.size + 3 := by
    simp [B.loopStart, B.setCur, link_size, B.newNode]
  have hop : b.loopStart.op = upd (upd (upd b.op b.size .nop) (b.size + 1) .nop) (b.size + 2) .nop := by
    simp [B.loopStart, B.setCur, link_op, B.newNode]
  refine ⟨?_, ?_, ?_⟩
  · rw [hG.1 _ (by omega), hop]; simp [upd]
  · rw [hG.1 _ (by omega), hop]; simp [upd]
  · rw [hG.1 _ (by omega), hop]; simp [upd]

theorem loopStart_edge {b : B} {c : Nat} (hc : b.cur = some c) {G : Graph} (hG : Ext b.loopStart G) :
    b.size ∈ G.succ c :=
  hG.2 c b.size (link_mem (b := ((b.newNode .nop).newNode .nop).newNode .nop) hc b.size)

/-! ## Statements only grow the graph -/

mutual

theorem bext_lowerStmt : ∀ (ctx : Ctx) (decl : List Var) (s : Stmt) (b : B),
    BExt b (lowerStmt ctx decl s b).1
  | _, _, .simple s, b => by simp only [lowerStmt]; exact bext_lowerSimple s b
  | ctx, decl, .ite _ t f, _ => by
      simp only [lowerStmt]
      exact (bext_lowerE _ _ _ _).trans ((bext_newNode _ _).trans
        ((bext_lowerBlock _ t _).trans ((bext_link _ _).trans ((bext_setCur _ _).trans
          ((bext_lowerBlock _ f _).trans ((bext_link _ _).trans (bext_setCur _ _)))))))
  | _, _, .loop init h post body, b => by
      simp only [lowerStmt]
      exact (bext_lowerOpt init b).trans ((bext_lowerPre h _).trans ((bext_loopStart _).trans
        ((bext_lowerTest h _ _).trans ((bext_lowerBlock _ body _).trans ((bext_link _ _).trans
          ((bext_setCur _ _).trans ((bext_lowerOpt post _).trans ((bext_link _ _).trans
            ((bext_setCur _ _).trans (bext_emitAll _ _))))))))))
  | ctx, _, .brk, _ => by
      simp only [lowerStmt]
      split
      · exact (bext_emitAll _ _).trans ((bext_link _ _).trans (bext_setCur _ _))
      · exact BExt.refl _
  | ctx, _, .cont, _ => by
      simp only [lowerStmt]
      split
      · exact (bext_emitAll _ _).trans ((bext_link _ _).trans (bext_setCur _ _))
      · exact BExt.refl _
  | _, _, .ret _, _ => by
      simp only [lowerStmt]
      exact (bext_lowerE _ _ _ _).trans (bext_setCur _ _)

theorem bext_lowerStmts : ∀ (ctx : Ctx) (decl : List Var) (ss : List Stmt) (b : B),
    BExt b (lowerStmts ctx decl ss b).1
  | _, _, [], b => by simp only [lowerStmts]; exact BExt.refl b
  | ctx, decl, s :: ss, b => by
      simp only [lowerStmts]
      split
      · exact BExt.refl b
      · exact (bext_lowerStmt ctx decl s b).trans (bext_lowerStmts ctx _ ss _)

theorem bext_lowerBlock : ∀ (ctx : Ctx) (ss : List Stmt) (b : B), BExt b (lowerBlock ctx ss b)
  | ctx, ss, b => by
      simp only [lowerBlock]
      exact (bext_lowerStmts ctx [] ss b).trans (bext_emitAll _ _)

end

theorem lowerStmt_snd (ctx : Ctx) (decl : List Var) (s : Stmt) (b : B) :
    (lowerStmt ctx decl s b).2 = declOf s ++ decl := by
  cases s <;> simp only [lowerStmt, declOf, List.nil_append] <;> (try split) <;> rfl

theorem bext_loopCore_start (h : Head) (post : Option Simple) (body : List Stmt) (b1 : B) :
    BExt b1.loopStart (loopCore h post body b1) := by
  unfold loopCore loopPost loopBody
  exact (bext_lowerTest h _ _).trans ((bext_lowerBlock _ body _).trans ((bext_link _ _).trans
    ((bext_setCur _ _).trans ((bext_lowerOpt post _).trans ((bext_link _ _).trans (bext_setCur _ _))))))

/-! ## Runs that leave a loop only through it -/

mutual

/-- No `break` or `continue` outside a loop; the checker rejects them. -/
def NoEscape : Stmt → Prop
  | .brk => False
  | .cont => False
  | .ite _ t f => NoEscapeL t ∧ NoEscapeL f
  | _ => True

def NoEscapeL : List Stmt → Prop
  | [] => True
  | s :: ss => NoEscape s ∧ NoEscapeL ss

end

theorem loop_no_escape {h : Head} {post : Option Simple} {body : List Stmt} {tr : List Op}
    {o : Outcome} (hl : ExecL h post body tr o) : o ≠ .brk ∧ o ≠ .cont :=
  match hl with
  | .exit _ => by simp
  | .again _ _ _ _ hrest => loop_no_escape hrest
  | .brk _ _ => by simp
  | .leave _ _ ho => by rcases ho with rfl | rfl <;> simp
  | .stopTest _ _ => by simp
  | .stopPost _ _ _ _ _ => by simp

mutual

theorem escape_stmt {s : Stmt} {tr : List Op} {o : Outcome} (h : ExecS s tr o) (hn : NoEscape s) :
    o ≠ .brk ∧ o ≠ .cont :=
  match h with
  | .simple _ => by simp
  | .iteT _ hb => escape_block hb (by simp only [NoEscape] at hn; exact hn.1)
  | .iteF _ hb => escape_block hb (by simp only [NoEscape] at hn; exact hn.2)
  | .loop _ _ hl => loop_no_escape hl
  | .loopStop _ _ _ => by simp
  | .brk => by simp only [NoEscape] at hn
  | .cont => by simp only [NoEscape] at hn
  | .ret _ => by simp
  | .stopIn _ _ => by simp

theorem escape_seq {decl d : List Var} {ss : List Stmt} {tr : List Op} {o : Outcome}
    (h : ExecSeq decl ss tr o d) (hn : NoEscapeL ss) : o ≠ .brk ∧ o ≠ .cont :=
  match h with
  | .nil _ => by simp
  | .next _ hrest => escape_seq hrest (by simp only [NoEscapeL] at hn; exact hn.2)
  | .exit hs _ => escape_stmt hs (by simp only [NoEscapeL] at hn; exact hn.1)

theorem escape_block {ss : List Stmt} {tr : List Op} {o : Outcome} (h : ExecB ss tr o)
    (hn : NoEscapeL ss) : o ≠ .brk ∧ o ≠ .cont :=
  match h with
  | .run hseq => escape_seq hseq hn

end

/-! ## Every run is a walk -/

/-- Loop targets are `nop` nodes. -/
def CtxOK (G : Graph) (ctx : Ctx) : Prop :=
  ∀ e n, ctx.loop = some (e, n) → G.op e = .nop ∧ G.op n = .nop

/-- Where a lowered piece leaves the graph, by how its run ended: `after` is
the builder's current node, `pend` the variables a `break` or `continue`
still ends before it jumps. -/
def Concl (G : Graph) (loop : Option (Nat × Nat)) (pend : List Var) (c : Nat) (after : Option Nat)
    (tr : List Op) : Outcome → Prop
  | .normal => ∃ c', after = some c' ∧ Walk G c tr c'
  | .brk => ∀ e n, loop = some (e, n) → Walk G c (tr ++ fin pend) e
  | .cont => ∀ e n, loop = some (e, n) → Walk G c (tr ++ fin pend) n
  | .ret => ∃ m, Walk G c tr m
  | .stop => ∃ m, Walk G c tr m

theorem concl_after {G : Graph} {loop : Option (Nat × Nat)} {pend : List Var} {c c1 : Nat}
    {after after' : Option Nat} {xs tr : List Op} {o : Outcome} (hw : Walk G c xs c1)
    (h : Concl G loop pend c1 after tr o)
    (hn : ∀ c', after = some c' → ∃ c'', after' = some c'' ∧ Walk G c' [] c'') :
    Concl G loop pend c after' (xs ++ tr) o := by
  cases o <;> simp only [Concl] at h ⊢
  · obtain ⟨c', ha, hw'⟩ := h
    obtain ⟨c'', ha', hw''⟩ := hn c' ha
    exact ⟨c'', ha', by simpa using hw.trans (hw'.trans hw'')⟩
  · intro e n hl
    simpa [List.append_assoc] using hw.trans (h e n hl)
  · intro e n hl
    simpa [List.append_assoc] using hw.trans (h e n hl)
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, hw.trans hm⟩
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, hw.trans hm⟩

theorem concl_other {G : Graph} {loop : Option (Nat × Nat)} {pend : List Var} {c : Nat}
    {after after' : Option Nat} {tr : List Op} {o : Outcome} (hne : o ≠ .normal)
    (h : Concl G loop pend c after tr o) : Concl G loop pend c after' tr o := by
  cases o <;> simp only [Concl] at h ⊢ <;> first | exact absurd rfl hne | exact h

theorem concl_walk {G : Graph} {loop : Option (Nat × Nat)} {pend : List Var} {c : Nat}
    {after : Option Nat} {tr : List Op} {o : Outcome} (h : Concl G loop pend c after tr o)
    (hesc : loop = none → o ≠ .brk ∧ o ≠ .cont) : ∃ m, Walk G c tr m := by
  cases o <;> simp only [Concl] at h
  · obtain ⟨c', -, hw⟩ := h
    exact ⟨c', hw⟩
  · cases hl : loop with
    | none => exact absurd rfl (hesc hl).1
    | some en => exact (h en.1 en.2 hl).prefix (List.prefix_append _ _)
  · cases hl : loop with
    | none => exact absurd rfl (hesc hl).2
    | some en => exact (h en.1 en.2 hl).prefix (List.prefix_append _ _)
  · exact h
  · exact h

/-- What a loop's iterations reach, from its head node. -/
def LoopConcl (G : Graph) (head stop : Nat) (tr : List Op) : Outcome → Prop
  | .normal => Walk G head tr stop
  | .ret => ∃ m, Walk G head tr m
  | .stop => ∃ m, Walk G head tr m
  | .brk => False
  | .cont => False


theorem loop_facts {h : Head} {post : Option Simple} {body : List Stmt} {b1 : B} {G : Graph}
    (hG : Ext (loopCore h post body b1) G) :
    Ext (lowerTest h (b1.size + 2) b1.loopStart) G ∧
    Ext (loopBody h body b1) G ∧
    CtxOK G ⟨some (b1.size + 2, b1.size + 1), []⟩ ∧
    G.op (b1.size + 2) = .nop ∧
    (∀ cb, (loopBody h body b1).cur = some cb → Walk G cb [] (b1.size + 1)) ∧
    Ext (loopPost h post body b1) G ∧
    (∀ cp, (loopPost h post body b1).cur = some cp → Walk G cp [] b1.size) := by
  have hGc := hG
  unfold loopCore at hGc
  have hGpl : Ext ((loopPost h post body b1).link b1.size) G := Ext.of_bext (bext_setCur _ _) hGc
  have hGp : Ext (loopPost h post body b1) G := Ext.of_bext (bext_link _ _) hGpl
  have hGp' := hGp
  unfold loopPost at hGp'
  have hGbl : Ext ((loopBody h body b1).link (b1.size + 1)) G :=
    Ext.of_bext ((bext_setCur _ _).trans (bext_lowerOpt _ _)) hGp'
  have hGb : Ext (loopBody h body b1) G := Ext.of_bext (bext_link _ _) hGbl
  have hGb' := hGb
  unfold loopBody at hGb'
  have hGt : Ext (lowerTest h (b1.size + 2) b1.loopStart) G :=
    Ext.of_bext (bext_lowerBlock _ _ _) hGb'
  have hGs : Ext b1.loopStart G := Ext.of_bext (bext_lowerTest _ _ _) hGt
  obtain ⟨hH, hN, hS⟩ := loopStart_ops hGs
  refine ⟨hGt, hGb, ?_, hS, ?_, hGp, ?_⟩
  · intro e n hl
    simp only [Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨hS, hN⟩
  · exact fun cb hcb => Walk.edge_nop (hGbl.2 _ _ (link_mem hcb _)) hN
  · exact fun cp hcp => Walk.edge_nop (hGpl.2 _ _ (link_mem hcp _)) hH

mutual

theorem thm_stmt {s : Stmt} {tr : List Op} {o : Outcome} (h : ExecS s tr o) :
    ∀ (ctx : Ctx) (decl : List Var) (b : B) (c : Nat) (G : Graph), b.cur = some c →
      Ext (lowerStmt ctx decl s b).1 G → CtxOK G ctx → (ctx.loop = none → NoEscape s) →
      Concl G ctx.loop (decl ++ ctx.pending) c (lowerStmt ctx decl s b).1.cur tr o :=
  match h with
  | .simple hs => by
      intro ctx decl b c G hc hG _ _
      simp only [lowerStmt, Concl] at hG ⊢
      exact thm_simple hs b c G hc hG
  | @ExecS.iteT cnd t f _ _ _ hcnd hb => by
      intro ctx decl b c G hc hG hok hesc
      simp only [lowerStmt] at hG ⊢
      generalize hb1 : lowerE cnd .read none b = b1 at hG ⊢
      generalize hb3 : lowerBlock ⟨ctx.loop, decl ++ ctx.pending⟩ t (b1.newNode .nop) = b3 at hG ⊢
      have hG5 := Ext.of_bext ((bext_link _ _).trans (bext_setCur _ _)) hG
      have hG3l : Ext (b3.link b1.size) G :=
        Ext.of_bext ((bext_setCur _ _).trans (bext_lowerBlock _ _ _)) hG5
      have hG3 : Ext b3 G := Ext.of_bext (bext_link _ _) hG3l
      have hG2 : Ext (b1.newNode .nop) G := by
        rw [← hb3] at hG3
        exact Ext.of_bext (bext_lowerBlock _ _ _) hG3
      have hG1 : Ext b1 G := Ext.of_bext (bext_newNode _ _) hG2
      obtain ⟨c1, hc1, hw1⟩ := thm_e hcnd b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b1.size = .nop := by
        rw [hG2.1 b1.size (by simp [B.newNode])]
        simp [B.newNode, upd]
      have hblk := thm_block hb ⟨ctx.loop, decl ++ ctx.pending⟩ (b1.newNode .nop) c1 G hc1
        (by rw [hb3]; exact hG3) hok
        (fun hn => by have := hesc hn; simp only [NoEscape] at this; exact this.1)
      rw [hb3] at hblk
      exact concl_after hw1 hblk
        (fun c3 hc3 => ⟨b1.size, rfl, Walk.edge_nop (hG3l.2 _ _ (link_mem hc3 _)) hjoin⟩)
  | @ExecS.iteF cnd t f _ _ _ hcnd hb => by
      intro ctx decl b c G hc hG hok hesc
      simp only [lowerStmt] at hG ⊢
      generalize hb1 : lowerE cnd .read none b = b1 at hG ⊢
      generalize hb3 : lowerBlock ⟨ctx.loop, decl ++ ctx.pending⟩ t (b1.newNode .nop) = b3 at hG ⊢
      generalize hb5 : lowerBlock ⟨ctx.loop, decl ++ ctx.pending⟩ f ((b3.link b1.size).setCur b1.cur)
        = b5 at hG ⊢
      have hG5l : Ext (b5.link b1.size) G := Ext.of_bext (bext_setCur _ _) hG
      have hG5 : Ext b5 G := Ext.of_bext (bext_link _ _) hG5l
      have hG4 : Ext ((b3.link b1.size).setCur b1.cur) G := by
        rw [← hb5] at hG5
        exact Ext.of_bext (bext_lowerBlock _ _ _) hG5
      have hG3 : Ext b3 G := Ext.of_bext ((bext_link _ _).trans (bext_setCur _ _)) hG4
      have hG2 : Ext (b1.newNode .nop) G := by
        rw [← hb3] at hG3
        exact Ext.of_bext (bext_lowerBlock _ _ _) hG3
      have hG1 : Ext b1 G := Ext.of_bext (bext_newNode _ _) hG2
      obtain ⟨c1, hc1, hw1⟩ := thm_e hcnd b c G hc (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hjoin : G.op b1.size = .nop := by
        rw [hG2.1 b1.size (by simp [B.newNode])]
        simp [B.newNode, upd]
      have hc4 : ((b3.link b1.size).setCur b1.cur).cur = some c1 := hc1
      have hblk := thm_block hb ⟨ctx.loop, decl ++ ctx.pending⟩ _ c1 G hc4
        (by rw [hb5]; exact hG5) hok
        (fun hn => by have := hesc hn; simp only [NoEscape] at this; exact this.2)
      rw [hb5] at hblk
      exact concl_after hw1 hblk
        (fun c5 hc5 => ⟨b1.size, rfl, Walk.edge_nop (hG5l.2 _ _ (link_mem hc5 _)) hjoin⟩)
  | @ExecS.loop init hd post body _ _ _ o hi hp hl => by
      intro ctx decl b c G hc hG hok hesc
      rw [lowerStmt_loop] at hG ⊢
      dsimp only at hG ⊢
      generalize hb0 : lowerOpt init b = b0 at hG ⊢
      generalize hb1 : lowerPre hd b0 = b1 at hG ⊢
      have hGc : Ext (loopCore hd post body b1) G := Ext.of_bext (bext_emitAll _ _) hG
      have hGs : Ext b1.loopStart G := Ext.of_bext (bext_loopCore_start _ _ _ _) hGc
      have hG1 : Ext b1 G := Ext.of_bext (bext_loopStart _) hGs
      have hG0 : Ext b0 G := by
        rw [← hb1] at hG1
        exact Ext.of_bext (bext_lowerPre _ _) hG1
      obtain ⟨c0, hc0, hw0⟩ := thm_opt hi b c G hc (by rw [hb0]; exact hG0)
      rw [hb0] at hc0
      obtain ⟨c1, hc1, hw1⟩ := thm_pre hp b0 c0 G hc0 (by rw [hb1]; exact hG1)
      rw [hb1] at hc1
      have hw2 : Walk G c1 [] b1.size := Walk.edge_nop (loopStart_edge hc1 hGs) (loopStart_ops hGs).1
      have hlc := thm_loop hl b1 G hGc
      have hcs : (loopCore hd post body b1).cur = some (b1.size + 2) := by unfold loopCore; rfl
      cases o <;> simp only [Concl, LoopConcl, loopFin] at hlc ⊢
      · obtain ⟨c3, hc3, hw3⟩ := walk_emitAll _ (fin_ne_nop _) _ _ hcs hG
        exact ⟨c3, hc3, by simpa using hw0.trans (hw1.trans (hw2.trans (hlc.trans hw3)))⟩
      · obtain ⟨m, hm⟩ := hlc
        exact ⟨m, by simpa using hw0.trans (hw1.trans (hw2.trans hm))⟩
      · obtain ⟨m, hm⟩ := hlc
        exact ⟨m, by simpa using hw0.trans (hw1.trans (hw2.trans hm))⟩
  | @ExecS.loopStop init hd post body _ _ _ hi hp hpre => by
      intro ctx decl b c G hc hG _ _
      rw [lowerStmt_loop] at hG
      dsimp only at hG
      generalize hb0 : lowerOpt init b = b0 at hG
      generalize hb1 : lowerPre hd b0 = b1 at hG
      have hGc : Ext (loopCore hd post body b1) G := Ext.of_bext (bext_emitAll _ _) hG
      have hGs : Ext b1.loopStart G := Ext.of_bext (bext_loopCore_start _ _ _ _) hGc
      have hG1 : Ext b1 G := Ext.of_bext (bext_loopStart _) hGs
      have hG0 : Ext b0 G := by
        rw [← hb1] at hG1
        exact Ext.of_bext (bext_lowerPre _ _) hG1
      obtain ⟨c0, hc0, hw0⟩ := thm_opt hi b c G hc (by rw [hb0]; exact hG0)
      rw [hb0] at hc0
      obtain ⟨c1, -, hw1⟩ := thm_pre hp b0 c0 G hc0 (by rw [hb1]; exact hG1)
      simp only [Concl]
      exact (hw0.trans hw1).prefix hpre
  | .brk => by
      intro ctx decl b c G hc hG hok _
      simp only [Concl]
      intro e n hl
      simp only [lowerStmt, hl] at hG
      have hG1 := Ext.of_bext ((bext_link _ _).trans (bext_setCur _ _)) hG
      obtain ⟨c1, hc1, hw1⟩ := walk_emitAll _ (fin_ne_nop _) b c hc hG1
      have hedge := Walk.edge_nop (Ext.of_bext (bext_setCur _ _) hG |>.2 _ _ (link_mem hc1 e))
        (hok e n hl).1
      simpa using hw1.trans hedge
  | .cont => by
      intro ctx decl b c G hc hG hok _
      simp only [Concl]
      intro e n hl
      simp only [lowerStmt, hl] at hG
      have hG1 := Ext.of_bext ((bext_link _ _).trans (bext_setCur _ _)) hG
      obtain ⟨c1, hc1, hw1⟩ := walk_emitAll _ (fin_ne_nop _) b c hc hG1
      have hedge := Walk.edge_nop (Ext.of_bext (bext_setCur _ _) hG |>.2 _ _ (link_mem hc1 n))
        (hok e n hl).2
      simpa using hw1.trans hedge
  | .ret he => by
      intro ctx decl b c G hc hG _ _
      simp only [lowerStmt, Concl] at hG ⊢
      obtain ⟨c1, -, hw1⟩ := thm_e he b c G hc (Ext.of_bext (bext_setCur _ _) hG)
      exact ⟨c1, hw1⟩
  | .stopIn hs hpre => by
      intro ctx decl b c G hc hG hok hesc
      have hcl := thm_stmt hs ctx decl b c G hc hG hok hesc
      obtain ⟨m, hm⟩ := concl_walk hcl (fun hn => escape_stmt hs (hesc hn))
      simp only [Concl]
      exact hm.prefix hpre

theorem thm_seq {decl : List Var} {ss : List Stmt} {tr : List Op} {o : Outcome} {d : List Var}
    (h : ExecSeq decl ss tr o d) :
    ∀ (ctx : Ctx) (b : B) (c : Nat) (G : Graph), b.cur = some c →
      Ext (lowerStmts ctx decl ss b).1 G → CtxOK G ctx → (ctx.loop = none → NoEscapeL ss) →
      Concl G ctx.loop (d ++ ctx.pending) c (lowerStmts ctx decl ss b).1.cur tr o ∧
        (o = .normal → (lowerStmts ctx decl ss b).2 = d) :=
  match h with
  | .nil _ => by
      intro ctx b c G hc _ _ _
      refine ⟨?_, fun _ => by simp only [lowerStmts]⟩
      simp only [lowerStmts, Concl]
      exact ⟨c, hc, Walk.refl c⟩
  | @ExecSeq.next decl0 d0 s ss0 tr1 tr2 o0 hs hrest => by
      intro ctx b c G hc hG hok hesc
      simp only [lowerStmts, hc] at hG ⊢
      have hG1 : Ext (lowerStmt ctx decl0 s b).1 G := Ext.of_bext (bext_lowerStmts _ _ _ _) hG
      have h1 := thm_stmt hs ctx decl0 b c G hc hG1 hok
        (fun hn => by have := hesc hn; simp only [NoEscapeL] at this; exact this.1)
      simp only [Concl] at h1
      obtain ⟨c1, hc1, hw1⟩ := h1
      rw [lowerStmt_snd] at hG ⊢
      have h2 := thm_seq hrest ctx (lowerStmt ctx decl0 s b).1 c1 G hc1 hG hok
        (fun hn => by have := hesc hn; simp only [NoEscapeL] at this; exact this.2)
      exact ⟨concl_after hw1 h2.1 (fun c' h => ⟨c', h, Walk.refl c'⟩), h2.2⟩
  | @ExecSeq.exit decl0 s ss0 tr1 o0 hs hne => by
      intro ctx b c G hc hG hok hesc
      simp only [lowerStmts, hc] at hG ⊢
      have hG1 : Ext (lowerStmt ctx decl0 s b).1 G := Ext.of_bext (bext_lowerStmts _ _ _ _) hG
      have h1 := thm_stmt hs ctx decl0 b c G hc hG1 hok
        (fun hn => by have := hesc hn; simp only [NoEscapeL] at this; exact this.1)
      exact ⟨concl_other hne h1, fun h => absurd h hne⟩

theorem thm_block {ss : List Stmt} {tr : List Op} {o : Outcome} (h : ExecB ss tr o) :
    ∀ (ctx : Ctx) (b : B) (c : Nat) (G : Graph), b.cur = some c →
      Ext (lowerBlock ctx ss b) G → CtxOK G ctx → (ctx.loop = none → NoEscapeL ss) →
      Concl G ctx.loop ctx.pending c (lowerBlock ctx ss b).cur tr o :=
  match h with
  | @ExecB.run ss0 tr0 o0 d hseq => by
      intro ctx b c G hc hG hok hesc
      simp only [lowerBlock] at hG ⊢
      have hG1 : Ext (lowerStmts ctx [] ss0 b).1 G := Ext.of_bext (bext_emitAll _ _) hG
      obtain ⟨hcl, hd⟩ := thm_seq hseq ctx b c G hc hG1 hok hesc
      cases o0 <;> simp only [Concl, Outcome.closes, ite_true, Bool.false_eq_true, ite_false,
        List.append_nil] at hcl hd ⊢
      · obtain ⟨c1, hc1, hw1⟩ := hcl
        have hd' := hd trivial
        rw [hd'] at hG ⊢
        obtain ⟨c2, hc2, hw2⟩ := walk_emitAll _ (fin_ne_nop d) _ c1 hc1 hG
        exact ⟨c2, hc2, hw1.trans hw2⟩
      · intro e n hl
        simpa [fin, List.map_append, List.append_assoc] using hcl e n hl
      · intro e n hl
        simpa [fin, List.map_append, List.append_assoc] using hcl e n hl
      · exact hcl
      · exact hcl

theorem thm_loop {h : Head} {post : Option Simple} {body : List Stmt} {tr : List Op} {o : Outcome}
    (hl : ExecL h post body tr o) :
    ∀ (b1 : B) (G : Graph), Ext (loopCore h post body b1) G →
      LoopConcl G b1.size (b1.size + 2) tr o :=
  match hl with
  | .exit hx => by
      intro b1 G hG
      obtain ⟨hT, -, -, hS, -, -, -⟩ := loop_facts hG
      simp only [LoopConcl]
      exact exit_walk hx rfl hT hS
  | @ExecL.again _ _ _ trc tr0 tp rest ob o0 ht hb hob hp hrest => by
      intro b1 G hG
      obtain ⟨hT, hB, hok, -, hnext, hP, hback⟩ := loop_facts hG
      have hrec := thm_loop hrest b1 G hG
      obtain ⟨ct, hct, hwt⟩ := test_walk ht rfl hT
      have hcl := thm_block hb _ _ ct G hct hB hok (fun hn => by simp at hn)
      have hN : Walk G ct tr0 (b1.size + 1) := by
        rcases hob with rfl | rfl <;> simp only [Concl] at hcl
        · obtain ⟨cb, hcb, hwb⟩ := hcl
          simpa using hwb.trans (hnext cb hcb)
        · simpa [fin] using hcl _ _ rfl
      obtain ⟨cp, hcp, hwp⟩ := thm_opt hp _ (b1.size + 1) G rfl hP
      have hround : Walk G b1.size (trc ++ tr0 ++ tp) b1.size := by
        simpa using hwt.trans (hN.trans (hwp.trans (hback cp hcp)))
      cases o0 <;> simp only [LoopConcl] at hrec ⊢
      · simpa [List.append_assoc] using hround.trans hrec
      · obtain ⟨m, hm⟩ := hrec
        exact ⟨m, by simpa [List.append_assoc] using hround.trans hm⟩
      · obtain ⟨m, hm⟩ := hrec
        exact ⟨m, by simpa [List.append_assoc] using hround.trans hm⟩
  | .brk ht hb => by
      intro b1 G hG
      obtain ⟨hT, hB, hok, -, -, -, -⟩ := loop_facts hG
      obtain ⟨ct, hct, hwt⟩ := test_walk ht rfl hT
      have hcl := thm_block hb _ _ ct G hct hB hok (fun hn => by simp at hn)
      simp only [Concl] at hcl
      simp only [LoopConcl]
      simpa [fin] using hwt.trans (hcl _ _ rfl)
  | .leave ht hb ho => by
      intro b1 G hG
      obtain ⟨hT, hB, hok, -, -, -, -⟩ := loop_facts hG
      obtain ⟨ct, hct, hwt⟩ := test_walk ht rfl hT
      have hcl := thm_block hb _ _ ct G hct hB hok (fun hn => by simp at hn)
      rcases ho with rfl | rfl <;> simp only [Concl, LoopConcl] at hcl ⊢ <;>
        (obtain ⟨m, hm⟩ := hcl; exact ⟨m, hwt.trans hm⟩)
  | .stopTest ht hpre => by
      intro b1 G hG
      obtain ⟨hT, -, -, -, -, -, -⟩ := loop_facts hG
      obtain ⟨ct, -, hwt⟩ := test_walk ht rfl hT
      simp only [LoopConcl]
      exact hwt.prefix hpre
  | @ExecL.stopPost _ _ _ trc tr0 tp pre ob ht hb hob hp hpre => by
      intro b1 G hG
      obtain ⟨hT, hB, hok, -, hnext, hP, -⟩ := loop_facts hG
      obtain ⟨ct, hct, hwt⟩ := test_walk ht rfl hT
      have hcl := thm_block hb _ _ ct G hct hB hok (fun hn => by simp at hn)
      have hN : Walk G ct tr0 (b1.size + 1) := by
        rcases hob with rfl | rfl <;> simp only [Concl] at hcl
        · obtain ⟨cb, hcb, hwb⟩ := hcl
          simpa using hwb.trans (hnext cb hcb)
        · simpa [fin] using hcl _ _ rfl
      obtain ⟨cp, -, hwp⟩ := thm_opt hp _ (b1.size + 1) G rfl hP
      obtain ⟨m, hm⟩ := hwp.prefix hpre
      simp only [LoopConcl]
      exact ⟨m, by simpa using hwt.trans (hN.trans hm)⟩

end

/-! ## The function body -/

/-- ownership.pleb:1539-1545: each reference parameter borrows from a
variable standing for the caller's place. -/
def paramOps (params : List (Var × Bool × Var)) : List Op :=
  params.map fun p => .borrow p.2.2 [] p.1 p.2.1

/-- ownership.pleb:1537-1538: the entry node 0, current. -/
def lowerStart : B := ⟨fun _ => .nop, fun _ => [], 1, some 0⟩

/-- ownership.pleb:1537-1546: the parameters, then the body's statements in
the top scope, which no `end` closes. -/
def lowerFn (params : List (Var × Bool × Var)) (body : List Stmt) : B :=
  (lowerStmts ⟨none, []⟩ [] body (lowerStart.emitAll (paramOps params))).1

def graphOf (b : B) : Graph := ⟨b.op, b.succ⟩

/-- **Lowering is complete.** Every run of a function body, cut off at any
point, performs the operations along some walk from the entry of the
lowered graph. -/
theorem lowered_runs_walk (params : List (Var × Bool × Var)) (body : List Stmt)
    (hesc : NoEscapeL body) {tr : List Op} {o : Outcome} {d : List Var}
    (h : ExecSeq [] body tr o d) :
    ∃ m, Walk (graphOf (lowerFn params body)) 0 (paramOps params ++ tr) m := by
  have hG : Ext (lowerFn params body) (graphOf (lowerFn params body)) :=
    ⟨fun _ _ => rfl, fun _ _ h => h⟩
  have hG0 := Ext.of_bext (bext_lowerStmts _ _ _ _) hG
  have hpn : ∀ o ∈ paramOps params, o ≠ .nop := by
    intro o ho
    simp only [paramOps, List.mem_map] at ho
    obtain ⟨p, -, rfl⟩ := ho
    simp
  obtain ⟨c0, hc0, hw0⟩ := walk_emitAll _ hpn lowerStart 0 rfl hG0
  have hcl := (thm_seq h ⟨none, []⟩ _ c0 _ hc0 hG (fun e n hl => by simp at hl)
    (fun _ => hesc)).1
  obtain ⟨m, hm⟩ := concl_walk hcl (fun _ => escape_seq h hesc)
  exact ⟨m, hw0.trans hm⟩

end

end PlebOwnership

#print axioms PlebOwnership.lowered_runs_walk
