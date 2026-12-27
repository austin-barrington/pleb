set_option warningAsError true

/-!
# Executable Differential Oracle for `OwnershipFlow` / `OwnershipWorklist`

Implements a decidable, finite-state executable mirror of `OwnershipFlow.lean`
and `OwnershipWorklist.lean` so `hardening/check-ownership-oracle.py` can
cross-check 1,000+ generated Pleb programs (moves, partial moves, re-init,
borrows, reborrows, loops, branches) against `pleb check`.

Input file format (one case per line, fields separated by `|`):
  `CASE <id>`
  `NODES <count>`
  `OP <id> <op> <succ,succ,...>`
where `<op>` is one of:
  - `nop`
  - `reset <var>`
  - `finish <var>`
  - `use <var>`
  - `access <var> <path> <read|move|write>`
  - `borrow <var> <path> <dest> <mut|imm>`
  - `transfer <src> <dest> <consume|reborrow>`
where `<path>` is `-` (empty) or `.`-separated selectors (`*` for `anyIndex`).
Output: one line per case: `OK <id>` or `ERR <id> <reason>`.
-/

namespace OwnershipOracle

inductive Sel where
  | field (s : String)
  | anyIndex
  deriving DecidableEq

structure Place where
  root : Nat
  path : List Sel
  deriving DecidableEq

structure Loan where
  origin : Place
  mutable : Bool
  site : Nat
  ancestors : List (Nat × Nat)
  deriving DecidableEq

inductive Access where
  | read
  | move
  | write
  deriving DecidableEq

inductive Op where
  | nop
  | reset (v : Nat)
  | finish (v : Nat)
  | use (v : Nat)
  | access (v : Nat) (p : List Sel) (k : Access)
  | borrow (v : Nat) (p : List Sel) (d : Nat) (m : Bool)
  | transfer (src dest : Nat) (consume : Bool)

def compat : Sel → Sel → Bool
  | .field a, .field b => a == b
  | .anyIndex, _ => true
  | _, .anyIndex => true

def comparePath : List Sel → List Sel → Bool
  | [], _ => true
  | _, [] => true
  | a :: as, b :: bs => compat a b && comparePath as bs

def overlaps (a b : Place) : Bool :=
  a.root == b.root && comparePath a.path b.path

def coversPath : List Sel → List Sel → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && x != .anyIndex && coversPath xs ys

def contains (a b : Place) : Bool :=
  a.root == b.root && coversPath a.path b.path

def capPath (p : List Sel) : List Sel :=
  if p.length > 16 then p.take 16 else p

def insertDedup [BEq α] (x : α) (xs : List α) : List α :=
  if xs.contains x then xs else xs ++ [x]

def derive (target : Place) (mutable : Bool) (site : Nat) (parent : Loan) : Loan :=
  { origin := ⟨parent.origin.root, capPath (parent.origin.path ++ target.path)⟩
    mutable := mutable
    site := site
    ancestors := insertDedup (target.root, parent.site) parent.ancestors }

structure State where
  moved : List Place
  loans : List (Nat × List Loan)

def State.empty : State := ⟨[], []⟩

def loansOf (ls : List (Nat × List Loan)) (h : Nat) : Option (List Loan) :=
  match ls.find? (fun p => p.1 == h) with
  | some (_, items) => some items
  | none => none

def holds (s : State) (h : Nat) : Bool :=
  (loansOf s.loans h).isSome

def removeLoans (ls : List (Nat × List Loan)) (h : Nat) : List (Nat × List Loan) :=
  ls.filter (fun p => p.1 != h)

def setLoans (ls : List (Nat × List Loan)) (h : Nat) (items : List Loan) : List (Nat × List Loan) :=
  (removeLoans ls h) ++ [(h, items)]

def movedHit (s : State) (t : Place) : Bool :=
  s.moved.any (fun m => overlaps m t)

def conflictHit (s : State) (c : Loan) (ignore : Option Nat) : Bool :=
  s.loans.any fun (h, ls) =>
    ignore != some h &&
    ls.any fun l =>
      !(c.ancestors.contains (h, l.site)) &&
      overlaps c.origin l.origin &&
      (c.mutable || l.mutable)

def origins (s : State) (target : Place) (mutable : Bool) (site : Nat) : List Loan :=
  match loansOf s.loans target.root with
  | some ps => ps.map (derive target mutable site)
  | none => [{ origin := target, mutable := mutable, site := site, ancestors := [] }]

def originsErr (s : State) (target : Place) (mutable : Bool) : Bool :=
  mutable && match loansOf s.loans target.root with
    | some ps => ps.any (fun p => !p.mutable)
    | none => false

def resetState (s : State) (v : Nat) : State :=
  ⟨s.moved.filter (fun p => p.root != v), removeLoans s.loans v⟩

def stripLoan (holder : Nat) (l : Loan) : Loan :=
  { l with ancestors := l.ancestors.filter (fun p => p.1 != holder) }

def replaceLoans (s : State) (holder : Nat) (items : List Loan) : State :=
  let r := resetState s holder
  let updated := (setLoans r.loans holder items).map fun (h, ls) =>
    (h, ls.foldl (fun acc l => insertDedup (stripLoan holder l) acc) [])
  ⟨r.moved, updated⟩

def accessStep (s : State) (t : Place) (k : Access) : Except String State :=
  let holder := holds s t.root
  let movedBad :=
    if k != .write || !t.path.isEmpty then
      if k == .write && !holder then
        s.moved.any (fun m => overlaps m t && !contains t m)
      else movedHit s t
    else false
  if movedBad then .error "E038"
  else if holder then
    if k == .move && !t.path.isEmpty then .error "E039"
    else if originsErr s t (k == .write) then .error "E041"
    else
      let ls := origins s t (k == .write) 0
      if ls.any (fun l => movedHit s l.origin) then .error "E038"
      else if ls.any (fun l => conflictHit s l none) then .error "E031/E032"
      else .ok s
  else
    let c : Loan := ⟨t, k != .read, 0, []⟩
    if conflictHit s c none then .error "E031/E032"
    else match k with
      | .read => .ok s
      | .move => .ok ⟨insertDedup t s.moved, s.loans⟩
      | .write => .ok ⟨s.moved.filter (fun p => !contains t p), s.loans⟩

def applyOp (site : Nat) (op : Op) (s : State) : Except String State :=
  match op with
  | .nop => .ok s
  | .reset v => .ok (resetState s v)
  | .finish v =>
      let bad := s.loans.any fun (h, ls) => h != v && ls.any (fun l => l.origin.root == v)
      if bad then .error "E033" else .ok (resetState s v)
  | .use v =>
      if movedHit s ⟨v, []⟩ then .error "E038" else .ok s
  | .access v p k => accessStep s ⟨v, p⟩ k
  | .borrow v p d m =>
      let t : Place := ⟨v, p⟩
      if movedHit s t then .error "E030"
      else if originsErr s t m then .error "E041"
      else
        let ls := origins s t m site
        if ls.any (fun l => movedHit s l.origin) then .error "E030"
        else if ls.any (fun l => conflictHit s l (some d)) then .error "E031/E032"
        else .ok (replaceLoans s d ls)
  | .transfer src dest consume =>
      if movedHit s ⟨src, []⟩ then .error "E038"
      else match loansOf s.loans src with
        | none => .error "E033"
        | some ls =>
            let anyMut := ls.any (·.mutable)
            let derived := if consume then ls else origins s ⟨src, []⟩ anyMut site
            if !consume && originsErr s ⟨src, []⟩ anyMut then .error "E041"
            else if derived.any (fun l => conflictHit s l (some src)) then .error "E031/E032"
            else
              let next := replaceLoans s dest derived
              if consume && src != dest then
                let r := resetState next src
                .ok ⟨insertDedup ⟨src, []⟩ r.moved, r.loans⟩
              else .ok next

def retainLive (s : State) (live : List Nat) : State :=
  ⟨s.moved, s.loans.filter (fun (h, _) => live.contains h)⟩

def mergeStates (a b : State) (live : List Nat) : State × Bool × Bool × Bool :=
  let moved := b.moved.foldl (fun acc p => insertDedup p acc) a.moved
  let changed0 := moved.length != a.moved.length
  let unbound0 := a.loans.any fun (h, _) => live.contains h && (loansOf b.loans h).isNone
  let step := b.loans.foldl (fun (loans, ch, unb, mix) (h, ys) =>
    if !live.contains h then (loans, ch, unb, mix)
    else
      match loansOf loans h with
      | none =>
          (setLoans loans h ys, ch || !ys.isEmpty, true, mix)
      | some xs =>
          let mix' := mix || match xs.head?, ys.head? with
            | some x0, some y0 => x0.mutable != y0.mutable
            | _, _ => false
          let merged := ys.foldl (fun acc l => insertDedup l acc) xs
          (setLoans loans h merged, ch || merged.length != xs.length, unb, mix')
  ) (a.loans, changed0, unbound0, false)
  (⟨moved, step.1⟩, step.2.1, step.2.2.1, step.2.2.2)

def holderDef (op : Op) : Option Nat :=
  match op with
  | .borrow _ _ d _ => some d
  | .transfer _ d _ => some d
  | _ => none

def isHolder (flags : Array Bool) (v : Nat) : Bool :=
  flags.getD v false

def setEq (a b : List Nat) : Bool :=
  a.length == b.length && a.all (fun x => b.contains x)

def analyze (ops : Array Op) (succs : Array (List Nat)) (maxVar : Nat) : Except String Unit :=
  let count := ops.size
  if count == 0 then .ok ()
  else
    let flags := ops.foldl (fun arr op =>
      match holderDef op with
      | some d => if d < arr.size then arr.set! d true else arr
      | none => arr) (Array.replicate (maxVar + 1) false)
    let preds := Id.run do
      let mut ps : Array (List Nat) := Array.replicate count []
      for i in [0:count] do
        for m in succs.getD i [] do
          if m < count then
            ps := ps.set! m (insertDedup i (ps.getD m []))
      return ps
    let liveIn : Except String (Array (List Nat)) := Id.run do
      let mut lin : Array (List Nat) := Array.replicate count []
      let mut queue : List Nat := (List.range count).reverse
      let mut steps := 0
      let cap := count * 256 + 16
      while !queue.isEmpty && steps < cap do
        steps := steps + 1
        let id := queue.head!
        queue := queue.tail!
        let mut live : List Nat := []
        for m in succs.getD id [] do
          if m < count then
            for v in lin.getD m [] do
              live := insertDedup v live
        match ops.getD id .nop with
        | .transfer src dst _ =>
            live := live.filter (· != dst)
            if isHolder flags src then live := insertDedup src live
        | .borrow src _ dst _ =>
            live := live.filter (· != dst)
            if isHolder flags src then live := insertDedup src live
        | .use v | .access v _ _ =>
            if isHolder flags v then live := insertDedup v live
        | .reset v | .finish v =>
            live := live.filter (· != v)
        | .nop => ()
        if !setEq (lin.getD id []) live then
          lin := lin.set! id live
          queue := queue ++ preds.getD id []
      if !queue.isEmpty then return .error "E203"
      return .ok lin
    match liveIn with
    | .error e => .error e
    | .ok lin =>
      Id.run do
        let mut entering : Array State := Array.replicate count State.empty
        let mut present : Array Bool := (Array.replicate count false).set! 0 true
        let mut queue : List Nat := [0]
        let mut steps := 0
        let cap := count * 1024 + 16
        let mut unbound := false
        let mut mixed := false
        while !queue.isEmpty && steps < cap do
          steps := steps + 1
          let id := queue.head!
          queue := queue.tail!
          let st := retainLive (entering.getD id State.empty) (lin.getD id [])
          match applyOp id (ops.getD id .nop) st with
          | .error e => return .error e
          | .ok nxt =>
            for m in succs.getD id [] do
              if m < count then
                let mlive := lin.getD m []
                if present.getD m false then
                  let (merged, ch, unb, mix) := mergeStates (entering.getD m State.empty) nxt mlive
                  if unb then unbound := true
                  if mix then mixed := true
                  entering := entering.set! m merged
                  if ch then queue := queue ++ [m]
                else
                  entering := entering.set! m (retainLive nxt mlive)
                  present := present.set! m true
                  queue := queue ++ [m]
        if !queue.isEmpty then return .error "E203"
        if mixed then return .error "E041"
        if unbound then return .error "E033"
        return .ok ()

def parsePath (s : String) : List Sel :=
  if s == "-" then []
  else (s.splitOn ".").map (fun p => if p == "*" then .anyIndex else .field p)

def parseSuccs (s : String) : List Nat :=
  if s == "-" || s == "" then []
  else (s.splitOn ",").filterMap String.toNat?

def parseOp (toks : List String) : Op × Nat :=
  match toks with
  | ["nop"] => (.nop, 0)
  | ["reset", v] => let n := v.toNat!; (.reset n, n)
  | ["finish", v] => let n := v.toNat!; (.finish n, n)
  | ["use", v] => let n := v.toNat!; (.use n, n)
  | ["access", v, p, "read"] => let n := v.toNat!; (.access n (parsePath p) .read, n)
  | ["access", v, p, "move"] => let n := v.toNat!; (.access n (parsePath p) .move, n)
  | ["access", v, p, "write"] => let n := v.toNat!; (.access n (parsePath p) .write, n)
  | ["borrow", v, p, d, "mut"] =>
      let nv := v.toNat!; let nd := d.toNat!; (.borrow nv (parsePath p) nd true, max nv nd)
  | ["borrow", v, p, d, "imm"] =>
      let nv := v.toNat!; let nd := d.toNat!; (.borrow nv (parsePath p) nd false, max nv nd)
  | ["transfer", s, d, "consume"] =>
      let ns := s.toNat!; let nd := d.toNat!; (.transfer ns nd true, max ns nd)
  | ["transfer", s, d, "reborrow"] =>
      let ns := s.toNat!; let nd := d.toNat!; (.transfer ns nd false, max ns nd)
  | _ => (.nop, 0)

def flushCase (id : String) (count : Nat) (ops : Array Op) (succs : Array (List Nat)) (maxVar : Nat) : IO Unit :=
  if id == "" then pure ()
  else
    match analyze (ops.extract 0 count) (succs.extract 0 count) maxVar with
    | .ok () => IO.println s!"OK {id}"
    | .error e => IO.println s!"ERR {id} {e}"

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let text ← IO.FS.readFile path
    let mut curId := ""
    let mut count := 0
    let mut ops : Array Op := #[]
    let mut succs : Array (List Nat) := #[]
    let mut maxVar := 0
    for rawLine in text.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty then continue
      let parts := line.splitOn " "
      match parts with
      | ["CASE", id] =>
          flushCase curId count ops succs maxVar
          curId := id
          count := 0
          ops := #[]
          succs := #[]
          maxVar := 0
      | ["NODES", n] =>
          count := n.toNat!
          ops := Array.replicate count .nop
          succs := Array.replicate count []
      | "OP" :: idStr :: succStr :: rest =>
          let idx := idStr.toNat!
          let (op, mv) := parseOp rest
          if mv > maxVar then maxVar := mv
          if idx < ops.size then
            ops := ops.set! idx op
            succs := succs.set! idx (parseSuccs succStr)
      | _ => throw (IO.userError s!"bad oracle line: {line}")
    flushCase curId count ops succs maxVar
    return 0
  | _ =>
    IO.eprintln "usage: VerifyOwnershipOracle <cases.txt>"
    return 2

end OwnershipOracle

def main (args : List String) : IO UInt32 := OwnershipOracle.main args
