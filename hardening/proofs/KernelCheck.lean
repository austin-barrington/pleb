import KernelRules

/-!
# Kernel certificate checker

`pleb check --certificates` prints, for a module whose laws the kernel
accepted, the parsed module: its syntax nodes, the checker's types, its
definitions, constants, choices and laws with their proof scripts. This file
replays such a certificate independently of the kernel.

* `red` reduces an expression to a symbolic term, and `red_sound` proves the
  term is what the expression evaluates to, using the rules of
  `KernelRules.lean`.
* `chk` checks a proof script, and `chk_sound` proves an accepted script
  establishes `Hold` for its goal.
* `checkLaws_sound`: every law `checkLaws` accepts is a `ValidLaw` of the
  program read from the certificate.
* `main` reads certificate files and runs `checkLaws` on each.

The reading of a certificate into a program (`KernelCheck.build`) is the
trusted part. So the guarantee is: a law is replayed only if it holds in the
module as `build` reads it, whatever the kernel did.

Run with `lean --run KernelCheck.lean FILE...` with `KernelRules` compiled
on `LEAN_PATH` (see `hardening/replay-certificates.sh`).
-/

set_option warningAsError true


/-! ## Reduction

The checker re-derives every law the kernel accepted, using only rules whose
soundness `KernelRules.lean` proves. Its input is the module's source, read
from the certificate, in a syntax `Ax` that is `Ex` with list literals
annotated by their element type, which comes from the type checker. The
annotation only guides the reducer: the meaning of an `Ax` is its `erase`,
an `Ex`. -/

namespace KernelRules

inductive Ax where
  | name (x : String)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | tup (as : List Ax)
  | list (τ : Ty) (as : List Ax)
  | neg (a : Ax)
  | not (a : Ax)
  | and (l r : Ax)
  | or (l r : Ax)
  | bin (o : BOp) (l r : Ax)
  | ite (c y n : Ax)
  | ctor (ty tag : String) (as : List Ax)
  | proj (a : Ax) (i : Nat)
  | case (a : Ax) (arms : List (String × List String × Ax))
  | call (f : String) (as : List Ax)
  | filter (a : Ax) (f : String)
  | sorted (a : Ax)
  | sum (a : Ax)
  | len (a : Ax)
  | clone (a : Ax)

inductive Sx where
  | ret (as : List Ax)
  | bind (xs : List String) (a : Ax)
  | assign (x : String) (a : Ax)
  | ite (c : Ax) (y n : List Sx)

mutual
def Ax.erase : Ax → Ex
  | .name x => .name x
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .str s
  | .tup as => .tup (Ax.eraseL as)
  | .list _ as => .list (Ax.eraseL as)
  | .neg a => .neg a.erase
  | .not a => .not a.erase
  | .and l r => .and l.erase r.erase
  | .or l r => .or l.erase r.erase
  | .bin o l r => .bin o l.erase r.erase
  | .ite c y n => .ite c.erase y.erase n.erase
  | .ctor T g as => .ctor T g (Ax.eraseL as)
  | .proj a i => .proj a.erase i
  | .case a arms => .case a.erase (Ax.eraseArms arms)
  | .call f as => .call f (Ax.eraseL as)
  | .filter a f => .filter a.erase f
  | .sorted a => .sorted a.erase
  | .sum a => .sum a.erase
  | .len a => .len a.erase
  | .clone a => .clone a.erase
def Ax.eraseL : List Ax → List Ex
  | [] => []
  | a :: as => a.erase :: Ax.eraseL as
def Ax.eraseArms : List (String × List String × Ax) → List (String × List String × Ex)
  | [] => []
  | (g, xs, a) :: arms => (g, xs, a.erase) :: Ax.eraseArms arms
end

mutual
def Sx.erase : Sx → St
  | .ret as => .ret (Ax.eraseL as)
  | .bind xs a => .bind xs a.erase
  | .assign x a => .assign x a.erase
  | .ite c y n => .ite c.erase (Sx.eraseL y) (Sx.eraseL n)
def Sx.eraseL : List Sx → List St
  | [] => []
  | s :: ss => s.erase :: Sx.eraseL ss
end

theorem Ax.eraseL_length : ∀ as : List Ax, (Ax.eraseL as).length = as.length
  | [] => rfl
  | _ :: as => by simp [Ax.eraseL, Ax.eraseL_length as]

/-- The first arm for a tag, in annotated syntax. -/
def findArmA : List (String × List String × Ax) → String → Option (List String × Ax)
  | [], _ => none
  | (g, xs, a) :: arms, tag => if g = tag then some (xs, a) else findArmA arms tag

theorem findArmA_erase : ∀ (arms : List (String × List String × Ax)) tag xs a,
    findArmA arms tag = some (xs, a) → findArm (Ax.eraseArms arms) tag = some (xs, a.erase)
  | [], _, _, _, h => by simp [findArmA] at h
  | (g, ys, b) :: arms, tag, xs, a, h => by
      simp only [findArmA] at h
      simp only [Ax.eraseArms, findArm]
      split at h
      · rename_i hg; simp at h; obtain ⟨rfl, rfl⟩ := h; simp [hg]
      · rename_i hg; simp only [hg, ↓reduceIte]; exact findArmA_erase arms tag xs a h

/-- A program as the checker reads it: declarations, annotated definitions
and constants. Its meaning is `prog`. -/
structure CFn where
  params : List String
  body : List Sx

structure CProg where
  decls : Decls
  fns : String → Option CFn
  consts : String → Option Ax

def CProg.prog (Q : CProg) : Prog where
  decls := Q.decls
  fns := fun f => (Q.fns f).map (fun fn => ⟨fn.params, Sx.eraseL fn.body⟩)
  consts := fun x => (Q.consts x).map Ax.erase

/-! ## Typed environments

The reducer keeps each name's term with its type. -/

abbrev TT := String → Option (Term × Ty)

def TT.fst (s : TT) : TEnv := fun x => (s x).map Prod.fst

def TT.upd (s : TT) (x : String) (p : Term × Ty) : TT := fun y => if y = x then some p else s y

def TT.updAll (s : TT) : List String → List (Term × Ty) → TT
  | x :: xs, p :: ps => (s.upd x p).updAll xs ps
  | _, _ => s

def nullTT : TT := fun _ => none

def lookupTT : List TT → TT
  | [], _ => none
  | s :: ss, x => match s x with
    | some p => some p
    | none => lookupTT ss x

def assignTT : List TT → String → Term × Ty → Option (List TT)
  | [], _, _ => none
  | s :: ss, x, p => if (s x).isSome then some (s.upd x p :: ss) else (assignTT ss x p).map (s :: ·)

def bindTT (xs : List String) (t : Term) (τ : Ty) : Option (List (Term × Ty)) :=
  if xs.length = 1 then some [(t, τ)] else match t, τ with
    | .tup ts, .tup τs => if ts.length = xs.length ∧ τs.length = xs.length then some (ts.zip τs) else none
    | _, _ => none

theorem TT.fst_null : nullTT.fst = nullT := rfl

theorem TT.fst_upd (s : TT) : (s.upd x p).fst = s.fst.upd x p.1 := by
  funext y; simp only [TT.fst, TT.upd, TEnv.upd]; split <;> simp

theorem TT.fst_updAll : ∀ (s : TT) (xs : List String) (ps : List (Term × Ty)),
    (s.updAll xs ps).fst = s.fst.updAll xs (ps.map Prod.fst)
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl
  | s, x :: xs, p :: ps => by
      simp only [TT.updAll, List.map_cons, TEnv.updAll]
      rw [TT.fst_updAll, TT.fst_upd]

theorem lookupTT_fst : ∀ ss : List TT, lookupT (ss.map TT.fst) = (lookupTT ss).fst
  | [] => by funext x; rfl
  | s :: ss => by
      funext x
      simp only [List.map_cons, lookupT, TT.fst, lookupTT]
      cases s x with
      | some p => rfl
      | none => rw [lookupTT_fst ss]; rfl

theorem assignTT_fst : ∀ (ss : List TT) x p ss', assignTT ss x p = some ss' →
    assignT (ss.map TT.fst) x p.1 = some (ss'.map TT.fst)
  | [], _, _, _, h => by simp [assignTT] at h
  | s :: ss, x, p, ss', h => by
      simp only [assignTT] at h
      simp only [List.map_cons, assignT]
      have hs : (TT.fst s x).isSome = (s x).isSome := by simp [TT.fst]
      split at h
      · rename_i hx
        simp at h; subst h
        simp only [hs, hx, ↓reduceIte, List.map_cons, TT.fst_upd]
      · rename_i hx
        simp only [hs, hx]
        cases ha : assignTT ss x p with
        | none => rw [ha] at h; simp at h
        | some ss'' =>
          rw [ha] at h; simp at h; subst h
          simp [assignTT_fst ss x p ss'' ha]

/-! ## Typing facts the reducer keeps -/

section
variable {P : Prog} {pr : String → Val → Option Val}

def EnvOk (P : Prog) (pr : String → Val → Option Val) (Γ : List Ty) (F : Facts) (s : TT) : Prop :=
  ∀ x t τ, s x = some (t, τ) → Good P pr Γ F t τ

theorem Good.var (h : Γ[n]? = some τ) : Good P pr Γ F (.var n τ) τ :=
  fun ρ hρ _ => ⟨ρ n, by simp [den], hρ n τ h⟩

theorem Good.fact (h : Good P pr Γ F t τ) : Good P pr Γ (withFact F c b) t τ :=
  Good.mono h (fun _ hF => SatF.of_withFact hF)

theorem Good.prefix (h : Good P pr Γ F t τ) : Good P pr (Γ ++ Δ) F t τ :=
  fun ρ hρ hF => h ρ (TV.prefix hρ) hF

theorem EnvOk.fact (h : EnvOk P pr Γ F s) : EnvOk P pr Γ (withFact F c b) s :=
  fun x t τ hx => (h x t τ hx).fact

theorem EnvOk.null : EnvOk P pr Γ F nullTT := fun _ _ _ h => by simp [nullTT] at h

theorem EnvOk.upd (h : EnvOk P pr Γ F s) (hp : Good P pr Γ F p.1 p.2) : EnvOk P pr Γ F (s.upd x p) := by
  intro y t τ hy
  simp only [TT.upd] at hy
  split at hy
  · simp at hy; obtain ⟨rfl, rfl⟩ := hy; exact hp
  · exact h y t τ hy

theorem EnvOk.updAll : ∀ {s : TT} {xs : List String} {ps : List (Term × Ty)},
    EnvOk P pr Γ F s → (∀ p ∈ ps, Good P pr Γ F p.1 p.2) → EnvOk P pr Γ F (s.updAll xs ps)
  | _, [], _, h, _ => h
  | _, _ :: _, [], h, _ => h
  | _, _ :: _, _ :: _, h, hp => by
      simp only [TT.updAll]
      exact EnvOk.updAll (h.upd (hp _ (by simp))) (fun q hq => hp q (by simp [hq]))

theorem EnvOk.lookup : ∀ {ss : List TT}, (∀ s ∈ ss, EnvOk P pr Γ F s) → EnvOk P pr Γ F (lookupTT ss)
  | [], _ => by intro x t τ h; simp [lookupTT] at h
  | s :: ss, h => by
      intro x t τ hx
      simp only [lookupTT] at hx
      split at hx
      · rename_i p hp; cases hx; exact h s (by simp) x _ _ hp
      · exact EnvOk.lookup (fun s' hs' => h s' (by simp [hs'])) x t τ hx

theorem EnvOk.assign : ∀ {ss ss' : List TT} {x : String} {p : Term × Ty},
    (∀ s ∈ ss, EnvOk P pr Γ F s) → Good P pr Γ F p.1 p.2 → assignTT ss x p = some ss' →
    ∀ s ∈ ss', EnvOk P pr Γ F s
  | [], _, _, _, _, _, h => by simp [assignTT] at h
  | s :: ss, ss', x, p, h, hp, ha => by
      simp only [assignTT] at ha
      split at ha
      · simp at ha; subst ha
        intro s' hs'
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact (h s (by simp)).upd hp
        · exact h s' (by simp [hs'])
      · cases hb : assignTT ss x p with
        | none => rw [hb] at ha; simp at ha
        | some ss'' =>
          rw [hb] at ha; simp at ha; subst ha
          intro s' hs'
          simp only [List.mem_cons] at hs'
          rcases hs' with rfl | hs'
          · exact h s' (by simp)
          · exact EnvOk.assign (fun q hq => h q (by simp [hq])) hp hb s' hs'

theorem Good.tup_get {i : Nat} (h : Good P pr Γ F (.tup ts) (.tup τs)) (ht : ts[i]? = some t)
    (hτ : τs[i]? = some τ) : Good P pr Γ F t τ := by
  intro ρ hρ hF
  obtain ⟨v, hv, hty⟩ := h ρ hρ hF
  obtain ⟨vs, hvs, rfl⟩ := den_tup_some hv
  obtain ⟨w, hw, hdw⟩ := denL_get (pr := pr) hvs ht
  exact ⟨w, hdw, HasTys.get (HasTy.tup_inv hty) hw hτ⟩

theorem Good.ch_get {i : Nat} (h : Good P pr Γ F (.ch g ts) (.named T)) (hc : lookupCtor P.decls T g = some fs)
    (ht : ts[i]? = some t) (hτ : fs[i]? = some τ) : Good P pr Γ F t τ := by
  intro ρ hρ hF
  obtain ⟨v, hv, hty⟩ := h ρ hρ hF
  obtain ⟨vs, hvs, rfl⟩ := (den_ch (pr := pr)).1 hv
  obtain ⟨w, hw, hdw⟩ := denL_get (pr := pr) hvs ht
  cases hty with
  | ch hD hl hlen hz =>
    simp only [lookupCtor, hD, Option.bind_some, hl, Option.some.injEq] at hc
    subst hc
    exact ⟨w, hdw, HasTys.get ⟨hlen, hz⟩ hw hτ⟩

theorem Good.zip_tup (h : Good P pr Γ F (.tup ts) (.tup τs)) :
    ∀ p ∈ ts.zip τs, Good P pr Γ F p.1 p.2 := by
  intro p hp
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  have hi1 : i < ts.length := by simp at hi; omega
  have hi2 : i < τs.length := by simp at hi; omega
  have : p = (ts[i], τs[i]) := by rw [← hpi]; simp
  subst this
  exact Good.tup_get (i := i) h (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2)

theorem Good.zip_ch (h : Good P pr Γ F (.ch g ts) (.named T)) (hc : lookupCtor P.decls T g = some fs) :
    ∀ p ∈ ts.zip fs, Good P pr Γ F p.1 p.2 := by
  intro p hp
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  have hi1 : i < ts.length := by simp at hi; omega
  have hi2 : i < fs.length := by simp at hi; omega
  have : p = (ts[i], fs[i]) := by rw [← hpi]; simp
  subst this
  exact Good.ch_get (i := i) h hc (List.getElem?_eq_getElem hi1) (List.getElem?_eq_getElem hi2)

theorem Good.cons_parts (h : Good P pr Γ F (.cons hd tl) (.list τ)) :
    Good P pr Γ F hd τ ∧ Good P pr Γ F tl (.list τ) := by
  constructor <;> intro ρ hρ hF <;> obtain ⟨v, hv, hty⟩ := h ρ hρ hF <;>
    obtain ⟨a, b, ha, hb, rfl⟩ := (den_cons (pr := pr)).1 hv <;> cases hty
  · exact ⟨a, ha, by assumption⟩
  · exact ⟨b, hb, by assumption⟩

theorem bindTT_spec (hb : bindTT xs t τ = some ps) (hg : Good P pr Γ F t τ) :
    bindT xs t = some (ps.map Prod.fst) ∧ ∀ p ∈ ps, Good P pr Γ F p.1 p.2 := by
  unfold bindTT at hb
  unfold bindT
  split at hb
  · rename_i h1; simp at hb; subst hb; simp [h1, hg]
  · rename_i h1
    simp only [h1, ↓reduceIte]
    split at hb
    · rename_i ts τs
      split at hb
      · rename_i hl
        simp at hb; subst hb
        refine ⟨?_, Good.zip_tup hg⟩
        simp only [hl.1, ↓reduceIte, Option.some.injEq]
        exact (List.map_fst_zip (by omega)).symm
      · simp at hb
    · simp at hb

end

end KernelRules

namespace KernelRules

/-! ## The reducer

`red` reduces an expression to a term and its type, `redL` a list of them,
`redFlow` a body and `redFilt` the cells of a `filter`. Each case is one of
the rules proved above; `red_sound` composes their theorems. Fuel bounds the
depth of the recursion. -/

deriving instance DecidableEq for BOp

def cmpOfB : BOp → Option Cmp
  | .lt => some .lt | .gt => some .gt | .le => some .le | .ge => some .ge | _ => none

def aopOfB : BOp → Option AOp
  | .add => some .add | .sub => some .sub | .mul => some .mul | .div => some .div
  | .mod => some .mod | _ => none

theorem cmpOfB_spec : cmpOfB o = some k → k.bop = o := by
  cases o <;> simp [cmpOfB] <;> intro h <;> subst h <;> rfl

theorem aopOfB_spec : aopOfB o = some a → a.bop = o := by
  cases o <;> simp [aopOfB] <;> intro h <;> subst h <;> rfl

def binRed (F : Facts) (o : BOp) (tl : Term) (τl : Ty) (tr : Term) (τr : Ty) : Option (Term × Ty) :=
  if o = .eq then (if τl = τr then some (eqOp F tl tr, .bool) else none)
  else if o = .ne then (if τl = τr then some (neOp F tl tr, .bool) else none)
  else match cmpOfB o with
    | some k => if τl = .int ∧ τr = .int then some (cmpOp F k tl tr, .bool) else none
    | none => match aopOfB o with
      | some a =>
        if τl = .int ∧ τr = .int then (arith F a tl tr).map (·, .int)
        else if a = .add then
          match τl with
          | .list τ => if τr = .list τ then some (append tl tr, .list τ) else none
          | _ => none
        else none
      | none => none

mutual
def red (Q : CProg) : Nat → List Ty → Facts → TT → Ax → Option (Term × Ty)
  | 0, _, _, _, _ => none
  | n + 1, Γ, F, s, a =>
    match a with
    | .name x =>
      match s x with
      | some p => some p
      | none =>
        match Q.consts x with
        | some c => red Q n Γ F nullTT c
        | none => none
    | .int k => some (.int k, .int)
    | .bool b => some (.bool b, .bool)
    | .str t => some (.str t, .str)
    | .tup as =>
      match redL Q n Γ F s as with
      | some (ts, τs) => some (.tup ts, .tup τs)
      | none => none
    | .list τ as =>
      match redL Q n Γ F s as with
      | some (ts, τs) => if τs = List.replicate as.length τ then some (Term.ofList ts, .list τ) else none
      | none => none
    | .neg b =>
      match red Q n Γ F s b with
      | some (t, .int) =>
        match arith F .sub (.int 0) t with
        | some t' => some (t', .int)
        | none => none
      | _ => none
    | .not b =>
      match red Q n Γ F s b with
      | some (t, .bool) => some (notT F t, .bool)
      | _ => none
    | .and l r =>
      match red Q n Γ F s l with
      | some (tl, .bool) =>
        match truth F tl with
        | some false => some (.bool false, .bool)
        | some true =>
          match red Q n Γ F s r with
          | some (tr, .bool) => some (tr, .bool)
          | _ => none
        | none =>
          match red Q n Γ (withFact F tl true) s r with
          | some (tr, .bool) => some (andOp F tl tr, .bool)
          | _ => none
      | _ => none
    | .or l r =>
      match red Q n Γ F s l with
      | some (tl, .bool) =>
        match truth F tl with
        | some true => some (.bool true, .bool)
        | some false =>
          match red Q n Γ F s r with
          | some (tr, .bool) => some (tr, .bool)
          | _ => none
        | none =>
          match red Q n Γ (withFact F tl false) s r with
          | some (tr, .bool) => some (orOp F tl tr, .bool)
          | _ => none
      | _ => none
    | .bin o l r =>
      match red Q n Γ F s l, red Q n Γ F s r with
      | some (tl, τl), some (tr, τr) => binRed F o tl τl tr τr
      | _, _ => none
    | .ite c y m =>
      match red Q n Γ F s c with
      | some (tc, .bool) =>
        match truth F tc with
        | some true => red Q n Γ F s y
        | some false => red Q n Γ F s m
        | none =>
          match red Q n Γ (withFact F tc true) s y, red Q n Γ (withFact F tc false) s m with
          | some (ty, τ1), some (tn, τ2) => if τ1 = τ2 then some (cond tc ty tn, τ1) else none
          | _, _ => none
      | _ => none
    | .ctor T g as =>
      match lookupCtor Q.decls T g, redL Q n Γ F s as with
      | some fs, some (ts, τs) => if τs = fs then some (.ch g ts, .named T) else none
      | _, _ => none
    | .proj b i =>
      match red Q n Γ F s b with
      | some (.tup ts, .tup τs) =>
        match ts[i]?, τs[i]? with
        | some t, some τ => some (t, τ)
        | _, _ => none
      | _ => none
    | .case b arms =>
      match red Q n Γ F s b with
      | some (.ch g ts, .named T) =>
        match lookupCtor Q.decls T g, findArmA arms g with
        | some fs, some (xs, body) =>
          if ts.length = fs.length then red Q n Γ F (s.updAll xs (ts.zip fs)) body else none
        | _, _ => none
      | some (.bool v, .bool) =>
        match findArmA arms (if v then "true" else "false") with
        | some (_, body) => red Q n Γ F s body
        | none => none
      | _ => none
    | .call f as =>
      match Q.fns f, redL Q n Γ F s as with
      | some fn, some (ts, τs) =>
        if fn.params.length = as.length ∧ ts.length = τs.length then
          redFlow Q n Γ F [fn.body] [nullTT.updAll fn.params (ts.zip τs)]
        else none
      | _, _ => none
    | .filter b f =>
      match red Q n Γ F s b with
      | some (lt, .list τ) =>
        match Q.fns f with
        | some fn =>
          match fn.params with
          | [p] =>
            match redFlow Q n (Γ ++ [τ]) [] [fn.body] [nullTT.upd p (.var Γ.length τ, τ)] with
            | some (_, .bool) =>
              match redFilt Q n Γ F f τ lt with
              | some t => some (t, .list τ)
              | none => none
            | _ => none
          | _ => none
        | none => none
      | _ => none
    | .sorted b =>
      match red Q n Γ F s b with
      | some (lt, .list .int) => some (sortInts lt, .list .int)
      | _ => none
    | .sum b =>
      match red Q n Γ F s b with
      | some (lt, .list .int) =>
        match listFold F false lt with
        | some t => some (t, .int)
        | none => none
      | _ => none
    | .len b =>
      match red Q n Γ F s b with
      | some (lt, .list _) =>
        match listFold F true lt with
        | some t => some (t, .int)
        | none => none
      | _ => none
    | .clone b => red Q n Γ F s b
def redL (Q : CProg) : Nat → List Ty → Facts → TT → List Ax → Option (List Term × List Ty)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, _, [] => some ([], [])
  | n + 1, Γ, F, s, a :: as =>
    match red Q n Γ F s a, redL Q n Γ F s as with
    | some (t, τ), some (ts, τs) => some (t :: ts, τ :: τs)
    | _, _ => none
def redFlow (Q : CProg) : Nat → List Ty → Facts → List (List Sx) → List TT → Option (Term × Ty)
  | 0, _, _, _, _ => none
  | n + 1, Γ, F, bs, ss =>
    match bs, ss with
    | [] :: bs', _ :: ss' => redFlow Q n Γ F bs' ss'
    | (.ret [a] :: _) :: _, _ => red Q n Γ F (lookupTT ss) a
    | (.ret as :: _) :: _, _ =>
      if as.length = 1 then none else
      match redL Q n Γ F (lookupTT ss) as with
      | some (ts, τs) => some (.tup ts, .tup τs)
      | none => none
    | (.bind xs a :: rest) :: bs', s :: ss' =>
      match red Q n Γ F (lookupTT (s :: ss')) a with
      | some (t, τ) =>
        match bindTT xs t τ with
        | some ps => redFlow Q n Γ F (rest :: bs') (s.updAll xs ps :: ss')
        | none => none
      | none => none
    | (.assign x a :: rest) :: bs', _ =>
      match red Q n Γ F (lookupTT ss) a with
      | some p =>
        match assignTT ss x p with
        | some ss' => redFlow Q n Γ F (rest :: bs') ss'
        | none => none
      | none => none
    | (.ite c y m :: rest) :: bs', _ =>
      match red Q n Γ F (lookupTT ss) c with
      | some (tc, .bool) =>
        match truth F tc with
        | some true => redFlow Q n Γ F (y :: rest :: bs') (nullTT :: ss)
        | some false => redFlow Q n Γ F (m :: rest :: bs') (nullTT :: ss)
        | none =>
          match redFlow Q n Γ (withFact F tc true) (y :: rest :: bs') (nullTT :: ss),
            redFlow Q n Γ (withFact F tc false) (m :: rest :: bs') (nullTT :: ss) with
          | some (ty, τ1), some (tn, τ2) => if τ1 = τ2 then some (cond tc ty tn, τ1) else none
          | _, _ => none
      | _ => none
    | _, _ => none
def redFilt (Q : CProg) : Nat → List Ty → Facts → String → Ty → Term → Option Term
  | 0, _, _, _, _, _ => none
  | n + 1, Γ, F, f, τ, lt =>
    match lt with
    | .nil => some .nil
    | .cons h tl =>
      match Q.fns f with
      | some fn =>
        match fn.params with
        | [p] =>
          match redFlow Q n Γ F [fn.body] [nullTT.upd p (h, τ)], redFilt Q n Γ F f τ tl with
          | some (tc, .bool), some t' => some (filterCons F tc h t')
          | _, _ => none
        | _ => none
      | none => none
    | _ => some (.filt f lt)
end

end KernelRules

namespace KernelRules

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem binRed_sound (hl : Rep P pr Γ F σ l tl τl) (hr : Rep P pr Γ F σ r tr τr)
    (h : binRed F o tl τl tr τr = some (t, τ)) : Rep P pr Γ F σ (.bin o l r) t τ := by
  unfold binRed at h
  by_cases he : o = .eq
  · subst he
    simp only [↓reduceIte] at h
    by_cases ht : τl = τr
    · subst ht; simp at h; obtain ⟨rfl, rfl⟩ := h; exact rep_eq hl hr
    · simp [ht] at h
  · by_cases hn : o = .ne
    · subst hn
      simp only [reduceCtorEq, ↓reduceIte] at h
      by_cases ht : τl = τr
      · subst ht; simp at h; obtain ⟨rfl, rfl⟩ := h; exact rep_ne hl hr
      · simp [ht] at h
    · simp only [he, hn, ↓reduceIte] at h
      cases hc : cmpOfB o with
      | some k =>
        rw [hc] at h
        have hk := cmpOfB_spec hc
        by_cases hi : τl = .int ∧ τr = .int
        · obtain ⟨rfl, rfl⟩ := hi
          simp at h; obtain ⟨rfl, rfl⟩ := h
          rw [← hk]; exact rep_cmp k hl hr
        · simp [hi] at h
      | none =>
        rw [hc] at h
        cases ha : aopOfB o with
        | none => rw [ha] at h; simp at h
        | some a =>
          rw [ha] at h
          have hk := aopOfB_spec ha
          by_cases hi : τl = .int ∧ τr = .int
          · obtain ⟨rfl, rfl⟩ := hi
            simp only [and_self, ↓reduceIte] at h
            cases har : arith F a tl tr with
            | none => rw [har] at h; simp at h
            | some t' =>
              rw [har] at h; simp at h; obtain ⟨rfl, rfl⟩ := h
              rw [← hk]; exact rep_arith a hl hr har
          · simp only [hi, ↓reduceIte] at h
            by_cases hadd : a = .add
            · subst hadd
              simp only [↓reduceIte] at h
              cases τl with
              | list τ0 =>
                simp only at h
                by_cases hτ : τr = .list τ0
                · subst hτ
                  simp at h; obtain ⟨rfl, rfl⟩ := h
                  rw [← hk]; exact rep_append hl hr
                · simp [hτ] at h
              | _ => simp at h
            · simp [hadd] at h

theorem RepL.goods : ∀ {es : List Ex} {ts : List Term} {τs : List Ty},
    RepL P pr Γ F σ es ts τs → ∀ p ∈ ts.zip τs, Good P pr Γ F p.1 p.2
  | [], [], [], _ => by simp
  | _ :: _, _ :: _, _ :: _, h => by
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h.1.1
      · exact RepL.goods h.2 p hp
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by simp [RepL] at h

theorem RepL.length_ty : ∀ {es : List Ex} {ts : List Term} {τs : List Ty},
    RepL P pr Γ F σ es ts τs → ts.length = τs.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by simp [RepL.length_ty h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by simp [RepL] at h

end

theorem red_sound (Q : CProg) (pr : String → Val → Option Val) (hp : PredOK Q.prog pr) : ∀ n : Nat,
    (∀ Γ F s a t τ, EnvOk Q.prog pr Γ F s → red Q n Γ F s a = some (t, τ) →
      Rep Q.prog pr Γ F s.fst a.erase t τ) ∧
    (∀ Γ F s as ts τs, EnvOk Q.prog pr Γ F s → redL Q n Γ F s as = some (ts, τs) →
      RepL Q.prog pr Γ F s.fst (Ax.eraseL as) ts τs) ∧
    (∀ Γ F bs ss t τ, (∀ x ∈ ss, EnvOk Q.prog pr Γ F x) → redFlow Q n Γ F bs ss = some (t, τ) →
      RepFlow Q.prog pr Γ F (bs.map Sx.eraseL) (ss.map TT.fst) t τ) ∧
    (∀ Γ F f τ lt t, Good Q.prog pr Γ F lt (.list τ) → redFilt Q n Γ F f τ lt = some t →
      FiltRep Q.prog pr Γ F f lt t)
  | 0 => ⟨fun _ _ _ _ _ _ _ h => by simp [red] at h, fun _ _ _ _ _ _ _ h => by simp [redL] at h,
      fun _ _ _ _ _ _ _ h => by simp [redFlow] at h, fun _ _ _ _ _ _ _ h => by simp [redFilt] at h⟩
  | n + 1 => by
    obtain ⟨ihR, ihL, ihF, ihT⟩ := red_sound Q pr hp n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Γ F s a t τ hs h
      cases a with
      | name x =>
        simp only [red] at h
        cases hx : s x with
        | some p =>
          simp only [hx] at h; cases h
          exact rep_name (by simp [TT.fst, hx]) (hs x _ _ hx)
        | none =>
          simp only [hx] at h
          cases hc : Q.consts x with
          | none => simp [hc] at h
          | some c =>
            simp only [hc] at h
            have := ihR Γ F nullTT c t τ EnvOk.null h
            exact rep_const (by simp [TT.fst, hx]) (by simp [CProg.prog, hc]) this
      | int k => simp [red] at h; obtain ⟨rfl, rfl⟩ := h; exact rep_int
      | bool b => simp [red] at h; obtain ⟨rfl, rfl⟩ := h; exact rep_bool
      | str x => simp [red] at h; obtain ⟨rfl, rfl⟩ := h; exact rep_str
      | tup as =>
        simp only [red] at h
        cases hl : redL Q n Γ F s as with
        | none => simp [hl] at h
        | some q =>
          obtain ⟨ts, τs⟩ := q
          simp [hl] at h; obtain ⟨rfl, rfl⟩ := h
          exact rep_tup (ihL _ _ _ _ _ _ hs hl)
      | list τ0 as =>
        simp only [red] at h
        cases hl : redL Q n Γ F s as with
        | none => simp [hl] at h
        | some q =>
          obtain ⟨ts, τs⟩ := q
          simp only [hl] at h
          by_cases hr : τs = List.replicate as.length τ0
          · simp [hr] at h; obtain ⟨rfl, rfl⟩ := h
            have := ihL _ _ _ _ _ _ hs hl
            rw [hr, ← Ax.eraseL_length] at this
            exact rep_list this
          · simp [hr] at h
      | neg b =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tb, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          cases ha : arith F .sub (.int 0) tb with
          | none => simp [ha] at h
          | some t' =>
            simp [ha] at h; obtain ⟨rfl, rfl⟩ := h
            exact rep_neg (ihR _ _ _ _ _ _ hs hb) ha
      | not b =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tb, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact rep_not (ihR _ _ _ _ _ _ hs hb)
      | and l r =>
        simp only [red] at h
        cases hb : red Q n Γ F s l with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tl, τl⟩ := q
          cases τl <;> simp only [hb] at h <;> try simp at h
          have hl := ihR _ _ _ _ _ _ hs hb
          cases ht : truth F tl with
          | some v =>
            cases v
            · simp [ht] at h; obtain ⟨rfl, rfl⟩ := h; exact rep_and_false hl ht
            · simp only [ht] at h
              cases hr : red Q n Γ F s r with
              | none => simp [hr] at h
              | some q =>
                obtain ⟨tr, τr⟩ := q
                cases τr <;> simp only [hr] at h <;> try simp at h
                obtain ⟨rfl, rfl⟩ := h
                exact rep_and_true hl ht (ihR _ _ _ _ _ _ hs hr)
          | none =>
            simp only [ht] at h
            cases hr : red Q n Γ (withFact F tl true) s r with
            | none => simp [hr] at h
            | some q =>
              obtain ⟨tr, τr⟩ := q
              cases τr <;> simp only [hr] at h <;> try simp at h
              obtain ⟨rfl, rfl⟩ := h
              exact rep_and hl (ihR _ _ _ _ _ _ hs.fact hr)
      | or l r =>
        simp only [red] at h
        cases hb : red Q n Γ F s l with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tl, τl⟩ := q
          cases τl <;> simp only [hb] at h <;> try simp at h
          have hl := ihR _ _ _ _ _ _ hs hb
          cases ht : truth F tl with
          | some v =>
            cases v
            · simp only [ht] at h
              cases hr : red Q n Γ F s r with
              | none => simp [hr] at h
              | some q =>
                obtain ⟨tr, τr⟩ := q
                cases τr <;> simp only [hr] at h <;> try simp at h
                obtain ⟨rfl, rfl⟩ := h
                exact rep_or_false hl ht (ihR _ _ _ _ _ _ hs hr)
            · simp [ht] at h; obtain ⟨rfl, rfl⟩ := h; exact rep_or_true hl ht
          | none =>
            simp only [ht] at h
            cases hr : red Q n Γ (withFact F tl false) s r with
            | none => simp [hr] at h
            | some q =>
              obtain ⟨tr, τr⟩ := q
              cases τr <;> simp only [hr] at h <;> try simp at h
              obtain ⟨rfl, rfl⟩ := h
              exact rep_or hl (ihR _ _ _ _ _ _ hs.fact hr)
      | bin o l r =>
        simp only [red] at h
        cases hl : red Q n Γ F s l with
        | none => simp [hl] at h
        | some ql =>
          cases hr : red Q n Γ F s r with
          | none => simp [hl, hr] at h
          | some qr =>
            obtain ⟨tl, τl⟩ := ql
            obtain ⟨tr, τr⟩ := qr
            simp only [hl, hr] at h
            exact binRed_sound (ihR _ _ _ _ _ _ hs hl) (ihR _ _ _ _ _ _ hs hr) h
      | ite c y m =>
        simp only [red] at h
        cases hc : red Q n Γ F s c with
        | none => simp [hc] at h
        | some q =>
          obtain ⟨tc, τc⟩ := q
          cases τc <;> simp only [hc] at h <;> try simp at h
          have hC := ihR _ _ _ _ _ _ hs hc
          cases ht : truth F tc with
          | some v =>
            cases v
            · simp only [ht] at h; exact rep_ite_false hC ht (ihR _ _ _ _ _ _ hs h)
            · simp only [ht] at h; exact rep_ite_true hC ht (ihR _ _ _ _ _ _ hs h)
          | none =>
            simp only [ht] at h
            cases hy : red Q n Γ (withFact F tc true) s y with
            | none => simp [hy] at h
            | some qy =>
              cases hn : red Q n Γ (withFact F tc false) s m with
              | none => simp [hy, hn] at h
              | some qn =>
                obtain ⟨ty, τ1⟩ := qy
                obtain ⟨tn, τ2⟩ := qn
                simp only [hy, hn] at h
                by_cases he : τ1 = τ2
                · subst he
                  simp at h; obtain ⟨rfl, rfl⟩ := h
                  exact rep_ite hC (ihR _ _ _ _ _ _ hs.fact hy) (ihR _ _ _ _ _ _ hs.fact hn)
                · simp [he] at h
      | ctor T g as =>
        simp only [red] at h
        cases hk : lookupCtor Q.decls T g with
        | none => simp [hk] at h
        | some fs =>
          cases hl : redL Q n Γ F s as with
          | none => simp [hk, hl] at h
          | some q =>
            obtain ⟨ts, τs⟩ := q
            simp only [hk, hl] at h
            by_cases he : τs = fs
            · subst he
              simp at h; obtain ⟨rfl, rfl⟩ := h
              exact rep_ctor hk (ihL _ _ _ _ _ _ hs hl)
            · simp [he] at h
      | proj b i =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tb, τb⟩ := q
          cases tb <;> cases τb <;> simp only [hb] at h <;> try simp at h
          rename_i ts τs
          cases hti : ts[i]? with
          | none => simp [hti] at h
          | some t' =>
            cases hτi : τs[i]? with
            | none => simp [hti, hτi] at h
            | some τ' =>
              simp [hti, hτi] at h; obtain ⟨rfl, rfl⟩ := h
              exact rep_proj (ihR _ _ _ _ _ _ hs hb) hti hτi
      | case b arms =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨tb, τb⟩ := q
          have hB := ihR _ _ _ _ _ _ hs hb
          cases tb <;> cases τb <;> simp only [hb] at h <;> try simp at h
          · -- a boolean subject
            rename_i v
            cases ha : findArmA arms (if v then "true" else "false") with
            | none => simp [ha] at h
            | some q =>
              obtain ⟨xs, body⟩ := q
              simp only [ha] at h
              exact rep_case_bool hB (findArmA_erase _ _ _ _ ha) (ihR _ _ _ _ _ _ hs h)
          · -- a choice subject
            rename_i g ts T
            cases hk : lookupCtor Q.decls T g with
            | none => simp [hk] at h
            | some fs =>
              cases ha : findArmA arms g with
              | none => simp [hk, ha] at h
              | some q =>
                obtain ⟨xs, body⟩ := q
                simp only [hk, ha] at h
                by_cases hlen : ts.length = fs.length
                · simp only [hlen, ↓reduceIte] at h
                  have hok : EnvOk Q.prog pr Γ F (s.updAll xs (ts.zip fs)) :=
                    EnvOk.updAll hs (Good.zip_ch hB.1 hk)
                  have := ihR _ _ _ _ _ _ hok h
                  rw [TT.fst_updAll, List.map_fst_zip (by omega)] at this
                  exact rep_case_ch hB (findArmA_erase _ _ _ _ ha) this
                · simp [hlen] at h
      | call f as =>
        simp only [red] at h
        cases hf : Q.fns f with
        | none => simp [hf] at h
        | some fn =>
          cases hl : redL Q n Γ F s as with
          | none => simp [hf, hl] at h
          | some q =>
            obtain ⟨ts, τs⟩ := q
            simp only [hf, hl] at h
            by_cases hc : fn.params.length = as.length ∧ ts.length = τs.length
            · simp only [hc, and_self, ↓reduceIte] at h
              have hL := ihL _ _ _ _ _ _ hs hl
              have hok : ∀ x ∈ [nullTT.updAll fn.params (ts.zip τs)], EnvOk Q.prog pr Γ F x := by
                intro x hx; simp at hx; subst hx
                exact EnvOk.updAll EnvOk.null (RepL.goods hL)
              have := ihF _ _ _ _ _ _ hok h
              simp only [List.map_cons, List.map_nil, TT.fst_updAll, TT.fst_null,
                List.map_fst_zip (Nat.le_of_eq hc.2)] at this
              exact rep_call (fn := ⟨fn.params, Sx.eraseL fn.body⟩) (by simp [CProg.prog, hf])
                hL (by simp [Ax.eraseL_length, hc.1]) this
            · simp [hc] at h
      | filter b f =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨lt, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          rename_i τ0
          have hB := ihR _ _ _ _ _ _ hs hb
          cases hf : Q.fns f with
          | none => simp [hf] at h
          | some fn =>
            simp only [hf] at h
            match hps : fn.params, h with
            | [p], h =>
              simp only at h
              cases hfl : redFlow Q n (Γ ++ [τ0]) [] [fn.body] [nullTT.upd p (.var Γ.length τ0, τ0)] with
              | none => simp [hfl] at h
              | some q =>
                obtain ⟨tp, τp⟩ := q
                cases τp <;> simp only [hfl] at h <;> try simp at h
                cases hft : redFilt Q n Γ F f τ0 lt with
                | none => simp [hft] at h
                | some t' =>
                  simp [hft] at h; obtain ⟨rfl, rfl⟩ := h
                  have hok : ∀ x ∈ [nullTT.upd p (.var Γ.length τ0, τ0)], EnvOk Q.prog pr (Γ ++ [τ0]) [] x := by
                    intro x hx; simp at hx; subst hx
                    exact EnvOk.null.upd (Good.var (by simp))
                  have hfresh := ihF _ _ _ _ _ _ hok hfl
                  simp only [List.map_cons, List.map_nil, TT.fst_upd, TT.fst_null] at hfresh
                  exact rep_filter hp hB ⟨⟨fn.params, Sx.eraseL fn.body⟩, p, tp, by simp [CProg.prog, hf],
                    hps, by simpa using hfresh⟩ (ihT _ _ _ _ _ _ hB.1 hft)
            | [], h => simp at h
            | _ :: _ :: _, h => simp at h
      | sorted b =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨lt, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          rename_i τ0
          cases τ0 <;> simp at h
          obtain ⟨rfl, rfl⟩ := h
          exact rep_sorted (ihR _ _ _ _ _ _ hs hb)
      | sum b =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨lt, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          rename_i τ0
          cases τ0 <;> simp only at h <;> try simp at h
          cases hl : listFold F false lt with
          | none => simp [hl] at h
          | some t' =>
            simp [hl] at h; obtain ⟨rfl, rfl⟩ := h
            exact rep_sum (ihR _ _ _ _ _ _ hs hb) hl
      | len b =>
        simp only [red] at h
        cases hb : red Q n Γ F s b with
        | none => simp [hb] at h
        | some q =>
          obtain ⟨lt, τb⟩ := q
          cases τb <;> simp only [hb] at h <;> try simp at h
          cases hl : listFold F true lt with
          | none => simp [hl] at h
          | some t' =>
            simp [hl] at h; obtain ⟨rfl, rfl⟩ := h
            exact rep_len (ihR _ _ _ _ _ _ hs hb) hl
      | clone b =>
        simp only [red] at h
        exact rep_clone (ihR _ _ _ _ _ _ hs h)
    · intro Γ F s as ts τs hs h
      cases as with
      | nil => simp [redL] at h; obtain ⟨rfl, rfl⟩ := h; simp [Ax.eraseL, RepL]
      | cons a as =>
        simp only [redL] at h
        cases ha : red Q n Γ F s a with
        | none => simp [ha] at h
        | some qa =>
          cases hl : redL Q n Γ F s as with
          | none => simp [ha, hl] at h
          | some ql =>
            obtain ⟨t, τ⟩ := qa
            obtain ⟨ts', τs'⟩ := ql
            simp [ha, hl] at h; obtain ⟨rfl, rfl⟩ := h
            exact ⟨ihR _ _ _ _ _ _ hs ha, ihL _ _ _ _ _ _ hs hl⟩
    · intro Γ F bs ss t τ hs h
      have hl : EnvOk Q.prog pr Γ F (lookupTT ss) := EnvOk.lookup hs
      simp only [redFlow] at h
      split at h
      · rename_i bs' s0 ss'
        have := ihF _ _ _ _ _ _ (fun x hx => hs x (by simp [hx])) h
        simpa [Sx.eraseL] using flow_pop (s := s0.fst) this
      · rename_i a rest bs'
        have := ihR _ _ _ _ _ _ hl h
        rw [← lookupTT_fst] at this
        simpa [Sx.eraseL, Sx.erase, Ax.eraseL] using
          flow_ret1 (rest := Sx.eraseL rest) (bs := bs'.map Sx.eraseL) this
      · rename_i as rest bs' hne
        by_cases h1 : as.length = 1
        · simp [h1] at h
        · simp only [h1, ↓reduceIte] at h
          cases hr : redL Q n Γ F (lookupTT ss) as with
          | none => simp [hr] at h
          | some q =>
            obtain ⟨ts, τs⟩ := q
            simp [hr] at h; obtain ⟨rfl, rfl⟩ := h
            have := ihL _ _ _ _ _ _ hl hr
            rw [← lookupTT_fst] at this
            simpa [Sx.eraseL, Sx.erase] using
              flow_retN (rest := Sx.eraseL rest) (bs := bs'.map Sx.eraseL)
                (by rw [Ax.eraseL_length]; exact h1) this
      · rename_i xs a rest bs' s0 ss'
        cases ha : red Q n Γ F (lookupTT (s0 :: ss')) a with
        | none => simp [ha] at h
        | some q =>
          obtain ⟨ta, τa⟩ := q
          simp only [ha] at h
          cases hb : bindTT xs ta τa with
          | none => simp [hb] at h
          | some ps =>
            simp only [hb] at h
            have hA := ihR _ _ _ _ _ _ hl ha
            obtain ⟨hbt, hgs⟩ := bindTT_spec hb hA.1
            have hok : ∀ x ∈ s0.updAll xs ps :: ss', EnvOk Q.prog pr Γ F x := by
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact EnvOk.updAll (hs s0 (by simp)) hgs
              · exact hs x (by simp [hx])
            have hR := ihF _ _ _ _ _ _ hok h
            rw [← lookupTT_fst] at hA
            simp only [List.map_cons, TT.fst_updAll] at hR hA
            simpa [Sx.eraseL, Sx.erase] using flow_bind hA hbt hR
      · rename_i x a rest bs'
        cases ha : red Q n Γ F (lookupTT ss) a with
        | none => simp [ha] at h
        | some q =>
          obtain ⟨ta, τa⟩ := q
          simp only [ha] at h
          cases hs' : assignTT ss x (ta, τa) with
          | none => simp [hs'] at h
          | some ss' =>
            simp only [hs'] at h
            have hA := ihR _ _ _ _ _ _ hl ha
            have hR := ihF _ _ _ _ _ _ (EnvOk.assign hs hA.1 hs') h
            rw [← lookupTT_fst] at hA
            simpa [Sx.eraseL, Sx.erase] using flow_assign hA (assignTT_fst ss x _ ss' hs') hR
      · rename_i c y m rest bs'
        cases hc : red Q n Γ F (lookupTT ss) c with
        | none => simp [hc] at h
        | some q =>
          obtain ⟨tc, τc⟩ := q
          cases τc <;> simp only [hc] at h <;> try simp at h
          have hC := ihR _ _ _ _ _ _ hl hc
          rw [← lookupTT_fst] at hC
          have hn : ∀ F', (∀ x ∈ ss, EnvOk Q.prog pr Γ F' x) → ∀ x ∈ nullTT :: ss, EnvOk Q.prog pr Γ F' x := by
            intro F' h' x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact EnvOk.null
            · exact h' x hx
          have hsf : ∀ v, ∀ x ∈ ss, EnvOk Q.prog pr Γ (withFact F tc v) x := fun v x hx => (hs x hx).fact
          cases ht : truth F tc with
          | some v =>
            cases v
            · simp only [ht] at h
              have := ihF _ _ _ _ _ _ (hn F hs) h
              simp only [List.map_cons, TT.fst_null] at this
              simpa [Sx.eraseL, Sx.erase] using flow_ite_false hC ht this
            · simp only [ht] at h
              have := ihF _ _ _ _ _ _ (hn F hs) h
              simp only [List.map_cons, TT.fst_null] at this
              simpa [Sx.eraseL, Sx.erase] using flow_ite_true hC ht this
          | none =>
            simp only [ht] at h
            cases hy : redFlow Q n Γ (withFact F tc true) (y :: rest :: bs') (nullTT :: ss) with
            | none => simp [hy] at h
            | some qy =>
              cases hm : redFlow Q n Γ (withFact F tc false) (m :: rest :: bs') (nullTT :: ss) with
              | none => simp [hy, hm] at h
              | some qm =>
                obtain ⟨ty, τ1⟩ := qy
                obtain ⟨tn, τ2⟩ := qm
                simp only [hy, hm] at h
                by_cases he : τ1 = τ2
                · subst he
                  simp at h; obtain ⟨rfl, rfl⟩ := h
                  have hY := ihF _ _ _ _ _ _ (hn _ (hsf true)) hy
                  have hM := ihF _ _ _ _ _ _ (hn _ (hsf false)) hm
                  simp only [List.map_cons, TT.fst_null] at hY hM
                  simpa [Sx.eraseL, Sx.erase] using flow_ite hC hY hM
                · simp [he] at h
      · simp at h
    · intro Γ F f τ lt t hg h
      simp only [redFilt] at h
      cases lt with
      | nil => simp at h; subst h; exact filt_nil
      | cons hd tl =>
        simp only at h
        cases hf : Q.fns f with
        | none => simp [hf] at h
        | some fn =>
          simp only [hf] at h
          match hps : fn.params, h with
          | [p], h =>
            simp only at h
            obtain ⟨hgh, hgt⟩ := Good.cons_parts hg
            cases hc : redFlow Q n Γ F [fn.body] [nullTT.upd p (hd, τ)] with
            | none => simp [hc] at h
            | some qc =>
              obtain ⟨tc, τc⟩ := qc
              cases ht : redFilt Q n Γ F f τ tl with
              | none => cases τc <;> simp [hc, ht] at h
              | some t' =>
                cases τc <;> simp only [hc, ht] at h <;> try simp at h
                subst h
                have hok : ∀ x ∈ [nullTT.upd p (hd, τ)], EnvOk Q.prog pr Γ F x := by
                  intro x hx; simp at hx; subst hx; exact EnvOk.null.upd hgh
                have hC := ihF _ _ _ _ _ _ hok hc
                simp only [List.map_cons, List.map_nil, TT.fst_upd, TT.fst_null] at hC
                exact filt_cons (fn := ⟨fn.params, Sx.eraseL fn.body⟩) hp (by simp [CProg.prog, hf]) hps
                  (by simpa using hC) (ihT _ _ _ _ _ _ hgt ht)
          | [], h => simp at h
          | _ :: _ :: _, h => simp at h
      | _ => all_goals (simp at h; subst h; exact filt_op)

end KernelRules

namespace KernelRules

/-! ## Proof scripts

A proof is a script of the kernel's proof steps. `chk` checks one against a
context: the law's binder names `N` and goal `G`, the induction hypothesis,
the variable types `Γ`, facts `F`, equations `E` and the typed environment.
Each case is a proof rule proved above; `chk_sound` composes them. -/

inductive Script where
  | done
  | step (e : Ax) (rest : Script)
  | lemma (name : String) (args : List Ax) (rest : Script)
  | ih (arg : Ax) (rest : Script)
  | bools (arms : List (Ax × Script))
  | split (induct : Bool) (x : String) (arms : List (String × List String × Script))

structure CLaw where
  name : String
  xs : List String
  τs : List Ty
  goal : Ax
  proof : Script

structure IHT where
  x : String
  σ0 : TT
  smaller : List Term

def IHT.toIH (h : IHT) : IHyp := ⟨h.x, h.σ0.fst, h.smaller⟩

def restrictTT (N : List String) (s : TT) : TT := fun x => if x ∈ N then s x else none

def FBelowB (k : Nat) (F : Facts) : Bool := F.all (fun p => p.1.within k)
def EBelowB (k : Nat) (E : Eqns) : Bool := E.all (fun p => p.1.within k && p.2.within k)
def SBelowB (k : Nat) (N : List String) (s : TT) : Bool :=
  N.all (fun y => match s y with | some (t, _) => t.within k | none => true)
def IHBelowB (k : Nat) (N : List String) : Option IHT → Bool
  | none => true
  | some h => h.smaller.all (·.within k) && SBelowB k N h.σ0

def findArmS : List (String × List String × Script) → String → Option (List String × Script)
  | [], _ => none
  | (g, xs, sc) :: arms, tag => if g = tag then some (xs, sc) else findArmS arms tag

theorem findArmS_mem : ∀ (arms : List (String × List String × Script)) g xs sc,
    findArmS arms g = some (xs, sc) → (g, xs, sc) ∈ arms
  | [], _, _, _, h => by simp [findArmS] at h
  | (g', ys, s') :: arms, g, xs, sc, h => by
      simp only [findArmS] at h
      split at h
      · rename_i hg; simp at h; obtain ⟨rfl, rfl⟩ := h; subst hg; simp
      · exact List.mem_cons_of_mem _ (findArmS_mem arms g xs sc h)

/-- A named choice's branch must have the declared fields of its tag. -/
def tagOk (D : Decls) (τ : Ty) (g : String) (fs : List Ty) : Bool :=
  match τ with
  | .named T => decide (lookupCtor D T g = some fs)
  | _ => true

/-- The kind of a reduced step: an equation to add, nothing (`true`), or
neither. -/
def eqnOf : Term × Ty → Option (Option (Term × Term))
  | (.op .eq [l, r], .bool) => some (some (l, r))
  | (.bool true, .bool) => some none
  | _ => none

def addEqn (E : Eqns) : Option (Term × Term) → Eqns
  | some p => E ++ [p]
  | none => E

def condsOf (Q : CProg) (fuel : Nat) (Γ : List Ty) (F : Facts) (s : TT) :
    List (Ax × Script) → Option (List (Term × Script))
  | [] => some []
  | (c, sc) :: rest =>
    match red Q fuel Γ F s c, condsOf Q fuel Γ F s rest with
    | some (t, .bool), some r => some ((t, sc) :: r)
    | _, _ => none

def chk (Q : CProg) (fuel : Nat) (lems : List CLaw) (N : List String) (G : Ax) :
    Nat → Option IHT → List Ty → Facts → Eqns → TT → Script → Bool
  | 0, _, _, _, _, _, _ => false
  | d + 1, ih, Γ, F, E, s, sc =>
    match sc with
    | .done =>
      match red Q fuel Γ F (restrictTT N s) G with
      | some (tg, .bool) => proves E fuel F tg
      | _ => false
    | .step e rest =>
      match (red Q fuel Γ F s e).bind eqnOf with
      | some (some (l, r)) =>
        proves E fuel F (.op .eq [l, r]) && chk Q fuel lems N G d ih Γ F (E ++ [(l, r)]) s rest
      | some none => chk Q fuel lems N G d ih Γ F E s rest
      | none => false
    | .lemma nm args rest =>
      match lems.find? (fun L => L.name == nm) with
      | some L =>
        match redL Q fuel Γ F s args with
        | some (ts, τs) =>
          if τs = L.τs ∧ ts.length = τs.length then
            match (red Q fuel Γ F (nullTT.updAll L.xs (ts.zip τs)) L.goal).bind eqnOf with
            | some q => chk Q fuel lems N G d ih Γ F (addEqn E q) s rest
            | none => false
          else false
        | none => false
      | none => false
    | .ih a rest =>
      match ih with
      | some h =>
        match red Q fuel Γ F s a with
        | some (t, τ) =>
          if t ∈ h.smaller ∧ h.x ∈ N then
            match (red Q fuel Γ F (restrictTT N (h.σ0.upd h.x (t, τ))) G).bind eqnOf with
            | some q => chk Q fuel lems N G d ih Γ F (addEqn E q) s rest
            | none => false
          else false
        | none => false
      | none => false
    | .bools arms =>
      match condsOf Q fuel Γ F s arms with
      | some cs =>
        cs.any (fun p => truth F p.1 == some true || (cs.map Prod.fst).contains (notT F p.1)) &&
        cs.all (fun p => truth F p.1 == some false || chk Q fuel lems N G d ih Γ (withFact F p.1 true) E s p.2)
      | none => false
    | .split ind x arms =>
      match s x with
      | some (.var X τ, τ') =>
        if τ = τ' ∧ Γ[X]? = some τ ∧ FBelowB Γ.length F = true ∧ EBelowB Γ.length E = true ∧
            SBelowB Γ.length N s = true ∧ IHBelowB Γ.length N ih = true ∧
            (ind = true → x ∈ N ∧ ih.isNone = true) then
          match ctorsOf Q.decls ind τ with
          | some cs =>
            cs.all fun p =>
              tagOk Q.decls τ p.1 p.2 &&
              match findArmS arms p.1 with
              | some (names, sub) =>
                decide (names.length = p.2.length) && names.all (fun y => !(N.contains y)) &&
                match caseRepl F τ p.1 (varsFrom Γ.length p.2) with
                | some (facts, repl) =>
                  chk Q fuel lems N G d (if ind then some ⟨x, s, smallerOf Γ.length τ p.2⟩ else ih)
                    (Γ ++ p.2) (F ++ facts) E
                    ((s.updAll names ((varsFrom Γ.length p.2).zip p.2)).upd x (repl, τ)) sub
                | none => false
              | none => false
          | none => false
        else false
      | _ => false

/-- Check each law in order; a law may cite the laws before it. -/
def checkLaws (Q : CProg) (fuel : Nat) : List CLaw → List CLaw → Bool
  | _, [] => true
  | lems, L :: Ls =>
    chk Q fuel lems L.xs L.goal fuel none L.τs [] [] (nullTT.updAll L.xs ((varsFrom 0 L.τs).zip L.τs))
      L.proof && checkLaws Q fuel (lems ++ [L]) Ls

end KernelRules

namespace KernelRules

section
variable {P : Prog} {pr : String → Val → Option Val}

def IHEnv (P : Prog) (pr : String → Val → Option Val) (Γ : List Ty) (F : Facts) : Option IHT → Prop
  | none => True
  | some h => EnvOk P pr Γ F h.σ0

theorem restrictTT_fst : (restrictTT N s).fst = restrict N s.fst := by
  funext x; simp only [TT.fst, restrictTT, restrict]; split <;> simp

theorem EnvOk.restrict (h : EnvOk P pr Γ F s) : EnvOk P pr Γ F (restrictTT N s) := by
  intro x t τ hx; simp only [restrictTT] at hx; split at hx
  · exact h x t τ hx
  · simp at hx

theorem Good.lift (h : Good P pr Γ F t τ) : Good P pr (Γ ++ fs) (F ++ facts) t τ :=
  Good.mono (Good.prefix h) (fun _ hF => SatF.of_append pr hF)

theorem EnvOk.lift (h : EnvOk P pr Γ F s) : EnvOk P pr (Γ ++ fs) (F ++ facts) s :=
  fun x t τ hx => (h x t τ hx).lift

theorem IHEnv.lift : ∀ {ih : Option IHT}, IHEnv P pr Γ F ih → IHEnv P pr (Γ ++ fs) (F ++ facts) ih
  | none, _ => trivial
  | some _, h => EnvOk.lift h

theorem IHEnv.fact : ∀ {ih : Option IHT}, IHEnv P pr Γ F ih → IHEnv P pr Γ (withFact F c b) ih
  | none, _ => trivial
  | some _, h => EnvOk.fact h

theorem varsFrom_length : ∀ (k : Nat) (fs : List Ty), (varsFrom k fs).length = fs.length
  | _, [] => rfl
  | k, _ :: fs => by simp [varsFrom, varsFrom_length (k + 1) fs]

theorem varsFrom_good : ∀ (fs : List Ty) (k : Nat), (∀ j (hj : j < fs.length), Γ[k + j]? = some fs[j]) →
    ∀ p ∈ (varsFrom k fs).zip fs, Good P pr Γ F p.1 p.2
  | [], _, _ => by simp [varsFrom]
  | f :: fs, k, h => by
      intro p hp
      simp only [varsFrom, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · have h0 := h 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        exact Good.var h0
      · exact varsFrom_good fs (k + 1) (fun j hj => by
          have := h (j + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
          rw [show k + 1 + j = k + (j + 1) by omega]; exact this) p hp

theorem varsFrom_den : ∀ (fs : List Ty) (k : Nat) {ρ : Asg},
    (∀ j (hj : j < fs.length), HasTy P.decls (ρ (k + j)) fs[j]) →
    ∃ vs, denL pr ρ (varsFrom k fs) = some vs ∧ HasTys P.decls vs fs
  | [], _, _, _ => ⟨[], by simp [varsFrom, denL], HasTys.nil⟩
  | f :: fs, k, ρ, h => by
      obtain ⟨vs, hvs, hty⟩ := varsFrom_den fs (k + 1) (ρ := ρ) (fun j hj => by
        have := h (j + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
        rw [show k + 1 + j = k + (j + 1) by omega]; exact this)
      have h0 := h 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      refine ⟨ρ k :: vs, ?_, HasTys.cons_iff.2 ⟨h0, hty⟩⟩
      simp [varsFrom, denL, den, hvs]

theorem TV.at_split (hρ : TV P (Γ ++ fs) ρ) : ∀ j (hj : j < fs.length), HasTy P.decls (ρ (Γ.length + j)) fs[j] :=
  fun j hj => hρ _ _ (by simp [List.getElem?_append_right] <;> simp [hj])

/-- The term a case split puts in place of the split variable has the
variable's type. -/
theorem caseRepl_good (hct : ctorsOf P.decls ind τ = some cs) (hmem : (g, fs) ∈ cs)
    (htag : tagOk P.decls τ g fs = true)
    (h : caseRepl F τ g (varsFrom Γ.length fs) = some (facts, repl)) :
    Good P pr (Γ ++ fs) (F ++ facts) repl τ := by
  intro ρ hρ hF
  have hat := TV.at_split hρ
  cases τ with
  | int =>
    simp [ctorsOf] at hct; subst hct
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.int 0, by simp [den], .int⟩
    · obtain ⟨m, hm⟩ : ∃ m, ρ Γ.length = .int m := by
        have := hat 0 (by simp); simp at this; obtain ⟨m, hm⟩ := HasTy.int_inv this; exact ⟨m, hm⟩
      simp only [varsFrom, caseRepl] at h
      obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨z, _, hdz⟩ := arith_sound hF (.var Γ.length .int) (x := m) (y := 1) (by simp [den, hm]) (by simp [den]) hr
      exact ⟨_, hdz, .int⟩
    · obtain ⟨m, hm⟩ : ∃ m, ρ Γ.length = .int m := by
        have := hat 0 (by simp); simp at this; obtain ⟨m, hm⟩ := HasTy.int_inv this; exact ⟨m, hm⟩
      simp only [varsFrom, caseRepl] at h
      obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hfr; obtain ⟨rfl, rfl⟩ := hfr
      obtain ⟨z, _, hdz⟩ := arith_sound hF (.var Γ.length .int) (x := m) (y := 1) (by simp [den, hm]) (by simp [den]) hr
      exact ⟨_, hdz, .int⟩
  | bool =>
    cases ind <;> simp [ctorsOf] at hct
    subst hct
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [varsFrom, caseRepl] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨.bool true, by simp [den], .bool⟩
    · exact ⟨.bool false, by simp [den], .bool⟩
  | str => simp [ctorsOf] at hct
  | tup _ => simp [ctorsOf] at hct
  | list τ0 =>
    simp [ctorsOf] at hct; subst hct
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.nil, by simp [den], .nil⟩
    · simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      have h0 := hat 0 (by simp); have h1 := hat 1 (by simp)
      simp at h0 h1
      exact ⟨.cons (ρ Γ.length) (ρ (Γ.length + 1)), by simp [den], .cons h0 h1⟩
  | opt τ0 =>
    cases ind <;> simp [ctorsOf] at hct
    subst hct
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨.ch "none" [], by simp [den, denL], .optNone⟩
    · simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      have h0 := hat 0 (by simp); simp at h0
      exact ⟨.ch "some" [ρ Γ.length], by simp [den, denL], .optSome h0⟩
  | named T =>
    simp only [ctorsOf] at hct
    simp only [tagOk, decide_eq_true_eq, lookupCtor, hct, Option.bind_some] at htag
    simp only [caseRepl, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨vs, hvs, hty⟩ := varsFrom_den (pr := pr) fs Γ.length hat
    exact ⟨_, (den_ch (pr := pr)).2 ⟨vs, hvs, rfl⟩, .ch hct htag hty.1 hty.2⟩

theorem eqnOf_some : eqnOf p = some (some (l, r)) → p = (.op .eq [l, r], .bool) := by
  intro h
  obtain ⟨t, τ⟩ := p
  unfold eqnOf at h
  split at h <;> simp_all

theorem eqnOf_none : eqnOf p = some none → p = (.bool true, .bool) := by
  intro h
  obtain ⟨t, τ⟩ := p
  unfold eqnOf at h
  split at h <;> simp_all

theorem condsOf_spec (Q : CProg) (hp : PredOK Q.prog pr) (hs : EnvOk Q.prog pr Γ F s) :
    ∀ (arms : List (Ax × Script)) cs, condsOf Q fuel Γ F s arms = some cs →
      ∀ p ∈ cs, Good Q.prog pr Γ F p.1 .bool
  | [], cs, h => by simp [condsOf] at h; subst h; simp
  | (c, sc) :: rest, cs, h => by
      simp only [condsOf] at h
      cases hc : red Q fuel Γ F s c with
      | none => simp [hc] at h
      | some q =>
        cases hr : condsOf Q fuel Γ F s rest with
        | none => obtain ⟨t, τ⟩ := q; cases τ <;> simp [hc, hr] at h
        | some r =>
          obtain ⟨t, τ⟩ := q
          cases τ <;> simp only [hc, hr] at h <;> try simp at h
          subst h
          intro p hp'
          simp only [List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact ((red_sound Q pr hp fuel).1 _ _ _ _ _ _ hs hc).1
          · exact condsOf_spec Q hp hs rest r hr p hp'

end

theorem chk_sound (Q : CProg) (pr : String → Val → Option Val) (hp : PredOK Q.prog pr) (fuel : Nat)
    (lems : List CLaw) (hlems : ∀ L ∈ lems, ValidLaw Q.prog L.xs L.τs L.goal.erase)
    (N : List String) (G : Ax) : ∀ d ih Γ F E s sc, EnvOk Q.prog pr Γ F s → IHEnv Q.prog pr Γ F ih →
    chk Q fuel lems N G d ih Γ F E s sc = true →
    Hold Q.prog pr N G.erase (ih.map IHT.toIH) Γ F E s.fst
  | 0, _, _, _, _, _, _, _, _, h => by simp [chk] at h
  | d + 1, ih, Γ, F, E, s, sc, hs, hih, h => by
    have hR := (red_sound Q pr hp fuel).1
    have hL := (red_sound Q pr hp fuel).2.1
    have ih' := chk_sound Q pr hp fuel lems hlems N G d
    cases sc with
    | done =>
      simp only [chk] at h
      cases hg : red Q fuel Γ F (restrictTT N s) G with
      | none => simp [hg] at h
      | some q =>
        obtain ⟨tg, τg⟩ := q
        cases τg <;> simp only [hg] at h <;> try simp at h
        have := hR _ _ _ _ _ _ hs.restrict hg
        rw [restrictTT_fst] at this
        exact hold_close this h
    | step e rest =>
      simp only [chk] at h
      cases he : red Q fuel Γ F s e with
      | none => simp [he] at h
      | some q =>
        cases hq : eqnOf q with
        | none => simp [he, hq] at h
        | some o =>
          cases o with
          | none =>
            simp only [he, hq, Option.bind_some] at h
            exact ih' _ _ _ _ _ _ hs hih h
          | some lr =>
            obtain ⟨l, r⟩ := lr
            simp only [he, hq, Option.bind_some, Bool.and_eq_true] at h
            have := eqnOf_some hq; subst this
            have hE := hR _ _ _ _ _ _ hs he
            exact hold_step hE.1 h.1 (ih' _ _ _ _ _ _ hs hih h.2)
    | lemma nm args rest =>
      simp only [chk] at h
      cases hf : lems.find? (fun L => L.name == nm) with
      | none => simp [hf] at h
      | some L =>
        have hLv := hlems L (List.mem_of_find?_eq_some hf)
        simp only [hf] at h
        cases ha : redL Q fuel Γ F s args with
        | none => simp [ha] at h
        | some q =>
          obtain ⟨ts, τs⟩ := q
          simp only [ha] at h
          split at h
          · rename_i hc
            obtain ⟨hτ, hlen⟩ := hc
            have hA := hL _ _ _ _ _ _ hs ha
            have hok : EnvOk Q.prog pr Γ F (nullTT.updAll L.xs (ts.zip τs)) :=
              EnvOk.updAll EnvOk.null (RepL.goods hA)
            cases hg : red Q fuel Γ F (nullTT.updAll L.xs (ts.zip τs)) L.goal with
            | none => simp [hg] at h
            | some g =>
              cases hq : eqnOf g with
              | none => simp [hg, hq] at h
              | some o =>
                simp only [hg, hq, Option.bind_some] at h
                cases o with
                | none => exact ih' _ _ _ _ _ _ hs hih h
                | some lr =>
                  obtain ⟨l, r⟩ := lr
                  have := eqnOf_some hq; subst this
                  have hG := hR _ _ _ _ _ _ hok hg
                  rw [TT.fst_updAll, TT.fst_null, List.map_fst_zip (Nat.le_of_eq hlen)] at hG
                  subst hτ
                  exact hold_lemma hLv hA hG (ih' _ _ _ _ _ _ hs hih h)
          · simp at h
    | ih a rest =>
      simp only [chk] at h
      cases ih with
      | none => simp at h
      | some hy =>
        simp only at h
        cases ha : red Q fuel Γ F s a with
        | none => simp [ha] at h
        | some q =>
          obtain ⟨t, τ⟩ := q
          simp only [ha] at h
          split at h
          · rename_i hc
            have hA := hR _ _ _ _ _ _ hs ha
            have hok : EnvOk Q.prog pr Γ F (restrictTT N (hy.σ0.upd hy.x (t, τ))) :=
              (EnvOk.upd hih hA.1).restrict
            cases hg : red Q fuel Γ F (restrictTT N (hy.σ0.upd hy.x (t, τ))) G with
            | none => simp [hg] at h
            | some g =>
              cases hq : eqnOf g with
              | none => simp [hg, hq] at h
              | some o =>
                simp only [hg, hq, Option.bind_some] at h
                cases o with
                | none => exact ih' _ _ _ _ _ _ hs hih h
                | some lr =>
                  obtain ⟨l, r⟩ := lr
                  have := eqnOf_some hq; subst this
                  have hG := hR _ _ _ _ _ _ hok hg
                  rw [restrictTT_fst, TT.fst_upd] at hG
                  exact hold_ih hc.2 hc.1 hA.1 hG (ih' _ _ _ _ _ _ hs hih h)
          · simp at h
    | bools arms =>
      simp only [chk] at h
      cases hc : condsOf Q fuel Γ F s arms with
      | none => simp [hc] at h
      | some cs =>
        simp only [hc, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
          beq_iff_eq] at h
        obtain ⟨⟨p, hp0, hcov⟩, hall⟩ := h
        have hgood := condsOf_spec Q hp hs arms cs hc
        refine hold_bool_cases (cs.map Prod.fst) ?_ ?_ ⟨p.1, List.mem_map_of_mem hp0, ?_⟩
        · intro c hc'
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
          exact hgood q hq
        · intro c hc' hnf
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc'
          rcases hall q hq with hf | hk
          · exact absurd hf hnf
          · exact ih' _ _ _ _ _ _ hs.fact hih.fact hk
        · rcases hcov with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (by simpa using h1)
    | split ind x arms =>
      simp only [chk] at h
      split at h
      rotate_left
      · simp at h
      · rename_i X τ τ' hx
        split at h
        · rename_i hc
          obtain ⟨hττ, hX, hbF, hbE, hbS, hbI, hind⟩ := hc
          subst hττ
          have hsx : s.fst x = some (.var X τ) := by simp [TT.fst, hx]
          have hFB : FBelow Γ.length F := by
            intro p hp'; simp only [FBelowB, List.all_eq_true] at hbF; exact hbF p hp'
          have hEB : EBelow Γ.length E := by
            intro p hp'; simp only [EBelowB, List.all_eq_true, Bool.and_eq_true] at hbE; exact hbE p hp'
          have hSB : ∀ s' : TT, SBelowB Γ.length N s' = true → SBelow Γ.length N s'.fst := by
            intro s' hb y hy t ht
            simp only [SBelowB, List.all_eq_true] at hb
            have := hb y hy
            simp only [TT.fst, Option.map_eq_some_iff] at ht
            obtain ⟨⟨t', τ''⟩, hs', rfl⟩ := ht
            simpa [hs'] using this
          cases hct : ctorsOf Q.decls ind τ with
          | none => simp [hct] at h
          | some cs =>
            simp only [hct, List.all_eq_true, Bool.and_eq_true] at h
            -- One constructor's branch, under the hypothesis it is checked with.
            have hbranch : ∀ (ih0 : Option IHT) g fs, IHEnv Q.prog pr Γ F ih0 → (g, fs) ∈ cs →
                tagOk Q.decls τ g fs = true → ∀ names sub facts repl, names.length = fs.length →
                (∀ y ∈ names, y ∉ N) → caseRepl F τ g (varsFrom Γ.length fs) = some (facts, repl) →
                chk Q fuel lems N G d ih0 (Γ ++ fs) (F ++ facts) E
                    ((s.updAll names ((varsFrom Γ.length fs).zip fs)).upd x (repl, τ)) sub = true →
                Branch Q.prog pr N G.erase (ih0.map IHT.toIH) Γ F E s.fst x τ g fs := by
              intro ih0 g fs hih0 hmem htag names sub facts repl hlen hN hrep hk
              refine ⟨names, facts, repl, hlen, hN, hrep, ?_⟩
              have hok : EnvOk Q.prog pr (Γ ++ fs) (F ++ facts)
                  ((s.updAll names ((varsFrom Γ.length fs).zip fs)).upd x (repl, τ)) := by
                refine EnvOk.upd (EnvOk.updAll hs.lift ?_) (caseRepl_good hct hmem htag hrep)
                exact varsFrom_good fs Γ.length (fun j hj => by
                  simp [List.getElem?_append_right] <;> simp [hj])
              have := ih' _ _ _ _ _ _ hok hih0.lift hk
              rw [TT.fst_upd, TT.fst_updAll, List.map_fst_zip (Nat.le_of_eq (varsFrom_length _ _))] at this
              exact this
            have hunpack : ∀ g fs, (g, fs) ∈ cs → tagOk Q.decls τ g fs = true ∧
                ∃ names sub facts repl, names.length = fs.length ∧
                  (∀ y ∈ names, y ∉ N) ∧ caseRepl F τ g (varsFrom Γ.length fs) = some (facts, repl) ∧
                  chk Q fuel lems N G d (if ind = true then some ⟨x, s, smallerOf Γ.length τ fs⟩ else ih)
                    (Γ ++ fs) (F ++ facts) E
                    ((s.updAll names ((varsFrom Γ.length fs).zip fs)).upd x (repl, τ)) sub = true := by
              intro g fs hp'
              obtain ⟨htag, hrest⟩ := h (g, fs) hp'
              refine ⟨htag, ?_⟩
              cases hf : findArmS arms g with
              | none => simp [hf] at hrest
              | some q =>
                obtain ⟨names, sub⟩ := q
                simp only [hf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hrest
                obtain ⟨⟨hl, hN0⟩, hk⟩ := hrest
                have hN : ∀ y ∈ names, y ∉ N := fun y hy hyN => by simpa [hyN] using hN0 y hy
                cases hr : caseRepl F τ g (varsFrom Γ.length fs) with
                | none => simp [hr] at hk
                | some fr =>
                  obtain ⟨facts, repl⟩ := fr
                  simp only [hr] at hk
                  exact ⟨names, sub, facts, repl, hl, hN, rfl, hk⟩
            cases ind with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hunpack
              have hIB : IHBelow Γ.length N (ih.map IHT.toIH) := by
                cases ih with
                | none => trivial
                | some hy =>
                  simp only [IHBelowB, Bool.and_eq_true, List.all_eq_true] at hbI
                  exact ⟨hbI.1, hSB hy.σ0 hbI.2⟩
              refine hold_cases hsx hX hct hFB hEB (hSB s hbS) hIB ?_
              intro g fs hmem
              obtain ⟨htag, names, sub, facts, repl, hl, hN, hr, hk⟩ := hunpack g fs hmem
              exact hbranch ih g fs hih hmem htag names sub facts repl hl hN hr hk
            | true =>
              obtain ⟨hxN, hnone⟩ := hind rfl
              cases ih with
              | some _ => simp at hnone
              | none =>
                simp only [↓reduceIte] at hunpack
                refine hold_induct hsx hxN hX hct hFB hEB (hSB s hbS) ?_
                intro g fs hmem
                obtain ⟨htag, names, sub, facts, repl, hl, hN, hr, hk⟩ := hunpack g fs hmem
                have := hbranch (some ⟨x, s, smallerOf Γ.length τ fs⟩) g fs hs hmem htag names sub facts
                  repl hl hN hr hk
                simpa [IHT.toIH] using this
        · simp at h

end KernelRules

namespace KernelRules

/-- **The certificate checker is sound.** Every law that `checkLaws` accepts
holds in the program, for every input of the law's types. -/
theorem checkLaws_sound (Q : CProg) (fuel : Nat) : ∀ (Ls lems : List CLaw),
    (∀ L ∈ lems, ValidLaw Q.prog L.xs L.τs L.goal.erase) → checkLaws Q fuel lems Ls = true →
    ∀ L ∈ Ls, ValidLaw Q.prog L.xs L.τs L.goal.erase
  | [], _, _, _ => by simp
  | L :: Ls, lems, hlems, h => by
    simp only [checkLaws, Bool.and_eq_true] at h
    have hp := predOf_ok Q.prog
    have hok : EnvOk Q.prog (predOf Q.prog) L.τs [] (nullTT.updAll L.xs ((varsFrom 0 L.τs).zip L.τs)) :=
      EnvOk.updAll EnvOk.null (varsFrom_good L.τs 0 (fun j hj => by simp [hj]))
    have hH := chk_sound Q (predOf Q.prog) hp fuel lems hlems L.xs L.goal fuel none L.τs [] [] _ _ hok
      trivial h.1
    rw [TT.fst_updAll, TT.fst_null, List.map_fst_zip (Nat.le_of_eq (varsFrom_length _ _))] at hH
    have hL : ValidLaw Q.prog L.xs L.τs L.goal.erase := law_valid hH
    intro L' hL'
    simp only [List.mem_cons] at hL'
    rcases hL' with rfl | hL'
    · exact hL
    · refine checkLaws_sound Q fuel Ls (lems ++ [L]) (fun L'' h'' => ?_) h.2 L' hL'
      simp only [List.mem_append, List.mem_singleton] at h''
      rcases h'' with h'' | rfl
      · exact hlems L'' h''
      · exact hL

end KernelRules

#print axioms KernelRules.checkLaws_sound

/-! ## Reading certificates

Everything below is trusted: it turns the kernel's certificate, a dump of
the parsed module, into the program, laws and proof scripts that
`checkLaws` checks. It is a direct reading of the syntax and takes nothing
from the kernel's reasoning.

A translation can only be unfaithful in a harmful way if the translated
program has a value where the module has a different one. Where the reading
is unsure it fails instead, and the law is not replayed. -/

namespace KernelCheck
open KernelRules

structure Node where
  kind : String
  text : String
  kids : List Nat

structure Cert where
  nodes : Array (Option Node) := #[]
  types : Array (Option String) := #[]
  fns : List (String × Nat × List String) := []
  consts : List (String × Nat) := []
  choices : List String := []
  variants : List (String × String × List String) := []
  typeMap : List (String × String) := []
  laws : List (String × Nat × Nat × List (String × String)) := []

abbrev M := Except String

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Undo `certificate_field`: `%` alone is empty, `%XX` is a byte. -/
def decode (s : String) : M String := do
  if s == "%" then return ""
  let rec go : List Char → List UInt8 → M (List UInt8)
    | [], acc => pure acc.reverse
    | '%' :: a :: b :: rest, acc =>
      match hexVal a, hexVal b with
      | some x, some y => go rest (UInt8.ofNat (x * 16 + y) :: acc)
      | _, _ => throw s!"bad escape in {s}"
    | c :: rest, acc =>
      if 33 ≤ c.toNat ∧ c.toNat ≤ 126 then go rest (UInt8.ofNat c.toNat :: acc)
      else throw s!"bad byte in {s}"
  let bytes ← go s.toList []
  match String.fromUTF8? ⟨bytes.toArray⟩ with
  | some t => pure t
  | none => throw s!"field is not UTF-8: {s}"

def natOf (s : String) : M Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"expected a number, found {s}"

def setAt {α} (a : Array (Option α)) (i : Nat) (v : α) : Array (Option α) :=
  let a := if a.size ≤ i then a ++ Array.replicate (i + 1 - a.size) none else a
  a.set! i (some v)

/-- Fold one certificate line into the record. -/
def addLine (c : Cert) (ws : List String) : M Cert := do
  match ws with
  | ["certificate", "begin"] | ["certificate", "end"] => pure c
  | "certificate" :: "node" :: id :: kind :: text :: n :: kids => do
    let id ← natOf id
    let n ← natOf n
    let kids ← kids.mapM natOf
    if kids.length != n then throw s!"node {id}: wrong child count"
    pure { c with nodes := setAt c.nodes id ⟨← decode kind, ← decode text, kids⟩ }
  | ["certificate", "type", id, ty] => do
    pure { c with types := setAt c.types (← natOf id) (← decode ty) }
  | ["certificate", "binding", _, _] => pure c
  | "certificate" :: "function" :: name :: _sig :: node :: n :: ps => do
    let ps ← ps.mapM decode
    if ps.length != (← natOf n) then throw s!"function {name}: wrong parameter count"
    pure { c with fns := c.fns ++ [(← decode name, ← natOf node, ps)] }
  | ["certificate", "constant", name, node] =>
    pure { c with consts := c.consts ++ [(← decode name, ← natOf node)] }
  | ["certificate", "choice", name] => pure { c with choices := c.choices ++ [← decode name] }
  | "certificate" :: "variant" :: ch :: tag :: n :: fs => do
    let fs ← fs.mapM decode
    if fs.length != (← natOf n) then throw s!"variant {tag}: wrong field count"
    pure { c with variants := c.variants ++ [(← decode ch, ← decode tag, fs)] }
  | ["certificate", "type-map", alias, target] => do
    pure { c with typeMap := c.typeMap ++ [(← decode alias, ← decode target)] }
  | "certificate" :: "law" :: name :: goal :: proof :: n :: bs => do
    let rec pairs : List String → M (List (String × String))
      | [] => pure []
      | x :: t :: rest => do pure ((← decode x, ← decode t) :: (← pairs rest))
      | _ => throw s!"law {name}: odd binder list"
    let bs ← pairs bs
    if bs.length != (← natOf n) then throw s!"law {name}: wrong binder count"
    pure { c with laws := c.laws ++ [(← decode name, ← natOf goal, ← natOf proof, bs)] }
  | _ => throw s!"unknown certificate line: {" ".intercalate ws}"

/-! ### Types, read as the checker writes them -/

/-- Split at top-level `, ` as the kernel's `split_types` does. -/
def splitTypes (s : String) : List String :=
  if s.isEmpty then [] else
  let rec go : List Char → Int → List Char → List String → List String
    | [], _, cur, acc => (String.ofList cur.reverse :: acc).reverse
    | ',' :: ' ' :: rest, 0, cur, acc => go rest 0 [] (String.ofList cur.reverse :: acc)
    | c :: rest, d, cur, acc =>
      let d := if c == '(' || c == '<' then d + 1 else if c == ')' || c == '>' then d - 1 else d
      go rest d (c :: cur) acc
  go s.toList 0 [] []

partial def parseTy (isChoice : String → Bool) (s : String) : Option Ty :=
  if s == "int" then some .int
  else if s == "bool" then some .bool
  else if s == "str" then some .str
  else if s.startsWith "(" && s.endsWith ")" then
    let items := splitTypes (String.ofList (s.toList.drop 1).dropLast)
    if items.length < 2 then none else (items.mapM (parseTy isChoice)).map .tup
  else if s.endsWith ">" then
    match s.splitOn "<" with
    | name :: _ =>
      match splitTypes (String.ofList (s.toList.drop (name.length + 1)).dropLast) with
      | [a] =>
        if name == "list" then (parseTy isChoice a).map .list
        else if name == "opt" then (parseTy isChoice a).map .opt
        else none
      | _ => none
    | [] => none
  else if isChoice s then some (.named s)
  else none

/-! ### Expressions, statements and proofs -/

structure Ctx where
  c : Cert
  decls : Decls
  fnNames : List String
  lawNames : List String

def Ctx.node (x : Ctx) (i : Nat) : M Node :=
  match x.c.nodes[i]? with
  | some (some n) => pure n
  | _ => throw s!"missing node {i}"

/-- Look through grouping parentheses, as the kernel's `stripped` does. -/
partial def Ctx.strip (x : Ctx) (i : Nat) : M Nat := do
  let n ← x.node i
  match n.kind, n.kids with
  | "tuple", [k] => x.strip k
  | _, _ => pure i

def trimMember (m : String) : String := String.ofList (m.toList.dropWhile (fun c => c == '.' || c == ':'))

def bopOf : String → Option BOp
  | "==" => some .eq | "!=" => some .ne | "<" => some .lt | ">" => some .gt
  | "<=" => some .le | ">=" => some .ge | "+" => some .add | "-" => some .sub
  | "*" => some .mul | "/" => some .div | "%" => some .mod | _ => none

/-- An integer literal: decimal or `0x` hexadecimal, optionally negative. -/
def intLit (t : String) : Option Int :=
  let (neg, r) := match t.toList with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (radix, r) := match r with
    | '0' :: 'x' :: r => (16, r)
    | r => (10, r)
  if r.isEmpty then none else
  let v := r.foldlM (fun acc c => (hexVal c).bind fun d => if d < radix then some (acc * radix + d) else none) 0
  v.map fun (m : Nat) => if neg then -(m : Int) else (m : Int)

/-- A string literal without escapes; anything else is not read. -/
def strLit (t : String) : Option String :=
  if t.length ≥ 2 && t.startsWith "\"" && t.endsWith "\"" then
    let body := (t.toList.drop 1).dropLast
    if body.any (fun c => c == '\\' || c == '"') then none else some (String.ofList body)
  else none

/-- A constructor pattern's tag and field names, as `pattern_parts` reads it. -/
def Ctx.pattern (x : Ctx) (i : Nat) : M (String × List String) := do
  let n ← x.node (← x.strip i)
  match n.kind, n.kids with
  | "name", _ => pure (n.text, [])
  | "literal", _ => pure (n.text, [])
  | "call", h :: args => do
    let hd ← x.node (← x.strip h)
    if hd.kind != "name" then throw "constructor pattern head is not a name"
    let names ← args.mapM fun a => do
      let an ← x.node (← x.strip a)
      if an.kind != "name" then throw "constructor pattern field is not a name"
      pure an.text
    pure (hd.text, names)
  | _, _ => throw "unsupported pattern"

/-- A list literal's element type, from the checker's type of the literal or,
as the kernel's `type_of` allows, of the parentheses around it. -/
def Ctx.listElem (x : Ctx) (i0 i : Nat) : M Ty := do
  let recorded := match x.c.types[i0]? with
    | some (some t) => if t.isEmpty then x.c.types[i]?.join else some t
    | _ => x.c.types[i]?.join
  match recorded with
  | some t =>
    match parseTy (fun s => (x.decls s).isSome) t with
    | some (.list τ) => pure τ
    | _ => throw s!"list literal {i} has type {t}"
  | none => throw s!"list literal {i} has no recorded type"

def Ctx.choiceBase (x : Ctx) (scope : List String) (baseId : Nat) : M (Option String) := do
  let base ← x.node (← x.strip baseId)
  if base.kind == "name" && !scope.contains base.text then
    pure (some base.text)
  else if base.kind == "projection" && base.text.startsWith "::" then
    match base.kids with
    | [modId] =>
      let modNode ← x.node (← x.strip modId)
      if modNode.kind == "name" && !scope.contains modNode.text then
        let q := modNode.text ++ "::" ++ trimMember base.text
        match x.c.typeMap.find? (·.1 == q) with
        | some (_, target) => pure (some target)
        | none => pure (some q)
      else pure none
    | _ => pure none
  else pure none

partial def Ctx.expr (x : Ctx) (scope : List String) (i0 : Nat) : M Ax := do
  let i ← x.strip i0
  let n ← x.node i
  let sub := x.expr scope
  match n.kind with
  | "name" => pure (.name n.text)
  | "literal" =>
    if n.text == "true" then pure (.bool true)
    else if n.text == "false" then pure (.bool false)
    else match intLit n.text, strLit n.text with
      | some v, _ => pure (.int v)
      | none, some s => pure (.str s)
      | none, none => throw s!"unsupported literal {n.text}"
  | "tuple" | "binding-values" => pure (.tup (← n.kids.mapM sub))
  | "list" => pure (.list (← x.listElem i0 i) (← n.kids.mapM sub))
  | "unary" =>
    match n.text, n.kids with
    | "-", [a] => pure (.neg (← sub a))
    | "!", [a] => pure (.not (← sub a))
    | _, _ => throw s!"unsupported unary {n.text}"
  | "binary" =>
    match n.kids with
    | [l, r] =>
      if n.text == "&&" then pure (.and (← sub l) (← sub r))
      else if n.text == "||" then pure (.or (← sub l) (← sub r))
      else match bopOf n.text with
        | some o => pure (.bin o (← sub l) (← sub r))
        | none => throw s!"unsupported operator {n.text}"
    | _ => throw "binary node without two operands"
  | "if-expression" =>
    match n.kids with
    | [c, y, m] => pure (.ite (← sub c) (← sub y) (← sub m))
    | _ => throw "if-expression without three parts"
  | "call" =>
    match n.kids with
    | [] => throw "call without callee"
    | h :: args =>
      let callee ← x.node (← x.strip h)
      if callee.kind == "projection" then
        let member := trimMember callee.text
        match callee.kids with
        | [baseId] =>
          let cbase ← x.choiceBase scope baseId
          let ctor := match cbase with
            | some ty => (lookupCtor x.decls ty member).map (ty, ·)
            | none => none
          match ctor with
          | some (ty, fs) =>
            if fs.length != args.length then throw "wrong constructor arity"
            pure (.ctor ty member (← args.mapM sub))
          | none =>
            match member, args with
            | "filter", [p] =>
              let pn ← x.node (← x.strip p)
              if pn.kind == "name" && !scope.contains pn.text then pure (.filter (← sub baseId) pn.text)
              else throw "filter needs a named predicate"
            | "sorted_ints", [] => pure (.sorted (← sub baseId))
            | "sum", [] => pure (.sum (← sub baseId))
            | "len", [] => pure (.len (← sub baseId))
            | "clone", [] => pure (.clone (← sub baseId))
            | _, _ => throw s!"unsupported method {member}"
        | _ => throw "projection without a base"
      else if callee.kind == "name" then
        if scope.contains callee.text then throw s!"indirect call to {callee.text}"
        else if x.fnNames.contains callee.text then pure (.call callee.text (← args.mapM sub))
        else match callee.text, args with
          | "sum", [a] => pure (.sum (← sub a))
          | f, _ => throw s!"{f} is not a definition of the module"
      else throw "unsupported callee"
  | "projection" =>
    match n.kids with
    | [baseId] =>
      let cbase ← x.choiceBase scope baseId
      let member := trimMember n.text
      let ctor := match cbase with
        | some ty => (lookupCtor x.decls ty member).map (ty, ·)
        | none => none
      match ctor with
      | some (ty, []) => pure (.ctor ty member [])
      | some _ => throw "constructor needs arguments"
      | none =>
        if n.text.startsWith "." then
          match (String.ofList (n.text.toList.drop 1)).toNat? with
          | some k => pure (.proj (← sub baseId) k)
          | none => throw s!"unsupported field {n.text}"
        else throw s!"unsupported field {n.text}"
    | _ => throw "projection without a base"
  | "case" =>
    match n.kids with
    | [] => throw "case without subject"
    | s :: arms =>
      let arms ← arms.mapM fun a => do
        let an ← x.node a
        match an.kids with
        | [p, body] =>
          let (tag, names) ← x.pattern p
          if tag == "_" then throw "wildcard arm"
          pure (tag, names, ← x.expr (names ++ scope) body)
        | _ => throw "case arm without pattern and body"
      pure (.case (← sub s) arms)
  | k => throw s!"unsupported expression {k}"

partial def Ctx.block (x : Ctx) (scope : List String) : List Nat → M (List Sx)
  | [] => pure []
  | i :: rest => do
    let n ← x.node i
    match n.kind with
    | "return" => pure (.ret (← n.kids.mapM (x.expr scope)) :: (← x.block scope rest))
    | "bind" =>
      match n.kids with
      | [v] => pure (.bind [n.text] (← x.expr scope v) :: (← x.block (n.text :: scope) rest))
      | _ => throw "bind without a value"
    | "typed-binding" =>
      match n.kids with
      | [_, v] => pure (.bind [n.text] (← x.expr scope v) :: (← x.block (n.text :: scope) rest))
      | _ => throw "typed binding without a value"
    | "binding-group" =>
      match n.kids.getLast? with
      | none => throw "empty binding group"
      | some valuesId =>
        let names ← (n.kids.dropLast).mapM fun k => do pure (← x.node k).text
        let values ← x.node valuesId
        let e ← match values.kids with
          | [v] => x.expr scope v
          | _ => x.expr scope valuesId
        pure (.bind names e :: (← x.block (names ++ scope) rest))
    | "assign" =>
      match n.kids with
      | [t, v] =>
        let tn ← x.node (← x.strip t)
        if tn.kind != "name" then throw "assignment to a projection"
        pure (.assign tn.text (← x.expr scope v) :: (← x.block scope rest))
      | _ => throw "assignment without target and value"
    | "if" =>
      match n.kids with
      | c :: y :: more =>
        let ys ← x.block scope (← x.node y).kids
        let ns ← match more with
          | [] => pure []
          | [m] => do x.block scope (← x.node m).kids
          | _ => throw "if with extra parts"
        pure (.ite (← x.expr scope c) ys ns :: (← x.block scope rest))
      | _ => throw "if without condition and block"
    | k => throw s!"unsupported statement {k}"

partial def Ctx.script (x : Ctx) (scope : List String) : List Nat → M Script
  | [] => pure .done
  | i :: rest => do
    let n ← x.node i
    match n.kind with
    | "done" => if rest.isEmpty then pure .done else throw "steps after done"
    | "case" =>
      let arms ← (i :: rest).mapM fun c => do
        let cn ← x.node c
        if cn.kind != "case" then throw "case split has steps outside its branches"
        match cn.kids with
        | c0 :: steps => pure (← x.expr scope c0, ← x.script scope steps)
        | [] => throw "case without condition"
      pure (.bools arms)
    | "cases" | "induct" =>
      if !rest.isEmpty then throw "steps after a case split"
      match n.kids with
      | b :: arms =>
        let v := (← x.node b).text
        let arms ← arms.mapM fun c => do
          let cn ← x.node c
          if cn.kind != "case" then throw "expected a constructor branch"
          match cn.kids with
          | p :: steps =>
            let (tag, names) ← x.pattern p
            pure (tag, names, ← x.script (names ++ scope) steps)
          | [] => throw "branch without pattern"
        pure (.split (n.kind == "induct") v arms)
      | [] => throw "case split without binder"
    | "proof-step" =>
      match n.kids with
      | [g] =>
        let gn ← x.node (← x.strip g)
        let next ← x.script scope rest
        let plain := do pure (Script.step (← x.expr scope g) next)
        match gn.kind, gn.kids with
        | "call", h :: args =>
          let callee ← x.node (← x.strip h)
          if callee.kind != "name" then plain
          else if (callee.text == "ih" || callee.text == "IH") && args.length == 1 then
            pure (.ih (← x.expr scope args[0]!) next)
          else if x.lawNames.contains callee.text then
            pure (.lemma callee.text (← args.mapM (x.expr scope)) next)
          else plain
        | _, _ => plain
      | _ => throw "proof step without a goal"
    | k => throw s!"unsupported proof step {k}"

/-! ### The program and its laws -/

def declsOf (c : Cert) : Decls :=
  -- A choice whose fields are all readable types; any other is left out, so
  -- nothing can be built or split at its type.
  let isChoice := fun s => c.choices.contains s
  fun T =>
    if !c.choices.contains T then none else
    (c.variants.filter (·.1 == T)).mapM fun (_, g, fs) => (fs.mapM (parseTy isChoice)).map (g, ·)

def build (c : Cert) : M (CProg × List CLaw) := do
  let decls := declsOf c
  let x : Ctx := ⟨c, decls, c.fns.map (·.1), c.laws.map (·.1)⟩
  let fnTab := c.fns.map fun (name, node, ps) =>
    (name, (do
      let n ← x.node node
      pure (⟨ps, ← x.block ps (n.kids.drop 2)⟩ : CFn)).toOption)
  let constTab := c.consts.map fun (name, node) => (name, (x.expr [] node).toOption)
  let Q : CProg := {
    decls := decls
    fns := fun f => (fnTab.find? (·.1 == f)).bind (·.2)
    consts := fun k => (constTab.find? (·.1 == k)).bind (·.2) }
  let isChoice := fun s => (decls s).isSome
  let laws ← c.laws.mapM fun (name, goal, proof, bs) => do
    let xs := bs.map (·.1)
    let τs ← bs.mapM fun (b, t) => match parseTy isChoice t with
      | some τ => pure τ
      | none => throw s!"law {name}: binder {b} has unsupported type {t}"
    let goal ← (x.expr xs goal).mapError (s!"law {name}: " ++ ·)
    let pn ← x.node proof
    let script ← (x.script xs pn.kids).mapError (s!"law {name}: " ++ ·)
    pure (⟨name, xs, τs, goal, script⟩ : CLaw)
  pure (Q, laws)

def fuel : Nat := 100000

/-- Check one certificate. The verdict is `checkLaws`, so `checkLaws_sound`
applies to it; the per-law lines only say where a failure is. -/
def checkCert (lines : List (List String)) : IO (Bool × Nat) := do
  match lines.foldlM addLine {} with
  | .error e => IO.println s!"unreadable certificate: {e}"; return (false, 0)
  | .ok c =>
    match build c with
    | .error e => IO.println s!"untranslatable certificate: {e}"; return (false, 0)
    | .ok (Q, laws) =>
      let ok := checkLaws Q fuel [] laws
      if !ok then
        let mut lems : List CLaw := []
        for L in laws do
          let one := chk Q fuel lems L.xs L.goal fuel none L.τs [] []
            (nullTT.updAll L.xs ((varsFrom 0 L.τs).zip L.τs)) L.proof
          IO.println s!"{if one then "replayed" else "REJECTED"} {L.name}"
          lems := lems ++ [L]
      return (ok, laws.length)

/-- Split a file into its certificates, each from `begin` to `end`. -/
def blocks (ls : List String) : List (List (List String)) :=
  let rec go : List String → List (List String) → List (List (List String)) → List (List (List String))
    | [], _, acc => acc.reverse
    | l :: rest, cur, acc =>
      let ws := (l.splitOn " ").filter (· ≠ "")
      if ws == ["certificate", "begin"] then go rest [ws] acc
      else if ws == ["certificate", "end"] then go rest [] ((cur ++ [ws]) :: acc)
      else if ws.head? == some "certificate" then go rest (cur ++ [ws]) acc
      else go rest cur acc
  go ls [] []

end KernelCheck

def main (args : List String) : IO UInt32 := do
  let mut failed := 0
  let mut total := 0
  for path in args do
    let text ← IO.FS.readFile path
    let bs := KernelCheck.blocks (text.splitOn "\n")
    if bs.isEmpty then
      IO.println s!"{path}: no certificate"
      failed := failed + 1
    for b in bs do
      let (ok, n) ← KernelCheck.checkCert b
      if ok then
        total := total + n
        IO.println s!"{path}: {n} laws replayed"
      else
        IO.println s!"{path}: REJECTED"
        failed := failed + 1
  IO.println s!"{total} laws replayed, {failed} certificates rejected"
  return (if failed == 0 then 0 else 1)
