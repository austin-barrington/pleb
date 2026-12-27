set_option warningAsError true

/-!
# Proof kernel rules (S2, step 4)

A Lean semantics of the total proof fragment and a soundness proof for each
rule of the proof kernel, `compiler/proofs.pleb` (a port of the seed's
`src/proof.rs`). Rules are cited by the kernel routine that applies them.

* Values (`Val`), types (`Ty`) and typing (`HasTy`) for unbounded `int`,
  `bool`, `str`, lists, options, tuples and declared choices.
* Kernel terms (`Term`) and their meaning (`den`) under a valuation of the
  kernel's variables. `den` is partial: `none` is a fault (division by zero,
  a value of the wrong shape).
* The source fragment (`Ex`, `St`) and its big-step evaluation (`Ev`, `Run`),
  with definitions as equations: a call runs the callee's body. Evaluation
  is deterministic (`Ev.det`).
* The kernel's own functions over terms (`truth`, `withFact`, `notT`,
  `eqOp`, `cmpOp`, `arith`, `append`, `listFold`, `sortInts`, `filterCons`,
  `equal`, `proves`, `caseRepl`), each with a soundness theorem.
* Judgments: `Good` (a term has a value of its type wherever the facts
  hold), `Rep` (a term is the value of a source expression), `RepFlow` (the
  same for a function body) and `Hold` (a proof obligation). Each reduction
  and proof rule is a theorem from the judgments of its premises to the
  judgment of its conclusion; `law_valid` turns a closed obligation into the
  law's validity.

The step 6 checker replays the kernel's work with these functions and
composes these theorems.

## Where the model and the kernel differ

* The kernel's budget (fuel and depth) and its type checks are left out.
  They only reject, so the model accepts at least as much.
* String literals are compared by their text. The lexer's only escapes are
  `\\` and `\"`, so each string has one spelling and equal text is equal
  strings; the model holds the strings themselves.
* `sort_ints` sorts with insertion sort here (`isort`). The kernel and the
  runtime both produce the ascending order of the same items, which is
  unique, so the sort used makes no difference.
* Integer `/` and `%` truncate toward zero (`Int.tdiv`, `Int.tmod`), as the
  runtime does.
* The goal is evaluated with the law's binders only (`restrict`). The
  kernel reduces it in its whole environment, which also holds case-field
  names. These agree because a field may not shadow a binder (E206), a
  constant (E206) or a function (E202 at the call), and a well-typed goal
  names nothing else.
* A binding of several names takes a tuple term's items; the model checks
  that the counts match (`bindT`), which the kernel leaves to the type
  checker.
* The kernel numbers fresh variables with one counter per law; the model
  numbers them by position in the context `Γ`. This renames variables and
  changes no meaning.
-/

namespace KernelRules

/-! ## Types -/

inductive Ty where
  | int
  | bool
  | str
  | list (t : Ty)
  | opt (t : Ty)
  | tup (ts : List Ty)
  | named (n : String)

mutual
def Ty.beq : Ty → Ty → Bool
  | .int, .int => true
  | .bool, .bool => true
  | .str, .str => true
  | .list a, .list b => Ty.beq a b
  | .opt a, .opt b => Ty.beq a b
  | .tup as, .tup bs => Ty.beqL as bs
  | .named a, .named b => a == b
  | _, _ => false
def Ty.beqL : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqL as bs
  | _, _ => false
end

mutual
theorem Ty.beq_eq : ∀ a b : Ty, Ty.beq a b = true → a = b
  | .int, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .bool, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .str, b, h => by cases b <;> first | rfl | simp [Ty.beq] at h
  | .list a, b, h => by
      cases b with
      | list b => rw [Ty.beq_eq a b (by simpa [Ty.beq] using h)]
      | _ => simp [Ty.beq] at h
  | .opt a, b, h => by
      cases b with
      | opt b => rw [Ty.beq_eq a b (by simpa [Ty.beq] using h)]
      | _ => simp [Ty.beq] at h
  | .tup as, b, h => by
      cases b with
      | tup bs => rw [Ty.beqL_eq as bs (by simpa [Ty.beq] using h)]
      | _ => simp [Ty.beq] at h
  | .named a, b, h => by
      cases b with
      | named b => simp [Ty.beq] at h; rw [h]
      | _ => simp [Ty.beq] at h
theorem Ty.beqL_eq : ∀ as bs : List Ty, Ty.beqL as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Ty.beqL] at h
  | _ :: _, [], h => by simp [Ty.beqL] at h
  | a :: as, b :: bs, h => by
      simp only [Ty.beqL, Bool.and_eq_true] at h
      rw [Ty.beq_eq a b h.1, Ty.beqL_eq as bs h.2]
end

mutual
theorem Ty.beq_refl : ∀ a : Ty, Ty.beq a a = true
  | .int => rfl
  | .bool => rfl
  | .str => rfl
  | .list a => by simp only [Ty.beq]; exact Ty.beq_refl a
  | .opt a => by simp only [Ty.beq]; exact Ty.beq_refl a
  | .tup as => by simp only [Ty.beq]; exact Ty.beqL_refl as
  | .named a => by simp [Ty.beq]
theorem Ty.beqL_refl : ∀ as : List Ty, Ty.beqL as as = true
  | [] => rfl
  | a :: as => by simp only [Ty.beqL, Ty.beq_refl a, Ty.beqL_refl as, Bool.and_self]
end

instance : DecidableEq Ty := fun a b =>
  if h : Ty.beq a b = true then isTrue (Ty.beq_eq a b h)
  else isFalse (fun e => h (e ▸ Ty.beq_refl a))

/-! ## Values -/

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | tup (vs : List Val)
  | nil
  | cons (h t : Val)
  | ch (tag : String) (vs : List Val)

/- A size that shrinks from a value to each of its parts, and from an
integer to its predecessor toward zero: the measure of induction. -/
mutual
def Val.size : Val → Nat
  | .int n => n.natAbs
  | .bool _ => 0
  | .str _ => 0
  | .tup vs => Val.sizeL vs + 1
  | .nil => 0
  | .cons h t => Val.size h + Val.size t + 1
  | .ch _ vs => Val.sizeL vs + 1
def Val.sizeL : List Val → Nat
  | [] => 0
  | v :: vs => Val.size v + Val.sizeL vs
end

theorem Val.size_mem : ∀ {vs : List Val} {v : Val}, v ∈ vs → Val.size v ≤ Val.sizeL vs
  | [], _, h => by cases h
  | w :: ws, v, h => by
      simp only [Val.sizeL]
      cases h with
      | head => omega
      | tail _ h => have := Val.size_mem h; omega

def Val.toList : Val → Option (List Val)
  | .nil => some []
  | .cons h t => (Val.toList t).map (h :: ·)
  | _ => none

def Val.ofList : List Val → Val
  | [] => .nil
  | v :: vs => .cons v (Val.ofList vs)

theorem Val.toList_ofList : ∀ vs, Val.toList (Val.ofList vs) = some vs
  | [] => rfl
  | v :: vs => by simp [Val.ofList, Val.toList, Val.toList_ofList vs]

theorem Val.ofList_toList : ∀ {a : Val} {xs}, Val.toList a = some xs → Val.ofList xs = a
  | .nil, xs, h => by simp [Val.toList] at h; subst h; rfl
  | .cons x t, xs, h => by
      simp only [Val.toList, Option.map_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      simp [Val.ofList, Val.ofList_toList hy]
  | .int _, _, h | .bool _, _, h | .str _, _, h | .tup _, _, h | .ch _ _, _, h => by
      simp [Val.toList] at h

def Val.asInt : Val → Option Int
  | .int n => some n
  | _ => none

def intsOf : List Val → Option (List Int)
  | [] => some []
  | v :: vs => match Val.asInt v, intsOf vs with
    | some n, some ns => some (n :: ns)
    | _, _ => none

/-! ## Choice declarations and typing -/

/-- A choice type's variants: tag and field types, in declaration order. -/
abbrev Decls := String → Option (List (String × List Ty))

/-- The first variant with the tag, as `variant_fields` finds it. -/
def lookupV : List (String × List Ty) → String → Option (List Ty)
  | [], _ => none
  | (g, fs) :: cs, tag => if g = tag then some fs else lookupV cs tag

inductive HasTy (D : Decls) : Val → Ty → Prop
  | int : HasTy D (.int n) .int
  | bool : HasTy D (.bool b) .bool
  | str : HasTy D (.str s) .str
  | nil : HasTy D .nil (.list t)
  | cons : HasTy D h t → HasTy D tl (.list t) → HasTy D (.cons h tl) (.list t)
  | optNone : HasTy D (.ch "none" []) (.opt t)
  | optSome : HasTy D v t → HasTy D (.ch "some" [v]) (.opt t)
  | tup : vs.length = ts.length → (∀ p ∈ vs.zip ts, HasTy D p.1 p.2) →
      HasTy D (.tup vs) (.tup ts)
  | ch : D n = some cs → lookupV cs tag = some fs → vs.length = fs.length →
      (∀ p ∈ vs.zip fs, HasTy D p.1 p.2) → HasTy D (.ch tag vs) (.named n)

/-- Typing of a list of values against a list of types. -/
def HasTys (D : Decls) (vs : List Val) (ts : List Ty) : Prop :=
  vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, HasTy D p.1 p.2

theorem HasTys.nil : HasTys D [] [] := ⟨rfl, by simp⟩

theorem HasTys.cons_iff : HasTys D (v :: vs) (t :: ts) ↔ HasTy D v t ∧ HasTys D vs ts := by
  simp only [HasTys, List.length_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp,
    Nat.add_right_cancel_iff]
  constructor
  · rintro ⟨hl, hv, hr⟩; exact ⟨hv, hl, hr⟩
  · rintro ⟨hv, hl, hr⟩; exact ⟨hl, hv, hr⟩

theorem HasTy.ofList : ∀ {vs : List Val}, (∀ v ∈ vs, HasTy D v t) → HasTy D (Val.ofList vs) (.list t)
  | [], _ => .nil
  | v :: vs, h => .cons (h v (by simp)) (HasTy.ofList (fun w hw => h w (by simp [hw])))

theorem HasTy.toList : ∀ {a : Val} {xs}, HasTy D a (.list t) → Val.toList a = some xs → ∀ v ∈ xs, HasTy D v t
  | .nil, xs, _, h => by simp [Val.toList] at h; subst h; simp
  | .cons x r, xs, ht, h => by
      simp only [Val.toList, Option.map_eq_some_iff] at h
      obtain ⟨ys, hy, rfl⟩ := h
      cases ht with
      | cons hx hr =>
        intro v hv
        cases hv with
        | head => exact hx
        | tail _ hv => exact HasTy.toList hr hy v hv
  | .int _, _, _, h | .bool _, _, _, h | .str _, _, _, h | .tup _, _, _, h | .ch _ _, _, _, h => by
      simp [Val.toList] at h

theorem HasTy.list_toList : ∀ {a : Val}, HasTy D a (.list t) → ∃ xs, Val.toList a = some xs
  | .nil, _ => ⟨[], rfl⟩
  | .cons x r, ht => by
      cases ht with
      | cons _ hr =>
        obtain ⟨ys, hy⟩ := HasTy.list_toList hr
        exact ⟨x :: ys, by simp [Val.toList, hy]⟩
  | .int _, ht | .bool _, ht | .str _, ht | .tup _, ht | .ch _ _, ht => by cases ht

theorem HasTy.int_inv : HasTy D a .int → ∃ n, a = .int n := by
  intro h; cases h; exact ⟨_, rfl⟩

theorem HasTy.bool_inv : HasTy D a .bool → ∃ b, a = .bool b := by
  intro h; cases h; exact ⟨_, rfl⟩

theorem intsOf_ints : ∀ {xs : List Val}, (∀ v ∈ xs, HasTy D v .int) → ∃ ns, intsOf xs = some ns
  | [], _ => ⟨[], rfl⟩
  | v :: vs, h => by
      obtain ⟨n, rfl⟩ := HasTy.int_inv (h v (by simp))
      obtain ⟨ns, hns⟩ := intsOf_ints (xs := vs) (fun w hw => h w (by simp [hw]))
      exact ⟨n :: ns, by simp [intsOf, Val.asInt, hns]⟩

theorem intsOf_map : ∀ (ns : List Int), intsOf (ns.map Val.int) = some ns
  | [] => rfl
  | n :: ns => by simp [intsOf, Val.asInt, intsOf_map ns]

/-! ## Sorting

`sorted_ints` returns the sorted permutation of its list. The runtime sorts
by heap sort; the model sorts by insertion. Both give the unique ascending
permutation, which is all the kernel's `sort_ints` relies on. -/

def ins (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List Int → List Int
  | [] => []
  | x :: xs => ins x (isort xs)

theorem mem_ins : ∀ {ys : List Int} {z x : Int}, z ∈ ins x ys → z = x ∨ z ∈ ys
  | [], z, x, h => by simp [ins] at h; exact .inl h
  | y :: ys, z, x, h => by
      unfold ins at h
      split at h
      · simp only [List.mem_cons] at h
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (by simp [h])
        · exact .inr (by simp [h])
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact .inr (by simp [h])
        · rcases mem_ins h with h | h
          · exact .inl h
          · exact .inr (by simp [h])

theorem ins_sorted : ∀ {ys : List Int} (x : Int), ys.Pairwise (· ≤ ·) → (ins x ys).Pairwise (· ≤ ·)
  | [], x, _ => by simp [ins]
  | y :: ys, x, h => by
      unfold ins
      rw [List.pairwise_cons] at h
      split
      · rename_i hxy
        refine List.Pairwise.cons ?_ (List.Pairwise.cons h.1 h.2)
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hxy
        · exact Int.le_trans hxy (h.1 z hz)
      · rename_i hxy
        refine List.Pairwise.cons ?_ (ins_sorted x h.2)
        intro z hz
        rcases mem_ins hz with rfl | hz
        · omega
        · exact h.1 z hz

theorem isort_sorted : ∀ (xs : List Int), (isort xs).Pairwise (· ≤ ·)
  | [] => by simp [isort]
  | x :: xs => ins_sorted x (isort_sorted xs)

theorem isort_of_sorted : ∀ {xs : List Int}, xs.Pairwise (· ≤ ·) → isort xs = xs
  | [], _ => rfl
  | x :: xs, h => by
      rw [List.pairwise_cons] at h
      simp only [isort, isort_of_sorted h.2]
      cases xs with
      | nil => rfl
      | cons y ys => simp [ins, h.1 y (by simp)]

/-- Sorting an already sorted list changes nothing: the rule behind
`sort_ints` returning a sorted term unchanged. -/
theorem isort_isort (xs : List Int) : isort (isort xs) = isort xs :=
  isort_of_sorted (isort_sorted xs)

/-! ## Kernel terms

`Term` mirrors the kernel's `Term` (`proofs.pleb`, `type Term`): a variable,
a literal, a tuple, a list cell, a choice, an operator application or a
conditional. The kernel's `&&` and `||` applications are `and` and `or`
here, because they evaluate their right operand only when needed, and its
`filter:name` applications are `filt`. Every other operator is strict.
Variables carry the type they were created with (`fresh`). The kernel names
its strict operators by text (`!`, `==`, `<`, `+`, `-`, `*`, `/`, `%`,
`append`, `len`, `sum`, `sort:ascending-int`); `Op` lists them. -/

inductive Op where
  | not | eq | lt | add | sub | mul | div | mod | append | len | sum | sort
  deriving DecidableEq

inductive Term where
  | var (n : Nat) (t : Ty)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | tup (ts : List Term)
  | nil
  | cons (h t : Term)
  | ch (tag : String) (ts : List Term)
  | op (f : Op) (ts : List Term)
  | and (l r : Term)
  | or (l r : Term)
  | filt (f : String) (t : Term)
  | ite (c y n : Term)

mutual
def Term.beq : Term → Term → Bool
  | .var n t, .var m u => n == m && t == u
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .tup as, .tup bs => Term.beqL as bs
  | .nil, .nil => true
  | .cons a b, .cons c d => Term.beq a c && Term.beq b d
  | .ch g as, .ch h bs => g == h && Term.beqL as bs
  | .op f as, .op g bs => f == g && Term.beqL as bs
  | .and a b, .and c d => Term.beq a c && Term.beq b d
  | .or a b, .or c d => Term.beq a c && Term.beq b d
  | .filt f a, .filt g b => f == g && Term.beq a b
  | .ite a b c, .ite d e f => Term.beq a d && Term.beq b e && Term.beq c f
  | _, _ => false
def Term.beqL : List Term → List Term → Bool
  | [], [] => true
  | a :: as, b :: bs => Term.beq a b && Term.beqL as bs
  | _, _ => false
end

mutual
theorem Term.beq_eq : ∀ a b : Term, Term.beq a b = true → a = b
  | .var n t, b, h => by
      cases b with
      | var m u => simp [Term.beq] at h; rw [h.1, h.2]
      | _ => simp [Term.beq] at h
  | .int n, b, h => by
      cases b with
      | int m => simp [Term.beq] at h; rw [h]
      | _ => simp [Term.beq] at h
  | .bool n, b, h => by
      cases b with
      | bool m => simp [Term.beq] at h; rw [h]
      | _ => simp [Term.beq] at h
  | .str n, b, h => by
      cases b with
      | str m => simp [Term.beq] at h; rw [h]
      | _ => simp [Term.beq] at h
  | .tup as, b, h => by
      cases b with
      | tup bs => rw [Term.beqL_eq as bs (by simpa [Term.beq] using h)]
      | _ => simp [Term.beq] at h
  | .nil, b, h => by cases b <;> first | rfl | simp [Term.beq] at h
  | .cons x y, b, h => by
      cases b with
      | cons z w =>
        simp only [Term.beq, Bool.and_eq_true] at h
        rw [Term.beq_eq x z h.1, Term.beq_eq y w h.2]
      | _ => simp [Term.beq] at h
  | .ch g as, b, h => by
      cases b with
      | ch g' bs =>
        simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, Term.beqL_eq as bs h.2]
      | _ => simp [Term.beq] at h
  | .op g as, b, h => by
      cases b with
      | op g' bs =>
        simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, Term.beqL_eq as bs h.2]
      | _ => simp [Term.beq] at h
  | .and x y, b, h => by
      cases b with
      | and z w =>
        simp only [Term.beq, Bool.and_eq_true] at h
        rw [Term.beq_eq x z h.1, Term.beq_eq y w h.2]
      | _ => simp [Term.beq] at h
  | .or x y, b, h => by
      cases b with
      | or z w =>
        simp only [Term.beq, Bool.and_eq_true] at h
        rw [Term.beq_eq x z h.1, Term.beq_eq y w h.2]
      | _ => simp [Term.beq] at h
  | .filt g x, b, h => by
      cases b with
      | filt g' y =>
        simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1, Term.beq_eq x y h.2]
      | _ => simp [Term.beq] at h
  | .ite x y z, b, h => by
      cases b with
      | ite x' y' z' =>
        simp only [Term.beq, Bool.and_eq_true] at h
        rw [Term.beq_eq x x' h.1.1, Term.beq_eq y y' h.1.2, Term.beq_eq z z' h.2]
      | _ => simp [Term.beq] at h
theorem Term.beqL_eq : ∀ as bs : List Term, Term.beqL as bs = true → as = bs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Term.beqL] at h
  | _ :: _, [], h => by simp [Term.beqL] at h
  | a :: as, b :: bs, h => by
      simp only [Term.beqL, Bool.and_eq_true] at h
      rw [Term.beq_eq a b h.1, Term.beqL_eq as bs h.2]
end

mutual
theorem Term.beq_refl : ∀ a : Term, Term.beq a a = true
  | .var n t => by simp [Term.beq]
  | .int n => by simp [Term.beq]
  | .bool n => by simp [Term.beq]
  | .str n => by simp [Term.beq]
  | .tup as => by simp only [Term.beq]; exact Term.beqL_refl as
  | .nil => rfl
  | .cons x y => by simp only [Term.beq, Term.beq_refl x, Term.beq_refl y, Bool.and_self]
  | .ch g as => by simp only [Term.beq, beq_self_eq_true, Term.beqL_refl as, Bool.and_self]
  | .op g as => by simp only [Term.beq, beq_self_eq_true, Term.beqL_refl as, Bool.and_self]
  | .and x y => by simp only [Term.beq, Term.beq_refl x, Term.beq_refl y, Bool.and_self]
  | .or x y => by simp only [Term.beq, Term.beq_refl x, Term.beq_refl y, Bool.and_self]
  | .filt g x => by simp only [Term.beq, beq_self_eq_true, Term.beq_refl x, Bool.and_self]
  | .ite x y z => by
      simp only [Term.beq, Term.beq_refl x, Term.beq_refl y, Term.beq_refl z, Bool.and_self]
theorem Term.beqL_refl : ∀ as : List Term, Term.beqL as as = true
  | [] => rfl
  | a :: as => by simp only [Term.beqL, Term.beq_refl a, Term.beqL_refl as, Bool.and_self]
end

instance : DecidableEq Term := fun a b =>
  if h : Term.beq a b = true then isTrue (Term.beq_eq a b h)
  else isFalse (fun e => h (e ▸ Term.beq_refl a))

/-- The kernel's list literal: cells ending in `nil`. -/
def Term.ofList : List Term → Term
  | [] => .nil
  | t :: ts => .cons t (Term.ofList ts)

end KernelRules

namespace KernelRules

/-! ## Meaning of terms

A valuation gives each kernel variable a value. `pr` gives the meaning of a
filter predicate by name: `PredOK` (below) ties it to running the
predicate's definition. -/

abbrev Asg := Nat → Val

def filterSem (p : Val → Option Val) : List Val → Option (List Val)
  | [] => some []
  | v :: vs => match p v, filterSem p vs with
    | some (.bool true), some ws => some (v :: ws)
    | some (.bool false), some ws => some ws
    | _, _ => none

open Classical in
noncomputable def opSem : Op → List Val → Option Val
  | .not, [.bool b] => some (.bool !b)
  | .eq, [a, b] => some (.bool (decide (a = b)))
  | .lt, [.int a, .int b] => some (.bool (decide (a < b)))
  | .add, [.int a, .int b] => some (.int (a + b))
  | .sub, [.int a, .int b] => some (.int (a - b))
  | .mul, [.int a, .int b] => some (.int (a * b))
  | .div, [.int a, .int b] => if b = 0 then none else some (.int (a.tdiv b))
  | .mod, [.int a, .int b] => if b = 0 then none else some (.int (a.tmod b))
  | .append, [a, b] => match a.toList, b.toList with
    | some xs, some ys => some (Val.ofList (xs ++ ys))
    | _, _ => none
  | .len, [a] => (a.toList).map (fun xs => .int xs.length)
  | .sum, [a] => (a.toList.bind intsOf).map (fun ns => .int ns.sum)
  | .sort, [a] => (a.toList.bind intsOf).map (fun ns => Val.ofList ((isort ns).map .int))
  | _, _ => none

section
variable (pr : String → Val → Option Val)

mutual
noncomputable def den (ρ : Asg) : Term → Option Val
  | .var n _ => some (ρ n)
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .str s => some (.str s)
  | .tup ts => (denL ρ ts).map .tup
  | .nil => some .nil
  | .cons h t => match den ρ h, den ρ t with
    | some a, some b => some (.cons a b)
    | _, _ => none
  | .ch g ts => (denL ρ ts).map (.ch g)
  | .op f ts => (denL ρ ts).bind (opSem f)
  | .and l r => match den ρ l with
    | some (.bool false) => some (.bool false)
    | some (.bool true) => match den ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .or l r => match den ρ l with
    | some (.bool true) => some (.bool true)
    | some (.bool false) => match den ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none
  | .filt f t => match den ρ t with
    | some a => match a.toList with
      | some xs => (filterSem (pr f) xs).map Val.ofList
      | none => none
    | none => none
  | .ite c y n => match den ρ c with
    | some (.bool true) => den ρ y
    | some (.bool false) => den ρ n
    | _ => none
noncomputable def denL (ρ : Asg) : List Term → Option (List Val)
  | [] => some []
  | t :: ts => match den ρ t, denL ρ ts with
    | some a, some b => some (a :: b)
    | _, _ => none
end

abbrev Facts := List (Term × Bool)
abbrev Eqns := List (Term × Term)

/-- Every fact holds: its term has the recorded truth value. -/
def SatF (ρ : Asg) (F : Facts) : Prop := ∀ p ∈ F, den pr ρ p.1 = some (.bool p.2)

/-- Every equation holds: both sides have one value. -/
def SatE (ρ : Asg) (E : Eqns) : Prop := ∀ p ∈ E, ∃ v, den pr ρ p.1 = some v ∧ den pr ρ p.2 = some v

theorem SatF.append : SatF pr ρ F → SatF pr ρ G → SatF pr ρ (F ++ G) := by
  intro h1 h2 p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h1 p hp
  · exact h2 p hp

theorem SatF.of_append : SatF pr ρ (F ++ G) → SatF pr ρ F :=
  fun h p hp => h p (List.mem_append.2 (.inl hp))

theorem SatE.append : SatE pr ρ E → (∃ v, den pr ρ l = some v ∧ den pr ρ r = some v) →
    SatE pr ρ (E ++ [(l, r)]) := by
  intro h1 h2 p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact h1 p hp
  · simp at hp; subst hp; exact h2

/-! ### Unfolding `den` -/

theorem den_cons : den pr ρ (.cons h t) = some v ↔
    ∃ a b, den pr ρ h = some a ∧ den pr ρ t = some b ∧ v = .cons a b := by
  simp only [den]
  cases den pr ρ h <;> cases den pr ρ t <;> simp [eq_comm]

theorem denL_cons : denL pr ρ (t :: ts) = some vs ↔
    ∃ a b, den pr ρ t = some a ∧ denL pr ρ ts = some b ∧ vs = a :: b := by
  simp only [denL]
  cases den pr ρ t <;> cases denL pr ρ ts <;> simp [eq_comm]

theorem den_op1 : den pr ρ (.op f [a]) = (den pr ρ a).bind (fun x => opSem f [x]) := by
  simp only [den, denL]
  cases den pr ρ a <;> rfl

theorem den_op2 : den pr ρ (.op f [a, b]) = (match den pr ρ a, den pr ρ b with
    | some x, some y => opSem f [x, y]
    | _, _ => none) := by
  simp only [den, denL]
  cases den pr ρ a <;> cases den pr ρ b <;> rfl

theorem den_ite : den pr ρ (.ite c y n) = (match den pr ρ c with
    | some (.bool true) => den pr ρ y
    | some (.bool false) => den pr ρ n
    | _ => none) := by
  simp only [den]

theorem den_ite_true (h : den pr ρ c = some (.bool true)) : den pr ρ (.ite c y n) = den pr ρ y := by
  simp only [den, h]

theorem den_ite_false (h : den pr ρ c = some (.bool false)) : den pr ρ (.ite c y n) = den pr ρ n := by
  simp only [den, h]

theorem den_ite_some (h : den pr ρ (.ite c y n) = some v) :
    (den pr ρ c = some (.bool true) ∧ den pr ρ y = some v) ∨
    (den pr ρ c = some (.bool false) ∧ den pr ρ n = some v) := by
  rw [den_ite] at h
  split at h
  · rename_i hc; exact .inl ⟨hc, h⟩
  · rename_i hc; exact .inr ⟨hc, h⟩
  · simp at h

theorem den_and (l r : Term) : den pr ρ (.and l r) = (match den pr ρ l with
    | some (.bool false) => some (.bool false)
    | some (.bool true) => match den pr ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none) := by
  simp only [den]

theorem den_or (l r : Term) : den pr ρ (.or l r) = (match den pr ρ l with
    | some (.bool true) => some (.bool true)
    | some (.bool false) => match den pr ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none
    | _ => none) := by
  simp only [den]

theorem den_and_some (h : den pr ρ (.and l r) = some v) :
    (den pr ρ l = some (.bool false) ∧ v = .bool false) ∨
    (∃ b, den pr ρ l = some (.bool true) ∧ den pr ρ r = some (.bool b) ∧ v = .bool b) := by
  rw [den_and] at h
  split at h
  · rename_i hl; simp at h; exact .inl ⟨hl, h.symm⟩
  · rename_i hl
    split at h
    · rename_i b hr; simp at h; exact .inr ⟨b, hl, hr, h.symm⟩
    · simp at h
  · simp at h

theorem den_or_some (h : den pr ρ (.or l r) = some v) :
    (den pr ρ l = some (.bool true) ∧ v = .bool true) ∨
    (∃ b, den pr ρ l = some (.bool false) ∧ den pr ρ r = some (.bool b) ∧ v = .bool b) := by
  rw [den_or] at h
  split at h
  · rename_i hl; simp at h; exact .inl ⟨hl, h.symm⟩
  · rename_i hl
    split at h
    · rename_i b hr; simp at h; exact .inr ⟨b, hl, hr, h.symm⟩
    · simp at h
  · simp at h

/-! ### Operator inversions -/

theorem opSem_not : opSem .not [x] = some v ↔ ∃ b, x = .bool b ∧ v = .bool !b := by
  cases x <;> simp [opSem, eq_comm]

open Classical in
theorem opSem_eq : opSem .eq [x, y] = some (.bool (decide (x = y))) := by
  simp [opSem]

theorem opSem_lt : opSem .lt [x, y] = some v ↔
    ∃ a b, x = .int a ∧ y = .int b ∧ v = .bool (decide (a < b)) := by
  cases x <;> cases y <;> simp [opSem, eq_comm]

theorem den_not (h : den pr ρ x = some (.bool b)) : den pr ρ (.op .not [x]) = some (.bool !b) := by
  rw [den_op1, h]; rfl

theorem den_not_some (h : den pr ρ (.op .not [x]) = some v) :
    ∃ b, den pr ρ x = some (.bool b) ∧ v = .bool !b := by
  rw [den_op1] at h
  cases hx : den pr ρ x with
  | none => rw [hx] at h; simp at h
  | some a =>
    rw [hx] at h
    obtain ⟨b, rfl, rfl⟩ := (opSem_not).1 h
    exact ⟨b, rfl, rfl⟩

theorem den_lt_some (h : den pr ρ (.op .lt [x, y]) = some v) :
    ∃ a b, den pr ρ x = some (.int a) ∧ den pr ρ y = some (.int b) ∧ v = .bool (decide (a < b)) := by
  rw [den_op2] at h
  cases hx : den pr ρ x <;> cases hy : den pr ρ y <;> rw [hx, hy] at h <;> simp at h
  obtain ⟨a, b, rfl, rfl, rfl⟩ := (opSem_lt).1 h
  exact ⟨a, b, rfl, rfl, rfl⟩

theorem den_lt (hx : den pr ρ x = some (.int a)) (hy : den pr ρ y = some (.int b)) :
    den pr ρ (.op .lt [x, y]) = some (.bool (decide (a < b))) := by
  rw [den_op2, hx, hy]; simp [opSem]

open Classical in
theorem den_eq (hx : den pr ρ x = some a) (hy : den pr ρ y = some b) :
    den pr ρ (.op .eq [x, y]) = some (.bool (decide (a = b))) := by
  rw [den_op2, hx, hy]; exact opSem_eq

open Classical in
theorem den_eq_some (h : den pr ρ (.op .eq [x, y]) = some v) :
    ∃ a b, den pr ρ x = some a ∧ den pr ρ y = some b ∧ v = .bool (decide (a = b)) := by
  rw [den_op2] at h
  cases hx : den pr ρ x <;> cases hy : den pr ρ y <;> rw [hx, hy] at h <;> simp at h
  rw [opSem_eq] at h
  exact ⟨_, _, rfl, rfl, (Option.some.inj h).symm⟩

end

/-! ## Facts: `truth`, `with_fact`, `not`, `conditional`

`truth` (`proofs.pleb`: `truth`) decides a boolean term from its literal
value, from the latest fact about it, from `!`, and from facts `a < b` about
integers. -/

def lookupF (F : Facts) (t : Term) : Option Bool :=
  (F.reverse.find? (fun p => p.1 == t)).map Prod.snd

def truth (F : Facts) : Term → Option Bool
  | .bool b => some b
  | .op .not [x] => match lookupF F (.op .not [x]) with
    | some b => some b
    | none => (truth F x).map (!·)
  | .op .lt [a, b] => match lookupF F (.op .lt [a, b]) with
    | some v => some v
    | none => if lookupF F (.op .lt [b, a]) = some true then some false else none
  | .op .eq [a, b] => match lookupF F (.op .eq [a, b]) with
    | some v => some v
    | none => match lookupF F (.op .lt [a, b]), lookupF F (.op .lt [b, a]) with
      | some true, _ => some false
      | _, some true => some false
      | some false, some false => some true
      | _, _ => none
  | t => lookupF F t

/-- `with_fact`: record that a term has a truth value, looking through `!`. -/
def withFact (F : Facts) (t : Term) (b : Bool) : Facts :=
  match t with
  | .op .not [x] => F ++ [(x, !b)]
  | _ => F ++ [(t, b)]

/-- `not`: a known truth value, a removed `!`, or a new `!`. -/
def notT (F : Facts) (t : Term) : Term :=
  match truth F t with
  | some b => .bool !b
  | none => match t with
    | .op .not [x] => x
    | _ => .op .not [t]

/-- `conditional`: an `if` term, or either side when the two are equal. -/
def cond (c y n : Term) : Term := if y = n then y else .ite c y n

section
variable {pr : String → Val → Option Val}

theorem lookupF_mem : lookupF F t = some b → (t, b) ∈ F := by
  intro h
  simp only [lookupF, Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hp
  have hq := List.find?_some hp
  simp only [beq_iff_eq] at hq
  rw [List.mem_reverse] at hm
  subst hq
  exact hm

theorem lookupF_sound (hF : SatF pr ρ F) (h : lookupF F t = some b) : den pr ρ t = some (.bool b) :=
  hF _ (lookupF_mem h)

theorem eq_false_of_lt (hF : SatF pr ρ F) (h : lookupF F (.op .lt [a, c]) = some true) :
    den pr ρ (.op .eq [a, c]) = some (.bool false) := by
  obtain ⟨m, n, hm, hn, he⟩ := den_lt_some pr (lookupF_sound hF h)
  have hmn : m < n := by simpa using he.symm
  rw [den_eq pr hm hn]; simp; omega

theorem eq_false_of_gt (hF : SatF pr ρ F) (h : lookupF F (.op .lt [c, a]) = some true) :
    den pr ρ (.op .eq [a, c]) = some (.bool false) := by
  obtain ⟨m, n, hm, hn, he⟩ := den_lt_some pr (lookupF_sound hF h)
  have hmn : m < n := by simpa using he.symm
  rw [den_eq pr hn hm]; simp; omega

theorem eq_true_of_nlt (hF : SatF pr ρ F) (h1 : lookupF F (.op .lt [a, c]) = some false)
    (h2 : lookupF F (.op .lt [c, a]) = some false) : den pr ρ (.op .eq [a, c]) = some (.bool true) := by
  obtain ⟨m, n, hm, hn, he⟩ := den_lt_some pr (lookupF_sound hF h1)
  obtain ⟨m', n', hm', hn', he'⟩ := den_lt_some pr (lookupF_sound hF h2)
  rw [hm] at hn'; rw [hn] at hm'
  simp only [Option.some.injEq, Val.int.injEq] at hm' hn'
  subst hm' hn'
  have h1 : ¬ m < n := by simpa using he.symm
  have h2 : ¬ n < m := by simpa using he'.symm
  rw [den_eq pr hm hn]; simp; omega

theorem truth_sound (hF : SatF pr ρ F) : ∀ (t : Term) {b : Bool}, truth F t = some b →
    den pr ρ t = some (.bool b)
  | .bool c, b, h => by simp [truth] at h; subst h; rfl
  | .op .not [x], b, h => by
      simp only [truth] at h
      split at h
      · rename_i v hv; simp at h; subst h; exact lookupF_sound hF hv
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨c, hc, rfl⟩ := h
        exact den_not pr (truth_sound hF x hc)
  | .op .lt [a, c], b, h => by
      simp only [truth] at h
      cases hv : lookupF F (.op .lt [a, c]) with
      | some v => rw [hv] at h; simp at h; subst h; exact lookupF_sound hF hv
      | none =>
        rw [hv] at h
        cases hba : lookupF F (.op .lt [c, a]) with
        | none => simp [hba] at h
        | some w =>
          cases w
          · simp [hba] at h
          · simp [hba] at h; subst h
            obtain ⟨m, n, hm, hn, he⟩ := den_lt_some pr (lookupF_sound hF hba)
            have hmn : m < n := by simpa using he.symm
            rw [den_lt pr hn hm]; simp; omega
  | .op .eq [a, c], b, h => by
      simp only [truth] at h
      cases hv : lookupF F (.op .eq [a, c]) with
      | some v => rw [hv] at h; simp at h; subst h; exact lookupF_sound hF hv
      | none =>
        rw [hv] at h
        cases hab : lookupF F (.op .lt [a, c]) with
        | none =>
          cases hba : lookupF F (.op .lt [c, a]) with
          | none => simp [hab, hba] at h
          | some w =>
            cases w
            · simp [hab, hba] at h
            · simp [hab, hba] at h; subst h; exact eq_false_of_gt hF hba
        | some u =>
          cases u
          · cases hba : lookupF F (.op .lt [c, a]) with
            | none => simp [hab, hba] at h
            | some w =>
              cases w
              · simp [hab, hba] at h; subst h; exact eq_true_of_nlt hF hab hba
              · simp [hab, hba] at h; subst h; exact eq_false_of_gt hF hba
          · simp [hab] at h; subst h; exact eq_false_of_lt hF hab
  | .var _ _, _, h | .int _, _, h | .str _, _, h | .tup _, _, h | .nil, _, h | .cons _ _, _, h
  | .ch _ _, _, h | .and _ _, _, h | .or _ _, _, h | .filt _ _, _, h | .ite _ _ _, _, h => by
      simp only [truth] at h; exact lookupF_sound hF h
  | .op .not [], _, h | .op .not (_ :: _ :: _), _, h | .op .lt [], _, h | .op .lt [_], _, h
  | .op .lt (_ :: _ :: _ :: _), _, h | .op .eq [], _, h | .op .eq [_], _, h
  | .op .eq (_ :: _ :: _ :: _), _, h => by
      simp only [truth] at h; exact lookupF_sound hF h
  | .op .add _, _, h | .op .sub _, _, h | .op .mul _, _, h | .op .div _, _, h | .op .mod _, _, h
  | .op .append _, _, h | .op .len _, _, h | .op .sum _, _, h | .op .sort _, _, h => by
      simp only [truth] at h; exact lookupF_sound hF h

theorem withFact_sound (hF : SatF pr ρ F) (h : den pr ρ t = some (.bool b)) :
    SatF pr ρ (withFact F t b) := by
  unfold withFact
  split
  · rename_i x
    obtain ⟨c, hc, he⟩ := den_not_some pr h
    simp only [Val.bool.injEq] at he
    subst he
    refine SatF.append pr hF ?_
    intro p hp; simp at hp; subst hp; simpa using hc
  · refine SatF.append pr hF ?_
    intro p hp; simp at hp; subst hp; exact h

theorem withFact_extends : ∃ G, withFact F t b = F ++ G := by
  unfold withFact; split <;> exact ⟨_, rfl⟩

theorem notT_sound (hF : SatF pr ρ F) (h : den pr ρ t = some (.bool b)) :
    den pr ρ (notT F t) = some (.bool !b) := by
  unfold notT
  split
  · rename_i c hc
    rw [truth_sound hF t hc] at h
    simp at h; subst h; rfl
  · split
    · rename_i x
      obtain ⟨c, hc, he⟩ := den_not_some pr h
      simp only [Val.bool.injEq] at he
      subst he; simpa using hc
    · exact den_not pr h

theorem cond_sound (hc : den pr ρ c = some (.bool b)) :
    den pr ρ (cond c y n) = if b then den pr ρ y else den pr ρ n := by
  unfold cond
  split
  · rename_i he; subst he; cases b <;> rfl
  · cases b
    · exact den_ite_false pr hc
    · exact den_ite_true pr hc

end

end KernelRules

namespace KernelRules

/-! ## Operators (`operator`, `append`, `list_fold`, `sort_ints`, `filter`)

Each function below is one branch of the kernel's `operator` or one of its
list routines; each theorem says the term it builds has the value the
operator gives its operands' values. -/

/-- `==` before `truth`: syntactic equality, literals, distinct
constructors, else an `==` term. -/
def eqRaw (l r : Term) : Term :=
  if l = r then .bool true else
  match l, r with
  | .int a, .int b => .bool (decide (a = b))
  | .bool a, .bool b => .bool (decide (a = b))
  | .str a, .str b => .bool (decide (a = b))
  | .nil, .cons _ _ => .bool false
  | .cons _ _, .nil => .bool false
  | .ch a _, .ch b _ => if a = b then .op .eq [l, r] else .bool false
  | _, _ => .op .eq [l, r]

def eqOp (F : Facts) (l r : Term) : Term :=
  match truth F (eqRaw l r) with
  | some b => .bool b
  | none => eqRaw l r

def neOp (F : Facts) (l r : Term) : Term := notT F (eqRaw l r)

def andOp (F : Facts) (l r : Term) : Term :=
  match truth F l, truth F r with
  | some false, _ => .bool false
  | _, some false => .bool false
  | some true, _ => r
  | _, some true => l
  | _, _ => .and l r

def orOp (F : Facts) (l r : Term) : Term :=
  match truth F l, truth F r with
  | some true, _ => .bool true
  | _, some true => .bool true
  | some false, _ => r
  | _, some false => l
  | _, _ => .or l r

def ltRaw (a b : Term) : Term :=
  match a, b with
  | .int x, .int y => .bool (decide (x < y))
  | _, _ => if a = b then .bool false else .op .lt [a, b]

inductive Cmp where
  | lt | gt | le | ge

def cmpSem : Cmp → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .gt, x, y => decide (y < x)
  | .le, x, y => !decide (y < x)
  | .ge, x, y => !decide (x < y)

/-- `<`, `>`, `<=`, `>=`: `>` and `<=` swap their operands; `<=` and `>=`
negate a `<`. -/
def cmpOp (F : Facts) (k : Cmp) (l r : Term) : Term :=
  match k with
  | .lt => match truth F (ltRaw l r) with
    | some v => .bool v
    | none => ltRaw l r
  | .gt => match truth F (ltRaw r l) with
    | some v => .bool v
    | none => ltRaw r l
  | .le => notT F (ltRaw r l)
  | .ge => notT F (ltRaw l r)

inductive AOp where
  | add | sub | mul | div | mod
  deriving DecidableEq

def AOp.op : AOp → Op
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

def aSem : AOp → Int → Int → Option Int
  | .add, x, y => some (x + y)
  | .sub, x, y => some (x - y)
  | .mul, x, y => some (x * y)
  | .div, x, y => if y = 0 then none else some (x.tdiv y)
  | .mod, x, y => if y = 0 then none else some (x.tmod y)

def isIntLit : Term → Bool
  | .int _ => true
  | _ => false

/-- The arithmetic branch of `operator` after reassociation: literals fold;
`/` and `%` need a divisor known to be nonzero; identities with `0` and `1`
simplify. -/
def arithBase (F : Facts) (o : AOp) (l r : Term) : Option Term :=
  match l, r with
  | .int a, .int b => (aSem o a b).map .int
  | _, _ =>
    if (o = .div ∨ o = .mod) ∧ isIntLit r = false ∧ truth F (.op .eq [r, .int 0]) ≠ some false then none
    else if (o = .add ∨ o = .sub) ∧ r = .int 0 then some l
    else if o = .add ∧ l = .int 0 then some r
    else if o = .sub ∧ l = r then some (.int 0)
    else if o = .mul ∧ (l = .int 0 ∨ r = .int 0) then some (.int 0)
    else if o = .mul ∧ r = .int 1 then some l
    else if o = .mul ∧ l = .int 1 then some r
    else some (.op o.op [l, r])

/-- `operator` on integers: a literal zero divisor fails, and `(a + b) + c`
reassociates to `a + (b + c)`. -/
def arith (F : Facts) (o : AOp) (l r : Term) : Option Term :=
  if (o = .div ∨ o = .mod) ∧ r = .int 0 then none
  else match l with
    | .op .add [a0, a1] =>
      if o = .add then (arith F .add a1 r).bind (arith F .add a0) else arithBase F o l r
    | _ => arithBase F o l r

def appendRest (l r : Term) : Term := if r = .nil then l else .op .append [l, r]

/-- `append`: distribute over `if`, walk list cells, drop a `nil` right
operand. -/
def append : Term → Term → Term
  | .ite c y n, r => cond c (append y r) (append n r)
  | .nil, r => r
  | .cons h t, r => .cons h (append t r)
  | .var a b, r => appendRest (.var a b) r
  | .int a, r => appendRest (.int a) r
  | .bool a, r => appendRest (.bool a) r
  | .str a, r => appendRest (.str a) r
  | .tup a, r => appendRest (.tup a) r
  | .ch a b, r => appendRest (.ch a b) r
  | .op a b, r => appendRest (.op a b) r
  | .and a b, r => appendRest (.and a b) r
  | .or a b, r => appendRest (.or a b) r
  | .filt a b, r => appendRest (.filt a b) r

/-- `list_fold`: `len` and `sum` over list cells, else a `len`/`sum` term. -/
def listFold (F : Facts) (isLen : Bool) : Term → Option Term
  | .nil => some (.int 0)
  | .cons h t => (listFold F isLen t).bind (arith F .add (if isLen then .int 1 else h))
  | .var a b => some (.op (if isLen then .len else .sum) [.var a b])
  | .int a => some (.op (if isLen then .len else .sum) [.int a])
  | .bool a => some (.op (if isLen then .len else .sum) [.bool a])
  | .str a => some (.op (if isLen then .len else .sum) [.str a])
  | .tup a => some (.op (if isLen then .len else .sum) [.tup a])
  | .ch a b => some (.op (if isLen then .len else .sum) [.ch a b])
  | .op a b => some (.op (if isLen then .len else .sum) [.op a b])
  | .and a b => some (.op (if isLen then .len else .sum) [.and a b])
  | .or a b => some (.op (if isLen then .len else .sum) [.or a b])
  | .filt a b => some (.op (if isLen then .len else .sum) [.filt a b])
  | .ite a b c => some (.op (if isLen then .len else .sum) [.ite a b c])

def litInts : Term → Option (List Int)
  | .nil => some []
  | .cons (.int n) t => (litInts t).map (n :: ·)
  | _ => none

/-- `sort_ints`: sort a literal list; a sorted term is already sorted. -/
def sortInts (l : Term) : Term :=
  match litInts l with
  | some ns => Term.ofList ((isort ns).map .int)
  | none => match l with
    | .op .sort [_] => l
    | _ => .op .sort [l]

/-- One cell of `filter`: keep, drop, or a conditional on the predicate. -/
def filterCons (F : Facts) (c h tail : Term) : Term :=
  match truth F c with
  | some true => .cons h tail
  | some false => tail
  | none => cond c (.cons h tail) tail

section
variable {pr : String → Val → Option Val}

theorem den_int : den pr ρ (.int n) = some v ↔ v = .int n := by simp [den, eq_comm]
theorem den_bool : den pr ρ (.bool n) = some v ↔ v = .bool n := by simp [den, eq_comm]
theorem den_str : den pr ρ (.str n) = some v ↔ v = .str n := by simp [den, eq_comm]
theorem den_nil : den pr ρ .nil = some v ↔ v = .nil := by simp [den, eq_comm]

theorem den_ch : den pr ρ (.ch g ts) = some v ↔ ∃ vs, denL pr ρ ts = some vs ∧ v = .ch g vs := by
  simp only [den]; cases denL pr ρ ts <;> simp [eq_comm]

open Classical in
theorem eqRaw_sound (hl : den pr ρ l = some a) (hr : den pr ρ r = some b) :
    den pr ρ (eqRaw l r) = some (.bool (decide (a = b))) := by
  unfold eqRaw
  split
  · rename_i he; subst he; rw [hl] at hr; simp at hr; subst hr; simp [den]
  · split
    · rw [den_int] at hl hr; subst hl hr; simp [den]
    · rw [den_bool] at hl hr; subst hl hr; simp [den]
    · rw [den_str] at hl hr; subst hl hr; simp [den]
    · rw [den_nil] at hl; obtain ⟨x, y, _, _, rfl⟩ := (den_cons pr).1 hr; subst hl; simp [den]
    · rw [den_nil] at hr; obtain ⟨x, y, _, _, rfl⟩ := (den_cons pr).1 hl; subst hr; simp [den]
    · rename_i g _ g' _ _
      split
      · exact den_eq pr hl hr
      · rename_i hg
        obtain ⟨xs, _, rfl⟩ := (den_ch).1 hl
        obtain ⟨ys, _, rfl⟩ := (den_ch).1 hr
        simp [den, hg]
    · exact den_eq pr hl hr

open Classical in
theorem eqOp_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some a) (hr : den pr ρ r = some b) :
    den pr ρ (eqOp F l r) = some (.bool (decide (a = b))) := by
  have he := eqRaw_sound hl hr
  unfold eqOp
  split
  · rename_i c hc; rw [truth_sound hF _ hc] at he; rw [← he]; rfl
  · exact he

open Classical in
theorem neOp_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some a) (hr : den pr ρ r = some b) :
    den pr ρ (neOp F l r) = some (.bool !(decide (a = b))) :=
  notT_sound hF (eqRaw_sound hl hr)

theorem andOp_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some (.bool bl))
    (hr : bl = true → ∃ br, den pr ρ r = some (.bool br)) :
    den pr ρ (andOp F l r) = den pr ρ (.and l r) := by
  have hL : ∀ {c}, truth F l = some c → bl = c := fun hc => by
    have := truth_sound hF l hc; rw [hl] at this; simpa using this
  have hand : den pr ρ (.and l r) = if bl then (match den pr ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none) else some (.bool false) := by
    rw [den_and, hl]; cases bl <;> rfl
  unfold andOp
  cases h1 : truth F l with
  | none =>
    cases h2 : truth F r with
    | none => rfl
    | some c =>
      have hc := truth_sound hF r h2
      cases c
      · rw [hand]; cases bl <;> simp [hc, den]
      · rw [hand]; cases bl <;> simp [hc, hl]
  | some c =>
    have hb := hL h1; subst hb
    cases bl
    · rw [hand]; simp [den]
    · cases h2 : truth F r with
      | none => obtain ⟨br, hbr⟩ := hr rfl; rw [hand]; simp [hbr]
      | some d =>
        have hd := truth_sound hF r h2
        cases d
        · rw [hand]; simp [hd, den]
        · rw [hand]; simp [hd]

theorem orOp_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some (.bool bl))
    (hr : bl = false → ∃ br, den pr ρ r = some (.bool br)) :
    den pr ρ (orOp F l r) = den pr ρ (.or l r) := by
  have hL : ∀ {c}, truth F l = some c → bl = c := fun hc => by
    have := truth_sound hF l hc; rw [hl] at this; simpa using this
  have hor : den pr ρ (.or l r) = if bl then some (.bool true) else (match den pr ρ r with
      | some (.bool b) => some (.bool b)
      | _ => none) := by
    rw [den_or, hl]; cases bl <;> rfl
  unfold orOp
  cases h1 : truth F l with
  | none =>
    cases h2 : truth F r with
    | none => rfl
    | some c =>
      have hc := truth_sound hF r h2
      cases c
      · rw [hor]; cases bl <;> simp [hc, hl]
      · rw [hor]; cases bl <;> simp [hc, den]
  | some c =>
    have hb := hL h1; subst hb
    cases bl
    · cases h2 : truth F r with
      | none => obtain ⟨br, hbr⟩ := hr rfl; rw [hor]; simp [hbr]
      | some d =>
        have hd := truth_sound hF r h2
        cases d
        · rw [hor]; simp [hd]
        · rw [hor]; simp [hd, den]
    · rw [hor]; simp [den]

theorem ltRaw_sound (ha : den pr ρ a = some (.int x)) (hb : den pr ρ b = some (.int y)) :
    den pr ρ (ltRaw a b) = some (.bool (decide (x < y))) := by
  unfold ltRaw
  split
  · rw [den_int] at ha hb; simp at ha hb; subst ha hb; simp [den]
  · split
    · rename_i he; subst he; rw [ha] at hb; simp at hb; subst hb; simp [den]
    · exact den_lt pr ha hb

theorem cmpOp_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some (.int x)) (hr : den pr ρ r = some (.int y)) :
    den pr ρ (cmpOp F k l r) = some (.bool (cmpSem k x y)) := by
  cases k
  · have h := ltRaw_sound hl hr
    simp only [cmpOp, cmpSem]
    split
    · rename_i v hv; rw [truth_sound hF _ hv] at h; rw [← h]; rfl
    · exact h
  · have h := ltRaw_sound hr hl
    simp only [cmpOp, cmpSem]
    split
    · rename_i v hv; rw [truth_sound hF _ hv] at h; rw [← h]; rfl
    · exact h
  · exact notT_sound hF (ltRaw_sound hr hl)
  · exact notT_sound hF (ltRaw_sound hl hr)

theorem den_aop (hl : den pr ρ l = some (.int x)) (hr : den pr ρ r = some (.int y))
    (hz : aSem o x y = some z) : den pr ρ (.op o.op [l, r]) = some (.int z) := by
  rw [den_op2, hl, hr]
  cases o <;> simp [AOp.op, opSem, aSem] at hz ⊢
  all_goals first | exact hz | (obtain ⟨h1, h2⟩ := hz; simp [h1, h2])

theorem aSem_div_some (o : AOp) (hy : y ≠ 0) : ∃ z, aSem o x y = some z := by
  cases o <;> simp [aSem, hy]

theorem arithBase_sound (hF : SatF pr ρ F) (hl : den pr ρ l = some (.int x))
    (hr : den pr ρ r = some (.int y)) (hz : ¬ ((o = .div ∨ o = .mod) ∧ r = .int 0))
    (h : arithBase F o l r = some t) : ∃ z, aSem o x y = some z ∧ den pr ρ t = some (.int z) := by
  unfold arithBase at h
  split at h
  · rename_i a b
    rw [den_int] at hl hr; simp at hl hr; subst hl hr
    rw [Option.map_eq_some_iff] at h
    obtain ⟨z, hz', rfl⟩ := h
    exact ⟨z, hz', by simp [den]⟩
  · -- the divisor of `/` and `%` is nonzero
    have hy : (o = .div ∨ o = .mod) → y ≠ 0 := by
      intro ho
      by_cases hlit : isIntLit r = false
      · have hf : truth F (.op .eq [r, .int 0]) = some false := by
          cases ht : truth F (.op .eq [r, .int 0]) with
          | none => simp [ho, hlit, ht] at h
          | some c =>
            cases c
            · rfl
            · simp [ho, hlit, ht] at h
        have := truth_sound hF _ hf
        rw [den_eq pr hr (by simp [den] : den pr ρ (.int 0) = some (.int 0))] at this
        simpa using this
      · cases r <;> simp [isIntLit] at hlit
        rename_i n
        rw [den_int] at hr; simp at hr; subst hr
        intro h0; subst h0; exact hz ⟨ho, rfl⟩
    split at h
    · simp at h
    split at h
    · rename_i hc; obtain ⟨ho, rfl⟩ := hc
      rw [den_int] at hr; simp at hr; subst hr
      simp at h; subst h
      rcases ho with rfl | rfl <;> exact ⟨_, rfl, by simpa using hl⟩
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      rw [den_int] at hl; simp at hl; subst hl
      simp at h; subst h
      exact ⟨_, rfl, by simpa using hr⟩
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      rw [hl] at hr; simp at hr; subst hr
      simp at h; subst h
      exact ⟨0, by simp [aSem], by simp [den]⟩
    split at h
    · rename_i hc; obtain ⟨rfl, hc⟩ := hc
      simp at h; subst h
      rcases hc with rfl | rfl
      · rw [den_int] at hl; simp at hl; subst hl; exact ⟨0, by simp [aSem], by simp [den]⟩
      · rw [den_int] at hr; simp at hr; subst hr; exact ⟨0, by simp [aSem], by simp [den]⟩
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      rw [den_int] at hr; simp at hr; subst hr
      simp at h; subst h
      exact ⟨x, by simp [aSem], hl⟩
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc
      rw [den_int] at hl; simp at hl; subst hl
      simp at h; subst h
      exact ⟨y, by simp [aSem], hr⟩
    · simp at h; subst h
      have : ∃ z, aSem o x y = some z := by
        cases o
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
        · exact aSem_div_some .div (hy (.inl rfl))
        · exact aSem_div_some .mod (hy (.inr rfl))
      obtain ⟨z, hz'⟩ := this
      exact ⟨z, hz', den_aop hl hr hz'⟩

theorem arith_sound (hF : SatF pr ρ F) : ∀ (l : Term) {r : Term} {o x y t},
    den pr ρ l = some (.int x) → den pr ρ r = some (.int y) → arith F o l r = some t →
    ∃ z, aSem o x y = some z ∧ den pr ρ t = some (.int z)
  | .op .add [a0, a1], r, o, x, y, t, hl, hr, h => by
      unfold arith at h
      split at h
      · simp at h
      · rename_i hz
        dsimp only at h
        split at h
        · rename_i ho; subst ho
          rw [Option.bind_eq_some_iff] at h
          obtain ⟨tail, ht, h⟩ := h
          rw [den_op2] at hl
          cases h0 : den pr ρ a0 <;> cases h1 : den pr ρ a1 <;> rw [h0, h1] at hl <;> simp at hl
          rename_i v0 v1
          cases v0 <;> cases v1 <;> simp [opSem] at hl
          rename_i n0 n1
          subst hl
          obtain ⟨z1, hz1, hd1⟩ := arith_sound hF a1 h1 hr ht
          simp [aSem] at hz1; subst hz1
          obtain ⟨z0, hz0, hd0⟩ := arith_sound hF a0 h0 hd1 h
          simp [aSem] at hz0; subst hz0
          exact ⟨_, rfl, by rw [hd0, Int.add_assoc]⟩
        · exact arithBase_sound hF hl hr hz h
  | .var _ _, _, _, _, _, _, hl, hr, h | .int _, _, _, _, _, _, hl, hr, h
  | .bool _, _, _, _, _, _, hl, hr, h | .str _, _, _, _, _, _, hl, hr, h
  | .tup _, _, _, _, _, _, hl, hr, h | .nil, _, _, _, _, _, hl, hr, h
  | .cons _ _, _, _, _, _, _, hl, hr, h | .ch _ _, _, _, _, _, _, hl, hr, h
  | .and _ _, _, _, _, _, _, hl, hr, h | .or _ _, _, _, _, _, _, hl, hr, h
  | .filt _ _, _, _, _, _, _, hl, hr, h | .ite _ _ _, _, _, _, _, _, hl, hr, h => by
      unfold arith at h
      split at h
      · simp at h
      · rename_i hz; exact arithBase_sound hF hl hr hz h
  | .op f ts, _, _, _, _, _, hl, hr, h => by
      unfold arith at h
      split at h
      · simp at h
      · rename_i hz
        split at h
        · rename_i a0 a1 heq
          injection heq with hf hts; subst hf hts
          split at h
          · rename_i ho; subst ho
            rw [Option.bind_eq_some_iff] at h
            obtain ⟨tail, ht, h⟩ := h
            rw [den_op2] at hl
            cases h0 : den pr ρ a0 <;> cases h1 : den pr ρ a1 <;> rw [h0, h1] at hl <;> simp at hl
            rename_i v0 v1
            cases v0 <;> cases v1 <;> simp [opSem] at hl
            subst hl
            obtain ⟨z1, hz1, hd1⟩ := arith_sound hF a1 h1 hr ht
            simp [aSem] at hz1; subst hz1
            obtain ⟨z0, hz0, hd0⟩ := arith_sound hF a0 h0 hd1 h
            simp [aSem] at hz0; subst hz0
            exact ⟨_, rfl, by rw [hd0, Int.add_assoc]⟩
          · exact arithBase_sound hF hl hr hz h
        · exact arithBase_sound hF hl hr hz h

theorem den_ofList_int : ∀ (ns : List Int), den pr ρ (Term.ofList (ns.map .int)) = some (Val.ofList (ns.map .int))
  | [] => rfl
  | n :: ns => by
      simp only [List.map_cons, Term.ofList, Val.ofList]
      rw [(den_cons pr).2 ⟨_, _, rfl, den_ofList_int ns, rfl⟩]

theorem appendRest_sound (hl : den pr ρ l = some a) (ha : a.toList = some xs)
    (hr : den pr ρ r = some b) (hb : b.toList = some ys) :
    den pr ρ (appendRest l r) = some (Val.ofList (xs ++ ys)) := by
  unfold appendRest
  split
  · rename_i he; subst he; rw [den_nil] at hr; subst hr; simp [Val.toList] at hb; subst hb
    rw [List.append_nil, Val.ofList_toList ha]; exact hl
  · rw [den_op2, hl, hr]; simp [opSem, ha, hb]

theorem append_sound : ∀ (l : Term) {r a b xs ys}, den pr ρ l = some a → a.toList = some xs →
    den pr ρ r = some b → b.toList = some ys →
    den pr ρ (append l r) = some (Val.ofList (xs ++ ys))
  | .ite c y n, r, a, b, xs, ys, hl, ha, hr, hb => by
      simp only [append]
      rcases den_ite_some pr hl with ⟨hc, hy⟩ | ⟨hc, hn⟩
      · rw [cond_sound hc]; exact append_sound y hy ha hr hb
      · rw [cond_sound hc]; exact append_sound n hn ha hr hb
  | .nil, r, a, b, xs, ys, hl, ha, hr, hb => by
      rw [den_nil] at hl; subst hl; simp [Val.toList] at ha; subst ha
      simp only [append, List.nil_append]; rw [Val.ofList_toList hb]; exact hr
  | .cons h t, r, a, b, xs, ys, hl, ha, hr, hb => by
      obtain ⟨u, w, hu, hw, rfl⟩ := (den_cons pr).1 hl
      simp only [Val.toList, Option.map_eq_some_iff] at ha
      obtain ⟨zs, hz, rfl⟩ := ha
      simp only [append]
      rw [(den_cons pr).2 ⟨_, _, hu, append_sound t hw hz hr hb, rfl⟩]
      rfl
  | .var _ _, _, _, _, _, _, hl, ha, hr, hb | .int _, _, _, _, _, _, hl, ha, hr, hb
  | .bool _, _, _, _, _, _, hl, ha, hr, hb | .str _, _, _, _, _, _, hl, ha, hr, hb
  | .tup _, _, _, _, _, _, hl, ha, hr, hb | .ch _ _, _, _, _, _, _, hl, ha, hr, hb
  | .op _ _, _, _, _, _, _, hl, ha, hr, hb | .and _ _, _, _, _, _, _, hl, ha, hr, hb
  | .or _ _, _, _, _, _, _, hl, ha, hr, hb | .filt _ _, _, _, _, _, _, hl, ha, hr, hb => by
      simp only [append]; exact appendRest_sound hl ha hr hb

theorem listFold_op (hv : den pr ρ v = some a) (ha : a.toList = some xs)
    (hs : isLen = false → intsOf xs = some ns) :
    den pr ρ (.op (if isLen then .len else .sum) [v]) =
      some (.int (if isLen then (xs.length : Int) else ns.sum)) := by
  rw [den_op1, hv]
  cases isLen
  · simp [opSem, ha, hs rfl]
  · simp [opSem, ha]

theorem listFold_sound (hF : SatF pr ρ F) : ∀ (v : Term) {a xs ns t},
    den pr ρ v = some a → a.toList = some xs → (isLen = false → intsOf xs = some ns) →
    listFold F isLen v = some t →
    den pr ρ t = some (.int (if isLen then (xs.length : Int) else ns.sum))
  | .nil, a, xs, ns, t, hv, ha, hs, h => by
      rw [den_nil] at hv; subst hv; simp [Val.toList] at ha; subst ha
      simp [listFold] at h; subst h
      cases isLen
      · have := hs rfl; simp [intsOf] at this; subst this; simp [den]
      · simp [den]
  | .cons hd tl, a, xs, ns, t, hv, ha, hs, h => by
      obtain ⟨u, w, hu, hw, rfl⟩ := (den_cons pr).1 hv
      simp only [Val.toList, Option.map_eq_some_iff] at ha
      obtain ⟨zs, hz, rfl⟩ := ha
      simp only [listFold, Option.bind_eq_some_iff] at h
      obtain ⟨s, hs', h⟩ := h
      cases isLen
      · have hns := hs rfl
        simp only [intsOf] at hns
        cases hu' : Val.asInt u <;> cases hzs : intsOf zs <;> rw [hu', hzs] at hns <;> simp at hns
        rename_i n ms
        subst hns
        cases u <;> simp [Val.asInt] at hu'
        subst hu'
        have hsd := listFold_sound hF tl hw hz (ns := ms) (fun _ => hzs) hs'
        simp at hsd
        obtain ⟨z, hz', hd⟩ := arith_sound hF hd hu hsd h
        simp [aSem] at hz'; subst hz'
        simpa using hd
      · have hsd := listFold_sound hF tl hw hz (ns := []) (fun h => by cases h) hs'
        simp at hsd
        replace h : arith F .add (.int 1) s = some t := by simpa using h
        obtain ⟨z, hz', hd⟩ := arith_sound hF (.int 1) (x := 1) (by simp [den]) hsd h
        simp [aSem] at hz'; subst hz'
        rw [hd]; simp; omega
  | .var _ _, a, xs, ns, t, hv, ha, hs, h | .int _, a, xs, ns, t, hv, ha, hs, h
  | .bool _, a, xs, ns, t, hv, ha, hs, h | .str _, a, xs, ns, t, hv, ha, hs, h
  | .tup _, a, xs, ns, t, hv, ha, hs, h | .ch _ _, a, xs, ns, t, hv, ha, hs, h
  | .op _ _, a, xs, ns, t, hv, ha, hs, h | .and _ _, a, xs, ns, t, hv, ha, hs, h
  | .or _ _, a, xs, ns, t, hv, ha, hs, h | .filt _ _, a, xs, ns, t, hv, ha, hs, h
  | .ite _ _ _, a, xs, ns, t, hv, ha, hs, h => by
      simp [listFold] at h; subst h; exact listFold_op hv ha hs

theorem litInts_sound : ∀ {l : Term} {ns}, litInts l = some ns → den pr ρ l = some (Val.ofList (ns.map .int))
  | .nil, ns, h => by simp [litInts] at h; subst h; rfl
  | .cons (.int n) t, ns, h => by
      simp only [litInts, Option.map_eq_some_iff] at h
      obtain ⟨ms, hm, rfl⟩ := h
      rw [(den_cons pr).2 ⟨_, _, rfl, litInts_sound hm, rfl⟩]; rfl
  | .cons (.var _ _) _, _, h | .cons (.bool _) _, _, h | .cons (.str _) _, _, h
  | .cons (.tup _) _, _, h | .cons .nil _, _, h | .cons (.cons _ _) _, _, h
  | .cons (.ch _ _) _, _, h | .cons (.op _ _) _, _, h | .cons (.and _ _) _, _, h
  | .cons (.or _ _) _, _, h | .cons (.filt _ _) _, _, h | .cons (.ite _ _ _) _, _, h
  | .var _ _, _, h | .int _, _, h | .bool _, _, h | .str _, _, h | .tup _, _, h
  | .ch _ _, _, h | .op _ _, _, h | .and _ _, _, h | .or _ _, _, h | .filt _ _, _, h
  | .ite _ _ _, _, h => by simp [litInts] at h

theorem toList_ofList_map (ns : List Int) : (Val.ofList (ns.map .int)).toList = some (ns.map .int) :=
  Val.toList_ofList _

theorem sortInts_sound (hl : den pr ρ l = some a) (ha : a.toList = some xs) (hn : intsOf xs = some ns) :
    den pr ρ (sortInts l) = some (Val.ofList ((isort ns).map .int)) := by
  unfold sortInts
  split
  · rename_i ms hm
    rw [litInts_sound hm] at hl; simp at hl; subst hl
    rw [Val.toList_ofList] at ha; simp at ha; subst ha
    rw [intsOf_map] at hn; simp at hn; subst hn
    exact den_ofList_int _
  · split
    · rename_i m _
      rw [hl]
      rw [den_op1] at hl
      cases hm : den pr ρ m <;> rw [hm] at hl <;> simp at hl
      rename_i c
      simp only [opSem, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hl
      obtain ⟨ms, ⟨ys, _, hms⟩, rfl⟩ := hl
      rw [Val.toList_ofList] at ha; simp at ha; subst ha
      rw [intsOf_map] at hn; simp at hn; subst hn
      rw [isort_isort]
    · rw [den_op1, hl]; simp [opSem, ha, hn]

theorem filterCons_sound (hF : SatF pr ρ F) (hc : den pr ρ c = some (.bool b))
    (hh : den pr ρ h = some v) (ht : den pr ρ tail = some (Val.ofList ys)) :
    den pr ρ (filterCons F c h tail) = some (Val.ofList (if b then v :: ys else ys)) := by
  have hcons : den pr ρ (.cons h tail) = some (Val.ofList (v :: ys)) :=
    (den_cons pr).2 ⟨_, _, hh, ht, rfl⟩
  unfold filterCons
  split
  · rename_i hb; rw [truth_sound hF c hb] at hc; simp at hc; subst hc; simpa using hcons
  · rename_i hb; rw [truth_sound hF c hb] at hc; simp at hc; subst hc; simpa using ht
  · rw [cond_sound hc]; cases b <;> simp [hcons, ht]

end

end KernelRules

namespace KernelRules

/-! ## Closing goals: `equal` and `proves`

`equal` (`proofs.pleb`: `equal_terms`, `equal_seq`) decides that two terms
have one value: syntactic equality, a fact `a == b`, a search through the
equations in both directions, splitting an `if`, agreeing truth values,
congruence, and commutativity of integer `+` and `*`. `proves`
(`proves_term`, `branch_split`) decides that a goal is true: its truth value,
`equal` on an `==`, both sides of `&&`, both branches of an `if`.

The kernel bounds the work by depth and fuel; the model bounds it by a fuel
argument that every call spends. -/

def neighbors (E : Eqns) (cur : Term) : List Term :=
  E.foldr (fun p acc => (if cur = p.1 then [p.2] else []) ++ (if cur = p.2 then [p.1] else []) ++ acc) []

def reach (E : Eqns) (b : Term) : Nat → List Term → List Term → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | n + 1, cur :: stack, seen =>
    if cur = b then true
    else if cur ∈ seen then reach E b n stack seen
    else reach E b n (neighbors E cur ++ stack) (cur :: seen)

def comm : Op → Bool
  | .add => true
  | .mul => true
  | _ => false

mutual
def equal (E : Eqns) : Nat → Facts → Term → Term → Bool
  | 0, _, _, _ => false
  | n + 1, F, a, b =>
    if a = b then true else
    match truth F (.op .eq [a, b]) with
    | some v => v
    | none =>
      if F.any (fun p => p.2 && p.1 == .op .eq [b, a]) then true else
      if reach E b (n + 1) [a] [] then true else
      match a, b with
      | .ite c y m, _ =>
        (truth F c == some false || equal E n (withFact F c true) y b) &&
        (truth F c == some true || equal E n (withFact F c false) m b)
      | _, .ite _ _ _ => equal E n F b a
      | _, _ => match truth F a, truth F b with
        | some x, some y => x == y
        | _, _ => equalStruct E n F a b
def equalStruct (E : Eqns) : Nat → Facts → Term → Term → Bool
  | 0, _, _, _ => false
  | n + 1, F, a, b => match a, b with
    | .tup as, .tup bs => equalL E n F as bs
    | .ch g as, .ch h bs => g == h && equalL E n F as bs
    | .cons x y, .cons z w => equal E n F x z && equal E n F y w
    | .op f as, .op g bs => f == g && (equalL E n F as bs ||
        (comm f && match as, bs with
          | [a0, a1], [b0, b1] => equal E n F a0 b1 && equal E n F a1 b0
          | _, _ => false))
    | .and x y, .and z w => equal E n F x z && equal E n F y w
    | .or x y, .or z w => equal E n F x z && equal E n F y w
    | .filt f x, .filt g y => f == g && equal E n F x y
    | _, _ => false
def equalL (E : Eqns) : Nat → Facts → List Term → List Term → Bool
  | 0, _, _, _ => false
  | n + 1, F, as, bs => match as, bs with
    | [], [] => true
    | a :: as, b :: bs => equal E n F a b && equalL E n F as bs
    | _, _ => false
end

def proves (E : Eqns) : Nat → Facts → Term → Bool
  | 0, _, _ => false
  | n + 1, F, g =>
    match truth F g with
    | some v => v
    | none => match g with
      | .op .eq [a, b] => equal E n F a b
      | .and l r => proves E n F l && proves E n F r
      | .ite c y m =>
        (truth F c == some false || proves E n (withFact F c true) y) &&
        (truth F c == some true || proves E n (withFact F c false) m)
      | _ => false

section
variable {pr : String → Val → Option Val}

theorem SatE.eq (hE : SatE pr ρ E) (hp : p ∈ E) : den pr ρ p.1 = den pr ρ p.2 := by
  obtain ⟨v, h1, h2⟩ := hE p hp; rw [h1, h2]

theorem neighbors_sound (hE : SatE pr ρ E) : ∀ {E' : Eqns}, (∀ p ∈ E', p ∈ E) →
    t ∈ neighbors E' cur → den pr ρ t = den pr ρ cur
  | [], _, h => by simp [neighbors] at h
  | p :: ps, hsub, h => by
      simp only [neighbors, List.foldr_cons, List.mem_append] at h
      have hp := hE.eq (hsub p (by simp))
      rcases h with (h | h) | h
      · split at h
        · rename_i hc; simp at h; subst h; subst hc; exact hp.symm
        · simp at h
      · split at h
        · rename_i hc; simp at h; subst h; subst hc; exact hp
        · simp at h
      · exact neighbors_sound hE (fun q hq => hsub q (by simp [hq])) h

theorem reach_sound (hE : SatE pr ρ E) : ∀ (n : Nat) (stack seen : List Term),
    (∀ t ∈ stack, den pr ρ t = den pr ρ a) → reach E b n stack seen = true →
    den pr ρ b = den pr ρ a
  | 0, _, _, _, h => by simp [reach] at h
  | _ + 1, [], _, _, h => by simp [reach] at h
  | n + 1, cur :: stack, seen, hs, h => by
      simp only [reach] at h
      split at h
      · rename_i hc; subst hc; exact hs cur (by simp)
      · split at h
        · exact reach_sound hE n stack seen (fun t ht => hs t (by simp [ht])) h
        · refine reach_sound hE n _ _ ?_ h
          intro t ht
          rcases List.mem_append.1 ht with ht | ht
          · rw [neighbors_sound hE (fun q hq => hq) ht]; exact hs cur (by simp)
          · exact hs t (by simp [ht])

theorem opSem_add_inv : opSem .add [p, q] = some v → ∃ x y, p = .int x ∧ q = .int y ∧ v = .int (x + y) := by
  cases p <;> cases q <;> simp [opSem, eq_comm]

theorem opSem_mul_inv : opSem .mul [p, q] = some v → ∃ x y, p = .int x ∧ q = .int y ∧ v = .int (x * y) := by
  cases p <;> cases q <;> simp [opSem, eq_comm]

theorem den_op_some (h : den pr ρ (.op f ts) = some v) : ∃ vs, denL pr ρ ts = some vs ∧ opSem f vs = some v := by
  simp only [den, Option.bind_eq_some_iff] at h; exact h

theorem den_tup_some (h : den pr ρ (.tup ts) = some v) : ∃ vs, denL pr ρ ts = some vs ∧ v = .tup vs := by
  simp only [den] at h
  cases hd : denL pr ρ ts <;> rw [hd] at h <;> simp at h
  exact ⟨_, rfl, h.symm⟩

theorem den_filt_some (h : den pr ρ (.filt f t) = some v) : ∃ a, den pr ρ t = some a ∧
    (match a.toList with
      | some xs => (filterSem (pr f) xs).map Val.ofList
      | none => none) = some v := by
  simp only [den] at h
  cases hd : den pr ρ t <;> rw [hd] at h <;> simp at h
  exact ⟨_, rfl, h⟩

mutual
theorem equal_sound : ∀ (n : Nat) (F : Facts) (a b : Term) {va vb : Val},
    SatF pr ρ F → SatE pr ρ E → equal E n F a b = true →
    den pr ρ a = some va → den pr ρ b = some vb → va = vb
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [equal] at h
  | n + 1, F, a, b, va, vb, hF, hE, h, ha, hb => by
      simp only [equal] at h
      split at h
      · rename_i he; subst he; rw [ha] at hb; simpa using hb
      split at h
      · rename_i v hv
        subst h
        open Classical in
        have := truth_sound hF _ hv
        rw [den_eq pr ha hb] at this
        simpa using this
      split at h
      · rename_i hany
        rw [List.any_eq_true] at hany
        obtain ⟨p, hp, hpe⟩ := hany
        simp only [Bool.and_eq_true, beq_iff_eq] at hpe
        have hd := hF p hp
        rw [hpe.2, hpe.1] at hd
        open Classical in
        rw [den_eq pr hb ha] at hd
        simp at hd; exact hd.symm
      split at h
      · rename_i hr
        have := reach_sound hE (n + 1) [a] [] (fun t ht => by simp at ht; rw [ht]) hr
        rw [ha, hb] at this; simpa using this.symm
      split at h
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        rcases den_ite_some pr ha with ⟨hc, hy⟩ | ⟨hc, hm⟩
        · rcases h.1 with h1 | h1
          · rw [truth_sound hF _ h1] at hc; simp at hc
          · exact equal_sound n _ _ b (withFact_sound hF hc) hE h1 hy hb
        · rcases h.2 with h2 | h2
          · rw [truth_sound hF _ h2] at hc; simp at hc
          · exact equal_sound n _ _ b (withFact_sound hF hc) hE h2 hm hb
      · exact (equal_sound n F _ a hF hE h hb ha).symm
      · cases hx : truth F a <;> cases hy : truth F b <;> simp only [hx, hy] at h
        all_goals first
          | exact equalStruct_sound n F a b hF hE h ha hb
          | (have h1 := truth_sound hF a hx
             have h2 := truth_sound hF b hy
             rw [ha] at h1; rw [hb] at h2
             simp at h1 h2; subst h1 h2
             simp at h; rw [h])
theorem equalStruct_sound : ∀ (n : Nat) (F : Facts) (a b : Term) {va vb : Val},
    SatF pr ρ F → SatE pr ρ E → equalStruct E n F a b = true →
    den pr ρ a = some va → den pr ρ b = some vb → va = vb
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [equalStruct] at h
  | n + 1, F, a, b, va, vb, hF, hE, h, ha, hb => by
      simp only [equalStruct] at h
      split at h
      · obtain ⟨xs, hxs, rfl⟩ := den_tup_some ha
        obtain ⟨ys, hys, rfl⟩ := den_tup_some hb
        rw [equalL_sound n F _ _ hF hE h hxs hys]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hg, h⟩ := h; subst hg
        obtain ⟨xs, hxs, rfl⟩ := (den_ch).1 ha
        obtain ⟨ys, hys, rfl⟩ := (den_ch).1 hb
        rw [equalL_sound n F _ _ hF hE h hxs hys]
      · simp only [Bool.and_eq_true] at h
        obtain ⟨p, q, hp, hq, rfl⟩ := (den_cons pr).1 ha
        obtain ⟨r, s, hr, hs, rfl⟩ := (den_cons pr).1 hb
        rw [equal_sound n F _ _ hF hE h.1 hp hr, equal_sound n F _ _ hF hE h.2 hq hs]
      · rename_i f _ _ _
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        obtain ⟨hf, h⟩ := h; subst hf
        obtain ⟨xs, hxs, hx⟩ := den_op_some ha
        obtain ⟨ys, hys, hy⟩ := den_op_some hb
        rcases h with h | ⟨hc, h⟩
        · rw [equalL_sound n F _ _ hF hE h hxs hys] at hx
          rw [hx] at hy; simpa using hy
        · split at h
          · simp only [Bool.and_eq_true] at h
            obtain ⟨p, q, hp, hq, rfl⟩ := (denL_cons pr).1 hxs
            obtain ⟨q', e, hq', he, rfl⟩ := (denL_cons pr).1 hq
            simp [denL] at he; subst he
            obtain ⟨r, s, hr, hs, rfl⟩ := (denL_cons pr).1 hys
            obtain ⟨s', e', hs', he', rfl⟩ := (denL_cons pr).1 hs
            simp [denL] at he'; subst he'
            have e1 := equal_sound n F _ _ hF hE h.1 hp hs'
            have e2 := equal_sound n F _ _ hF hE h.2 hq' hr
            subst e1 e2
            cases f <;> simp [comm] at hc
            · obtain ⟨x0, x1, rfl, rfl, rfl⟩ := opSem_add_inv hx
              obtain ⟨y0, y1, hy0, hy1, rfl⟩ := opSem_add_inv hy
              simp at hy0 hy1; subst hy0 hy1; rw [Int.add_comm]
            · obtain ⟨x0, x1, rfl, rfl, rfl⟩ := opSem_mul_inv hx
              obtain ⟨y0, y1, hy0, hy1, rfl⟩ := opSem_mul_inv hy
              simp at hy0 hy1; subst hy0 hy1; rw [Int.mul_comm]
          · simp at h
      · simp only [Bool.and_eq_true] at h
        rcases den_and_some pr ha with ⟨hx, rfl⟩ | ⟨bx, hx, hy, rfl⟩ <;>
          rcases den_and_some pr hb with ⟨hz, rfl⟩ | ⟨bz, hz, hw, rfl⟩
        · rfl
        · have := equal_sound n F _ _ hF hE h.1 hx hz; simp at this
        · have := equal_sound n F _ _ hF hE h.1 hx hz; simp at this
        · rw [equal_sound n F _ _ hF hE h.2 hy hw]
      · simp only [Bool.and_eq_true] at h
        rcases den_or_some pr ha with ⟨hx, rfl⟩ | ⟨bx, hx, hy, rfl⟩ <;>
          rcases den_or_some pr hb with ⟨hz, rfl⟩ | ⟨bz, hz, hw, rfl⟩
        · rfl
        · have := equal_sound n F _ _ hF hE h.1 hx hz; simp at this
        · have := equal_sound n F _ _ hF hE h.1 hx hz; simp at this
        · rw [equal_sound n F _ _ hF hE h.2 hy hw]
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hf, h⟩ := h; subst hf
        obtain ⟨p, hp, hpv⟩ := den_filt_some ha
        obtain ⟨q, hq, hqv⟩ := den_filt_some hb
        have := equal_sound n F _ _ hF hE h hp hq
        subst this
        rw [hpv] at hqv; simpa using hqv
      · simp at h
theorem equalL_sound : ∀ (n : Nat) (F : Facts) (as bs : List Term) {vas vbs : List Val},
    SatF pr ρ F → SatE pr ρ E → equalL E n F as bs = true →
    denL pr ρ as = some vas → denL pr ρ bs = some vbs → vas = vbs
  | 0, _, _, _, _, _, _, _, h, _, _ => by simp [equalL] at h
  | n + 1, F, as, bs, vas, vbs, hF, hE, h, ha, hb => by
      simp only [equalL] at h
      split at h
      · simp [denL] at ha hb; rw [ha, hb]
      · simp only [Bool.and_eq_true] at h
        obtain ⟨x, xs, hx, hxs, rfl⟩ := (denL_cons pr).1 ha
        obtain ⟨y, ys, hy, hys, rfl⟩ := (denL_cons pr).1 hb
        rw [equal_sound n F _ _ hF hE h.1 hx hy, equalL_sound n F _ _ hF hE h.2 hxs hys]
      · simp at h
end

theorem proves_sound (hE : SatE pr ρ E) : ∀ (n : Nat) (F : Facts) (g : Term) {v : Val},
    SatF pr ρ F → proves E n F g = true → den pr ρ g = some v → v = .bool true
  | 0, _, _, _, _, h, _ => by simp [proves] at h
  | n + 1, F, g, v, hF, h, hg => by
      simp only [proves] at h
      split at h
      · rename_i b hb
        rw [truth_sound hF g hb, h] at hg; simpa using hg.symm
      · split at h
        · obtain ⟨x, y, hx, hy, rfl⟩ := den_eq_some pr hg
          rw [equal_sound n F _ _ hF hE h hx hy]; simp
        · simp only [Bool.and_eq_true] at h
          rcases den_and_some pr hg with ⟨hl, rfl⟩ | ⟨b, hl, hr, rfl⟩
          · have := proves_sound hE n F _ hF h.1 hl; simp at this
          · exact proves_sound hE n F _ hF h.2 hr
        · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          rcases den_ite_some pr hg with ⟨hc, hy⟩ | ⟨hc, hm⟩
          · rcases h.1 with h1 | h1
            · rw [truth_sound hF _ h1] at hc; simp at hc
            · exact proves_sound hE n _ _ (withFact_sound hF hc) h1 hy
          · rcases h.2 with h2 | h2
            · rw [truth_sound hF _ h2] at hc; simp at hc
            · exact proves_sound hE n _ _ (withFact_sound hF hc) h2 hm
        · simp at h

end

end KernelRules

namespace KernelRules

/-! ## The source fragment and its evaluation

The loop-free fragment the kernel accepts (`expr`, `call_start`,
`flow_loop`): names, literals, tuples, list literals, `-` and `!`, `&&` and
`||` (which evaluate the right operand only when needed), binary operators,
`if`, choice constructors, tuple fields, `case`, calls of definitions, and
`filter`, `sorted_ints`, `sum`, `len` and `clone` on lists. A definition's
body is statements: `return`, bindings, assignments to a name, and `if`.
A function with a loop is outside the fragment (E209), and Pleb has no
recursion, so evaluation needs no fuel. -/

inductive BOp where
  | eq | ne | lt | gt | le | ge | add | sub | mul | div | mod

inductive Ex where
  | name (x : String)
  | int (n : Int)
  | bool (b : Bool)
  | str (s : String)
  | tup (es : List Ex)
  | list (es : List Ex)
  | neg (e : Ex)
  | not (e : Ex)
  | and (l r : Ex)
  | or (l r : Ex)
  | bin (o : BOp) (l r : Ex)
  | ite (c y n : Ex)
  | ctor (ty tag : String) (es : List Ex)
  | proj (e : Ex) (i : Nat)
  | case (e : Ex) (arms : List (String × List String × Ex))
  | call (f : String) (es : List Ex)
  | filter (e : Ex) (f : String)
  | sorted (e : Ex)
  | sum (e : Ex)
  | len (e : Ex)
  | clone (e : Ex)

inductive St where
  | ret (es : List Ex)
  | bind (xs : List String) (e : Ex)
  | assign (x : String) (e : Ex)
  | ite (c : Ex) (y n : List St)

structure Fn where
  params : List String
  body : List St

structure Prog where
  decls : Decls
  fns : String → Option Fn
  consts : String → Option Ex

open Classical in
noncomputable def binSem : BOp → Val → Val → Option Val
  | .eq, a, b => some (.bool (decide (a = b)))
  | .ne, a, b => some (.bool !(decide (a = b)))
  | .lt, .int a, .int b => some (.bool (cmpSem .lt a b))
  | .gt, .int a, .int b => some (.bool (cmpSem .gt a b))
  | .le, .int a, .int b => some (.bool (cmpSem .le a b))
  | .ge, .int a, .int b => some (.bool (cmpSem .ge a b))
  | .add, .int a, .int b => some (.int (a + b))
  | .add, a, b => match a.toList, b.toList with
    | some xs, some ys => some (Val.ofList (xs ++ ys))
    | _, _ => none
  | .sub, .int a, .int b => (aSem .sub a b).map .int
  | .mul, .int a, .int b => (aSem .mul a b).map .int
  | .div, .int a, .int b => (aSem .div a b).map .int
  | .mod, .int a, .int b => (aSem .mod a b).map .int
  | _, _, _ => none

abbrev Env := String → Option Val

def Env.upd (e : Env) (x : String) (v : Val) : Env := fun y => if y = x then some v else e y

def Env.updAll (e : Env) : List String → List Val → Env
  | x :: xs, v :: vs => (e.upd x v).updAll xs vs
  | _, _ => e

def nullEnv : Env := fun _ => none

/-- A body's scopes, innermost first: a name is found in the innermost
scope that binds it. -/
def lookupS : List Env → Env
  | [], _ => none
  | s :: ss, x => match s x with
    | some v => some v
    | none => lookupS ss x

/-- Assignment updates the innermost scope that binds the name. -/
def assignS : List Env → String → Val → Option (List Env)
  | [], _, _ => none
  | s :: ss, x, v => if (s x).isSome then some (s.upd x v :: ss) else (assignS ss x v).map (s :: ·)

/-- A binding of one name takes the value; of several, a tuple's items. -/
def splitV (xs : List String) (w : Val) : Option (List Val) :=
  if xs.length = 1 then some [w] else match w with
    | .tup ws => if ws.length = xs.length then some ws else none
    | _ => none

/-- The constructor a `case` subject selects: a choice's tag, or `true` and
`false` for a boolean. -/
def armOf : Val → Option (String × List Val)
  | .ch g vs => some (g, vs)
  | .bool b => some (if b then "true" else "false", [])
  | _ => none

/-- The first arm for a constructor. -/
def findArm : List (String × List String × Ex) → String → Option (List String × Ex)
  | [], _ => none
  | (g, xs, e) :: arms, tag => if g = tag then some (xs, e) else findArm arms tag

def lookupCtor (D : Decls) (T g : String) : Option (List Ty) := (D T).bind (fun cs => lookupV cs g)

mutual
inductive Ev (P : Prog) : Env → Ex → Val → Prop
  | name_env : env x = some v → Ev P env (.name x) v
  | name_const : env x = none → P.consts x = some e → Ev P nullEnv e v → Ev P env (.name x) v
  | int : Ev P env (.int n) (.int n)
  | bool : Ev P env (.bool b) (.bool b)
  | str : Ev P env (.str s) (.str s)
  | tup : EvL P env es vs → Ev P env (.tup es) (.tup vs)
  | list : EvL P env es vs → Ev P env (.list es) (Val.ofList vs)
  | neg : Ev P env e (.int n) → Ev P env (.neg e) (.int (-n))
  | not : Ev P env e (.bool b) → Ev P env (.not e) (.bool !b)
  | and_f : Ev P env l (.bool false) → Ev P env (.and l r) (.bool false)
  | and_t : Ev P env l (.bool true) → Ev P env r (.bool b) → Ev P env (.and l r) (.bool b)
  | or_t : Ev P env l (.bool true) → Ev P env (.or l r) (.bool true)
  | or_f : Ev P env l (.bool false) → Ev P env r (.bool b) → Ev P env (.or l r) (.bool b)
  | bin : Ev P env l a → Ev P env r b → binSem o a b = some v → Ev P env (.bin o l r) v
  | ite_t : Ev P env c (.bool true) → Ev P env y v → Ev P env (.ite c y n) v
  | ite_f : Ev P env c (.bool false) → Ev P env n v → Ev P env (.ite c y n) v
  | ctor : lookupCtor P.decls T g = some fs → EvL P env es vs → Ev P env (.ctor T g es) (.ch g vs)
  | proj : Ev P env e (.tup vs) → vs[i]? = some v → Ev P env (.proj e i) v
  | case : Ev P env e w → armOf w = some (g, vs) → findArm arms g = some (xs, body) →
      Ev P (env.updAll xs vs) body v → Ev P env (.case e arms) v
  | call : P.fns f = some fn → EvL P env es vs → fn.params.length = vs.length →
      Run P [fn.body] [nullEnv.updAll fn.params vs] v → Ev P env (.call f es) v
  | filter : Ev P env e a → a.toList = some xs → FEv P f xs ys →
      Ev P env (.filter e f) (Val.ofList ys)
  | sorted : Ev P env e a → a.toList = some xs → intsOf xs = some ns →
      Ev P env (.sorted e) (Val.ofList ((isort ns).map .int))
  | sum : Ev P env e a → a.toList = some xs → intsOf xs = some ns → Ev P env (.sum e) (.int ns.sum)
  | len : Ev P env e a → a.toList = some xs → Ev P env (.len e) (.int xs.length)
  | clone : Ev P env e v → Ev P env (.clone e) v
inductive EvL (P : Prog) : Env → List Ex → List Val → Prop
  | nil : EvL P env [] []
  | cons : Ev P env e v → EvL P env es vs → EvL P env (e :: es) (v :: vs)
/-- A body runs as a stack of blocks (innermost first), each with its scope,
as `flow_loop` walks it. -/
inductive Run (P : Prog) : List (List St) → List Env → Val → Prop
  | pop : Run P bs ss v → Run P ([] :: bs) (s :: ss) v
  | ret1 : Ev P (lookupS ss) e v → Run P ((.ret [e] :: rest) :: bs) ss v
  | retN : es.length ≠ 1 → EvL P (lookupS ss) es vs → Run P ((.ret es :: rest) :: bs) ss (.tup vs)
  | bind : Ev P (lookupS (s :: ss)) e w → splitV xs w = some ws →
      Run P (rest :: bs) (s.updAll xs ws :: ss) v → Run P ((.bind xs e :: rest) :: bs) (s :: ss) v
  | assign : Ev P (lookupS ss) e w → assignS ss x w = some ss' → Run P (rest :: bs) ss' v →
      Run P ((.assign x e :: rest) :: bs) ss v
  | ite_t : Ev P (lookupS ss) c (.bool true) → Run P (y :: rest :: bs) (nullEnv :: ss) v →
      Run P ((.ite c y n :: rest) :: bs) ss v
  | ite_f : Ev P (lookupS ss) c (.bool false) → Run P (n :: rest :: bs) (nullEnv :: ss) v →
      Run P ((.ite c y n :: rest) :: bs) ss v
/-- `filter` keeps the items for which the named predicate returns `true`. -/
inductive FEv (P : Prog) : String → List Val → List Val → Prop
  | nil : FEv P f [] []
  | keep : P.fns f = some fn → fn.params = [p] → Run P [fn.body] [nullEnv.upd p h] (.bool true) →
      FEv P f t ys → FEv P f (h :: t) (h :: ys)
  | drop : P.fns f = some fn → fn.params = [p] → Run P [fn.body] [nullEnv.upd p h] (.bool false) →
      FEv P f t ys → FEv P f (h :: t) ys
end

/-! ### Evaluation is deterministic -/

mutual
theorem Ev.det : Ev P env e v → Ev P env e w → v = w
  | .name_env h1, h => by
      cases h with
      | name_env h2 => rw [h1] at h2; simpa using h2
      | name_const h2 _ _ => rw [h1] at h2; simp at h2
  | .name_const h1 hc he, h => by
      cases h with
      | name_env h2 => rw [h1] at h2; simp at h2
      | name_const _ hc' he' => rw [hc] at hc'; simp at hc'; subst hc'; exact Ev.det he he'
  | .int, h => by cases h; rfl
  | .bool, h => by cases h; rfl
  | .str, h => by cases h; rfl
  | .tup h1, h => by cases h with | tup h2 => rw [EvL.det h1 h2]
  | .list h1, h => by cases h with | list h2 => rw [EvL.det h1 h2]
  | .neg h1, h => by cases h with | neg h2 => have := Ev.det h1 h2; simp at this; rw [this]
  | .not h1, h => by cases h with | not h2 => have := Ev.det h1 h2; simp at this; rw [this]
  | .and_f h1, h => by
      cases h with
      | and_f _ => rfl
      | and_t h2 _ => have := Ev.det h1 h2; simp at this
  | .and_t h1 r1, h => by
      cases h with
      | and_f h2 => have := Ev.det h1 h2; simp at this
      | and_t _ r2 => have := Ev.det r1 r2; simp at this; rw [this]
  | .or_t h1, h => by
      cases h with
      | or_t _ => rfl
      | or_f h2 _ => have := Ev.det h1 h2; simp at this
  | .or_f h1 r1, h => by
      cases h with
      | or_t h2 => have := Ev.det h1 h2; simp at this
      | or_f _ r2 => have := Ev.det r1 r2; simp at this; rw [this]
  | .bin l1 r1 s1, h => by
      cases h with
      | bin l2 r2 s2 =>
        have e1 := Ev.det l1 l2; have e2 := Ev.det r1 r2; subst e1 e2
        rw [s1] at s2; simpa using s2
  | .ite_t c1 y1, h => by
      cases h with
      | ite_t _ y2 => exact Ev.det y1 y2
      | ite_f c2 _ => have := Ev.det c1 c2; simp at this
  | .ite_f c1 n1, h => by
      cases h with
      | ite_t c2 _ => have := Ev.det c1 c2; simp at this
      | ite_f _ n2 => exact Ev.det n1 n2
  | .ctor _ h1, h => by cases h with | ctor _ h2 => rw [EvL.det h1 h2]
  | .proj h1 i1, h => by
      cases h with
      | proj h2 i2 =>
        have := Ev.det h1 h2; simp at this; subst this
        rw [i1] at i2; simpa using i2
  | .case s1 a1 f1 b1, h => by
      cases h with
      | case s2 a2 f2 b2 =>
        have := Ev.det s1 s2; subst this
        rw [a1] at a2; simp at a2; obtain ⟨rfl, rfl⟩ := a2
        rw [f1] at f2; simp at f2; obtain ⟨rfl, rfl⟩ := f2
        exact Ev.det b1 b2
  | .call f1 a1 _ r1, h => by
      cases h with
      | call f2 a2 _ r2 =>
        rw [f1] at f2; simp at f2; subst f2
        have := EvL.det a1 a2; subst this
        exact Run.det r1 r2
  | .filter e1 t1 f1, h => by
      cases h with
      | filter e2 t2 f2 =>
        have := Ev.det e1 e2; subst this
        rw [t1] at t2; simp at t2; subst t2
        rw [FEv.det f1 f2]
  | .sorted e1 t1 n1, h => by
      cases h with
      | sorted e2 t2 n2 =>
        have := Ev.det e1 e2; subst this
        rw [t1] at t2; simp at t2; subst t2
        rw [n1] at n2; simp at n2; subst n2; rfl
  | .sum e1 t1 n1, h => by
      cases h with
      | sum e2 t2 n2 =>
        have := Ev.det e1 e2; subst this
        rw [t1] at t2; simp at t2; subst t2
        rw [n1] at n2; simp at n2; subst n2; rfl
  | .len e1 t1, h => by
      cases h with
      | len e2 t2 =>
        have := Ev.det e1 e2; subst this
        rw [t1] at t2; simp at t2; subst t2; rfl
  | .clone h1, h => by cases h with | clone h2 => exact Ev.det h1 h2
termination_by structural d _ => d
theorem EvL.det : EvL P env es vs → EvL P env es ws → vs = ws
  | .nil, h => by cases h; rfl
  | .cons a1 b1, h => by cases h with | cons a2 b2 => rw [Ev.det a1 a2, EvL.det b1 b2]
termination_by structural d _ => d
theorem Run.det : Run P bs ss v → Run P bs ss w → v = w
  | .pop h1, h => by cases h with | pop h2 => exact Run.det h1 h2
  | .ret1 h1, h => by
      cases h with
      | ret1 h2 => exact Ev.det h1 h2
      | retN hn _ => simp at hn
  | .retN hn h1, h => by
      cases h with
      | ret1 _ => simp at hn
      | retN _ h2 => rw [EvL.det h1 h2]
  | .bind e1 s1 r1, h => by
      cases h with
      | bind e2 s2 r2 =>
        have := Ev.det e1 e2; subst this
        rw [s1] at s2; simp at s2; subst s2
        exact Run.det r1 r2
  | .assign e1 a1 r1, h => by
      cases h with
      | assign e2 a2 r2 =>
        have := Ev.det e1 e2; subst this
        rw [a1] at a2; simp at a2; subst a2
        exact Run.det r1 r2
  | .ite_t c1 r1, h => by
      cases h with
      | ite_t _ r2 => exact Run.det r1 r2
      | ite_f c2 _ => have := Ev.det c1 c2; simp at this
  | .ite_f c1 r1, h => by
      cases h with
      | ite_t c2 _ => have := Ev.det c1 c2; simp at this
      | ite_f _ r2 => exact Run.det r1 r2
termination_by structural d _ => d
theorem FEv.det : FEv P f xs ys → FEv P f xs zs → ys = zs
  | .nil, h => by cases h; rfl
  | .keep f1 p1 r1 t1, h => by
      cases h with
      | keep _ _ _ t2 => rw [FEv.det t1 t2]
      | drop f2 p2 r2 _ =>
        rw [f1] at f2; simp at f2; subst f2
        rw [p1] at p2; simp at p2; subst p2
        have := Run.det r1 r2; simp at this
  | .drop f1 p1 r1 t1, h => by
      cases h with
      | keep f2 p2 r2 _ =>
        rw [f1] at f2; simp at f2; subst f2
        rw [p1] at p2; simp at p2; subst p2
        have := Run.det r1 r2; simp at this
      | drop _ _ _ t2 => exact FEv.det t1 t2
termination_by structural d _ => d
end

/-! ### Filter predicates

`pr` names the value of a filter predicate on an item. `PredOK` says it is
the predicate's definition run on that item; `predOf` is one such `pr`,
since running a definition is deterministic. -/

def CallP (P : Prog) (f : String) (v w : Val) : Prop :=
  ∃ fn p, P.fns f = some fn ∧ fn.params = [p] ∧ Run P [fn.body] [nullEnv.upd p v] w

def PredOK (P : Prog) (pr : String → Val → Option Val) : Prop :=
  ∀ f v w, pr f v = some w ↔ CallP P f v w

theorem CallP.det : CallP P f v w → CallP P f v w' → w = w' := by
  rintro ⟨fn, p, hf, hp, hr⟩ ⟨fn', p', hf', hp', hr'⟩
  rw [hf] at hf'; simp at hf'; subst hf'
  rw [hp] at hp'; simp at hp'; subst hp'
  exact Run.det hr hr'

open Classical in
noncomputable def predOf (P : Prog) : String → Val → Option Val :=
  fun f v => if h : ∃ w, CallP P f v w then some (Classical.choose h) else none

theorem predOf_ok (P : Prog) : PredOK P (predOf P) := by
  intro f v w
  unfold predOf
  constructor
  · intro h
    split at h
    · rename_i hw; simp at h; subst h; exact Classical.choose_spec hw
    · simp at h
  · intro h
    split
    · rename_i hw
      simp only [Option.some.injEq]
      exact CallP.det (Classical.choose_spec hw) h
    · rename_i hw; exact absurd ⟨w, h⟩ hw

theorem FEv_iff (hp : PredOK P pr) : ∀ (xs : List Val) {ys}, FEv P f xs ys ↔ filterSem (pr f) xs = some ys
  | [], ys => by
      constructor
      · intro h; cases h; rfl
      · intro h; simp [filterSem] at h; subst h; exact .nil
  | x :: xs, ys => by
      constructor
      · intro h
        cases h with
        | keep hf hp' hr ht =>
          have hc : pr f x = some (.bool true) := (hp f x _).2 ⟨_, _, hf, hp', hr⟩
          simp [filterSem, hc, (FEv_iff hp xs).1 ht]
        | drop hf hp' hr ht =>
          have hc : pr f x = some (.bool false) := (hp f x _).2 ⟨_, _, hf, hp', hr⟩
          simp [filterSem, hc, (FEv_iff hp xs).1 ht]
      · intro h
        simp only [filterSem] at h
        cases hc : pr f x <;> cases hs : filterSem (pr f) xs <;> rw [hc, hs] at h <;> try simp at h
        rename_i c zs
        cases c <;> try simp at h
        rename_i b
        obtain ⟨fn, p, hf, hp', hr⟩ := (hp f x _).1 hc
        cases b
        · simp at h; subst h; exact .drop hf hp' hr ((FEv_iff hp xs).2 hs)
        · simp at h; subst h; exact .keep hf hp' hr ((FEv_iff hp xs).2 hs)

end KernelRules

namespace KernelRules

/-! ## Reduction judgments

`Γ` lists the types of the kernel's variables; a valuation is typed for `Γ`
when each variable has a value of its type. `F` are the facts in force.

* `Good Γ F t τ`: wherever the facts hold, `t` has a value of type `τ`.
* `Rep Γ F σ e t τ`: `t` is what the kernel reduced `e` to in the
  environment `σ` (names to terms): it is `Good`, and `e` evaluates to `v`
  exactly when `t` has value `v`. Since evaluation is deterministic, this
  says `t` is `e`'s value and that `e` does not fault. -/

abbrev TEnv := String → Option Term

def TEnv.upd (σ : TEnv) (x : String) (t : Term) : TEnv := fun y => if y = x then some t else σ y

def TEnv.updAll (σ : TEnv) : List String → List Term → TEnv
  | x :: xs, t :: ts => (σ.upd x t).updAll xs ts
  | _, _ => σ

def nullT : TEnv := fun _ => none

section
variable (P : Prog) (pr : String → Val → Option Val)

def TV (Γ : List Ty) (ρ : Asg) : Prop := ∀ n τ, Γ[n]? = some τ → HasTy P.decls (ρ n) τ

def Good (Γ : List Ty) (F : Facts) (t : Term) (τ : Ty) : Prop :=
  ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ v, den pr ρ t = some v ∧ HasTy P.decls v τ

noncomputable def envOf (σ : TEnv) (ρ : Asg) : Env := fun x => (σ x).bind (den pr ρ)

def Rep (Γ : List Ty) (F : Facts) (σ : TEnv) (e : Ex) (t : Term) (τ : Ty) : Prop :=
  Good P pr Γ F t τ ∧
  ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∀ v, Ev P (envOf pr σ ρ) e v ↔ den pr ρ t = some v

def RepL (Γ : List Ty) (F : Facts) (σ : TEnv) : List Ex → List Term → List Ty → Prop
  | [], [], [] => True
  | e :: es, t :: ts, τ :: τs => Rep P pr Γ F σ e t τ ∧ RepL Γ F σ es ts τs
  | _, _, _ => False

end

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem envOf_null : envOf pr nullT ρ = nullEnv := by funext y; rfl

theorem envOf_upd (h : den pr ρ t = some v) : envOf pr (σ.upd x t) ρ = (envOf pr σ ρ).upd x v := by
  funext y
  simp only [envOf, TEnv.upd, Env.upd]
  split <;> simp_all

theorem envOf_updAll : ∀ {xs : List String} {ts : List Term} {vs : List Val} {σ : TEnv},
    denL pr ρ ts = some vs → envOf pr (σ.updAll xs ts) ρ = (envOf pr σ ρ).updAll xs vs
  | [], _, _, _, _ => by
      cases ‹List Term› <;> cases ‹List Val› <;> rfl
  | x :: xs, [], vs, σ, h => by
      simp [denL] at h; subst h; rfl
  | x :: xs, t :: ts, vs, σ, h => by
      obtain ⟨v, ws, hv, hws, rfl⟩ := (denL_cons pr).1 h
      simp only [TEnv.updAll, Env.updAll]
      rw [envOf_updAll hws, envOf_upd hv]

theorem Good.mono (h : Good P pr Γ F t τ) (hF : ∀ ρ, SatF pr ρ F' → SatF pr ρ F) : Good P pr Γ F' t τ :=
  fun ρ hρ hF' => h ρ hρ (hF ρ hF')

theorem Rep.mono (h : Rep P pr Γ F σ e t τ) (hF : ∀ ρ, SatF pr ρ F' → SatF pr ρ F) :
    Rep P pr Γ F' σ e t τ :=
  ⟨h.1.mono hF, fun ρ hρ hF' v => h.2 ρ hρ (hF ρ hF') v⟩

theorem SatF.of_withFact (h : SatF pr ρ (withFact F t b)) : SatF pr ρ F := by
  obtain ⟨G, hG⟩ := withFact_extends (F := F) (t := t) (b := b)
  rw [hG] at h; exact SatF.of_append pr h

theorem Rep.val (h : Rep P pr Γ F σ e t τ) (hρ : TV P Γ ρ) (hF : SatF pr ρ F) :
    ∃ v, den pr ρ t = some v ∧ HasTy P.decls v τ ∧ Ev P (envOf pr σ ρ) e v := by
  obtain ⟨v, hv, ht⟩ := h.1 ρ hρ hF
  exact ⟨v, hv, ht, (h.2 ρ hρ hF v).2 hv⟩

theorem RepL.sound : ∀ {es : List Ex} {ts : List Term} {τs : List Ty},
    RepL P pr Γ F σ es ts τs → TV P Γ ρ → SatF pr ρ F →
    ∃ vs, denL pr ρ ts = some vs ∧ HasTys P.decls vs τs ∧
      ∀ ws, EvL P (envOf pr σ ρ) es ws ↔ denL pr ρ ts = some ws
  | [], [], [], _, _, _ => ⟨[], rfl, HasTys.nil, fun ws => ⟨fun h => by cases h; rfl,
      fun h => by simp [denL] at h; subst h; exact .nil⟩⟩
  | e :: es, t :: ts, τ :: τs, h, hρ, hF => by
      obtain ⟨he, hes⟩ := h
      obtain ⟨v, hv, hτ, _⟩ := he.val hρ hF
      obtain ⟨vs, hvs, hτs, hev⟩ := RepL.sound hes hρ hF
      refine ⟨v :: vs, (denL_cons pr).2 ⟨_, _, hv, hvs, rfl⟩, HasTys.cons_iff.2 ⟨hτ, hτs⟩, fun ws => ?_⟩
      constructor
      · intro hl
        cases hl with
        | cons h1 h2 =>
          rw [(he.2 ρ hρ hF _).1 h1] at hv
          exact (denL_cons pr).2 ⟨_, _, (he.2 ρ hρ hF _).1 h1, (hev _).1 h2, rfl⟩
      · intro hd
        obtain ⟨a, b, ha, hb, rfl⟩ := (denL_cons pr).1 hd
        exact .cons ((he.2 ρ hρ hF _).2 ha) ((hev _).2 hb)
  | [], _ :: _, _, h, _, _ | [], [], _ :: _, h, _, _ | _ :: _, [], _, h, _, _
  | _ :: _, _ :: _, [], h, _, _ => by simp [RepL] at h

/-! ### Names and literals (`expr`) -/

/-- A name bound in the environment reduces to its term. -/
theorem rep_name (hx : σ x = some t) (hg : Good P pr Γ F t τ) : Rep P pr Γ F σ (.name x) t τ := by
  refine ⟨hg, fun ρ hρ hF v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases h with
    | name_env h => simpa [envOf, hx] using h
    | name_const h _ _ =>
      obtain ⟨w, hw, _⟩ := hg ρ hρ hF
      simp [envOf, hx, hw] at h
  · exact .name_env (by simp [envOf, hx, h])

/-- A constant reduces to its definition, reduced in the empty environment. -/
theorem rep_const (hx : σ x = none) (hc : P.consts x = some e) (h : Rep P pr Γ F nullT e t τ) :
    Rep P pr Γ F σ (.name x) t τ := by
  refine ⟨h.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · cases hev with
    | name_env h' => simp [envOf, hx] at h'
    | name_const _ hc' he =>
      rw [hc] at hc'; simp at hc'; subst hc'
      exact (h.2 ρ hρ hF v).1 (by rw [envOf_null]; exact he)
  · exact .name_const (by simp [envOf, hx]) hc (by rw [← envOf_null]; exact (h.2 ρ hρ hF v).2 hd)

theorem rep_int : Rep P pr Γ F σ (.int n) (.int n) .int := by
  refine ⟨fun ρ _ _ => ⟨_, rfl, .int⟩, fun ρ _ _ v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases h; rfl
  · rw [den_int] at h; subst h; exact .int

theorem rep_bool : Rep P pr Γ F σ (.bool b) (.bool b) .bool := by
  refine ⟨fun ρ _ _ => ⟨_, rfl, .bool⟩, fun ρ _ _ v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases h; rfl
  · rw [den_bool] at h; subst h; exact .bool

/-- String literals: the kernel compares literal text, and each string has
one spelling (only `\\` and `\"` are escapes), so text equality is value
equality. The model holds the value. -/
theorem rep_str : Rep P pr Γ F σ (.str s) (.str s) .str := by
  refine ⟨fun ρ _ _ => ⟨_, rfl, .str⟩, fun ρ _ _ v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · cases h; rfl
  · rw [den_str] at h; subst h; exact .str

theorem rep_tup (h : RepL P pr Γ F σ es ts τs) : Rep P pr Γ F σ (.tup es) (.tup ts) (.tup τs) := by
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ?_⟩
  · obtain ⟨vs, hvs, hty, _⟩ := RepL.sound h hρ hF
    exact ⟨.tup vs, by simp [den, hvs], .tup hty.1 hty.2⟩
  · obtain ⟨vs, hvs, _, hev⟩ := RepL.sound h hρ hF
    constructor
    · intro he
      cases he with
      | tup hl => simp [den, (hev _).1 hl]
    · intro hd
      simp [den, hvs] at hd; subst hd
      exact .tup ((hev vs).2 hvs)

theorem den_ofList : ∀ {ts : List Term} {vs : List Val}, denL pr ρ ts = some vs →
    den pr ρ (Term.ofList ts) = some (Val.ofList vs)
  | [], vs, h => by simp [denL] at h; subst h; rfl
  | t :: ts, vs, h => by
      obtain ⟨v, ws, hv, hws, rfl⟩ := (denL_cons pr).1 h
      exact (den_cons pr).2 ⟨_, _, hv, den_ofList hws, rfl⟩

theorem Val.ofList_inj : Val.ofList xs = Val.ofList ys → xs = ys := by
  intro h
  have := congrArg Val.toList h
  rw [Val.toList_ofList, Val.toList_ofList] at this
  simpa using this

theorem HasTys.replicate : ∀ {vs : List Val} {n : Nat}, HasTys D vs (List.replicate n τ) →
    ∀ v ∈ vs, HasTy D v τ
  | [], _, _ => by simp
  | v :: vs, n + 1, h => by
      rw [List.replicate_succ, HasTys.cons_iff] at h
      intro w hw
      cases hw with
      | head => exact h.1
      | tail _ hw => exact HasTys.replicate h.2 w hw
  | _ :: _, 0, h => by simp [HasTys] at h

/-- A list literal: every item has the element type. -/
theorem rep_list (h : RepL P pr Γ F σ es ts (List.replicate es.length τ)) :
    Rep P pr Γ F σ (.list es) (Term.ofList ts) (.list τ) := by
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ?_⟩
  · obtain ⟨vs, hvs, hty, _⟩ := RepL.sound h hρ hF
    exact ⟨_, den_ofList hvs, HasTy.ofList (HasTys.replicate hty)⟩
  · obtain ⟨vs, hvs, _, hev⟩ := RepL.sound h hρ hF
    constructor
    · intro he
      cases he with
      | list hl => exact den_ofList ((hev _).1 hl)
    · intro hd
      rw [den_ofList hvs] at hd; simp at hd; subst hd
      exact .list ((hev vs).2 hvs)

/-! ### Unary and logical operators -/

/-- `-e` reduces as `0 - e`. -/
theorem rep_neg (h : Rep P pr Γ F σ e t .int) (ha : arith F .sub (.int 0) t = some t') :
    Rep P pr Γ F σ (.neg e) t' .int := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ n, den pr ρ t = some (.int n) ∧
      den pr ρ t' = some (.int (-n)) ∧ Ev P (envOf pr σ ρ) e (.int n) := by
    intro ρ hρ hF
    obtain ⟨v, hv, hτ, hev⟩ := h.val hρ hF
    obtain ⟨n, rfl⟩ := HasTy.int_inv hτ
    obtain ⟨z, hz, hd⟩ := arith_sound hF (.int 0) (x := 0) rfl hv ha
    simp [aSem] at hz; subst hz
    exact ⟨n, hv, hd, hev⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨n, _, hd, _⟩ := key ρ hρ hF; exact ⟨_, hd, .int⟩
  · obtain ⟨n, hn, hd, _⟩ := key ρ hρ hF
    cases hev with
    | neg h1 => rw [(h.2 ρ hρ hF _).1 h1] at hn; simp at hn; subst hn; exact hd
  · obtain ⟨n, _, hd', hev⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd; exact .neg hev

theorem rep_not (h : Rep P pr Γ F σ e t .bool) : Rep P pr Γ F σ (.not e) (notT F t) .bool := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ b, den pr ρ t = some (.bool b) ∧
      den pr ρ (notT F t) = some (.bool !b) ∧ Ev P (envOf pr σ ρ) e (.bool b) := by
    intro ρ hρ hF
    obtain ⟨v, hv, hτ, hev⟩ := h.val hρ hF
    obtain ⟨b, rfl⟩ := HasTy.bool_inv hτ
    exact ⟨b, hv, notT_sound hF hv, hev⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨b, _, hd, _⟩ := key ρ hρ hF; exact ⟨_, hd, .bool⟩
  · obtain ⟨b, hb, hd, _⟩ := key ρ hρ hF
    cases hev with
    | not h1 => rw [(h.2 ρ hρ hF _).1 h1] at hb; simp at hb; subst hb; exact hd
  · obtain ⟨b, _, hd', hev⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd; exact .not hev

theorem Rep.bool (h : Rep P pr Γ F σ e t .bool) (hρ : TV P Γ ρ) (hF : SatF pr ρ F) :
    ∃ b, den pr ρ t = some (.bool b) ∧ Ev P (envOf pr σ ρ) e (.bool b) := by
  obtain ⟨v, hv, hτ, hev⟩ := h.val hρ hF
  obtain ⟨b, rfl⟩ := HasTy.bool_inv hτ
  exact ⟨b, hv, hev⟩

theorem Rep.int (h : Rep P pr Γ F σ e t .int) (hρ : TV P Γ ρ) (hF : SatF pr ρ F) :
    ∃ n, den pr ρ t = some (.int n) ∧ Ev P (envOf pr σ ρ) e (.int n) := by
  obtain ⟨v, hv, hτ, hev⟩ := h.val hρ hF
  obtain ⟨n, rfl⟩ := HasTy.int_inv hτ
  exact ⟨n, hv, hev⟩

/-- `&&` with a left operand known false. -/
theorem rep_and_false (h : Rep P pr Γ F σ l tl .bool) (ht : truth F tl = some false) :
    Rep P pr Γ F σ (.and l r) (.bool false) .bool := by
  refine ⟨fun ρ _ _ => ⟨_, rfl, .bool⟩, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have hl := truth_sound hF tl ht
    cases hev with
    | and_f _ => rfl
    | and_t h1 _ => rw [(h.2 ρ hρ hF _).1 h1] at hl; simp at hl
  · rw [den_bool] at hd; subst hd
    exact .and_f ((h.2 ρ hρ hF _).2 (truth_sound hF tl ht))

/-- `&&` with a left operand known true is its right operand. -/
theorem rep_and_true (h : Rep P pr Γ F σ l tl .bool) (ht : truth F tl = some true)
    (hr : Rep P pr Γ F σ r tr .bool) : Rep P pr Γ F σ (.and l r) tr .bool := by
  refine ⟨hr.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have hl := truth_sound hF tl ht
    cases hev with
    | and_f h1 => rw [(h.2 ρ hρ hF _).1 h1] at hl; simp at hl
    | and_t _ h2 => exact (hr.2 ρ hρ hF _).1 h2
  · obtain ⟨b, hb, _⟩ := hr.bool hρ hF
    rw [hb] at hd; simp at hd; subst hd
    exact .and_t ((h.2 ρ hρ hF _).2 (truth_sound hF tl ht)) ((hr.2 ρ hρ hF _).2 hb)

/-- `&&` otherwise: the right operand is reduced assuming the left. -/
theorem rep_and (h : Rep P pr Γ F σ l tl .bool)
    (hr : Rep P pr Γ (withFact F tl true) σ r tr .bool) :
    Rep P pr Γ F σ (.and l r) (andOp F tl tr) .bool := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F →
      den pr ρ (andOp F tl tr) = den pr ρ (.and tl tr) ∧
      ∀ v, Ev P (envOf pr σ ρ) (.and l r) v ↔ den pr ρ (.and tl tr) = some v := by
    intro ρ hρ hF
    obtain ⟨bl, hbl, hevl⟩ := h.bool hρ hF
    have hR : bl = true → ∃ br, den pr ρ tr = some (.bool br) ∧
        Ev P (envOf pr σ ρ) r (.bool br) ∧
        ∀ v, Ev P (envOf pr σ ρ) r v ↔ den pr ρ tr = some v := by
      intro hb; subst hb
      have hF' := withFact_sound hF hbl
      obtain ⟨br, hbr, hevr⟩ := hr.bool hρ hF'
      exact ⟨br, hbr, hevr, hr.2 ρ hρ hF'⟩
    refine ⟨andOp_sound hF hbl (fun hb => by obtain ⟨br, hbr, _⟩ := hR hb; exact ⟨br, hbr⟩), fun v => ?_⟩
    constructor
    · intro hev
      cases hev with
      | and_f h1 =>
        rw [(h.2 ρ hρ hF _).1 h1] at hbl; simp at hbl; subst hbl
        rw [den_and, (h.2 ρ hρ hF _).1 h1]
      | and_t h1 h2 =>
        rw [(h.2 ρ hρ hF _).1 h1] at hbl; simp at hbl; subst hbl
        obtain ⟨br, hbr, _, hiff⟩ := hR rfl
        rw [den_and, (h.2 ρ hρ hF _).1 h1, (hiff _).1 h2]
    · intro hd
      cases bl
      · rw [den_and, hbl] at hd; simp at hd; subst hd; exact .and_f hevl
      · obtain ⟨br, hbr, hevr, _⟩ := hR rfl
        rw [den_and, hbl, hbr] at hd; simp at hd; subst hd
        exact .and_t hevl hevr
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ?_⟩
  · obtain ⟨bl, hbl, _⟩ := h.bool hρ hF
    rw [(key ρ hρ hF).1]
    cases bl
    · rw [den_and, hbl]; exact ⟨_, rfl, .bool⟩
    · obtain ⟨br, hbr, _⟩ := hr.bool hρ (withFact_sound hF hbl)
      rw [den_and, hbl, hbr]; exact ⟨_, rfl, .bool⟩
  · rw [(key ρ hρ hF).1]; exact (key ρ hρ hF).2 v

theorem rep_or_true (h : Rep P pr Γ F σ l tl .bool) (ht : truth F tl = some true) :
    Rep P pr Γ F σ (.or l r) (.bool true) .bool := by
  refine ⟨fun ρ _ _ => ⟨_, rfl, .bool⟩, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have hl := truth_sound hF tl ht
    cases hev with
    | or_t _ => rfl
    | or_f h1 _ => rw [(h.2 ρ hρ hF _).1 h1] at hl; simp at hl
  · rw [den_bool] at hd; subst hd
    exact .or_t ((h.2 ρ hρ hF _).2 (truth_sound hF tl ht))

theorem rep_or_false (h : Rep P pr Γ F σ l tl .bool) (ht : truth F tl = some false)
    (hr : Rep P pr Γ F σ r tr .bool) : Rep P pr Γ F σ (.or l r) tr .bool := by
  refine ⟨hr.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have hl := truth_sound hF tl ht
    cases hev with
    | or_t h1 => rw [(h.2 ρ hρ hF _).1 h1] at hl; simp at hl
    | or_f _ h2 => exact (hr.2 ρ hρ hF _).1 h2
  · obtain ⟨b, hb, _⟩ := hr.bool hρ hF
    rw [hb] at hd; simp at hd; subst hd
    exact .or_f ((h.2 ρ hρ hF _).2 (truth_sound hF tl ht)) ((hr.2 ρ hρ hF _).2 hb)

theorem rep_or (h : Rep P pr Γ F σ l tl .bool)
    (hr : Rep P pr Γ (withFact F tl false) σ r tr .bool) :
    Rep P pr Γ F σ (.or l r) (orOp F tl tr) .bool := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F →
      den pr ρ (orOp F tl tr) = den pr ρ (.or tl tr) ∧
      ∀ v, Ev P (envOf pr σ ρ) (.or l r) v ↔ den pr ρ (.or tl tr) = some v := by
    intro ρ hρ hF
    obtain ⟨bl, hbl, hevl⟩ := h.bool hρ hF
    have hR : bl = false → ∃ br, den pr ρ tr = some (.bool br) ∧
        Ev P (envOf pr σ ρ) r (.bool br) ∧
        ∀ v, Ev P (envOf pr σ ρ) r v ↔ den pr ρ tr = some v := by
      intro hb; subst hb
      have hF' := withFact_sound hF hbl
      obtain ⟨br, hbr, hevr⟩ := hr.bool hρ hF'
      exact ⟨br, hbr, hevr, hr.2 ρ hρ hF'⟩
    refine ⟨orOp_sound hF hbl (fun hb => by obtain ⟨br, hbr, _⟩ := hR hb; exact ⟨br, hbr⟩), fun v => ?_⟩
    constructor
    · intro hev
      cases hev with
      | or_t h1 =>
        rw [(h.2 ρ hρ hF _).1 h1] at hbl; simp at hbl; subst hbl
        rw [den_or, (h.2 ρ hρ hF _).1 h1]
      | or_f h1 h2 =>
        rw [(h.2 ρ hρ hF _).1 h1] at hbl; simp at hbl; subst hbl
        obtain ⟨br, hbr, _, hiff⟩ := hR rfl
        rw [den_or, (h.2 ρ hρ hF _).1 h1, (hiff _).1 h2]
    · intro hd
      cases bl
      · obtain ⟨br, hbr, hevr, _⟩ := hR rfl
        rw [den_or, hbl, hbr] at hd; simp at hd; subst hd
        exact .or_f hevl hevr
      · rw [den_or, hbl] at hd; simp at hd; subst hd; exact .or_t hevl
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ?_⟩
  · obtain ⟨bl, hbl, _⟩ := h.bool hρ hF
    rw [(key ρ hρ hF).1]
    cases bl
    · obtain ⟨br, hbr, _⟩ := hr.bool hρ (withFact_sound hF hbl)
      rw [den_or, hbl, hbr]; exact ⟨_, rfl, .bool⟩
    · rw [den_or, hbl]; exact ⟨_, rfl, .bool⟩
  · rw [(key ρ hρ hF).1]; exact (key ρ hρ hF).2 v

/-! ### Binary operators (`operator`) -/

/-- A binary operator whose result term has the operator's value on the
operands' values. -/
theorem rep_bin (hl : Rep P pr Γ F σ l tl τl) (hr : Rep P pr Γ F σ r tr τr)
    (hop : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∀ a b, den pr ρ tl = some a → den pr ρ tr = some b →
      HasTy P.decls a τl → HasTy P.decls b τr →
      ∃ v, binSem o a b = some v ∧ den pr ρ t = some v ∧ HasTy P.decls v τ) :
    Rep P pr Γ F σ (.bin o l r) t τ := by
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨a, ha, hta, _⟩ := hl.val hρ hF
    obtain ⟨b, hb, htb, _⟩ := hr.val hρ hF
    obtain ⟨v, _, hd, hτ⟩ := hop ρ hρ hF a b ha hb hta htb
    exact ⟨v, hd, hτ⟩
  · obtain ⟨a, ha, hta, _⟩ := hl.val hρ hF
    obtain ⟨b, hb, htb, _⟩ := hr.val hρ hF
    obtain ⟨w, hw, hd, _⟩ := hop ρ hρ hF a b ha hb hta htb
    cases hev with
    | bin h1 h2 h3 =>
      rw [(hl.2 ρ hρ hF _).1 h1] at ha; rw [(hr.2 ρ hρ hF _).1 h2] at hb
      simp at ha hb; subst ha hb
      rw [hw] at h3; simp at h3; subst h3; exact hd
  · obtain ⟨a, ha, hta, hea⟩ := hl.val hρ hF
    obtain ⟨b, hb, htb, heb⟩ := hr.val hρ hF
    obtain ⟨w, hw, hd', _⟩ := hop ρ hρ hF a b ha hb hta htb
    rw [hd'] at hd; simp at hd; subst hd
    exact .bin hea heb hw

open Classical in
theorem rep_eq (hl : Rep P pr Γ F σ l tl τ) (hr : Rep P pr Γ F σ r tr τ) :
    Rep P pr Γ F σ (.bin .eq l r) (eqOp F tl tr) .bool :=
  rep_bin hl hr fun _ _ hF _ _ ha hb _ _ => ⟨_, rfl, eqOp_sound hF ha hb, .bool⟩

open Classical in
theorem rep_ne (hl : Rep P pr Γ F σ l tl τ) (hr : Rep P pr Γ F σ r tr τ) :
    Rep P pr Γ F σ (.bin .ne l r) (neOp F tl tr) .bool :=
  rep_bin hl hr fun _ _ hF _ _ ha hb _ _ => ⟨_, rfl, neOp_sound hF ha hb, .bool⟩

def Cmp.bop : Cmp → BOp
  | .lt => .lt | .gt => .gt | .le => .le | .ge => .ge

theorem rep_cmp (k : Cmp) (hl : Rep P pr Γ F σ l tl .int) (hr : Rep P pr Γ F σ r tr .int) :
    Rep P pr Γ F σ (.bin k.bop l r) (cmpOp F k tl tr) .bool :=
  rep_bin hl hr fun ρ _ hF a b ha hb hta htb => by
    obtain ⟨x, rfl⟩ := HasTy.int_inv hta
    obtain ⟨y, rfl⟩ := HasTy.int_inv htb
    exact ⟨_, by cases k <;> rfl, cmpOp_sound hF ha hb, .bool⟩

def AOp.bop : AOp → BOp
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod

theorem binSem_aop (o : AOp) : binSem o.bop (.int x) (.int y) = (aSem o x y).map .int := by
  cases o <;> rfl

theorem rep_arith (o : AOp) (hl : Rep P pr Γ F σ l tl .int) (hr : Rep P pr Γ F σ r tr .int)
    (ha : arith F o tl tr = some t) : Rep P pr Γ F σ (.bin o.bop l r) t .int :=
  rep_bin hl hr fun ρ _ hF a b hda hdb hta htb => by
    obtain ⟨x, rfl⟩ := HasTy.int_inv hta
    obtain ⟨y, rfl⟩ := HasTy.int_inv htb
    obtain ⟨z, hz, hd⟩ := arith_sound hF tl hda hdb ha
    exact ⟨_, by rw [binSem_aop, hz]; rfl, hd, .int⟩

theorem binSem_append (ha : a.toList = some xs) (hb : b.toList = some ys) :
    binSem .add a b = some (Val.ofList (xs ++ ys)) := by
  cases a <;> simp [Val.toList] at ha
  · subst ha; simp [binSem, Val.toList, hb]
  · rename_i h t
    obtain ⟨zs, hz, rfl⟩ := ha
    simp [binSem, Val.toList, hz, hb]

/-- List `+` is `append`. -/
theorem rep_append (hl : Rep P pr Γ F σ l tl (.list τ)) (hr : Rep P pr Γ F σ r tr (.list τ)) :
    Rep P pr Γ F σ (.bin .add l r) (append tl tr) (.list τ) :=
  rep_bin hl hr fun ρ _ _ a b ha hb hta htb => by
    obtain ⟨xs, hxs⟩ := HasTy.list_toList hta
    obtain ⟨ys, hys⟩ := HasTy.list_toList htb
    refine ⟨_, binSem_append hxs hys, append_sound tl ha hxs hb hys, HasTy.ofList ?_⟩
    intro v hv
    rcases List.mem_append.1 hv with hv | hv
    · exact HasTy.toList hta hxs v hv
    · exact HasTy.toList htb hys v hv

/-! ### Conditionals -/

theorem rep_ite_true (hc : Rep P pr Γ F σ c tc .bool) (ht : truth F tc = some true)
    (hy : Rep P pr Γ F σ y ty τ) : Rep P pr Γ F σ (.ite c y n) ty τ := by
  refine ⟨hy.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have h1 := truth_sound hF tc ht
    cases hev with
    | ite_t _ h2 => exact (hy.2 ρ hρ hF _).1 h2
    | ite_f h2 _ => rw [(hc.2 ρ hρ hF _).1 h2] at h1; simp at h1
  · exact .ite_t ((hc.2 ρ hρ hF _).2 (truth_sound hF tc ht)) ((hy.2 ρ hρ hF _).2 hd)

theorem rep_ite_false (hc : Rep P pr Γ F σ c tc .bool) (ht : truth F tc = some false)
    (hn : Rep P pr Γ F σ n tn τ) : Rep P pr Γ F σ (.ite c y n) tn τ := by
  refine ⟨hn.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · have h1 := truth_sound hF tc ht
    cases hev with
    | ite_t h2 _ => rw [(hc.2 ρ hρ hF _).1 h2] at h1; simp at h1
    | ite_f _ h2 => exact (hn.2 ρ hρ hF _).1 h2
  · exact .ite_f ((hc.2 ρ hρ hF _).2 (truth_sound hF tc ht)) ((hn.2 ρ hρ hF _).2 hd)

/-- An `if` whose condition is unknown: each branch is reduced assuming
its side of the condition, and the result is a `conditional`. -/
theorem rep_ite (hc : Rep P pr Γ F σ c tc .bool)
    (hy : Rep P pr Γ (withFact F tc true) σ y ty τ)
    (hn : Rep P pr Γ (withFact F tc false) σ n tn τ) :
    Rep P pr Γ F σ (.ite c y n) (cond tc ty tn) τ := by
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨b, hb, _⟩ := hc.bool hρ hF
    rw [cond_sound hb]
    cases b
    · exact hn.1 ρ hρ (withFact_sound hF hb)
    · exact hy.1 ρ hρ (withFact_sound hF hb)
  · obtain ⟨b, hb, _⟩ := hc.bool hρ hF
    rw [cond_sound hb]
    cases hev with
    | ite_t h1 h2 =>
      rw [(hc.2 ρ hρ hF _).1 h1] at hb; simp at hb; subst hb
      exact (hy.2 ρ hρ (withFact_sound hF ((hc.2 ρ hρ hF _).1 h1)) _).1 h2
    | ite_f h1 h2 =>
      rw [(hc.2 ρ hρ hF _).1 h1] at hb; simp at hb; subst hb
      exact (hn.2 ρ hρ (withFact_sound hF ((hc.2 ρ hρ hF _).1 h1)) _).1 h2
  · obtain ⟨b, hb, hev⟩ := hc.bool hρ hF
    rw [cond_sound hb] at hd
    cases b
    · exact .ite_f hev ((hn.2 ρ hρ (withFact_sound hF hb) _).2 hd)
    · exact .ite_t hev ((hy.2 ρ hρ (withFact_sound hF hb) _).2 hd)

/-! ### Constructors, fields and `case` -/

theorem rep_ctor (hc : lookupCtor P.decls T g = some fs) (h : RepL P pr Γ F σ es ts fs) :
    Rep P pr Γ F σ (.ctor T g es) (.ch g ts) (.named T) := by
  have hcs : ∃ cs, P.decls T = some cs ∧ lookupV cs g = some fs := by
    simp only [lookupCtor, Option.bind_eq_some_iff] at hc; exact hc
  obtain ⟨cs, hT, hg⟩ := hcs
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨vs, hvs, hty, _⟩ := RepL.sound h hρ hF
    exact ⟨_, (den_ch).2 ⟨vs, hvs, rfl⟩, .ch hT hg hty.1 hty.2⟩
  · obtain ⟨vs, hvs, _, hev'⟩ := RepL.sound h hρ hF
    cases hev with
    | ctor _ hl => exact (den_ch).2 ⟨_, (hev' _).1 hl, rfl⟩
  · obtain ⟨vs, hvs, _, hev'⟩ := RepL.sound h hρ hF
    obtain ⟨ws, hws, rfl⟩ := (den_ch).1 hd
    exact .ctor hc ((hev' ws).2 hws)

theorem denL_get : ∀ {ts : List Term} {vs : List Val} {i : Nat} {t : Term},
    denL pr ρ ts = some vs → ts[i]? = some t → ∃ v, vs[i]? = some v ∧ den pr ρ t = some v
  | [], _, _, _, _, h => by simp at h
  | t :: ts, vs, 0, t', hd, h => by
      obtain ⟨v, ws, hv, _, rfl⟩ := (denL_cons pr).1 hd
      simp at h; subst h; exact ⟨v, rfl, hv⟩
  | t :: ts, vs, i + 1, t', hd, h => by
      obtain ⟨v, ws, _, hws, rfl⟩ := (denL_cons pr).1 hd
      simp at h
      obtain ⟨w, hw, hdw⟩ := denL_get hws h
      exact ⟨w, by simpa using hw, hdw⟩

theorem HasTys.get : ∀ {vs : List Val} {τs : List Ty} {i : Nat} {v : Val} {τ : Ty},
    HasTys D vs τs → vs[i]? = some v → τs[i]? = some τ → HasTy D v τ
  | [], _, _, _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, _, _, h => by simp at h
  | v :: vs, τ :: τs, 0, w, σ, h, h1, h2 => by
      simp at h1 h2; subst h1 h2; exact (HasTys.cons_iff.1 h).1
  | v :: vs, τ :: τs, i + 1, w, σ, h, h1, h2 => by
      simp at h1 h2; exact HasTys.get (HasTys.cons_iff.1 h).2 h1 h2

theorem HasTy.tup_inv (h : HasTy D (.tup vs) (.tup τs)) : HasTys D vs τs := by
  cases h with
  | tup hl hz => exact ⟨hl, hz⟩

/-- A tuple field of a tuple term is that item. -/
theorem rep_proj (h : Rep P pr Γ F σ e (.tup ts) (.tup τs)) (ht : ts[i]? = some t)
    (hτ : τs[i]? = some τ) : Rep P pr Γ F σ (.proj e i) t τ := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ vs v, den pr ρ (.tup ts) = some (.tup vs) ∧
      vs[i]? = some v ∧ den pr ρ t = some v ∧ HasTy P.decls v τ := by
    intro ρ hρ hF
    obtain ⟨w, hw, hty⟩ := h.1 ρ hρ hF
    obtain ⟨vs, hvs, rfl⟩ := den_tup_some hw
    obtain ⟨v, hv, hdv⟩ := denL_get hvs ht
    exact ⟨vs, v, hw, hv, hdv, HasTys.get (HasTy.tup_inv hty) hv hτ⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨_, v, _, _, hdv, hty⟩ := key ρ hρ hF; exact ⟨v, hdv, hty⟩
  · obtain ⟨vs, w, hw, hv, hdv, _⟩ := key ρ hρ hF
    cases hev with
    | proj h1 h2 =>
      rw [(h.2 ρ hρ hF _).1 h1] at hw; simp at hw; subst hw
      rw [hv] at h2; simp at h2; subst h2; exact hdv
  · obtain ⟨vs, w, hw, hv, hdv, _⟩ := key ρ hρ hF
    rw [hdv] at hd; simp at hd; subst hd
    exact .proj ((h.2 ρ hρ hF _).2 hw) hv

/-- `case` on a choice term: the first arm for its tag, with the arm's
names bound to the payload terms. -/
theorem rep_case_ch (h : Rep P pr Γ F σ e (.ch g ts) τ0)
    (ha : findArm arms g = some (xs, body)) (hb : Rep P pr Γ F (σ.updAll xs ts) body t τ) :
    Rep P pr Γ F σ (.case e arms) t τ := by
  refine ⟨hb.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨w, hw, _⟩ := h.1 ρ hρ hF
    obtain ⟨vs, hvs, rfl⟩ := (den_ch).1 hw
    cases hev with
    | case h1 h2 h3 h4 =>
      rw [(h.2 ρ hρ hF _).1 h1] at hw; simp at hw; subst hw
      simp [armOf] at h2; obtain ⟨rfl, rfl⟩ := h2
      rw [ha] at h3; simp at h3; obtain ⟨rfl, rfl⟩ := h3
      rw [← envOf_updAll hvs] at h4
      exact (hb.2 ρ hρ hF _).1 h4
  · obtain ⟨w, hw, _⟩ := h.1 ρ hρ hF
    obtain ⟨vs, hvs, rfl⟩ := (den_ch).1 hw
    refine .case ((h.2 ρ hρ hF _).2 hw) (show armOf (.ch g vs) = some (g, vs) from rfl) ha ?_
    rw [← envOf_updAll hvs]
    exact (hb.2 ρ hρ hF _).2 hd

/-- `case` on a boolean term: the arm named `true` or `false`, binding
nothing. -/
theorem rep_case_bool (h : Rep P pr Γ F σ e (.bool b) .bool)
    (ha : findArm arms (if b then "true" else "false") = some (xs, body))
    (hb : Rep P pr Γ F σ body t τ) : Rep P pr Γ F σ (.case e arms) t τ := by
  have hup : ∀ (env : Env), env.updAll xs [] = env := by
    intro env; cases xs <;> rfl
  refine ⟨hb.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · cases hev with
    | case h1 h2 h3 h4 =>
      have hw := (h.2 ρ hρ hF _).1 h1
      rw [den_bool] at hw; subst hw
      simp [armOf] at h2; obtain ⟨rfl, rfl⟩ := h2
      rw [ha] at h3; simp at h3; obtain ⟨rfl, rfl⟩ := h3
      rw [hup] at h4
      exact (hb.2 ρ hρ hF _).1 h4
  · refine .case ((h.2 ρ hρ hF _).2 rfl) (show armOf (.bool b) = some (if b then "true" else "false", []) from rfl) ha ?_
    rw [hup]
    exact (hb.2 ρ hρ hF _).2 hd

/-! ### List primitives -/

theorem rep_sorted (h : Rep P pr Γ F σ e lt (.list .int)) :
    Rep P pr Γ F σ (.sorted e) (sortInts lt) (.list .int) := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ a xs ns, den pr ρ lt = some a ∧ a.toList = some xs ∧
      intsOf xs = some ns ∧ den pr ρ (sortInts lt) = some (Val.ofList ((isort ns).map .int)) := by
    intro ρ hρ hF
    obtain ⟨a, ha, hty, _⟩ := h.val hρ hF
    obtain ⟨xs, hxs⟩ := HasTy.list_toList hty
    obtain ⟨ns, hns⟩ := intsOf_ints (HasTy.toList hty hxs)
    exact ⟨a, xs, ns, ha, hxs, hns, sortInts_sound ha hxs hns⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨_, _, ns, _, _, _, hd⟩ := key ρ hρ hF
    exact ⟨_, hd, HasTy.ofList (fun v hv => by
      simp only [List.mem_map] at hv; obtain ⟨n, _, rfl⟩ := hv; exact .int)⟩
  · obtain ⟨a, xs, ns, ha, hxs, hns, hd⟩ := key ρ hρ hF
    cases hev with
    | sorted h1 h2 h3 =>
      rw [(h.2 ρ hρ hF _).1 h1] at ha; simp at ha; subst ha
      rw [hxs] at h2; simp at h2; subst h2
      rw [hns] at h3; simp at h3; subst h3; exact hd
  · obtain ⟨a, xs, ns, ha, hxs, hns, hd'⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd
    exact .sorted ((h.2 ρ hρ hF _).2 ha) hxs hns

theorem rep_sum (h : Rep P pr Γ F σ e lt (.list .int)) (hf : listFold F false lt = some t) :
    Rep P pr Γ F σ (.sum e) t .int := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ a xs ns, den pr ρ lt = some a ∧ a.toList = some xs ∧
      intsOf xs = some ns ∧ den pr ρ t = some (.int ns.sum) := by
    intro ρ hρ hF
    obtain ⟨a, ha, hty, _⟩ := h.val hρ hF
    obtain ⟨xs, hxs⟩ := HasTy.list_toList hty
    obtain ⟨ns, hns⟩ := intsOf_ints (HasTy.toList hty hxs)
    have := listFold_sound hF (isLen := false) lt ha hxs (fun _ => hns) hf
    exact ⟨a, xs, ns, ha, hxs, hns, by simpa using this⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨_, _, _, _, _, _, hd⟩ := key ρ hρ hF; exact ⟨_, hd, .int⟩
  · obtain ⟨a, xs, ns, ha, hxs, hns, hd⟩ := key ρ hρ hF
    cases hev with
    | sum h1 h2 h3 =>
      rw [(h.2 ρ hρ hF _).1 h1] at ha; simp at ha; subst ha
      rw [hxs] at h2; simp at h2; subst h2
      rw [hns] at h3; simp at h3; subst h3; exact hd
  · obtain ⟨a, xs, ns, ha, hxs, hns, hd'⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd
    exact .sum ((h.2 ρ hρ hF _).2 ha) hxs hns

theorem rep_len (h : Rep P pr Γ F σ e lt (.list τ)) (hf : listFold F true lt = some t) :
    Rep P pr Γ F σ (.len e) t .int := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ a xs, den pr ρ lt = some a ∧ a.toList = some xs ∧
      den pr ρ t = some (.int xs.length) := by
    intro ρ hρ hF
    obtain ⟨a, ha, hty, _⟩ := h.val hρ hF
    obtain ⟨xs, hxs⟩ := HasTy.list_toList hty
    have := listFold_sound hF (isLen := true) (ns := []) lt ha hxs (fun h => by cases h) hf
    exact ⟨a, xs, ha, hxs, by simpa using this⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨_, _, _, _, hd⟩ := key ρ hρ hF; exact ⟨_, hd, .int⟩
  · obtain ⟨a, xs, ha, hxs, hd⟩ := key ρ hρ hF
    cases hev with
    | len h1 h2 =>
      rw [(h.2 ρ hρ hF _).1 h1] at ha; simp at ha; subst ha
      rw [hxs] at h2; simp at h2; subst h2; exact hd
  · obtain ⟨a, xs, ha, hxs, hd'⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd
    exact .len ((h.2 ρ hρ hF _).2 ha) hxs

theorem rep_clone (h : Rep P pr Γ F σ e t τ) : Rep P pr Γ F σ (.clone e) t τ := by
  refine ⟨h.1, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · cases hev with
    | clone h1 => exact (h.2 ρ hρ hF _).1 h1
  · exact .clone ((h.2 ρ hρ hF _).2 hd)

end

end KernelRules

namespace KernelRules

/-! ## Definition bodies (`flow`), calls and `filter`

`flow` walks a body as a stack of blocks with one scope each, innermost
first, as `Run` does. A name resolves in the innermost scope that binds it;
a binding extends the innermost scope; an assignment updates the innermost
scope that binds the name. -/

def lookupT : List TEnv → TEnv
  | [], _ => none
  | s :: ss, x => match s x with
    | some t => some t
    | none => lookupT ss x

def assignT : List TEnv → String → Term → Option (List TEnv)
  | [], _, _ => none
  | s :: ss, x, t => if (s x).isSome then some (s.upd x t :: ss) else (assignT ss x t).map (s :: ·)

/-- A binding of one name takes the term; of several, the items of a tuple
term. The kernel leaves the count to the type checker; the model checks it. -/
def bindT (xs : List String) (t : Term) : Option (List Term) :=
  if xs.length = 1 then some [t] else match t with
    | .tup ts => if ts.length = xs.length then some ts else none
    | _ => none

section
variable (P : Prog) (pr : String → Val → Option Val)

noncomputable def envS (ρ : Asg) (ss : List TEnv) : List Env := ss.map (envOf pr · ρ)

/-- Every term in the scopes has a value. -/
def ScopesDef (ρ : Asg) (ss : List TEnv) : Prop :=
  ∀ s ∈ ss, ∀ x t, s x = some t → ∃ v, den pr ρ t = some v

def RepFlow (Γ : List Ty) (F : Facts) (bs : List (List St)) (ss : List TEnv) (t : Term) (τ : Ty) : Prop :=
  Good P pr Γ F t τ ∧
  ∀ ρ, TV P Γ ρ → SatF pr ρ F → ScopesDef pr ρ ss → ∀ v, Run P bs (envS pr ρ ss) v ↔ den pr ρ t = some v

end

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem lookupS_envS : ∀ {ss : List TEnv}, ScopesDef pr ρ ss →
    lookupS (envS pr ρ ss) = envOf pr (lookupT ss) ρ
  | [], _ => by funext x; rfl
  | s :: ss, h => by
      funext x
      have ih := lookupS_envS (ss := ss) (fun s' hs => h s' (by simp [hs]))
      show lookupS (envOf pr s ρ :: envS pr ρ ss) x = (lookupT (s :: ss) x).bind (den pr ρ)
      simp only [lookupS, lookupT]
      cases hs : s x with
      | none =>
        have : envOf pr s ρ x = none := by simp [envOf, hs]
        rw [this]; simp only; rw [ih]; rfl
      | some t =>
        obtain ⟨v, hv⟩ := h s (by simp) x t hs
        have : envOf pr s ρ x = some v := by simp [envOf, hs, hv]
        rw [this]; simp [hv]

theorem assignS_envS (hv : den pr ρ t = some v) : ∀ {ss ss' : List TEnv}, ScopesDef pr ρ ss →
    assignT ss x t = some ss' → assignS (envS pr ρ ss) x v = some (envS pr ρ ss')
  | [], _, _, h => by simp [assignT] at h
  | s :: ss, ss', hd, h => by
      simp only [assignT] at h
      show assignS (envOf pr s ρ :: envS pr ρ ss) x v = some (envS pr ρ ss')
      simp only [assignS]
      cases hs : s x with
      | none =>
        rw [hs] at h; simp at h
        obtain ⟨ss'', h1, rfl⟩ := h
        have : (envOf pr s ρ x).isSome = false := by simp [envOf, hs]
        have ih := assignS_envS hv (ss := ss) (fun s' hs' => hd s' (by simp [hs'])) h1
        rw [this, ih]; rfl
      | some t' =>
        rw [hs] at h; simp at h; subst h
        obtain ⟨w, hw⟩ := hd s (by simp) x t' hs
        have : (envOf pr s ρ x).isSome = true := by simp [envOf, hs, hw]
        rw [this]; simp [envS, envOf_upd hv]

theorem ScopesDef.of_assign (hv : den pr ρ t = some v) : ∀ {ss ss' : List TEnv}, ScopesDef pr ρ ss →
    assignT ss x t = some ss' → ScopesDef pr ρ ss'
  | [], _, _, h => by simp [assignT] at h
  | s :: ss, ss', hd, h => by
      simp only [assignT] at h
      split at h
      · simp at h; subst h
        intro s' hs' y u hy
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · simp only [TEnv.upd] at hy
          split at hy
          · simp at hy; subst hy; exact ⟨v, hv⟩
          · exact hd s (by simp) y u hy
        · exact hd s' (by simp [hs']) y u hy
      · simp at h
        obtain ⟨ss'', h1, rfl⟩ := h
        have ih := ScopesDef.of_assign hv (ss := ss) (fun s' hs' => hd s' (by simp [hs'])) h1
        intro s' hs' y u hy
        simp only [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact hd s' (by simp) y u hy
        · exact ih s' hs' y u hy

theorem updAll_mem : ∀ {xs : List String} {ts : List Term} {σ : TEnv} {x t},
    (σ.updAll xs ts) x = some t → σ x = some t ∨ t ∈ ts
  | [], _, _, _, _, h => by cases ‹List Term› <;> exact .inl h
  | _ :: _, [], _, _, _, h => .inl h
  | y :: xs, u :: ts, σ, x, t, h => by
      simp only [TEnv.updAll] at h
      rcases updAll_mem h with h | h
      · simp only [TEnv.upd] at h
        split at h
        · simp at h; subst h; exact .inr (by simp)
        · exact .inl h
      · exact .inr (by simp [h])

theorem denL_mem : ∀ {ts : List Term} {vs : List Val}, denL pr ρ ts = some vs → t ∈ ts →
    ∃ v, den pr ρ t = some v
  | [], _, _, h => by simp at h
  | u :: ts, vs, hd, h => by
      obtain ⟨v, ws, hv, hws, rfl⟩ := (denL_cons pr).1 hd
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨v, hv⟩
      · exact denL_mem hws h

theorem ScopesDef.updAll (hd : ScopesDef pr ρ (s :: ss)) (hts : denL pr ρ ts = some vs) :
    ScopesDef pr ρ (s.updAll xs ts :: ss) := by
  intro s' hs' y u hy
  simp only [List.mem_cons] at hs'
  rcases hs' with rfl | hs'
  · rcases updAll_mem hy with h | h
    · exact hd s (by simp) y u h
    · exact denL_mem hts h
  · exact hd s' (by simp [hs']) y u hy

theorem ScopesDef.null (hd : ScopesDef pr ρ ss) : ScopesDef pr ρ (nullT :: ss) := by
  intro s' hs' y u hy
  simp only [List.mem_cons] at hs'
  rcases hs' with rfl | hs'
  · simp [nullT] at hy
  · exact hd s' hs' y u hy

theorem ScopesDef.tail (hd : ScopesDef pr ρ (s :: ss)) : ScopesDef pr ρ ss :=
  fun s' hs' => hd s' (by simp [hs'])

theorem ScopesDef.single (hts : denL pr ρ ts = some vs) : ScopesDef pr ρ [nullT.updAll xs ts] := by
  intro s' hs' y u hy
  simp at hs'; subst hs'
  rcases updAll_mem hy with h | h
  · simp [nullT] at h
  · exact denL_mem hts h

/-! ### Statements -/

theorem flow_pop (h : RepFlow P pr Γ F bs ss t τ) : RepFlow P pr Γ F ([] :: bs) (s :: ss) t τ := by
  refine ⟨h.1, fun ρ hρ hF hd v => ⟨fun hr => ?_, fun hv => ?_⟩⟩
  · cases hr with
    | pop hr => exact (h.2 ρ hρ hF hd.tail v).1 hr
  · exact .pop ((h.2 ρ hρ hF hd.tail v).2 hv)

theorem flow_ret1 (h : Rep P pr Γ F (lookupT ss) e t τ) :
    RepFlow P pr Γ F ((.ret [e] :: rest) :: bs) ss t τ := by
  refine ⟨h.1, fun ρ hρ hF hd v => ⟨fun hr => ?_, fun hv => ?_⟩⟩
  · cases hr with
    | ret1 he => rw [lookupS_envS hd] at he; exact (h.2 ρ hρ hF v).1 he
    | retN hn _ => simp at hn
  · exact .ret1 (by rw [lookupS_envS hd]; exact (h.2 ρ hρ hF v).2 hv)

theorem flow_retN (hn : es.length ≠ 1) (h : RepL P pr Γ F (lookupT ss) es ts τs) :
    RepFlow P pr Γ F ((.ret es :: rest) :: bs) ss (.tup ts) (.tup τs) := by
  have ht := rep_tup h
  refine ⟨ht.1, fun ρ hρ hF hd v => ⟨fun hr => ?_, fun hv => ?_⟩⟩
  · cases hr with
    | ret1 _ => simp at hn
    | retN _ hl =>
      rw [lookupS_envS hd] at hl
      exact (ht.2 ρ hρ hF _).1 (.tup hl)
  · have := (ht.2 ρ hρ hF _).2 hv
    cases this with
    | tup hl => exact .retN hn (by rw [lookupS_envS hd]; exact hl)

theorem denL_length : ∀ {ts : List Term} {vs : List Val}, denL pr ρ ts = some vs → vs.length = ts.length
  | [], vs, h => by simp [denL] at h; subst h; rfl
  | t :: ts, vs, h => by
      obtain ⟨v, ws, _, hws, rfl⟩ := (denL_cons pr).1 h
      simp [denL_length hws]

theorem bindT_sound (hb : bindT xs t = some ts) (hv : den pr ρ t = some w) :
    ∃ ws, splitV xs w = some ws ∧ denL pr ρ ts = some ws := by
  unfold bindT at hb
  split at hb
  · rename_i h1; simp at hb; subst hb
    exact ⟨[w], by simp [splitV, h1], by simp [denL, hv]⟩
  · rename_i h1
    split at hb
    · rename_i us
      split at hb
      · rename_i hl
        simp at hb; subst hb
        obtain ⟨vs, hvs, rfl⟩ := den_tup_some hv
        have hlen : vs.length = xs.length := (denL_length hvs).trans hl
        exact ⟨vs, by simp [splitV, h1, hlen], hvs⟩
      · simp at hb
    · simp at hb

theorem flow_bind (h : Rep P pr Γ F (lookupT (s :: ss)) e t τe) (hb : bindT xs t = some ts)
    (hr : RepFlow P pr Γ F (rest :: bs) (s.updAll xs ts :: ss) t' τ) :
    RepFlow P pr Γ F ((.bind xs e :: rest) :: bs) (s :: ss) t' τ := by
  refine ⟨hr.1, fun ρ hρ hF hd v => ?_⟩
  obtain ⟨w, hw, _, hev⟩ := h.val hρ hF
  obtain ⟨ws, hsp, hws⟩ := bindT_sound hb hw
  have hd' := hd.updAll (xs := xs) hws
  have henv : envS pr ρ (s.updAll xs ts :: ss) = (envOf pr s ρ).updAll xs ws :: envS pr ρ ss := by
    simp [envS, envOf_updAll hws]
  constructor
  · intro hrun
    cases hrun with
    | bind he hs hrest =>
      have he' : Ev P (lookupS (envS pr ρ (s :: ss))) e _ := he
      rw [lookupS_envS hd] at he'
      have := Ev.det he' hev; subst this
      rw [hsp] at hs; simp at hs; subst hs
      have hrest' : Run P (rest :: bs) ((envOf pr s ρ).updAll xs ws :: envS pr ρ ss) v := hrest
      rw [← henv] at hrest'
      exact (hr.2 ρ hρ hF hd' v).1 hrest'
  · intro hv
    have h1 : Ev P (lookupS (envS pr ρ (s :: ss))) e w := by rw [lookupS_envS hd]; exact hev
    have h2 := (hr.2 ρ hρ hF hd' v).2 hv
    rw [henv] at h2
    exact .bind h1 hsp h2

theorem flow_assign (h : Rep P pr Γ F (lookupT ss) e t τe) (ha : assignT ss x t = some ss')
    (hr : RepFlow P pr Γ F (rest :: bs) ss' t' τ) :
    RepFlow P pr Γ F ((.assign x e :: rest) :: bs) ss t' τ := by
  refine ⟨hr.1, fun ρ hρ hF hd v => ?_⟩
  obtain ⟨w, hw, _, hev⟩ := h.val hρ hF
  have has := assignS_envS hw hd ha
  have hd' := ScopesDef.of_assign hw hd ha
  constructor
  · intro hrun
    cases hrun with
    | assign he hs hrest =>
      rw [lookupS_envS hd] at he
      have := Ev.det he hev; subst this
      rw [has] at hs; simp at hs; subst hs
      exact (hr.2 ρ hρ hF hd' v).1 hrest
  · intro hv
    exact .assign (by rw [lookupS_envS hd]; exact hev) has ((hr.2 ρ hρ hF hd' v).2 hv)

theorem envS_null : envS pr ρ (nullT :: ss) = nullEnv :: envS pr ρ ss := by
  simp [envS, envOf_null]

theorem flow_ite_true (hc : Rep P pr Γ F (lookupT ss) c tc .bool) (ht : truth F tc = some true)
    (hr : RepFlow P pr Γ F (y :: rest :: bs) (nullT :: ss) t τ) :
    RepFlow P pr Γ F ((.ite c y n :: rest) :: bs) ss t τ := by
  refine ⟨hr.1, fun ρ hρ hF hd v => ⟨fun hrun => ?_, fun hv => ?_⟩⟩
  · have h1 := truth_sound hF tc ht
    cases hrun with
    | ite_t _ h2 => rw [← envS_null] at h2; exact (hr.2 ρ hρ hF hd.null v).1 h2
    | ite_f h2 _ =>
      rw [lookupS_envS hd] at h2
      rw [(hc.2 ρ hρ hF _).1 h2] at h1; simp at h1
  · refine .ite_t (by rw [lookupS_envS hd]; exact (hc.2 ρ hρ hF _).2 (truth_sound hF tc ht)) ?_
    rw [← envS_null]; exact (hr.2 ρ hρ hF hd.null v).2 hv

theorem flow_ite_false (hc : Rep P pr Γ F (lookupT ss) c tc .bool) (ht : truth F tc = some false)
    (hr : RepFlow P pr Γ F (n :: rest :: bs) (nullT :: ss) t τ) :
    RepFlow P pr Γ F ((.ite c y n :: rest) :: bs) ss t τ := by
  refine ⟨hr.1, fun ρ hρ hF hd v => ⟨fun hrun => ?_, fun hv => ?_⟩⟩
  · have h1 := truth_sound hF tc ht
    cases hrun with
    | ite_t h2 _ =>
      rw [lookupS_envS hd] at h2
      rw [(hc.2 ρ hρ hF _).1 h2] at h1; simp at h1
    | ite_f _ h2 => rw [← envS_null] at h2; exact (hr.2 ρ hρ hF hd.null v).1 h2
  · refine .ite_f (by rw [lookupS_envS hd]; exact (hc.2 ρ hρ hF _).2 (truth_sound hF tc ht)) ?_
    rw [← envS_null]; exact (hr.2 ρ hρ hF hd.null v).2 hv

/-- An `if` with an unknown condition: both continuations, each assuming its
side of the condition, joined by a `conditional`. -/
theorem flow_ite (hc : Rep P pr Γ F (lookupT ss) c tc .bool)
    (hy : RepFlow P pr Γ (withFact F tc true) (y :: rest :: bs) (nullT :: ss) ty τ)
    (hn : RepFlow P pr Γ (withFact F tc false) (n :: rest :: bs) (nullT :: ss) tn τ) :
    RepFlow P pr Γ F ((.ite c y n :: rest) :: bs) ss (cond tc ty tn) τ := by
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF hd v => ⟨fun hrun => ?_, fun hv => ?_⟩⟩
  · obtain ⟨b, hb, _⟩ := hc.bool hρ hF
    rw [cond_sound hb]
    cases b
    · exact hn.1 ρ hρ (withFact_sound hF hb)
    · exact hy.1 ρ hρ (withFact_sound hF hb)
  · obtain ⟨b, hb, _⟩ := hc.bool hρ hF
    rw [cond_sound hb]
    cases hrun with
    | ite_t h1 h2 =>
      rw [lookupS_envS hd] at h1
      rw [(hc.2 ρ hρ hF _).1 h1] at hb; simp at hb; subst hb
      rw [← envS_null] at h2
      exact (hy.2 ρ hρ (withFact_sound hF ((hc.2 ρ hρ hF _).1 h1)) hd.null v).1 h2
    | ite_f h1 h2 =>
      rw [lookupS_envS hd] at h1
      rw [(hc.2 ρ hρ hF _).1 h1] at hb; simp at hb; subst hb
      rw [← envS_null] at h2
      exact (hn.2 ρ hρ (withFact_sound hF ((hc.2 ρ hρ hF _).1 h1)) hd.null v).1 h2
  · obtain ⟨b, hb, hev⟩ := hc.bool hρ hF
    rw [cond_sound hb] at hv
    rw [← lookupS_envS hd] at hev
    cases b
    · exact .ite_f hev (by rw [← envS_null]; exact (hn.2 ρ hρ (withFact_sound hF hb) hd.null v).2 hv)
    · exact .ite_t hev (by rw [← envS_null]; exact (hy.2 ρ hρ (withFact_sound hF hb) hd.null v).2 hv)

/-! ### Calls -/

theorem RepL.length : ∀ {es : List Ex} {ts : List Term} {τs : List Ty},
    RepL P pr Γ F σ es ts τs → es.length = ts.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by simp [RepL.length h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h
  | _ :: _, _ :: _, [], h => by simp [RepL] at h

/-- A call of a definition is its body reduced with the parameters bound to
the argument terms. -/
theorem rep_call (hf : P.fns f = some fn) (ha : RepL P pr Γ F σ es ts τs)
    (hl : fn.params.length = es.length)
    (hb : RepFlow P pr Γ F [fn.body] [nullT.updAll fn.params ts] t τ) :
    Rep P pr Γ F σ (.call f es) t τ := by
  refine ⟨hb.1, fun ρ hρ hF v => ?_⟩
  obtain ⟨vs, hvs, _, hev⟩ := RepL.sound ha hρ hF
  have hd := ScopesDef.single (xs := fn.params) hvs
  have henv : envS pr ρ [nullT.updAll fn.params ts] = [nullEnv.updAll fn.params vs] := by
    simp [envS, envOf_updAll hvs, envOf_null]
  have hlen : es.length = vs.length := (RepL.length ha).trans (denL_length hvs).symm
  constructor
  · intro he
    cases he with
    | call hf' hl' _ hr =>
      rw [hf] at hf'; simp at hf'; subst hf'
      have := (hev _).1 hl'; rw [hvs] at this; simp at this; subst this
      rw [← henv] at hr
      exact (hb.2 ρ hρ hF hd v).1 hr
  · intro hv
    exact .call hf ((hev vs).2 hvs) (by rw [hl, hlen]) (by rw [← henv]; exact (hb.2 ρ hρ hF hd v).2 hv)

/-! ### `filter`

Before reducing a `filter`, the kernel reduces the predicate's body for a
fresh variable of the item type with no facts (`FreshPred`): the predicate
then returns a boolean for every item. A list literal is then filtered item
by item (`filterCons`); any other list becomes a `filter` term. -/

def FreshPred (P : Prog) (pr : String → Val → Option Val) (Γ : List Ty) (f : String) (τ : Ty) : Prop :=
  ∃ fn p tp, P.fns f = some fn ∧ fn.params = [p] ∧
    RepFlow P pr (Γ ++ [τ]) [] [fn.body] [nullT.upd p (.var Γ.length τ)] tp .bool

def extendA (ρ : Asg) (k : Nat) (v : Val) : Asg := fun n => if n = k then v else ρ n

theorem TV.extendA (hρ : TV P Γ ρ) (hv : HasTy P.decls v τ) : TV P (Γ ++ [τ]) (extendA ρ Γ.length v) := by
  intro n σ hn
  show HasTy P.decls (if n = Γ.length then v else ρ n) σ
  split
  · rename_i h; subst h; simp at hn; subst hn; exact hv
  · rename_i h
    rw [List.getElem?_append_left (by
      rcases Nat.lt_or_ge n Γ.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_append_right hge] at hn
        have : n - Γ.length ≠ 0 := by omega
        simp [this] at hn)] at hn
    exact hρ n σ hn

theorem pred_total (hp : PredOK P pr) (hfp : FreshPred P pr Γ f τ) (hρ : TV P Γ ρ)
    (hv : HasTy P.decls v τ) : ∃ b, pr f v = some (.bool b) := by
  obtain ⟨fn, p, tp, hf, hps, hr⟩ := hfp
  have hρ' := TV.extendA hρ hv
  obtain ⟨w, hw, hτ⟩ := hr.1 _ hρ' (by intro q hq; simp at hq)
  obtain ⟨b, rfl⟩ := HasTy.bool_inv hτ
  have hd : ScopesDef pr (extendA ρ Γ.length v) [nullT.upd p (.var Γ.length τ)] := by
    intro s hs y u hy
    simp at hs; subst hs
    simp only [TEnv.upd] at hy
    split at hy
    · simp at hy; subst hy; exact ⟨_, rfl⟩
    · simp [nullT] at hy
  have hrun := (hr.2 _ hρ' (by intro q hq; simp at hq) hd _).2 hw
  have henv : envS pr (extendA ρ Γ.length v) [nullT.upd p (.var Γ.length τ)] = [nullEnv.upd p v] := by
    simp [envS, envOf_upd (show den pr (extendA ρ Γ.length v) (.var Γ.length τ) = some v by
      simp [den, extendA]), envOf_null]
  rw [henv] at hrun
  exact ⟨b, (hp f v _).2 ⟨fn, p, hf, hps, hrun⟩⟩

def FiltRep (P : Prog) (pr : String → Val → Option Val) (Γ : List Ty) (F : Facts) (f : String) (lt t : Term) : Prop :=
  ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∀ a xs ys, den pr ρ lt = some a → a.toList = some xs →
    filterSem (pr f) xs = some ys → den pr ρ t = some (Val.ofList ys)

theorem filt_nil : FiltRep P pr Γ F f .nil .nil := by
  intro ρ _ _ a xs ys ha hxs hys
  rw [den_nil] at ha; subst ha
  simp [Val.toList] at hxs; subst hxs
  simp [filterSem] at hys; subst hys; rfl

theorem filt_op : FiltRep P pr Γ F f lt (.filt f lt) := by
  intro ρ _ _ a xs ys ha hxs hys
  simp [den, ha, hxs, hys]

/-- A list cell: the predicate's body reduced on the item term, under the
facts in force. -/
theorem filt_cons (hp : PredOK P pr) (hf : P.fns f = some fn) (hps : fn.params = [p])
    (hc : RepFlow P pr Γ F [fn.body] [nullT.upd p h] tc .bool) (ht : FiltRep P pr Γ F f tl t') :
    FiltRep P pr Γ F f (.cons h tl) (filterCons F tc h t') := by
  intro ρ hρ hF a xs ys ha hxs hys
  obtain ⟨v, a', hv, ha', rfl⟩ := (den_cons pr).1 ha
  simp [Val.toList] at hxs
  obtain ⟨xs', hxs', rfl⟩ := hxs
  simp only [filterSem] at hys
  cases hpv : pr f v <;> cases hs : filterSem (pr f) xs' <;> rw [hpv, hs] at hys <;> try simp at hys
  rename_i c ys'
  have hd : ScopesDef pr ρ [nullT.upd p h] := by
    intro s hs' y u hy
    simp at hs'; subst hs'
    simp only [TEnv.upd] at hy
    split at hy
    · simp at hy; subst hy; exact ⟨v, hv⟩
    · simp [nullT] at hy
  obtain ⟨w, hw, hτ⟩ := hc.1 ρ hρ hF
  obtain ⟨b, rfl⟩ := HasTy.bool_inv hτ
  have hrun := (hc.2 ρ hρ hF hd _).2 hw
  have henv : envS pr ρ [nullT.upd p h] = [nullEnv.upd p v] := by
    simp [envS, envOf_upd hv, envOf_null]
  rw [henv] at hrun
  have hpb := (hp f v _).2 ⟨fn, p, hf, hps, hrun⟩
  rw [hpv] at hpb; simp at hpb; subst hpb
  have htail := ht ρ hρ hF a' xs' ys' ha' hxs' hs
  rw [filterCons_sound hF hw hv htail]
  cases b <;> simp at hys <;> subst hys <;> rfl

theorem filterSem_total (hp : ∀ x ∈ xs, ∃ b, p x = some (.bool b)) :
    ∃ ys, filterSem p xs = some ys ∧ ∀ y ∈ ys, y ∈ xs := by
  induction xs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨ys, hys, hsub⟩ := ih (fun y hy => hp y (by simp [hy]))
    obtain ⟨b, hb⟩ := hp x (by simp)
    cases b
    · exact ⟨ys, by simp [filterSem, hb, hys], fun y hy => by simp [hsub y hy]⟩
    · refine ⟨x :: ys, by simp [filterSem, hb, hys], fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · simp
      · simp [hsub y hy]

theorem rep_filter (hp : PredOK P pr) (h : Rep P pr Γ F σ e lt (.list τ))
    (hfp : FreshPred P pr Γ f τ) (ht : FiltRep P pr Γ F f lt t) :
    Rep P pr Γ F σ (.filter e f) t (.list τ) := by
  have key : ∀ ρ, TV P Γ ρ → SatF pr ρ F → ∃ a xs ys, den pr ρ lt = some a ∧ a.toList = some xs ∧
      filterSem (pr f) xs = some ys ∧ (∀ y ∈ ys, HasTy P.decls y τ) ∧
      den pr ρ t = some (Val.ofList ys) ∧ Ev P (envOf pr σ ρ) e a := by
    intro ρ hρ hF
    obtain ⟨a, ha, hty, hev⟩ := h.val hρ hF
    obtain ⟨xs, hxs⟩ := HasTy.list_toList hty
    have hitems := HasTy.toList hty hxs
    obtain ⟨ys, hys, hsub⟩ := filterSem_total (p := pr f) (xs := xs)
      (fun x hx => pred_total hp hfp hρ (hitems x hx))
    exact ⟨a, xs, ys, ha, hxs, hys, fun y hy => hitems y (hsub y hy),
      ht ρ hρ hF a xs ys ha hxs hys, hev⟩
  refine ⟨fun ρ hρ hF => ?_, fun ρ hρ hF v => ⟨fun hev => ?_, fun hd => ?_⟩⟩
  · obtain ⟨_, _, ys, _, _, _, hty, hd, _⟩ := key ρ hρ hF
    exact ⟨_, hd, HasTy.ofList hty⟩
  · obtain ⟨a, xs, ys, _, hxs, hys, _, hd, hea⟩ := key ρ hρ hF
    cases hev with
    | filter h1 h2 h3 =>
      have := Ev.det h1 hea; subst this
      rw [hxs] at h2; simp at h2; subst h2
      rw [(FEv_iff hp _).1 h3] at hys; simp at hys; subst hys; exact hd
  · obtain ⟨a, xs, ys, _, hxs, hys, _, hd', hea⟩ := key ρ hρ hF
    rw [hd'] at hd; simp at hd; subst hd
    exact .filter hea hxs ((FEv_iff hp _).2 hys)

end

end KernelRules

namespace KernelRules

/-! ## Proofs and laws

`prove` runs a law's proof with a context: the binders' terms `σ`, facts
`F`, equations `E`, and the induction hypothesis. `Hold` says the context's
claim: for every typed valuation that satisfies the facts, the equations and
the induction hypothesis, the goal evaluates to `true`.

The goal is evaluated with the law's binders `N` only (`restrict`). The
kernel reduces it in its whole environment, which also holds case-field
names; the two agree because a field may not shadow a binder (E206), a
constant (E206) or a function (E202 at the call), and a well-typed goal
names nothing else.

Case splits extend the valuation with the constructor's fields at the next
variable indices. Terms made before a split only name earlier variables
(`within`), so the extension leaves their values alone. -/

mutual
def Term.within (k : Nat) : Term → Bool
  | .var n _ => decide (n < k)
  | .int _ => true
  | .bool _ => true
  | .str _ => true
  | .tup ts => Term.withinL k ts
  | .nil => true
  | .cons a b => Term.within k a && Term.within k b
  | .ch _ ts => Term.withinL k ts
  | .op _ ts => Term.withinL k ts
  | .and a b => Term.within k a && Term.within k b
  | .or a b => Term.within k a && Term.within k b
  | .filt _ t => Term.within k t
  | .ite c y n => Term.within k c && Term.within k y && Term.within k n
def Term.withinL (k : Nat) : List Term → Bool
  | [] => true
  | t :: ts => Term.within k t && Term.withinL k ts
end

def Agree (k : Nat) (ρ ρ' : Asg) : Prop := ∀ n, n < k → ρ n = ρ' n

section
variable {pr : String → Val → Option Val}

mutual
theorem den_below (h : Agree k ρ ρ') : ∀ t : Term, t.within k = true → den pr ρ t = den pr ρ' t
  | .var n _, hb => by simp [Term.within] at hb; simp [den, h n hb]
  | .int _, _ => by simp [den]
  | .bool _, _ => by simp [den]
  | .str _, _ => by simp [den]
  | .tup ts, hb => by simp only [Term.within] at hb; simp only [den]; rw [denL_below h ts hb]
  | .nil, _ => by simp [den]
  | .cons a b, hb => by
      simp only [Term.within, Bool.and_eq_true] at hb
      simp only [den]; rw [den_below h a hb.1, den_below h b hb.2]
  | .ch _ ts, hb => by simp only [Term.within] at hb; simp only [den]; rw [denL_below h ts hb]
  | .op _ ts, hb => by simp only [Term.within] at hb; simp only [den]; rw [denL_below h ts hb]
  | .and a b, hb => by
      simp only [Term.within, Bool.and_eq_true] at hb
      simp only [den]; rw [den_below h a hb.1, den_below h b hb.2]
  | .or a b, hb => by
      simp only [Term.within, Bool.and_eq_true] at hb
      simp only [den]; rw [den_below h a hb.1, den_below h b hb.2]
  | .filt _ t, hb => by simp only [Term.within] at hb; simp only [den]; rw [den_below h t hb]
  | .ite c y n, hb => by
      simp only [Term.within, Bool.and_eq_true] at hb
      simp only [den]; rw [den_below h c hb.1.1, den_below h y hb.1.2, den_below h n hb.2]
theorem denL_below (h : Agree k ρ ρ') : ∀ ts : List Term, Term.withinL k ts = true →
    denL pr ρ ts = denL pr ρ' ts
  | [], _ => by simp [denL]
  | t :: ts, hb => by
      simp only [Term.withinL, Bool.and_eq_true] at hb
      simp only [denL]; rw [den_below h t hb.1, denL_below h ts hb.2]
end

def FBelow (k : Nat) (F : Facts) : Prop := ∀ p ∈ F, p.1.within k = true
def EBelow (k : Nat) (E : Eqns) : Prop := ∀ p ∈ E, p.1.within k = true ∧ p.2.within k = true
def SBelow (k : Nat) (N : List String) (σ : TEnv) : Prop :=
  ∀ y ∈ N, ∀ t, σ y = some t → t.within k = true

theorem SatF.agree (hb : FBelow k F) (h : Agree k ρ ρ') (hF : SatF pr ρ F) : SatF pr ρ' F := by
  intro p hp; rw [← den_below h p.1 (hb p hp)]; exact hF p hp

theorem SatE.agree (hb : EBelow k E) (h : Agree k ρ ρ') (hE : SatE pr ρ E) : SatE pr ρ' E := by
  intro p hp; rw [← den_below h p.1 (hb p hp).1, ← den_below h p.2 (hb p hp).2]; exact hE p hp

end

def restrict (N : List String) (σ : TEnv) : TEnv := fun x => if x ∈ N then σ x else none

theorem envOf_restrict_agree {pr : String → Val → Option Val} (hb : SBelow k N σ) (h : Agree k ρ ρ') :
    envOf pr (restrict N σ) ρ = envOf pr (restrict N σ) ρ' := by
  funext y
  simp only [envOf, restrict]
  by_cases hy : y ∈ N
  · simp only [hy, ↓reduceIte]
    cases hs : σ y with
    | none => rfl
    | some t => exact den_below h t (hb y hy t hs)
  · simp [hy]

/-- The induction hypothesis: the goal holds when the induction binder `x`
takes the value of a smaller term, with the other binders as in `σ0`. -/
structure IHyp where
  x : String
  σ0 : TEnv
  smaller : List Term

section
variable (P : Prog) (pr : String → Val → Option Val)

def IHOk (N : List String) (G : Ex) : Option IHyp → Asg → Prop
  | none, _ => True
  | some h, ρ => ∀ t ∈ h.smaller, ∀ v, den pr ρ t = some v →
      Ev P ((envOf pr (restrict N h.σ0) ρ).upd h.x v) G (.bool true)

def Hold (N : List String) (G : Ex) (ih : Option IHyp) (Γ : List Ty) (F : Facts) (E : Eqns)
    (σ : TEnv) : Prop :=
  ∀ ρ, TV P Γ ρ → IHOk P pr N G ih ρ → SatF pr ρ F → SatE pr ρ E →
    Ev P (envOf pr (restrict N σ) ρ) G (.bool true)

/-- A law holds: its goal is `true` for every typed value of its binders. -/
def ValidLaw (xs : List String) (τs : List Ty) (G : Ex) : Prop :=
  ∀ vs, HasTys P.decls vs τs → Ev P (nullEnv.updAll xs vs) G (.bool true)

end

def IHBelow (k : Nat) (N : List String) : Option IHyp → Prop
  | none => True
  | some h => (∀ t ∈ h.smaller, t.within k = true) ∧ SBelow k N h.σ0

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem IHOk.agree (hb : IHBelow k N ih) (h : Agree k ρ ρ') (hi : IHOk P pr N G ih ρ) :
    IHOk P pr N G ih ρ' := by
  cases ih with
  | none => trivial
  | some ih =>
    simp only [IHBelow] at hb
    simp only [IHOk] at hi ⊢
    intro t ht v hv
    rw [← den_below h t (hb.1 t ht)] at hv
    rw [← envOf_restrict_agree hb.2 h]
    exact hi t ht v hv

/-! ### Closing and steps -/

theorem eqn_of_true (h : den pr ρ (.op .eq [l, r]) = some (.bool true)) :
    ∃ v, den pr ρ l = some v ∧ den pr ρ r = some v := by
  obtain ⟨a, b, ha, hb, hv⟩ := den_eq_some pr h
  simp at hv; subst hv; exact ⟨a, ha, hb⟩

/-- `done`, or the end of a proof: the goal reduces to a term that `proves`
shows true. -/
theorem hold_close (h : Rep P pr Γ F (restrict N σ) G tg .bool) (hp : proves E n F tg = true) :
    Hold P pr N G ih Γ F E σ := by
  intro ρ hρ _ hF hE
  obtain ⟨v, hv, _, hev⟩ := h.val hρ hF
  have := proves_sound hE n F tg hF hp hv
  subst this; exact hev

/-- A step `a == b`: its reduced equality is shown true and becomes an
equation. -/
theorem hold_step (hg : Good P pr Γ F (.op .eq [l, r]) .bool)
    (hp : proves E n F (.op .eq [l, r]) = true)
    (h : Hold P pr N G ih Γ F (E ++ [(l, r)]) σ) : Hold P pr N G ih Γ F E σ := by
  intro ρ hρ hi hF hE
  obtain ⟨v, hv, _⟩ := hg ρ hρ hF
  have := proves_sound hE n F _ hF hp hv
  subst this
  exact h ρ hρ hi hF (SatE.append pr hE (eqn_of_true hv))

/-- A lemma: an established law, its goal reduced with its binders bound to
the argument terms, gives an equation. -/
theorem hold_lemma (hL : ValidLaw P xs τs GL) (ha : RepL P pr Γ F σa args ts τs)
    (hG : Rep P pr Γ F (nullT.updAll xs ts) GL (.op .eq [l, r]) .bool)
    (h : Hold P pr N G ih Γ F (E ++ [(l, r)]) σ) : Hold P pr N G ih Γ F E σ := by
  intro ρ hρ hi hF hE
  obtain ⟨vs, hvs, hty, _⟩ := RepL.sound ha hρ hF
  have hev := hL vs hty
  rw [← envOf_null (pr := pr) (ρ := ρ), ← envOf_updAll hvs] at hev
  have := (hG.2 ρ hρ hF _).1 hev
  exact h ρ hρ hi hF (SatE.append pr hE (eqn_of_true this))

/-- `ih(t)`: the goal reduced with the induction binder bound to a smaller
term gives an equation. -/
theorem hold_ih (hxN : x ∈ N) (ht : t ∈ sm) (htg : Good P pr Γ F t τ)
    (hG : Rep P pr Γ F (restrict N (σ0.upd x t)) G (.op .eq [l, r]) .bool)
    (h : Hold P pr N G (some ⟨x, σ0, sm⟩) Γ F (E ++ [(l, r)]) σ) :
    Hold P pr N G (some ⟨x, σ0, sm⟩) Γ F E σ := by
  intro ρ hρ hi hF hE
  obtain ⟨w, hw, _⟩ := htg ρ hρ hF
  have hi' := hi
  simp only [IHOk] at hi'
  have hev := hi' t ht w hw
  have henv : envOf pr (restrict N (σ0.upd x t)) ρ = (envOf pr (restrict N σ0) ρ).upd x w := by
    funext y
    simp only [envOf, restrict, TEnv.upd, Env.upd]
    by_cases hyx : y = x
    · subst hyx; simp [hxN, hw]
    · simp [hyx]
  rw [← henv] at hev
  have := (hG.2 ρ hρ hF _).1 hev
  exact h ρ hρ hi hF (SatE.append pr hE (eqn_of_true this))

/-- Boolean `case` branches: each guard not known false is proved with its
guard as a fact; some guard is known true, or one guard is the `not` of
another. -/
theorem hold_bool_cases (cs : List Term) (hg : ∀ c ∈ cs, Good P pr Γ F c .bool)
    (hb : ∀ c ∈ cs, truth F c ≠ some false → Hold P pr N G ih Γ (withFact F c true) E σ)
    (hcov : ∃ c ∈ cs, truth F c = some true ∨ notT F c ∈ cs) : Hold P pr N G ih Γ F E σ := by
  intro ρ hρ hi hF hE
  obtain ⟨c, hc, hcv⟩ := hcov
  have use : ∀ d ∈ cs, den pr ρ d = some (.bool true) →
      Ev P (envOf pr (restrict N σ) ρ) G (.bool true) := by
    intro d hd hdv
    have hne : truth F d ≠ some false := by
      intro hf; rw [truth_sound hF d hf] at hdv; simp at hdv
    exact hb d hd hne ρ hρ hi (withFact_sound hF hdv) hE
  rcases hcv with ht | hn
  · exact use c hc (truth_sound hF c ht)
  · obtain ⟨v, hv, hty⟩ := hg c hc ρ hρ hF
    obtain ⟨b, rfl⟩ := HasTy.bool_inv hty
    cases b
    · exact use _ hn (by simpa using notT_sound hF hv)
    · exact use c hc hv

end

/-! ### Constructor splits

`ctorsOf` lists a type's constructors as `constructors` does (`bool` and
`opt` are not inductive); `caseRepl` is the term that replaces the split
variable in a branch, with the facts the branch adds. -/

def ctorsOf (D : Decls) (ind : Bool) : Ty → Option (List (String × List Ty))
  | .int => some [("zero", []), ("positive", [.int]), ("negative", [.int])]
  | .bool => if ind then none else some [("true", []), ("false", [])]
  | .list τ => some [("nil", []), ("cons", [τ, .list τ])]
  | .opt τ => if ind then none else some [("none", []), ("some", [τ])]
  | .named T => D T
  | _ => none

def ltFact (a b : Term) : Facts := [(.op .lt [a, b], false)]

def caseRepl (F : Facts) : Ty → String → List Term → Option (Facts × Term)
  | .int, "zero", [] => some ([], .int 0)
  | .int, "positive", [p] =>
    (arith (F ++ ltFact p (.int 0)) .add p (.int 1)).map (fun r => (ltFact p (.int 0), r))
  | .int, "negative", [p] =>
    (arith (F ++ ltFact (.int 0) p) .sub p (.int 1)).map (fun r => (ltFact (.int 0) p, r))
  | .bool, "true", [] => some ([], .bool true)
  | .bool, "false", [] => some ([], .bool false)
  | .list _, "nil", [] => some ([], .nil)
  | .list _, "cons", [h, t] => some ([], .cons h t)
  | .opt _, g, ps => some ([], .ch g ps)
  | .named _, g, ps => some ([], .ch g ps)
  | _, _, _ => none

/-- The fields' fresh variables. -/
def varsFrom (k : Nat) : List Ty → List Term
  | [] => []
  | τ :: τs => .var k τ :: varsFrom (k + 1) τs

/-- The fields of the split variable's own type: the induction's smaller
terms. -/
def smallerOf (k : Nat) (τ : Ty) : List Ty → List Term
  | [] => []
  | τ' :: τs => (if τ' = τ then [.var k τ'] else []) ++ smallerOf (k + 1) τ τs

def extendL (ρ : Asg) (k : Nat) (ws : List Val) : Asg :=
  fun n => if k ≤ n then (ws[n - k]?).getD (ρ n) else ρ n

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem extendL_agree : Agree k ρ (extendL ρ k ws) := by
  intro n hn
  have : ¬ k ≤ n := by omega
  simp [extendL, this]

theorem extendL_at (h : ws[i]? = some w) : extendL ρ k ws (k + i) = w := by
  simp [extendL, h]

theorem denL_varsFrom : ∀ (fs : List Ty) (i : Nat), i + fs.length = ws.length →
    denL pr (extendL ρ k ws) (varsFrom (k + i) fs) = some (ws.drop i)
  | [], i, h => by simp at h; simp [varsFrom, denL, h]
  | τ :: fs, i, h => by
      have hi : i < ws.length := by simp at h; omega
      have ih := denL_varsFrom (ws := ws) (ρ := ρ) (k := k) fs (i + 1) (by simp at h ⊢; omega)
      rw [show k + (i + 1) = k + i + 1 by omega] at ih
      simp only [varsFrom]
      refine (denL_cons pr).2 ⟨ws[i], ws.drop (i + 1), ?_, ih, List.drop_eq_getElem_cons hi⟩
      simp [den, extendL_at (List.getElem?_eq_getElem hi)]

theorem smallerOf_spec : ∀ {k : Nat} {fs : List Ty} {t : Term}, t ∈ smallerOf k τ fs →
    ∃ j, t = .var (k + j) τ ∧ fs[j]? = some τ
  | _, [], _, h => by simp [smallerOf] at h
  | k, τ' :: fs, t, h => by
      simp only [smallerOf, List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i he; subst he; simp at h; subst h; exact ⟨0, rfl, rfl⟩
        · simp at h
      · obtain ⟨j, rfl, hj⟩ := smallerOf_spec h
        exact ⟨j + 1, by congr 1; omega, by simpa using hj⟩

theorem TV.extendL (hρ : TV P Γ ρ) (hws : HasTys P.decls ws fs) :
    TV P (Γ ++ fs) (extendL ρ Γ.length ws) := by
  intro n σ hn
  by_cases hlt : n < Γ.length
  · rw [List.getElem?_append_left hlt] at hn
    rw [← extendL_agree n hlt]
    exact hρ n σ hn
  · have hge : Γ.length ≤ n := by omega
    rw [List.getElem?_append_right hge] at hn
    obtain ⟨hf, _⟩ := List.getElem?_eq_some_iff.1 hn
    have hi : n - Γ.length < ws.length := by rw [hws.1]; exact hf
    have hw : ws[n - Γ.length]? = some ws[n - Γ.length] := List.getElem?_eq_getElem hi
    have hval : KernelRules.extendL ρ Γ.length ws n = ws[n - Γ.length] := by
      have := extendL_at (ρ := ρ) (k := Γ.length) hw
      rwa [show Γ.length + (n - Γ.length) = n by omega] at this
    rw [hval]
    exact HasTys.get hws hw hn

theorem TV.prefix (h : TV P (Γ ++ fs) ρ) : TV P Γ ρ := by
  intro n σ hn
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.1 hn
  exact h n σ (by rw [List.getElem?_append_left hlt]; exact hn)

theorem Ty.list_ne (t : Ty) : t ≠ .list t := by
  intro h; have := congrArg sizeOf h; simp at this <;> omega

theorem Ty.opt_ne (t : Ty) : t ≠ .opt t := by
  intro h; have := congrArg sizeOf h; simp at this <;> omega

theorem lookupV_mem : ∀ {cs : List (String × List Ty)}, lookupV cs g = some fs → (g, fs) ∈ cs
  | [], h => by simp [lookupV] at h
  | (g', fs') :: cs, h => by
      simp only [lookupV] at h
      split at h
      · rename_i he; subst he; simp at h; subst h; simp
      · simp [lookupV_mem h]

theorem updAll_not_mem : ∀ {xs : List String} {ts : List Term} {σ : TEnv}, y ∉ xs →
    (σ.updAll xs ts) y = σ y
  | [], ts, σ, _ => by cases ts <;> rfl
  | _ :: _, [], _, _ => rfl
  | x :: xs, t :: ts, σ, h => by
      simp only [List.mem_cons, not_or] at h
      simp only [TEnv.updAll]
      rw [updAll_not_mem h.2]
      simp [TEnv.upd, h.1]

/-- Every typed value is some constructor of its type: its fields extend
the valuation, the branch's facts hold, the replacement term has the value,
and the induction's smaller terms have smaller values of the same type. -/
theorem cover (hct : ctorsOf D ind τ = some cs) (hv : HasTy D v τ)
    (hF : ∀ ws, SatF pr (extendL ρ k ws) F) :
    ∃ g fs ws, (g, fs) ∈ cs ∧ HasTys D ws fs ∧ ∀ facts repl,
      caseRepl F τ g (varsFrom k fs) = some (facts, repl) →
      SatF pr (extendL ρ k ws) (F ++ facts) ∧ den pr (extendL ρ k ws) repl = some v ∧
      ∀ t ∈ smallerOf k τ fs, ∃ w, den pr (extendL ρ k ws) t = some w ∧ HasTy D w τ ∧
        w.size < v.size := by
  cases hv with
  | @int n =>
    simp [ctorsOf] at hct; subst hct
    rcases Int.lt_trichotomy n 0 with hn | hn | hn
    · refine ⟨"negative", [.int], [.int (n + 1)], by simp, HasTys.cons_iff.2 ⟨.int, HasTys.nil⟩, ?_⟩
      intro facts repl h
      have hd : den pr (extendL ρ k [.int (n + 1)]) (.var k .int) = some (.int (n + 1)) := by
        simp [den, extendL]
      simp only [varsFrom, caseRepl] at h
      obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      have hfact : SatF pr (extendL ρ k [.int (n + 1)]) (ltFact (.int 0) (.var k .int)) := by
        intro p hp
        simp [ltFact] at hp; subst hp
        show den pr _ (.op .lt [.int 0, .var k .int]) = some (.bool false)
        rw [den_lt pr (den_int.2 rfl) hd]; simp; omega
      have hFF := SatF.append pr (hF _) hfact
      refine ⟨hFF, ?_, ?_⟩
      · obtain ⟨z, hz, hdz⟩ := arith_sound hFF (.var k .int) (y := 1) hd (by simp [den]) hr
        simp [aSem] at hz; subst hz; simpa using hdz
      · intro t ht
        simp [smallerOf] at ht; subst ht
        exact ⟨_, hd, .int, by simp [Val.size]; omega⟩
    · subst hn
      refine ⟨"zero", [], [], by simp, HasTys.nil, ?_⟩
      intro facts repl h
      simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hF [], by simp [den], by simp [smallerOf]⟩
    · refine ⟨"positive", [.int], [.int (n - 1)], by simp, HasTys.cons_iff.2 ⟨.int, HasTys.nil⟩, ?_⟩
      intro facts repl h
      have hd : den pr (extendL ρ k [.int (n - 1)]) (.var k .int) = some (.int (n - 1)) := by
        simp [den, extendL]
      simp only [varsFrom, caseRepl] at h
      obtain ⟨r, hr, hfr⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr
      have hfact : SatF pr (extendL ρ k [.int (n - 1)]) (ltFact (.var k .int) (.int 0)) := by
        intro p hp
        simp [ltFact] at hp; subst hp
        show den pr _ (.op .lt [.var k .int, .int 0]) = some (.bool false)
        rw [den_lt pr hd (den_int.2 rfl)]; simp; omega
      have hFF := SatF.append pr (hF _) hfact
      refine ⟨hFF, ?_, ?_⟩
      · obtain ⟨z, hz, hdz⟩ := arith_sound hFF (.var k .int) (y := 1) hd (by simp [den]) hr
        simp [aSem] at hz; subst hz; simpa using hdz
      · intro t ht
        simp [smallerOf] at ht; subst ht
        exact ⟨_, hd, .int, by simp [Val.size]; omega⟩
  | @bool b =>
    cases ind <;> simp [ctorsOf] at hct
    subst hct
    cases b
    · refine ⟨"false", [], [], by simp, HasTys.nil, ?_⟩
      intro facts repl h
      simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hF [], by simp [den], by simp [smallerOf]⟩
    · refine ⟨"true", [], [], by simp, HasTys.nil, ?_⟩
      intro facts repl h
      simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hF [], by simp [den], by simp [smallerOf]⟩
  | str => simp [ctorsOf] at hct
  | @nil t =>
    simp [ctorsOf] at hct; subst hct
    refine ⟨"nil", [], [], by simp, HasTys.nil, ?_⟩
    intro facts repl h
    simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hF [], by simp [den], by simp [smallerOf]⟩
  | @cons h t tl hh htl =>
    simp [ctorsOf] at hct; subst hct
    refine ⟨"cons", [t, .list t], [h, tl], by simp,
      HasTys.cons_iff.2 ⟨hh, HasTys.cons_iff.2 ⟨htl, HasTys.nil⟩⟩, ?_⟩
    intro facts repl hr
    simp [varsFrom, caseRepl] at hr; obtain ⟨rfl, rfl⟩ := hr
    have h0 : den pr (extendL ρ k [h, tl]) (.var k t) = some h := by simp [den, extendL]
    have h1 : den pr (extendL ρ k [h, tl]) (.var (k + 1) (.list t)) = some tl := by
      simp [den, extendL]
    refine ⟨by simpa using hF _, (den_cons pr).2 ⟨_, _, h0, h1, rfl⟩, ?_⟩
    intro u hu
    simp [smallerOf, Ty.list_ne] at hu; subst hu
    exact ⟨tl, h1, htl, by simp [Val.size]; omega⟩
  | @optNone t =>
    cases ind <;> simp [ctorsOf] at hct
    subst hct
    refine ⟨"none", [], [], by simp, HasTys.nil, ?_⟩
    intro facts repl h
    simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simpa using hF [], by simp [den, denL], by simp [smallerOf]⟩
  | @optSome w t hw =>
    cases ind <;> simp [ctorsOf] at hct
    subst hct
    refine ⟨"some", [t], [w], by simp, HasTys.cons_iff.2 ⟨hw, HasTys.nil⟩, ?_⟩
    intro facts repl h
    simp [varsFrom, caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨by simpa using hF _, by simp [den, denL, extendL], ?_⟩
    intro u hu
    simp [smallerOf, Ty.opt_ne] at hu
  | tup => simp [ctorsOf] at hct
  | @ch T cs' tag fs vs hD hl hlen hall =>
    simp only [ctorsOf] at hct
    rw [hD] at hct; simp at hct; subst hct
    refine ⟨tag, fs, vs, lookupV_mem hl, ⟨hlen, hall⟩, ?_⟩
    intro facts repl h
    simp [caseRepl] at h; obtain ⟨rfl, rfl⟩ := h
    have hd : denL pr (extendL ρ k vs) (varsFrom k fs) = some vs := by
      simpa using denL_varsFrom (pr := pr) (ρ := ρ) (k := k) (ws := vs) fs 0 (by simp [hlen])
    refine ⟨by simpa using hF vs, by simp [den, hd], ?_⟩
    intro t ht
    obtain ⟨j, rfl, hj⟩ := smallerOf_spec ht
    obtain ⟨hjf, _⟩ := List.getElem?_eq_some_iff.1 hj
    have hjl : j < vs.length := by rw [hlen]; exact hjf
    have hw : vs[j]? = some vs[j] := List.getElem?_eq_getElem hjl
    refine ⟨vs[j], by simp [den, extendL_at hw], HasTys.get ⟨hlen, hall⟩ hw hj, ?_⟩
    have := Val.size_mem (List.getElem_mem hjl)
    simp [Val.size]; omega

/-- One branch of a split on `x` at type `τ`: fresh field names (not
binders), the replacement, and the branch's claim. -/
def Branch (P : Prog) (pr : String → Val → Option Val) (N : List String) (G : Ex)
    (ih : Option IHyp) (Γ : List Ty) (F : Facts) (E : Eqns) (σ : TEnv) (x : String) (τ : Ty)
    (g : String) (fs : List Ty) : Prop :=
  ∃ names facts repl, names.length = fs.length ∧ (∀ y ∈ names, y ∉ N) ∧
    caseRepl F τ g (varsFrom Γ.length fs) = some (facts, repl) ∧
    Hold P pr N G ih (Γ ++ fs) (F ++ facts) E
      ((σ.updAll names (varsFrom Γ.length fs)).upd x repl)

/-- `cases x`: a branch for every constructor of `x`'s type. -/
theorem hold_cases (hx : σ x = some (.var X τ)) (hX : Γ[X]? = some τ)
    (hct : ctorsOf P.decls false τ = some cs)
    (hbF : FBelow Γ.length F) (hbE : EBelow Γ.length E) (hbS : SBelow Γ.length N σ)
    (hbI : IHBelow Γ.length N ih)
    (hbr : ∀ g fs, (g, fs) ∈ cs → Branch P pr N G ih Γ F E σ x τ g fs) :
    Hold P pr N G ih Γ F E σ := by
  intro ρ hρ hi hF hE
  have hv : HasTy P.decls (ρ X) τ := hρ X τ hX
  obtain ⟨g, fs, ws, hmem, hws, hk⟩ := cover (pr := pr) (ρ := ρ) (k := Γ.length) hct hv
    (fun _ => SatF.agree hbF extendL_agree hF)
  obtain ⟨names, facts, repl, _, hfresh, hrepl, hold⟩ := hbr g fs hmem
  obtain ⟨hF', hrv, _⟩ := hk facts repl hrepl
  have hag : Agree Γ.length ρ (extendL ρ Γ.length ws) := extendL_agree
  have := hold _ (TV.extendL hρ hws) (IHOk.agree hbI hag hi) hF' (SatE.agree hbE hag hE)
  have henv : envOf pr (restrict N ((σ.updAll names (varsFrom Γ.length fs)).upd x repl))
      (extendL ρ Γ.length ws) = envOf pr (restrict N σ) ρ := by
    funext y
    simp only [envOf, restrict, TEnv.upd]
    by_cases hy : y ∈ N
    · simp only [hy, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp [hx, hrv, den]
      · simp only [hyx, ↓reduceIte]
        rw [updAll_not_mem (fun hn => hfresh y hn hy)]
        cases hs : σ y with
        | none => rfl
        | some t => exact (den_below hag t (hbS y hy t hs)).symm
    · simp [hy]
  rw [henv] at this; exact this

/-- `cases induction x`: as `cases`, with the hypothesis that the goal holds
for the fields of `x`'s own type. -/
theorem hold_induct (hx : σ x = some (.var X τ)) (hxN : x ∈ N) (hX : Γ[X]? = some τ)
    (hct : ctorsOf P.decls true τ = some cs)
    (hbF : FBelow Γ.length F) (hbE : EBelow Γ.length E) (hbS : SBelow Γ.length N σ)
    (hbr : ∀ g fs, (g, fs) ∈ cs →
      Branch P pr N G (some ⟨x, σ, smallerOf Γ.length τ fs⟩) Γ F E σ x τ g fs) :
    Hold P pr N G none Γ F E σ := by
  have key : ∀ m (n : Val), n.size < m → ∀ ρ, TV P Γ ρ → SatF pr ρ F → SatE pr ρ E →
      HasTy P.decls n τ → Ev P ((envOf pr (restrict N σ) ρ).upd x n) G (.bool true) := by
    intro m
    induction m with
    | zero => intro n hn; exact absurd hn (Nat.not_lt_zero _)
    | succ m ihm =>
      intro n hn ρ hρ hF hE hv
      obtain ⟨g, fs, ws, hmem, hws, hk⟩ := cover (pr := pr) (ρ := ρ) (k := Γ.length) hct hv
        (fun _ => SatF.agree hbF extendL_agree hF)
      obtain ⟨names, facts, repl, _, hfresh, hrepl, hold⟩ := hbr g fs hmem
      obtain ⟨hF', hrv, hsm⟩ := hk facts repl hrepl
      have hag : Agree Γ.length ρ (extendL ρ Γ.length ws) := extendL_agree
      have hρ' := TV.extendL hρ hws
      have hFa := SatF.agree hbF hag hF
      have hEa := SatE.agree hbE hag hE
      have hi : IHOk P pr N G (some ⟨x, σ, smallerOf Γ.length τ fs⟩) (extendL ρ Γ.length ws) := by
        simp only [IHOk]
        intro t ht w hw
        obtain ⟨w', hw', hty, hlt⟩ := hsm t ht
        rw [hw] at hw'; cases hw'
        exact ihm w (by omega) _ hρ'.prefix hFa hEa hty
      have := hold _ hρ' hi hF' hEa
      have henv : envOf pr (restrict N ((σ.updAll names (varsFrom Γ.length fs)).upd x repl))
          (extendL ρ Γ.length ws) = (envOf pr (restrict N σ) ρ).upd x n := by
        funext y
        simp only [envOf, restrict, TEnv.upd, Env.upd]
        by_cases hy : y ∈ N
        · by_cases hyx : y = x
          · subst hyx; simp [hy, hrv]
          · simp only [hy, hyx, ↓reduceIte]
            rw [updAll_not_mem (fun hn => hfresh y hn hy)]
            cases hs : σ y with
            | none => rfl
            | some t => exact (den_below hag t (hbS y hy t hs)).symm
        · have hyx : y ≠ x := fun h => hy (h ▸ hxN)
          simp [hy, hyx]
      rw [henv] at this; exact this
  intro ρ hρ _ hF hE
  have := key _ (ρ X) (Nat.lt_succ_self _) ρ hρ hF hE (hρ X τ hX)
  have henv : (envOf pr (restrict N σ) ρ).upd x (ρ X) = envOf pr (restrict N σ) ρ := by
    funext y
    simp only [Env.upd]
    by_cases hyx : y = x
    · subst hyx; simp [envOf, restrict, hxN, hx, den]
    · simp [hyx]
  rw [henv] at this; exact this

/-! ### Laws -/

/-- A law whose proof holds in the starting context — each binder a
variable, no facts, equations or hypothesis — is valid. -/
theorem law_valid (h : Hold P pr xs G none τs [] [] (nullT.updAll xs (varsFrom 0 τs))) :
    ValidLaw P xs τs G := by
  intro vs hvs
  have hρ : TV P τs (extendL (fun _ => .int 0) 0 vs) := by
    have := TV.extendL (Γ := []) (ρ := fun _ => .int 0) (P := P) (fun n τ h => by simp at h) hvs
    simpa using this
  have hden : denL pr (extendL (fun _ => .int 0) 0 vs) (varsFrom 0 τs) = some vs := by
    simpa using denL_varsFrom (pr := pr) (ρ := fun _ => .int 0) (k := 0) (ws := vs) τs 0
      (by simp [hvs.1])
  have := h _ hρ trivial (by intro p hp; simp at hp) (by intro p hp; simp at hp)
  have hres : restrict xs (nullT.updAll xs (varsFrom 0 τs)) = nullT.updAll xs (varsFrom 0 τs) := by
    funext y
    simp only [restrict]
    by_cases hy : y ∈ xs
    · simp [hy]
    · simp only [hy, ↓reduceIte]; rw [updAll_not_mem hy]; rfl
  rw [hres, envOf_updAll hden, envOf_null] at this
  exact this

end

end KernelRules

#print axioms KernelRules.law_valid
#print axioms KernelRules.hold_induct
#print axioms KernelRules.hold_cases
#print axioms KernelRules.rep_filter
#print axioms KernelRules.rep_call
#print axioms KernelRules.flow_ite
#print axioms KernelRules.equal_sound

/-! # Confluence and termination (S2.1, S3)

The kernel is not a rewrite system that picks among redexes: it is one
deterministic machine that reduces operands in a fixed order. So the normal
form it reaches for a term is unique in two senses, and both are proved here.

* **Canonical terms.** A term is an id in an intern table. `intern_spec` and
  `ids_faithful` show that hash-consing is faithful: two ids are equal exactly
  when their rows (type, kind, text and child ids) are equal, so by induction
  on terms the kernel's id comparisons are structural comparisons, as the
  model's `Term.beq` assumes.
* **Unique meaning.** Any two terms the rules derive for the same expression
  or body, in the same context, have the same meaning (`rep_unique`,
  `repL_unique`, `repFlow_unique`). So no order of applying the rules of
  step 4 could reach a normal form with a different value, and a goal one
  derivation proves true is true for every other (`proves_unique`).

Termination is by fuel. Each law starts with 120,000 units, and `tick`
reports E203 at zero or past depth 96. The kernel's loops have step caps,
since Pleb has no unbounded loops; a cap is safe only if reaching it can
never accept a law.

* `run_ok_drained`: a capped loop that reports E203 when its cap ends with
  work left accepts only after its work is drained. `run` and `require_sort`
  in `compiler/proofs.pleb` now do this.
* `ticking_never_capped`: a loop whose every iteration ticks stops, by
  draining or by an error, within fuel + 1 iterations, so a cap above the
  fuel is never what ends it. `flow_loop`, `sort_ints`, the equation search
  in `equal_terms` and `preflight` tick on every iteration, and their caps of
  10,000,000 exceed the 120,000 units of fuel.
-/

namespace KernelRules

/-! ## Unique meaning -/

section
variable {P : Prog} {pr : String → Val → Option Val}

theorem rep_unique (h1 : Rep P pr Γ F σ e t1 τ1) (h2 : Rep P pr Γ F σ e t2 τ2)
    (hρ : TV P Γ ρ) (hF : SatF pr ρ F) : den pr ρ t1 = den pr ρ t2 := by
  obtain ⟨v, hv, _⟩ := h1.1 ρ hρ hF
  rw [hv]
  exact ((h2.2 ρ hρ hF v).1 ((h1.2 ρ hρ hF v).2 hv)).symm

theorem repL_unique : ∀ {es : List Ex} {ts1 ts2 : List Term} {τs1 τs2 : List Ty},
    RepL P pr Γ F σ es ts1 τs1 → RepL P pr Γ F σ es ts2 τs2 →
    TV P Γ ρ → SatF pr ρ F → denL pr ρ ts1 = denL pr ρ ts2
  | [], [], [], _, _, _, _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, h1, h2, hρ, hF => by
      simp only [denL, rep_unique h1.1 h2.1 hρ hF, repL_unique h1.2 h2.2 hρ hF]
  | [], _ :: _, _, _, _, h1, _, _, _ => by simp [RepL] at h1
  | [], _, _ :: _, _, _, _, h2, _, _ => by simp [RepL] at h2
  | _ :: _, [], _, _, _, h1, _, _, _ => by simp [RepL] at h1
  | _ :: _, _, [], _, _, _, h2, _, _ => by simp [RepL] at h2
  | _ :: _, _ :: _, _, [], _, h1, _, _, _ => by simp [RepL] at h1
  | _ :: _, _, _ :: _, _, [], _, h2, _, _ => by simp [RepL] at h2

theorem repFlow_unique (h1 : RepFlow P pr Γ F bs ss t1 τ1) (h2 : RepFlow P pr Γ F bs ss t2 τ2)
    (hρ : TV P Γ ρ) (hF : SatF pr ρ F) (hs : ScopesDef pr ρ ss) :
    den pr ρ t1 = den pr ρ t2 := by
  obtain ⟨v, hv, _⟩ := h1.1 ρ hρ hF
  rw [hv]
  exact ((h2.2 ρ hρ hF hs v).1 ((h1.2 ρ hρ hF hs v).2 hv)).symm

/-- If one derivation reduces a goal to a term `proves` accepts, the term any
other derivation reaches for that goal is true as well. -/
theorem proves_unique (h1 : Rep P pr Γ F σ e t1 .bool) (h2 : Rep P pr Γ F σ e t2 τ2)
    (hρ : TV P Γ ρ) (hF : SatF pr ρ F) (hE : SatE pr ρ E)
    (hp : proves E n F t1 = true) : den pr ρ t2 = some (.bool true) := by
  obtain ⟨v, hv, _⟩ := h1.1 ρ hρ hF
  have := proves_sound hE n F t1 hF hp hv
  rw [← rep_unique h1 h2 hρ hF, hv, this]

end

/-! ## Canonical terms

`intern` in `compiler/proofs.pleb` keys a row by
`kind | ty | k1,k2,...,kn, | text`, where each `ki` is a child id in decimal,
and keeps, for each hash, a bucket of keys and ids. The hash is a function of
the row, as `term_hash` is; its value matters only for which bucket is used.
Kinds are a fixed set of words and Pleb's type syntax has no `|`, so neither
contains the separator. Decimal text has neither separator and is injective;
the model takes any such encoding `enc`. -/

structure Row where
  ty : List Char
  kind : List Char
  text : List Char
  kids : List Nat
  deriving DecidableEq

section
variable (enc : Nat → List Char)

def kidsKey : List Nat → List Char
  | [] => []
  | k :: ks => enc k ++ ',' :: kidsKey ks

def key (r : Row) : List Char :=
  r.kind ++ '|' :: (r.ty ++ '|' :: (kidsKey enc r.kids ++ '|' :: r.text))

/-- A row the kernel can build: no separator in its kind or type. -/
def Row.ok (r : Row) : Prop := '|' ∉ r.kind ∧ '|' ∉ r.ty

/-- The child-id encoding is injective and free of both separators. -/
def EncOk : Prop := (∀ a b, enc a = enc b → a = b) ∧ ∀ n, ',' ∉ enc n ∧ '|' ∉ enc n

end

/-- Splitting at the first occurrence of a separator is unique. -/
theorem split_first {c : Char} : ∀ {l1 l2 r1 r2 : List Char}, c ∉ l1 → c ∉ l2 →
    l1 ++ c :: r1 = l2 ++ c :: r2 → l1 = l2 ∧ r1 = r2
  | [], [], _, _, _, _, h => by simpa using h
  | [], b :: _, _, _, _, h2, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h2
  | a :: _, [], _, _, h1, _, h => by
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) h1
  | a :: l1, b :: l2, r1, r2, h1, h2, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      have := split_first (l1 := l1) (l2 := l2) (r1 := r1) (r2 := r2)
        (fun hm => h1 (List.mem_cons_of_mem _ hm)) (fun hm => h2 (List.mem_cons_of_mem _ hm)) h.2
      exact ⟨by rw [h.1, this.1], this.2⟩

theorem kidsKey_bar (he : EncOk enc) : ∀ ks, '|' ∉ kidsKey enc ks
  | [] => by simp [kidsKey]
  | k :: ks => by
      simp only [kidsKey, List.mem_append, List.mem_cons, not_or]
      exact ⟨(he.2 k).2, by decide, kidsKey_bar he ks⟩

theorem kidsKey_inj (he : EncOk enc) : ∀ {a b : List Nat} {r s : List Char},
    kidsKey enc a ++ r = kidsKey enc b ++ s → '|' ∉ kidsKey enc a → '|' ∉ kidsKey enc b →
    r = s → a = b
  | [], [], _, _, _, _, _, _ => rfl
  | [], k :: ks, r, s, h, _, _, hrs => by
      subst hrs
      have hl : (kidsKey enc (k :: ks) ++ r).length = r.length := by rw [← h]; rfl
      simp only [kidsKey, List.length_append, List.length_cons] at hl
      omega
  | k :: ks, [], r, s, h, _, _, hrs => by
      subst hrs
      have hl : (kidsKey enc (k :: ks) ++ r).length = r.length := by rw [h]; rfl
      simp only [kidsKey, List.length_append, List.length_cons] at hl
      omega
  | k :: ks, j :: js, r, s, h, ha, hb, hrs => by
      simp only [kidsKey, List.append_assoc, List.cons_append] at h
      have := split_first (he.2 k).1 (he.2 j).1 h
      have hkj := he.1 _ _ this.1
      subst hkj
      have hrest := kidsKey_inj he (a := ks) (b := js) this.2
        (fun hm => ha (by simp only [kidsKey]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
        (fun hm => hb (by simp only [kidsKey]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm)))
        hrs
      rw [hrest]

/-- The intern key determines the row. -/
theorem key_inj (he : EncOk enc) {r s : Row} (hr : r.ok) (hs : s.ok)
    (h : key enc r = key enc s) : r = s := by
  simp only [key] at h
  have h1 := split_first hr.1 hs.1 h
  have h2 := split_first hr.2 hs.2 h1.2
  have h3 := split_first (kidsKey_bar he r.kids) (kidsKey_bar he s.kids) h2.2
  have hk : r.kids = s.kids := by
    exact kidsKey_inj he (r := []) (s := []) (by simpa using h3.1)
      (kidsKey_bar he _) (kidsKey_bar he _) rfl
  cases r; cases s
  simp only [Row.mk.injEq]
  exact ⟨h2.1, h1.1, h3.2, hk⟩

/-! ### The intern table -/

structure Tab where
  terms : List Row
  buckets : Nat → List (List Char × Nat)

section
variable (enc : Nat → List Char) (hash : Row → Nat)

/-- `intern`: return the id stored under the row's key in its bucket, or
append the row and record its key. -/
def intern (T : Tab) (r : Row) : Tab × Nat :=
  match (T.buckets (hash r)).find? (fun e => e.1 == key enc r) with
  | some e => (T, e.2)
  | none =>
    ({ terms := T.terms ++ [r],
       buckets := fun h => if h = hash r then T.buckets h ++ [(key enc r, T.terms.length)]
         else T.buckets h }, T.terms.length)

/-- The table's invariant: every bucket entry names a stored row under that
row's key and hash, every stored row is recorded, rows are well formed, and
no row is stored twice. -/
structure Tab.Inv (T : Tab) : Prop where
  entry : ∀ (h : Nat) (e : List Char × Nat), e ∈ T.buckets h → ∃ r, T.terms[e.2]? = some r ∧ e.1 = key enc r ∧ h = hash r
  stored : ∀ (i : Nat) (r : Row), T.terms[i]? = some r → (key enc r, i) ∈ T.buckets (hash r)
  rows : ∀ r ∈ T.terms, r.ok
  nodup : ∀ (i j : Nat) (r : Row), T.terms[i]? = some r → T.terms[j]? = some r → i = j

theorem Tab.Inv.empty : Tab.Inv enc hash ⟨[], fun _ => []⟩ where
  entry := by intro h e he; simp at he
  stored := by intro i r hi; simp at hi
  rows := by intro r hr; simp at hr
  nodup := by intro i j r hi; simp at hi

/-- `intern` keeps the invariant, never changes a stored row, and returns an
id whose row is the one asked for. -/
theorem intern_spec (he : EncOk enc) {T : Tab} (hT : T.Inv enc hash) {r : Row} (hr : r.ok) :
    (intern enc hash T r).1.Inv enc hash ∧
    (intern enc hash T r).1.terms[(intern enc hash T r).2]? = some r ∧
    ∀ (i : Nat) (s : Row), T.terms[i]? = some s → (intern enc hash T r).1.terms[i]? = some s := by
  unfold intern
  split
  · rename_i e hfind
    have hmem := List.mem_of_find?_eq_some hfind
    have hkey : e.1 = key enc r := by simpa using List.find?_some hfind
    obtain ⟨s, hs, hks, _⟩ := hT.entry _ e hmem
    have hsr : s = r := key_inj he (hT.rows s (List.mem_of_getElem? hs)) hr (hks ▸ hkey)
    subst hsr
    exact ⟨hT, hs, fun _ _ h => h⟩
  · rename_i hfind
    have hnot : ∀ i : Nat, T.terms[i]? ≠ some r := by
      intro i hi
      have := hT.stored i r hi
      have := List.find?_eq_none.mp hfind _ this
      simp at this
    have hlen : ∀ (i : Nat) (s : Row), T.terms[i]? = some s → (T.terms ++ [r])[i]? = some s := by
      intro i s hi
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]; exact hi
    have hlast : (T.terms ++ [r])[T.terms.length]? = some r := by simp
    have hcases : ∀ (i : Nat) (s : Row), (T.terms ++ [r])[i]? = some s →
        T.terms[i]? = some s ∨ (i = T.terms.length ∧ s = r) := by
      intro i s hi
      by_cases hl : i < T.terms.length
      · left; rwa [List.getElem?_append_left hl] at hi
      · right
        rw [List.getElem?_append_right (by omega)] at hi
        rcases hk : i - T.terms.length with _ | k
        · rw [hk] at hi
          simp at hi
          exact ⟨by omega, hi.symm⟩
        · rw [hk] at hi
          simp at hi
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hlast, hlen⟩
    · intro h e hmem
      by_cases hh : h = hash r
      · simp only [hh, ↓reduceIte, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmem | rfl
        · obtain ⟨s, hs, hk, hhs⟩ := hT.entry _ e hmem
          exact ⟨s, hlen _ _ hs, hk, hh ▸ hhs⟩
        · exact ⟨r, hlast, rfl, hh⟩
      · simp only [hh, ↓reduceIte] at hmem
        obtain ⟨s, hs, hk, hhs⟩ := hT.entry h e hmem
        exact ⟨s, hlen _ _ hs, hk, hhs⟩
    · intro i s hi
      rcases hcases i s hi with hi | ⟨rfl, rfl⟩
      · have := hT.stored i s hi
        by_cases hh : hash s = hash r
        · simp only [hh, ↓reduceIte, List.mem_append]; exact Or.inl (hh ▸ this)
        · simp only [hh, ↓reduceIte]; exact this
      · simp
    · intro s hs
      simp only [List.mem_append, List.mem_singleton] at hs
      rcases hs with hs | rfl
      · exact hT.rows s hs
      · exact hr
    · intro i j s hi hj
      rcases hcases i s hi with hi1 | ⟨hi1, hs⟩ <;> rcases hcases j s hj with hj1 | ⟨hj1, hs'⟩
      · exact hT.nodup i j s hi1 hj1
      · subst hs'; exact absurd hi1 (hnot i)
      · subst hs; exact absurd hj1 (hnot j)
      · omega

/-- Ids are canonical: two stored ids are equal exactly when their rows are. -/
theorem ids_faithful {T : Tab} (hT : T.Inv enc hash) {i j : Nat} {r s : Row}
    (hi : T.terms[i]? = some r) (hj : T.terms[j]? = some s) : i = j ↔ r = s := by
  constructor
  · intro h; subst h; rw [hi] at hj; exact Option.some.inj hj
  · intro h; subst h; exact hT.nodup i j r hi hj

end

/-! ## Termination

A capped loop: while work is pending and the cap is not spent, run one
iteration, which may fail with a diagnostic. `Out.capped` is the cap ending
with work left; the kernel now reports it as E203. -/

inductive Out (σ : Type) where
  | ok (s : σ)
  | err (code : String)
  | capped

structure Loop (σ : Type) where
  pending : σ → Bool
  step : σ → Except String σ

def Loop.run (m : Loop σ) : Nat → σ → Out σ
  | 0, s => if m.pending s then .capped else .ok s
  | n + 1, s =>
    if m.pending s then
      match m.step s with
      | .error e => .err e
      | .ok s' => m.run n s'
    else .ok s

/-- The iterations a run performed, in order. -/
inductive Loop.Steps (m : Loop σ) : σ → σ → Prop where
  | refl (s : σ) : m.Steps s s
  | step {s s' t : σ} : m.pending s = true → m.step s = .ok s' → m.Steps s' t → m.Steps s t

/-- A loop accepts only once its work is drained, at a state its own
iterations reached. -/
theorem run_ok_drained (m : Loop σ) : ∀ (n : Nat) (s t : σ),
    m.run n s = .ok t → m.pending t = false ∧ m.Steps s t
  | 0, s, t, h => by
      simp only [Loop.run] at h
      split at h
      · cases h
      · cases h; exact ⟨by simpa using ‹¬m.pending s = true›, .refl s⟩
  | n + 1, s, t, h => by
      simp only [Loop.run] at h
      split at h
      · rename_i hp
        split at h
        · cases h
        · rename_i s' hs
          have := run_ok_drained m n s' t h
          exact ⟨this.1, .step hp hs this.2⟩
      · cases h; exact ⟨by simpa using ‹¬m.pending s = true›, .refl s⟩

/-- A loop that ticks: each iteration either fails or spends fuel. -/
def Loop.Ticks (m : Loop σ) (fuel : σ → Nat) : Prop :=
  ∀ s s', m.pending s = true → m.step s = .ok s' → fuel s' < fuel s

/-- A ticking loop stops by draining or by an error before a cap above its
fuel: the cap never ends it. -/
theorem ticking_never_capped (m : Loop σ) (fuel : σ → Nat) (ht : m.Ticks fuel) :
    ∀ (n : Nat) (s : σ), fuel s < n → m.run n s ≠ .capped
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, h => by
      simp only [Loop.run]
      split
      · rename_i hp
        split
        · simp
        · rename_i s' hs
          exact ticking_never_capped m fuel ht n s' (by have := ht s s' hp hs; omega)
      · simp

/-- The kernel's `tick`: E203 at zero fuel or past depth 96, else spend one. -/
def tick (fuel depth : Nat) : Except String Nat :=
  if fuel = 0 ∨ depth > 96 then .error "E203" else .ok (fuel - 1)

theorem tick_spends (h : tick fuel depth = .ok f) : f < fuel := by
  simp only [tick] at h
  split at h
  · cases h
  · rename_i hc
    cases h
    omega

/-- A loop whose iteration begins with `tick` ticks, whatever the rest of
the iteration does. -/
theorem Loop.ticks_of_tick (m : Loop σ) (fuel : σ → Nat) (depth : σ → Nat)
    (rest : σ → Nat → Except String σ)
    (hstep : ∀ s, m.step s = (tick (fuel s) (depth s)).bind (rest s))
    (hrest : ∀ s f s', rest s f = .ok s' → fuel s' ≤ f) : m.Ticks fuel := by
  intro s s' _ h
  rw [hstep] at h
  cases ht : tick (fuel s) (depth s) with
  | error e => rw [ht] at h; cases h
  | ok f =>
    rw [ht] at h
    have := hrest s f s' h
    have := tick_spends ht
    omega

/-- The kernel's ticking loops have caps of 10,000,000 and start a law with
120,000 units of fuel, so none of them is ended by its cap. -/
theorem kernel_ticking_loops (m : Loop σ) (fuel : σ → Nat) (ht : m.Ticks fuel)
    (s : σ) (hs : fuel s ≤ 120000) : m.run 10000000 s ≠ .capped :=
  ticking_never_capped m fuel ht _ s (by omega)

end KernelRules

#print axioms KernelRules.rep_unique
#print axioms KernelRules.proves_unique
#print axioms KernelRules.intern_spec
#print axioms KernelRules.ids_faithful
#print axioms KernelRules.run_ok_drained
#print axioms KernelRules.kernel_ticking_loops
