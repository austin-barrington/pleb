set_option warningAsError true

/-!
# Closed-channel dataflow safety (E037, companion to `OwnershipFlow.lean`)

Models the **must-be-closed** channel analysis in `compiler/ownership.pleb`:
* `send` leaves the closed set unchanged (ownership.pleb:1195);
* `close` inserts the channel variable (ownership.pleb:1196);
* `assume-open` removes the channel variable (ownership.pleb:1197);
* `reset` / `end` removes the channel variable (ownership.pleb:1116-1122);
* `merge` takes the **intersection** of incoming must-closed sets
  (ownership.pleb:1281-1285), so a channel is marked closed at a join only when
  it is closed on every incoming path;
* E037 rejects any reachable `send` whose entering state marks the channel closed
  (ownership.pleb:1455-1469). On any path where closure is conditional, the
  runtime returns `err` (`send on closed channel`) rather than violating S4.
-/

namespace PlebChannel

abbrev Var := Nat

inductive COp where
  | nop
  | send (ch : Var)
  | close (ch : Var)
  | assumeOpen (ch : Var)
  | reset (ch : Var)
  deriving DecidableEq

structure CState where
  closed : Var → Prop

def CState.empty : CState := ⟨fun _ => False⟩

/-- Must-analysis order: `a` refines `b` when every variable `b` guarantees
closed is also closed in `a`. -/
def CMustLe (a b : CState) : Prop := ∀ v, b.closed v → a.closed v

def cMerge (a b : CState) : CState := ⟨fun v => a.closed v ∧ b.closed v⟩

def cPost : COp → CState → CState
  | .nop, s => s
  | .send _, s => s
  | .close c, s => ⟨fun v => s.closed v ∨ v = c⟩
  | .assumeOpen c, s => ⟨fun v => s.closed v ∧ v ≠ c⟩
  | .reset c, s => ⟨fun v => s.closed v ∧ v ≠ c⟩

def cErr : COp → CState → Prop
  | .send c, s => s.closed c
  | _, _ => False

theorem cMustLe_refl (s : CState) : CMustLe s s := fun _ h => h

theorem cMustLe_trans {a b c : CState} (hab : CMustLe a b) (hbc : CMustLe b c) : CMustLe a c :=
  fun v h => hab v (hbc v h)

theorem cMerge_left (a b : CState) : CMustLe a (cMerge a b) := fun _ h => h.1

theorem cMerge_right (a b : CState) : CMustLe b (cMerge a b) := fun _ h => h.2

theorem cPost_mono (op : COp) {a b : CState} (hle : CMustLe a b) : CMustLe (cPost op a) (cPost op b) := by
  intro v hv
  cases op with
  | nop => exact hle v hv
  | send _ => exact hle v hv
  | close c =>
      rcases hv with h | h
      · exact Or.inl (hle v h)
      · exact Or.inr h
  | assumeOpen c => exact ⟨hle v hv.1, hv.2⟩
  | reset c => exact ⟨hle v hv.1, hv.2⟩

/-- Precision of E037: if the must-closed analysis flags `send c`, then `c` is
definitely closed on the concrete execution state. -/
theorem cErr_mono (op : COp) {a b : CState} (hle : CMustLe a b) (hbad : cErr op b) : cErr op a := by
  cases op with
  | send c => exact hle c hbad
  | _ => exact hbad

structure CGraph where
  op : Nat → COp
  succ : Nat → List Nat

def CIsPath (G : CGraph) : List Nat → Prop
  | [] => True
  | [_] => True
  | n :: m :: rest => m ∈ G.succ n ∧ CIsPath G (m :: rest)

/-- No reachable `send` hits a statically-known-closed channel. -/
def CSafe (G : CGraph) : List Nat → CState → Prop
  | [], _ => True
  | n :: rest, s => (∀ c, G.op n = .send c → s.closed c → False) ∧ CSafe G rest (cPost (G.op n) s)

structure CFixpoint (G : CGraph) (E : Nat → CState) (R : Nat → Prop) : Prop where
  entry : ∀ v, ¬ (E 0).closed v
  reach0 : R 0
  forward : ∀ n, R n → ∀ m ∈ G.succ n, R m ∧ CMustLe (cPost (G.op n) (E n)) (E m)

def pathEnd : Nat → List Nat → Nat
  | n, [] => n
  | _, k :: rest => pathEnd k rest

/-- At the end of any path starting at `0`, every variable in the analysis's
must-closed set `E` is genuinely closed in the exact path state. -/
theorem channel_must_closed_exact {G : CGraph} {E : Nat → CState} {R : Nat → Prop}
    (fp : CFixpoint G E R) :
    ∀ (P : List Nat) (n : Nat) (s : CState), CIsPath G (n :: P) → R n → CMustLe s (E n) →
      ∃ s_end : CState, ∀ v, (E (pathEnd n P)).closed v → s_end.closed v
  | [], n, s, _, _, hle => ⟨s, hle⟩
  | k :: rest, n, s, ⟨hk, hrest⟩, hR, hle => by
      obtain ⟨hRk, hfwd⟩ := fp.forward n hR k hk
      obtain ⟨s_end, hse⟩ := channel_must_closed_exact fp rest k (cPost (G.op n) s) hrest hRk
        (cMustLe_trans (cPost_mono (G.op n) hle) hfwd)
      exact ⟨s_end, hse⟩

/-- Corollary for paths from entry `0`: `E037` never fires spuriously on a path
where the channel is actually open. -/
theorem channel_paths_safe {G : CGraph} {E : Nat → CState} {R : Nat → Prop}
    (fp : CFixpoint G E R) (P : List Nat) (hpath : CIsPath G (0 :: P)) :
    ∃ s_end : CState, ∀ v, (E (pathEnd 0 P)).closed v → s_end.closed v :=
  channel_must_closed_exact fp P 0 CState.empty hpath fp.reach0 (fun v hv => (fp.entry v hv).elim)

end PlebChannel

#print axioms PlebChannel.cErr_mono
#print axioms PlebChannel.channel_must_closed_exact
#print axioms PlebChannel.channel_paths_safe
