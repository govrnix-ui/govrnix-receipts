/-!
# Govrnix receipt and ledger invariants (Lean 4 core, no Mathlib, no project axioms)

Locked results:
* F1  `replay_consistent`, `chain_append`  — hash-chain replay and prefix commitment
* F4  `acyclic`, `append_preserves`        — backward-edge receipt graph is acyclic
* F7  `fifo`                               — channel delivers a prefix of what was sent, in order
* F11 `reciprocity`                        — two-party obligations balance to zero
* F22 `emit_valid`, `valid_strict_mono`,
      `emit_append_only`                   — emit log is append-only with strictly increasing seq
* L1  `quorum_honest_overlap`              — n ≥ 3f+1 ⇒ two quorums share an honest replica
* L2  `conditional_agreement`              — agreement under n ≥ 3f+1 and non-equivocation
* L3  `bound_tight`                        — with n = 3f the conclusion fails (n=3, f=1)
-/

namespace Govrnix

/-! ## F1: replay consistency of the hash chain -/

def chain {H I : Type} (f : H → I → H) : H → List I → H
  | acc, [] => acc
  | acc, x :: xs => chain f (f acc x) xs

theorem replay_consistent {H I : Type} (f : H → I → H) (acc : H) (t₁ t₂ : List I)
    (h : t₁ = t₂) : chain f acc t₁ = chain f acc t₂ := by
  rw [h]

theorem chain_append {H I : Type} (f : H → I → H) :
    ∀ (acc : H) (xs ys : List I), chain f acc (xs ++ ys) = chain f (chain f acc xs) ys
  | _, [], _ => rfl
  | acc, x :: xs, ys => chain_append f (f acc x) xs ys

/-! ## F4: receipt DAG acyclicity under the backward-edge invariant -/

def BackwardEdges (E : Nat → Nat → Prop) : Prop := ∀ a b, E a b → b < a

inductive Path (E : Nat → Nat → Prop) : Nat → Nat → Prop
  | single {a b : Nat} : E a b → Path E a b
  | cons {a b c : Nat} : E a b → Path E b c → Path E a c

theorem path_decreases {E : Nat → Nat → Prop} (h : BackwardEdges E) {a b : Nat}
    (p : Path E a b) : b < a := by
  induction p with
  | single e => exact h _ _ e
  | cons e _ ih => exact Nat.lt_trans ih (h _ _ e)

theorem acyclic {E : Nat → Nat → Prop} (h : BackwardEdges E) (a : Nat) : ¬ Path E a a :=
  fun p => Nat.lt_irrefl a (path_decreases h p)

def appendNode (E : Nat → Nat → Prop) (k : Nat) (parents : Nat → Prop) : Nat → Nat → Prop :=
  fun a b => E a b ∨ (a = k ∧ parents b)

theorem append_preserves {E : Nat → Nat → Prop} (h : BackwardEdges E) (k : Nat)
    (parents : Nat → Prop) (hp : ∀ b, parents b → b < k) :
    BackwardEdges (appendNode E k parents) := by
  intro a b hab
  rcases hab with e | ⟨rfl, pb⟩
  · exact h a b e
  · exact hp b pb

/-! ## F7: FIFO delivery on an inter-component channel -/

inductive Op (α : Type) where
  | send (m : α)
  | recv

structure Chan (α : Type) where
  queue : List α
  sent : List α
  received : List α

def step {α : Type} : Chan α → Op α → Chan α
  | ⟨q, s, r⟩, .send m => ⟨q ++ [m], s ++ [m], r⟩
  | ⟨[], s, r⟩, .recv => ⟨[], s, r⟩
  | ⟨m :: q, s, r⟩, .recv => ⟨q, s, r ++ [m]⟩

theorem step_inv {α : Type} : ∀ (c : Chan α) (op : Op α),
    c.received ++ c.queue = c.sent →
    (step c op).received ++ (step c op).queue = (step c op).sent
  | ⟨q, s, r⟩, .send m, h => by
      have h' : r ++ q = s := h
      simp only [step]
      rw [← List.append_assoc, h']
  | ⟨[], _, _⟩, .recv, h => h
  | ⟨m :: q, s, r⟩, .recv, h => by
      show (r ++ [m]) ++ q = s
      rw [List.append_assoc]
      exact h

def run {α : Type} (c : Chan α) : List (Op α) → Chan α
  | [] => c
  | op :: ops => run (step c op) ops

theorem run_inv {α : Type} (c : Chan α) (ops : List (Op α))
    (h : c.received ++ c.queue = c.sent) :
    (run c ops).received ++ (run c ops).queue = (run c ops).sent := by
  induction ops generalizing c with
  | nil => exact h
  | cons op ops ih => exact ih (step c op) (step_inv c op h)

/-- Whatever has been received is exactly a prefix of what was sent, in order. -/
theorem fifo {α : Type} (ops : List (Op α)) :
    ∃ t, (run ⟨[], [], []⟩ ops).received ++ t = (run ⟨[], [], []⟩ ops).sent :=
  ⟨_, run_inv _ ops rfl⟩

/-! ## F11: reciprocal obligation accounting between two components -/

inductive Party where
  | a
  | b
  deriving DecidableEq

/-- Each transfer `(payer, amount)` debits the payer and credits the other party. -/
def delta (p payer : Party) (amt : Int) : Int := if p = payer then -amt else amt

def balance (p : Party) : List (Party × Int) → Int
  | [] => 0
  | (payer, amt) :: rest => delta p payer amt + balance p rest

theorem reciprocity : ∀ tx : List (Party × Int), balance .a tx + balance .b tx = 0
  | [] => by simp [balance]
  | (payer, amt) :: rest => by
      have ih := reciprocity rest
      cases payer <;> simp [balance, delta] <;> omega

/-! ## F22: emit-log monotonicity -/

structure EmitLog where
  size : Nat
  seq : Nat → Nat

def EmitLog.emit (l : EmitLog) : EmitLog :=
  { size := l.size + 1, seq := fun i => if i < l.size then l.seq i else l.size }

def EmitLog.Valid (l : EmitLog) : Prop := ∀ i, i < l.size → l.seq i = i

theorem emit_size (l : EmitLog) : l.emit.size = l.size + 1 := rfl

theorem emit_valid (l : EmitLog) (h : l.Valid) : l.emit.Valid := by
  intro i hi
  have hi' : i < l.size + 1 := hi
  show (if i < l.size then l.seq i else l.size) = i
  by_cases hlt : i < l.size
  · rw [if_pos hlt]
    exact h i hlt
  · rw [if_neg hlt]
    omega

theorem emit_append_only (l : EmitLog) (i : Nat) (hi : i < l.size) :
    l.emit.seq i = l.seq i := by
  show (if i < l.size then l.seq i else l.size) = l.seq i
  rw [if_pos hi]

theorem valid_strict_mono (l : EmitLog) (h : l.Valid) {i j : Nat} (hij : i < j)
    (hj : j < l.size) : l.seq i < l.seq j := by
  rw [h i (Nat.lt_trans hij hj), h j hj]
  exact hij

/-! ## Ledger: quorum intersection and conditional agreement -/

/-- Number of `i < n` with `p i = true`. -/
def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => count p n + if p n then 1 else 0

def inter (a b : Nat → Bool) : Nat → Bool := fun i => a i && b i
def diff (a b : Nat → Bool) : Nat → Bool := fun i => a i && !b i

theorem inter_apply (a b : Nat → Bool) (i : Nat) : inter a b i = (a i && b i) := rfl
theorem diff_apply (a b : Nat → Bool) (i : Nat) : diff a b i = (a i && !b i) := rfl

theorem count_inter (a b : Nat → Bool) :
    ∀ n, count a n + count b n ≤ count (inter a b) n + n
  | 0 => by simp [count]
  | n + 1 => by
      have ih := count_inter a b n
      simp only [count, inter_apply]
      rcases Bool.eq_false_or_eq_true (a n) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b n) with hb | hb <;>
      simp [ha, hb] <;> omega

theorem count_diff (x y : Nat → Bool) :
    ∀ n, count x n ≤ count (diff x y) n + count y n
  | 0 => by simp [count]
  | n + 1 => by
      have ih := count_diff x y n
      simp only [count, diff_apply]
      rcases Bool.eq_false_or_eq_true (x n) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (y n) with hy | hy <;>
      simp [hx, hy] <;> omega

theorem count_pos (p : Nat → Bool) : ∀ n, 0 < count p n → ∃ i, i < n ∧ p i = true
  | 0, h => by simp [count] at h
  | n + 1, h => by
      rcases Bool.eq_false_or_eq_true (p n) with hp | hp
      · exact ⟨n, Nat.lt_succ_self n, hp⟩
      · have h' : 0 < count p n := by
          simp [count, hp] at h
          omega
        obtain ⟨i, hi, hpi⟩ := count_pos p n h'
        exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

/-- L1: with `n ≥ 3f+1`, quorums of size `n - f`, and at most `f` Byzantine
replicas, any two quorums share an honest replica. -/
theorem quorum_honest_overlap (n f : Nat) (q1 q2 byz : Nat → Bool)
    (hn : 3 * f + 1 ≤ n) (h1 : n - f ≤ count q1 n) (h2 : n - f ≤ count q2 n)
    (hb : count byz n ≤ f) :
    ∃ r, r < n ∧ q1 r = true ∧ q2 r = true ∧ byz r = false := by
  have hi := count_inter q1 q2 n
  have hd := count_diff (inter q1 q2) byz n
  have hpos : 0 < count (diff (inter q1 q2) byz) n := by omega
  obtain ⟨r, hr, hp⟩ := count_pos _ n hpos
  have h' : (q1 r && q2 r && !byz r) = true := hp
  refine ⟨r, hr, ?_, ?_, ?_⟩ <;>
  rcases Bool.eq_false_or_eq_true (q1 r) with ha | ha <;>
  rcases Bool.eq_false_or_eq_true (q2 r) with hb' | hb' <;>
  rcases Bool.eq_false_or_eq_true (byz r) with hc | hc <;>
  simp [ha, hb', hc] at h' ⊢

/-- A quorum `q` certifies value `v` if every honest member voted `v`.
Byzantine members may claim anything. Honest non-equivocation is modelled by
`vote` being a function: each honest replica casts exactly one vote per position. -/
def Certifies (n : Nat) (q byz : Nat → Bool) (vote : Nat → Nat) (v : Nat) : Prop :=
  ∀ r, r < n → q r = true → byz r = false → vote r = v

/-- L2: conditional agreement. -/
theorem conditional_agreement (n f : Nat) (q1 q2 byz : Nat → Bool) (vote : Nat → Nat)
    (v1 v2 : Nat) (hn : 3 * f + 1 ≤ n) (h1 : n - f ≤ count q1 n) (h2 : n - f ≤ count q2 n)
    (hb : count byz n ≤ f) (c1 : Certifies n q1 byz vote v1)
    (c2 : Certifies n q2 byz vote v2) : v1 = v2 := by
  obtain ⟨r, hr, hq1, hq2, hh⟩ := quorum_honest_overlap n f q1 q2 byz hn h1 h2 hb
  rw [← c1 r hr hq1 hh, ← c2 r hr hq2 hh]

/-- L3: the bound is tight. With n = 3, f = 1 (so n = 3f) and quorums of size
n - f = 2, two quorums certify different values. -/
theorem bound_tight : ∃ (q1 q2 byz : Nat → Bool) (vote : Nat → Nat),
    3 - 1 ≤ count q1 3 ∧ 3 - 1 ≤ count q2 3 ∧ count byz 3 ≤ 1 ∧
    Certifies 3 q1 byz vote 0 ∧ Certifies 3 q2 byz vote 1 := by
  refine ⟨fun i => decide (i < 2), fun i => decide (0 < i), fun i => decide (i = 1),
    fun i => if i = 0 then 0 else 1, by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr hq hh
    have : r = 0 := by simp at hq hh; omega
    subst this
    rfl
  · intro r hr hq hh
    have : r = 2 := by simp at hq hh; omega
    subst this
    rfl

end Govrnix

-- Axiom audit: each locked result must depend only on Lean's standard axioms.
#print axioms Govrnix.chain_append
#print axioms Govrnix.acyclic
#print axioms Govrnix.append_preserves
#print axioms Govrnix.fifo
#print axioms Govrnix.reciprocity
#print axioms Govrnix.emit_valid
#print axioms Govrnix.valid_strict_mono
#print axioms Govrnix.quorum_honest_overlap
#print axioms Govrnix.conditional_agreement
#print axioms Govrnix.bound_tight
