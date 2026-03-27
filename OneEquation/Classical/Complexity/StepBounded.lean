/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Complexity/StepBounded.lean — Step-Bounded Computation on the Classical Carrier

Concrete computation model on BinString (= classicalGRM.carrier) built on
Mathlib's Nat.Partrec.Code.evaln. Programs and inputs are carrier elements.

Adapted from classical-bridge/TuringMachine/{Basic,ConcreteModel}.lean and
classical-bridge/Complexity/PairProjection.lean.

Axiom profile: propext, Classical.choice, Quot.sound (standard Lean/Mathlib).
STATUS: 0 sorry.
-/
import Mathlib.Computability.PartrecCode
import OneEquation.Classical.BinString

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Section 1: Step-bounded computation interface
-- ═══════════════════════════════════════════════════════════

/-- A deterministic step-bounded computation model on BinString.
    Programs are binary strings (carrier elements of classicalGRM). -/
structure StepBoundedTM where
  /-- Run program p on input x for at most t steps. -/
  run : BinString → BinString → Nat → Option BinString
  /-- Zero steps never produce output. -/
  run_zero : ∀ p x, run p x 0 = none
  /-- Monotonicity: halting is permanent. -/
  run_mono : ∀ p x t₁ t₂ v, run p x t₁ = some v → t₁ ≤ t₂ → run p x t₂ = some v

/-- Determinism: if a TM halts at two step counts, same output. -/
theorem StepBoundedTM.run_deterministic (M : StepBoundedTM)
    (p x : BinString) (t₁ t₂ : Nat) (v₁ v₂ : BinString)
    (h₁ : M.run p x t₁ = some v₁) (h₂ : M.run p x t₂ = some v₂) :
    v₁ = v₂ := by
  rcases Nat.le_total t₁ t₂ with h | h
  · have := M.run_mono p x t₁ t₂ v₁ h₁ h
    rw [this] at h₂; exact Option.some.inj h₂
  · have := M.run_mono p x t₂ t₁ v₂ h₂ h
    rw [this] at h₁; exact (Option.some.inj h₁).symm

-- ═══════════════════════════════════════════════════════════
-- Section 2: BinString ↔ ℕ encoding
--
-- Adapter functions bridging BinString (the carrier) to Mathlib's
-- ℕ-based Nat.Partrec.Code.evaln. bitsToNat uses bijective base-2;
-- natToBits uses standard binary. They are NOT inverses. This is
-- fine: concreteRun_zero and concreteRun_mono require only
-- determinism and totality, not any roundtrip property.
-- ═══════════════════════════════════════════════════════════

/-- Sentinel-based encoding of binary strings as natural numbers.
    Uses bijective base-2: false → 1, true → 2 at each position. -/
def bitsToNat : BinString → ℕ
  | []      => 0
  | b :: bs => 2 * bitsToNat bs + (if b then 2 else 1)

/-- Decode a natural number to a binary string. NOT the inverse
    of bitsToNat (which uses bijective base-2, while this uses
    standard binary). Invertibility is not needed: concreteRun
    only requires both functions to be total and deterministic. -/
def natToBits (m : ℕ) : BinString :=
  match m with
  | 0     => []
  | n + 1 =>
    let b  := (n + 1) % 2 == 1
    let n' := (n + 1) / 2
    b :: natToBits n'
termination_by m
decreasing_by simp_wf; omega

-- ═══════════════════════════════════════════════════════════
-- Section 3: Concrete computation via evaln
-- ═══════════════════════════════════════════════════════════

/-- Run a program on an input for at most `steps` steps via
    Goedel-numbered partial recursive codes. -/
def concreteRun (prog input : BinString) (steps : ℕ) : Option BinString :=
  let code      := Nat.Partrec.Code.ofNatCode (bitsToNat prog)
  let input_nat := bitsToNat input
  (Nat.Partrec.Code.evaln steps code input_nat).map natToBits

theorem concreteRun_zero (p x : BinString) : concreteRun p x 0 = none := by
  simp [concreteRun, Nat.Partrec.Code.evaln]

theorem concreteRun_mono (p x : BinString) (t₁ t₂ : ℕ) (v : BinString)
    (h : concreteRun p x t₁ = some v) (hle : t₁ ≤ t₂) :
    concreteRun p x t₂ = some v := by
  simp only [concreteRun] at h ⊢
  rw [Option.map_eq_some_iff] at h ⊢
  obtain ⟨a, ha_mem, ha_eq⟩ := h
  exact ⟨a, Nat.Partrec.Code.evaln_mono hle ha_mem, ha_eq⟩

/-- The classical computation model on the carrier.
    Programs and inputs are BinString = classicalGRM.carrier. -/
def classical_tm : StepBoundedTM where
  run      := concreteRun
  run_zero := concreteRun_zero
  run_mono := concreteRun_mono

-- ═══════════════════════════════════════════════════════════
-- Section 4: String pairing (for NP verifiers)
-- ═══════════════════════════════════════════════════════════

/-- Pair two carrier elements using a unary length prefix.
    pair a b = [false^|a|, true] ++ a ++ b. Self-delimiting. -/
def pair (a b : BinString) : BinString :=
  List.replicate a.length false ++ [true] ++ a ++ b

theorem grade_pair (a b : BinString) :
    grade (pair a b) = a.length + 1 + a.length + b.length := by
  simp [pair, grade, List.length_append, List.length_replicate]
  omega

-- ═══════════════════════════════════════════════════════════
-- Section 5: Pair projection (for P ⊆ NP)
-- ═══════════════════════════════════════════════════════════

/-- Count leading false bits. -/
def countLeadingFalse : BinString → Nat
  | []          => 0
  | true  :: _  => 0
  | false :: t  => countLeadingFalse t + 1

/-- Drop leading false bits and the first true separator. -/
def dropPrefix : BinString → BinString
  | []          => []
  | true  :: t  => t
  | false :: t  => dropPrefix t

/-- Extract the first component of a paired string. -/
def extractFirst (s : BinString) : BinString :=
  (dropPrefix s).take (countLeadingFalse s)

private lemma countLeadingFalse_replicate (n : Nat) (t : BinString) :
    countLeadingFalse (List.replicate n false ++ true :: t) = n := by
  induction n with
  | zero => simp [countLeadingFalse]
  | succ k ih => simp [List.replicate_succ, List.cons_append, countLeadingFalse]; exact ih

private lemma dropPrefix_replicate (n : Nat) (t : BinString) :
    dropPrefix (List.replicate n false ++ true :: t) = t := by
  induction n with
  | zero => simp [dropPrefix]
  | succ k ih => simp [List.replicate_succ, List.cons_append, dropPrefix]; exact ih

theorem extractFirst_pair (x w : BinString) : extractFirst (pair x w) = x := by
  unfold extractFirst pair
  have heq : List.replicate x.length false ++ [true] ++ x ++ w =
             List.replicate x.length false ++ true :: (x ++ w) := by
    simp [List.cons_append, List.append_assoc]
  rw [heq, countLeadingFalse_replicate, dropPrefix_replicate]
  exact List.take_left

/-- Projection TM: extracts first component of paired input, runs M on it. -/
def mkProjTM (M : StepBoundedTM) (p : BinString) : StepBoundedTM where
  run := fun _p' input steps =>
    if steps = 0 then none
    else M.run p (extractFirst input) (steps - 1)
  run_zero := by intro _p' _input; simp
  run_mono := by
    intro _p' input t₁ t₂ v h_run h_le
    split_ifs at h_run with ht₁
    have ht₂ : t₂ ≠ 0 := by omega
    simp [ht₂]
    exact M.run_mono p (extractFirst input) (t₁ - 1) (t₂ - 1) v h_run (by omega)

/-- Pair projection: for any M and program p, there exist M', p', c such that
    M.run p x t = some v implies M'.run p' (pair x w) (t + c) = some v. -/
theorem tm_pair_proj_exists (M : StepBoundedTM) (p : BinString) :
    ∃ (M' : StepBoundedTM) (p' : BinString) (c : Nat),
      ∀ (x w v : BinString) (t : Nat),
        M.run p x t = some v →
        M'.run p' (pair x w) (t + c) = some v := by
  refine ⟨mkProjTM M p, [], 1, ?_⟩
  intro x w v t h_Mrun
  simp [mkProjTM, extractFirst_pair x w]
  exact h_Mrun

#print axioms classical_tm

end OneEquation
