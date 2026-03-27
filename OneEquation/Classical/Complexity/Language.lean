/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Complexity/Language.lean — Complexity Classes P and NP

Languages (decision problems) on BinString = classicalGRM.carrier.
Standard complexity-theoretic definitions: DTIME, P, NP, P ⊆ NP.

Reuses PolyBound from CountingEngine.lean.
Adapted from classical-bridge/Complexity/Basic.lean.

Axiom profile: propext, Classical.choice, Quot.sound.
STATUS: 0 sorry.
-/
import OneEquation.Classical.Complexity.StepBounded
import OneEquation.Classical.CountingEngine

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Section 1: Languages on the carrier
-- ═══════════════════════════════════════════════════════════

/-- A language is a set of binary strings — a decision problem
    on classicalGRM.carrier. -/
def Language : Type := Set BinString

/-- The complement of a language. -/
def Language.compl (L : Language) : Language := fun x => ¬ L x

-- ═══════════════════════════════════════════════════════════
-- Section 2: Decidability in time f
-- ═══════════════════════════════════════════════════════════

/-- A TM M with program p decides language L within time bound f:
    - x ∈ L → halts with [true] within f(|x|) steps
    - x ∉ L → halts with [false] within f(|x|) steps -/
def DecidableInTime (M : StepBoundedTM) (p : BinString) (L : Language)
    (f : Nat → Nat) : Prop :=
  ∀ x : BinString,
    (L x → M.run p x (f (grade x)) = some [true]) ∧
    (¬ L x → M.run p x (f (grade x)) = some [false])

/-- There exist a TM and program deciding L within time f. -/
def DecidableInTimeExist (L : Language) (f : Nat → Nat) : Prop :=
  ∃ (M : StepBoundedTM) (p : BinString), DecidableInTime M p L f

-- ═══════════════════════════════════════════════════════════
-- Section 3: DTIME
-- ═══════════════════════════════════════════════════════════

/-- DTIME(f): languages decidable in deterministic time f. -/
def DTIME (f : Nat → Nat) : Set Language :=
  {L | DecidableInTimeExist L f}

-- ═══════════════════════════════════════════════════════════
-- Section 4: P — polynomial time
-- ═══════════════════════════════════════════════════════════

/-- L is in P: decidable in polynomial time. -/
def InP (L : Language) : Prop :=
  ∃ (p : PolyBound), DecidableInTimeExist L p.eval

/-- The complexity class P. -/
def P : Set Language := {L | InP L}

-- ═══════════════════════════════════════════════════════════
-- Section 5: NP — nondeterministic polynomial time
-- ═══════════════════════════════════════════════════════════

/-- An NP verifier for L: given pair(x, w), accepts iff x ∈ L
    and w is a valid certificate. -/
def NPVerifier (M : StepBoundedTM) (p_ver : BinString) (L : Language)
    (cert_bound : Nat → Nat) (time_bound : Nat → Nat) : Prop :=
  ∀ x : BinString,
    (L x →
      ∃ w : BinString,
        grade w ≤ cert_bound (grade x) ∧
        M.run p_ver (pair x w) (time_bound (grade x + grade w)) = some [true]) ∧
    (¬ L x →
      ∀ w : BinString,
        M.run p_ver (pair x w) (time_bound (grade x + grade w)) ≠ some [true])

/-- L is in NP: polynomial-time verifier with polynomial certificate bound. -/
def InNP (L : Language) : Prop :=
  ∃ (M : StepBoundedTM) (p_ver : BinString)
    (cert_poly time_poly : PolyBound),
    NPVerifier M p_ver L cert_poly.eval time_poly.eval

/-- The complexity class NP. -/
def NP : Set Language := {L | InNP L}

-- ═══════════════════════════════════════════════════════════
-- Section 6: P ⊆ NP
-- ═══════════════════════════════════════════════════════════

/-- P ⊆ NP. Given L ∈ P with decider (M, prog) in time time_p,
    build an NP verifier using pair projection. The verifier uses
    empty certificate, so cert_poly = ⟨0, 0⟩. -/
theorem P_always_sub_NP : P ⊆ NP := by
  intro L hL
  obtain ⟨time_p, M, prog, hdec⟩ := hL
  obtain ⟨M', prog', c, hproj⟩ := tm_pair_proj_exists M prog
  let vtime : PolyBound := ⟨time_p.degree, time_p.constant + c⟩
  refine ⟨M', prog', ⟨0, 0⟩, vtime, fun x => ⟨?_, ?_⟩⟩
  · -- L x → ∃ w with |w| ≤ 0, verifier accepts
    intro hx
    refine ⟨[], ?_, ?_⟩
    · simp [grade, PolyBound.eval]
    · have hdec_x : M.run prog x (time_p.eval (grade x)) = some [true] :=
        (hdec x).1 hx
      have hproj_x := hproj x [] [true] (time_p.eval (grade x)) hdec_x
      have h_time : time_p.eval (grade x) + c ≤ vtime.eval (grade x + grade []) := by
        simp [PolyBound.eval, vtime, grade]; omega
      exact M'.run_mono prog' (pair x []) _ _ [true] hproj_x h_time
  · -- ¬L x → ∀ w, verifier does not accept
    intro hnotL w
    have hdec_neg : M.run prog x (time_p.eval (grade x)) = some [false] :=
      (hdec x).2 hnotL
    have hproj_w := hproj x w [false] (time_p.eval (grade x)) hdec_neg
    have h_time : time_p.eval (grade x) + c ≤ vtime.eval (grade x + grade w) := by
      simp [PolyBound.eval, vtime]
      have : (grade x + grade w) ^ time_p.degree ≥ (grade x) ^ time_p.degree :=
        Nat.pow_le_pow_left (Nat.le_add_right _ _) _
      omega
    have hM'_false := M'.run_mono prog' (pair x w) _ _ [false] hproj_w h_time
    intro h_accept
    rw [h_accept] at hM'_false
    exact absurd hM'_false (by decide)

end OneEquation
