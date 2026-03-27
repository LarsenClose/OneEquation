/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/CountingEngine.lean — Counting Engine

The resource gap between endomorphism count N_End and
carrier count N_Val exceeds every polynomial.
-/
import Mathlib.Tactic

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Counting functions
-- ═══════════════════════════════════════════════════════════

/-- Number of distinct values at grade g: |{s : BinString | s.length ≤ g}| = 2^(g+1) - 1,
    rounded up to 2^(g+1) for clean arithmetic. -/
def N_Val (g : Nat) : Nat := 2 ^ (g + 1)

/-- Number of distinct endomorphisms at grade g. -/
def N_End (g : Nat) : Nat := N_Val g ^ N_Val g

-- ═══════════════════════════════════════════════════════════
-- Polynomial bounds
-- ═══════════════════════════════════════════════════════════

/-- A polynomial bound: p(n) = n^degree + constant. -/
structure PolyBound where
  degree : Nat
  constant : Nat

def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  n ^ p.degree + p.constant

/-- PolyBoundedConstruction: f_end(g) ≤ f_val(g + p(g)) for all g. -/
def PolyBoundedConstruction (f_end f_val : Nat → Nat) (p : PolyBound) : Prop :=
  ∀ g, f_end g ≤ f_val (g + p.eval g)

-- ═══════════════════════════════════════════════════════════
-- Arithmetic helpers
-- ═══════════════════════════════════════════════════════════

private theorem N_Val_ge_2 (g : Nat) : N_Val g ≥ 2 := by
  unfold N_Val
  calc 2 ^ (g + 1) ≥ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    _ = 2 := by omega

private theorem two_pow_strict_mono {m n : Nat} (h : m < n) : 2 ^ m < 2 ^ n :=
  Nat.pow_lt_pow_right (by omega : 1 < 2) h

private theorem two_pow_gt_n : ∀ n, 2 ^ n > n := by
  intro n; induction n with
  | zero => decide
  | succ k ih => have := Nat.pow_succ 2 k; have := Nat.one_le_two_pow (n := k); omega

private theorem two_pow_ge_sq (m : Nat) (hm : m ≥ 4) : 2 ^ m ≥ m * m := by
  induction m with
  | zero => omega
  | succ k ih =>
    match Nat.lt_or_ge k 4 with
    | Or.inl hk =>
      have hk3 : k = 3 := by omega
      subst hk3; decide
    | Or.inr hk =>
      have ihk := ih hk
      have h_pow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      have h_kk : k * k ≥ 4 * k := Nat.mul_le_mul_right k hk
      have h_expand : (k + 1) * (k + 1) = k * k + k + k + 1 := by ring
      rw [h_pow, h_expand]; omega

private theorem pow_self_ge_two_pow (a : Nat) (ha : a ≥ 2) : a ^ a ≥ 2 ^ a :=
  Nat.pow_le_pow_left ha a

-- ═══════════════════════════════════════════════════════════
-- The growth gap
-- ═══════════════════════════════════════════════════════════

/-- For any d c, there exists g with 2^(g+1) > g + g^d + c + 1. -/
private theorem exp_dominates_poly_sum (d c : Nat) :
    ∃ g, 2 ^ (g + 1) > g + g ^ d + c + 1 := by
  let m := d + c + 4
  refine ⟨2 ^ m, ?_⟩
  have hm_ge : m ≥ 4 := by omega
  have h_gd : (2 ^ m) ^ d = 2 ^ (m * d) := by rw [← Nat.pow_mul]
  have h_md_lt : m * d < 2 ^ m := by
    have h1 : m * d ≤ m * (m - 4) := Nat.mul_le_mul_left m (by omega)
    have h2 : m * (m - 4) < m * m :=
      Nat.mul_lt_mul_of_pos_left (by omega : m - 4 < m) (by omega : m > 0)
    have h3 : m * m ≤ 2 ^ m := two_pow_ge_sq m hm_ge
    omega
  have h_tower_gt_md : 2 ^ (2 ^ m) > 2 ^ (m * d) := two_pow_strict_mono h_md_lt
  have h_tower_gt_m : 2 ^ (2 ^ m) > 2 ^ m := two_pow_strict_mono (two_pow_gt_n m)
  have h_c_lt : c + 1 < 2 ^ m := by
    calc c + 1 < c + 4 := by omega
      _ ≤ m := by omega
      _ < 2 ^ m := two_pow_gt_n m
  have h_double : 2 ^ (2 ^ m + 1) = 2 * 2 ^ (2 ^ m) := by
    have : 2 ^ (2 ^ m + 1) = 2 ^ (2 ^ m) * 2 := Nat.pow_succ 2 (2 ^ m); omega
  rw [h_double, h_gd]
  have h_second : 2 ^ (2 ^ m) > 2 ^ m + (c + 1) := by
    have : 2 ^ (2 ^ m) ≥ 2 * 2 ^ m := by
      have h1 : 2 ^ (2 ^ m) ≥ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (two_pow_gt_n m)
      have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega
    omega
  omega

/-- The growth gap survives polynomial overhead. -/
theorem growth_gap_survives_poly (p : PolyBound) :
    ∃ g, N_End g > N_Val (g + p.eval g) := by
  obtain ⟨g, hg⟩ := exp_dominates_poly_sum p.degree p.constant
  refine ⟨g, ?_⟩
  unfold N_End N_Val PolyBound.eval
  show (2 ^ (g + 1)) ^ (2 ^ (g + 1)) > 2 ^ (g + (g ^ p.degree + p.constant) + 1)
  have h_base_ge : 2 ^ (g + 1) ≥ 2 := N_Val_ge_2 g
  have h_tower : (2 ^ (g + 1)) ^ (2 ^ (g + 1)) ≥ 2 ^ (2 ^ (g + 1)) :=
    pow_self_ge_two_pow (2 ^ (g + 1)) h_base_ge
  have h_hg' : g + (g ^ p.degree + p.constant) + 1 < 2 ^ (g + 1) := by omega
  have h_exp_mono : 2 ^ (2 ^ (g + 1)) > 2 ^ (g + (g ^ p.degree + p.constant) + 1) :=
    two_pow_strict_mono h_hg'
  omega

/-- No polynomial makes N_End ≤ N_Val work. -/
theorem construction_super_poly :
    ∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p := by
  intro p h
  obtain ⟨g, hg⟩ := growth_gap_survives_poly p
  exact Nat.not_le.mpr hg (h g)

end OneEquation
