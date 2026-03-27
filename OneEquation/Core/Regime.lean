/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/Regime.lean — Regime Classification

The measurement apparatus and regime question. Grade measures σ's distance
from identity. Three regimes: C (selfApp = id), B (SelfAppBounded, selfApp ≠ id),
Separation (SelfAppUnbounded). All three are inhabited (conservativity).
-/
import OneEquation.Core.Primitives

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Regime Predicates
-- ═══════════════════════════════════════════════════════════

/-- f factors through grade d on M: grade-bounded inputs produce grade-bounded outputs. -/
def FactorsThrough (M : GRM) (f : M.carrier → M.carrier) (d : Nat) : Prop :=
  ∀ x, M.grade x ≤ d → M.grade (f x) ≤ d

/-- SelfAppBounded: selfApp has some grade bound. -/
def SelfAppBounded (M : GRM) : Prop :=
  ∃ d, FactorsThrough M M.selfApp d

/-- SelfAppUnbounded: selfApp overflows every grade bound. -/
structure SelfAppUnbounded (M : GRM) where
  overflows : ∀ d, ∃ x, M.grade x ≤ d ∧ M.grade (M.selfApp x) > d

-- ═══════════════════════════════════════════════════════════
-- Core Theorems
-- ═══════════════════════════════════════════════════════════

/-- SelfAppUnbounded contradicts SelfAppBounded. -/
theorem separation (M : GRM) (hub : SelfAppUnbounded M) :
    ¬SelfAppBounded M := by
  intro ⟨d, hfact⟩
  obtain ⟨x, hle, hgt⟩ := hub.overflows d
  exact Nat.not_le.mpr hgt (hfact x hle)

/-- The three-way classification is irrefutable. -/
theorem classification_dn (M : GRM) :
    ¬¬((∀ x, M.selfApp x = x) ∨
        (SelfAppBounded M ∧ ¬(∀ x, M.selfApp x = x)) ∨
        ¬SelfAppBounded M) := by
  intro h
  apply h
  right; right
  intro ⟨d, hf⟩
  apply h
  by_cases hid : ∀ x, M.selfApp x = x
  · exact Or.inl hid
  · exact Or.inr (Or.inl ⟨⟨d, hf⟩, hid⟩)

/-- Grade-non-increasing selfApp contradicts SelfAppUnbounded. -/
theorem selfApp_nonincreasing_contradiction (M : GRM)
    (hub : SelfAppUnbounded M) (f : M.carrier → M.carrier)
    (h_eq : ∀ x, f x = M.selfApp x)
    (h_le : ∀ x, M.grade (f x) ≤ M.grade x) : False := by
  obtain ⟨x, hxd, hgt⟩ := hub.overflows 0
  have : M.grade (M.selfApp x) ≤ M.grade x := by rw [← h_eq]; exact h_le x
  omega

/-- SelfAppUnbounded ↔ ¬SelfAppBounded (classically). -/
theorem selfAppUnbounded_iff_not_SelfAppBounded (M : GRM) :
    SelfAppUnbounded M ↔ ¬SelfAppBounded M := by
  constructor
  · intro ⟨overflows⟩ ⟨d, hd⟩
    obtain ⟨x, hle, hgt⟩ := overflows d
    have := hd x hle
    omega
  · intro h
    constructor
    intro d
    by_contra hall
    push_neg at hall
    exact h ⟨d, hall⟩

-- ═══════════════════════════════════════════════════════════
-- Concrete Models (conservativity witnesses)
-- ═══════════════════════════════════════════════════════════

/-- Group C witness: carrier = Unit, selfApp = id. -/
def trivialModel : GRM where
  carrier := Unit; fold := id; unfold := id; roundtrip _ := rfl; grade _ := 0

/-- Group B witness: carrier = Nat, fold = ÷2, unfold = 2×, grade = id.
    selfApp rounds down to even. Bounded, not identity. -/
def retractionModel : GRM where
  carrier := Nat; fold x := x / 2; unfold x := 2 * x
  roundtrip x := by show (2 * x) / 2 = x; omega
  grade := id

/-- Grade function for the separation model: 0 for even, (x+1)/2 for odd. -/
def overflowGrade (x : Nat) : Nat := if x % 2 == 0 then 0 else (x + 1) / 2

/-- Separation witness: carrier = Nat, fold = ÷2, unfold = 2×+1.
    selfApp maps 2k to 2k+1, overflowing grade at every level. -/
def standardModel : GRM where
  carrier := Nat; fold x := x / 2; unfold x := 2 * x + 1
  roundtrip x := by show (2 * x + 1) / 2 = x; omega
  grade := overflowGrade

-- ═══════════════════════════════════════════════════════════
-- Conservativity
-- ═══════════════════════════════════════════════════════════

/-- Group C is inhabited: trivialModel has selfApp = id. -/
theorem group_C_inhabited :
    ∀ x, trivialModel.selfApp x = x := fun _ => rfl

/-- retractionModel has selfApp ≠ id. -/
theorem retractionModel_selfApp_ne_id :
    ∃ x, retractionModel.selfApp x ≠ x :=
  ⟨(1 : Nat), by dsimp [retractionModel, GRM.selfApp]; omega⟩

/-- retractionModel satisfies SelfAppBounded. -/
theorem retractionModel_SelfAppBounded : SelfAppBounded retractionModel :=
  ⟨0, fun x hx => by dsimp [retractionModel, GRM.selfApp] at *; omega⟩

/-- Group B is inhabited: retractionModel has selfApp ≠ id and SelfAppBounded. -/
theorem group_B_inhabited :
    (∃ x, retractionModel.selfApp x ≠ x) ∧ SelfAppBounded retractionModel :=
  ⟨retractionModel_selfApp_ne_id, retractionModel_SelfAppBounded⟩

/-- standardModel has SelfAppUnbounded. -/
theorem standardModel_selfAppUnbounded :
    SelfAppUnbounded standardModel := by
  constructor; intro d
  refine ⟨2 * d, ?_, ?_⟩
  · dsimp [standardModel, overflowGrade]; split <;> omega
  · dsimp [standardModel, GRM.selfApp, overflowGrade]
    split
    · rename_i h; simp at h
    · omega

/-- Separation is inhabited. -/
theorem separation_inhabited : SelfAppUnbounded standardModel :=
  standardModel_selfAppUnbounded

end OneEquation
