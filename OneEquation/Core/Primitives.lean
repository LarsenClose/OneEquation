/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/Primitives.lean — Core Primitives

Two objects, two morphisms, one equation. The foundation from which
the full computational grammar is derived.

Architecture:
  Layer 0    Retraction         one equation, σ idempotent, regime undetermined
  Layer 1    GradedRetraction   grade measures σ's distance from identity
  Layer 1.5  RetractionModel    single-carrier retraction, pre-semantic (no grade)
  Layer 2    GRM                extends RetractionModel with grade
  Layer 3    FullRetraction     both equations, σ = id, question closed
-/
import Mathlib.Tactic

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Layer 0: Retraction
-- Two objects, two morphisms, one equation.
-- ═══════════════════════════════════════════════════════════

/-- A retraction: two types X and Y, morphisms α : X → Y and β : Y → X,
    with α ∘ β = id on Y. The dual composition σ = β ∘ α is an idempotent
    endomorphism on X. -/
structure Retraction where
  X : Type
  Y : Type
  α : X → Y
  β : Y → X
  α_β : ∀ y, α (β y) = y

/-- The dual composition β ∘ α. Endomorphism on X. -/
def Retraction.σ (R : Retraction) (x : R.X) : R.X :=
  R.β (R.α x)

/-- σ is idempotent. The retraction equation fires inside the
    chained composition: β(α(β(α(x)))) = β(α(x)) by α_β. -/
theorem Retraction.σ_idempotent (R : Retraction) :
    ∀ x, R.σ (R.σ x) = R.σ x := by
  intro x
  show R.β (R.α (R.β (R.α x))) = R.β (R.α x)
  rw [R.α_β]

/-- α absorbs σ: α ∘ σ = α. Applying σ before α has no effect. -/
theorem Retraction.α_σ (R : Retraction) :
    ∀ x, R.α (R.σ x) = R.α x := by
  intro x
  show R.α (R.β (R.α x)) = R.α x
  rw [R.α_β]

/-- On Im(σ), both compositions are identity: the retraction equation gives
    α(β(α(σ(x)))) = α(σ(x)), and idempotence gives σ(σ(x)) = σ(x). -/
theorem Retraction.σ_image_full_iso (R : Retraction) (x : R.X) :
    R.α (R.β (R.α (R.σ x))) = R.α (R.σ x) ∧
    R.σ (R.σ x) = R.σ x :=
  ⟨by rw [R.α_β], R.σ_idempotent x⟩

/-- If P is preserved by σ and some x satisfies P,
    then a fixed point of σ satisfies P. -/
theorem Retraction.witness_search (R : Retraction)
    (P : R.X → Prop) (h_pres : ∀ x, P x → P (R.σ x))
    (hex : ∃ x, P x) :
    ∃ x, R.σ x = x ∧ P x := by
  obtain ⟨x, hx⟩ := hex
  exact ⟨R.σ x, R.σ_idempotent x, h_pres x hx⟩

/-- On finite types, the retraction forces full isomorphism.
    β injective (from α_β) + finite → β surjective → σ = id. -/
theorem Retraction.fin_σ_eq_id (n : Nat) (α β : Fin n → Fin n)
    (h : ∀ y, α (β y) = y) :
    ∀ x, β (α x) = x := by
  have h_inj : Function.Injective β := by
    intro a b hab; have := congr_arg α hab; simp [h] at this; exact this
  have h_surj : Function.Surjective β := Finite.surjective_of_injective h_inj
  intro x
  obtain ⟨y, hy⟩ := h_surj x
  calc β (α x)
      = β (α (β y)) := by rw [hy]
    _ = β y := by rw [h]
    _ = x := hy

-- ═══════════════════════════════════════════════════════════
-- Layer 1: GradedRetraction
-- Grade measures σ's distance from identity.
-- ═══════════════════════════════════════════════════════════

/-- A retraction equipped with a grade function on X.
    Grade measures complexity; gradeGap measures σ's effect on it. -/
structure GradedRetraction extends Retraction where
  grade : toRetraction.X → Nat

/-- The grade gap: how much σ changes the grade of x. -/
def GradedRetraction.gradeGap (G : GradedRetraction) (x : G.X) : Int :=
  (G.grade (G.toRetraction.σ x) : Int) - (G.grade x : Int)

/-- On Fix(σ), the grade gap is zero. -/
theorem GradedRetraction.fixed_zero_gap (G : GradedRetraction)
    (x : G.X) (hx : G.toRetraction.σ x = x) :
    G.gradeGap x = 0 := by
  simp [gradeGap, hx]

/-- On Im(σ), the grade gap is zero. From σ-idempotence. -/
theorem GradedRetraction.substrate_zero_gap (G : GradedRetraction) (x : G.X) :
    G.gradeGap (G.toRetraction.σ x) = 0 :=
  G.fixed_zero_gap (G.toRetraction.σ x) (G.toRetraction.σ_idempotent x)

-- ═══════════════════════════════════════════════════════════
-- Layer 1.5: RetractionModel
-- The single-carrier retraction. Pre-semantic: no grade.
-- ═══════════════════════════════════════════════════════════

/-- A single-carrier retraction model: carrier with fold/unfold
    and the retraction equation. No grade — this is pre-semantic.
    The full computational grammar (selfApp, fixed points, witness
    search) is available at this level. -/
structure RetractionModel where
  carrier : Type
  fold : carrier → carrier
  unfold : carrier → carrier
  roundtrip : ∀ x, fold (unfold x) = x

/-- selfApp = unfold ∘ fold. The section endomorphism. -/
def RetractionModel.selfApp (R : RetractionModel) (x : R.carrier) : R.carrier :=
  R.unfold (R.fold x)

/-- selfApp is idempotent. -/
theorem RetractionModel.selfApp_idempotent (R : RetractionModel) :
    ∀ x, R.selfApp (R.selfApp x) = R.selfApp x := by
  intro x
  show R.unfold (R.fold (R.unfold (R.fold x))) = R.unfold (R.fold x)
  rw [R.roundtrip]

/-- Every RetractionModel is a Retraction with X = Y = carrier. -/
def RetractionModel.toRetraction (R : RetractionModel) : Retraction where
  X := R.carrier
  Y := R.carrier
  α := R.fold
  β := R.unfold
  α_β := R.roundtrip

/-- selfApp = σ on the underlying Retraction. -/
theorem RetractionModel.selfApp_eq_σ (R : RetractionModel) (x : R.carrier) :
    R.selfApp x = R.toRetraction.σ x := rfl

/-- Full isomorphism on Im(selfApp). -/
theorem RetractionModel.selfApp_image_full_iso (R : RetractionModel) (x : R.carrier) :
    R.fold (R.unfold (R.selfApp x)) = R.selfApp x ∧
    R.unfold (R.fold (R.selfApp x)) = R.selfApp x :=
  ⟨R.roundtrip (R.selfApp x), R.selfApp_idempotent x⟩

/-- If P is preserved by selfApp and some x satisfies P,
    then a fixed point of selfApp satisfies P. -/
theorem RetractionModel.witness_search (R : RetractionModel)
    (P : R.carrier → Prop) (h_pres : ∀ x, P x → P (R.selfApp x))
    (hex : ∃ x, P x) :
    ∃ x, R.selfApp x = x ∧ P x := by
  obtain ⟨x, hx⟩ := hex
  exact ⟨R.selfApp x, R.selfApp_idempotent x, h_pres x hx⟩

/-- On finite carriers, selfApp = id. -/
theorem RetractionModel.fin_selfApp_eq_id (n : Nat) (fold unfold : Fin n → Fin n)
    (roundtrip : ∀ x, fold (unfold x) = x) :
    ∀ x, unfold (fold x) = x := by
  have h_inj : Function.Injective unfold := by
    intro a b hab; have := congr_arg fold hab; simp [roundtrip] at this; exact this
  have h_surj : Function.Surjective unfold := Finite.surjective_of_injective h_inj
  intro x
  obtain ⟨y, hy⟩ := h_surj x
  calc unfold (fold x)
      = unfold (fold (unfold y)) := by rw [hy]
    _ = unfold y := by rw [roundtrip]
    _ = x := hy

-- ═══════════════════════════════════════════════════════════
-- Layer 2: GRM (Graded Reflexive Model)
-- Extends RetractionModel with grade. The single-carrier
-- specialization with semantics (grade) determined.
-- ═══════════════════════════════════════════════════════════

/-- The graded reflexive model. Extends RetractionModel with a grade
    function. Grade is the semantic determination — adding it collapses
    the regime to a specific position. -/
structure GRM extends RetractionModel where
  grade : toRetractionModel.carrier → Nat

/-- selfApp = unfold ∘ fold. The section endomorphism. -/
def GRM.selfApp (M : GRM) (x : M.carrier) : M.carrier :=
  M.unfold (M.fold x)

/-- selfApp is idempotent. -/
theorem GRM.selfApp_idempotent (M : GRM) :
    ∀ x, M.selfApp (M.selfApp x) = M.selfApp x := by
  intro x
  show M.unfold (M.fold (M.unfold (M.fold x))) = M.unfold (M.fold x)
  rw [M.roundtrip]

/-- Every GRM is a GradedRetraction. -/
def GRM.toGradedRetraction (M : GRM) : GradedRetraction where
  X := M.carrier
  Y := M.carrier
  α := M.fold
  β := M.unfold
  α_β := M.roundtrip
  grade := M.grade

/-- selfApp = σ at the collapsed level. -/
theorem GRM.selfApp_eq_σ (M : GRM) (x : M.carrier) :
    M.selfApp x = M.toGradedRetraction.toRetraction.σ x := rfl

/-- Full isomorphism on Im(selfApp): both roundtrip and idempotence hold. -/
theorem GRM.selfApp_image_full_iso (M : GRM) (x : M.carrier) :
    M.fold (M.unfold (M.selfApp x)) = M.selfApp x ∧
    M.unfold (M.fold (M.selfApp x)) = M.selfApp x :=
  ⟨M.roundtrip (M.selfApp x), M.selfApp_idempotent x⟩

/-- Grade gap for a GRM. -/
def GRM.gradeGap (M : GRM) (x : M.carrier) : Int :=
  (M.grade (M.selfApp x) : Int) - (M.grade x : Int)

/-- Zero grade gap on the substrate. -/
theorem GRM.substrate_zero_gap (M : GRM) (x : M.carrier) :
    M.gradeGap (M.selfApp x) = 0 := by
  unfold gradeGap
  simp [M.selfApp_idempotent x]

/-- If P is preserved by selfApp and some x satisfies P,
    then a fixed point of selfApp satisfies P. -/
theorem GRM.universal_witness_search (M : GRM)
    (P : M.carrier → Prop) (h_pres : ∀ x, P x → P (M.selfApp x))
    (hex : ∃ x, P x) :
    ∃ x, M.selfApp x = x ∧ P x := by
  obtain ⟨x, hx⟩ := hex
  exact ⟨M.selfApp x, M.selfApp_idempotent x, h_pres x hx⟩

/-- On finite carriers, selfApp = id. -/
theorem GRM.fin_selfApp_eq_id (n : Nat) (fold unfold : Fin n → Fin n)
    (roundtrip : ∀ x, fold (unfold x) = x) :
    ∀ x, unfold (fold x) = x := by
  have h_inj : Function.Injective unfold := by
    intro a b hab; have := congr_arg fold hab; simp [roundtrip] at this; exact this
  have h_surj : Function.Surjective unfold := Finite.surjective_of_injective h_inj
  intro x
  obtain ⟨y, hy⟩ := h_surj x
  calc unfold (fold x)
      = unfold (fold (unfold y)) := by rw [hy]
    _ = unfold y := by rw [roundtrip]
    _ = x := hy

/-- GRM.selfApp = RetractionModel.selfApp on the underlying model. -/
theorem GRM.selfApp_eq_rm_selfApp (M : GRM) (x : M.carrier) :
    M.selfApp x = M.toRetractionModel.selfApp x := rfl

-- ═══════════════════════════════════════════════════════════
-- Layer 3: FullRetraction
-- Both equations. σ = id. The question is closed.
-- ═══════════════════════════════════════════════════════════

/-- A full retraction: both α ∘ β = id on Y and β ∘ α = id on X.
    X and Y are isomorphic. σ collapses to identity. -/
structure FullRetraction extends Retraction where
  β_α : ∀ x, toRetraction.β (toRetraction.α x) = x

/-- σ = id on X. Immediate from β_α. -/
theorem FullRetraction.σ_eq_id (F : FullRetraction) :
    ∀ x, F.toRetraction.σ x = x :=
  F.β_α

/-- Both composition directions are identity. -/
theorem FullRetraction.iso (F : FullRetraction) :
    (∀ y, F.toRetraction.α (F.toRetraction.β y) = y) ∧
    (∀ x, F.toRetraction.β (F.toRetraction.α x) = x) :=
  ⟨F.toRetraction.α_β, F.β_α⟩

/-- A GRM with selfApp = id upgrades to FullRetraction.
    selfApp = id means unfold ∘ fold = id, completing the isomorphism.
    This closes the circle: Layer 2 (GRM) + selfApp = id = Layer 3 (FullRetraction). -/
def GRM.toFullRetraction (M : GRM) (h : ∀ x, M.selfApp x = x) : FullRetraction where
  X := M.carrier
  Y := M.carrier
  α := M.fold
  β := M.unfold
  α_β := M.roundtrip
  β_α := h

end OneEquation
