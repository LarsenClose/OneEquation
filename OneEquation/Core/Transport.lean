/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/Transport.lean — Transport and Structural Maps

Two levels of transport and structural maps:

  Pre-semantic (RetractionModel level):
    Morphism, transportRM, FoldUnfoldSection — no grade.
    The nonclosure proof operates here.

  Graded (GRM level):
    Transport, transportGRM — grade-bounded maps.
    Regime-dependent results operate here.
-/
import OneEquation.Core.Regime

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Morphism and grade-free transport (RetractionModel level)
-- ═══════════════════════════════════════════════════════════

/-- An endomorphism on a RetractionModel's carrier. Grade-free. -/
structure Morphism (R : RetractionModel) where
  move : R.carrier → R.carrier

/-- The identity morphism. -/
def Morphism.identity (R : RetractionModel) : Morphism R where
  move := id

/-- The grade-free transport model. For any RetractionModel R,
    morphisms on R form a RetractionModel with selfApp = id. -/
def transportRM (R : RetractionModel) : RetractionModel where
  carrier := Morphism R
  fold := fun t => { move := fun x => R.fold (R.unfold (t.move x)) }
  unfold := id
  roundtrip := fun t => by
    simp only [id]
    cases t with
    | mk move =>
      simp only
      congr 1
      funext x; exact R.roundtrip (move x)

/-- transportRM has selfApp = id for any R. -/
theorem transportRM_selfApp_eq_id (R : RetractionModel) :
    ∀ t : (transportRM R).carrier,
      (transportRM R).selfApp t = t := by
  intro t
  simp only [RetractionModel.selfApp, transportRM, id]
  cases t with
  | mk move =>
    simp only
    congr 1
    funext x; exact R.roundtrip (move x)

-- ═══════════════════════════════════════════════════════════
-- FoldUnfoldSection (RetractionModel level)
-- ═══════════════════════════════════════════════════════════

/-- A fold-unfold section between RetractionModels. No grade condition.
    The weakest structural relationship. -/
structure FoldUnfoldSection (R₁ R₂ : RetractionModel) where
  map : R₁.carrier → R₂.carrier
  map_fold : ∀ x, map (R₁.fold x) = R₂.fold (map x)
  map_unfold : ∀ x, map (R₁.unfold x) = R₂.unfold (map x)

/-- FoldUnfoldSection commutes with selfApp. -/
theorem FoldUnfoldSection.map_selfApp {R₁ R₂ : RetractionModel}
    (φ : FoldUnfoldSection R₁ R₂) :
    ∀ x, φ.map (R₁.selfApp x) = R₂.selfApp (φ.map x) := by
  intro x
  show φ.map (R₁.unfold (R₁.fold x)) = R₂.unfold (R₂.fold (φ.map x))
  rw [φ.map_unfold, φ.map_fold]

-- ═══════════════════════════════════════════════════════════
-- Transport (GRM level, grade-bounded)
-- ═══════════════════════════════════════════════════════════

/-- A transport on M: a map with bounded grade increase. -/
structure Transport (M : GRM) where
  move : M.carrier → M.carrier
  overhead : Nat
  h_grade_bound : ∀ x, M.grade (move x) ≤ M.grade x + overhead

/-- The identity transport: no movement, zero overhead. -/
def Transport.identity (M : GRM) : Transport M where
  move := id
  overhead := 0
  h_grade_bound x := by simp

/-- The transport model T(M): transports on M form a GRM.
    fold applies M's roundtrip inside the transport.
    unfold is identity. grade is overhead. -/
def transportGRM (M : GRM) : GRM where
  carrier := Transport M
  fold := fun t => {
    move := fun x => M.fold (M.unfold (t.move x))
    overhead := t.overhead
    h_grade_bound := fun x => by rw [M.roundtrip]; exact t.h_grade_bound x }
  unfold := id
  roundtrip := fun t => by
    simp only [id]
    cases t with
    | mk move overhead h_grade_bound =>
      simp only
      congr 1
      funext x; exact M.roundtrip (move x)
  grade := fun t => t.overhead

/-- T(M) has selfApp = id for any M. The roundtrip fires inside the transport. -/
theorem transport_selfApp_eq_id (M : GRM) :
    ∀ t : (transportGRM M).carrier,
      (transportGRM M).selfApp t = t := by
  intro t
  simp only [GRM.selfApp, transportGRM, id]
  cases t with
  | mk move overhead h_grade_bound =>
    simp only
    congr 1
    funext x; exact M.roundtrip (move x)

-- ═══════════════════════════════════════════════════════════
-- Bridges between RM-level and GRM-level transport
-- ═══════════════════════════════════════════════════════════

/-- Transport.toMorphism: forget the grade bound. -/
def Transport.toMorphism {M : GRM} (t : Transport M) : Morphism M.toRetractionModel where
  move := t.move

/-- transportGRM fold agrees with transportRM fold via toMorphism. -/
theorem transportGRM_fold_via_transportRM (M : GRM) (t : Transport M) :
    ((transportGRM M).fold t).toMorphism =
    (transportRM M.toRetractionModel).fold t.toMorphism := rfl

end OneEquation
