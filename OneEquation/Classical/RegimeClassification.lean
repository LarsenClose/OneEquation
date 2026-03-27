/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/RegimeClassification.lean — Classical Regime Classification

The classical GRM lives in regime B: selfApp factors through
headerLen, SelfAppBounded holds, SelfAppUnbounded does not.
-/
import OneEquation.Classical.Instantiation

set_option autoImplicit false

namespace OneEquation

variable (h : SelfAppHeader)

/-- selfApp factors through headerLen.
    Self-reference costs headerLen bits. -/
theorem classicalGRM_factorsThrough :
    FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen := by
  intro x hx
  simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold, grade,
             List.length_append, List.length_drop, h.headerLen_eq] at hx ⊢
  omega

/-- classicalGRM satisfies SelfAppBounded. -/
theorem classicalGRM_SelfAppBounded : SelfAppBounded (classicalGRM h) :=
  ⟨h.headerLen, classicalGRM_factorsThrough h⟩

/-- classicalGRM does not have SelfAppUnbounded. -/
theorem classicalGRM_not_selfAppUnbounded :
    ¬SelfAppUnbounded (classicalGRM h) := by
  intro ⟨overflows⟩
  obtain ⟨x, hxd, hxsa⟩ := overflows h.headerLen
  have : (classicalGRM h).grade ((classicalGRM h).selfApp x) ≤ h.headerLen :=
    classicalGRM_factorsThrough h x hxd
  omega

end OneEquation
