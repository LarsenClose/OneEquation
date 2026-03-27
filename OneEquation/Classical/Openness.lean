/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Openness.lean — Framework Openness

The regime classification depends on headerLen:
  headerLen = 0: selfApp = id, Group C, no obstruction.
  headerLen > 0: selfApp ≠ id, Group B, classical_carrier_structure holds.

The framework classifies any fold/unfold geometry into
regimes A, B, or C. This file shows the classical geometry's
regime depends on a single parameter.
-/
import OneEquation.Classical.RegimeClassification

set_option autoImplicit false

namespace OneEquation

/-- At headerLen = 0, the obstruction vanishes.
    classicalGRM with an empty header has selfApp = id. -/
theorem zero_header_no_obstruction (h : SelfAppHeader) (h0 : h.headerLen = 0) :
    ∀ x, (classicalGRM h).selfApp x = x := by
  intro x
  simp [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold]
  have hlen : h.header.length = 0 := by rw [← h.headerLen_eq]; exact h0
  have hempty : h.header = [] := List.eq_nil_of_length_eq_zero hlen
  simp [hempty, h0]

end OneEquation
