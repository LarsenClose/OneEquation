/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/AdmissibleEncoding.lean — Admissible Encoding

The computation model as a free parameter. An AdmissibleEncoding is a GRM
with a specific overhead bound on selfApp — the naming cost is finite and
known. Different admissible encodings produce different GRMs with different
regime properties. The classical TM is one instance.

The encoding is constrained by semantics (grade + overhead bound) but the
specific carrier, fold/unfold geometry, and grade function are free.

SameSemantics: two encodings of the same computational domain, connected
by bounded bijective translations commuting with selfApp. Regime properties
(finite drift, unbounded gap) transfer across same-semantics encodings.
-/
import OneEquation.Core.ReencodingInvariance

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- AdmissibleEncoding
-- ═══════════════════════════════════════════════════════════

/-- An admissible encoding: a GRM with a specific overhead bound on selfApp.
    The computation model enters through this interface — different encodings
    produce different GRMs. The overhead is the irreducible naming cost.

    - overhead = 0: selfApp is grade-non-increasing (Group C candidate)
    - overhead = headerLen: classical TM with fixed header (Group B)
    - The encoding does not determine the regime by itself — grade
      (semantics) must also be specified. But the overhead bounds what
      the regime can be. -/
structure AdmissibleEncoding extends GRM where
  overhead : Nat
  selfApp_bounded : ∀ x, toGRM.grade (toGRM.selfApp x) ≤ toGRM.grade x + overhead

/-- An AdmissibleEncoding admits drift at its overhead. -/
theorem AdmissibleEncoding.admitsDrift (E : AdmissibleEncoding) :
    Nonempty (GRM.DriftCompatibleExtension E.toGRM E.overhead) :=
  (E.toGRM.drift_extension_iff E.overhead).mpr E.selfApp_bounded

-- ═══════════════════════════════════════════════════════════
-- SameSemantics
-- ═══════════════════════════════════════════════════════════

/-- Two admissible encodings represent the same computation semantics
    when bounded bijective translations commute with selfApp.
    Regime properties transfer across same-semantics encodings
    via BoundedGRMEquiv. -/
structure SameSemantics (E₁ E₂ : AdmissibleEncoding) where
  translate : E₁.carrier → E₂.carrier
  translate_back : E₂.carrier → E₁.carrier
  roundtrip : ∀ x, translate_back (translate x) = x
  roundtrip' : ∀ x, translate (translate_back x) = x
  trans_overhead : Nat
  translate_bounded : ∀ x, E₂.grade (translate x) ≤ E₁.grade x + trans_overhead
  translate_back_bounded : ∀ x, E₁.grade (translate_back x) ≤ E₂.grade x + trans_overhead
  translate_compat : ∀ x,
    E₂.selfApp (translate x) = translate (E₁.selfApp x)

/-- SameSemantics induces BoundedGRMEquiv. -/
def SameSemantics.toBoundedGRMEquiv {E₁ E₂ : AdmissibleEncoding}
    (S : SameSemantics E₁ E₂) :
    BoundedGRMEquiv E₁.toGRM E₂.toGRM where
  f := S.translate
  g := S.translate_back
  gf := S.roundtrip
  fg := S.roundtrip'
  overhead := S.trans_overhead
  f_bounded := S.translate_bounded
  g_bounded := S.translate_back_bounded
  f_compat := S.translate_compat

end OneEquation
