/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/CarrierCounting.lean — The Two-Level Naming Gap

Bridges the carrier architecture (Core/CarrierArchitecture.lean) to the
counting engine (Classical/CountingEngine.lean), making explicit the
two-level naming gap on the classical carrier.

The classical carrier exhibits a two-level naming gap:
  Level 1 (elements): naming succeeds at drift = headerLen.
    The carrier architecture's drift_extension_iff shows the drifted
    naming layer exists because selfApp increases grade by at most headerLen.
    The minimum admissible drift is exactly headerLen — no less suffices.
  Level 2 (endomorphisms): naming fails at every polynomial.
    N_End(g) >> N_Val(g + p(g)) for all polynomials p — the behavior space
    vastly exceeds the description space.

Contrast: T(M) — transports on any GRM — always admits the strict naming
layer (selfApp = id). The meta-level is always frictionless. The classical
carrier is not.

Same carrier, two levels, opposite answers. This is the structural content
of the naming gap: elements can be named with bounded
overhead (headerLen), but the strict naming layer doesn't exist, and
behaviors cannot be named with any polynomial overhead.
-/
import OneEquation.Core.CarrierArchitecture
import OneEquation.Core.Transport
import OneEquation.Core.CertifyExtract
import OneEquation.Classical.CountingEngine
import OneEquation.Classical.RegimeClassification

set_option autoImplicit false

namespace OneEquation

variable (h : SelfAppHeader)

-- ════════════════════════════════════════════════════════════
-- Level 1: Element naming succeeds at drift = headerLen
-- The carrier architecture's iff-characterization applies directly.
-- tmSelfApp_grade_bounded provides the RHS of drift_extension_iff.
-- ════════════════════════════════════════════════════════════

/-- classicalGRM admits a drifted naming layer at drift = headerLen.
    Proof: tmSelfApp_grade_bounded gives ∀ x, grade(selfApp x) ≤ grade(x) + headerLen,
    which is exactly the RHS of drift_extension_iff. -/
theorem classicalGRM_admits_drift :
    Nonempty (GRM.DriftCompatibleExtension (classicalGRM h) h.headerLen) := by
  rw [GRM.drift_extension_iff]
  exact tmSelfApp_grade_bounded h

/-- The strict naming layer (drift = 0) does NOT exist when headerLen > 0.
    Witness: selfApp([]) = header, with grade = headerLen > 0 = grade([]).
    Uses the same simp set as classicalGRM_factorsThrough in RegimeClassification. -/
theorem classicalGRM_no_strict_extension (hne : h.headerLen > 0) :
    ¬Nonempty (GRM.GradeCompatibleExtension (classicalGRM h)) := by
  rw [GRM.grade_compatible_extension_iff]
  intro hall
  have := hall ([] : BinString)
  -- After simp: grade(h.header ++ [].drop headerLen) ≤ [].length
  -- reduces to: headerLen ≤ 0, contradicting hne
  have heq := h.headerLen_eq
  simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold, grade,
             List.length_append, List.length_drop, List.length_nil] at this
  omega

-- ════════════════════════════════════════════════════════════
-- Minimum drift and FiniteDrift
-- The drift boundary is exact: headerLen is the minimum.
-- ════════════════════════════════════════════════════════════

/-- classicalGRM does NOT admit drift k for any k < headerLen.
    Witness: selfApp([]) = header has grade headerLen > 0 + k.
    The drift boundary is exact — headerLen is the minimum admissible drift. -/
theorem classicalGRM_minimum_drift {k : Nat} (hk : k < h.headerLen) :
    ¬Nonempty (GRM.DriftCompatibleExtension (classicalGRM h) k) := by
  rw [GRM.drift_extension_iff]
  intro hall
  have := hall ([] : BinString)
  have heq := h.headerLen_eq
  simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold, grade,
             List.length_append, List.length_drop, List.length_nil] at this
  omega

/-- classicalGRM has FiniteDrift: drift = headerLen is admissible. -/
theorem classicalGRM_finiteDrift :
    GRM.FiniteDrift (classicalGRM h) :=
  ⟨h.headerLen, classicalGRM_admits_drift h⟩

-- ════════════════════════════════════════════════════════════
-- Contrast: T(M) always admits strict extension
-- The meta-level is always frictionless. The object level is not.
-- ════════════════════════════════════════════════════════════

/-- T(M) — transports on any GRM — always admits the strict naming layer.
    selfApp = id on T(M) (transport_selfApp_eq_id), so grade(selfApp t) = grade(t).
    The meta-level is always in Group C: naming is free, the substrate is everything. -/
theorem transportGRM_admits_strict_extension (M : GRM) :
    Nonempty (GRM.GradeCompatibleExtension (transportGRM M)) :=
  (GRM.grade_compatible_extension_iff (transportGRM M)).mpr
    fun t => by rw [transport_selfApp_eq_id]

/-- T(M) upgrades to FullRetraction: both compositions are identity.
    selfApp = id means the GRM is a full isomorphism — the question is closed. -/
def transportGRM_fullRetraction (M : GRM) : FullRetraction :=
  GRM.toFullRetraction (transportGRM M) (transport_selfApp_eq_id M)

-- ════════════════════════════════════════════════════════════
-- Bounded certify/extract asymmetry on classicalGRM
-- Certify (fold) is free through summarization.
-- Extract (selfApp) costs exactly headerLen — permanently.
-- ════════════════════════════════════════════════════════════

/-- The zero projection on classicalGRM: maps every string to [].
    Fold-compatible because fold([]) = [].drop headerLen = [] for any headerLen.
    This is the minimal retraction projection (target_grade = 0). -/
def classicalGRM_zeroCompatibleProjection :
    CompatibleProjection (classicalGRM h) where
  project := fun _ => ([] : BinString)
  target_grade := 0
  h_reduces := fun _ => by simp [classicalGRM, classicalRM, grade]
  h_idempotent := fun _ => rfl
  h_fold_compat := fun _ => by simp [classicalGRM, classicalRM, tmFold]

/-- The bounded certify/extract asymmetry for classicalGRM.
    - Certify (fold) commutes with the zero projection: zero cost.
    - Extract (selfApp) does not commute: selfApp([]) = header ≠ [] when
      headerLen > 0. The extraction cost is exactly headerLen.
    - Drift bound: selfApp increases grade by at most headerLen. -/
def classicalGRM_bounded_certify_extract (hne : h.headerLen > 0) :
    BoundedCertifyExtractAsymmetry (classicalGRM h) h.headerLen :=
  boundedCertifyExtractAsymmetry_of_witness (classicalGRM h) h.headerLen
    (tmSelfApp_grade_bounded h)
    (classicalGRM_zeroCompatibleProjection h)
    (fun x hx => by
      simp only [classicalGRM, classicalRM, grade] at hx
      exact (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)).symm)
    ([] : BinString)
    (by simp [classicalGRM, classicalRM, grade])
    (by show (classicalGRM h).grade ((classicalGRM h).selfApp ([] : BinString)) > 0
        simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold, grade,
                   List.length_append, List.length_drop, List.length_nil]
        have := h.headerLen_eq; omega)

/-- The drift bound is tight: selfApp increases the empty string's grade
    by exactly headerLen. The extraction cost is achieved, not just bounded. -/
theorem classicalGRM_drift_exact :
    (classicalGRM h).grade ((classicalGRM h).selfApp ([] : BinString)) = h.headerLen := by
  simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold, grade,
             List.length_append, List.length_drop, List.length_nil, h.headerLen_eq]
  omega

-- ════════════════════════════════════════════════════════════
-- The two-level naming gap
-- The two-level naming gap on the classical carrier.
-- ════════════════════════════════════════════════════════════

/-- THE TWO-LEVEL NAMING GAP for the classical carrier.

    For any naming convention with positive header length, this is
    the two-level naming gap on the classical carrier:

    (1) Element naming succeeds at drift = headerLen.
        The drifted naming layer exists: selfApp increases grade by at most
        headerLen, satisfying drift_extension_iff. The naming layer is
        unique (instSubsingleton) — the grade on Fix(selfApp) is forced.
        headerLen is the minimum admissible drift (classicalGRM_minimum_drift).

    (2) Strict element naming fails.
        The strict naming layer (drift = 0) does not exist: selfApp
        increases the empty string's grade by headerLen > 0.
        Contrast: T(M) always admits the strict layer — the meta-level
        is always frictionless (transportGRM_admits_strict_extension).

    (3) Function naming fails at every polynomial.
        N_End(g) = N_Val(g)^N_Val(g) vastly exceeds N_Val(g + p(g))
        for any polynomial p. The behavior space (endomorphisms on
        grade-≤g strings) super-polynomially exceeds the description
        space (strings within polynomial overhead). This is an
        information-theoretic gap about describability, not computability —
        on finite domains (grade-g strings), ALL functions are computable
        via lookup tables. -/
theorem classicalGRM_two_level_naming_gap (hne : h.headerLen > 0) :
    -- (1) Element naming succeeds at drift = headerLen
    Nonempty (GRM.DriftCompatibleExtension (classicalGRM h) h.headerLen) ∧
    -- (2) Strict element naming fails (drift = 0 uninhabitable)
    ¬Nonempty (GRM.GradeCompatibleExtension (classicalGRM h)) ∧
    -- (3) Function naming fails at every polynomial
    (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p) :=
  ⟨classicalGRM_admits_drift h,
   classicalGRM_no_strict_extension h hne,
   construction_super_poly⟩

end OneEquation
