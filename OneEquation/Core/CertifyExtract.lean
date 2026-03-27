/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/CertifyExtract.lean — Certify/Extract Asymmetry

The certify/extract distinction at the structural level. Projection
summarizes carrier elements (reduces grade, idempotent). The key
asymmetry: fold (verification) commutes with compatible projections,
but selfApp (extraction) does not.

Two levels of the asymmetry:
  - SelfAppUnbounded (Separation): extraction blocked at every projection grade.
  - Positive drift (Group B): extraction blocked at projection grades below
    the drift. The drift k is the irreducible cost of search through
    any grade-reducing summary.

STATUS: 0 sorry.
-/
import OneEquation.Core.Regime

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Section 1: Projection
-- ═══════════════════════════════════════════════════════════

/-- A projection on a GRM: reduces grade, idempotent.
    Projections summarize carrier elements by discarding structure
    above a target grade. -/
structure Projection (M : GRM) where
  /-- The projection map. -/
  project : M.carrier → M.carrier
  /-- Target grade bound. -/
  target_grade : Nat
  /-- Projection reduces grade to at most target_grade. -/
  h_reduces : ∀ x, M.grade (project x) ≤ target_grade
  /-- Projection is idempotent. -/
  h_idempotent : ∀ x, project (project x) = project x

-- ═══════════════════════════════════════════════════════════
-- Section 2: Certify and Extract
-- ═══════════════════════════════════════════════════════════

/-- Certify-preservation: fold commutes with projection.
    Certification survives summarization. -/
def Projection.preservesCertify {M : GRM} (p : Projection M) : Prop :=
  ∀ x, M.fold (p.project x) = p.project (M.fold x)

/-- Extract-blocking: selfApp does NOT commute with projection.
    Extraction fails through summarization. -/
def Projection.blocksExtract {M : GRM} (p : Projection M) : Prop :=
  ∃ x, M.selfApp (p.project x) ≠ p.project (M.selfApp x)

-- ═══════════════════════════════════════════════════════════
-- Section 3: Compatible projections
-- ═══════════════════════════════════════════════════════════

/-- A fold-compatible projection: fold commutes with project.
    This is a genuine structural property — not all projections
    have it. -/
structure CompatibleProjection (M : GRM) extends Projection M where
  /-- fold commutes with project. -/
  h_fold_compat : ∀ x, M.fold (project x) = project (M.fold x)

/-- Compatible projections preserve certify. -/
theorem compatible_preserves_certify (M : GRM)
    (p : CompatibleProjection M) :
    p.toProjection.preservesCertify :=
  p.h_fold_compat

-- ═══════════════════════════════════════════════════════════
-- Section 4: Extract blocking under SelfAppUnbounded
-- ═══════════════════════════════════════════════════════════

/-- SelfAppUnbounded implies projection blocks extract for any
    retraction-like projection (project(x) = x when grade(x) ≤ target_grade).

    Proof: hub gives x with grade(x) ≤ target_grade and
    grade(selfApp(x)) > target_grade. Since project(x) = x,
    if selfApp commuted with project then selfApp(x) = project(selfApp(x)),
    so grade(selfApp(x)) ≤ target_grade. Contradiction. -/
theorem projection_blocks_extract_of_unbounded (M : GRM)
    (hub : SelfAppUnbounded M) (p : Projection M)
    (h_retract : ∀ x, M.grade x ≤ p.target_grade → p.project x = x) :
    p.blocksExtract := by
  obtain ⟨x, hle, hgt⟩ := hub.overflows p.target_grade
  refine ⟨x, ?_⟩
  intro heq
  rw [h_retract x hle] at heq
  have hred : M.grade (p.project (M.selfApp x)) ≤ p.target_grade := p.h_reduces _
  rw [← heq] at hred
  omega

-- ═══════════════════════════════════════════════════════════
-- Section 4b: Extract blocking with explicit witness
-- Generalizes Section 4 beyond SelfAppUnbounded to any model
-- with a selfApp-overflow witness at the projection's target grade.
-- ═══════════════════════════════════════════════════════════

/-- Any retraction projection blocks extract if there exists a witness
    whose selfApp overflows the projection's target grade.
    Generalizes projection_blocks_extract_of_unbounded: SelfAppUnbounded
    provides a witness at every grade; here one witness suffices. -/
theorem projection_blocks_extract_of_witness (M : GRM)
    (p : Projection M) (witness : M.carrier)
    (h_retract : ∀ y, M.grade y ≤ p.target_grade → p.project y = y)
    (hle : M.grade witness ≤ p.target_grade)
    (hgt : M.grade (M.selfApp witness) > p.target_grade) :
    p.blocksExtract := by
  refine ⟨witness, ?_⟩
  intro heq
  rw [h_retract witness hle] at heq
  have hred : M.grade (p.project (M.selfApp witness)) ≤ p.target_grade := p.h_reduces _
  rw [← heq] at hred
  omega

-- ═══════════════════════════════════════════════════════════
-- Section 4c: Bounded certify/extract asymmetry (Group B)
-- The right version for models with finite positive drift.
-- ═══════════════════════════════════════════════════════════

/-- The bounded certify/extract asymmetry for Group B models.
    When selfApp has drift k > 0:
    - Certify (fold) commutes with projection: zero cost
    - Extract (selfApp) does not commute: irreducible cost bounded by drift
    The drift k is the permanent extraction overhead through summarization. -/
structure BoundedCertifyExtractAsymmetry (M : GRM) (drift : Nat) where
  proj : Projection M
  h_certify : proj.preservesCertify
  h_extract : proj.blocksExtract
  h_drift : ∀ x, M.grade (M.selfApp x) ≤ M.grade x + drift

/-- Construct a bounded certify/extract asymmetry from a fold-compatible
    retraction projection and a selfApp-overflow witness.
    The witness must have grade ≤ target_grade with selfApp grade > target_grade. -/
def boundedCertifyExtractAsymmetry_of_witness (M : GRM) (drift : Nat)
    (h_bound : ∀ x, M.grade (M.selfApp x) ≤ M.grade x + drift)
    (p : CompatibleProjection M)
    (h_retract : ∀ y, M.grade y ≤ p.target_grade → p.project y = y)
    (witness : M.carrier)
    (hle : M.grade witness ≤ p.target_grade)
    (hgt : M.grade (M.selfApp witness) > p.target_grade) :
    BoundedCertifyExtractAsymmetry M drift :=
  ⟨p.toProjection,
   compatible_preserves_certify M p,
   projection_blocks_extract_of_witness M p.toProjection witness h_retract hle hgt,
   h_bound⟩

-- ═══════════════════════════════════════════════════════════
-- Section 5: The certify/extract asymmetry
-- ═══════════════════════════════════════════════════════════

/-- The certify/extract asymmetry: a projection that preserves
    certify but blocks extract. Certification passes through
    summarization; extraction does not. -/
structure CertifyExtractAsymmetry (M : GRM) where
  proj : Projection M
  h_certify : proj.preservesCertify
  h_extract : proj.blocksExtract

/-- In a model with SelfAppUnbounded, any fold-compatible retraction
    projection yields a certify/extract asymmetry. -/
def certifyExtractAsymmetry_of_unbounded (M : GRM)
    (hub : SelfAppUnbounded M)
    (p : CompatibleProjection M)
    (h_retract : ∀ x, M.grade x ≤ p.target_grade → p.project x = x) :
    CertifyExtractAsymmetry M :=
  ⟨p.toProjection,
   compatible_preserves_certify M p,
   projection_blocks_extract_of_unbounded M hub p.toProjection h_retract⟩

-- ═══════════════════════════════════════════════════════════
-- Section 6: Projection collapse implies bounded selfApp
-- ═══════════════════════════════════════════════════════════

/-- If selfApp commutes with a retraction projection, then selfApp
    is grade-bounded at the projection's target grade.

    If project(x) = x for grade-bounded x, and selfApp commutes with
    project, then selfApp(x) = project(selfApp(x)), so
    grade(selfApp(x)) ≤ target_grade. -/
theorem selfApp_bounded_of_commuting_projection (M : GRM)
    (p : Projection M)
    (h_commutes : ∀ x, M.selfApp (p.project x) = p.project (M.selfApp x))
    (h_retract : ∀ x, M.grade x ≤ p.target_grade → p.project x = x) :
    FactorsThrough M M.selfApp p.target_grade := by
  intro x hx
  have heq := h_commutes x
  rw [h_retract x hx] at heq
  rw [heq]
  exact p.h_reduces _

-- ═══════════════════════════════════════════════════════════
-- Section 7: Conservativity
-- ═══════════════════════════════════════════════════════════

/-- trivialModel admits no certify/extract asymmetry.
    selfApp = id on Unit, so selfApp always commutes with any projection. -/
theorem trivialModel_no_asymmetry (pa : CertifyExtractAsymmetry trivialModel) :
    False := by
  obtain ⟨x, hne⟩ := pa.h_extract
  cases x
  apply hne
  show trivialModel.selfApp (pa.proj.project ()) =
       pa.proj.project (trivialModel.selfApp ())
  cases (trivialModel.selfApp (pa.proj.project ()))
  cases (pa.proj.project (trivialModel.selfApp ()))
  rfl

/-- standardModel (separation witness) has SelfAppUnbounded, so any
    fold-compatible retraction projection gives certify/extract asymmetry. -/
def standardModel_has_asymmetry
    (p : CompatibleProjection standardModel)
    (h_retract : ∀ x, standardModel.grade x ≤ p.target_grade → p.project x = x) :
    CertifyExtractAsymmetry standardModel :=
  certifyExtractAsymmetry_of_unbounded standardModel
    standardModel_selfAppUnbounded p h_retract

end OneEquation
