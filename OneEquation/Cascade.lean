/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Cascade.lean — The Determination Cascade

The complete hierarchy from retraction to the classical answer, showing
what is forced at each determination level and where the classical
carrier fits within the full picture.

Structure:
  Tiers 0-4  Universal framework (any GRM, any carrier)
  ─── DETERMINATION BOUNDARY ───
  Tier 5     Pre-semantic classical (carrier geometry, no grade)
  Tier 6     Post-semantic classical (grade = length, regime collapses)
  Tier 7     Complexity on the characterized carrier
  Tier 8     Answer space and openness

Every proof is a re-export from existing modules except:
  - regime_determines_answer (Tier 0-4): makes Group C → full isomorphism explicit
  - no_asymmetry_of_selfApp_eq_id (Tier 4): generic Group C no-asymmetry
  - presemantic_not_group_C (Tier 5): pre-semantic exclusion from Group C

STATUS: 0 sorry.
-/
import OneEquation
import OneEquation.Classical.Complexity.CarrierConnection
import OneEquation.Classical.Complexity.Parallel

set_option autoImplicit false

namespace OneEquation.Cascade

-- ═══════════════════════════════════════════════════════════════════
-- TIERS 0-4: UNIVERSAL FRAMEWORK
--
-- Everything here holds for ANY retraction, ANY GRM, ANY carrier.
-- No carrier determined. No semantics. No regime chosen.
-- This is the instrument. It does not know what it is measuring yet.
-- ═══════════════════════════════════════════════════════════════════

section UniversalFramework

-- ─────────────────────────────────────────────────────────────────
-- Tier 0: Retraction
-- Two types, two morphisms, one equation: α ∘ β = id.
-- σ = β ∘ α is idempotent. Im(σ) = Fix(σ).
-- On finite types, σ = id (both compositions are identity).
-- ─────────────────────────────────────────────────────────────────

-- Re-exports from Core.Primitives (Layer 0)
example (R : Retraction) : ∀ x, R.σ (R.σ x) = R.σ x := R.σ_idempotent
example (R : Retraction) : ∀ x, R.α (R.σ x) = R.α x := R.α_σ

-- ─────────────────────────────────────────────────────────────────
-- Tier 1: GRM + Regime
-- Single-carrier specialization: X = Y = carrier, α = fold, β = unfold.
-- selfApp = unfold ∘ fold. Three regime positions exist.
-- ─────────────────────────────────────────────────────────────────

/-- Any GRM carries the full substrate structure unconditionally.
    Forced by the single equation fold(unfold(x)) = x. -/
theorem any_grm_substrate (M : GRM) :
    -- Idempotence: selfApp ∘ selfApp = selfApp
    (∀ x, M.selfApp (M.selfApp x) = M.selfApp x) ∧
    -- Full isomorphism on Im(selfApp): both compositions are identity
    (∀ x, M.fold (M.unfold (M.selfApp x)) = M.selfApp x ∧
           M.unfold (M.fold (M.selfApp x)) = M.selfApp x) ∧
    -- Zero grade gap on the substrate
    (∀ x, M.gradeGap (M.selfApp x) = 0) ∧
    -- Universal witness search: preserved predicates transfer to substrate
    (∀ (P : M.carrier → Prop),
      (∀ x, P x → P (M.selfApp x)) → (∃ x, P x) →
      ∃ x, M.selfApp x = x ∧ P x) :=
  ⟨M.selfApp_idempotent,
   M.selfApp_image_full_iso,
   M.substrate_zero_gap,
   M.universal_witness_search⟩

/-- Three regimes all inhabited. The retraction axiom does not choose.
    Group C (selfApp = id), Group B (SelfAppBounded, selfApp ≠ id), Separation. -/
theorem regime_conservativity :
    -- Group C: trivialModel
    (∀ x, trivialModel.selfApp x = x) ∧
    -- Group B: retractionModel
    ((∃ x, retractionModel.selfApp x ≠ x) ∧ SelfAppBounded retractionModel) ∧
    -- Separation: standardModel
    SelfAppUnbounded standardModel :=
  ⟨group_C_inhabited, group_B_inhabited, separation_inhabited⟩

-- ─────────────────────────────────────────────────────────────────
-- Tier 2: Carrier Architecture
-- The forced splitting. Naming layer inhabitation IS the regime
-- question. When the layer exists, it is unique (Subsingleton).
-- ─────────────────────────────────────────────────────────────────

/-- The carrier architecture is forced: canonicalize = selfApp.
    ReflectiveCarrierData exists unconditionally for any GRM. -/
theorem architecture_forced (M : GRM) :
    ∀ a, M.toReflectiveCarrierData.canonicalize a = M.selfApp a :=
  M.reflectiveCarrierData_canonicalize

/-- Naming layer inhabitation IS the regime question.
    Strict: iff selfApp grade-non-increasing.
    Drifted: iff selfApp increases grade by at most k. -/
theorem naming_layer_iff (M : GRM) :
    (Nonempty M.GradeCompatibleExtension ↔
      (∀ x, M.grade (M.selfApp x) ≤ M.grade x)) ∧
    (∀ k, Nonempty (M.DriftCompatibleExtension k) ↔
      (∀ x, M.grade (M.selfApp x) ≤ M.grade x + k)) :=
  ⟨M.grade_compatible_extension_iff, M.drift_extension_iff⟩

/-- Drift monotonicity: admissible drift set is upward-closed. -/
example (M : GRM) {k ℓ : Nat} (h : k ≤ ℓ) :
    Nonempty (M.DriftCompatibleExtension k) →
    Nonempty (M.DriftCompatibleExtension ℓ) :=
  M.drift_extension_mono h

/-- UnboundedGap ↔ no finite drift exists. -/
theorem unbounded_gap_iff (M : GRM) :
    M.UnboundedGap ↔ ∀ k, ¬Nonempty (M.DriftCompatibleExtension k) :=
  M.unbounded_gap_iff_no_finite_drift

-- ─────────────────────────────────────────────────────────────────
-- Tier 3: Transport
-- T(M) is always Group C. The meta-level is always frictionless.
-- FoldUnfoldSection is the weakest structural map.
-- ─────────────────────────────────────────────────────────────────

/-- T(M) has selfApp = id for any M, and admits the strict naming layer.
    The meta-level is always on the substrate. -/
theorem transport_always_group_C (M : GRM) :
    (∀ t, (transportGRM M).selfApp t = t) ∧
    Nonempty (GRM.GradeCompatibleExtension (transportGRM M)) :=
  ⟨transport_selfApp_eq_id M, transportGRM_admits_strict_extension M⟩

/-- T(M) upgrades to FullRetraction: both compositions are identity.
    The question is closed at the transport level. -/
example (M : GRM) : FullRetraction := transportGRM_fullRetraction M

-- ─────────────────────────────────────────────────────────────────
-- Tier 4: Certify/Extract Asymmetry
-- Certify (fold direction) commutes with projection.
-- Extract (selfApp direction) may not.
-- Two versions: unbounded (Separation) and bounded (Group B).
-- ─────────────────────────────────────────────────────────────────

/-- Unbounded version: SelfAppUnbounded → any fold-compatible
    retraction projection has certify/extract asymmetry. -/
example (M : GRM) (hub : SelfAppUnbounded M)
    (p : CompatibleProjection M)
    (h_retract : ∀ x, M.grade x ≤ p.target_grade → p.project x = x) :
    CertifyExtractAsymmetry M :=
  certifyExtractAsymmetry_of_unbounded M hub p h_retract

/-- Bounded version: a single selfApp-overflow witness suffices.
    Applies to Group B models where selfApp has finite positive drift. -/
example (M : GRM) (drift : Nat)
    (h_bound : ∀ x, M.grade (M.selfApp x) ≤ M.grade x + drift)
    (p : CompatibleProjection M)
    (h_retract : ∀ y, M.grade y ≤ p.target_grade → p.project y = y)
    (w : M.carrier) (hle : M.grade w ≤ p.target_grade)
    (hgt : M.grade (M.selfApp w) > p.target_grade) :
    BoundedCertifyExtractAsymmetry M drift :=
  boundedCertifyExtractAsymmetry_of_witness M drift h_bound p h_retract w hle hgt

/-- Generic Group C no-asymmetry: selfApp = id on ANY model →
    no certify/extract asymmetry. Stronger than the trivialModel-
    specific version — works for any model in Group C. -/
theorem no_asymmetry_of_selfApp_eq_id (M : GRM) (h : ∀ x, M.selfApp x = x)
    (pa : CertifyExtractAsymmetry M) : False := by
  obtain ⟨x, hne⟩ := pa.h_extract
  exact hne (by rw [h, h])

-- ─────────────────────────────────────────────────────────────────
-- Tier 0-4 Summary: The Regime Determines the Answer
-- ─────────────────────────────────────────────────────────────────

/-- If selfApp = id, the carrier is fully isomorphic and the strict
    naming layer exists. Group C = naming IS computation. -/
theorem regime_determines_answer (M : GRM) (h : ∀ x, M.selfApp x = x) :
    -- Full isomorphism: both compositions are identity
    (∀ x, M.unfold (M.fold x) = x) ∧
    -- The strict naming layer (drift = 0) is inhabited
    Nonempty M.GradeCompatibleExtension :=
  ⟨h, (M.grade_compatible_extension_iff).mpr
    (fun x => le_of_eq (congrArg M.grade (h x)))⟩

/-- Contrapositive: if the strict naming layer doesn't exist,
    selfApp ≠ id. The carrier has irreducible naming cost. -/
theorem no_strict_implies_cost (M : GRM) :
    ¬Nonempty M.GradeCompatibleExtension →
    ¬(∀ x, M.selfApp x = x) :=
  fun hno hid => hno (regime_determines_answer M hid).2

/-- On finite carriers, selfApp = id. Nontrivial regimes require
    infinite carriers. -/
example (n : Nat) (fold unfold : Fin n → Fin n)
    (roundtrip : ∀ x, fold (unfold x) = x) :
    ∀ x, unfold (fold x) = x :=
  GRM.fin_selfApp_eq_id n fold unfold roundtrip

end UniversalFramework


-- ═══════════════════════════════════════════════════════════════════
-- ═══════════════════════════════════════════════════════════════════
--
--                    DETERMINATION BOUNDARY
--
-- Everything above holds for ANY GRM, ANY carrier.
-- Everything below fills in "classical computation."
--
-- The classical carrier is one determination path through the
-- framework. Other paths (different fold/unfold geometries) are
-- possible. The framework measures which regime any geometry
-- occupies — it does not prescribe.
--
-- ═══════════════════════════════════════════════════════════════════
-- ═══════════════════════════════════════════════════════════════════


-- ═══════════════════════════════════════════════════════════════════
-- TIER 5: PRE-SEMANTIC CLASSICAL
--
-- Carrier geometry only. No grade function enters.
-- carrier = BinString, fold = drop headerLen, unfold = prepend header.
-- fold_unfold_nonclosure applies here — the strongest single result.
-- The structural return from the substrate is blocked by geometry
-- BEFORE any semantics is determined.
-- ═══════════════════════════════════════════════════════════════════

section PreSemanticClassical

variable (h : SelfAppHeader)

/-- Structural nonclosure (pre-semantic): no FoldUnfoldSection from
    transportRM(classicalRM) to classicalRM when headerLen > 0.
    Uses NO grade function — operates at the RetractionModel level.
    fold shortens (List.drop), unfold lengthens (List.append).
    When headerLen > 0, no map can commute with both. Contradiction
    by omega on the length inequality. -/
theorem presemantic_nonclosure (hne : h.headerLen > 0) :
    ∀ _ : FoldUnfoldSection (transportRM (classicalRM h))
                             (classicalRM h), False :=
  fold_unfold_nonclosure h hne

/-- The abstract substrate IS the concrete header-prefixed strings.
    CarrierArchitecture defines C = {x // selfApp x = x} abstractly.
    On classicalGRM, this is precisely the strings starting with header.
    This bridges the abstract carrier architecture to the concrete
    classical carrier. -/
theorem substrate_bridge (x : (classicalGRM h).carrier) :
    (classicalGRM h).selfApp x = x ↔ x.take h.headerLen = h.header :=
  selfApp_fixed_iff_header_prefix h x

/-- Every carrier element in Im(selfApp) starts with the header. -/
theorem substrate_starts_with_header (x : (classicalGRM h).carrier) :
    ((classicalGRM h).selfApp x).take h.header.length = h.header :=
  selfApp_starts_with_header h x

/-- Elements shorter than headerLen are structurally displaced by
    selfApp. Self-reference costs headerLen bits: programs too short
    to carry the header cannot be fixed points. -/
theorem short_displaced (x : (classicalGRM h).carrier)
    (hshort : grade x < h.headerLen) :
    (classicalGRM h).selfApp x ≠ x :=
  short_elements_not_fixed h x hshort

/-- The classical carrier is NOT Group C when headerLen > 0.
    PRE-SEMANTIC: uses carrier geometry only, no grade function.
    selfApp([]) = header ++ [].drop(headerLen) = header.
    If ∀ x, selfApp x = x, then header = [], so header.length = 0
    = headerLen, contradicting headerLen > 0. -/
theorem presemantic_not_group_C (hne : h.headerLen > 0) :
    ¬(∀ x, (classicalGRM h).selfApp x = x) := by
  intro hall
  have hselfApp := hall ([] : BinString)
  simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold,
             List.drop_nil, List.append_nil] at hselfApp
  -- hselfApp : h.header = []
  have : h.headerLen = 0 := by simp [h.headerLen_eq, hselfApp]
  omega

end PreSemanticClassical


-- ═══════════════════════════════════════════════════════════════════
-- TIER 6: POST-SEMANTIC CLASSICAL
--
-- Grade = length. Regime collapses to B. The quantitative picture
-- fills in. classicalGRM_factorsThrough (drift), construction_super_poly (counting gap), two-level
-- naming gap, bounded certify/extract asymmetry.
-- ═══════════════════════════════════════════════════════════════════

section PostSemanticClassical

variable (h : SelfAppHeader)

/-- selfApp factors through headerLen. Self-reference on
    the classical carrier costs at most headerLen bits. -/
theorem selfApp_factors_through :
    FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen :=
  classicalGRM_factorsThrough h

/-- Regime B: SelfAppBounded holds, SelfAppUnbounded does not. -/
theorem regime_B :
    SelfAppBounded (classicalGRM h) ∧ ¬SelfAppUnbounded (classicalGRM h) :=
  ⟨classicalGRM_SelfAppBounded h, classicalGRM_not_selfAppUnbounded h⟩

/-- The classical carrier is NOT Group C when headerLen > 0.
    This is already established pre-semantically in Tier 5
    (presemantic_not_group_C). Re-exported here for the
    post-semantic summary. -/
theorem not_regime_C (hne : h.headerLen > 0) :
    ¬(∀ x, (classicalGRM h).selfApp x = x) :=
  presemantic_not_group_C h hne

/-- Super-polynomial counting gap: the endomorphism count exceeds the carrier count at
    every polynomial overhead. -/
theorem super_poly_gap :
    ∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p :=
  construction_super_poly

/-- Two-level naming gap: element naming succeeds at drift headerLen,
    strict naming fails (drift 0 uninhabitable), function naming
    fails at every polynomial. -/
theorem two_level_gap (hne : h.headerLen > 0) :
    -- Element naming succeeds at drift = headerLen
    Nonempty (GRM.DriftCompatibleExtension (classicalGRM h) h.headerLen) ∧
    -- Strict naming fails (drift = 0 uninhabitable)
    ¬Nonempty (GRM.GradeCompatibleExtension (classicalGRM h)) ∧
    -- Function naming fails at every polynomial
    (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p) :=
  classicalGRM_two_level_naming_gap h hne

/-- The minimum admissible drift is exactly headerLen. No less suffices. -/
theorem minimum_drift {k : Nat} (hk : k < h.headerLen) :
    ¬Nonempty (GRM.DriftCompatibleExtension (classicalGRM h) k) :=
  classicalGRM_minimum_drift h hk

/-- The drift bound is tight: selfApp increases the empty string's
    grade by exactly headerLen. The cost is achieved, not just bounded. -/
theorem drift_achieved :
    (classicalGRM h).grade ((classicalGRM h).selfApp ([] : BinString))
      = h.headerLen :=
  classicalGRM_drift_exact h

/-- Bounded certify/extract asymmetry on classicalGRM.
    Certify (fold) commutes with the zero projection: zero cost.
    Extract (selfApp) does not: selfApp([]) = header ≠ [].
    The extraction cost is exactly headerLen — achieved, not just bounded. -/
def classical_asymmetry (hne : h.headerLen > 0) :
    BoundedCertifyExtractAsymmetry (classicalGRM h) h.headerLen :=
  classicalGRM_bounded_certify_extract h hne

/-- The drifted naming layer at headerLen is unique (Subsingleton).
    The naming convention is forced by the carrier geometry — not chosen. -/
example : Subsingleton (GRM.DriftCompatibleExtension (classicalGRM h) h.headerLen) :=
  inferInstance

end PostSemanticClassical


-- ═══════════════════════════════════════════════════════════════════
-- TIER 7: COMPLEXITY ON THE CHARACTERIZED CARRIER
--
-- The connection is through the types: Language = Set carrier is rfl.
-- P and NP are language classes on classicalGRM.carrier = BinString.
-- Programs are carrier elements. The encoding uses fold/unfold.
-- ═══════════════════════════════════════════════════════════════════

section ComplexityOnCarrier

variable (h : SelfAppHeader)

/-- Language = Set classicalGRM.carrier. Definitional. -/
theorem language_identity :
    Language = Set (classicalGRM h).carrier :=
  language_is_carrier_set h

/-- The computation model operates on carrier elements.
    Programs, inputs, outputs are all BinString = carrier. -/
theorem computation_identity :
    classical_tm.run = (concreteRun : (classicalGRM h).carrier →
      (classicalGRM h).carrier → Nat → Option (classicalGRM h).carrier) :=
  classical_tm_on_carrier

/-- selfApp acts on all carrier elements: programs, inputs,
    certificates alike. -/
theorem selfApp_on_carrier (x : (classicalGRM h).carrier) :
    (classicalGRM h).selfApp x = tmSelfApp h x :=
  selfApp_eq_tmSelfApp h x

-- The substrate characterization (Tier 5, substrate_bridge) applies
-- to the carrier that P and NP operate on: Fix(selfApp) on the
-- complexity carrier = header-prefixed strings.
-- See: substrate_bridge in Tier 5

/-- P ⊆ NP. Unconditional. -/
theorem p_sub_np : P ⊆ NP := P_always_sub_NP

/-- The classical carrier: regime B (not C),
    classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly hold,
    and P and NP are language classes on it. -/
theorem complexity_on_classical_carrier (hne : h.headerLen > 0) :
    -- Language = Set carrier (definitional)
    (Language = Set (classicalGRM h).carrier) ∧
    -- P ⊆ NP (unconditional)
    (P ⊆ NP) ∧
    -- Regime B, not C
    (SelfAppBounded (classicalGRM h) ∧ ¬(∀ x, (classicalGRM h).selfApp x = x)) ∧
    -- classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly
    ((FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen) ∧
     (∀ _ : FoldUnfoldSection (transportRM (classicalRM h))
                               (classicalRM h), False) ∧
     (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p)) :=
  OneEquation.complexity_on_classical_carrier h hne

end ComplexityOnCarrier


-- ═══════════════════════════════════════════════════════════════════
-- TIER 8: ANSWER SPACE AND OPENNESS
--
-- The classical pairing is determined. The framework is open.
-- Group C is inhabited. Other computational models with different
-- fold/unfold geometries are not constrained by this result.
-- The framework classifies all geometries — it measures which
-- regime a given geometry occupies, it does not prescribe.
-- ═══════════════════════════════════════════════════════════════════

section AnswerSpace

/-- The classical regime is fully determined by headerLen.
    headerLen = 0: selfApp = id, Group C, no obstruction.
    headerLen > 0: selfApp ≠ id, Group B, classical_carrier_structure holds.
    The regime is a function of a single geometric parameter. -/
theorem classical_regime_by_header :
    -- headerLen = 0 → Group C
    (∀ (h : SelfAppHeader), h.headerLen = 0 →
      ∀ x, (classicalGRM h).selfApp x = x) ∧
    -- headerLen > 0 → classical_carrier_structure
    (∀ (h : SelfAppHeader), h.headerLen > 0 →
      (FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen) ∧
      (∀ _ : FoldUnfoldSection (transportRM (classicalRM h))
                                (classicalRM h), False) ∧
      (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p)) :=
  ⟨zero_header_no_obstruction, classical_carrier_structure⟩

/-- Group C is inhabited. Naming CAN be free.
    The obstruction is specific to the classical geometry (drop/prepend
    with positive header length), not to computation itself. -/
theorem group_C_exists : ∀ x, trivialModel.selfApp x = x :=
  group_C_inhabited

/-- The three-way classification is irrefutable (double negation):
    every GRM is in Group C, Group B, or Separation. -/
theorem classification_irrefutable (M : GRM) :
    ¬¬((∀ x, M.selfApp x = x) ∨
        (SelfAppBounded M ∧ ¬(∀ x, M.selfApp x = x)) ∨
        ¬SelfAppBounded M) :=
  classification_dn M

-- ─────────────────────────────────────────────────────────────────
-- Non-vacuity: all relevant types are inhabited
-- ─────────────────────────────────────────────────────────────────

/-- The carrier is inhabited. -/
example : (classicalGRM concreteHeader).carrier := []

/-- The transport model is inhabited. -/
example : (transportGRM (classicalGRM concreteHeader)).carrier :=
  Transport.identity (classicalGRM concreteHeader)

/-- PolyBound is inhabited. -/
example : PolyBound := ⟨0, 0⟩

end AnswerSpace


-- ═══════════════════════════════════════════════════════════════════
-- ORACLE INDEPENDENCE
--
-- fold_unfold_nonclosure uses List.length_drop, List.length_append, and omega.
-- An oracle changes what is computed but does not change the carrier's
-- encoding structure. The GRM structure (carrier, fold, unfold, roundtrip,
-- grade) is unaffected by oracle access. This is made explicit:
-- ═══════════════════════════════════════════════════════════════════

section OracleIndependence

/-- An oracle does not change the RetractionModel structure.
    The carrier geometry (fold = drop, unfold = prepend) is syntactic,
    not computational. Oracle access changes what is computed but not
    the encoding structure that nonclosure depends on. -/
def oracleAugmentedRM (R : RetractionModel) (_oracle : R.carrier → R.carrier) : RetractionModel := R

/-- fold_unfold_nonclosure holds regardless of oracle access.
    The proof is identical because the RM is identical. -/
theorem fold_unfold_nonclosure_oracle_independent
    (h : SelfAppHeader) (hne : h.headerLen > 0)
    (oracle : BinString → BinString) :
    ∀ _ : FoldUnfoldSection
      (transportRM (oracleAugmentedRM (classicalRM h) oracle))
      (oracleAugmentedRM (classicalRM h) oracle), False :=
  fold_unfold_nonclosure h hne

end OracleIndependence


-- ═══════════════════════════════════════════════════════════════════
-- AXIOM AUDIT
-- ═══════════════════════════════════════════════════════════════════

-- Universal framework: no custom axioms
#print axioms any_grm_substrate
#print axioms regime_conservativity
#print axioms transport_always_group_C
#print axioms regime_determines_answer
#print axioms no_asymmetry_of_selfApp_eq_id

-- Classical determination: no custom axioms
#print axioms presemantic_nonclosure
#print axioms presemantic_not_group_C
#print axioms classical_asymmetry

-- Complexity: standard Lean/Mathlib axioms only
#print axioms complexity_on_classical_carrier

end OneEquation.Cascade
