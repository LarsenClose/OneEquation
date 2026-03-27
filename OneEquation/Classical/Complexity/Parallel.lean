/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Complexity/Parallel.lean — The structural relationship on the carrier.

The model is the carrier. Abstract the model particulars away.
PNP: the carrier expanded with two language × computation pairings.

The four morphisms are primary. Grade is secondary — it measures
the cost structure of the computation-naming boundary. The boundary
itself is pre-grade, visible in the morphism geometry alone.

STATUS: 0 sorry.
-/
import OneEquation.Core.CarrierArchitecture
import OneEquation.Core.Transport
import OneEquation.Classical.Instantiation
import OneEquation.Classical.Nonclosure
import OneEquation.Classical.CarrierCounting
import OneEquation.Classical.Complexity.Language
import OneEquation.Classical.Complexity.CarrierConnection

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Language × computation pairing
-- ═══════════════════════════════════════════════════════════

/-- A language × computation direction on a carrier.
    fold/unfold with retract, plus a language.
    Like WeakReflData on a concrete carrier. -/
structure LangComp (carrier : Type) where
  lang : Set carrier
  fold : carrier → carrier
  unfold : carrier → carrier
  retract : ∀ x, fold (unfold x) = x

/-- The section: unfold ∘ fold. -/
def LangComp.selfApp {carrier : Type} (lc : LangComp carrier) (x : carrier) : carrier :=
  lc.unfold (lc.fold x)

/-- The section is idempotent. -/
theorem LangComp.selfApp_idem {carrier : Type} (lc : LangComp carrier) (x : carrier) :
    lc.selfApp (lc.selfApp x) = lc.selfApp x := by
  simp [LangComp.selfApp, lc.retract]

-- ═══════════════════════════════════════════════════════════
-- PNP: two pairings on a carrier — the forced minimum
--
-- Four morphisms. Two retracts. Two languages.
-- This is the structure. Everything else composes out.
-- ═══════════════════════════════════════════════════════════

/-- PNP: the carrier expanded with two language × computation
    pairings. -/
structure PNP where
  carrier : Type
  p : LangComp carrier
  np : LangComp carrier

-- ─────────────────────────────────────────────────────────
-- Within-pairing compositions
-- ─────────────────────────────────────────────────────────

/-- P section: p.unfold ∘ p.fold. -/
def PNP.p_selfApp (S : PNP) (x : S.carrier) : S.carrier := S.p.selfApp x

/-- NP section: np.unfold ∘ np.fold. -/
def PNP.np_selfApp (S : PNP) (x : S.carrier) : S.carrier := S.np.selfApp x

-- ─────────────────────────────────────────────────────────
-- Cross-pairing compositions
-- ─────────────────────────────────────────────────────────

/-- P evaluates NP's abstraction: p.fold ∘ np.unfold. -/
def PNP.p_eval_np (S : PNP) (x : S.carrier) : S.carrier := S.p.fold (S.np.unfold x)

/-- NP evaluates P's abstraction: np.fold ∘ p.unfold. -/
def PNP.np_eval_p (S : PNP) (x : S.carrier) : S.carrier := S.np.fold (S.p.unfold x)

/-- P abstracts NP's evaluation: p.unfold ∘ np.fold. -/
def PNP.p_abs_np (S : PNP) (x : S.carrier) : S.carrier := S.p.unfold (S.np.fold x)

/-- NP abstracts P's evaluation: np.unfold ∘ p.fold. -/
def PNP.np_abs_p (S : PNP) (x : S.carrier) : S.carrier := S.np.unfold (S.p.fold x)

-- ─────────────────────────────────────────────────────────
-- Cross retract / cross section structure
-- ─────────────────────────────────────────────────────────

/-- Cross retract: P reads NP's encoding. -/
def PNP.crossRetractP (S : PNP) : Prop := ∀ x, S.p_eval_np x = x

/-- Cross retract: NP reads P's encoding. -/
def PNP.crossRetractNP (S : PNP) : Prop := ∀ x, S.np_eval_p x = x

/-- Cross retract → cross section idempotent. Same pattern as within. -/
theorem PNP.cross_section_idem_of_retract (S : PNP) (h : S.crossRetractNP)
    (x : S.carrier) :
    S.p_abs_np (S.p_abs_np x) = S.p_abs_np x := by
  simp [p_abs_np]
  show S.p.unfold (S.np.fold (S.p.unfold (S.np.fold x))) = S.p.unfold (S.np.fold x)
  congr 1; exact h (S.np.fold x)

theorem PNP.cross_section_idem_of_retract' (S : PNP) (h : S.crossRetractP)
    (x : S.carrier) :
    S.np_abs_p (S.np_abs_p x) = S.np_abs_p x := by
  simp [np_abs_p]
  show S.np.unfold (S.p.fold (S.np.unfold (S.p.fold x))) = S.np.unfold (S.p.fold x)
  congr 1; exact h (S.p.fold x)

-- ═══════════════════════════════════════════════════════════
-- From GRM: canonical evaluation
-- ═══════════════════════════════════════════════════════════

/-- Any GRM → PNP with shared fold/unfold. -/
def GRM.toPNP (M : GRM) (Lp Lnp : Set M.carrier) : PNP where
  carrier := M.carrier
  p := { lang := Lp, fold := M.fold, unfold := M.unfold, retract := M.roundtrip }
  np := { lang := Lnp, fold := M.fold, unfold := M.unfold, retract := M.roundtrip }

/-- Shared fold/unfold: both selfApps are M.selfApp. -/
theorem GRM.toPNP_selfApp (M : GRM) (Lp Lnp : Set M.carrier) (x : M.carrier) :
    (M.toPNP Lp Lnp).p_selfApp x = M.selfApp x ∧
    (M.toPNP Lp Lnp).np_selfApp x = M.selfApp x :=
  ⟨rfl, rfl⟩

/-- Shared: cross compositions collapse. -/
theorem GRM.toPNP_cross (M : GRM) (Lp Lnp : Set M.carrier) (x : M.carrier) :
    (M.toPNP Lp Lnp).p_eval_np x = x ∧
    (M.toPNP Lp Lnp).np_eval_p x = x ∧
    (M.toPNP Lp Lnp).p_abs_np x = M.selfApp x ∧
    (M.toPNP Lp Lnp).np_abs_p x = M.selfApp x :=
  ⟨M.roundtrip x, M.roundtrip x, rfl, rfl⟩

-- ═══════════════════════════════════════════════════════════
-- The four iffs — structural spectrum of any GRM
-- ═══════════════════════════════════════════════════════════

/-- The four iffs on any GRM. -/
structure GRM.Spectrum (M : GRM) where
  strict_iff : Nonempty M.GradeCompatibleExtension ↔
    (∀ x, M.grade (M.selfApp x) ≤ M.grade x)
  drift_iff : ∀ k, Nonempty (M.DriftCompatibleExtension k) ↔
    (∀ x, M.grade (M.selfApp x) ≤ M.grade x + k)
  strict_is_zero : Nonempty M.GradeCompatibleExtension ↔
    Nonempty (M.DriftCompatibleExtension 0)
  unbounded_iff : M.UnboundedGap ↔
    ∀ k, ¬Nonempty (M.DriftCompatibleExtension k)

/-- Every GRM carries its spectrum. -/
def GRM.spectrum (M : GRM) : M.Spectrum where
  strict_iff := M.grade_compatible_extension_iff
  drift_iff := M.drift_extension_iff
  strict_is_zero := M.grade_compatible_iff_drift_zero
  unbounded_iff := M.unbounded_gap_iff_no_finite_drift

-- ═══════════════════════════════════════════════════════════
-- Structural consequence: selfApp = id → FoldUnfoldSection
--
-- This is a positive structural result: IF fold and unfold
-- commute on the classical carrier (selfApp = id), THEN
-- a FoldUnfoldSection from T(M) to M exists.
-- The contrapositive is fold_unfold_nonclosure.
-- ═══════════════════════════════════════════════════════════

variable (h : SelfAppHeader)

/-- selfApp = id on classicalGRM → headerLen = 0 → FoldUnfoldSection exists.
    Positive structural result. -/
def selfApp_id_gives_section
    (hid : ∀ x, (classicalGRM h).selfApp x = x) :
    FoldUnfoldSection (transportRM (classicalRM h)) (classicalRM h) := by
  have h0 : h.headerLen = 0 := by
    by_contra hne
    have hselfApp := hid ([] : BinString)
    simp only [classicalGRM, classicalRM, GRM.selfApp, tmFold, tmUnfold] at hselfApp
    rw [List.drop_nil, List.append_nil] at hselfApp
    exact hne (by rw [h.headerLen_eq, hselfApp]; simp)
  have hempty : h.header = [] :=
    List.eq_nil_of_length_eq_zero (by rw [← h.headerLen_eq]; exact h0)
  exact {
    map := fun _ => ([] : BinString)
    map_fold := fun _ => by simp [classicalRM, tmFold]
    map_unfold := fun _ => by simp [classicalRM, tmUnfold, hempty]
  }

/-- Finite carriers: selfApp = id automatic. -/
theorem fin_selfApp_id (n : Nat) (fold unfold : Fin n → Fin n)
    (roundtrip : ∀ x, fold (unfold x) = x) :
    ∀ x, unfold (fold x) = x :=
  GRM.fin_selfApp_eq_id n fold unfold roundtrip

-- ═══════════════════════════════════════════════════════════
-- C4: The Structural Bridge
--
-- Three beats:
--   1. Identity — the same objects (all rfl)
--   2. Structure — selfApp IS the relationship (cross-pairing, rfl)
--   3. Constraint — what's forced on those objects
-- ═══════════════════════════════════════════════════════════

/-- The structural bridge: identity, structure, and constraint on the
    classical carrier. Every conjunct is either rfl or a proved theorem.

    Beat 1 (Identity): Language, TM, and selfApp all concern the same
    carrier elements — definitionally, not by modeling choice.

    Beat 2 (Structure): When P and NP share fold/unfold on the carrier,
    the cross-abstraction compositions both equal selfApp. selfApp IS
    the structural relationship between the two pairings.

    Beat 3 (Constraint): selfApp ≠ id, the frictionless regime is
    structurally unreachable, drift = headerLen, the counting gap is
    super-polynomial, and the certify/extract asymmetry holds. -/
theorem structural_bridge (hne : h.headerLen > 0) :
    -- Beat 1: Identity (rfl chain — same objects)
    (Language = Set (classicalGRM h).carrier) ∧
    (∀ x, (classicalGRM h).selfApp x = tmSelfApp h x) ∧
    (classical_tm.run = (concreteRun : (classicalGRM h).carrier →
      (classicalGRM h).carrier → Nat → Option (classicalGRM h).carrier)) ∧
    -- Beat 2: Cross-pairing (selfApp IS the structural relationship)
    (∀ (Lp Lnp : Set (classicalGRM h).carrier) x,
      ((classicalGRM h).toPNP Lp Lnp).p_abs_np x = (classicalGRM h).selfApp x ∧
      ((classicalGRM h).toPNP Lp Lnp).np_abs_p x = (classicalGRM h).selfApp x) ∧
    -- Beat 3a: Structural constraint
    (¬∀ x, (classicalGRM h).selfApp x = x) ∧
    (∀ _ : FoldUnfoldSection (transportRM (classicalRM h)) (classicalRM h), False) ∧
    (FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen) ∧
    (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p) ∧
    -- Beat 3b: Certify/extract asymmetry
    (Nonempty (BoundedCertifyExtractAsymmetry (classicalGRM h) h.headerLen)) ∧
    -- Unconditional
    (P ⊆ NP) :=
  ⟨language_is_carrier_set h,
   selfApp_eq_tmSelfApp h,
   classical_tm_on_carrier,
   fun Lp Lnp x => ((classicalGRM h).toPNP_cross Lp Lnp x).2.2,
   carrier_not_regime_C h hne,
   fold_unfold_nonclosure h hne,
   classicalGRM_factorsThrough h,
   construction_super_poly,
   ⟨classicalGRM_bounded_certify_extract h hne⟩,
   P_always_sub_NP⟩

/-- Displacement witnesses at concreteHeader. These show WHERE selfApp
    acts on computational objects: accept/reject conflated, verification
    inputs displaced, 2-to-1 collapse on non-empty strings. -/
theorem displacement_witnesses :
    -- Accept/reject conflation
    ((classicalGRM concreteHeader).selfApp [false] = [true]) ∧
    ((classicalGRM concreteHeader).selfApp [true] = [true]) ∧
    -- 2-to-1 collapse
    (∀ (b : Bool) (rest : BinString),
      (classicalGRM concreteHeader).selfApp (b :: rest) = true :: rest) ∧
    -- Verification inputs displaced (pair starts with false)
    (∀ (x w : BinString), x.length ≥ 1 →
      (classicalGRM concreteHeader).selfApp (pair x w) ≠ pair x w) ∧
    -- Empty string displaced
    ((classicalGRM concreteHeader).selfApp [] = [true]) :=
  ⟨rfl, rfl,
   fun _ _ => rfl,
   verification_inputs_not_fixed,
   rfl⟩

-- ═══════════════════════════════════════════════════════════
-- Axiom audit
-- ═══════════════════════════════════════════════════════════

#print axioms GRM.spectrum
#print axioms GRM.toPNP_cross
#print axioms PNP.cross_section_idem_of_retract
#print axioms selfApp_id_gives_section
#print axioms structural_bridge
#print axioms displacement_witnesses

end OneEquation
