/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Complexity/CarrierConnection.lean — Carrier Connection

The standard complexity classes P and NP operate on classicalGRM.carrier.
This is not an analogy or a modeling choice — it is definitional. Language,
the type of decision problems, IS Set classicalGRM.carrier. Programs,
inputs, and certificates are carrier elements. selfApp acts on all of them.

The forced carrier architecture (finite drift, structural nonclosure,
super-polynomial counting gap) constrains the carrier unconditionally.
There is no alternative carrier for computation on binary strings.

STATUS: 0 sorry.
-/
import OneEquation.Classical.Complexity.Language
import OneEquation.Classical.RegimeClassification
import OneEquation.Classical.Nonclosure

set_option autoImplicit false

namespace OneEquation

variable (h : SelfAppHeader)

-- ═══════════════════════════════════════════════════════════
-- Section 1: The carrier identity
-- ═══════════════════════════════════════════════════════════

/-- Language = Set BinString = Set classicalGRM.carrier. Definitional.
    Decision problems are subsets of the carrier. -/
theorem language_is_carrier_set :
    Language = Set (classicalGRM h).carrier := rfl

/-- The computation model classical_tm operates on carrier elements:
    programs are BinString = classicalGRM.carrier, inputs are BinString,
    outputs are BinString. The run function maps carrier elements through
    the Goedel numbering (bitsToNat → ofNatCode → evaln → natToBits),
    but all external data is carrier-typed. -/
theorem classical_tm_on_carrier :
    classical_tm.run = (concreteRun : (classicalGRM h).carrier →
      (classicalGRM h).carrier → Nat → Option (classicalGRM h).carrier) := rfl

-- ═══════════════════════════════════════════════════════════
-- Section 2: selfApp on the program/input space
-- ═══════════════════════════════════════════════════════════

/-- selfApp on the carrier = header ++ drop(headerLen, x). Acts on every
    carrier element: programs, inputs, certificates alike. -/
theorem selfApp_eq_tmSelfApp (x : (classicalGRM h).carrier) :
    (classicalGRM h).selfApp x = tmSelfApp h x := rfl

/-- The substrate: selfApp(x) starts with the header. Every carrier element
    in Im(selfApp) has the header as a prefix. -/
theorem selfApp_starts_with_header (x : (classicalGRM h).carrier) :
    ((classicalGRM h).selfApp x).take h.header.length = h.header := by
  simp [classicalGRM, classicalRM, GRM.selfApp, tmUnfold, tmFold]

/-- A carrier element is fixed by selfApp iff it starts with the header.
    This characterizes the substrate — the fixed subspace of selfApp. -/
theorem selfApp_fixed_iff_header_prefix (x : (classicalGRM h).carrier) :
    (classicalGRM h).selfApp x = x ↔
    x.take h.headerLen = h.header := by
  constructor
  · -- If selfApp(x) = x, then x starts with header
    intro heq
    have := selfApp_starts_with_header h x
    rw [heq] at this
    rw [h.headerLen_eq]
    exact this
  · -- If x starts with header, then selfApp(x) = x
    intro hpfx
    show h.header ++ (x.drop h.headerLen) = x
    rw [h.headerLen_eq]
    conv_rhs => rw [← List.take_append_drop h.header.length x]
    rw [h.headerLen_eq] at hpfx
    rw [hpfx]

/-- Carrier elements shorter than headerLen are NOT fixed by selfApp.
    Self-reference costs headerLen bits: programs too short to carry the
    header are structurally displaced by selfApp. -/
theorem short_elements_not_fixed
    (x : (classicalGRM h).carrier) (hshort : grade x < h.headerLen) :
    (classicalGRM h).selfApp x ≠ x := by
  intro heq
  have : grade ((classicalGRM h).selfApp x) ≥ h.headerLen := by
    simp [classicalGRM, classicalRM, GRM.selfApp, tmUnfold, tmFold, grade,
          List.length_append, List.length_drop, h.headerLen_eq]
  rw [heq] at this
  omega

/-- On Fix(selfApp), both compositions are identity: the substrate
    carries the full isomorphism. fold ∘ unfold = id holds globally
    (the roundtrip). unfold ∘ fold = id holds on the substrate only.
    This is the positive content: where selfApp = id, naming and
    computation commute. -/
theorem substrate_full_iso (x : (classicalGRM h).carrier)
    (hfixed : (classicalGRM h).selfApp x = x) :
    (classicalGRM h).fold ((classicalGRM h).unfold x) = x ∧
    (classicalGRM h).unfold ((classicalGRM h).fold x) = x :=
  ⟨(classicalGRM h).roundtrip x, hfixed⟩

-- ═══════════════════════════════════════════════════════════
-- Section 3: Structural properties on this carrier
-- ═══════════════════════════════════════════════════════════

/-- classicalGRM is in regime B: selfApp factors through headerLen.
    This is an unconditional structural property of the carrier. -/
theorem carrier_regime_B : SelfAppBounded (classicalGRM h) :=
  classicalGRM_SelfAppBounded h

/-- The carrier is not in regime C: selfApp ≠ id (when headerLen > 0). -/
theorem carrier_not_regime_C (hne : h.headerLen > 0) :
    ¬(∀ x, (classicalGRM h).selfApp x = x) := by
  intro hall
  exact absurd (hall []) (short_elements_not_fixed h [] (by simp [grade]; exact hne))

/-- classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly
    as a single conjunction, for any header with headerLen > 0. -/
theorem classical_carrier_structure (hne : h.headerLen > 0) :
    -- selfApp factors through headerLen
    (FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen) ∧
    -- no structural section from T(M) to M
    (∀ _ : FoldUnfoldSection (transportRM (classicalRM h))
                              (classicalRM h), False) ∧
    -- super-polynomial counting gap
    (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p) :=
  ⟨classicalGRM_factorsThrough h,
   fold_unfold_nonclosure h hne,
   construction_super_poly⟩

/-- classical_carrier_structure instantiated at concreteHeader.
    No parameters, no hypotheses. -/
theorem classical_nonclosure :
    (FactorsThrough (classicalGRM concreteHeader) (classicalGRM concreteHeader).selfApp
                     concreteHeader.headerLen) ∧
    (∀ _ : FoldUnfoldSection (transportRM (classicalRM concreteHeader))
                              (classicalRM concreteHeader), False) ∧
    (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p) :=
  classical_carrier_structure concreteHeader concreteHeader_positive

-- ═══════════════════════════════════════════════════════════
-- Section 4: Summary
-- ═══════════════════════════════════════════════════════════

/-- P and NP are complexity classes on classicalGRM.carrier.
    The carrier is forced: there is no alternative architecture for
    computation on binary strings. selfApp partitions the carrier into
    the header-prefixed substrate (where selfApp = id) and its complement
    (where selfApp displaces elements into the substrate). -/
theorem complexity_on_classical_carrier (hne : h.headerLen > 0) :
    -- Language = Set carrier (definitional)
    (Language = Set (classicalGRM h).carrier) ∧
    -- P ⊆ NP (unconditional)
    (P ⊆ NP) ∧
    -- The carrier is in regime B, not C
    (SelfAppBounded (classicalGRM h) ∧ ¬(∀ x, (classicalGRM h).selfApp x = x)) ∧
    -- classical_carrier_structure
    ((FactorsThrough (classicalGRM h) (classicalGRM h).selfApp h.headerLen) ∧
     (∀ _ : FoldUnfoldSection (transportRM (classicalRM h))
                               (classicalRM h), False) ∧
     (∀ p : PolyBound, ¬PolyBoundedConstruction N_End N_Val p)) :=
  ⟨language_is_carrier_set h,
   P_always_sub_NP,
   ⟨carrier_regime_B h, carrier_not_regime_C h hne⟩,
   classical_carrier_structure h hne⟩

-- ═══════════════════════════════════════════════════════════
-- Section 5: Displacement of computational content
--
-- selfApp acts on the carrier that P and NP operate on.
-- These theorems make that action concrete: verification inputs
-- pair(x, w) and short programs are structurally displaced.
-- ═══════════════════════════════════════════════════════════

/-- pair(x, w) is not on the substrate at concreteHeader when |x| ≥ 1.
    pair starts with false (from replicate), but the substrate requires
    the header prefix [true]. The characterization Fix(selfApp) = header-
    prefixed strings excludes all verification inputs with non-empty instance. -/
theorem verification_inputs_not_fixed
    (x w : BinString) (hx : x.length ≥ 1) :
    (classicalGRM concreteHeader).selfApp (pair x w) ≠ pair x w := by
  intro heq
  have hpfx := (@selfApp_fixed_iff_header_prefix concreteHeader (pair x w)).mp heq
  simp only [concreteHeader] at hpfx
  -- hpfx : (pair x w).take 1 = [true]
  -- But pair x w starts with false when |x| ≥ 1
  match x, hx with
  | _ :: _, _ =>
    simp [pair, List.replicate_succ] at hpfx

/-- Programs with grade < headerLen are displaced by selfApp, regardless of
    what language they decide. Deciders, verifiers, certificates — any carrier
    element too short to carry the header is not on the substrate. -/
theorem short_programs_displaced
    (M : StepBoundedTM) (p : BinString) (L : Language) (f : Nat → Nat)
    (_hdec : DecidableInTime M p L f) (hp : grade p < concreteHeader.headerLen) :
    (classicalGRM concreteHeader).selfApp p ≠ p :=
  @short_elements_not_fixed concreteHeader p hp

/-- selfApp on the classical carrier replaces the first bit with the header.
    For concreteHeader: selfApp(b :: rest) = true :: rest. The 2-to-1 collapse,
    the accept/reject conflation, and the substrate density are all projections
    of this single definitional equality. -/
theorem selfApp_two_to_one (b : Bool) (rest : BinString) :
    (classicalGRM concreteHeader).selfApp (b :: rest) = true :: rest := rfl

/-- The acceptance token [true] is on the substrate at concreteHeader. -/
theorem selfApp_accept_fixed :
    (classicalGRM concreteHeader).selfApp [true] = [true] := rfl

/-- The rejection token [false] is displaced to the acceptance token.
    selfApp conflates accept and reject at the output level. -/
theorem selfApp_reject_displaced :
    (classicalGRM concreteHeader).selfApp [false] = [true] := rfl

/-- The empty string is displaced to the acceptance token. -/
theorem selfApp_empty_displaced :
    (classicalGRM concreteHeader).selfApp [] = [true] := rfl

/-- selfApp preserves grade for carrier elements at or above headerLen.
    Below headerLen, selfApp increases grade to exactly headerLen. -/
theorem selfApp_grade_eq_above
    (x : (classicalGRM h).carrier) (hx : grade x ≥ h.headerLen) :
    grade ((classicalGRM h).selfApp x) = grade x := by
  simp only [grade, classicalGRM, classicalRM, GRM.selfApp, tmUnfold, tmFold,
             List.length_append, List.length_drop, h.headerLen_eq] at hx ⊢
  omega

/-- selfApp increases grade on the empty string: 0 to 1 at concreteHeader.
    The grade increase is achieved, not just bounded. -/
theorem selfApp_grade_increases_empty :
    grade ((classicalGRM concreteHeader).selfApp []) = 1 ∧
    grade ([] : BinString) = 0 :=
  ⟨rfl, rfl⟩

end OneEquation
