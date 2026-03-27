/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/CarrierArchitecture.lean — The Forced Carrier Architecture

Every GRM M canonically decomposes into:
  A = M.carrier (ambient)
  C = Fix(M.selfApp) = {x | selfApp x = x} (canonical subdomain)
  incl = Subtype.val (inclusion)
  norm = selfApp (normalization)
  canonicalizer = incl ∘ norm = selfApp (by rfl)

This decomposition is FORCED by the retraction equation alone. The moment
fold ∘ unfold = id, selfApp is idempotent, Fix(selfApp) exists, and the
carrier splits into C (substrate, full isomorphism) and A\C (naming cost).

The regime question IS inhabitation of the graded naming layer:
  - FixedGradeReflectiveCarrier: does a grade-compatible extension exist?
  - grade_compatible_extension_iff: yes iff selfApp is grade-non-increasing
  - The extension, when it exists, is unique (Subsingleton)
  - FixedGradeDriftCarrier generalizes to bounded drift

selfApp = id (naming is free) ↔ full isomorphism ↔ strict naming layer inhabited.
selfApp ≠ id (naming has cost) ↔ the obstruction is characterized by
  factorsThrough, nonclosure, and the counting gap.
The identification with computational complexity classes is made at the
Complexity level (Tier 7) through the rfl bridge — not at this
determination level.
-/
import OneEquation.Core.Regime

set_option autoImplicit false

namespace OneEquation

-- ════════════════════════════════════════════════════════════
-- Section 1: The ungraded core — always present
-- Every GRM has this unconditionally. No grade hypothesis needed.
-- ════════════════════════════════════════════════════════════

/-- The ungraded reflective carrier: a section-retraction pair between
    an ambient carrier A and a canonical subdomain C.

    Every GRM instantiates this via C := Fix(selfApp), norm := selfApp.
    No grade hypothesis needed — the retract exists unconditionally
    by idempotence of selfApp (from roundtrip). -/
structure ReflectiveCarrierData where
  /-- The ambient carrier. -/
  A : Type
  /-- The canonical subdomain (= Fix of some idempotent). -/
  C : Type
  /-- Inclusion: canonical objects embed into the ambient carrier. -/
  incl : C → A
  /-- Normalization: projects ambient objects to canonical form. -/
  norm : A → C
  /-- Section: normalizing an included canonical object recovers it. -/
  sect : ∀ c, norm (incl c) = c

-- ════════════════════════════════════════════════════════════
-- Section 2: The graded extensions — the naming layer
-- Inhabitation of these IS the regime question.
-- ════════════════════════════════════════════════════════════

/-- A grade-compatible extension of ReflectiveCarrierData with a fixed
    ambient grade. Parametrized by a specific grade function and asks:
    does a compatible C-grade exist making normalization non-increasing?

    For a GRM M, inhabitation of
      FixedGradeReflectiveCarrier M.toReflectiveCarrierData M.grade
    is literally the regime question: does the naming layer exist for
    M's own grade? See grade_compatible_extension_iff. -/
structure FixedGradeReflectiveCarrier
    (R : ReflectiveCarrierData) (grade_A : R.A → Nat) where
  /-- Grade on the canonical subdomain. -/
  grade_C : R.C → Nat
  /-- Inclusion preserves grade. -/
  grade_compat : ∀ c, grade_A (R.incl c) = grade_C c
  /-- Normalization is grade-non-increasing. -/
  norm_grade_le : ∀ a, grade_C (R.norm a) ≤ grade_A a

/-- A drifted grade extension: normalization may increase grade by at
    most `drift`. Generalizes FixedGradeReflectiveCarrier (drift = 0).

    The drift parameter turns the strict grade boundary into a spectrum:
    - drift = 0: selfApp is grade-non-increasing (Group B/C)
    - drift = k > 0: selfApp may increase grade by up to k
    - no finite drift: selfApp gap unbounded (separation) -/
structure FixedGradeDriftCarrier
    (R : ReflectiveCarrierData) (grade_A : R.A → Nat) (drift : Nat) where
  /-- Grade on the canonical subdomain. -/
  grade_C : R.C → Nat
  /-- Inclusion preserves grade. -/
  grade_compat : ∀ c, grade_A (R.incl c) = grade_C c
  /-- Normalization is grade-non-increasing up to drift. -/
  norm_grade_le_drift : ∀ a, grade_C (R.norm a) ≤ grade_A a + drift

/-- Zero-drift carrier → strict carrier (the fields coincide). -/
def FixedGradeDriftCarrier.toStrict
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat}
    (E : FixedGradeDriftCarrier R grade_A 0) :
    FixedGradeReflectiveCarrier R grade_A where
  grade_C := E.grade_C
  grade_compat := E.grade_compat
  norm_grade_le := E.norm_grade_le_drift

/-- Strict carrier → zero-drift carrier. -/
def FixedGradeReflectiveCarrier.toDrift
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat}
    (E : FixedGradeReflectiveCarrier R grade_A) :
    FixedGradeDriftCarrier R grade_A 0 where
  grade_C := E.grade_C
  grade_compat := E.grade_compat
  norm_grade_le_drift := E.norm_grade_le

-- ════════════════════════════════════════════════════════════
-- Section 3: Derived properties — ungraded
-- ════════════════════════════════════════════════════════════

/-- The induced endomorphism on A: incl ∘ norm.
    On a GRM, this IS selfApp (definitionally). -/
def ReflectiveCarrierData.canonicalize (R : ReflectiveCarrierData) (a : R.A) : R.A :=
  R.incl (R.norm a)

/-- The canonicalizer is idempotent.
    Proof: incl(norm(incl(norm a))) = incl(norm a) by sect. -/
theorem ReflectiveCarrierData.canonicalize_idempotent (R : ReflectiveCarrierData) :
    ∀ a, R.canonicalize (R.canonicalize a) = R.canonicalize a := by
  intro a
  show R.incl (R.norm (R.incl (R.norm a))) = R.incl (R.norm a)
  rw [R.sect]

/-- The canonicalizer is the identity on included elements. -/
theorem ReflectiveCarrierData.canonicalize_incl (R : ReflectiveCarrierData) :
    ∀ c, R.canonicalize (R.incl c) = R.incl c := by
  intro c
  show R.incl (R.norm (R.incl c)) = R.incl c
  rw [R.sect]

/-- incl is injective (norm is left inverse). -/
theorem ReflectiveCarrierData.incl_injective (R : ReflectiveCarrierData) :
    Function.Injective R.incl := by
  intro c1 c2 h
  have h1 := R.sect c1
  have h2 := R.sect c2
  rw [h] at h1
  rw [← h1, h2]

/-- Fixed points of canonicalize are exactly the image of incl. -/
theorem ReflectiveCarrierData.canonical_iff_in_image (R : ReflectiveCarrierData) (a : R.A) :
    R.canonicalize a = a ↔ ∃ c, R.incl c = a := by
  constructor
  · intro h; exact ⟨R.norm a, h⟩
  · intro ⟨c, hc⟩; rw [← hc, R.canonicalize_incl]

-- ════════════════════════════════════════════════════════════
-- Section 4: Every GRM induces ReflectiveCarrierData
-- The carrier architecture is FORCED by the retraction equation.
-- ════════════════════════════════════════════════════════════

/-- Every RetractionModel induces ReflectiveCarrierData.
    The carrier architecture is forced by the retraction alone — no grade needed.
    This is the pre-semantic version: the computation kernel is unconditionally present. -/
def RetractionModel.toReflectiveCarrierData (R : RetractionModel) :
    ReflectiveCarrierData where
  A := R.carrier
  C := { x : R.carrier // R.selfApp x = x }
  incl := Subtype.val
  norm a := ⟨R.selfApp a, R.selfApp_idempotent a⟩
  sect c := by
    ext
    show R.selfApp c.val = c.val
    exact c.property

/-- The canonicalizer of RM's ReflectiveCarrierData IS selfApp. -/
theorem RetractionModel.reflectiveCarrierData_canonicalize (R : RetractionModel) :
    ∀ a, R.toReflectiveCarrierData.canonicalize a = R.selfApp a :=
  fun _ => rfl

/-- Every GRM induces a ReflectiveCarrierData via
    C := {x // selfApp x = x}, norm x := ⟨selfApp x, idempotence⟩.

    This works unconditionally — no grade hypothesis needed.
    The retract (computation) is always present. -/
def GRM.toReflectiveCarrierData (M : GRM) :
    ReflectiveCarrierData where
  A := M.carrier
  C := { x : M.carrier // M.selfApp x = x }
  incl := Subtype.val
  norm a := ⟨M.selfApp a, M.selfApp_idempotent a⟩
  sect c := by
    ext
    show M.selfApp c.val = c.val
    exact c.property

/-- The canonicalizer of GRM's ReflectiveCarrierData IS selfApp.
    This is definitional (rfl). The carrier architecture is forced:
    canonicalize = incl ∘ norm = Subtype.val ∘ (fun a => ⟨selfApp a, ...⟩) = selfApp. -/
theorem GRM.reflectiveCarrierData_canonicalize (M : GRM) :
    ∀ a, M.toReflectiveCarrierData.canonicalize a = M.selfApp a :=
  fun _ => rfl

-- ════════════════════════════════════════════════════════════
-- Section 5: Grade uniqueness and subsingleton
-- The naming layer, when it exists, is UNIQUE — not chosen.
-- ════════════════════════════════════════════════════════════

/-- Grade on C is uniquely determined: grade_compat forces
    grade_C c = grade_A (incl c). No choice involved. -/
theorem FixedGradeReflectiveCarrier.grade_C_unique
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat}
    (E : FixedGradeReflectiveCarrier R grade_A) :
    ∀ c, E.grade_C c = grade_A (R.incl c) :=
  fun c => (E.grade_compat c).symm

/-- Drifted version: grade_C forced regardless of drift value. -/
theorem FixedGradeDriftCarrier.grade_C_unique
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat} {drift : Nat}
    (E : FixedGradeDriftCarrier R grade_A drift) :
    ∀ c, E.grade_C c = grade_A (R.incl c) :=
  fun c => (E.grade_compat c).symm

/-- The strict extension is a subsingleton: grade_compat forces grade_C,
    and the remaining fields are Props. Two extensions are literally equal —
    the naming layer is forced, not chosen. -/
instance FixedGradeReflectiveCarrier.instSubsingleton
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat} :
    Subsingleton (FixedGradeReflectiveCarrier R grade_A) :=
  ⟨fun E₁ E₂ => by
    have h : E₁.grade_C = E₂.grade_C :=
      funext fun c => by rw [E₁.grade_C_unique, E₂.grade_C_unique]
    cases E₁; cases E₂; congr⟩

/-- Drifted extension is also subsingleton at each drift level. -/
instance FixedGradeDriftCarrier.instSubsingleton
    {R : ReflectiveCarrierData} {grade_A : R.A → Nat} {drift : Nat} :
    Subsingleton (FixedGradeDriftCarrier R grade_A drift) :=
  ⟨fun E₁ E₂ => by
    have h : E₁.grade_C = E₂.grade_C :=
      funext fun c => by rw [E₁.grade_C_unique, E₂.grade_C_unique]
    cases E₁; cases E₂; congr⟩

-- ════════════════════════════════════════════════════════════
-- Section 6: THE INHABITATION THEOREMS
-- The regime question IS inhabitation of the naming layer.
-- ════════════════════════════════════════════════════════════

/-- The regime question for a specific GRM: does a grade-compatible
    extension exist for M's own ReflectiveCarrierData and M's own grade? -/
abbrev GRM.GradeCompatibleExtension (M : GRM) :=
  FixedGradeReflectiveCarrier M.toReflectiveCarrierData M.grade

/-- THE INHABITATION THEOREM.

    A GRM admits a grade-compatible extension of its canonical retract
    if and only if selfApp is grade-non-increasing.

    Forward: the extension's grade_compat + norm_grade_le chain gives
    grade(selfApp x) = grade_C(norm x) ≤ grade(x).
    Reverse: set grade_C c := grade(c.val); grade_compat is rfl,
    norm_grade_le is exactly the hypothesis.

    This makes the central claim — "the regime question IS whether the
    graded naming layer can be inhabited" — literally true in Lean. -/
theorem GRM.grade_compatible_extension_iff (M : GRM) :
    Nonempty M.GradeCompatibleExtension ↔
    (∀ x, M.grade (M.selfApp x) ≤ M.grade x) := by
  constructor
  · -- Forward: extension → selfApp grade-non-increasing
    intro ⟨G⟩ x
    -- grade_compat: grade(incl(norm x)) = grade_C(norm x)
    -- For GRM's toReflectiveCarrierData, incl(norm x) = selfApp x definitionally
    have h1 : M.grade (M.selfApp x) =
        G.grade_C (M.toReflectiveCarrierData.norm x) :=
      G.grade_compat (M.toReflectiveCarrierData.norm x)
    have h2 := G.norm_grade_le x
    omega
  · -- Reverse: selfApp grade-non-increasing → construct extension
    intro h
    exact ⟨{
      grade_C := fun c => M.grade c.val
      grade_compat := fun _ => rfl
      norm_grade_le := h
    }⟩

/-- The canonical extension: grade_C c := grade(c.val).
    This is the unique witness when selfApp is grade-non-increasing. -/
def GRM.mkGradeCompatibleExtension (M : GRM)
    (h : ∀ x, M.grade (M.selfApp x) ≤ M.grade x) :
    M.GradeCompatibleExtension where
  grade_C := fun c => M.grade c.val
  grade_compat := fun _ => rfl
  norm_grade_le := h

/-- For GRM extensions, grade_C is forced to be M.grade on the
    fixed-point subtype. Any grade-compatible extension must grade
    canonical elements by their ambient grade — there is no choice. -/
theorem GRM.grade_compatible_extension_unique (M : GRM)
    (E : M.GradeCompatibleExtension) :
    ∀ c, E.grade_C c = M.grade c.val :=
  E.grade_C_unique

/-- The drifted regime question for a specific GRM. -/
abbrev GRM.DriftCompatibleExtension (M : GRM) (k : Nat) :=
  FixedGradeDriftCarrier M.toReflectiveCarrierData M.grade k

/-- THE DRIFTED INHABITATION THEOREM.

    A GRM admits a drifted grade extension with drift k if and only if
    selfApp increases grade by at most k.

    - drift = 0 recovers grade_compatible_extension_iff
    - no finite drift ↔ UnboundedGap -/
theorem GRM.drift_extension_iff (M : GRM) (k : Nat) :
    Nonempty (M.DriftCompatibleExtension k) ↔
    (∀ x, M.grade (M.selfApp x) ≤ M.grade x + k) := by
  constructor
  · -- Forward: extension → selfApp bounded by drift
    intro ⟨G⟩ x
    have h1 : M.grade (M.selfApp x) =
        G.grade_C (M.toReflectiveCarrierData.norm x) :=
      G.grade_compat (M.toReflectiveCarrierData.norm x)
    have h2 := G.norm_grade_le_drift x
    omega
  · -- Reverse: bounded selfApp → construct extension
    intro h
    exact ⟨{
      grade_C := fun c => M.grade c.val
      grade_compat := fun _ => rfl
      norm_grade_le_drift := h
    }⟩

-- ════════════════════════════════════════════════════════════
-- Section 7: UnboundedGap and drift monotonicity
-- ════════════════════════════════════════════════════════════

/-- UnboundedGap: the additive gap from selfApp is unbounded.
    - SelfAppUnbounded: threshold overflow at every grade (∀ d, ∃ x, grade x ≤ d ∧ grade(selfApp x) > d)
    - UnboundedGap: the additive gap itself is unbounded (∀ k, ∃ x, grade(selfApp x) > grade x + k)
    These are independent predicates: neither implies the other. -/
def GRM.UnboundedGap (M : GRM) : Prop :=
  ∀ k, ∃ x, M.grade (M.selfApp x) > M.grade x + k

/-- Whether any finite drift is admissible. -/
def GRM.FiniteDrift (M : GRM) : Prop :=
  ∃ k, Nonempty (M.DriftCompatibleExtension k)

/-- Whether M admits drift k. -/
abbrev GRM.AdmitsDrift (M : GRM) (k : Nat) : Prop :=
  Nonempty (M.DriftCompatibleExtension k)

/-- Drift monotonicity: admissible drift set is upward-closed. -/
theorem GRM.drift_extension_mono (M : GRM) {k ℓ : Nat} (h : k ≤ ℓ) :
    Nonempty (M.DriftCompatibleExtension k) →
    Nonempty (M.DriftCompatibleExtension ℓ) := by
  rw [M.drift_extension_iff, M.drift_extension_iff]
  intro hk x
  have := hk x; omega

/-- UnboundedGap ↔ no finite drift exists.
    Forward (constructive): gap witness contradicts extension.
    Reverse (classical): ¬∀ extract ∃ via by_contra/push_neg. -/
theorem GRM.unbounded_gap_iff_no_finite_drift (M : GRM) :
    M.UnboundedGap ↔ ∀ k, ¬Nonempty (M.DriftCompatibleExtension k) := by
  constructor
  · -- Forward: UnboundedGap → no drift at any k (constructive)
    intro h k ⟨G⟩
    have hk := (M.drift_extension_iff k).mp ⟨G⟩
    obtain ⟨x, hgt⟩ := h k
    have := hk x; omega
  · -- Reverse: no finite drift → UnboundedGap (classical)
    intro h k
    have hk : ¬(∀ x, M.grade (M.selfApp x) ≤ M.grade x + k) :=
      fun hle => h k ((M.drift_extension_iff k).mpr hle)
    by_contra hall
    push_neg at hall
    exact hk hall

/-- FiniteDrift ↔ ¬UnboundedGap (classically). -/
theorem GRM.finiteDrift_iff_not_unboundedGap (M : GRM) :
    M.FiniteDrift ↔ ¬M.UnboundedGap := by
  constructor
  · intro ⟨k, hk⟩ hug
    exact (M.unbounded_gap_iff_no_finite_drift.mp hug k) hk
  · intro h
    by_contra hno
    apply h
    rw [M.unbounded_gap_iff_no_finite_drift]
    intro k hk
    exact hno ⟨k, hk⟩

/-- Strict extension ↔ drift-0 extension. -/
theorem GRM.grade_compatible_iff_drift_zero (M : GRM) :
    Nonempty M.GradeCompatibleExtension ↔ Nonempty (M.DriftCompatibleExtension 0) := by
  constructor
  · intro ⟨E⟩; exact ⟨E.toDrift⟩
  · intro ⟨E⟩; exact ⟨E.toStrict⟩

-- ════════════════════════════════════════════════════════════
-- Section 8: Bridge to regime predicates
-- Connecting the carrier architecture to SelfAppBounded/SelfAppUnbounded.
-- ════════════════════════════════════════════════════════════

/-- Grade-compatible extension implies SelfAppBounded.
    GradeCompatibleExtension → grade-non-increasing → SelfAppBounded at d = 0.
    Contrapositive: ¬SelfAppBounded → strict naming uninhabitable. -/
theorem GRM.grade_compatible_extension_implies_SelfAppBounded (M : GRM) :
    Nonempty M.GradeCompatibleExtension → SelfAppBounded M :=
  fun h => ⟨0, fun x hx =>
    Nat.le_trans ((M.grade_compatible_extension_iff.mp h) x) hx⟩

/-- SelfAppUnbounded makes the grade-compatible extension uninhabitable. -/
theorem GRM.no_grade_compatible_extension_of_unbounded (M : GRM)
    (hub : SelfAppUnbounded M) :
    ¬Nonempty M.GradeCompatibleExtension := by
  intro h
  have hle := M.grade_compatible_extension_iff.mp h
  obtain ⟨x, hxd, hgt⟩ := hub.overflows 0
  have := hle x; omega

/-- If selfApp increases grade, the element is NOT a fixed point. -/
theorem GRM.overflow_outside_canonical (M : GRM)
    (x : M.carrier)
    (hoverflow : M.grade (M.selfApp x) > M.grade x) :
    M.selfApp x ≠ x := by
  intro heq
  rw [heq] at hoverflow
  exact Nat.lt_irrefl _ hoverflow

/-- Overflow at x implies x is not a fixed point of selfApp. -/
theorem GRM.overflow_not_fixed (M : GRM)
    (x : M.carrier) (d : Nat)
    (hle : M.grade x ≤ d)
    (hgt : M.grade (M.selfApp x) > d) :
    M.selfApp x ≠ x := by
  intro heq; rw [heq] at hgt; omega

/-- Fixed points are immune to overflow. -/
theorem GRM.fixed_point_immune (M : GRM)
    (x : M.carrier) (hfix : M.selfApp x = x) (d : Nat)
    (hle : M.grade x ≤ d) :
    M.grade (M.selfApp x) ≤ d := by
  rw [hfix]; exact hle

/-- SelfAppUnbounded witnesses are confined to A \ Fix(selfApp). -/
theorem GRM.selfAppUnbounded_witnesses_outside_C (M : GRM)
    (hub : SelfAppUnbounded M) (d : Nat) :
    ∃ x, M.grade x ≤ d ∧ M.grade (M.selfApp x) > d ∧ M.selfApp x ≠ x := by
  obtain ⟨x, hle, hgt⟩ := hub.overflows d
  exact ⟨x, hle, hgt, M.overflow_not_fixed x d hle hgt⟩

end OneEquation
