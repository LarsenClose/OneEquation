/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Core/SplitIdempotent.lean — ReflectiveCarrierData
as the canonical splitting of an idempotent endomorphism.

Categorical significance: a split idempotent (also called a splitting of
an idempotent, or a retract) is the canonical factorization of an
idempotent e : A → A into a section-retraction pair through the
fixed-point subobject Fix(e). ReflectiveCarrierData IS this splitting,
not a bespoke construction. This file makes that identification explicit.

The equivalence:

  SplitIdempotent ≃ ReflectiveCarrierData

is witnessed by:
  - toSplitIdempotent: R ↦ (A, incl ∘ norm, idempotent)
  - toReflectiveCarrierData: S ↦ (A, Fix(e), Subtype.val, ⟨e·, idem⟩, sect)

The roundtrip theorems show these are inverses up to the canonicalizer/
endomorphism: the essential data (the idempotent action on A) is
preserved exactly.

STATUS: 0 sorry.
-/

import OneEquation.Core.CarrierArchitecture

set_option autoImplicit false

namespace OneEquation

-- ════════════════════════════════════════════════════════════
-- Section 1: SplitIdempotent — the abstract structure
-- ════════════════════════════════════════════════════════════

/-- A split idempotent: an endomorphism e : A → A satisfying e ∘ e = e
    (pointwise). This is the abstract categorical notion — a morphism
    that factors through its own image. -/
structure SplitIdempotent where
  /-- The ambient type. -/
  A : Type
  /-- The idempotent endomorphism. -/
  e : A → A
  /-- Idempotence: applying e twice is the same as applying it once. -/
  idem : ∀ a, e (e a) = e a

-- ════════════════════════════════════════════════════════════
-- Section 2: ReflectiveCarrierData → SplitIdempotent
-- ════════════════════════════════════════════════════════════

/-- Every ReflectiveCarrierData gives a SplitIdempotent via the
    canonicalizer incl ∘ norm. Idempotence follows from the section
    property: norm(incl(norm(a))) = norm(a), so
    incl(norm(incl(norm(a)))) = incl(norm(a)). -/
def ReflectiveCarrierData.toSplitIdempotent (R : ReflectiveCarrierData) :
    SplitIdempotent where
  A := R.A
  e := R.canonicalize
  idem := R.canonicalize_idempotent

-- ════════════════════════════════════════════════════════════
-- Section 3: SplitIdempotent → ReflectiveCarrierData
-- ════════════════════════════════════════════════════════════

/-- Every SplitIdempotent gives a ReflectiveCarrierData via the
    canonical splitting: C = Fix(e) = { a | e a = a }, incl = val,
    norm a = ⟨e a, idem a⟩, sect from the fixed-point property. -/
def SplitIdempotent.toReflectiveCarrierData (S : SplitIdempotent) :
    ReflectiveCarrierData where
  A := S.A
  C := { a : S.A // S.e a = a }
  incl := Subtype.val
  norm a := ⟨S.e a, S.idem a⟩
  sect c := by
    ext
    show S.e c.val = c.val
    exact c.property

-- ════════════════════════════════════════════════════════════
-- Section 4: Roundtrip theorems
-- ════════════════════════════════════════════════════════════

/-- Roundtrip 1: ReflectiveCarrierData → SplitIdempotent →
    ReflectiveCarrierData preserves the canonicalizer.

    Starting from R, the SplitIdempotent has e = R.canonicalize.
    The reconstructed ReflectiveCarrierData has C = Fix(R.canonicalize),
    and its canonicalize is val ∘ ⟨R.canonicalize ·, ...⟩ = R.canonicalize.
    So the endomorphism on A is preserved exactly. -/
theorem ReflectiveCarrierData.splitIdempotent_roundtrip
    (R : ReflectiveCarrierData) :
    ∀ a, (R.toSplitIdempotent.toReflectiveCarrierData).canonicalize a =
         R.canonicalize a := by
  intro a
  rfl

/-- Roundtrip 2: SplitIdempotent → ReflectiveCarrierData →
    SplitIdempotent preserves the endomorphism.

    Starting from S, the ReflectiveCarrierData has
    canonicalize a = val ⟨S.e a, S.idem a⟩ = S.e a.
    So the reconstructed SplitIdempotent has e = S.e. -/
theorem SplitIdempotent.reflectiveCarrierData_roundtrip
    (S : SplitIdempotent) :
    ∀ a, (S.toReflectiveCarrierData.toSplitIdempotent).e a = S.e a := by
  intro a
  rfl

-- ════════════════════════════════════════════════════════════
-- Section 5: GRM connection
-- ════════════════════════════════════════════════════════════

/-- Every GRM's toSplitIdempotent has e = selfApp.

    The chain: GRM → ReflectiveCarrierData (via C = Fix(selfApp),
    norm = selfApp) → SplitIdempotent (via e = canonicalize = selfApp).
    The canonicalize of GRM's ReflectiveCarrierData is definitionally
    selfApp (Subtype.val ∘ ⟨selfApp ·, ...⟩). -/
theorem GRM.splitIdempotent_is_selfApp (M : GRM) :
    ∀ x, (M.toReflectiveCarrierData.toSplitIdempotent).e x = M.selfApp x := by
  intro x
  rfl

-- ════════════════════════════════════════════════════════════
-- Section 6: Fixed-point equivalence preservation
-- ════════════════════════════════════════════════════════════

/-- The fixed-point subtype of a SplitIdempotent. -/
def SplitIdempotent.FixedPoints (S : SplitIdempotent) : Type :=
  { a : S.A // S.e a = a }

/-- The canonical subdomain of the induced ReflectiveCarrierData
    IS the fixed-point subtype of the SplitIdempotent (definitionally). -/
theorem SplitIdempotent.fixedPoints_eq_C (S : SplitIdempotent) :
    S.FixedPoints = S.toReflectiveCarrierData.C :=
  rfl

/-- Going through the roundtrip preserves the fixed-point predicate:
    an element is a fixed point of R.canonicalize iff it is a fixed point
    of the reconstructed endomorphism. -/
theorem ReflectiveCarrierData.splitIdempotent_preserves_fixed
    (R : ReflectiveCarrierData) (a : R.A) :
    (R.toSplitIdempotent.toReflectiveCarrierData).canonicalize a = a ↔
    R.canonicalize a = a := by
  constructor
  · intro h; rwa [R.splitIdempotent_roundtrip] at h
  · intro h; rwa [R.splitIdempotent_roundtrip]

/-- Fixed points of a SplitIdempotent embed into the ambient type via
    inclusion, and every element of A maps to a fixed point via e. -/
theorem SplitIdempotent.fixed_point_section_retraction (S : SplitIdempotent) :
    -- Inclusion followed by e is the identity on fixed points
    (∀ c : S.FixedPoints, S.e c.val = c.val) ∧
    -- e maps every element to a fixed point
    (∀ a, S.e (S.e a) = S.e a) :=
  ⟨fun c => c.property, S.idem⟩

/-- The image of e consists exactly of the fixed points:
    a ∈ Im(e) ↔ e(a) = a.

    Forward: if a = e(b), then e(a) = e(e(b)) = e(b) = a.
    Reverse: if e(a) = a, then a = e(a) ∈ Im(e). -/
theorem SplitIdempotent.image_eq_fixed (S : SplitIdempotent) (a : S.A) :
    (∃ b, S.e b = a) ↔ S.e a = a := by
  constructor
  · intro ⟨b, hb⟩
    rw [← hb, S.idem]
  · intro h
    exact ⟨a, h⟩

-- ════════════════════════════════════════════════════════════
-- Section 7: GRM through SplitIdempotent
-- ════════════════════════════════════════════════════════════

/-- The GRM-to-SplitIdempotent-to-ReflectiveCarrierData roundtrip
    preserves the canonicalizer (which is selfApp). -/
theorem GRM.splitIdempotent_roundtrip_canonicalize (M : GRM) :
    ∀ x, (M.toReflectiveCarrierData.toSplitIdempotent.toReflectiveCarrierData).canonicalize x =
         M.selfApp x := by
  intro x
  rw [M.toReflectiveCarrierData.splitIdempotent_roundtrip,
      M.reflectiveCarrierData_canonicalize]

end OneEquation
