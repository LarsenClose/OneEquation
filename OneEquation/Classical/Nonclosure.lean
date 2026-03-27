/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Nonclosure.lean — Structural Nonclosure

Structural nonclosure: no FoldUnfoldSection from transportRM(classicalRM) to
classicalRM when headerLen > 0. Pre-semantic: no grade in the type signature.

Proof: any such map φ forces R.fold(φ.map t) = φ.map t AND
R.unfold(φ.map t) = φ.map t. But fold shortens by headerLen
and unfold lengthens by headerLen. Contradiction by omega.
-/
import OneEquation.Core.Transport
import OneEquation.Classical.Instantiation

set_option autoImplicit false

namespace OneEquation

variable (h : SelfAppHeader)

/-- No FoldUnfoldSection from transportRM(classicalRM) to classicalRM
    when headerLen > 0. Pre-semantic: no grade in the type signature.
    The substrate is structurally unreachable. -/
theorem fold_unfold_nonclosure (hne : h.headerLen > 0)
    (φ : FoldUnfoldSection (transportRM (classicalRM h))
                            (classicalRM h)) :
    False := by
  set R := classicalRM h
  set TR := transportRM R
  set t := Morphism.identity R
  -- In TR, fold t = t because unfold = id and roundtrip fires
  have h_fold_id : TR.fold t = t := TR.roundtrip t
  -- φ commutes with fold: φ(TR.fold t) = R.fold(φ t)
  -- Since TR.fold t = t: φ t = R.fold(φ t), so R.fold fixes φ t
  have h1 : R.fold (φ.map t) = φ.map t := by
    have := φ.map_fold t; rw [h_fold_id] at this; exact this.symm
  -- φ commutes with unfold: φ(TR.unfold t) = R.unfold(φ t)
  -- Since TR.unfold = id: φ t = R.unfold(φ t), so R.unfold fixes φ t
  have h2 : R.unfold (φ.map t) = φ.map t := by
    have := φ.map_unfold t; exact this.symm
  -- R.fold and R.unfold agree on φ t
  have h_eq : R.fold (φ.map t) = R.unfold (φ.map t) := by rw [h1, h2]
  -- But fold = drop headerLen (shortens), unfold = prepend header (lengthens)
  have h_len : List.length (R.fold (φ.map t)) ≤ List.length (φ.map t) := by
    simp [R, classicalRM, tmFold, List.length_drop]
  have h_len2 : List.length (R.unfold (φ.map t)) ≥
      List.length (φ.map t) + h.headerLen := by
    simp [R, classicalRM, tmUnfold, List.length_append, h.headerLen_eq]; omega
  rw [h_eq] at h_len; omega

end OneEquation
