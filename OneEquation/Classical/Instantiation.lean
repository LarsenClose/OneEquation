/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/Instantiation.lean — Classical Instantiation

The classical computation model instantiated at three determination levels:
  classicalRM  — RetractionModel (pre-semantic, no grade)
  classicalGRM — GRM (+ grade = length)
  classicalAdmissibleEncoding — AdmissibleEncoding (+ overhead = headerLen)
-/
import OneEquation.Core.AdmissibleEncoding
import OneEquation.Classical.BinString

set_option autoImplicit false

namespace OneEquation

variable (h : SelfAppHeader)

/-- The classical carrier as a RetractionModel (pre-semantic, no grade). -/
def classicalRM : RetractionModel where
  carrier := BinString
  fold := tmFold h
  unfold := tmUnfold h
  roundtrip := tmFold_tmUnfold h

/-- The classical GRM: extends classicalRM with grade = length. -/
def classicalGRM : GRM where
  toRetractionModel := classicalRM h
  grade := grade

/-- selfApp on classicalGRM = tmSelfApp. -/
theorem classicalGRM_selfApp_eq (x : BinString) :
    (classicalGRM h).selfApp x = tmSelfApp h x := rfl

/-- simp lemma: classicalGRM.fold unfolds to tmFold.
    Needed because GRM extends RetractionModel — simp [classicalGRM]
    no longer reaches tmFold in one step. -/
@[simp] theorem classicalGRM_fold (x : BinString) :
    (classicalGRM h).fold x = tmFold h x := rfl

/-- simp lemma: classicalGRM.unfold unfolds to tmUnfold. -/
@[simp] theorem classicalGRM_unfold (x : BinString) :
    (classicalGRM h).unfold x = tmUnfold h x := rfl

/-- The classical computation model as an AdmissibleEncoding.
    overhead = headerLen. selfApp bounded by tmSelfApp_grade_bounded.
    This is the formal bridge: once this instance exists, all
    encoding-invariant results apply to classical computation. -/
def classicalAdmissibleEncoding : AdmissibleEncoding where
  toGRM := classicalGRM h
  overhead := h.headerLen
  selfApp_bounded := tmSelfApp_grade_bounded h

end OneEquation
