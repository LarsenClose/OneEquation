/-
Copyright (c) 2026 Larsen Close. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Larsen Close

OneEquation/Classical/BinString.lean — Classical Binary String Carrier

The classical carrier for computation: binary strings with
length-based grading and self-application headers.
-/
import Mathlib.Tactic

set_option autoImplicit false

namespace OneEquation

-- ═══════════════════════════════════════════════════════════
-- Binary strings and grade
-- ═══════════════════════════════════════════════════════════

/-- The classical carrier: finite binary strings. -/
abbrev BinString := List Bool

/-- Grade = description length. -/
def grade (s : BinString) : Nat := s.length

theorem grade_nil : grade [] = 0 := rfl

theorem grade_cons (b : Bool) (s : BinString) : grade (b :: s) = grade s + 1 := by
  simp [grade]

theorem grade_append (a b : BinString) : grade (a ++ b) = grade a + grade b := by
  simp [grade]

-- ═══════════════════════════════════════════════════════════
-- Self-application header
-- ═══════════════════════════════════════════════════════════

/-- The self-application header: a fixed binary string that
    encodes the universal self-application program.
    headerLen is bundled for convenience. -/
structure SelfAppHeader where
  header : BinString
  headerLen : Nat
  headerLen_eq : headerLen = header.length

/-- A concrete header: [true] with headerLen = 1. -/
def concreteHeader : SelfAppHeader where
  header := [true]
  headerLen := 1
  headerLen_eq := rfl

theorem concreteHeader_positive : concreteHeader.headerLen > 0 := by decide

-- ═══════════════════════════════════════════════════════════
-- fold and unfold on BinString
-- ═══════════════════════════════════════════════════════════

variable (h : SelfAppHeader)

/-- fold = drop the header prefix. -/
def tmFold (x : BinString) : BinString :=
  x.drop h.headerLen

/-- unfold = prepend the header. -/
def tmUnfold (x : BinString) : BinString :=
  h.header ++ x

/-- The retraction equation: fold ∘ unfold = id.
    Dropping headerLen from (header ++ x) recovers x. -/
theorem tmFold_tmUnfold (x : BinString) :
    tmFold h (tmUnfold h x) = x := by
  simp [tmFold, tmUnfold, h.headerLen_eq]

/-- selfApp = unfold ∘ fold on BinString. -/
def tmSelfApp (x : BinString) : BinString :=
  tmUnfold h (tmFold h x)

/-- selfApp grade is bounded: grade(selfApp x) ≤ grade(x) + headerLen. -/
theorem tmSelfApp_grade_bounded (x : BinString) :
    grade (tmSelfApp h x) ≤ grade x + h.headerLen := by
  simp only [tmSelfApp, tmUnfold, tmFold, grade,
             List.length_append, List.length_drop, h.headerLen_eq]
  omega

end OneEquation
