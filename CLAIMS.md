# CLAIMS.md -- OneEquation

Complete theorem inventory. Every theorem name and axiom profile is
machine-verified via `lean_verify`.

---

## Summary

| Metric | Value |
|--------|-------|
| Lean files | 22 (9 Core, 7 Classical, 4 Complexity, 1 Cascade, 1 root) |
| Total lines | ~4,300 |
| Sorry count | **0** |
| Lean foundational axioms | propext, Classical.choice, Quot.sound (standard Lean/Mathlib) |
| Custom axioms | **0** |
| Structures defined | 28 |
| Theorems/definitions | 329 public declarations |
| Determination tiers | 9 (Tiers 0-8) |

**Axiom profile.** Every theorem in the project uses only the standard Lean 4 kernel
axioms: `propext`, `Classical.choice`, `Quot.sound` -- the same axioms Mathlib uses.
Zero custom axioms. Zero project-specific axioms. Axiom profiles verified via
`#print axioms` from a fresh `lake build` (see Axiom Audit section). Core algebraic
identities (idempotence, absorption, witness search) require zero axioms. Classical
reasoning (by_cases, Finite.surjective_of_injective) introduces Classical.choice.
Structural congr/funext introduces Quot.sound. List/Nat simp lemmas introduce propext.

---

## File Inventory

| File | Lines | Tier | Role |
|------|-------|------|------|
| `OneEquation.lean` | 27 | -- | Root import aggregator |
| `Core/Primitives.lean` | 292 | 0-1 | Retraction, RetractionModel, GRM, FullRetraction |
| `Core/Regime.lean` | 145 | 1 | Regime predicates, classification, concrete models |
| `Core/Transport.lean` | 141 | 3 | Transport model T(M), FoldUnfoldSection |
| `Core/CarrierArchitecture.lean` | 453 | 2 | Carrier decomposition, naming layer, overflow confinement |
| `Core/CertifyExtract.lean` | 223 | 4 | Projection, certify/extract asymmetry |
| `Core/SplitIdempotent.lean` | 188 | 2 | Categorical splitting; ReflectiveCarrierData ↔ SplitIdempotent |
| `Core/UniversalProperty.lean` | 341 | 2 | Universal property; carrier architecture unique up to unique iso |
| `Core/ReencodingInvariance.lean` | 413 | 2 | BoundedGRMEquiv; encoding invariance; regime invariance |
| `Core/AdmissibleEncoding.lean` | 80 | 2 | AdmissibleEncoding; SameSemantics; computation model interface |
| `Classical/BinString.lean` | 86 | 5 | Binary string carrier, fold/unfold geometry |
| `Classical/CountingEngine.lean` | 134 | 6 | N_Val, N_End, polynomial bounds |
| `Classical/Instantiation.lean` | 57 | 5 | classicalRM, classicalGRM, classicalAdmissibleEncoding |
| `Classical/RegimeClassification.lean` | 41 | 6 | classicalGRM regime B placement |
| `Classical/Nonclosure.lean` | 54 | 5 | Structural nonclosure |
| `Classical/Openness.lean` | 32 | 8 | headerLen = 0 gives Group C |
| `Classical/CarrierCounting.lean` | 198 | 6 | Two-level naming gap, bounded asymmetry |
| `Classical/Complexity/StepBounded.lean` | 189 | 7 | Step-bounded computation, pair encoding |
| `Classical/Complexity/Language.lean` | 135 | 7 | P, NP, P ⊆ NP |
| `Classical/Complexity/CarrierConnection.lean` | 240 | 7 | Carrier identity, structural properties on complexity carrier |
| `Classical/Complexity/Parallel.lean` | 281 | 1-7 | PNP structure, spectrum, structural bridge |
| `Cascade.lean` | 532 | 0-8 | Complete hierarchy, oracle independence, axiom audit |

---

## Structures (Vocabulary)

These are the types the project defines. Every theorem is stated in terms of these.

### Core Structures (Tiers 0-4)

| Structure | File:Line | Fields | Role |
|-----------|-----------|--------|------|
| `Retraction` | Primitives:32 | `X Y : Type`, `α : X → Y`, `β : Y → X`, `α_β : ∀ y, α (β y) = y` | Two objects, two morphisms, one equation |
| `GradedRetraction` | Primitives:96 | extends `Retraction`, `grade : X → Nat` | Retraction with grade measurement |
| `RetractionModel` | Primitives:123 | `carrier : Type`, `fold unfold : carrier → carrier`, `roundtrip` | Single-carrier retraction, pre-semantic (no grade) |
| `GRM` | Primitives:190 | extends `RetractionModel`, `grade : carrier → Nat` | Single-carrier specialization with grade |
| `FullRetraction` | Primitives:267 | extends `Retraction`, `β_α : ∀ x, β (α x) = x` | Both equations hold, σ = id |
| `SelfAppUnbounded` | Regime:31 | `overflows : ∀ d, ∃ x, grade x ≤ d ∧ grade (selfApp x) > d` | selfApp overflows every grade bound |
| `Morphism` | Transport:29 | `move : R.carrier → R.carrier` | Endomorphism on a RetractionModel's carrier |
| `FoldUnfoldSection` | Transport:68 | `map : R₁.carrier → R₂.carrier`, `map_fold`, `map_unfold` | Weakest structural map between RetractionModels |
| `Transport` | Transport:86 | `move : carrier → carrier`, `overhead : Nat`, `h_grade_bound` | Bounded-overhead map on a GRM |
| `ReflectiveCarrierData` | CarrierArchitecture:49 | `A C : Type`, `incl : C → A`, `norm : A → C`, `sect : ∀ c, norm (incl c) = c` | Section-retraction pair |
| `FixedGradeReflectiveCarrier` | CarrierArchitecture:74 | `grade_C`, `grade_compat`, `norm_grade_le` | Grade-compatible naming layer (drift = 0) |
| `FixedGradeDriftCarrier` | CarrierArchitecture:90 | `grade_C`, `grade_compat`, `norm_grade_le_drift` | Drifted naming layer (drift = k) |
| `Projection` | CertifyExtract:34 | `project`, `target_grade`, `h_reduces`, `h_idempotent` | Grade-reducing idempotent on a GRM |
| `CompatibleProjection` | CertifyExtract:65 | extends `Projection`, `h_fold_compat` | Fold-compatible projection |
| `BoundedCertifyExtractAsymmetry` | CertifyExtract:131 | `proj`, `h_certify`, `h_extract`, `h_drift` | Certify/extract asymmetry with drift bound |
| `CertifyExtractAsymmetry` | CertifyExtract:160 | `proj`, `h_certify`, `h_extract` | Projection preserving certify but blocking extract |
| `BoundedGRMEquiv` | ReencodingInvariance:48 | `f g : carrier → carrier`, `gf fg`, `overhead : Nat`, `f_bounded g_bounded`, `f_compat` | Bounded grade-distorted bijection between two GRMs; admissible re-encoding |
| `SplitIdempotent` | SplitIdempotent:43 | `A : Type`, `e : A → A`, `idem : ∀ a, e (e a) = e a` | Abstract idempotent endomorphism |
| `CompatibleSplitting` | UniversalProperty:47 | `C' : Type`, `incl' : C' → S.A`, `norm' : S.A → C'`, `sect'`, `compat : ∀ a, incl' (norm' a) = S.e a` | Section-retraction pair whose canonicalizer equals a given idempotent |
| `GRMCompatibleSplitting` | UniversalProperty:261 | `C' : Type`, `incl' norm' sect'`, `compat : ∀ x, incl' (norm' x) = M.selfApp x` | Compatible splitting on a GRM's carrier |
| `AdmissibleEncoding` | AdmissibleEncoding:39 | extends `GRM`, `overhead : Nat`, `selfApp_bounded` | Computation model with bounded naming cost |
| `SameSemantics` | AdmissibleEncoding:56 | `translate`, `translate_back`, roundtrips, bounded, `translate_compat` | Two encodings of same computational domain |

### Classical Structures (Tiers 5-7)

| Structure | File:Line | Fields | Role |
|-----------|-----------|--------|------|
| `SelfAppHeader` | BinString:42 | `header : BinString`, `headerLen : Nat`, `headerLen_eq` | Self-application header encoding |
| `PolyBound` | CountingEngine:33 | `degree : Nat`, `constant : Nat` | Polynomial bound p(n) = n^degree + constant |
| `StepBoundedTM` | StepBounded:30 | `run`, `run_zero`, `run_mono` | Deterministic step-bounded computation model |

---

## Tier 0: Retraction

Two objects, two morphisms, one equation: α ∘ β = id. σ = β ∘ α is idempotent.
Im(σ) = Fix(σ). On finite types, σ = id.

**Axioms: none.** All Tier 0 theorems depend on zero axioms.

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `Retraction.σ` | def | Primitives:40 | The dual composition β ∘ α. Endomorphism on X. |
| `Retraction.σ_idempotent` | theorem | Primitives:45 | σ(σ(x)) = σ(x). One rewrite from α_β. |
| `Retraction.α_σ` | theorem | Primitives:52 | α absorbs σ: α(σ(x)) = α(x). |
| `Retraction.σ_image_full_iso` | theorem | Primitives:60 | Both α_β and idempotence hold on Im(σ). |
| `Retraction.witness_search` | theorem | Primitives:67 | If P is σ-preserved and ∃x with P(x), then a fixed point of σ satisfies P. |
| `Retraction.fin_σ_eq_id` | theorem | Primitives:76 | On finite types (Fin n), σ = id. β injective + finite → surjective → done. |

---

## Tier 1: GRM + Regime

Single-carrier specialization: X = Y = carrier, α = fold, β = unfold. selfApp = unfold ∘ fold.
Three regime positions. All three inhabited (conservativity).

**Axioms: none for core identities; propext for grade gap; propext + Quot.sound for concrete models;
propext + Classical.choice + Quot.sound for classification_dn, fin_selfApp_eq_id.**

### GRM Core (Primitives.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GRM.selfApp` | def | Primitives:194 | selfApp = unfold ∘ fold. The section endomorphism. |
| `GRM.selfApp_idempotent` | theorem | Primitives:198 | selfApp(selfApp(x)) = selfApp(x). |
| `GRM.toGradedRetraction` | def | Primitives:205 | Every GRM is a GradedRetraction. |
| `GRM.selfApp_eq_σ` | theorem | Primitives:214 | selfApp = σ at the GradedRetraction level. Definitional (rfl). |
| `GRM.selfApp_image_full_iso` | theorem | Primitives:218 | Both roundtrip and idempotence hold on Im(selfApp). |
| `GRM.gradeGap` | def | Primitives:224 | Grade gap: grade(selfApp(x)) - grade(x). |
| `GRM.substrate_zero_gap` | theorem | Primitives:228 | Grade gap is zero on Im(selfApp). |
| `GRM.universal_witness_search` | theorem | Primitives:235 | selfApp-preserved predicates have fixed-point witnesses. |
| `GRM.fin_selfApp_eq_id` | theorem | Primitives:243 | On finite carriers, selfApp = id. |
| `GRM.selfApp_eq_rm_selfApp` | theorem | Primitives:257 | GRM.selfApp = RetractionModel.selfApp. Definitional (rfl). |

### GradedRetraction (Primitives.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GradedRetraction.gradeGap` | def | Primitives:100 | Grade gap of σ on a graded retraction. |
| `GradedRetraction.fixed_zero_gap` | theorem | Primitives:104 | On Fix(σ), grade gap is zero. |
| `GradedRetraction.substrate_zero_gap` | theorem | Primitives:110 | On Im(σ), grade gap is zero. From σ-idempotence. |

### RetractionModel (Primitives.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `RetractionModel.selfApp` | def | Primitives:130 | selfApp = unfold ∘ fold. The section endomorphism. Pre-semantic (no grade). |
| `RetractionModel.selfApp_idempotent` | theorem | Primitives:134 | selfApp(selfApp(x)) = selfApp(x). |
| `RetractionModel.toRetraction` | def | Primitives:141 | Every RetractionModel is a Retraction with X = Y = carrier. |
| `RetractionModel.selfApp_eq_σ` | theorem | Primitives:149 | selfApp = σ on the underlying Retraction. Definitional (rfl). |
| `RetractionModel.selfApp_image_full_iso` | theorem | Primitives:153 | Both roundtrip and idempotence hold on Im(selfApp). |
| `RetractionModel.witness_search` | theorem | Primitives:160 | selfApp-preserved predicates have fixed-point witnesses. |
| `RetractionModel.fin_selfApp_eq_id` | theorem | Primitives:168 | On finite carriers, selfApp = id. |

### FullRetraction (Primitives.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `FullRetraction.σ_eq_id` | theorem | Primitives:271 | σ = id on X. Immediate from β_α. |
| `FullRetraction.iso` | theorem | Primitives:276 | Both composition directions are identity. |
| `GRM.toFullRetraction` | def | Primitives:284 | GRM with selfApp = id upgrades to FullRetraction. |

### Regime Predicates and Classification (Regime.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `FactorsThrough` | def | Regime:23 | selfApp factors through grade d: bounded inputs produce bounded outputs. |
| `SelfAppBounded` | def | Regime:27 | ∃ d, FactorsThrough M selfApp d. selfApp has some grade bound. |
| `separation` | theorem | Regime:39 | SelfAppUnbounded → ¬SelfAppBounded. |
| `classification_dn` | theorem | Regime:46 | Three-way classification is irrefutable (double negation). |
| `selfApp_nonincreasing_contradiction` | theorem | Regime:60 | Grade-non-increasing selfApp + SelfAppUnbounded = False. |
| `selfAppUnbounded_iff_not_SelfAppBounded` | theorem | Regime:69 | SelfAppUnbounded M ↔ ¬SelfAppBounded M. Classical. Forward: overflow contradicts bound. Reverse: by_contra/push_neg. |

### Concrete Models (Regime.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `trivialModel` | def | Regime:88 | Group C witness: carrier = Unit, selfApp = id. |
| `retractionModel` | def | Regime:93 | Group B witness: carrier = Nat, fold = ÷2, unfold = 2×. |
| `overflowGrade` | def | Regime:99 | Grade function for separation model. |
| `standardModel` | def | Regime:103 | Separation witness: carrier = Nat, fold = ÷2, unfold = 2×+1. |
| `group_C_inhabited` | theorem | Regime:113 | trivialModel has selfApp = id. |
| `retractionModel_selfApp_ne_id` | theorem | Regime:117 | retractionModel has selfApp ≠ id at x = 1. |
| `retractionModel_SelfAppBounded` | theorem | Regime:122 | retractionModel satisfies SelfAppBounded. |
| `group_B_inhabited` | theorem | Regime:126 | retractionModel: SelfAppBounded and selfApp ≠ id. |
| `standardModel_selfAppUnbounded` | theorem | Regime:131 | standardModel has SelfAppUnbounded. |
| `separation_inhabited` | theorem | Regime:142 | standardModel is the separation witness. |

---

## Tier 2: Carrier Architecture

The forced carrier decomposition. Every GRM splits into Fix(selfApp) and its complement.
The naming layer's existence is equivalent to selfApp being grade-non-increasing.
When it exists, it is unique (Subsingleton). The decomposition is the canonical splitting
of an idempotent endomorphism (SplitIdempotent); this splitting is unique up to unique
isomorphism (UniversalProperty); and the core obstruction (UnboundedGap) is invariant
under all admissible re-encodings (ReencodingInvariance).

**Axioms: none for canonicalize identities; Quot.sound for instSubsingleton and Subtype.ext lemmas;
propext + Quot.sound for inhabitation theorems; propext + Classical.choice + Quot.sound for
unbounded_gap_iff, finiteDrift_iff_not_unboundedGap, selfAppUnbounded_iff_not_SelfAppBounded.**

### Ungraded Core (CarrierArchitecture.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `ReflectiveCarrierData.canonicalize` | def | CarrierArchitecture:123 | incl ∘ norm. On a GRM, canonicalize = selfApp (rfl). |
| `ReflectiveCarrierData.canonicalize_idempotent` | theorem | CarrierArchitecture:128 | The canonicalizer is idempotent. |
| `ReflectiveCarrierData.canonicalize_incl` | theorem | CarrierArchitecture:135 | The canonicalizer is identity on included elements. |
| `ReflectiveCarrierData.incl_injective` | theorem | CarrierArchitecture:142 | incl is injective (norm is left inverse). |
| `ReflectiveCarrierData.canonical_iff_in_image` | theorem | CarrierArchitecture:151 | canonicalize a = a ↔ ∃ c, incl c = a. Fixed points of canonicalize are exactly the image of incl. |
| `RetractionModel.toReflectiveCarrierData` | def | CarrierArchitecture:165 | Every RetractionModel induces ReflectiveCarrierData. Pre-semantic. |
| `RetractionModel.reflectiveCarrierData_canonicalize` | theorem | CarrierArchitecture:177 | canonicalize = selfApp on RetractionModel. Definitional (rfl). |
| `GRM.toReflectiveCarrierData` | def | CarrierArchitecture:186 | Every GRM induces ReflectiveCarrierData via C := Fix(selfApp). |
| `GRM.reflectiveCarrierData_canonicalize` | theorem | CarrierArchitecture:200 | canonicalize = selfApp. Definitional (rfl). |

### Grade Extensions (CarrierArchitecture.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `FixedGradeDriftCarrier.toStrict` | def | CarrierArchitecture:100 | Zero-drift carrier → strict carrier. |
| `FixedGradeReflectiveCarrier.toDrift` | def | CarrierArchitecture:109 | Strict carrier → zero-drift carrier. |
| `FixedGradeReflectiveCarrier.grade_C_unique` | theorem | CarrierArchitecture:211 | grade_C is uniquely determined by grade_compat. |
| `FixedGradeDriftCarrier.grade_C_unique` | theorem | CarrierArchitecture:218 | Drifted version: grade_C forced regardless of drift. |
| `FixedGradeReflectiveCarrier.instSubsingleton` | instance | CarrierArchitecture:227 | The strict naming layer is unique (Subsingleton). |
| `FixedGradeDriftCarrier.instSubsingleton` | instance | CarrierArchitecture:236 | The drifted naming layer is unique at each drift level. |

### Inhabitation Theorems (CarrierArchitecture.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GRM.GradeCompatibleExtension` | abbrev | CarrierArchitecture:251 | The regime question for a specific GRM. |
| `GRM.grade_compatible_extension_iff` | theorem | CarrierArchitecture:266 | Inhabitation theorem. GradeCompatibleExtension exists iff selfApp is grade-non-increasing. |
| `GRM.mkGradeCompatibleExtension` | def | CarrierArchitecture:289 | Canonical extension when selfApp is grade-non-increasing. |
| `GRM.grade_compatible_extension_unique` | theorem | CarrierArchitecture:299 | grade_C is forced to be M.grade on the fixed-point subtype. |
| `GRM.DriftCompatibleExtension` | abbrev | CarrierArchitecture:305 | The drifted regime question. |
| `GRM.drift_extension_iff` | theorem | CarrierArchitecture:315 | Drifted inhabitation theorem. Drift-k extension exists iff selfApp increases grade by at most k. |

### UnboundedGap and Drift (CarrierArchitecture.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GRM.UnboundedGap` | def | CarrierArchitecture:342 | The additive gap from selfApp is unbounded. Strictly stronger than SelfAppUnbounded. |
| `GRM.FiniteDrift` | def | CarrierArchitecture:346 | Whether any finite drift is admissible. |
| `GRM.AdmitsDrift` | abbrev | CarrierArchitecture:350 | Whether M admits drift k. Abbreviation for Nonempty (DriftCompatibleExtension k). |
| `GRM.drift_extension_mono` | theorem | CarrierArchitecture:354 | Admissible drift set is upward-closed. |
| `GRM.unbounded_gap_iff_no_finite_drift` | theorem | CarrierArchitecture:364 | UnboundedGap iff no finite drift exists. Reverse direction classical. |
| `GRM.finiteDrift_iff_not_unboundedGap` | theorem | CarrierArchitecture:381 | FiniteDrift M ↔ ¬UnboundedGap M. Classical. Dual of unbounded_gap_iff_no_finite_drift. |
| `GRM.grade_compatible_iff_drift_zero` | theorem | CarrierArchitecture:394 | Strict extension iff drift-0 extension. |

### Bridge to Regime Predicates (CarrierArchitecture.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GRM.grade_compatible_extension_implies_SelfAppBounded` | theorem | CarrierArchitecture:408 | GradeCompatibleExtension → SelfAppBounded. |
| `GRM.no_grade_compatible_extension_of_unbounded` | theorem | CarrierArchitecture:414 | SelfAppUnbounded makes the strict naming layer uninhabitable. |
| `GRM.overflow_outside_canonical` | theorem | CarrierArchitecture:423 | grade(selfApp x) > grade x → selfApp x ≠ x. Grade overflow excludes fixed points. |
| `GRM.overflow_not_fixed` | theorem | CarrierArchitecture:432 | grade x ≤ d, grade(selfApp x) > d → selfApp x ≠ x. Threshold formulation. |
| `GRM.fixed_point_immune` | theorem | CarrierArchitecture:440 | selfApp x = x, grade x ≤ d → grade(selfApp x) ≤ d. Fixed points are immune to overflow. |
| `GRM.selfAppUnbounded_witnesses_outside_C` | theorem | CarrierArchitecture:447 | SelfAppUnbounded M → ∀ d, ∃ x with grade x ≤ d, grade(selfApp x) > d, selfApp x ≠ x. Overflow witnesses lie in A \ Fix(selfApp). |

### Split Idempotent (SplitIdempotent.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `ReflectiveCarrierData.toSplitIdempotent` | def | SplitIdempotent:59 | Every ReflectiveCarrierData gives a SplitIdempotent via e = canonicalize. |
| `SplitIdempotent.toReflectiveCarrierData` | def | SplitIdempotent:72 | Every SplitIdempotent gives a ReflectiveCarrierData via C = Fix(e), norm a = ⟨e a, idem a⟩. |
| `ReflectiveCarrierData.splitIdempotent_roundtrip` | theorem | SplitIdempotent:94 | Roundtrip R → SI → R preserves canonicalize exactly. |
| `SplitIdempotent.reflectiveCarrierData_roundtrip` | theorem | SplitIdempotent:107 | Roundtrip SI → R → SI preserves endomorphism exactly. |
| `GRM.splitIdempotent_is_selfApp` | theorem | SplitIdempotent:123 | GRM's induced SplitIdempotent has e = selfApp. Definitional (rfl). |
| `SplitIdempotent.FixedPoints` | def | SplitIdempotent:133 | The fixed-point subtype { a \| e a = a }. |
| `SplitIdempotent.fixedPoints_eq_C` | theorem | SplitIdempotent:138 | FixedPoints = toReflectiveCarrierData.C. Definitional (rfl). |
| `ReflectiveCarrierData.splitIdempotent_preserves_fixed` | theorem | SplitIdempotent:145 | Roundtrip preserves the fixed-point predicate iff. |
| `SplitIdempotent.fixed_point_section_retraction` | theorem | SplitIdempotent:155 | Fixed points are stable under e; e maps every element to a fixed point. |
| `SplitIdempotent.image_eq_fixed` | theorem | SplitIdempotent:167 | Im(e) = Fix(e): a ∈ Im(e) ↔ e a = a. |
| `GRM.splitIdempotent_roundtrip_canonicalize` | theorem | SplitIdempotent:181 | GRM → SI → R roundtrip preserves canonicalize (= selfApp). |

### Universal Property (UniversalProperty.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `SplitIdempotent.canonicalSplitting` | def | UniversalProperty:66 | The canonical fixed-point splitting is a CompatibleSplitting. |
| `CompatibleSplitting.toFixed` | def | UniversalProperty:85 | Forward comparison: C' → Fix(e). Sends c' to incl'(c'), which is a fixed point. |
| `CompatibleSplitting.fromFixed` | def | UniversalProperty:95 | Backward comparison: Fix(e) → C'. Sends ⟨a, ha⟩ to norm'(a). |
| `CompatibleSplitting.toFixed_fromFixed` | theorem | UniversalProperty:108 | toFixed ∘ fromFixed = id on Fix(e). |
| `CompatibleSplitting.fromFixed_toFixed` | theorem | UniversalProperty:120 | fromFixed ∘ toFixed = id on C'. |
| `CompatibleSplitting.toFixed_injective` | theorem | UniversalProperty:127 | The comparison toFixed is injective. |
| `CompatibleSplitting.toFixed_surjective` | theorem | UniversalProperty:134 | The comparison toFixed is surjective. |
| `CompatibleSplitting.fromFixed_injective` | theorem | UniversalProperty:140 | The comparison fromFixed is injective. |
| `CompatibleSplitting.fromFixed_surjective` | theorem | UniversalProperty:147 | The comparison fromFixed is surjective. |
| `CompatibleSplitting.toFixed_unique` | theorem | UniversalProperty:163 | toFixed is the unique map φ : C' → Fix(e) satisfying (φ c').val = incl'(c'). |
| `CompatibleSplitting.fromFixed_unique` | theorem | UniversalProperty:174 | fromFixed is the unique map ψ : Fix(e) → C' satisfying incl'(ψ fp) = fp.val. |
| `CompatibleSplitting.norm_intertwines` | theorem | UniversalProperty:203 | toFixed ∘ norm' = canonical norm. Normalization in any compatible splitting agrees with canonical normalization up to comparison. |
| `CompatibleSplitting.incl_intertwines` | theorem | UniversalProperty:218 | incl' ∘ fromFixed = Subtype.val. Inclusion maps intertwine with fromFixed. |
| `CompatibleSplitting.compare` | def | UniversalProperty:232 | Canonical bijection between any two compatible splittings via Fix(e). |
| `CompatibleSplitting.compare_inverse` | theorem | UniversalProperty:238 | compare is an isomorphism: compare CS₁ CS₂ ∘ compare CS₂ CS₁ = id. |
| `CompatibleSplitting.compare_preserves_incl` | theorem | UniversalProperty:249 | compare preserves embeddings into A: incl₂(compare c₁) = incl₁(c₁). |
| `GRMCompatibleSplitting.toCompatibleSplitting` | def | UniversalProperty:276 | GRMCompatibleSplitting is a CompatibleSplitting of the GRM's induced SplitIdempotent. |
| `GRM.canonicalGRMSplitting` | def | UniversalProperty:289 | The canonical ReflectiveCarrierData of a GRM is a GRMCompatibleSplitting. |
| `GRMCompatibleSplitting.universal_property` | theorem | UniversalProperty:303 | Universal property for GRMs: C' is in canonical bijection with Fix(selfApp). |
| `CompatibleSplitting.factorization` | theorem | UniversalProperty:323 | Factorization theorem. (1) Bijection: toFixed/fromFixed mutually inverse. (2) Inclusion compat: val ∘ toFixed = incl'. (3) Normalization compat: toFixed ∘ norm' = norm_canonical. (4) Uniqueness: toFixed is the only map with property (2). |

### Encoding Invariance (ReencodingInvariance.lean)

**Axioms: same profile as Tier 2 (propext + Classical.choice + Quot.sound at most); gap_distortion and drift_transport use omega only.**

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `BoundedGRMEquiv.g_compat` | theorem | ReencodingInvariance:71 | g commutes with selfApp. Derived from f_compat + gf + fg. |
| `BoundedGRMEquiv.f_lower` | theorem | ReencodingInvariance:83 | Grade lower bound for f: grade x ≤ grade(f x) + overhead. |
| `BoundedGRMEquiv.g_lower` | theorem | ReencodingInvariance:93 | Grade lower bound for g: grade x' ≤ grade(g x') + overhead. |
| `BoundedGRMEquiv.gap_distortion` | theorem | ReencodingInvariance:114 | Gap-distortion lemma. If gap at x in M exceeds k + 2c, then gap at f(x) in M' exceeds k. |
| `BoundedGRMEquiv.gap_distortion_g` | theorem | ReencodingInvariance:124 | Symmetric gap-distortion: transporting through g. |
| `BoundedGRMEquiv.drift_transport` | theorem | ReencodingInvariance:139 | Drift transport M → M': drift k in M gives drift k + 2c in M'. |
| `BoundedGRMEquiv.drift_transport_g` | theorem | ReencodingInvariance:153 | Drift transport M' → M: symmetric direction. |
| `BoundedGRMEquiv.drift_extension_transport` | theorem | ReencodingInvariance:168 | Drift-k extension of M gives drift-(k+2c) extension of M'. |
| `BoundedGRMEquiv.drift_extension_transport_g` | theorem | ReencodingInvariance:176 | Symmetric: drift-k extension of M' gives drift-(k+2c) extension of M. |
| `BoundedGRMEquiv.unboundedGap_transfer` | theorem | ReencodingInvariance:191 | UnboundedGap transfers M → M'. 2c deficit absorbed by choosing larger gap witness in M. |
| `BoundedGRMEquiv.unboundedGap_transfer_g` | theorem | ReencodingInvariance:199 | UnboundedGap transfers M' → M. Symmetric. |
| `BoundedGRMEquiv.unboundedGap_iff` | theorem | ReencodingInvariance:211 | Encoding-invariance of UnboundedGap. M.UnboundedGap ↔ M'.UnboundedGap. |
| `BoundedGRMEquiv.finite_drift_transfer` | theorem | ReencodingInvariance:222 | Finite drift existence transfers M → M'. |
| `BoundedGRMEquiv.finite_drift_transfer_g` | theorem | ReencodingInvariance:229 | Finite drift existence transfers M' → M. |
| `BoundedGRMEquiv.finite_drift_iff` | theorem | ReencodingInvariance:241 | Encoding-invariance of finite drift existence. FiniteDrift invariant across bounded equivalence. |
| `BoundedGRMEquiv.f_preserves_fixed` | theorem | ReencodingInvariance:252 | f maps fixed points of selfApp_M to fixed points of selfApp_M'. |
| `BoundedGRMEquiv.g_preserves_fixed` | theorem | ReencodingInvariance:259 | g maps fixed points of selfApp_M' to fixed points of selfApp_M. |
| `BoundedGRMEquiv.fFixed` | def | ReencodingInvariance:266 | f restricts to fixed-point subtypes. |
| `BoundedGRMEquiv.gFixed` | def | ReencodingInvariance:272 | g restricts to fixed-point subtypes. |
| `BoundedGRMEquiv.gFixed_fFixed` | theorem | ReencodingInvariance:278 | gFixed ∘ fFixed = id on fixed-point subtypes. |
| `BoundedGRMEquiv.fFixed_gFixed` | theorem | ReencodingInvariance:284 | fFixed ∘ gFixed = id on fixed-point subtypes. |
| `BoundedGRMEquiv.f_intertwines_canonicalize` | theorem | ReencodingInvariance:290 | f intertwines the canonicalizers of M and M'. |
| `BoundedGRMEquiv.refl` | def | ReencodingInvariance:300 | Identity equivalence: every GRM is boundedly equivalent to itself with overhead 0. |
| `BoundedGRMEquiv.symm` | def | ReencodingInvariance:311 | Symmetric equivalence: swap f and g, same overhead. |
| `BoundedGRMEquiv.trans` | def | ReencodingInvariance:324 | Composition: overheads add. M ≃ M' (c₁) and M' ≃ M'' (c₂) gives M ≃ M'' (c₁ + c₂). |
| `BoundedGRMEquiv.trans_overhead` | theorem | ReencodingInvariance:344 | (E₁.trans E₂).overhead = E₁.overhead + E₂.overhead. |
| `BoundedGRMEquiv.trans_drift_transport` | theorem | ReencodingInvariance:349 | Drift transport through a chain: drift k in M gives drift k + 2(c₁+c₂) in M''. |
| `BoundedGRMEquiv.trans_fFixed` | def | ReencodingInvariance:356 | Composed fixed-point map: f₂ ∘ f₁ on fixed-point subtypes. |
| `BoundedGRMEquiv.trans_fFixed_eq` | theorem | ReencodingInvariance:363 | Composed fixed-point map agrees with transitive equivalence's fFixed. |
| `BoundedGRMEquiv.unboundedGap_chain` | theorem | ReencodingInvariance:371 | UnboundedGap invariant across any finite chain: M.UnboundedGap ↔ M''.UnboundedGap. |
| `BoundedGRMEquiv.selfApp_eq_id_transfer` | theorem | ReencodingInvariance:382 | selfApp = id transfers through bounded equivalence. |
| `BoundedGRMEquiv.selfApp_ne_id_transfer` | theorem | ReencodingInvariance:397 | selfApp ≠ id transfers through bounded equivalence. |
| `BoundedGRMEquiv.regime_B_iff` | theorem | ReencodingInvariance:404 | Regime B is encoding-invariant. FiniteDrift ∧ selfApp ≠ id preserved across bounded equivalence. |

### Admissible Encoding (AdmissibleEncoding.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `AdmissibleEncoding.admitsDrift` | theorem | AdmissibleEncoding:44 | An AdmissibleEncoding admits drift at its overhead. |
| `SameSemantics.toBoundedGRMEquiv` | def | AdmissibleEncoding:68 | SameSemantics induces BoundedGRMEquiv. Bridge to encoding invariance. |

---

## Tier 3: Transport

T(M) -- transports on any GRM -- has selfApp = id. The meta-level is always frictionless.
FoldUnfoldSection is the weakest structural map between RetractionModels.

**Axioms: Quot.sound for transport_selfApp_eq_id; none for FoldUnfoldSection.map_selfApp,
transportRM_selfApp_eq_id.**

### Grade-Free Transport (Transport.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `Morphism.identity` | def | Transport:33 | The identity morphism: move = id. |
| `transportRM` | def | Transport:38 | Grade-free transport model. Morphisms on R form a RetractionModel with selfApp = id. |
| `transportRM_selfApp_eq_id` | theorem | Transport:51 | transportRM has selfApp = id for any R. Grade-free version. |
| `FoldUnfoldSection.map_selfApp` | theorem | Transport:74 | FoldUnfoldSection commutes with selfApp. |

### Graded Transport (Transport.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `Transport.identity` | def | Transport:92 | The identity transport: zero overhead. |
| `transportGRM` | def | Transport:100 | T(M): transports on M form a GRM. fold applies roundtrip inside the transport. |
| `transport_selfApp_eq_id` | theorem | Transport:117 | T(M) has selfApp = id for any M. The roundtrip fires inside the transport. |
| `Transport.toMorphism` | def | Transport:133 | Forget the grade bound: Transport → Morphism. |
| `transportGRM_fold_via_transportRM` | theorem | Transport:137 | transportGRM fold agrees with transportRM fold via toMorphism. Definitional (rfl). |

---

## Tier 4: Certify/Extract Asymmetry

Verification (fold direction) commutes with compatible projections. Extraction (selfApp direction)
may not. Two versions: unbounded (Separation) and bounded (Group B).

**Axioms: none for compatible_preserves_certify, trivialModel_no_asymmetry, selfApp_bounded_of_commuting_projection;
propext + Quot.sound for projection blocking theorems.**

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `Projection.preservesCertify` | def | CertifyExtract:50 | fold commutes with projection. Verification survives summarization. |
| `Projection.blocksExtract` | def | CertifyExtract:55 | selfApp does not commute with projection. Extraction fails through summarization. |
| `compatible_preserves_certify` | theorem | CertifyExtract:70 | Compatible projections preserve certify. |
| `projection_blocks_extract_of_unbounded` | theorem | CertifyExtract:86 | SelfAppUnbounded → any retraction projection blocks extract. |
| `projection_blocks_extract_of_witness` | theorem | CertifyExtract:108 | A single selfApp-overflow witness suffices to block extract. |
| `boundedCertifyExtractAsymmetry_of_witness` | def | CertifyExtract:140 | Construct bounded certify/extract asymmetry from fold-compatible retraction projection + overflow witness. |
| `certifyExtractAsymmetry_of_unbounded` | def | CertifyExtract:167 | Construct certify/extract asymmetry under SelfAppUnbounded. |
| `selfApp_bounded_of_commuting_projection` | theorem | CertifyExtract:186 | If selfApp commutes with a retraction projection, selfApp is grade-bounded at that target grade. |
| `trivialModel_no_asymmetry` | theorem | CertifyExtract:203 | trivialModel (Group C) admits no certify/extract asymmetry. selfApp = id always commutes. |
| `standardModel_has_asymmetry` | def | CertifyExtract:216 | standardModel (Separation) has certify/extract asymmetry for any fold-compatible retraction projection. |

---

## Determination Boundary

Tiers 0-4 are generic (any retraction, any GRM). Tiers 5+ instantiate to classical computation.

---

## Tier 5: Pre-semantic Classical

Carrier geometry only. No grade function enters. carrier = BinString, fold = drop headerLen,
unfold = prepend header. `fold_unfold_nonclosure` applies at this tier, before any semantics
is determined.

**Axioms: propext for List simp lemmas; propext + Classical.choice + Quot.sound for fold_unfold_nonclosure.**

### Binary String Carrier (BinString.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `BinString` | abbrev | BinString:22 | The classical carrier: `List Bool`. |
| `grade` | def | BinString:25 | Grade = string length (description length). |
| `grade_nil` | theorem | BinString:27 | grade([]) = 0. |
| `grade_cons` | theorem | BinString:29 | grade(b :: s) = grade(s) + 1. |
| `grade_append` | theorem | BinString:32 | grade(a ++ b) = grade(a) + grade(b). |
| `concreteHeader` | def | BinString:48 | A concrete header: [true], headerLen = 1. |
| `concreteHeader_positive` | theorem | BinString:53 | concreteHeader.headerLen > 0. By decide. |
| `tmFold` | def | BinString:62 | fold = drop the header prefix. |
| `tmUnfold` | def | BinString:66 | unfold = prepend the header. |
| `tmFold_tmUnfold` | theorem | BinString:71 | The retraction equation: fold(unfold(x)) = x. |
| `tmSelfApp` | def | BinString:76 | selfApp = unfold ∘ fold on BinString. |
| `tmSelfApp_grade_bounded` | theorem | BinString:80 | selfApp grade bounded: grade(selfApp(x)) ≤ grade(x) + headerLen. |

### Classical GRM (Instantiation.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `classicalRM` | def | Instantiation:23 | The classical carrier as a RetractionModel (pre-semantic, no grade). |
| `classicalGRM` | def | Instantiation:30 | The classical GRM: extends classicalRM with grade = length. |
| `classicalGRM_selfApp_eq` | theorem | Instantiation:35 | selfApp on classicalGRM = tmSelfApp. Definitional (rfl). |
| `classicalGRM_fold` | @[simp] theorem | Instantiation:41 | classicalGRM.fold = tmFold. simp lemma. |
| `classicalGRM_unfold` | @[simp] theorem | Instantiation:45 | classicalGRM.unfold = tmUnfold. simp lemma. |
| `classicalAdmissibleEncoding` | def | Instantiation:52 | Classical computation model as AdmissibleEncoding. overhead = headerLen. |

### Structural Nonclosure (Nonclosure.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `fold_unfold_nonclosure` | theorem | Nonclosure:27 | Structural nonclosure. No FoldUnfoldSection from T(classicalRM) to classicalRM when headerLen > 0. Pre-semantic (no grade). Contradiction by length arithmetic. |

---

## Tier 6: Post-semantic Classical

Grade = length. Regime collapses to B. The quantitative picture fills in.
`classicalGRM_factorsThrough` (drift), `construction_super_poly` (counting gap), two-level naming gap, bounded certify/extract asymmetry.

**Axioms: propext + Quot.sound for regime classification and drift;
propext + Classical.choice + Quot.sound for counting engine, structural conjunction, two-level gap.**

### Regime Classification (RegimeClassification.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `classicalGRM_factorsThrough` | theorem | RegimeClassification:21 | selfApp factors through headerLen. Self-reference costs headerLen bits. |
| `classicalGRM_SelfAppBounded` | theorem | RegimeClassification:29 | classicalGRM satisfies SelfAppBounded. |
| `classicalGRM_not_selfAppUnbounded` | theorem | RegimeClassification:33 | classicalGRM does not have SelfAppUnbounded. `classicalGRM_factorsThrough` contradicts overflow at headerLen. |

### Counting Engine (CountingEngine.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `N_Val` | def | CountingEngine:23 | Number of carrier elements at grade g: 2^(g+1). |
| `N_End` | def | CountingEngine:26 | Number of endomorphisms at grade g: N_Val(g)^N_Val(g). |
| `PolyBound.eval` | def | CountingEngine:37 | p(n) = n^degree + constant. |
| `PolyBoundedConstruction` | def | CountingEngine:41 | N_End(g) ≤ N_Val(g + p(g)) for all g. |
| `growth_gap_survives_poly` | theorem | CountingEngine:113 | For any polynomial p, ∃ g with N_End(g) > N_Val(g + p(g)). |
| `construction_super_poly` | theorem | CountingEngine:128 | Super-polynomial counting gap. For any polynomial p, N_End eventually exceeds N_Val(g + p(g)). |

### Openness (Openness.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `zero_header_no_obstruction` | theorem | Openness:24 | At headerLen = 0, selfApp = id. The obstruction vanishes. Group C. |

### Two-Level Naming Gap (CarrierCounting.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `classicalGRM_admits_drift` | theorem | CarrierCounting:51 | classicalGRM admits a drifted naming layer at drift = headerLen. |
| `classicalGRM_no_strict_extension` | theorem | CarrierCounting:59 | The strict naming layer (drift = 0) does not exist when headerLen > 0. Witness: selfApp([]) = header. |
| `classicalGRM_minimum_drift` | theorem | CarrierCounting:79 | classicalGRM does not admit drift k for k < headerLen. The drift boundary is exact. |
| `classicalGRM_finiteDrift` | theorem | CarrierCounting:90 | classicalGRM has FiniteDrift at headerLen. |
| `transportGRM_admits_strict_extension` | theorem | CarrierCounting:102 | T(M) always admits the strict naming layer. The meta-level is always frictionless. |
| `transportGRM_fullRetraction` | def | CarrierCounting:109 | T(M) upgrades to FullRetraction. The question is closed at the transport level. |
| `classicalGRM_zeroCompatibleProjection` | def | CarrierCounting:121 | The zero projection on classicalGRM. Fold-compatible. |
| `classicalGRM_bounded_certify_extract` | def | CarrierCounting:134 | Bounded certify/extract asymmetry on classicalGRM. Verification: zero cost. Search: headerLen cost. |
| `classicalGRM_drift_exact` | theorem | CarrierCounting:151 | The drift bound is tight: selfApp([]) has grade exactly headerLen. The cost is achieved. |
| `classicalGRM_two_level_naming_gap` | theorem | CarrierCounting:187 | Two-level naming gap. (1) Element naming succeeds at drift = headerLen. (2) Strict element naming fails. (3) Function naming fails at every polynomial. |

---

## Tier 7: Complexity on the Characterized Carrier

Language = Set BinString = Set classicalGRM.carrier (rfl). P and NP are defined on the same
carrier as Tiers 0-6.

**Axioms: propext + Classical.choice + Quot.sound (standard Lean/Mathlib).**

### Step-Bounded Computation (StepBounded.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `StepBoundedTM.run_deterministic` | theorem | StepBounded:39 | If a TM halts at two step counts, same output. |
| `bitsToNat` | def | StepBounded:61 | Sentinel-based encoding: BinString → Nat. Bijective base-2. |
| `natToBits` | def | StepBounded:69 | Decode: Nat → BinString. Total. Not inverse of bitsToNat. |
| `concreteRun` | def | StepBounded:85 | Run a program on input via Goedel-numbered partial recursive codes (Mathlib evaln). |
| `concreteRun_zero` | theorem | StepBounded:90 | Zero steps never produce output. |
| `concreteRun_mono` | theorem | StepBounded:93 | Halting is permanent (monotonicity). |
| `classical_tm` | def | StepBounded:103 | The classical computation model on the carrier. |
| `pair` | def | StepBounded:114 | Pair two carrier elements using unary length prefix. Self-delimiting. |
| `grade_pair` | theorem | StepBounded:117 | grade(pair(a, b)) = |a| + 1 + |a| + |b|. |
| `countLeadingFalse` | def | StepBounded:127 | Count leading false bits. |
| `dropPrefix` | def | StepBounded:133 | Drop leading false bits and separator. |
| `extractFirst` | def | StepBounded:139 | Extract first component of a paired string. |
| `extractFirst_pair` | theorem | StepBounded:154 | extractFirst(pair(x, w)) = x. Roundtrip. |
| `mkProjTM` | def | StepBounded:163 | Projection TM: extracts first component, runs M on it. |
| `tm_pair_proj_exists` | theorem | StepBounded:177 | Pair projection: for any M and program p, there exist M', p', c such that M.run p x t = some v implies M'.run p' (pair x w) (t + c) = some v. |

### Complexity Classes (Language.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `Language` | def | Language:30 | A language is Set BinString -- a decision problem on classicalGRM.carrier. |
| `Language.compl` | def | Language:33 | Complement of a language. |
| `DecidableInTime` | def | Language:42 | A TM M with program p decides language L within time bound f. |
| `DecidableInTimeExist` | def | Language:49 | There exist a TM and program deciding L within time f. |
| `DTIME` | def | Language:57 | DTIME(f): languages decidable in deterministic time f. |
| `InP` | def | Language:65 | L is in P: decidable in polynomial time. |
| `P` | def | Language:69 | The complexity class P. |
| `NPVerifier` | def | Language:77 | An NP verifier: given pair(x, w), accepts iff x in L and w is valid certificate. |
| `InNP` | def | Language:89 | L is in NP: polynomial-time verifier with polynomial certificate bound. |
| `NP` | def | Language:95 | The complexity class NP. |
| `P_always_sub_NP` | theorem | Language:104 | P ⊆ NP. Standard inclusion via pair projection with empty certificate. |

### Carrier Connection (CarrierConnection.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `language_is_carrier_set` | theorem | CarrierConnection:35 | Language = Set classicalGRM.carrier. Definitional (rfl). |
| `classical_tm_on_carrier` | theorem | CarrierConnection:43 | The computation model operates on carrier elements. Definitional (rfl). |
| `selfApp_eq_tmSelfApp` | theorem | CarrierConnection:53 | selfApp on carrier = tmSelfApp. Definitional (rfl). |
| `selfApp_starts_with_header` | theorem | CarrierConnection:58 | Every element in Im(selfApp) starts with the header. |
| `selfApp_fixed_iff_header_prefix` | theorem | CarrierConnection:64 | selfApp(x) = x iff x starts with header. Characterizes the substrate. |
| `short_elements_not_fixed` | theorem | CarrierConnection:85 | Carrier elements shorter than headerLen are not fixed by selfApp. |
| `substrate_full_iso` | theorem | CarrierConnection:100 | On Fix(selfApp), both compositions are identity. The substrate carries the full isomorphism. |
| `carrier_regime_B` | theorem | CarrierConnection:112 | classicalGRM is in regime B: SelfAppBounded holds. |
| `carrier_not_regime_C` | theorem | CarrierConnection:116 | The carrier is not in regime C when headerLen > 0. |
| `classical_carrier_structure` | theorem | CarrierConnection:123 | classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly as a single conjunction. For any naming convention with positive header length. |
| `classical_nonclosure` | theorem | CarrierConnection:137 | classical_carrier_structure instantiated at concreteHeader. Fully instantiated, no hypotheses. |
| `complexity_on_classical_carrier` | theorem | CarrierConnection:154 | Summary conjunction: Language = Set carrier (rfl), P ⊆ NP, regime B, classical_carrier_structure. |
| `verification_inputs_not_fixed` | theorem | CarrierConnection:183 | Verification inputs pair(x, w) with \|x\| ≥ 1 are displaced by selfApp. |
| `short_programs_displaced` | theorem | CarrierConnection:198 | Programs with grade < headerLen are displaced regardless of what they compute. |
| `selfApp_two_to_one` | theorem | CarrierConnection:208 | selfApp(b :: rest) = true :: rest. The 2-to-1 collapse in one rfl. |
| `selfApp_accept_fixed` | theorem | CarrierConnection:212 | The acceptance token [true] is on the substrate at concreteHeader. rfl. |
| `selfApp_reject_displaced` | theorem | CarrierConnection:217 | The rejection token [false] is displaced to the acceptance token. rfl. |
| `selfApp_empty_displaced` | theorem | CarrierConnection:221 | The empty string is displaced to the acceptance token. rfl. |
| `selfApp_grade_eq_above` | theorem | CarrierConnection:226 | selfApp preserves grade for carrier elements at or above headerLen. |
| `selfApp_grade_increases_empty` | theorem | CarrierConnection:235 | selfApp increases grade on the empty string: 0 to 1. rfl. |

---

## Tier 8: Answer Space and Openness (Cascade.lean)

The classical pairing is determined. The framework is open. Group C is inhabited.
The regime depends on a single parameter: headerLen.

**Axioms: inherits from lower tiers. Up to propext + Classical.choice + Quot.sound.**

### New Theorems (not re-exports)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `any_grm_substrate` | theorem | Cascade:64 | Any GRM carries the full substrate structure: idempotence, full iso on Im(selfApp), zero grade gap, universal witness search. |
| `regime_determines_answer` | theorem | Cascade:182 | If selfApp = id, the carrier is fully isomorphic and the strict naming layer exists. |
| `no_strict_implies_cost` | theorem | Cascade:192 | Contrapositive: no strict naming layer → selfApp ≠ id. Irreducible naming cost. |
| `no_asymmetry_of_selfApp_eq_id` | theorem | Cascade:171 | Generic Group C no-asymmetry: selfApp = id on any model implies no certify/extract asymmetry. |
| `presemantic_not_group_C` | theorem | Cascade:276 | The classical carrier is not Group C when headerLen > 0. Pre-semantic: carrier geometry only. |
| `classical_regime_by_header` | theorem | Cascade:440 | The classical regime is fully determined by headerLen. headerLen = 0: Group C. headerLen > 0: classical_carrier_structure. |
| `classification_irrefutable` | theorem | Cascade:460 | The framework's three regimes span the full answer space. Every GRM occupies exactly one position. |

### Re-exports and Summaries

The Cascade file re-exports theorems from all lower tiers in a structured hierarchy, plus
`example` declarations demonstrating key results. All re-exports verified at source.

| Section | Tiers | Key re-exports |
|---------|-------|----------------|
| `UniversalFramework` | 0-4 | `regime_conservativity`, `architecture_forced`, `naming_layer_iff`, `unbounded_gap_iff`, `transport_always_group_C` |
| `PreSemanticClassical` | 5 | `presemantic_nonclosure`, `substrate_bridge`, `substrate_starts_with_header`, `short_displaced` |
| `PostSemanticClassical` | 6 | `selfApp_factors_through`, `regime_B`, `not_regime_C`, `super_poly_gap`, `two_level_gap`, `minimum_drift`, `drift_achieved`, `classical_asymmetry` |
| `ComplexityOnCarrier` | 7 | `language_identity`, `computation_identity`, `selfApp_on_carrier`, `p_sub_np`, `complexity_on_classical_carrier` |
| `AnswerSpace` | 8 | `group_C_exists`, `classification_irrefutable` |

#### Oracle Independence (Cascade.lean)

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `oracleAugmentedRM` | def | Cascade:498 | Oracle does not change the RetractionModel structure. Returns R unchanged. |
| `fold_unfold_nonclosure_oracle_independent` | theorem | Cascade:502 | fold_unfold_nonclosure holds regardless of oracle access. The RM is identical. |

### Parallel Structure (Parallel.lean)

#### LangComp and PNP Core

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `LangComp` | structure | Parallel:36 | A language × computation direction on a carrier. fold/unfold with retract, plus a language. |
| `LangComp.selfApp` | def | Parallel:43 | The section: unfold ∘ fold. |
| `LangComp.selfApp_idem` | theorem | Parallel:47 | The section is idempotent. |
| `PNP` | structure | Parallel:60 | The carrier expanded with two language × computation pairings. |
| `PNP.p_selfApp` | def | Parallel:70 | P section: p.unfold ∘ p.fold. |
| `PNP.np_selfApp` | def | Parallel:73 | NP section: np.unfold ∘ np.fold. |

#### Cross-Pairing Compositions

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `PNP.p_eval_np` | def | Parallel:80 | P evaluates NP's abstraction: p.fold ∘ np.unfold. |
| `PNP.np_eval_p` | def | Parallel:83 | NP evaluates P's abstraction: np.fold ∘ p.unfold. |
| `PNP.p_abs_np` | def | Parallel:86 | P abstracts NP's evaluation: p.unfold ∘ np.fold. |
| `PNP.np_abs_p` | def | Parallel:89 | NP abstracts P's evaluation: np.unfold ∘ p.fold. |
| `PNP.crossRetractP` | def | Parallel:96 | Cross retract: P reads NP's encoding. |
| `PNP.crossRetractNP` | def | Parallel:99 | Cross retract: NP reads P's encoding. |
| `PNP.cross_section_idem_of_retract` | theorem | Parallel:102 | Cross retract → cross section idempotent (P direction). |
| `PNP.cross_section_idem_of_retract'` | theorem | Parallel:109 | Cross retract → cross section idempotent (NP direction). |

#### GRM to PNP, Spectrum, and Structural Bridge

| Declaration | Kind | File:Line | Description |
|-------------|------|-----------|-------------|
| `GRM.toPNP` | def | Parallel:121 | Any GRM → PNP with shared fold/unfold. |
| `GRM.toPNP_selfApp` | theorem | Parallel:127 | Shared fold/unfold: both selfApps are M.selfApp. |
| `GRM.toPNP_cross` | theorem | Parallel:133 | Cross-pairing identity. Cross retracts = id (roundtrip), cross abstractions = selfApp (rfl). |
| `GRM.Spectrum` | structure | Parallel:145 | The four iffs -- structural spectrum of any GRM. |
| `GRM.spectrum` | def | Parallel:156 | Every GRM carries its spectrum (the four iffs). |
| `selfApp_id_gives_section` | def | Parallel:175 | selfApp = id → FoldUnfoldSection exists. Converse of fold_unfold_nonclosure. |
| `fin_selfApp_id` | theorem | Parallel:193 | Finite carriers: selfApp = id automatic. Wrapper for GRM.fin_selfApp_eq_id. |
| `structural_bridge` | theorem | Parallel:220 | Structural bridge theorem. Identity (rfl chain), structure (cross-pairing), constraint (proved theorems) bundled. |
| `displacement_witnesses` | theorem | Parallel:253 | Displacement witnesses at concreteHeader: accept/reject conflation, 2-to-1 collapse, verification inputs displaced. |

### Axiom Audit (Cascade.lean lines 514-532)

The Cascade file runs `#print axioms` on representative theorems from each layer.
Axiom profiles verified via `lake env lean` with `#print axioms` on a fresh build:

| Theorem | Layer | Axioms |
|---------|-------|--------|
| `Retraction.σ_idempotent` | Tier 0 | none |
| `GRM.selfApp_idempotent` | Tier 1 | none |
| `separation` | Tier 1 | none |
| `classification_dn` | Tier 1 | propext, Classical.choice, Quot.sound |
| `group_C_inhabited` | Tier 1 | none |
| `standardModel_selfAppUnbounded` | Tier 1 | propext, Quot.sound |
| `GRM.grade_compatible_extension_iff` | Tier 2 | propext, Quot.sound |
| `GRM.unbounded_gap_iff_no_finite_drift` | Tier 2 | propext, Classical.choice, Quot.sound |
| `FixedGradeReflectiveCarrier.instSubsingleton` | Tier 2 | Quot.sound |
| `transport_selfApp_eq_id` | Tier 3 | Quot.sound |
| `FoldUnfoldSection.map_selfApp` | Tier 3 | none |
| `trivialModel_no_asymmetry` | Tier 4 | none |
| `projection_blocks_extract_of_unbounded` | Tier 4 | propext, Quot.sound |
| `tmFold_tmUnfold` | Tier 5 | propext |
| `fold_unfold_nonclosure` | Tier 5 | propext, Classical.choice, Quot.sound |
| `classicalGRM_factorsThrough` | Tier 6 | propext, Quot.sound |
| `construction_super_poly` | Tier 6 | propext, Classical.choice, Quot.sound |
| `classical_nonclosure` | Tier 6 | propext, Classical.choice, Quot.sound |
| `classicalGRM_two_level_naming_gap` | Tier 6 | propext, Classical.choice, Quot.sound |
| `classical_tm` | Tier 7 | propext, Classical.choice, Quot.sound |
| `P_always_sub_NP` | Tier 7 | propext, Classical.choice, Quot.sound |
| `complexity_on_classical_carrier` | Tier 7 | propext, Classical.choice, Quot.sound |
| `structural_bridge` | Tier 7 | propext, Classical.choice, Quot.sound |
| `displacement_witnesses` | Tier 7 | propext |

**Pattern:** Core algebraic identities (idempotence, absorption, witness search, separation)
need zero axioms. Concrete model proofs and grade arithmetic introduce propext + Quot.sound.
Classical reasoning (by_cases in classification_dn, Finite.surjective_of_injective in
fin_σ_eq_id, by_contra in unbounded_gap_iff) introduces Classical.choice. All axioms are
standard Lean 4 / Mathlib foundations. Zero custom axioms.

---

---

## Primary Results

### classical_nonclosure

- **File:** CarrierConnection.lean
- **Type:** conjunction of classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly, fully instantiated at `concreteHeader`, no hypotheses
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** for a concrete header with headerLen = 1: (1) selfApp factors through headerLen, (2) no FoldUnfoldSection from T(classicalRM) to classicalRM, (3) no polynomial covers the resource gap. No parameters, no hypotheses.

### classical_carrier_structure

- **File:** CarrierConnection.lean
- **Type:** `(hne : h.headerLen > 0) → FactorsThrough ∧ (∀ φ : FoldUnfoldSection ..., False) ∧ (∀ p, ¬PolyBoundedConstruction ...)`
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** for any naming convention with positive header length, classicalGRM_factorsThrough ∧ fold_unfold_nonclosure ∧ construction_super_poly hold as a conjunction. Parameterized over all headers.

### fold_unfold_nonclosure

- **File:** Nonclosure.lean:27
- **Type:** `(hne : h.headerLen > 0) → (φ : FoldUnfoldSection T(classicalRM) classicalRM) → False`
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** no FoldUnfoldSection from T(classicalRM) to classicalRM when headerLen > 0. Pre-semantic (RetractionModel level, no grade). FoldUnfoldSection requires only fold/unfold commutation -- no grade condition. The contradiction is purely geometric: fold shortens (List.drop), unfold lengthens (List.append). omega.

### classicalGRM_two_level_naming_gap

- **File:** CarrierCounting.lean:187
- **Type:** conjunction of three level results
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** the classical carrier exhibits a two-level naming gap: (1) element naming succeeds at drift = headerLen, (2) strict element naming fails, (3) function naming fails at every polynomial.

### complexity_on_classical_carrier

- **File:** CarrierConnection.lean:154
- **Type:** conjunction: Language = Set carrier ∧ P ⊆ NP ∧ regime B ∧ classical_carrier_structure
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** Language = Set classicalGRM.carrier is definitional (rfl). P ⊆ NP unconditional. The carrier is in regime B (SelfAppBounded, not Group C). classical_carrier_structure holds. The structural obstructions and the complexity-theoretic objects share the same types by definition.

### P_always_sub_NP

- **File:** Language.lean:104
- **Type:** `P ⊆ NP`
- **Axioms:** propext, Classical.choice, Quot.sound
- **Says:** P ⊆ NP. Given L in P with decider (M, prog) in polynomial time, build an NP verifier using pair projection with empty certificate.

---

## What Is Proved

Every theorem in this project is unconditional. There are no open hypotheses carried as
parameters (beyond the structural parameter `h : SelfAppHeader` which is instantiated at
`concreteHeader` in every final result). The complete list:

1. **The retraction equation forces idempotent selfApp.** One equation, one rewrite. (Tier 0)

2. **On finite carriers, selfApp = id.** Nontrivial regimes require infinite carriers. (Tier 0)

3. **Three regime positions are all inhabited.** The retraction axiom does not choose a regime. (Tier 1)

4. **SelfAppUnbounded contradicts SelfAppBounded.** The separation theorem. (Tier 1)

5. **The carrier architecture is forced.** Every GRM decomposes into Fix(selfApp) and its complement. canonicalize = selfApp (rfl). (Tier 2)

6. **Naming layer inhabitation is the regime question.** GradeCompatibleExtension exists iff selfApp is grade-non-increasing. The extension, when it exists, is unique (Subsingleton). (Tier 2)

7. **T(M) has selfApp = id for any M.** The meta-level is always frictionless. (Tier 3)

8. **SelfAppUnbounded → any retraction projection blocks extract.** Verification passes through summarization; extraction does not. (Tier 4)

9. **Group C admits no certify/extract asymmetry.** selfApp = id always commutes. (Tier 4)

10. **The retraction equation holds on BinString.** fold(unfold(x)) = x for drop/prepend. (Tier 5)

11. **Structural nonclosure: no FoldUnfoldSection from T(classicalRM) to classicalRM.** Pre-semantic (RetractionModel level). No grade. fold shortens, unfold lengthens, headerLen > 0 → contradiction. (Tier 5)

12. **selfApp factors through headerLen.** Self-reference costs at most headerLen bits. (Tier 6)

13. **classicalGRM is in regime B.** SelfAppBounded holds. SelfAppUnbounded does not hold. (Tier 6)

14. **N_End super-polynomially exceeds N_Val.** No polynomial covers the resource gap. (Tier 6)

15. **classical_nonclosure: conjunction instantiated at concreteHeader.** No parameters. No hypotheses. (Tier 6)

16. **headerLen = 0 → selfApp = id.** The obstruction vanishes. The framework is open. (Tier 6/8)

17. **The two-level naming gap.** Element naming succeeds at drift = headerLen. Strict naming fails. Function naming fails at every polynomial. Minimum drift = headerLen exactly. (Tier 6)

18. **Bounded certify/extract asymmetry on classicalGRM.** Verification: zero cost. Search: headerLen cost. The cost is achieved (drift exact). (Tier 6)

19. **P ⊆ NP.** Standard complexity-theoretic result via pair projection. (Tier 7)

20. **Language = Set classicalGRM.carrier.** Definitional (rfl). Programs, inputs, and certificates are carrier elements. (Tier 7)

21. **Programs, inputs, certificates are all carrier elements.** selfApp acts on all of them. (Tier 7)

22. **classical_carrier_structure holds on the carrier that P and NP operate on.** Unconditional. (Tier 7)

23. **The classical regime is fully determined by headerLen.** headerLen = 0: Group C. headerLen > 0: classical_carrier_structure. (Tier 8)

24. **Group C inhabited.** `trivialModel` has selfApp = id. The framework is open. (Tier 8)

---

## What the Aggregate Result Establishes

`Language = Set classicalGRM.carrier` is `rfl` -- a definitional type identity.
Decision problems, programs, inputs, and certificates are all carrier elements.
selfApp acts on all of them.

classicalGRM_factorsThrough (finite drift at headerLen), fold_unfold_nonclosure (no
structural section from T(M) to M), and construction_super_poly (super-polynomial
counting gap) are unconditional facts about this carrier, proved with zero custom axioms.

The framework is conservative: Group C is inhabited (`trivialModel`), the obstruction
vanishes at headerLen = 0 (`zero_header_no_obstruction`), and the regime depends on
a single geometric parameter.

---

## Scope

- **No `sorry` statements.** Zero sorry in the entire codebase (verified by grep).

- **No custom axioms.** Zero. The project uses only the standard Lean 4 kernel axioms
  (propext, Classical.choice, Quot.sound) — the same axioms Mathlib uses. Core algebraic
  identities require zero axioms. No project-specific axioms are introduced.

- **No hidden parameters.** Every hypothesis is explicit. The structural parameter
  `h : SelfAppHeader` is instantiated at `concreteHeader` in every final result
  (`classical_nonclosure`).

- **No Turing machine axiomatization.** The computation model is built on Mathlib's
  `Nat.Partrec.Code.evaln` -- a concrete, computable evaluator for partial recursive
  functions. Programs are binary strings. The encoding is explicit (bitsToNat/natToBits).

- **No claim about non-classical geometries.** classicalGRM_factorsThrough, fold_unfold_nonclosure,
  and construction_super_poly are specific to the classical geometry (drop/prepend with positive headerLen). Group C is inhabited
  (trivialModel). Other fold/unfold geometries are not constrained by this result.
  The framework measures which regime a given geometry occupies.
