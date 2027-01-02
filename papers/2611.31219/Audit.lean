module

import SmallCoverColoring.Truncations
import SmallCoverColoring.Resolutions
import SmallCoverColoring.MainTheorem
import SmallCoverColoring.PairwiseIntersecting
import SmallCoverColoring.FiniteFields
import SmallCoverColoring.IntegralCase
import SmallCoverColoring.OrientedCase

/-! # Statements and axioms for the chromatic numbers of small covers

The statement of every formalized result of arXiv:2611.31219 with a guard on its axioms, and the
definitions of the package. The definitions of the library in these statements are pinned in
`lib/Audit/FacetResolutions.lean`. -/

/--
info: def SmallCoverColoring.circuitFace.{u_1} : {E : Type u_1} → Set E → Finset (Set E) → Set E
    :=
fun {E} P C => P ∩ ⋂₀ ↑C
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.circuitFace

/--
info: 'SmallCoverColoring.circuitFace' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.circuitFace

/--
info: def SmallCoverColoring.IsQuotientLabelling.{u_1, u_4, u_5} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] →
      (k : Type u_4) →
        {U : Type u_5} →
          [inst : Field k] →
            [inst_1 : AddCommGroup U] →
              [inst_2 : Module k U] →
                Set E →
                  (ν : Set E → U) →
                    (C : Finset (Set E)) → (u : U) → (Set E → U ⧸ Submodule.span k (ν '' ↑C) ⊔ k
    ∙ u) → Prop :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] k {U} [Field k] [AddCommGroup U] [Module k U] P
    ν C u ν_H =>
  ∀ (F : Set E),
    Convex.IsFacet P F →
      F ∉ C →
        (SmallCoverColoring.circuitFace P C ∩ F).Nonempty →
          ν_H (SmallCoverColoring.circuitFace P C ∩ F) = Submodule.Quotient.mk (ν F)
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.IsQuotientLabelling

/--
info: 'SmallCoverColoring.IsQuotientLabelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.IsQuotientLabelling

/--
info: SmallCoverColoring.lemma_2.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
  {P L : Set E} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (hcut : TopComb.Polytopes.IsFaceCut P L f c) (hL : Convex.affineDim L + 2 ≤ Convex.affineDim P)
    {F_a F_b : Set E}
  (ha : Convex.IsFacet P F_a) (hb : Convex.IsFacet P F_b) (hab : F_a ≠ F_b) (hne : (F_a ∩
    F_b).Nonempty) :
  F_a ∩ F_b ∩ TopComb.Polytopes.upperPart P f c = ∅ ↔ L = F_a ∩ F_b
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_2

/--
info: 'SmallCoverColoring.lemma_2' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_2

/--
info: SmallCoverColoring.lemma_2_codim_three.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {P Q : Set E} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (h : Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) P Q) {F_a F_b : Set E}
  (ha : Convex.IsFacet P F_a) (hb : Convex.IsFacet P F_b) (hne : (F_a ∩ F_b).Nonempty) : (F_a ∩
    F_b ∩ Q).Nonempty
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_2_codim_three

/--
info: 'SmallCoverColoring.lemma_2_codim_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_2_codim_three

/--
info: SmallCoverColoring.lemma_3.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    [DecidableEq (Set E)]
  {P P' L : Set E} {ν ν' : Set E → U} {μ : U} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (h : TopComb.QuasitoricManifolds.IsAdmissibleTruncation k P ν L μ P' ν') {C' : Finset (Set E)}
  (hC' : TopComb.QuasitoricManifolds.IsCircuitFace k P' ν' C') :
  ∃ C, TopComb.QuasitoricManifolds.IsCircuitFace k P ν C ∧ C' = Finset.image (fun x => x ∩ P') C
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_3

/--
info: 'SmallCoverColoring.lemma_3' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_3

/--
info: SmallCoverColoring.lemma_3_persistence.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup
    E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    {P L : Set E}
  {ν ν' : Set E → U} {f : E →ₗ[ℝ] ℝ} {c : ℝ} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (hcut : TopComb.Polytopes.IsFaceCut P L f c)
  (hν : ∀ (F : Set E), Convex.IsFacet P F → F ≠ L → ν' (F ∩ TopComb.Polytopes.upperPart P f c) =
    ν F)
  (hμ : TopComb.QuasitoricManifolds.IsAdmissibleLabel k P ν L (ν' {x | x ∈ P ∧ f x = c})) {q :
    Set E × (Set E → U)}
  (hq : Relation.ReflTransGen (TopComb.QuasitoricManifolds.AdmissibleStep k)
    (TopComb.Polytopes.upperPart P f c, ν') q)
  {C : Finset (Set E)} (hC : TopComb.QuasitoricManifolds.IsCircuitFace k q.1 q.2 C) : {x | x ∈ P
    ∧ f x = c} ∩ q.1 ∉ C
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_3_persistence

/--
info: 'SmallCoverColoring.lemma_3_persistence' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_3_persistence

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.exists_isQuotientLabelling.{u_1, u_2, u_3} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    {P : Set E}
  {ν : Set E → U} {C : Finset (Set E)} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (hC : TopComb.QuasitoricManifolds.IsCircuitFace k P ν C) (u : U) :
  ∃ (ν_H : Set E → U ⧸ Submodule.span k (ν '' ↑C) ⊔ k ∙ u),
    SmallCoverColoring.IsQuotientLabelling k P ν C u ν_H
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.exists_isQuotientLabelling

/--
info: 'SmallCoverColoring.exists_isQuotientLabelling' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.exists_isQuotientLabelling

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.lemma_4_i.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    {P : Set E}
  {ν : Set E → U} {C : Finset (Set E)} [DecidableEq (Set E)] (hP : Convex.IsPolytope P)
  (hC : TopComb.QuasitoricManifolds.IsCircuitFace k P ν C) :
  Set.extremePoints ℝ (SmallCoverColoring.circuitFace P C) =
      Set.extremePoints ℝ P ∩ SmallCoverColoring.circuitFace P C ∧
    ∀ (L : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) (ν' : Set E → U),
      Convex.IsFace (SmallCoverColoring.circuitFace P C) L →
        L ≠ SmallCoverColoring.circuitFace P C →
          TopComb.Polytopes.IsFaceCut P L f c →
            (∀ (F : Set E), Convex.IsFacet P F → F ≠ L → ν' (F ∩ TopComb.Polytopes.upperPart P f
    c) = ν F) →
              TopComb.Polytopes.IsFaceCut (SmallCoverColoring.circuitFace P C) L f c ∧
                SmallCoverColoring.circuitFace P C ∩ TopComb.Polytopes.upperPart P f c =
                    TopComb.Polytopes.upperPart (SmallCoverColoring.circuitFace P C) f c ∧
                  TopComb.QuasitoricManifolds.IsCircuitFace k (TopComb.Polytopes.upperPart P f c)
    ν'
                    (Finset.image (fun (x : Set E) => x ∩ TopComb.Polytopes.upperPart P f c) C)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_4_i

/--
info: 'SmallCoverColoring.lemma_4_i' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_4_i

/--
info: SmallCoverColoring.lemma_4_ii.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    {P : Set E}
  {ν : Set E → U} {C : Finset (Set E)} {u : U} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (hC : TopComb.QuasitoricManifolds.IsCircuitFace k P ν C) {ν_H : Set E → U ⧸ Submodule.span k (ν
    '' ↑C) ⊔ k ∙ u}
  (hν : SmallCoverColoring.IsQuotientLabelling k P ν C u ν_H) {L : Set E}
  (hL : Convex.IsFace (SmallCoverColoring.circuitFace P C) L) {μ' : U ⧸ Submodule.span k (ν ''
    ↑C) ⊔ k ∙ u}
  (hμ' : TopComb.QuasitoricManifolds.IsAdmissibleLabel k (SmallCoverColoring.circuitFace P C) ν_H
    L μ') {μ : U}
  (hμ : Submodule.Quotient.mk μ = μ') : TopComb.QuasitoricManifolds.IsAdmissibleLabel k P ν L μ
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_4_ii

/--
info: 'SmallCoverColoring.lemma_4_ii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_4_ii

/--
info: SmallCoverColoring.lemma_4_iii.{u_1, u_2, u_3} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u_3} [Field k] [AddCommGroup U] [Module k U]
    {P : Set E}
  {ν : Set E → U} {C : Finset (Set E)} {u : U} [FiniteDimensional k U] (hP : Convex.IsPolytope P)
  (hs : TopComb.Polytopes.IsSimple P) (hd : Convex.affineDim P = Module.finrank k U)
  (hC : TopComb.QuasitoricManifolds.IsCircuitFace k P ν C) {ν_H : Set E → U ⧸ Submodule.span k (ν
    '' ↑C) ⊔ k ∙ u}
  (hν : SmallCoverColoring.IsQuotientLabelling k P ν C u ν_H)
  (hns : TopComb.QuasitoricManifolds.IsNonsingularLabelling k (SmallCoverColoring.circuitFace P
    C) ν_H) :
  TopComb.QuasitoricManifolds.IsAdmissibleLabel k P ν (SmallCoverColoring.circuitFace P C) u
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_4_iii

/--
info: 'SmallCoverColoring.lemma_4_iii' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_4_iii

/--
info: SmallCoverColoring.isNonsingularLabelling_iff.{u, u_1, u_2} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U]
  {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P)
  (hd : Convex.affineDim P = Module.finrank k U) (ν : Set E → U) :
  TopComb.QuasitoricManifolds.IsNonsingularLabelling k P ν ↔
    ∀ (C : Finset (Set E)), ¬TopComb.QuasitoricManifolds.IsCircuitFace k P ν C
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.isNonsingularLabelling_iff

/--
info: 'SmallCoverColoring.isNonsingularLabelling_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.isNonsingularLabelling_iff

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_5.{u, u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U]
  {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P)
  (hd : Convex.affineDim P = Module.finrank k U) (ν : Set E → U) {X : Set U} (hX : Submodule.span
    k X = ⊤) :
  ∃ (P' : Set E) (ν' : Set E → U),
    TopComb.QuasitoricManifolds.IsResolution k X (P, ν) (P', ν') ∧
      Convex.IsPolytope P' ∧ TopComb.Polytopes.IsSimple P' ∧ Convex.affineDim P' =
    Convex.affineDim P
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_5

/--
info: 'SmallCoverColoring.theorem_5' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_5

/--
info: SmallCoverColoring.theorem_5_labels.{u, u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U]
  {P : Set E} (hP : Convex.IsPolytope P) (hs : TopComb.Polytopes.IsSimple P)
  (hd : Convex.affineDim P = Module.finrank k U) {ν : Set E → U} (h0 : ∀ (F : Set E),
    Convex.IsFacet P F → ν F ≠ 0)
  {X : Set U} {P' : Set E} {ν' : Set E → U} (h : TopComb.QuasitoricManifolds.IsResolution k X (P,
    ν) (P', ν')) :
  Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 2) P P' ∧
    ∀ (F : Set E), Convex.IsFacet P F → Convex.IsFacet P' (F ∩ P') ∧ ν' (F ∩ P') = ν F
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_5_labels

/--
info: 'SmallCoverColoring.theorem_5_labels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_5_labels

/--
info: SmallCoverColoring.proposition_6.{u, u_1, u_2} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {k : Type u_2} {U : Type u} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U]
  {P P₀ : Set E} (hP₀ : Convex.IsPolytope P₀) (hs : TopComb.Polytopes.IsSimple P₀)
  (hd : Convex.affineDim P₀ = Module.finrank k U) {ν ν' : Set E → U} {X : Set U}
  (h : TopComb.QuasitoricManifolds.IsResolution k X (P₀, ν) (P, ν')) {S : Set (Set E)}
  (hS : ∀ F ∈ S, Convex.IsFacet P₀ F) (hne : (P₀ ∩ ⋂₀ S).Nonempty) : (P ∩ ⋂₀ S).Nonempty ↔
    LinearIndepOn k ν S
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.proposition_6

/--
info: 'SmallCoverColoring.proposition_6' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.proposition_6

/--
info: SmallCoverColoring.chromaticNumber_le.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {P : Set E} (hP : Convex.IsPolytope P) (hs :
    TopComb.Polytopes.IsSimple P)
  (hd : Convex.affineDim P = n) {ν : Set E → Fin n → ZMod 2}
  (hν : TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P ν) :
  ↑n ≤ (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber ∧
    (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber ≤ ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.chromaticNumber_le

/--
info: 'SmallCoverColoring.chromaticNumber_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.chromaticNumber_le

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.exists_of_spanning.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n N : ℕ} (hn : 4 ≤ n) (hnN : n ≤ N) {X : Set (Fin n → ZMod 2)} (hX :
    X.ncard = N + 1)
  (hX0 : 0 ∉ X) (hXs : Submodule.span (ZMod 2) X = ⊤) {t : Fin (N + 1) → ℝ} (ht : StrictMono t)
    {P₀ : Set E}
  (hP₀ : Convex.IsPolytope P₀)
  (hpol : TopComb.Polytopes.IsCombinatoriallyPolar (TopComb.PolytopeTverberg.cyclicPolytope n t)
    P₀)
  (ν : { F : Set E // Convex.IsFacet P₀ F } ≃ ↑X) :
  ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) P₀ P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
              (∀ (F : { F : Set E // Convex.IsFacet P₀ F }), Λ (↑F ∩ P) = ↑(ν F)) ∧
                Λ '' {F : Set E | Convex.IsFacet P F} = X ∧
                  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑X.ncard
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.exists_of_spanning

/--
info: 'SmallCoverColoring.exists_of_spanning' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.exists_of_spanning

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.exists_image_eq {n : ℕ} (hn : 4 ≤ n) {X : Set (Fin n → ZMod 2)} (hX : n
    + 1 ≤ X.ncard) (hX0 : 0 ∉ X)
  (hXs : Submodule.span (ZMod 2) X = ⊤) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
            Λ '' {F : Set (EuclideanSpace ℝ (Fin n)) | Convex.IsFacet P F} = X ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑X.ncard
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.exists_image_eq

/--
info: 'SmallCoverColoring.exists_image_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.exists_image_eq

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_1.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
  {n N : ℕ} (hn : 4 ≤ n) (hN : N + 1 = 2 ^ n - 1) {t : Fin (N + 1) → ℝ} (ht : StrictMono t) {P₀ :
    Set E}
  (hP₀ : Convex.IsPolytope P₀)
  (hpol : TopComb.Polytopes.IsCombinatoriallyPolar (TopComb.PolytopeTverberg.cyclicPolytope n t)
    P₀)
  (ν : { F : Set E // Convex.IsFacet P₀ F } ≃ { x : Fin n → ZMod 2 // x ≠ 0 }) :
  ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) P₀ P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
              (∀ (F : { F : Set E // Convex.IsFacet P₀ F }), Λ (↑F ∩ P) = ↑(ν F)) ∧
                (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_1

/--
info: 'SmallCoverColoring.theorem_1' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_1

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_1_exists {n : ℕ} (hn : 4 ≤ n) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          (∃ (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
              TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
                TopComb.QuasitoricManifolds.HasSmallCover P Λ) ∧
            (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_1_exists

/--
info: 'SmallCoverColoring.theorem_1_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_1_exists

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_1_smallCover.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n N : ℕ} (hn : 4 ≤ n) (hN : N + 1 = 2 ^ n - 1) {t : Fin (N + 1) → ℝ}
    (ht : StrictMono t)
  {P₀ : Set E} (hP₀ : Convex.IsPolytope P₀)
  (hpol : TopComb.Polytopes.IsCombinatoriallyPolar (TopComb.PolytopeTverberg.cyclicPolytope n t)
    P₀)
  (ν : { F : Set E // Convex.IsFacet P₀ F } ≃ { x : Fin n → ZMod 2 // x ≠ 0 }) :
  ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) P₀ P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
              (∀ (F : { F : Set E // Convex.IsFacet P₀ F }), Λ (↑F ∩ P) = ↑(ν F)) ∧
                TopComb.QuasitoricManifolds.HasSmallCover P Λ ∧
                  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_1_smallCover

/--
info: 'SmallCoverColoring.theorem_1_smallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_1_smallCover

/--
info: def SmallCoverColoring.labelTriples.{u_1} : {E : Type u_1} →
  [inst : NormedAddCommGroup E] →
    [NormedSpace ℝ E] → {n : ℕ} → Set E → (Set E → Fin n → ZMod 2) → Set (Finset (Set E)) :=
fun {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {n} P ν =>
  {T | T.card = 3 ∧ (∀ F ∈ T, Convex.IsFacet P F) ∧ ∑ F ∈ T, ν F = 0}
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.labelTriples

/--
info: 'SmallCoverColoring.labelTriples' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.labelTriples

/--
info: SmallCoverColoring.labelTriples_of_pairwise_intersecting.{u_1} {E : Type u_1}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} [FiniteDimensional ℝ E] {P : Set E} (hP : Convex.IsPolytope P) {ν : Set E → Fin n →
    ZMod 2}
  (hν : TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P ν)
  (hN : {F | Convex.IsFacet P F}.ncard = 2 ^ n - 1)
  (hpair : ∀ (F G : Set E), Convex.IsFacet P F → Convex.IsFacet P G → (F ∩ G).Nonempty) :
  Set.BijOn ν {F | Convex.IsFacet P F} {x | x ≠ 0} ∧
    (∀ T ∈ SmallCoverColoring.labelTriples P ν, (∀ F ∈ T, ∀ G ∈ T, (F ∩ G).Nonempty) ∧ ⋂ F ∈ T, F
    = ∅) ∧
      6 * (SmallCoverColoring.labelTriples P ν).ncard = (2 ^ n - 1) * (2 ^ n - 2)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.labelTriples_of_pairwise_intersecting

/--
info: 'SmallCoverColoring.labelTriples_of_pairwise_intersecting' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.labelTriples_of_pairwise_intersecting

/--
info: def SmallCoverColoring.projectiveNumber : ℕ → ℕ → ℕ :=
fun q n => (q ^ n - 1) / (q - 1)
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.projectiveNumber

/--
info: 'SmallCoverColoring.projectiveNumber' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.projectiveNumber

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_8.{u_1, u_2} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace
    ℝ E] [FiniteDimensional ℝ E]
  {F : Type u_2} [Field F] [Finite F] {n k : ℕ} {Q : Set E} (hQ : Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n)
  (hχ : (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber = ↑k)
  (hk : k ≤ SmallCoverColoring.projectiveNumber (Nat.card F) n) :
  ∃ (P : Set E),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) Q P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            (∃ (Λ : Set E → Fin n → F), TopComb.QuasitoricManifolds.IsNonsingularLabelling F P Λ)
    ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑k ∧
                TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_8

/--
info: 'SmallCoverColoring.theorem_8' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_8

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_8_smallCover.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ} (hn : 1 ≤ n) {Q : Set E} (hQ : Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n)
  (hχ : (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber = ↑k) (hk : k ≤ 2 ^ n - 1) :
  ∃ (P : Set E),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 3) Q P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            (∃ (Λ : Set E → Fin n → ZMod 2),
                TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
                  TopComb.QuasitoricManifolds.HasSmallCover P Λ) ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑k ∧
                TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_8_smallCover

/--
info: 'SmallCoverColoring.theorem_8_smallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_8_smallCover

set_option pp.funBinderTypes true in
/--
info: def SmallCoverColoring.chromaticNumbers.{u_3} : (F : Type u_3) → [Field F] → ℕ → Set ℕ∞ :=
fun (F : Type u_3) [Field F] (n : ℕ) =>
  {c : ℕ∞ |
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))),
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            (∃ (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F),
                TopComb.QuasitoricManifolds.IsNonsingularLabelling F P Λ) ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = c}
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.chromaticNumbers

/--
info: 'SmallCoverColoring.chromaticNumbers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.chromaticNumbers

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.corollary_7.{u_3} (F : Type u_3) [Field F] [Finite F] {n : ℕ} (hn : 4 ≤
    n) :
  SmallCoverColoring.chromaticNumbers F n =
    {c : ℕ∞ | ∃ (k : ℕ), c = ↑k ∧ n ≤ k ∧ k ≤ SmallCoverColoring.projectiveNumber (Nat.card F) n}
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_7

/--
info: 'SmallCoverColoring.corollary_7' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_7

/--
info: SmallCoverColoring.corollary_7_max.{u_3} (F : Type u_3) [Field F] [Finite F] {n : ℕ} (hn :
    4 ≤ n) :
  IsGreatest (SmallCoverColoring.chromaticNumbers F n) ↑(SmallCoverColoring.projectiveNumber
    (Nat.card F) n)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_7_max

/--
info: 'SmallCoverColoring.corollary_7_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_7_max

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.corollary_7_separation.{u_3, u_4} (F : Type u_3) (F' : Type u_4) [Field
    F] [Finite F] [Field F']
  [Finite F'] (h : Nat.card F' < Nat.card F) {n : ℕ} (hn : 4 ≤ n) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          (∃ (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F),
              TopComb.QuasitoricManifolds.IsNonsingularLabelling F P Λ) ∧
            (¬∃ (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → F'),
                  TopComb.QuasitoricManifolds.IsNonsingularLabelling F' P Λ) ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber =
                ↑(SmallCoverColoring.projectiveNumber (Nat.card F) n)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_7_separation

/--
info: 'SmallCoverColoring.corollary_7_separation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_7_separation

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.corollary_7_buchstaber {p r : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime
    r)] (hpr : r < p) {n : ℕ}
  (hn : 4 ≤ n) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (x : Fintype { G : Set (EuclideanSpace ℝ (Fin n)) //
    Convex.IsFacet P G }),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          TopComb.QuasitoricManifolds.fieldBuchstaberNumber (ZMod p)
    (TopComb.Polytopes.facetComplex P) =
              Fintype.card { G : Set (EuclideanSpace ℝ (Fin n)) // Convex.IsFacet P G } - n ∧
            TopComb.QuasitoricManifolds.fieldBuchstaberNumber (ZMod r)
    (TopComb.Polytopes.facetComplex P) <
              Fintype.card { G : Set (EuclideanSpace ℝ (Fin n)) // Convex.IsFacet P G } - n
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_7_buchstaber

/--
info: 'SmallCoverColoring.corollary_7_buchstaber' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_7_buchstaber

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.lemma_10 {n : ℕ} {a b : Fin n → ℤ} (ha : ∀ (i : Fin n), a i = 0 ∨ a i =
    1)
  (hb : ∀ (i : Fin n), b i = 0 ∨ b i = 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) :
  ∃ (B : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (i : Fin n) (j : Fin n), i ≠ j ∧ B i = a ∧ B j = b
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_10

/--
info: 'SmallCoverColoring.lemma_10' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_10

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.lemma_10_saturated {n : ℕ} {a b : Fin n → ℤ} (ha : ∀ (i : Fin n), a i =
    0 ∨ a i = 1)
  (hb : ∀ (i : Fin n), b i = 0 ∨ b i = 1) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b) (x : Fin n →
    ℤ) :
  (∃ (p : ℚ) (q : ℚ), ∀ (i : Fin n), ↑(x i) = p * ↑(a i) + q * ↑(b i)) ↔ ∃ (p : ℤ) (q : ℤ), x = p
    • a + q • b
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.lemma_10_saturated

/--
info: 'SmallCoverColoring.lemma_10_saturated' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.lemma_10_saturated

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_11.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
  {n : ℕ} {P₀ : Set E} (hP₀ : Convex.IsPolytope P₀) (hs : TopComb.Polytopes.IsSimple P₀) (hd :
    Convex.affineDim P₀ = n)
  {V : Set E → Fin n → ℤ} (hV : ∀ (F : Set E), Convex.IsFacet P₀ F → V F ≠ 0 ∧ ∀ (i : Fin n), V F
    i = 0 ∨ V F i = 1)
  (hV2 : ∀ (F G : Set E), Convex.IsFacet P₀ F → Convex.IsFacet P₀ G → F ≠ G → (F ∩ G).Nonempty →
    V F ≠ V G) :
  ∃ (P : Set E) (Λ : Set E → Fin n → ℤ),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 2) P₀ P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ ∧
              (∀ (F : Set E), Convex.IsFacet P₀ F → Λ (F ∩ P) = V F) ∧
                TopComb.QuasitoricManifolds.PreservesFacetIntersections P₀ P
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_11

/--
info: 'SmallCoverColoring.theorem_11' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_11

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_11_exists {n : ℕ} (hn : 4 ≤ n) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ℤ),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ ∧
            (TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P
                fun (F : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) => ↑(Λ F i)) ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_11_exists

/--
info: 'SmallCoverColoring.theorem_11_exists' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_11_exists

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.theorem_11_quasitoric {n : ℕ} (hn : 4 ≤ n) :
  ∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ℤ),
    Convex.IsPolytope P ∧
      TopComb.Polytopes.IsSimple P ∧
        Convex.affineDim P = n ∧
          TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ ∧
            TopComb.QuasitoricManifolds.HasQuasitoricSpace P Λ ∧
              (TopComb.QuasitoricManifolds.HasSmallCover P fun (F : Set (EuclideanSpace ℝ (Fin
    n))) (i : Fin n) =>
                  ↑(Λ F i)) ∧
                (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.theorem_11_quasitoric

/--
info: 'SmallCoverColoring.theorem_11_quasitoric' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.theorem_11_quasitoric

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.corollary_12.{u_1} {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ
    E] [FiniteDimensional ℝ E]
  {n : ℕ} {Q : Set E} (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple Q) (hd :
    Convex.affineDim Q = n) :
  (∃ (P : Set E),
      Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 2) Q P ∧
        TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P ∧
          ∃ (Λ : Set E → Fin n → ℤ), TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ) ↔
    (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber ≤ ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_12

/--
info: 'SmallCoverColoring.corollary_12' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_12

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.corollary_12_preservesFacetIntersections.{u_1} {E : Type u_1}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} {Q : Set E}
  (hQ : Convex.IsPolytope Q) (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n) :
  (∃ (P : Set E),
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P ∧
              ∃ (Λ : Set E → Fin n → ℤ), TopComb.QuasitoricManifolds.IsNonsingularLabelling ℤ P Λ) ↔
    (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber ≤ ↑(2 ^ n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.corollary_12_preservesFacetIntersections

/--
info: 'SmallCoverColoring.corollary_12_preservesFacetIntersections' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.corollary_12_preservesFacetIntersections

set_option pp.funBinderTypes true in
/--
info: def SmallCoverColoring.IsOddVector : {n : ℕ} → (Fin n → ZMod 2) → Prop :=
fun {n : ℕ} (x : Fin n → ZMod 2) => Odd {i : Fin n | x i ≠ 0}.card
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.IsOddVector

/--
info: 'SmallCoverColoring.IsOddVector' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.IsOddVector

/--
info: SmallCoverColoring.chromaticNumber_le_of_odd.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ}
  (hn : 1 ≤ n) {P : Set E} (hP : Convex.IsPolytope P) {Λ : Set E → Fin n → ZMod 2}
  (hΛ : TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ)
  (hodd : ∀ (F : Set E), Convex.IsFacet P F → SmallCoverColoring.IsOddVector (Λ F)) :
  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber ≤ ↑(2 ^ (n - 1))
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.chromaticNumber_le_of_odd

/--
info: 'SmallCoverColoring.chromaticNumber_le_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.chromaticNumber_le_of_odd

set_option pp.funBinderTypes true in
/--
info: def SmallCoverColoring.orientedChromaticNumbers : ℕ → Set ℕ∞ :=
fun (n : ℕ) =>
  {c : ℕ∞ |
    ∃ (P : Set (EuclideanSpace ℝ (Fin n))),
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            (∃ (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
                TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
                  ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Convex.IsFacet P F →
    SmallCoverColoring.IsOddVector (Λ F)) ∧
              (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = c}
-/
#guard_msgs (whitespace := lax) in
#print SmallCoverColoring.orientedChromaticNumbers

/--
info: 'SmallCoverColoring.orientedChromaticNumbers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.orientedChromaticNumbers

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.proposition_13 {n : ℕ} (hn : 4 ≤ n) :
  SmallCoverColoring.orientedChromaticNumbers n = {c : ℕ∞ | ∃ (k : ℕ), c = ↑k ∧ n ≤ k ∧ k ≤ 2 ^
    (n - 1)}
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.proposition_13

/--
info: 'SmallCoverColoring.proposition_13' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.proposition_13

/--
info: SmallCoverColoring.proposition_13_max {n : ℕ} (hn : 4 ≤ n) :
  IsGreatest (SmallCoverColoring.orientedChromaticNumbers n) ↑(2 ^ (n - 1))
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.proposition_13_max

/--
info: 'SmallCoverColoring.proposition_13_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.proposition_13_max

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.proposition_13_smallCover {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
  (∃ (P : Set (EuclideanSpace ℝ (Fin n))) (Λ : Set (EuclideanSpace ℝ (Fin n)) → Fin n → ZMod 2),
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
              TopComb.QuasitoricManifolds.HasSmallCover P Λ ∧
                (∀ (F : Set (EuclideanSpace ℝ (Fin n))), Convex.IsFacet P F →
    SmallCoverColoring.IsOddVector (Λ F)) ∧
                  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑k) ↔
    n ≤ k ∧ k ≤ 2 ^ (n - 1)
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.proposition_13_smallCover

/--
info: 'SmallCoverColoring.proposition_13_smallCover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.proposition_13_smallCover

set_option pp.funBinderTypes true in
/--
info: SmallCoverColoring.proposition_13_refinement.{u_1} {E : Type u_1} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ} (hn : 1 ≤ n) {Q : Set E} (hQ : Convex.IsPolytope Q)
  (hs : TopComb.Polytopes.IsSimple Q) (hd : Convex.affineDim Q = n)
  (hχ : (TopComb.Polytopes.facetIntersectionGraph Q).chromaticNumber = ↑k) (hk : k ≤ 2 ^ (n - 1))
    :
  ∃ (P : Set E) (Λ : Set E → Fin n → ZMod 2),
    Relation.ReflTransGen (TopComb.QuasitoricManifolds.TruncationStep 4) Q P ∧
      Convex.IsPolytope P ∧
        TopComb.Polytopes.IsSimple P ∧
          Convex.affineDim P = n ∧
            TopComb.QuasitoricManifolds.IsNonsingularLabelling (ZMod 2) P Λ ∧
              TopComb.QuasitoricManifolds.HasSmallCover P Λ ∧
                (∀ (F : Set E), Convex.IsFacet P F → SmallCoverColoring.IsOddVector (Λ F)) ∧
                  (TopComb.Polytopes.facetIntersectionGraph P).chromaticNumber = ↑k ∧
                    TopComb.QuasitoricManifolds.PreservesFacetIntersections Q P
-/
#guard_msgs (whitespace := lax) in
#check SmallCoverColoring.proposition_13_refinement

/--
info: 'SmallCoverColoring.proposition_13_refinement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms SmallCoverColoring.proposition_13_refinement
