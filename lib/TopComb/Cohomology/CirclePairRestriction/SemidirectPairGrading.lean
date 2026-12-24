module

public import TopComb.Cohomology.CirclePairRestriction.SemidirectPairs

/-!
# The grading of the specialization for pairs and a semidirect product

Let `N` be cyclic of odd prime order `p`, let `Q` be a finite group of order `n` acting on `N`
through an injective homomorphism `φ : Q → Aut(N)` with multipliers `χ : Q → 𝔽_pˣ`, and let
`G = N ⋊ Q` act on `X` with an invariant subset `A`. The homomorphism
`Θ : H_G^*(X, A; 𝔽_p) → H^*(X^N, A^N; 𝔽_p)` carries the sum of the groups `H_Gⁱ(X, A; 𝔽_p)`, `i ≡ m`
modulo `2n`, onto the group of the classes `y` whose component `y_j` is zero for `j ≢ m` modulo `2`
and satisfies `χ(h)ᵏ h^* y_j = y_j` for `j + 2k ≡ m` modulo `2n`.

* `TopComb.PeriodicExtensions.IsPairGraded`: the condition on `y`;
* `TopComb.PeriodicExtensions.isPairGraded_iff_exists`: the theorem.

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3,
for pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology SemidirectProduct Set

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh)
open CyclicPairs RelativeDouble
open TopComb.PairLocalization (rel)

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q] (φ : Q →* MulAut (Cg p))
  {t : Coh p 2} {s : Coh p 1} (ht : t ≠ 0) (hs : s ≠ 0)

/-- **The specialization respects the gradings by** `ℤ/2n` if it is surjective: the part of degree
`m` of `H^*(X^N; 𝔽_p)` is the image of the sum of the groups `H_Gⁱ(X; 𝔽_p)`, `i ≡ m` modulo `2n`. -/
theorem mem_gradedPart_iff_exists_of_surjective (X : Type) [TopologicalSpace X]
    [MulAction (Cg p ⋊[φ] Q) X] [ContinuousConstSMul (Cg p ⋊[φ] Q) X]
    (hφ : Function.Injective φ) (hp : p ≠ 2)
    (hX : Function.Surjective (semidirectSpecialization φ ht hs X)) (m : ℕ)
    (y : CohomologyRing (ZMod p) (TopCat.of (NormalFixed φ X))) :
    y ∈ gradedPart φ X m ↔
      ∃ x : CohomologyRing (ZMod p) (TopCat.of (borelSpace (Cg p ⋊[φ] Q) X)),
        (∀ i, ¬ i ≡ m [MOD 2 * Fintype.card Q] → x i = 0) ∧
          semidirectSpecialization φ ht hs X x = y := by
  classical
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hX y
    refine ⟨∑ i ∈ x.support with i ≡ m [MOD 2 * Fintype.card Q], cohomologyOf i (x i),
      fun i hi ↦ ?_, ?_⟩
    · rw [DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun j hj ↦ DirectSum.of_eq_of_ne _ _ _ ?_
      rintro rfl
      exact hi (Finset.mem_filter.1 hj).2
    · rw [← gradeProjection_of_mem φ X hφ hy, map_sum]
      conv_rhs => rw [← DirectSum.sum_support_of x, map_sum, map_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx := semidirectSpecialization_mem_gradedPart φ X ht hs hp (x i)
      split_ifs with h
      · rw [gradedPart_congr φ X h] at hx
        exact (gradeProjection_of_mem φ X hφ hx).symm
      · exact (gradeProjection_eq_zero φ X hφ h hx).symm
  · rintro ⟨x, hx, rfl⟩
    rw [← DirectSum.sum_support_of x, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have h : i ≡ m [MOD 2 * Fintype.card Q] := by
      by_contra h
      exact (DFinsupp.mem_support_iff.mp hi) (hx i h)
    rw [← gradedPart_congr φ X h]
    exact semidirectSpecialization_mem_gradedPart φ X ht hs hp (x i)

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p ⋊[φ] Q) X]
  [ContinuousConstSMul (Cg p ⋊[φ] Q) X] (A : SubMulAction (Cg p ⋊[φ] Q) X)

omit [Fintype Q] in
/-- The translations of `X^N` preserve `A^N`. -/
theorem mapsTo_fixedTranslate (h : Q) :
    MapsTo (fixedTranslate φ X h) (fixedPart p (normalPart φ A) : Set (NormalFixed φ X))
      (fixedPart p (normalPart φ A) : Set (NormalFixed φ X)) :=
  fun _ hx ↦ A.smul_mem (inr h : Cg p ⋊[φ] Q) hx

/-- The map `h^* : Hʲ(X^N, A^N; 𝔽_p) → Hʲ(X^N, A^N; 𝔽_p)` of an element `h` of the complement. -/
abbrev pairTranslate (h : Q) (j : ℕ) :
    PairCohomology.Group (ZMod p) (fixedTopPair p (normalPart φ A)) j →ₗ[ZMod p]
      PairCohomology.Group (ZMod p) (fixedTopPair p (normalPart φ A)) j :=
  rel (ModuleCat.of (ZMod p) (ZMod p))
    (pairMap (fixedTranslate φ X h) (mapsTo_fixedTranslate φ A h)) j

/-- **The part of degree** `m` of `H^*(X^N, A^N; 𝔽_p)` for the grading by `ℤ/2n`: `y_j = 0` for
`j ≢ m` modulo `2`, and `χ(h)ᵏ h^* y_j = y_j` for `j + 2k ≡ m` modulo `2n`. -/
def IsPairGraded (m : ℕ) (y : NormalFixedTotal φ A) : Prop :=
  ∀ j, (j % 2 ≠ m % 2 → y j = 0) ∧ ∀ h k, j + 2 * k ≡ m [MOD 2 * Fintype.card Q] →
    scalar φ h ^ k • pairTranslate φ A h j (y j) = y j

/-- The grading for a pair and for the double. -/
theorem isPairGraded_iff_double (m : ℕ) (y : NormalFixedTotal φ A)
    (c : CohomologyRing (ZMod p) (TopCat.of (NormalFixed φ (Double (A : Set X)))))
    (hc : fixedDoublePull p (normalPart φ A) c =
      ordinaryDoubleMap p (fixedPart p (normalPart φ A)) y) :
    IsPairGraded φ A m y ↔ c ∈ gradedPart φ (Double (A : Set X)) m := by
  let B : Set (NormalFixed φ X) := fixedPart p (normalPart φ A)
  let κ := TopCat.ofHom (fixedDouble p (normalPart φ A)).toContinuousMap
  let e := subsetDoubleHomeomorph B
  have hκ (j : ℕ) : Function.Injective (cohomologyMap (K := ZMod p) κ j) :=
    ((ConcreteCategory.isIso_iff_bijective _).1
      ((fixedDoubleHomeomorph p (normalPart φ A)).toHomotopyEquiv.isIso_singularCohomologyMap
        (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) j)).1
  have h₁ (j : ℕ) : cohomologyMap κ j (c j) = toDegree (P := pair B) e j (y j) :=
    (cohomologyRingMap_apply κ c j).symm.trans
      ((congrArg (fun z ↦ z j) hc).trans (toTotal_apply (P := pair B) e y j))
  have h₂ (h : Q) (j : ℕ) :
      cohomologyMap κ j (pull p (fixedTranslate φ (Double (A : Set X)) h) j (c j)) =
        toDegree (P := pair B) e j (pairTranslate φ A h j (y j)) := by
    have h₃ := toDegree_map (P := pair B) (Q := pair B) e e
      (pairMap (fixedTranslate φ X h) (mapsTo_fixedTranslate φ A h))
      (RelativeDouble.map (fixedTranslate φ X h) (mapsTo_fixedTranslate φ A h))
      (fun v ↦ Subtype.ext (Prod.ext (TopPair.ofSubsetMap_fst_apply
        (TopCat.ofHom (fixedTranslate φ X h)) (mapsTo_fixedTranslate φ A h) v.1.1).symm rfl))
      j (y j)
    refine Eq.trans ?_ h₃.symm
    rw [← h₁]
    exact (cohomologyMap_comp κ (TopCat.ofHom (fixedTranslate φ (Double (A : Set X)) h)) j
      (c j)).symm.trans (cohomologyMap_comp (TopCat.ofHom (RelativeDouble.map (fixedTranslate φ X h)
        (mapsTo_fixedTranslate φ A h))) κ j (c j))
  rw [mem_gradedPart_iff]
  refine forall_congr' fun j ↦ and_congr (imp_congr_right fun _ ↦ ?_)
    (forall_congr' fun h ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_)
  · have h := (map_eq_zero_iff _ (hκ j)).symm.trans (Eq.congr_left (h₁ j))
    exact (h.trans (map_eq_zero_iff _ (injective_toDegree (P := pair B) e j))).symm
  · have h₃ := (map_smul (cohomologyMap (K := ZMod p) κ j) (scalar φ h ^ k) _).trans
      ((congrArg (scalar φ h ^ k • ·) (h₂ h j)).trans
        (map_smul (toDegree (P := pair B) e j) (scalar φ h ^ k) _).symm)
    have h₄ := (hκ j).eq_iff.symm.trans ((Eq.congr_left h₃).trans (Eq.congr_right (h₁ j)))
    exact (h₄.trans (injective_toDegree (P := pair B) e j).eq_iff).symm

/-- **The specialization of a pair respects the gradings by** `ℤ/2n`: under the hypotheses of the
localization theorem the part of degree `m` of `H^*(X^N, A^N; 𝔽_p)` is the image of the sum of the
groups `H_Gⁱ(X, A; 𝔽_p)`, `i ≡ m` modulo `2n`. -/
theorem isPairGraded_iff_exists [Invertible (Fintype.card Q : ZMod p)]
    (hφ : Function.Injective φ) (hp : p ≠ 2) [T2Space X]
    (htaut : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (Restrict φ X)))
    (htaut' : IsBorelTaut (Fp p) (fixedSetSubMulAction (Cg p) (normalPart φ A)))
    (hfin : IsFiniteSType (ZMod p) {a | BorelClass.Powers ⟨2, t⟩ a}
      (subMulActionCompl (fixedSetSubMulAction (Cg p) (Restrict φ X))))
    (m : ℕ) (y : NormalFixedTotal φ A) :
    IsPairGraded φ A m y ↔ ∃ x : PairCohomology.Total (ZMod p) (borelPair A),
      (∀ i, ¬ i ≡ m [MOD 2 * Fintype.card Q] → x i = 0) ∧
        semidirectPairSpecialization φ A ht hs x = y := by
  have hD := surjective_semidirectSpecialization_double φ A ht hs hφ hp htaut htaut' hfin
  obtain ⟨c, hc⟩ := (bijective_fixedDoublePull p (normalPart φ A)).2
    (ordinaryDoubleMap p (fixedPart p (normalPart φ A)) y)
  refine ((isPairGraded_iff_double φ A m y c hc).trans
    (mem_gradedPart_iff_exists_of_surjective φ ht hs _ hφ hp hD m c)).trans ?_
  constructor
  · rintro ⟨z, hz, h⟩
    refine ⟨fromTotal (P := borelPair A) (borelDoubleHomeomorph A) z,
      fun i hi ↦ fromTotal_apply_eq_zero (P := borelPair A) _ (hz i hi), ?_⟩
    refine (congrArg (pairSpecialization p ht hs (normalPart φ A))
      (normalPairPull_fromTotal φ A z)).trans ?_
    refine (pairSpecialization_fromTotal p ht hs (normalPart φ A) _).trans ?_
    exact (congrArg _ ((congrArg _ h).trans hc)).trans (fromTotal_toTotal _ y)
  · rintro ⟨x, hx, h⟩
    refine ⟨toTotal (P := borelPair A) (borelDoubleHomeomorph A) x, fun i hi ↦ ?_, ?_⟩
    · rw [toTotal_apply, hx i hi, map_zero]
    · refine (bijective_fixedDoublePull p (normalPart φ A)).1 (Eq.trans ?_ hc.symm)
      refine (congrArg (fun w ↦ fixedDoublePull p (normalPart φ A)
        (CyclicSpecialization.fixedSpecialization p ht hs _ w))
          (borelDoubleMap_normalPairPull φ A x).symm).trans ?_
      exact (fixedDoublePull_toTotal _).trans (congrArg _ h)

end TopComb.PeriodicExtensions
