module

public import TopComb.Polytopes.GalePointConfigurations
public import TopComb.Subdivisions.Representation

/-!
# Circuits and minimal Radon partitions

Let `x i` be a finite family of points in a real vector space. A pair `(P, N)` of disjoint sets of
indices is a *Radon partition* if the convex hulls of the points of `P` and of the points of `N`
intersect. The Radon partitions are the pairs that contain the positive and the negative elements of
a nonzero vector of the oriented matroid `pointMatroid x`, and the minimal Radon partitions are the
pairs of the positive and the negative elements of a circuit. For them the two convex hulls have
exactly one common point, and it is in the relative interior of both.

## Main definitions

* `IsRadonPartition x P N`: the sets `P` and `N` are disjoint, and the convex hulls intersect.

## Main results

* `isRadonPartition_iff_exists_vector`: Radon partitions and vectors.
* `mem_circuits_pointMatroid_iff`: **circuits are the minimal Radon partitions**.
* `exists_inter_eq_singleton_of_mem_circuits`: the common point of a minimal Radon partition.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.1.
-/

@[expose] public section

open Set Convex TopComb.SignVector TopComb.VectorConfiguration TopComb.OrientedMatroid

namespace TopComb.Polytopes

variable {ι : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E] {x : ι → E} {P N : Set ι}
  {C : ι → SignType}

/-- A pair of disjoint sets of indices is a Radon partition if the convex hulls of the corresponding
points intersect. The union of the two sets need not be the set of all indices. -/
def IsRadonPartition (x : ι → E) (P N : Set ι) : Prop :=
  Disjoint P N ∧ (convexHull ℝ (x '' P) ∩ convexHull ℝ (x '' N)).Nonempty

variable [Finite ι]

omit [Finite ι] in
private theorem mem_convexHull_image_iff' [Fintype ι] {S : Set ι} {y : E} :
    y ∈ convexHull ℝ (x '' S) ↔ ∃ w, Subdivisions.IsRep x w y ∧ ∀ i, w i ≠ 0 → i ∈ S := by
  classical
  have h := Subdivisions.mem_convexHull_image_iff (a := x) (x := y) (C := S.toFinset)
  simpa only [coe_toFinset, mem_toFinset] using h

/-- **Radon partitions and vectors** (G. M. Ziegler, *Lectures on Polytopes*, pp. 150–151): the pair
`(P, N)` is a Radon partition if and only if there is an affine dependence, not zero, whose positive
coefficients belong to elements of `P` and whose negative coefficients belong to elements of `N`. -/
theorem isRadonPartition_iff_exists_vector (h : Disjoint P N) : IsRadonPartition x P N ↔
    ∃ X ∈ (pointMatroid x).vectors, X ≠ 0 ∧ {i | X i = 1} ⊆ P ∧ {i | X i = -1} ⊆ N := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · rintro ⟨-, y, hy, hy'⟩
    obtain ⟨w, hw, hP⟩ := mem_convexHull_image_iff'.1 hy
    obtain ⟨w', hw', hN⟩ := mem_convexHull_image_iff'.1 hy'
    have hP0 : ∀ i ∈ N, w i = 0 := fun i hi => by
      by_contra h0
      exact disjoint_left.1 h (hP i h0) hi
    have hN0 : ∀ i ∈ P, w' i = 0 := fun i hi => by
      by_contra h0
      exact disjoint_left.1 h hi (hN i h0)
    refine ⟨fun i => SignType.sign (w i - w' i), mem_vectors_pointMatroid.2
      ⟨fun i => w i - w' i, ⟨?_, ?_⟩, fun _ => rfl⟩, fun h0 => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [Finset.sum_sub_distrib, hw.sum_eq, hw'.sum_eq, sub_self]
    · simp only [sub_smul, Finset.sum_sub_distrib, hw.sum_smul, hw'.sum_smul, sub_self]
    · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra! hcon
        have := hw.sum_eq
        simp [hcon] at this
      have h1 := sign_eq_zero_iff.1 (congrFun h0 i)
      rw [hN0 i (hP i hi), sub_zero] at h1
      exact hi h1
    · have h1 : 0 < w i - w' i := sign_eq_one_iff.1 hi
      exact hP i (lt_of_le_of_lt (hw'.nonneg i) (sub_pos.1 h1)).ne'
    · have h1 : w i - w' i < 0 := sign_eq_neg_one_iff.1 hi
      exact hN i (lt_of_le_of_lt (hw.nonneg i) (sub_neg.1 h1)).ne'
  · rintro ⟨X, hX, hX0, hP, hN⟩
    refine ⟨h, ?_⟩
    obtain ⟨c, ⟨h1, h2⟩, hc⟩ := mem_vectors_pointMatroid.1 hX
    -- the positive and the negative parts of the coefficients
    let Λ : ℝ := ∑ i, c i ⊔ 0
    have hsplit : ∀ i, c i = c i ⊔ 0 - (-c i) ⊔ 0 := fun i => by
      rcases le_total 0 (c i) with h | h
      · rw [sup_eq_left.2 h, sup_eq_right.2 (neg_nonpos.2 h), sub_zero]
      · rw [sup_eq_right.2 h, sup_eq_left.2 (neg_nonneg.2 h), zero_sub, neg_neg]
    have h3 : Λ = ∑ i, (-c i) ⊔ 0 := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => (hsplit i).symm
    have h4 : ∑ i, (c i ⊔ 0) • x i = ∑ i, ((-c i) ⊔ 0) • x i := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans ?_ h2
      exact Finset.sum_congr rfl fun i _ => by rw [← sub_smul, ← hsplit]
    have hΛ : 0 < Λ := by
      refine (Finset.sum_nonneg fun i _ => le_sup_right).lt_of_ne fun h0 => hX0 ?_
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_sup_right).1 h0.symm
      have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => le_sup_right).1
        (h3.symm.trans h0.symm)
      funext i
      rw [← hc, hsplit, h5 i (Finset.mem_univ i), h6 i (Finset.mem_univ i), sub_self, sign_zero]
      rfl
    refine ⟨Λ⁻¹ • ∑ i, (c i ⊔ 0) • x i, mem_convexHull_image_iff'.2
      ⟨fun i => Λ⁻¹ * (c i ⊔ 0), ⟨?_, ?_, ?_⟩, fun i hi => hP ?_⟩, mem_convexHull_image_iff'.2
      ⟨fun i => Λ⁻¹ * ((-c i) ⊔ 0), ⟨?_, ?_, ?_⟩, fun i hi => hN ?_⟩⟩
    · exact fun i => mul_nonneg (inv_nonneg.2 hΛ.le) le_sup_right
    · rw [← Finset.mul_sum, inv_mul_cancel₀ hΛ.ne']
    · simp only [mul_smul, Finset.smul_sum]
    · rw [mem_ofPred_eq, ← hc, sign_eq_one_iff]
      by_contra h5
      exact hi ((congrArg _ (sup_eq_right.2 (not_lt.1 h5))).trans (mul_zero _))
    · exact fun i => mul_nonneg (inv_nonneg.2 hΛ.le) le_sup_right
    · rw [← Finset.mul_sum, ← h3, inv_mul_cancel₀ hΛ.ne']
    · rw [h4]
      simp only [mul_smul, Finset.smul_sum]
    · rw [mem_ofPred_eq, ← hc, sign_eq_neg_one_iff]
      by_contra h5
      exact hi ((congrArg _ (sup_eq_right.2 (neg_nonpos.2 (not_lt.1 h5)))).trans (mul_zero _))

omit [Finite ι] in
/-- Conformity in terms of the positive and the negative elements. -/
theorem conforms_iff_subset {X Y : ι → SignType} :
    X ≤ₛ Y ↔ {i | X i = 1} ⊆ {i | Y i = 1} ∧ {i | X i = -1} ⊆ {i | Y i = -1} := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have h1 : X i = 1 := hi
      exact (h i (by rw [h1]; decide)).symm.trans h1
    · have h1 : X i = -1 := hi
      exact (h i (by rw [h1]; decide)).symm.trans h1
  · rintro ⟨h1, h2⟩ i hi
    rcases SignType.trichotomy (X i) with h | h | h
    · exact h.trans (h2 h).symm
    · exact absurd h hi
    · exact h.trans (h1 h).symm

omit [Finite ι] in
private theorem disjoint_sign (X : ι → SignType) : Disjoint {i | X i = 1} {i | X i = -1} :=
  disjoint_left.2 fun i h1 h2 => by
    rw [mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- **Circuits are the minimal Radon partitions, with their signs** (G. M. Ziegler, *Lectures on
Polytopes*, p. 151): a sign vector is a circuit of the points `x i` if and only if its positive and
its negative elements are a Radon partition and no pair of smaller sets is one. -/
theorem mem_circuits_pointMatroid_iff : C ∈ (pointMatroid x).circuits ↔
    IsRadonPartition x {i | C i = 1} {i | C i = -1} ∧
      ∀ P ⊆ {i | C i = 1}, ∀ N ⊆ {i | C i = -1}, IsRadonPartition x P N →
        P = {i | C i = 1} ∧ N = {i | C i = -1} := by
  constructor
  · intro hC
    refine ⟨(isRadonPartition_iff_exists_vector (disjoint_sign C)).2
      ⟨C, hC.1, hC.2.1, subset_rfl, subset_rfl⟩, fun P hP N hN h => ?_⟩
    obtain ⟨X, hX, hX0, h1, h2⟩ := (isRadonPartition_iff_exists_vector h.1).1 h
    obtain rfl := hC.2.2 X hX hX0 (conforms_iff_subset.2 ⟨h1.trans hP, h2.trans hN⟩)
    exact ⟨hP.antisymm h1, hN.antisymm h2⟩
  · rintro ⟨hC, hmin⟩
    have key : ∀ X ∈ (pointMatroid x).vectors, X ≠ 0 → X ≤ₛ C → X = C := by
      intro X hX hX0 hXC
      obtain ⟨h1, h2⟩ := conforms_iff_subset.1 hXC
      obtain ⟨h3, h4⟩ := hmin _ h1 _ h2 ((isRadonPartition_iff_exists_vector (disjoint_sign X)).2
        ⟨X, hX, hX0, subset_rfl, subset_rfl⟩)
      funext i
      rcases SignType.trichotomy (C i) with h | h | h
      · exact (h4.ge h : X i = -1).trans h.symm
      · by_contra hne
        exact hne (hXC i fun h0 => hne (h0.trans h.symm))
      · exact (h3.ge h : X i = 1).trans h.symm
    obtain ⟨X, hX, hX0, h1, h2⟩ := (isRadonPartition_iff_exists_vector hC.1).1 hC
    obtain rfl := key X hX hX0 (conforms_iff_subset.2 ⟨h1, h2⟩)
    exact ⟨hX, hX0, key⟩

/-- **The common point of a minimal Radon partition** (G. M. Ziegler, *Lectures on Polytopes*,
p. 151): for a circuit the convex hulls of the positive points and of the negative points have
exactly one common point, and it is in the relative interior of both. -/
theorem exists_inter_eq_singleton_of_mem_circuits {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ι → E} (hC : C ∈ (pointMatroid x).circuits) :
    ∃ y, convexHull ℝ (x '' {i | C i = 1}) ∩ convexHull ℝ (x '' {i | C i = -1}) = {y} ∧
      intrinsicInterior ℝ (convexHull ℝ (x '' {i | C i = 1})) ∩
        intrinsicInterior ℝ (convexHull ℝ (x '' {i | C i = -1})) = {y} := by
  classical
  have := Fintype.ofFinite ι
  -- a common point gives coefficients with the signs of the circuit
  have key : ∀ y ∈ convexHull ℝ (x '' {i | C i = 1}) ∩ convexHull ℝ (x '' {i | C i = -1}),
      ∃ w w', Subdivisions.IsRep x w y ∧ Subdivisions.IsRep x w' y ∧ (∀ i, w i ≠ 0 ↔ C i = 1) ∧
        ∀ i, w' i ≠ 0 ↔ C i = -1 := by
    rintro y ⟨hy, hy'⟩
    obtain ⟨w, hw, hP⟩ := mem_convexHull_image_iff'.1 hy
    obtain ⟨w', hw', hN⟩ := mem_convexHull_image_iff'.1 hy'
    have h1 : IsRadonPartition x {i | w i ≠ 0} {i | w' i ≠ 0} :=
      ⟨(disjoint_sign C).mono hP hN, y, mem_convexHull_image_iff'.2 ⟨w, hw, fun _ h => h⟩,
        mem_convexHull_image_iff'.2 ⟨w', hw', fun _ h => h⟩⟩
    obtain ⟨h2, h3⟩ := (mem_circuits_pointMatroid_iff.1 hC).2 {i | w i ≠ 0} (fun i => hP i)
      {i | w' i ≠ 0} (fun i => hN i) h1
    exact ⟨w, w', hw, hw', fun i => Set.ext_iff.1 h2 i, fun i => Set.ext_iff.1 h3 i⟩
  obtain ⟨y, hy⟩ := (mem_circuits_pointMatroid_iff.1 hC).1.2
  have huniq : convexHull ℝ (x '' {i | C i = 1}) ∩ convexHull ℝ (x '' {i | C i = -1}) = {y} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 hy)
    obtain ⟨w, w', hw, hw', hP, hN⟩ := key y hy
    obtain ⟨u, u', hu, hu', hP', hN'⟩ := key z hz
    -- subtract a multiple of the dependence of `y` such that one coefficient vanishes
    obtain ⟨i₀, hi₀⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hcon
      have := hw.sum_eq
      simp [hcon] at this
    let t : ℝ := u i₀ / w i₀
    let c : ι → ℝ := fun i => (u i - u' i) - t * (w i - w' i)
    have hc : (fun i => SignType.sign (c i)) ∈ (pointMatroid x).vectors := by
      refine mem_vectors_pointMatroid.2 ⟨c, ⟨?_, ?_⟩, fun _ => rfl⟩
      · simp only [c, Finset.sum_sub_distrib, ← Finset.mul_sum, hw.sum_eq, hw'.sum_eq, hu.sum_eq,
          hu'.sum_eq, sub_self, mul_zero]
      · simp only [c, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hw.sum_smul,
          hw'.sum_smul, hu.sum_smul, hu'.sum_smul, sub_self, smul_zero]
    have hdis : ∀ i, C i = 1 → C i ≠ -1 := fun i h => by rw [h]; decide
    have hw0 : ∀ i, C i ≠ -1 → w' i = 0 := fun i h => not_not.1 (mt (hN i).1 h)
    have hu0 : ∀ i, C i ≠ -1 → u' i = 0 := fun i h => not_not.1 (mt (hN' i).1 h)
    have hw1 : ∀ i, C i ≠ 1 → w i = 0 := fun i h => not_not.1 (mt (hP i).1 h)
    have hu1 : ∀ i, C i ≠ 1 → u i = 0 := fun i h => not_not.1 (mt (hP' i).1 h)
    have hci₀ : c i₀ = 0 := by
      have h1 := hdis i₀ ((hP i₀).1 hi₀)
      simp only [c, hw0 i₀ h1, hu0 i₀ h1, sub_zero, t, div_mul_cancel₀ _ hi₀, sub_self]
    have hzero : zeros C ⊆ zeros fun i => SignType.sign (c i) := fun i hi => by
      have hi' : C i = 0 := hi
      have h1 : C i ≠ -1 := by rw [hi']; decide
      have h2 : C i ≠ 1 := by rw [hi']; decide
      rw [mem_zeros, sign_eq_zero_iff]
      simp only [c, hw0 i h1, hu0 i h1, hw1 i h2, hu1 i h2, sub_self, mul_zero]
    have hc0 : ∀ i, c i = 0 := by
      intro i
      by_contra hne
      have h1 : C i₀ ≠ 0 := by rw [(hP i₀).1 hi₀]; decide
      have hD : C ∈ (pointMatroid x).dual.cocircuits := by rwa [cocircuits_dual]
      have hcD : (fun i => SignType.sign (c i)) ∈ (pointMatroid x).dual.covectors := by
        rwa [covectors_dual]
      rcases eq_or_eq_neg_of_mem_cocircuits hD hcD
        (fun h => hne (sign_eq_zero_iff.1 (congrFun h i))) hzero with h | h
      · have h2 := congrFun h i₀
        rw [hci₀, sign_zero] at h2
        exact h1 h2.symm
      · have h2 := congrFun h i₀
        rw [hci₀, sign_zero, Pi.neg_apply, eq_comm, SignType.neg_eq_zero_iff] at h2
        exact h1 h2
    -- the positive parts are proportional
    have hprop : ∀ i, u i = t * w i := fun i => by
      by_cases h : C i = 1
      · have h1 := hdis i h
        have h2 := hc0 i
        simp only [c, hw0 i h1, hu0 i h1, sub_zero, sub_eq_zero] at h2
        exact h2
      · rw [hu1 i h, hw1 i h, mul_zero]
    have ht : t = 1 := by
      have h1 := hu.sum_eq
      simp only [hprop, ← Finset.mul_sum, hw.sum_eq, mul_one] at h1
      exact h1
    rw [mem_singleton_iff, ← hu.sum_smul, ← hw.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hprop, ht, one_mul]
  refine ⟨y, huniq, Subset.antisymm ?_ (singleton_subset_iff.2 ?_)⟩
  · rw [← huniq]
    exact inter_subset_inter intrinsicInterior_subset intrinsicInterior_subset
  · obtain ⟨w, w', hw, hw', hP, hN⟩ := key y hy
    have h1 : ∀ s : SignType, ∀ v, Subdivisions.IsRep x v y → (∀ i, v i ≠ 0 ↔ C i = s) →
        y ∈ intrinsicInterior ℝ (convexHull ℝ (x '' {i | C i = s})) := fun s v hv h => by
      have h2 := Subdivisions.mem_intrinsicInterior_convexHull_iff (a := x) (x := y)
        (C := {i | C i = s}.toFinset)
      rw [coe_toFinset] at h2
      exact h2.2 ⟨v, hv, fun i => (h i).trans (mem_toFinset (s := {i | C i = s})).symm⟩
    exact ⟨h1 _ w hw hP, h1 _ w' hw' hN⟩

end TopComb.Polytopes
