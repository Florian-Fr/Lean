module

public import TopComb.OrientedMatroid.Acyclic
public import TopComb.OrientedMatroid.VectorConfigurations

/-!
# Lecture 6: sign vectors of point and vector configurations

G. M. Ziegler, *Lectures on Polytopes*, Sections 6.1–6.3, pp. 154–160.

`TopComb.OrientedMatroid.ofVectors ℝ v` is the oriented matroid of a finite family `v` of vectors. A
family `x` of points is replaced by the family of the vectors `(1, x i)`. The conformal order on
sign vectors is written `X ≤ₛ Y`: it says that `X i = Y i` whenever `X i ≠ 0`. Orthogonality of sign
vectors is written `X ⟂ₛ Y`.
-/

@[expose] public section

open TopComb TopComb.SignVector TopComb.OrientedMatroid

namespace LecturesOnPolytopes

variable {ι : Type*}

/-- The oriented matroid of a finite family of points: that of the vectors `(1, x i)`. -/
noncomputable def pointOrientedMatroid [Finite ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : ι → E) : OrientedMatroid ι :=
  ofVectors ℝ fun i => ((1 : ℝ), x i)

/-- **Definition 6.2, covectors** (p. 154). The signed covectors of a family of points are the sign
vectors of the values of affine functions on the points. -/
theorem definition_6_2_covectors [Finite ι] {E : Type*} [AddCommGroup E] [Module ℝ E] (x : ι → E)
    (Y : ι → SignType) :
    Y ∈ (pointOrientedMatroid x).covectors ↔
      ∃ (c : E →ₗ[ℝ] ℝ) (z : ℝ), ∀ i, SignType.sign (c (x i) - z) = Y i := by
  refine mem_covectors_ofVectors.trans ⟨fun ⟨f, hf⟩ => ?_, fun ⟨c, z, h⟩ => ?_⟩
  · refine ⟨f ∘ₗ LinearMap.inr ℝ ℝ E, -f (1, 0), fun i => ?_⟩
    rw [← hf, LinearMap.comp_apply, LinearMap.inr_apply, sub_neg_eq_add, ← map_add, Prod.mk_add_mk,
      zero_add, add_zero]
  · refine ⟨c ∘ₗ LinearMap.snd ℝ ℝ E - z • LinearMap.fst ℝ ℝ E, fun i => ?_⟩
    rw [← h]
    simp

/-- **Definition 6.2, cocircuits** (p. 154). The cocircuits of an oriented matroid, defined as the
minimal nonzero covectors in the conformal order, are the nonzero covectors of minimal support. -/
theorem definition_6_2_cocircuits [Finite ι] (M : OrientedMatroid ι) (Y : ι → SignType) :
    Y ∈ M.cocircuits ↔ Y ∈ M.covectors ∧ Y ≠ 0 ∧
      ∀ Z ∈ M.covectors, Z ≠ 0 → {i | Z i ≠ 0} ⊆ {i | Y i ≠ 0} → {i | Z i ≠ 0} = {i | Y i ≠ 0} := by
  constructor
  · refine fun hY => ⟨hY.1, hY.2.1, fun Z hZ hZ0 hsub => ?_⟩
    have hzeros : zeros Y ⊆ zeros Z := fun i hi => by_contra fun h => hsub h hi
    rcases eq_or_eq_neg_of_mem_cocircuits hY hZ hZ0 hzeros with rfl | rfl
    · rfl
    · ext i
      simp
  · rintro ⟨hY, hY0, h⟩
    refine ⟨hY, hY0, fun Z hZ hZ0 hZY => ?_⟩
    have hsub : {i | Z i ≠ 0} ⊆ {i | Y i ≠ 0} := fun i hi h' =>
      hi ((hZY i hi).trans h')
    have heq := h Z hZ hZ0 hsub
    exact hZY.eq_of_zeros_subset fun i hi => by_contra fun h' => heq.symm.subset h' hi

variable [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Acyclic vector configurations** (Section 6.2, p. 156). There is a linear functional that is
positive on all vectors of a finite family if and only if the family has no nonnegative linear
dependence except the trivial one. -/
theorem page_156_acyclic (v : ι → V) :
    (∃ c : V →ₗ[ℝ] ℝ, ∀ i, 0 < c (v i)) ↔
      ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i • v i = 0 → y = 0 := by
  have h1 : (∃ c : V →ₗ[ℝ] ℝ, ∀ i, 0 < c (v i)) ↔ (ofVectors ℝ v).IsAcyclic := by
    refine Iff.trans ?_ mem_covectors_ofVectors.symm
    simp only [Pi.one_apply, sign_eq_one_iff]
  rw [h1, isAcyclic_iff_vectors]
  constructor
  · intro h y hy hsum
    have := h _ (mem_vectors_ofVectors.2 ⟨y, hsum, fun _ => rfl⟩) fun i => sign_nonneg_iff.2 (hy i)
    exact funext fun i => sign_eq_zero_iff.1 (congrFun this i)
  · intro h Y hY hY0
    obtain ⟨y, hsum, hy⟩ := mem_vectors_ofVectors.1 hY
    have hy0 := h y (fun i => sign_nonneg_iff.1 ((hy i).symm ▸ hY0 i)) hsum
    exact funext fun i => by rw [← hy i, hy0, Pi.zero_apply, sign_zero, Pi.zero_apply]

/-- **Definition 6.5** (p. 158). The four families of sign vectors of a finite family of vectors:
the vectors are the signs of the linear dependences, the covectors are the signs of the values of
linear functionals, and the circuits and the cocircuits are the minimal elements among the nonzero
vectors and the nonzero covectors. -/
theorem definition_6_5 (v : ι → V) :
    (ofVectors ℝ v).vectors =
        {Y | ∃ y : ι → ℝ, ∑ i, y i • v i = 0 ∧ ∀ i, SignType.sign (y i) = Y i} ∧
      (ofVectors ℝ v).covectors =
        {Y | ∃ c : V →ₗ[ℝ] ℝ, ∀ i, SignType.sign (c (v i)) = Y i} ∧
      (∀ Y, Y ∈ (ofVectors ℝ v).circuits ↔ Y ∈ (ofVectors ℝ v).vectors ∧ Y ≠ 0 ∧
        ∀ Z ∈ (ofVectors ℝ v).vectors, Z ≠ 0 → Z ≤ₛ Y → Z = Y) ∧
      ∀ Y, Y ∈ (ofVectors ℝ v).cocircuits ↔ Y ∈ (ofVectors ℝ v).covectors ∧ Y ≠ 0 ∧
        ∀ Z ∈ (ofVectors ℝ v).covectors, Z ≠ 0 → Z ≤ₛ Y → Z = Y :=
  ⟨Set.ext fun _ => mem_vectors_ofVectors, Set.ext fun _ => mem_covectors_ofVectors,
    fun _ => Iff.rfl, fun _ => Iff.rfl⟩

omit [Fintype ι] in
/-- **Definition 6.6** (p. 160). Two sign vectors are orthogonal if and only if in each position one
of them is zero, or there are a position where they agree and are not zero and a position where they
are opposite and not zero. -/
theorem definition_6_6 (X Y : ι → SignType) :
    X ⟂ₛ Y ↔ (∀ i, X i = 0 ∨ Y i = 0) ∨
      ∃ i j, (X i = Y i ∧ X i ≠ 0) ∧ X j = -Y j ∧ X j ≠ 0 := by
  have h1 : ∀ a b : SignType, a * b = 1 ↔ a = b ∧ a ≠ 0 := by decide
  have h2 : ∀ a b : SignType, a * b = -1 ↔ a = -b ∧ a ≠ 0 := by decide
  have h3 : ∀ a b : SignType, a = 0 ∨ b = 0 ↔ a * b ≠ 1 ∧ a * b ≠ -1 := by decide
  constructor
  · intro h
    by_cases hp : ∃ i, X i * Y i = 1
    · obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := h.1 ⟨i, hi⟩
      exact Or.inr ⟨i, j, (h1 _ _).1 hi, (h2 _ _).1 hj⟩
    · exact Or.inl fun i => (h3 _ _).2 ⟨fun hi => hp ⟨i, hi⟩, fun hi => hp (h.2 ⟨i, hi⟩)⟩
  · rintro (h | ⟨i, j, hi, hj⟩)
    · exact ⟨fun ⟨i, hi⟩ => (((h3 _ _).1 (h i)).1 hi).elim,
        fun ⟨i, hi⟩ => (((h3 _ _).1 (h i)).2 hi).elim⟩
    · exact ⟨fun _ => ⟨j, (h2 _ _).2 hj⟩, fun _ => ⟨i, (h1 _ _).2 hi⟩⟩

omit [Fintype ι] in
/-- **The orthogonal family** (Definition 6.6, p. 160): the sign vectors that are orthogonal to all
elements of a set of sign vectors. -/
theorem definition_6_6_orthogonal (S : Set (ι → SignType)) :
    orthogonal S = {Y | ∀ X ∈ S, X ⟂ₛ Y} := rfl

end LecturesOnPolytopes
