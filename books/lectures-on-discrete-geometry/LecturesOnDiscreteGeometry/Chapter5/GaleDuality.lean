module

public import TopComb.Convex.Gale
public import TopComb.Polytopes.GaleDiagrams
public import TopComb.Polytopes.GaleRadon

/-!
# Chapter 5: Values, dependences and the Gale transform

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.6, pp. 108–111.

`TopComb.Gale.IsGaleDual a g` says that the sequence `g` in `ℝ^q` is a Gale transform of the
sequence `a` of points in `ℝ^d` (see `page_108_gale_transform`). For a sequence `v` of vectors,
`TopComb.VectorConfiguration.values ℝ v` is the space `LinVal(v)` of the values of the linear
functions and `TopComb.VectorConfiguration.dependences ℝ v` is the space `LinDep(v)` of the linear
dependences. For a sequence `a` of points the spaces `AffVal(a)` and `AffDep(a)` are the spaces of
the vectors `(1, a i)`.
-/

public section

open Set Module TopComb.Gale TopComb.VectorConfiguration TopComb.Polytopes
open TopComb TopComb.OrientedMatroid

namespace LecturesOnDiscreteGeometry

variable {n d q : ℕ}

/-- **Spaces of values and of dependences** (p. 109). The vectors of the values of the affine
functions on a sequence of points and the affine dependences of the points form linear subspaces
`AffVal(a)` and `AffDep(a)` of `ℝ^n`; they are the spaces `LinVal` and `LinDep` of the lifted points
`(1, a_i)`. For a sequence `v` of vectors, `LinVal(v)` consists of the values of the linear
functions and `LinDep(v)` of the linear dependences. -/
theorem page_109_values {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    (∀ c, c ∈ values ℝ v ↔ ∃ f : E →ₗ[ℝ] ℝ, ∀ i, f (v i) = c i) ∧
      (∀ c, c ∈ dependences ℝ v ↔ ∑ i, c i • v i = 0) ∧
      (∀ c, c ∈ values ℝ (fun i => ((1 : ℝ), v i)) ↔ ∃ f : E →ᵃ[ℝ] ℝ, ∀ i, f (v i) = c i) ∧
      ∀ c, c ∈ dependences ℝ (fun i => ((1 : ℝ), v i)) ↔ ∑ i, c i = 0 ∧ ∑ i, c i • v i = 0 :=
  ⟨fun _ => mem_values, fun _ => mem_dependences, fun _ => mem_values_one_prod,
    fun _ => mem_dependences_one_prod⟩

/-- **Values and dependences are orthogonal** (p. 110). The space `LinDep(v)` is the orthogonal
complement of `LinVal(v)`, and conversely; for the vectors `(1, a_i)` this is the statement for
`AffDep(a)` and `AffVal(a)`. In particular each of the two spaces determines the other one. -/
theorem page_110_orthogonal {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E] (v : ι → E) :
    (∀ c, c ∈ dependences ℝ v ↔ ∀ u ∈ values ℝ v, ∑ i, c i * u i = 0) ∧
      ∀ u, u ∈ values ℝ v ↔ ∀ c ∈ dependences ℝ v, ∑ i, u i * c i = 0 := by
  refine ⟨fun c => ?_, fun u => ?_⟩
  · rw [← perp_values, mem_perp]
    rfl
  · rw [← perp_dependences, mem_perp]
    rfl

private theorem inner_eq_values (g : Fin n → Pt q) (c : Fin n → ℝ) :
    (∃ u : Pt q, ∀ i, inner ℝ (g i) u = c i) ↔ c ∈ values ℝ g := by
  rw [mem_values]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨(innerSL ℝ u).toLinearMap, fun i => by simpa [real_inner_comm] using hu i⟩
  · rintro ⟨f, hf⟩
    refine ⟨(InnerProductSpace.toDual ℝ (Pt q)).symm f.toContinuousLinearMap, fun i => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    exact hf i

private theorem linearIndependent_iff_span (g : Fin n → Pt q) :
    LinearIndependent ℝ (coordinateRows g) ↔ Submodule.span ℝ (range g) = ⊤ := by
  refine ⟨fun h => ?_, linearIndependent_coordinateRows_of_span g⟩
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu
  have h1 : ∀ i, inner ℝ (g i) u = 0 := fun i =>
    Submodule.mem_orthogonal _ _ |>.1 hu _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 := Fintype.linearIndependent_iff.1 h u.ofLp (by
    ext i
    simpa [PiLp.inner_apply] using h1 i)
  ext j
  exact h2 j

private theorem isGaleDual_iff (a : Fin n → Pt d) (g : Fin n → Pt q) :
    IsGaleDual a g ↔ Submodule.span ℝ (range g) = ⊤ ∧
      values ℝ g = dependences ℝ fun i => ((1 : ℝ), a i) := by
  have h1 : ∀ c : Fin n → ℝ, IsAffRel a c ↔ c ∈ dependences ℝ fun i => ((1 : ℝ), a i) := fun c =>
    mem_dependences_one_prod.symm
  constructor
  · intro h
    refine ⟨(linearIndependent_iff_span g).1 h.1, SetLike.ext fun c => ?_⟩
    rw [← inner_eq_values, ← h.affRel_iff_exists_inner, h1]
  · rintro ⟨h, h'⟩
    refine ⟨(linearIndependent_iff_span g).2 h, fun l => ?_⟩
    rw [h1, ← h', ← inner_eq_values, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨WithLp.toLp 2 c, fun i => by simp [PiLp.inner_apply]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u.ofLp, ?_⟩
      ext i
      simpa [PiLp.inner_apply] using hu i

/-- **Lemma 5.6.2** (p. 110). If `g` is a Gale transform of the sequence `a`, then
`LinVal(g) = AffDep(a)` and `LinDep(g) = AffVal(a)`. Conversely, `g` is a Gale transform of `a` if
it spans `ℝ^q` and has one of these two properties. -/
theorem lemma_5_6_2 {a : Fin n → Pt d} {g : Fin n → Pt q} :
    (IsGaleDual a g → values ℝ g = dependences ℝ (fun i => ((1 : ℝ), a i)) ∧
      dependences ℝ g = values ℝ fun i => ((1 : ℝ), a i)) ∧
    (IsGaleDual a g ↔ Submodule.span ℝ (range g) = ⊤ ∧
      values ℝ g = dependences ℝ fun i => ((1 : ℝ), a i)) ∧
    (IsGaleDual a g ↔ Submodule.span ℝ (range g) = ⊤ ∧
      dependences ℝ g = values ℝ fun i => ((1 : ℝ), a i)) := by
  have h := isGaleDual_iff a g
  have h' := dependences_eq_values_iff (K := ℝ) (v := g) (w := fun i => ((1 : ℝ), a i))
  exact ⟨fun hg => ⟨(h.1 hg).2, h'.2 (h.1 hg).2⟩, h, h.trans (and_congr_right fun _ => h'.symm)⟩

/-- **Observation 5.6.1(i)** (p. 108). The Gale transform is determined up to a linear isomorphism:
if `g` is a Gale transform of `a`, then the Gale transforms of `a` in `ℝ^q` are the sequences
`L g_1, …, L g_n`, where `L` is a linear automorphism of `ℝ^q`, and `L` is unique. -/
theorem observation_5_6_1_i {a : Fin n → Pt d} {g : Fin n → Pt q} (hg : IsGaleDual a g)
    (g' : Fin n → Pt q) :
    (IsGaleDual a g' ↔ ∃ L : Pt q ≃ₗ[ℝ] Pt q, ∀ i, g' i = L (g i)) ∧
      (IsGaleDual a g' → ∃! L : Pt q ≃ₗ[ℝ] Pt q, ∀ i, L (g i) = g' i) := by
  have h := (isGaleDual_iff a g).1 hg
  have h2 : IsGaleDual a g' → ∃! L : Pt q ≃ₗ[ℝ] Pt q, ∀ i, L (g i) = g' i := fun hg' =>
    have h' := (isGaleDual_iff a g').1 hg'
    existsUnique_linearEquiv h.1 h'.1 (h.2.trans h'.2.symm)
  refine ⟨⟨fun hg' => ?_, ?_⟩, h2⟩
  · obtain ⟨L, hL, -⟩ := h2 hg'
    exact ⟨L, fun i => (hL i).symm⟩
  · rintro ⟨L, hL⟩
    obtain rfl : g' = L.toLinearMap ∘ g := funext hL
    refine (isGaleDual_iff _ _).2 ⟨?_, (values_comp g L.injective).trans h.2⟩
    rw [range_comp, Submodule.span_image, h.1, Submodule.map_top, LinearEquiv.range]

private theorem affineSpan_eq_top_of_isGaleDual {a : Fin n → Pt d} {g : Fin n → Pt q}
    (hn : n = d + q + 1) (hg : IsGaleDual a g) : affineSpan ℝ (range a) = ⊤ := by
  have h := (isGaleDual_iff a g).1 hg
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine IsGaleDiagram.affineSpan_eq_top (isGaleDiagram_of_values_eq h.2) ?_
  rw [h.1, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Fintype.card_fin]
  omega

/-- **Observation 5.6.1(ii)** (p. 109). Let `n = d + q + 1`. A sequence `g` of `n` vectors in `ℝ^q`
is the Gale transform of a sequence that affinely spans `ℝ^d` if and only if it spans `ℝ^q` and
`g_1 + ⋯ + g_n = 0`. -/
theorem observation_5_6_1_ii (hn : n = d + q + 1) (g : Fin n → Pt q) :
    (∃ a : Fin n → Pt d, affineSpan ℝ (range a) = ⊤ ∧ IsGaleDual a g) ↔
      Submodule.span ℝ (range g) = ⊤ ∧ ∑ i, g i = 0 := by
  constructor
  · rintro ⟨a, -, h⟩
    refine ⟨((isGaleDual_iff a g).1 h).1, ?_⟩
    have h1 : (fun _ => 1 : Fin n → ℝ) ∈ dependences ℝ g := by
      rw [(lemma_5_6_2.1 h).2, mem_values_one_prod]
      exact ⟨AffineMap.const ℝ _ 1, fun _ => rfl⟩
    simpa [mem_dependences] using h1
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := exists_isGaleDual g h2 ((linearIndependent_iff_span g).2 h1) (by omega)
    obtain rfl : d = n - q - 1 := by omega
    exact ⟨a, affineSpan_eq_top_of_isGaleDual (by omega) ha, ha⟩

/-- **Observation 5.6.1(iii)** (p. 109). Let `g` be a sequence that spans `ℝ^q` and has the sum `0`.
If `b` is a Gale transform of `g`, where `g` is interpreted as a sequence of points, and `h` is a
Gale transform of `b` in `ℝ^q`, then `h` arises from `g` by a linear isomorphism. -/
theorem observation_5_6_1_iii {g h : Fin n → Pt q} {b : Fin n → Pt d}
    (hg : Submodule.span ℝ (range g) = ⊤) (h0 : ∑ i, g i = 0) (hb : IsGaleDual g b)
    (hh : IsGaleDual b h) : ∃ L : Pt q ≃ₗ[ℝ] Pt q, ∀ i, L (g i) = h i := by
  refine (existsUnique_linearEquiv hg ((isGaleDual_iff b h).1 hh).1 ?_).exists
  rw [(lemma_5_6_2.1 hh).1]
  ext c
  rw [mem_dependences_one_prod, ← mem_dependences, (lemma_5_6_2.1 hb).2, mem_values_one_prod,
    mem_values]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨?_, f.toAffineMap, hf⟩
    rw [← Finset.sum_congr rfl fun i _ => hf i, ← map_sum, h0, map_zero]
  · rintro ⟨h1, f, hf⟩
    refine ⟨f.linear, fun i => ?_⟩
    have h2 : ∀ x, f x = f.linear x + f 0 := fun x => by
      simpa using f.map_vadd 0 x
    have h3 : (n : ℝ) * f 0 = 0 := by
      have h4 : ∑ i, f (g i) = 0 := (Finset.sum_congr rfl fun i _ => hf i).trans h1
      rwa [Finset.sum_congr rfl fun i _ => h2 (g i), Finset.sum_add_distrib, ← map_sum, h0,
        map_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h4
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact i.elim0)
    rw [← hf i, h2, (mul_eq_zero.1 h3).resolve_left hn, add_zero]

/-- **Convex hulls and affine dependences** (p. 110). Let `I₁` and `I₂` be disjoint sets of indices.
The convex hulls of the points with indices in `I₁` and in `I₂` intersect if and only if there is an
affine dependence `α ≠ 0` with `{i | α_i > 0} ⊆ I₁` and `{i | α_i < 0} ⊆ I₂`. -/
theorem page_110_radon_partitions {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (a : ι → E) {I₁ I₂ : Set ι} (h : Disjoint I₁ I₂) :
    (convexHull ℝ (a '' I₁) ∩ convexHull ℝ (a '' I₂)).Nonempty ↔
      ∃ α ∈ dependences ℝ (fun i => ((1 : ℝ), a i)), α ≠ 0 ∧ {i | 0 < α i} ⊆ I₁ ∧
        {i | α i < 0} ⊆ I₂ := by
  refine (and_iff_right h).symm.trans ((isRadonPartition_iff_exists_vector h).trans ?_)
  constructor
  · rintro ⟨X, hX, h0, h1, h2⟩
    obtain ⟨c, hc, hcX⟩ := mem_vectors_pointMatroid.1 hX
    refine ⟨c, mem_dependences_one_prod.2 hc, ?_, fun i hi => h1 ?_, fun i hi => h2 ?_⟩
    · rintro rfl
      exact h0 (funext fun i => by simp [← hcX i])
    · exact (hcX i).symm.trans (sign_eq_one_iff.2 hi)
    · exact (hcX i).symm.trans (sign_eq_neg_one_iff.2 hi)
  · rintro ⟨c, hc, h0, h1, h2⟩
    refine ⟨fun i => SignType.sign (c i),
      mem_vectors_pointMatroid.2 ⟨c, mem_dependences_one_prod.1 hc, fun _ => rfl⟩, fun h' => h0 ?_,
      fun i hi => h1 (sign_eq_one_iff.1 hi), fun i hi => h2 (sign_eq_neg_one_iff.1 hi)⟩
    exact funext fun i => sign_eq_zero_iff.1 (congrFun h' i)

/-- **Vertices and affine dependences** (p. 110). A point `a_i` of a sequence is extremal, that is,
it is not in the convex hull of the points with the other indices, if and only if there is no affine
dependence `α` with `{j | α_j > 0} = {i}`. -/
theorem page_110_extremal {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
    (a : ι → E) (i : ι) :
    a i ∉ convexHull ℝ (a '' {i}ᶜ) ↔
      ¬∃ α ∈ dependences ℝ (fun j => ((1 : ℝ), a j)), {j | 0 < α j} = {i} := by
  have h := page_110_radon_partitions a (I₁ := {i}) (I₂ := {i}ᶜ) disjoint_compl_right
  rw [image_singleton, convexHull_singleton, singleton_inter_nonempty] at h
  rw [h, not_iff_not]
  constructor
  · rintro ⟨α, hα, h0, h1, -⟩
    refine ⟨α, hα, h1.antisymm (singleton_subset_iff.2 ?_)⟩
    by_contra hi
    have h2 : ∀ j ∈ Finset.univ, α j ≤ 0 := fun j _ => by
      by_contra hj
      obtain rfl : j = i := h1 (not_le.1 hj)
      exact hi (not_le.1 hj)
    exact h0 (funext fun j => (Finset.sum_eq_zero_iff_of_nonpos h2).1
      (mem_dependences_one_prod.1 hα).1 j (Finset.mem_univ j))
  · rintro ⟨α, hα, h1⟩
    have h2 : 0 < α i := h1.ge rfl
    refine ⟨α, hα, fun h0 => ?_, h1.le, fun j hj => ?_⟩
    · simp [h0] at h2
    · rintro rfl
      exact lt_asymm h2 hj

private theorem mem_covectors_iff {ι E : Type*} [Finite ι] [AddCommGroup E] [Module ℝ E]
    {a : ι → E} {X : ι → SignType} : X ∈ (pointMatroid a).covectors ↔
      ∃ c ∈ values ℝ (fun i => ((1 : ℝ), a i)), ∀ i, .sign (c i) = X i := by
  rw [mem_covectors_pointMatroid]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun i => f (a i), mem_values_one_prod.2 ⟨f, fun _ => rfl⟩, hf⟩
  · rintro ⟨c, hc, hX⟩
    obtain ⟨f, hf⟩ := mem_values_one_prod.1 hc
    exact ⟨f, fun i => by rw [hf, hX]⟩

/-- **Signs suffice** (pp. 110–111). For two sequences of points with the same index set the affine
dependences have the same sign vectors if and only if the values of the affine functions have the
same sign vectors. If this holds, then the sequences are combinatorially isomorphic: the same sets
of indices belong to the faces of the two convex hulls. -/
theorem page_111_signs {ι E E' : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (a : ι → E) (b : ι → E') :
    ({X : ι → SignType | ∃ α ∈ dependences ℝ (fun i => ((1 : ℝ), a i)), ∀ i, .sign (α i) = X i} =
        {X | ∃ α ∈ dependences ℝ (fun i => ((1 : ℝ), b i)), ∀ i, .sign (α i) = X i} ↔
      {X : ι → SignType | ∃ c ∈ values ℝ (fun i => ((1 : ℝ), a i)), ∀ i, .sign (c i) = X i} =
        {X | ∃ c ∈ values ℝ (fun i => ((1 : ℝ), b i)), ∀ i, .sign (c i) = X i}) ∧
    ({X : ι → SignType | ∃ c ∈ values ℝ (fun i => ((1 : ℝ), a i)), ∀ i, .sign (c i) = X i} =
        {X | ∃ c ∈ values ℝ (fun i => ((1 : ℝ), b i)), ∀ i, .sign (c i) = X i} →
      ∀ J : Set ι, (∃ F, Convex.IsFace (convexHull ℝ (range a)) F ∧ a ⁻¹' F = J) ↔
        ∃ F, Convex.IsFace (convexHull ℝ (range b)) F ∧ b ⁻¹' F = J) := by
  have h1 := vectors_ofVectors (K := ℝ) fun i => ((1 : ℝ), a i)
  have h2 := vectors_ofVectors (K := ℝ) fun i => ((1 : ℝ), b i)
  have h3 := covectors_ofVectors (K := ℝ) fun i => ((1 : ℝ), a i)
  have h4 := covectors_ofVectors (K := ℝ) fun i => ((1 : ℝ), b i)
  refine ⟨?_, fun h J => ?_⟩
  · change signs _ = signs _ ↔ signs _ = signs _
    rw [← h1, ← h2, ← h3, ← h4]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← orthogonal_vectors, h, orthogonal_vectors]
    · rw [OrientedMatroid.vectors, h, OrientedMatroid.vectors]
  · have h5 : pointMatroid a = pointMatroid b := OrientedMatroid.ext (by
      ext X
      rw [mem_covectors_iff, mem_covectors_iff]
      exact Set.ext_iff.1 h X)
    rw [← isFaceSet_pointMatroid_iff, ← isFaceSet_pointMatroid_iff, h5]

/-- **Positive multiples** (p. 112). If the vectors of a sequence `g` are multiplied by positive
numbers `t_i`, then the sets of the sign vectors of `LinVal` and of `LinDep` do not change. -/
theorem page_112_positive_multiples {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]
    (g : ι → W) {t : ι → ℝ} (ht : ∀ i, 0 < t i) (X : ι → SignType) :
    ((∃ c ∈ values ℝ (fun i => t i • g i), ∀ i, .sign (c i) = X i) ↔
        ∃ c ∈ values ℝ g, ∀ i, .sign (c i) = X i) ∧
      ((∃ c ∈ dependences ℝ (fun i => t i • g i), ∀ i, .sign (c i) = X i) ↔
        ∃ c ∈ dependences ℝ g, ∀ i, .sign (c i) = X i) := by
  have h := ofVectors_smul (K := ℝ) g ht
  constructor
  · exact Set.ext_iff.1 ((covectors_ofVectors _).symm.trans
      ((congrArg OrientedMatroid.covectors h).trans (covectors_ofVectors _))) X
  · exact Set.ext_iff.1 ((vectors_ofVectors _).symm.trans
      ((congrArg OrientedMatroid.vectors h).trans (vectors_ofVectors _))) X

end LecturesOnDiscreteGeometry
