module

public import LecturesOnDiscreteGeometry.Chapter5.GaleDuality
public import TopComb.Polytopes.FacetInequalities
public import TopComb.Polytopes.GaleAffineDiagrams
public import TopComb.Polytopes.GalePyramids
public import TopComb.Polytopes.SimplicialForms

/-!
# Chapter 5: The dictionaries of the Gale transform and of affine Gale diagrams

J. Matoušek, *Lectures on Discrete Geometry*, Section 5.6, pp. 111–113.

The notation is that of the module `Chapter5.GaleDuality`. A family of points lies in a common
hyperplane of `ℝ^d` if and only if it does not affinely span `ℝ^d`.
-/

@[expose] public section

open Set Module Convex Filter Topology
open TopComb.Gale TopComb.VectorConfiguration TopComb.Polytope TopComb.Polytopes

namespace LecturesOnDiscreteGeometry

variable {n d q : ℕ}

private theorem span_image_eq_top_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    {g : Fin n → W} (hg : Submodule.span ℝ (range g) = ⊤) (J : Set (Fin n)) :
    Submodule.span ℝ (g '' J) = ⊤ ↔ ∀ c ∈ values ℝ g, (∀ i ∈ J, c i = 0) → c = 0 := by
  constructor
  · intro h c hc h0
    obtain ⟨f, hf⟩ := mem_values.1 hc
    have h1 : f = 0 := LinearMap.ext_on h (g := 0) (by
      rintro _ ⟨i, hi, rfl⟩
      rw [hf, h0 i hi, LinearMap.zero_apply])
    exact funext fun i => by rw [← hf, h1]; rfl
  · intro h
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf0 (LinearMap.ext_on hg ?_)
    rintro _ ⟨i, rfl⟩
    exact congrFun (h _ (apply_mem_values g f) fun i hi =>
      hf (Submodule.subset_span ⟨i, hi, rfl⟩)) i

private theorem span_lift_eq_top_iff (a : Fin n → Pt d) (I : Set (Fin n)) :
    Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' I) = ⊤ ↔ affineSpan ℝ (a '' I) = ⊤ := by
  constructor
  · intro h
    refine eq_top_iff.2 fun p _ => mem_span_one_prod_iff.1 ?_
    rw [h]
    exact Submodule.mem_top
  · intro h
    have h1 : ∀ p : Pt d, ((1 : ℝ), p) ∈ Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' I) :=
      fun p => mem_span_one_prod_iff.2 (h ▸ AffineSubspace.mem_top ℝ _ p)
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have h2 := add_mem (Submodule.sub_mem _ (h1 x.2) (h1 0)) (Submodule.smul_mem _ x.1 (h1 0))
    convert h2 using 1
    ext <;> simp

/-- **Corollary 5.6.3(i)** (p. 111). Let `g` be a Gale transform of the points
`a_1, …, a_n` in `ℝ^d`. For a set `I` of `d + 1` indices, the points `a_i`, `i ∈ I`, lie in
a common hyperplane if and only if the vectors `g_j`, `j ∉ I`, lie in a common linear hyperplane. -/
theorem corollary_5_6_3_i {a : Fin n → Pt d} {g : Fin n → Pt q}
    (hg : IsGaleDual a g) {I : Finset (Fin n)} (hI : I.card = d + 1) :
    affineSpan ℝ (a '' I) ≠ ⊤ ↔ Submodule.span ℝ (g '' (I : Set (Fin n))ᶜ) ≠ ⊤ := by
  have hd : finrank ℝ (ℝ × Pt d) = d + 1 := by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have h1 : Submodule.span ℝ ((fun i => ((1 : ℝ), a i)) '' I) = ⊤ ↔
      LinearIndepOn ℝ (fun i => ((1 : ℝ), a i)) (I : Set (Fin n)) := by
    rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span, Set.finrank]
    rw [show range (fun i : (I : Set (Fin n)) => ((1 : ℝ), a i)) =
      (fun i => ((1 : ℝ), a i)) '' (I : Set (Fin n)) from (image_eq_range
        (fun i => ((1 : ℝ), a i)) (I : Set (Fin n))).symm]
    simp only [Finset.coe_sort_coe, Fintype.card_coe, hI]
    exact ⟨fun h => by rw [h, finrank_top, hd],
      fun h => Submodule.eq_top_of_finrank_eq (h.symm.trans hd.symm)⟩
  have h2 := lemma_5_6_2.1 hg
  have h3 := (lemma_5_6_2.2.1.1 hg).1
  rw [not_iff_not, ← span_lift_eq_top_iff, h1, linearIndepOn_finset_iff,
    span_image_eq_top_iff h3, h2.1]
  constructor
  · intro h c hc h0
    have h4 : ∀ i ∉ I, c i = 0 := fun i hi => h0 i (by simpa using hi)
    have h5 := h c (by
      rw [Finset.sum_subset I.subset_univ fun i _ hi => by rw [h4 i hi, zero_smul]]
      exact mem_dependences.1 hc)
    exact funext fun i => if hi : i ∈ I then h5 i hi else h4 i hi
  · classical
    intro h c hc i hi
    have h4 := h (fun i => if i ∈ I then c i else 0) (mem_dependences.2 (by
      simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using hc))
      fun j hj => ite_eq_right (by simpa using hj)
    simpa [hi] using congrFun h4 i

/-- **Corollary 5.6.3(ii)** (p. 111). Let `n = d + q + 1`, and let `g` be a Gale
transform in `ℝ^q` of the points `a_1, …, a_n` in `ℝ^d`. No `d + 1` of the points `a_i` lie in
a common hyperplane if and only if every `q = n - d - 1` of the vectors `g_j` span `ℝ^q`. -/
theorem corollary_5_6_3_ii (hn : n = d + q + 1) {a : Fin n → Pt d} {g : Fin n → Pt q}
    (hg : IsGaleDual a g) :
    (∀ I : Finset (Fin n), I.card = d + 1 → affineSpan ℝ (a '' I) = ⊤) ↔
      ∀ J : Finset (Fin n), J.card = q → Submodule.span ℝ (g '' J) = ⊤ := by
  classical
  have h : ∀ I : Finset (Fin n), I.card = d + 1 →
      (affineSpan ℝ (a '' I) = ⊤ ↔ Submodule.span ℝ (g '' (Iᶜ : Finset (Fin n))) = ⊤) := fun I hI =>
    by simpa using not_iff_not.1 (corollary_5_6_3_i hg hI)
  constructor
  · intro h1 J hJ
    have hJ' : (Jᶜ).card = d + 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    simpa using (h _ hJ').1 (h1 _ hJ')
  · intro h1 I hI
    exact (h I hI).2 (h1 _ (by rw [Finset.card_compl, Fintype.card_fin]; omega))

private theorem zero_mem_convexHull_image_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : Fin n → W) (S : Set (Fin n)) : (0 : W) ∈ convexHull ℝ (g '' S) ↔
      ∃ c ∈ dependences ℝ g, (∀ i, 0 ≤ c i) ∧ (∀ i ∉ S, c i = 0) ∧ c ≠ 0 := by
  classical
  have h := TopComb.Subdivisions.mem_convexHull_image_iff (a := g) (x := 0) (C := S.toFinset)
  rw [coe_toFinset] at h
  rw [h]
  constructor
  · rintro ⟨w, hw, hS⟩
    refine ⟨w, mem_dependences.2 hw.sum_smul, hw.nonneg, fun i hi => ?_, fun h0 => ?_⟩
    · by_contra h1
      exact hi (by simpa using hS i h1)
    · have h1 := hw.sum_eq
      simp [h0] at h1
  · rintro ⟨c, hc, hpos, hS, h0⟩
    have h1 : 0 < ∑ i, c i := by
      refine (Finset.sum_nonneg fun i _ => hpos i).lt_of_ne' fun h => h0 (funext fun i => ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hpos i).1 h i (Finset.mem_univ i)
    refine ⟨fun i => (∑ i, c i)⁻¹ * c i, ⟨fun i => mul_nonneg (inv_nonneg.2 h1.le) (hpos i),
      ?_, ?_⟩, fun i hi => ?_⟩
    · rw [← Finset.mul_sum, inv_mul_cancel₀ h1.ne']
    · simp only [mul_smul, ← Finset.smul_sum, mem_dependences.1 hc, smul_zero]
    · by_contra h2
      exact hi (by simp [hS i (by simpa using h2)])

private theorem exists_face_iff {a : Fin n → Pt d} {g : Fin n → Pt q} (hg : IsGaleDual a g)
    (I : Set (Fin n)) :
    (∃ F, IsFace (convexHull ℝ (range a)) F ∧ F ≠ convexHull ℝ (range a) ∧ ∀ i ∈ I, a i ∈ F) ↔
      (0 : Pt q) ∈ convexHull ℝ (g '' Iᶜ) := by
  have h := (lemma_5_6_2.1 hg).2
  rw [zero_mem_convexHull_image_iff, h]
  constructor
  · rintro ⟨F, hF, hFP, hI⟩
    have h1 : ∃ i, a i ∉ F := by
      by_contra! h1
      exact hFP (hF.subset.antisymm
        (convexHull_min (range_subset_iff.2 h1) (hF.convex (convex_convexHull ℝ _))))
    obtain ⟨i₀, hi₀⟩ := h1
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 1, mem_values_one_prod.2 ⟨AffineMap.const ℝ _ 1, fun _ => rfl⟩,
        fun _ => zero_le_one, fun i hi => (hI i (by simpa using hi)).elim,
        fun h0 => one_ne_zero (congrFun h0 i₀)⟩
    obtain ⟨l, c, hl, rfl⟩ := exists_functional_of_isFace hF hne
    have h2 : ∀ i, a i ∈ convexHull ℝ (range a) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    refine ⟨fun i => c - l (a i), mem_values_one_prod.2
      ⟨AffineMap.const ℝ _ c - l.toLinearMap.toAffineMap, fun _ => rfl⟩,
      fun i => sub_nonneg.2 (hl _ (h2 i)), fun i hi => ?_, fun h0 => hi₀ ⟨h2 i₀, ?_⟩⟩
    · exact sub_eq_zero.2 (hI i (by simpa using hi)).2.symm
    · exact (sub_eq_zero.1 (congrFun h0 i₀)).symm
  · rintro ⟨c, hc, hpos, hI, h0⟩
    obtain ⟨f, hf⟩ := mem_values_one_prod.1 hc
    have h1 := isFace_setOf_eq_zero (P := convexHull ℝ (range a)) 
      ⟨-f, (-f).continuous_of_finiteDimensional⟩ ?_
    · refine ⟨_, h1, fun h2 => h0 (funext fun i => ?_), fun i hi => ⟨?_, ?_⟩⟩
      · have h3 : a i ∈ convexHull ℝ (range a) := subset_convexHull ℝ _ ⟨i, rfl⟩
        rw [← h2] at h3
        simpa [hf] using h3.2
      · exact subset_convexHull ℝ _ ⟨i, rfl⟩
      · simpa [hf] using hI i (by simpa using hi)
    · intro x hx
      have h3 : convexHull ℝ (range a) ⊆ f ⁻¹' Ici 0 := convexHull_min (by
        rintro _ ⟨i, rfl⟩
        exact (hpos i).trans_eq (hf i).symm) ((convex_Ici 0).affine_preimage f)
      simpa using h3 hx

private theorem affineDim_eq {a : Fin n → Pt d} (ha : affineSpan ℝ (range a) = ⊤) :
    affineDim (convexHull ℝ (range a)) = d := by
  rw [affineDim, ← direction_affineSpan, affineSpan_convexHull, ha, AffineSubspace.direction_top,
    finrank_top, finrank_euclideanSpace_fin]

/-- **Corollary 5.6.3(iii)** (p. 111). Let the points `a_1, …, a_n` affinely span `ℝ^d`, `d ≥ 1`,
let `P` be their convex hull, and let `g` be a Gale transform.
1. The points `a_i`, `i ∈ I`, are contained in a common facet of `P` if and only if `0` is in the
convex hull of the vectors `g_j`, `j ∉ I`.
2. A set `J` is the set of all indices of the points on some face of `P` if and only if it is the
set of all indices or `0` is in the relative interior of the convex hull of the `g_j`, `j ∉ J`.
3. If `P` is simplicial and the `a_i` are in convex position, then a set `J` that does not contain
all indices spans a face of `P` if and only if `0` is in the convex hull of the `g_j`, `j ∉ J`. -/
theorem corollary_5_6_3_iii (hd : 1 ≤ d) {a : Fin n → Pt d} {g : Fin n → Pt q}
    (ha : affineSpan ℝ (range a) = ⊤) (hg : IsGaleDual a g) :
    (∀ I : Set (Fin n), (∃ F, IsFacet (convexHull ℝ (range a)) F ∧ ∀ i ∈ I, a i ∈ F) ↔
        0 ∈ convexHull ℝ (g '' Iᶜ)) ∧
      (∀ J : Set (Fin n), (∃ F, IsFace (convexHull ℝ (range a)) F ∧ a ⁻¹' F = J) ↔
        J = univ ∨ 0 ∈ intrinsicInterior ℝ (convexHull ℝ (g '' Jᶜ))) ∧
      (IsSimplicial (convexHull ℝ (range a)) → ConvexIndependent ℝ a → ∀ J : Set (Fin n), J ≠ univ →
        (IsFace (convexHull ℝ (range a)) (convexHull ℝ (a '' J)) ↔
          0 ∈ convexHull ℝ (g '' Jᶜ))) := by
  have hP := isPolytope_convexHull_range a
  have hd' : 1 ≤ affineDim (convexHull ℝ (range a)) := by rwa [affineDim_eq ha]
  have h1 : ∀ I : Set (Fin n), (∃ F, IsFacet (convexHull ℝ (range a)) F ∧ ∀ i ∈ I, a i ∈ F) ↔
      0 ∈ convexHull ℝ (g '' Iᶜ) := fun I => by
    rw [← exists_face_iff hg]
    constructor
    · rintro ⟨F, hF, hI⟩
      exact ⟨F, hF.1, hF.2.2.1, hI⟩
    · rintro ⟨F, hF, hFP, hI⟩
      obtain ⟨H, hH, hFH⟩ := (isFace_and_ne_iff_exists_facet hP hd').1 ⟨hF, hFP⟩
      exact ⟨H, hH, fun i hi => hFH.subset (hI i hi)⟩
  refine ⟨h1, fun J => ?_, fun hs hci J hJ => ?_⟩
  · rw [← isFaceSet_pointMatroid_iff,
      (isGaleDiagram_of_values_eq (lemma_5_6_2.1 hg).1).isFaceSet_iff_mem_intrinsicInterior]
  · rw [← h1]
    constructor
    · intro hF
      have hFP : convexHull ℝ (a '' J) ≠ convexHull ℝ (range a) := fun h => hJ (by
        refine eq_univ_of_forall fun i => (hci.mem_convexHull_iff J i).1 ?_
        rw [h]
        exact subset_convexHull ℝ _ ⟨i, rfl⟩)
      obtain ⟨H, hH, hFH⟩ := (isFace_and_ne_iff_exists_facet hP hd').1 ⟨hF, hFP⟩
      exact ⟨H, hH, fun i hi => hFH.subset (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)⟩
    · rintro ⟨H, hH, hJH⟩
      have hHs : IsSimplex H := by
        have h2 : IsSimplicial (convexHull ℝ (range a)) ↔ ∀ F, IsFacet (convexHull ℝ (range a)) F →
          IsSimplex F := (isSimplicial_tfae hP).out 1 2
        exact h2.1 hs H hH
      refine hH.1.trans hP (hHs.isFace_convexHull ?_)
      rintro _ ⟨i, hi, rfl⟩
      refine (mem_extremePoints_face hH.1).2 ⟨?_, hJH i hi⟩
      rw [(convexIndependent_iff_extremePoints.1 hci).2]
      exact ⟨i, rfl⟩

/-- **Corollary 5.6.3(iv)** (p. 111). The points `a_i` form a convex independent set if and only if
there is no oriented linear hyperplane that has exactly one of the vectors `g_j` of the Gale
transform on its positive side. -/
theorem corollary_5_6_3_iv {a : Fin n → Pt d} {g : Fin n → Pt q} (hg : IsGaleDual a g) :
    ConvexIndependent ℝ a ↔ ¬∃ (f : Pt q →ₗ[ℝ] ℝ) (i : Fin n), {j | 0 < f (g j)} = {i} := by
  have h1 : ConvexIndependent ℝ a ↔ ∀ i, a i ∉ convexHull ℝ (a '' {i}ᶜ) := by
    refine ⟨fun h i hi => (h.mem_convexHull_iff _ i).1 hi rfl, fun h => ?_⟩
    rw [convexIndependent_iff_notMem_convexHull_sdiff]
    exact fun i s hi => h i (convexHull_mono (image_mono (sdiff_subset_compl _ _)) hi)
  simp only [h1, page_110_extremal, ← (lemma_5_6_2.1 hg).1, mem_values]
  rw [← not_exists, not_iff_not]
  constructor
  · rintro ⟨i, c, ⟨f, hf⟩, hi⟩
    exact ⟨f, i, by simpa only [hf] using hi⟩
  · rintro ⟨f, i, hi⟩
    exact ⟨i, fun j => f (g j), ⟨f, fun _ => rfl⟩, hi⟩

/-- **Affine Gale diagrams** (p. 112). Let `g_1, …, g_n` be vectors in `ℝ^q`, and let `φ` be a
linear functional; the hyperplane `h = {x | φ x = 1}` does not pass through `0`. The points `b_i`
and the signs `σ_i` form an affine diagram of `g` in `h` if `b_i` is the point where the line of
`g_i` meets `h`, and `σ_i` is `1` if `b_i` lies on the same side of `0` as `g_i` and `-1` otherwise.
If `g` is the Gale transform of a sequence `a`, then this is an affine Gale diagram of `a`. -/
def IsAffineDiagram (φ : Pt q →ₗ[ℝ] ℝ) (g b : Fin n → Pt q) (σ : Fin n → SignType) : Prop :=
  ∀ i, φ (b i) = 1 ∧ σ i ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ g i = t • (σ i : ℝ) • b i

/-- The linear functional that agrees with an affine function on the hyperplane `φ = 1`. -/
private noncomputable def linearize (φ : Pt q →ₗ[ℝ] ℝ) (f : Pt q →ᵃ[ℝ] ℝ) : Pt q →ₗ[ℝ] ℝ :=
  f.linear + f 0 • φ

private theorem linearize_eq {φ : Pt q →ₗ[ℝ] ℝ} {f : Pt q →ᵃ[ℝ] ℝ} {x : Pt q} (hx : φ x = 1) :
    linearize φ f x = f x := by
  have h := f.map_vadd 0 x
  simpa [linearize, hx] using h.symm

private theorem linearize_apply {φ : Pt q →ₗ[ℝ] ℝ} {f : Pt q →ᵃ[ℝ] ℝ} {x y : Pt q} {s : SignType}
    {t : ℝ} (hx : φ x = 1) (hy : y = t • (s : ℝ) • x) : linearize φ f y = t * (s * f x) := by
  rw [hy, map_smul, map_smul, linearize_eq hx, smul_eq_mul, smul_eq_mul]

private theorem sum_eq_zero_of_isGaleDual {a : Fin n → Pt d} {g : Fin n → Pt q}
    (h : IsGaleDual a g) : ∑ i, g i = 0 := by
  have h1 : (fun _ => 1 : Fin n → ℝ) ∈ dependences ℝ g := by
    rw [(lemma_5_6_2.1 h).2, mem_values_one_prod]
    exact ⟨AffineMap.const ℝ _ 1, fun _ => rfl⟩
  simpa [mem_dependences] using h1

/-- **Existence and signs of affine Gale diagrams** (p. 112).
1. Every sequence of nonzero vectors has an affine diagram in some hyperplane `h`.
2. The sign vectors of `AffDep(b, σ)`, the set of all `α` with `∑ σ_i α_i b_i = 0` and
`∑ σ_i α_i = 0`, are those of `LinDep(g)`.
3. The sign vectors of `AffVal(b, σ)`, the set of all `(σ_1 f(b_1), …, σ_n f(b_n))` for affine
functions `f`, are those of `LinVal(g)`. -/
theorem page_112_affine_gale_diagrams (g : Fin n → Pt q) :
    ((∀ i, g i ≠ 0) → ∃ φ b σ, IsAffineDiagram φ g b σ) ∧
      ∀ φ b σ, IsAffineDiagram φ g b σ → ∀ X : Fin n → SignType,
        ((∃ α : Fin n → ℝ, (∑ i, (σ i * α i) • b i = 0 ∧ ∑ i, σ i * α i = 0) ∧
            ∀ i, .sign (α i) = X i) ↔ ∃ α ∈ dependences ℝ g, ∀ i, .sign (α i) = X i) ∧
          ((∃ f : Pt q →ᵃ[ℝ] ℝ, ∀ i, .sign (σ i * f (b i)) = X i) ↔
            ∃ c ∈ values ℝ g, ∀ i, .sign (c i) = X i) := by
  refine ⟨fun h0 => ?_, fun φ b σ hb X => ?_⟩
  · obtain ⟨φ, hφ⟩ := exists_dual_forall_apply_ne_zero (K := ℝ) g h0
    refine ⟨φ, fun i => (φ (g i))⁻¹ • g i, fun i => .sign (φ (g i)), fun i => ⟨?_, ?_,
      |φ (g i)|, abs_pos.2 (hφ i), ?_⟩⟩
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hφ i)]
    · exact sign_ne_zero.2 (hφ i)
    · rw [smul_smul, smul_smul, mul_comm |_|, sign_mul_abs, mul_inv_cancel₀ (hφ i), one_smul]
  · choose h1 h2 t ht hgt using hb
    have hs : ∀ (i : Fin n) (x : ℝ), SignType.sign (t i * x) = SignType.sign x := fun i x => by
      rw [sign_mul, sign_pos (ht i), one_mul]
    have hφ : ∀ α : Fin n → ℝ, ∑ i, (σ i * α i) • b i = 0 → ∑ i, σ i * α i = 0 := fun α h => by
      simpa [map_sum, h1] using congrArg φ h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨α, ⟨hα, -⟩, hX⟩
      refine ⟨fun i => (t i)⁻¹ * α i, mem_dependences.2 (Eq.trans ?_ hα), fun i => ?_⟩
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [hgt i, smul_smul, smul_smul]
        congr 1
        field_simp [(ht i).ne']
      · rw [← hX, ← hs i, mul_inv_cancel_left₀ (ht i).ne']
    · rintro ⟨α, hα, hX⟩
      have h3 : ∑ i, (σ i * (t i * α i)) • b i = 0 := by
        refine Eq.trans ?_ (mem_dependences.1 hα)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hgt i, smul_smul, smul_smul]
        congr 1
        ring
      exact ⟨fun i => t i * α i, ⟨h3, hφ _ h3⟩, fun i => by rw [hs, hX]⟩
    · rintro ⟨f, hf⟩
      exact ⟨fun i => linearize φ f (g i), apply_mem_values g _, fun i => by
        rw [← hf]
        exact (congrArg _ (linearize_apply (h1 i) (hgt i))).trans (hs i _)⟩
    · rintro ⟨c, hc, hX⟩
      obtain ⟨ψ, hψ⟩ := mem_values.1 hc
      refine ⟨ψ.toAffineMap, fun i => ?_⟩
      have h3 : ψ (g i) = t i * (σ i * ψ (b i)) := by
        rw [hgt i, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [← hX, ← hψ, h3, hs]
      rfl

/-- **Proposition 5.6.4** (p. 113). Let `(b, σ)` be an affine Gale diagram, in a hyperplane `h`, of
the points `a_1, …, a_n`, which affinely span `ℝ^d`, `d ≥ 1`.
1. The points `a_i`, `i ∈ I`, lie in a common facet of the convex hull if and only if the convex
hulls of `{b_j | j ∉ I, σ_j = 1}` and of `{b_j | j ∉ I, σ_j = -1}` intersect.
2. Let `h` have dimension at least one. The points `a_i` are in convex position if and only if for
every oriented hyperplane in `h` the number of the positive points `b_j` on its positive side plus
the number of the negative points `b_j` on its negative side is at least two. The oriented
hyperplanes are given by the affine functions that are not constant on `h`. -/
theorem proposition_5_6_4 (hd : 1 ≤ d) {a : Fin n → Pt d} {g b : Fin n → Pt q}
    (ha : affineSpan ℝ (range a) = ⊤) (hg : IsGaleDual a g) {φ : Pt q →ₗ[ℝ] ℝ}
    {σ : Fin n → SignType} (hb : IsAffineDiagram φ g b σ) :
    (∀ I : Set (Fin n), (∃ F, IsFacet (convexHull ℝ (range a)) F ∧ ∀ i ∈ I, a i ∈ F) ↔
        (convexHull ℝ (b '' {j | j ∉ I ∧ σ j = 1}) ∩
          convexHull ℝ (b '' {j | j ∉ I ∧ σ j = -1})).Nonempty) ∧
      (2 ≤ q → (ConvexIndependent ℝ a ↔ ∀ f : Pt q →ᵃ[ℝ] ℝ,
        (∃ x y, φ x = 1 ∧ φ y = 1 ∧ f x ≠ f y) →
          2 ≤ {j | σ j = 1 ∧ 0 < f (b j)}.ncard + {j | σ j = -1 ∧ f (b j) < 0}.ncard)) := by
  choose h1 h2 t ht hgt using hb
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    have := h2 i
    revert this
    cases σ i <;> decide
  refine ⟨fun I => ?_, fun hq => ?_⟩
  · have hdis : Disjoint {j | j ∉ I ∧ σ j = 1} {j | j ∉ I ∧ σ j = -1} :=
      disjoint_left.2 fun j hj hj' => absurd (hj.2.symm.trans hj'.2) (by decide)
    rw [(corollary_5_6_3_iii hd ha hg).1, page_110_radon_partitions b hdis,
      zero_mem_convexHull_image_iff]
    constructor
    · rintro ⟨c, hc, hpos, hI, h0⟩
      have h3 : ∑ i, (σ i * (t i * c i)) • b i = 0 := by
        refine Eq.trans ?_ (mem_dependences.1 hc)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hgt i, smul_smul, smul_smul]
        congr 1
        ring
      have h4 : ∀ i, c i ≠ 0 → i ∉ I ∧ 0 < t i * c i := fun i hi =>
        ⟨fun h => hi (hI i (by simpa using h)), mul_pos (ht i) ((hpos i).lt_of_ne' hi)⟩
      refine ⟨fun i => σ i * (t i * c i), mem_dependences_one_prod.2 ⟨?_, h3⟩, fun h => h0 ?_,
        fun i hi => ?_, fun i hi => ?_⟩
      · simpa [map_sum, h1] using congrArg φ h3
      · refine funext fun i => ?_
        by_contra hi
        have h6 := congrFun h i
        have h7 : c i ≠ 0 := hi
        rcases hσ i with h5 | h5 <;> simp [h5, (ht i).ne', h7] at h6
      · have hc0 : c i ≠ 0 := fun h => by simp [h] at hi
        refine ⟨(h4 i hc0).1, (hσ i).resolve_right fun h5 => ?_⟩
        simp only [mem_ofPred_eq, h5, SignType.coe_neg_one] at hi
        linarith [(h4 i hc0).2]
      · have hc0 : c i ≠ 0 := fun h => by simp [h] at hi
        refine ⟨(h4 i hc0).1, (hσ i).resolve_left fun h5 => ?_⟩
        simp only [mem_ofPred_eq, h5, SignType.coe_one] at hi
        linarith [(h4 i hc0).2]
    · rintro ⟨α, hα, h0, hp, hm⟩
      have h3 : ∀ i, 0 ≤ (σ i : ℝ) * α i := fun i => by
        rcases lt_trichotomy (α i) 0 with h | h | h
        · rw [(hm h).2, SignType.coe_neg_one]
          linarith
        · rw [h, mul_zero]
        · rw [(hp h).2, SignType.coe_one]
          linarith
      refine ⟨fun i => (t i)⁻¹ * (σ i * α i), mem_dependences.2 ?_,
        fun i => mul_nonneg (inv_nonneg.2 (ht i).le) (h3 i), fun i hi => ?_, fun h => h0 ?_⟩
      · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (mem_dependences_one_prod.1 hα).2
        have h4 := (ht i).ne'
        rw [hgt i, smul_smul, smul_smul]
        congr 1
        rcases hσ i with h5 | h5 <;> rw [h5] <;> simp <;> field_simp
      · have h4 : α i = 0 := le_antisymm (not_lt.1 fun h => (hp h).1 (by simpa using hi))
          (not_lt.1 fun h => (hm h).1 (by simpa using hi))
        simp [h4]
      · refine funext fun i => ?_
        have h4 := congrFun h i
        rcases hσ i with h5 | h5 <;> simpa [h5, (ht i).ne'] using h4
  · have hcard : ∀ f : Pt q →ᵃ[ℝ] ℝ,
        {j | σ j = 1 ∧ 0 < f (b j)}.ncard + {j | σ j = -1 ∧ f (b j) < 0}.ncard =
          {j | 0 < linearize φ f (g j)}.ncard := fun f => by
      have hdis : Disjoint {j | σ j = 1 ∧ 0 < f (b j)} {j | σ j = -1 ∧ f (b j) < 0} :=
        disjoint_left.2 fun j hj hj' => absurd (hj.1.symm.trans hj'.1) (by decide)
      rw [← ncard_union_eq hdis (toFinite _) (toFinite _)]
      congr 1
      ext j
      simp only [mem_union, mem_ofPred_eq, linearize_apply (h1 j) (hgt j),
        mul_pos_iff_of_pos_left (ht j)]
      rcases hσ j with h5 | h5 <;> simp [h5]
    simp only [hcard, corollary_5_6_3_iv hg]
    constructor
    · rintro h f ⟨x, y, hx, hy, hxy⟩
      have h3 : {j | 0 < linearize φ f (g j)}.ncard ≠ 0 := fun h0 => hxy ?_
      · have h4 : {j | 0 < linearize φ f (g j)}.ncard ≠ 1 := fun h5 => by
          obtain ⟨i, hi⟩ := ncard_eq_one.1 h5
          exact h ⟨_, i, hi⟩
        omega
      · rw [ncard_eq_zero (toFinite _)] at h0
        have h5 : ∀ j ∈ Finset.univ, linearize φ f (g j) ≤ 0 := fun j _ => not_lt.1 fun hj =>
          (h0 ▸ (show j ∈ {j | 0 < linearize φ f (g j)} from hj) : j ∈ (∅ : Set (Fin n)))
        have h6 : ∑ j, linearize φ f (g j) = 0 := by
          rw [← map_sum, sum_eq_zero_of_isGaleDual hg, map_zero]
        have h7 : linearize φ f = 0 := LinearMap.ext_on (lemma_5_6_2.2.1.1 hg).1 (by
          rintro _ ⟨j, rfl⟩
          exact (Finset.sum_eq_zero_iff_of_nonpos h5).1 h6 j (Finset.mem_univ j))
        have h8 : ∀ z, φ z = 1 → f z = 0 := fun z hz => by
          rw [← linearize_eq hz, h7, LinearMap.zero_apply]
        rw [h8 x hx, h8 y hy]
    · rintro h ⟨ψ, i, hi⟩
      have h3 : ∀ ψ' : Pt q →ₗ[ℝ] ℝ, linearize φ ψ'.toAffineMap = ψ' := fun ψ' => by
        ext x
        simp [linearize]
      have h4 : ∀ ψ' : Pt q →ₗ[ℝ] ℝ, {j | 0 < ψ' (g j)} = {i} → ∀ x y, φ x = 1 → φ y = 1 →
          ψ' x = ψ' y := fun ψ' hψ x y hx hy => by
        by_contra hxy
        have := h ψ'.toAffineMap ⟨x, y, hx, hy, hxy⟩
        rw [h3, hψ, ncard_singleton] at this
        omega
      have h5 : ∀ j, ψ (g j) ≠ 0 := fun j hj => by
        have h6 : 0 < ψ (g i) := hi.ge rfl
        have h7 := h4 ψ hi (b i) (b j) (h1 i) (h1 j)
        rw [hgt j, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hj
        rw [hgt i, map_smul, map_smul, h7] at h6
        rcases hσ j with h8 | h8 <;> simp [h8, (ht j).ne'] at hj <;> simp [hj] at h6
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
        (LinearMap.ker_ne_bot_of_finrank_lt (f := φ) (by
          rw [finrank_self, finrank_euclideanSpace_fin]
          omega))
      have h6 : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ∀ j, 0 < ψ (g j) + ε * inner ℝ v (g j) ↔ 0 < ψ (g j) := by
        refine nhdsWithin_le_nhds (eventually_all.2 fun j => ?_)
        have h7 : Tendsto (fun ε : ℝ => ψ (g j) + ε * inner ℝ v (g j)) (𝓝 0) (𝓝 (ψ (g j))) := by
          have : Continuous fun ε : ℝ => ψ (g j) + ε * inner ℝ v (g j) := by fun_prop
          simpa using this.tendsto 0
        rcases (h5 j).lt_or_gt with h8 | h8
        · filter_upwards [h7.eventually (gt_mem_nhds h8)] with ε hε
          exact iff_of_false hε.not_gt h8.not_gt
        · filter_upwards [h7.eventually (lt_mem_nhds h8)] with ε hε
          exact iff_of_true hε h8
      obtain ⟨ε, h7, hε⟩ := (h6.and self_mem_nhdsWithin).exists
      have h8 := h4 (ψ + ε • (innerSL ℝ v).toLinearMap) (by
        rw [← hi]
        ext j
        exact h7 j) (b i) (b i + v) (h1 i) (by rw [map_add, h1, LinearMap.mem_ker.1 hv, add_zero])
      have h9 := h4 ψ hi (b i) (b i + v) (h1 i) (by
        rw [map_add, h1, LinearMap.mem_ker.1 hv, add_zero])
      have h10 : ε * inner ℝ v v = 0 := by
        rw [map_add, left_eq_add] at h8 h9
        simpa [h9] using h8
      exact (mul_ne_zero hε (inner_self_ne_zero.2 hv0)) h10

/-- **Special points** (p. 113). The vector `g_i` of the Gale transform is zero if and only if `a_i`
is not in the affine hull of the other points of the sequence. -/
theorem page_113_special_points {a : Fin n → Pt d} {g : Fin n → Pt q} (hg : IsGaleDual a g)
    (i : Fin n) : g i = 0 ↔ a i ∉ affineSpan ℝ (a '' {i}ᶜ) :=
  (isGaleDiagram_of_values_eq (lemma_5_6_2.1 hg).1).eq_zero_iff

end LecturesOnDiscreteGeometry
