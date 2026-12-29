module

public import TopComb.Polytope.PolyhedralComplex
public import TopComb.Polytopes.VertexStarShellings
public import TopComb.Shelling.Partitionable

/-!
# Shellings between the stars of two vertices that span no edge

Let `u` and `v` be vertices of a simplicial polytope `P` such that the segment `uv` is not an edge.
A line close to the line through `u` and `v` gives a shelling of the boundary complex in which the
facets that contain `v` come first and the facets that contain `u` come last.

* `TopComb.LinkInequalities.isFacePartition_link`: a partition of the faces of a complex into
  intervals gives partitions of the links of the vertices.
* `TopComb.LinkInequalities.exists_facetFunctionals_of_nonedge`: the shelling.
* `TopComb.LinkInequalities.coeff_link_add_link_le`: **the h-polynomials satisfy
  `h(link v) + X h(link u) ≤ h(∂P)`**, coefficient by coefficient;
* `TopComb.LinkInequalities.link_add_link_eq_iff`: **equality holds if and only if every facet
  contains `u` or `v`**.

This is Lemma 4.1 in M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Polytope
  TopComb.FaceNumbers TopComb.Polytopes Polynomial

namespace TopComb.LinkInequalities

/-! ### Partitions of links -/

section Partitions

variable {ι J : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}
  {F R : J → Finset ι}

/-- A partition of the faces of `K` into the intervals `[R j, F j]` gives a partition of the faces
of the link of a vertex `v` into the intervals `[R j \ {v}, F j \ {v}]`, one for each facet `F j`
that contains `v`. -/
theorem isFacePartition_link (h : IsFacePartition K (d + 1) F R) {v : ι} (hv : {v} ∈ K) :
    IsFacePartition (link K {v}) d (fun j : {j // v ∈ F j} => (F j.1).erase v)
      fun j => (R j.1).erase v where
  card_eq j := by rw [card_erase_of_mem j.2, h.card_eq, Nat.add_sub_cancel]
  mem j := by
    rcases ((F j.1).erase v).eq_empty_or_nonempty with h0 | h0
    · exact .inl h0
    · have h1 : F j.1 ∈ K := (h.mem j.1).resolve_left fun h2 => by simpa [h2] using j.2
      refine .inr (mem_link.2 ⟨(K.isRelLowerSet_faces h1).2 (erase_subset _ _) h0, by simp, ?_⟩)
      rwa [union_comm, ← insert_eq, insert_erase j.2]
  subset j := erase_subset_erase _ (h.subset _)
  existsUnique σ hσ := by
    have h1 : v ∉ σ ∧ insert v σ ∈ K := by
      rcases hσ with rfl | hσ
      · exact ⟨notMem_empty v, by simpa using hv⟩
      · obtain ⟨-, h2, h3⟩ := mem_link.1 hσ
        exact ⟨by simpa using h2, by rwa [union_comm, ← insert_eq] at h3⟩
    have h2 (j : J) (hj : v ∈ F j) : (R j).erase v ⊆ σ ∧ σ ⊆ (F j).erase v ↔
        R j ⊆ insert v σ ∧ insert v σ ⊆ F j := by
      rw [subset_insert_iff, insert_subset_iff, and_iff_right hj, subset_erase, and_iff_left h1.1]
    obtain ⟨j, hj, hu⟩ := h.existsUnique _ (.inr h1.2)
    have hjv : v ∈ F j := hj.2 (mem_insert_self _ _)
    exact ⟨⟨j, hjv⟩, (h2 j hjv).2 hj, fun i hi => Subtype.ext (hu i.1 ((h2 i.1 i.2).1 hi))⟩

/-- Let the faces of a complex be partitioned into the intervals `[R j, F j]` such that `v ∉ R j`
if `v ∈ F j`, and `u ∈ R j` if `u ∈ F j`, and no facet contains `u` and `v`. Then the facets that
contain neither `u` nor `v` describe the difference `h(K) - h(link v) - X h(link u)`. -/
theorem hPolynomial_eq_link_add_link [Fintype J] (h : IsFacePartition K (d + 1) F R) {u v : ι}
    (hv : {v} ∈ K) (hu : {u} ∈ K) (hvR : ∀ j, v ∈ F j → v ∉ R j) (huR : ∀ j, u ∈ F j → u ∈ R j)
    (huv : ∀ j, v ∈ F j → u ∉ F j) :
    K.hPolynomial (d + 1) =
      (link K {v}).hPolynomial d + Polynomial.X * (link K {u}).hPolynomial d +
        ∑ j with v ∉ F j ∧ u ∉ F j, Polynomial.X ^ #(R j) := by
  classical
  have h1 : (link K {v}).hPolynomial d = ∑ j with v ∈ F j, Polynomial.X ^ #(R j) := by
    rw [(isFacePartition_link h hv).hPolynomial_eq,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Finset.sum_congr rfl fun j _ => by rw [erase_eq_of_notMem (hvR j.1 j.2)]
  have h2 : Polynomial.X * (link K {u}).hPolynomial d =
      ∑ j with u ∈ F j, Polynomial.X ^ #(R j) := by
    rw [(isFacePartition_link h hu).hPolynomial_eq, Finset.mul_sum,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Finset.sum_congr rfl fun j _ => by rw [← pow_succ', card_erase_add_one (huR j.1 j.2)]
  rw [h1, h2, h.hPolynomial_eq, ← Finset.sum_filter_add_sum_filter_not univ fun j => v ∈ F j,
    ← Finset.sum_filter_add_sum_filter_not (univ.filter fun j => v ∉ F j) fun j => u ∈ F j,
    filter_filter, filter_filter, ← add_assoc]
  congr 3
  exact Finset.filter_congr fun j _ => ⟨fun h => h.2, fun h => ⟨fun h' => huv j h' h, h⟩⟩

omit [DecidableEq ι] in
theorem coeff_sum_X_pow (S : Finset J) (k : ℕ) :
    (∑ j ∈ S, (Polynomial.X : ℤ[X]) ^ #(R j)).coeff k = #{j ∈ S | #(R j) = k} := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]

end Partitions

/-! ### The shelling -/

section Polytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ} {u v : E}

open Convex Set in
/-- **A shelling from the star of `v` to the star of `u`.** Let `u` and `v` be vertices of a
simplicial polytope such that `uv` is not an edge. There are normalized functionals of the facets
and a generic vector whose line shelling begins with the facets that contain `v` and ends with the
facets that contain `u`. -/
theorem exists_facetFunctionals_of_nonedge [DecidableEq E] (hP : IsPolytope P)
    (hsimp : IsSimplicial P)
    (hd : affineDim P = d + 1) (hu : u ∈ P.extremePoints ℝ) (hv : v ∈ P.extremePoints ℝ)
    (huv : {u, v} ∉ boundaryComplex P) :
    ∃ (o : E) (a : FacetIndex P d → E →ₗ[ℝ] ℝ) (c : E),
      FacetFunctionals d (fun σ : FacetIndex P d => σ.1) (fun w => w - o) a c ∧
      (∀ σ τ : FacetIndex P d, v ∈ σ.1 → v ∉ τ.1 → a τ c < a σ c) ∧
      ∀ σ τ : FacetIndex P d, u ∈ σ.1 → u ∉ τ.1 → a σ c < a τ c := by
  classical
  have := finite_facetIndex hP d
  -- the midpoint of `u` and `v` is a relative interior point
  set x₀ : E := (2 : ℝ)⁻¹ • u + (2 : ℝ)⁻¹ • v with hx₀def
  have hx₀P : x₀ ∈ P := hP.convex hu.1 hv.1 (by norm_num) (by norm_num) (by norm_num)
  have hx₀ : x₀ ∈ intrinsicInterior ℝ P := by
    refine (mem_intrinsicInterior_iff hP hx₀P).2 fun G hG hxG => ?_
    by_contra hGP
    have h1 : (1 - (2 : ℝ)⁻¹) • u + (2 : ℝ)⁻¹ • v ∈ G := by
      rwa [show (1 - (2 : ℝ)⁻¹) = 2⁻¹ by norm_num]
    refine huv ⟨Finset.insert_nonempty _ _, ?_, G, hG, hGP, ?_⟩
    · simpa [Set.insert_subset_iff] using ⟨hu, hv⟩
    · simpa [Set.insert_subset_iff] using
        ⟨hG.mem_left_of_open_combo hu.1 hv.1 ⟨by norm_num, by norm_num⟩ h1,
          hG.mem_right_of_open_combo hu.1 hv.1 ⟨by norm_num, by norm_num⟩ h1⟩
  -- the facets as elements of the face lattice, and their functionals
  have hfac : ∀ σ : FacetIndex P d, ∃ F : FaceLattice P, F.1 = convexHull ℝ (σ.1 : Set E) ∧
      F ⋖ ⊤ := by
    intro σ
    obtain ⟨h1, h2, h3⟩ := isFace_convexHull hP hsimp σ.2.1
    refine ⟨⟨_, h1⟩, rfl, covBy_top_iff.2 ((isCoatom_iff_isFacet hP (by omega)).2 ?_)⟩
    refine ⟨h1, (Finset.coe_nonempty.2 σ.2.1.1).convexHull, h2, ?_⟩
    rw [affineDim_def, finrank_vectorSpan_convexHull h3 σ.2.2, hd]
  choose Φ hΦ hΦc using hfac
  choose f hf using fun σ => exists_isNormalizedAt hP hx₀ (hΦc σ)
  have hmemσ : ∀ (σ : FacetIndex P d), ∀ w ∈ P.extremePoints ℝ, (w ∈ (Φ σ).1 ↔ w ∈ σ.1) := by
    intro σ w hw
    rw [hΦ σ]
    have h := extremePoints_inter_convexHull hP σ.2.1
    exact ⟨fun h1 => Finset.mem_coe.1 (h ▸ ⟨hw, h1⟩), fun h1 => subset_convexHull ℝ _ h1⟩
  have hf1 : ∀ (σ : FacetIndex P d), ∀ w ∈ P.extremePoints ℝ, (f σ (w - x₀) = 1 ↔ w ∈ σ.1) := by
    intro σ w hw
    rw [(hf σ).apply_eq_one_iff hw.1, hmemσ σ w hw]
  have hΦinj : Function.Injective Φ := fun σ τ h => by
    refine Subtype.ext (Finset.coe_injective ?_)
    rw [← extremePoints_inter_convexHull hP σ.2.1, ← extremePoints_inter_convexHull hP τ.2.1,
      ← hΦ, ← hΦ, h]
  have hspan : ∀ σ : FacetIndex P d,
      Submodule.span ℝ ((fun w => w - x₀) '' (σ.1 : Set E)) = vectorSpan ℝ P := by
    intro σ
    have hli : LinearIndependent ℝ fun w : σ.1 => (w : E) - x₀ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : ∑ w, g w = 0 := by
        have := congrArg (f σ) hg
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [map_smul, (hf1 σ w (σ.2.1.2.1 w.2)).2 w.2, smul_eq_mul, mul_one]
      have h2 : ∑ w, g w • (w : E) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib] at hg
        rwa [← Finset.sum_smul, h1, zero_smul, sub_zero] at hg
      exact fun w => (affineIndependent_iff.1 (isFace_convexHull hP hsimp σ.2.1).2.2)
        Finset.univ g h1 h2 w (Finset.mem_univ w)
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact vsub_mem_vectorSpan ℝ (σ.2.1.2.1 hw).1 hx₀P
    · have := finrank_span_eq_card hli
      rw [Fintype.card_coe, σ.2.2] at this
      refine Eq.trans ?_ (this.trans hd.symm)
      rw [image_eq_range]
      rfl
  -- a generic direction close to `v - x₀`
  let U : Set E := {c | ∀ σ τ : FacetIndex P d, f τ (v - x₀) < f σ (v - x₀) → f τ c < f σ c}
  have hU : U ∈ nhds (v - x₀) := by
    have h1 : ∀ᶠ c in nhds (v - x₀), ∀ σ τ : FacetIndex P d,
        f τ (v - x₀) < f σ (v - x₀) → f τ c < f σ c := by
      rw [Filter.eventually_all]
      intro σ
      rw [Filter.eventually_all]
      intro τ
      by_cases h : f τ (v - x₀) < f σ (v - x₀)
      · filter_upwards [(f τ).continuous.continuousAt.eventually_lt
          (f σ).continuous.continuousAt h] with c hc using fun _ => hc
      · exact Filter.Eventually.of_forall fun c h' => absurd h' h
    exact h1
  obtain ⟨c, hcU, hc, l, hl, -⟩ := exists_isLineShelling hP hx₀
    (AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ P hv.1)
      (subset_affineSpan ℝ P hx₀P)) hU
  have hlt : ∀ σ τ : FacetIndex P d, σ ≠ τ → f τ c < f σ c ∨ f σ c < f τ c := by
    intro σ τ hne
    have h1 : l.Pairwise fun F G : FaceLattice P => ∀ f g : StrongDual ℝ E,
        IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c < f c ∨ f c < g c :=
      hl.2.2.imp fun h f g hf hg => Or.inl (h f g hf hg)
    have hsymm : Std.Symm fun F G : FaceLattice P => ∀ f g : StrongDual ℝ E,
        IsNormalizedAt P x₀ F.1 f → IsNormalizedAt P x₀ G.1 g → g c < f c ∨ f c < g c :=
      ⟨fun F G h f g hf hg => (h g f hg hf).symm⟩
    exact h1.forall ((hl.2.1 (Φ σ)).2 (hΦc σ)) ((hl.2.1 (Φ τ)).2 (hΦc τ))
      (hΦinj.ne hne) _ _ (hf σ) (hf τ)
  have hneg : ∀ σ, f σ (v - x₀) = -f σ (u - x₀) := fun σ => by
    rw [← map_neg]
    congr 1
    rw [hx₀def]
    module
  refine ⟨x₀, fun σ => (f σ).toLinearMap, c, ⟨fun σ => σ.2.2,
    fun σ τ w hw => (hf τ).1 w (σ.2.1.2.1 hw).1, fun σ τ w hw => hf1 τ w (σ.2.1.2.1 hw),
    fun σ w hw => ?_, fun σ => ?_, fun σ τ h => ?_⟩, fun σ τ hσ hτ => hcU σ τ ?_,
    fun σ τ hσ hτ => hcU τ σ ?_⟩
  · obtain ⟨τ, hτ, hτc, hne, hr⟩ := exists_adjacent_facet hP hsimp hd σ.2.1 σ.2.2 hw
    exact ⟨⟨τ, hτ, hτc⟩, fun h => hne (congrArg Subtype.val h), hr⟩
  · rw [hspan, ← direction_affineSpan]
    exact hc
  · by_contra hne
    have h' : f σ c = f τ c := h
    rcases hlt σ τ hne with h1 | h1
    · exact h1.ne h'.symm
    · exact h1.ne h'
  · rw [(hf1 σ v hv).2 hσ]
    exact lt_of_le_of_ne ((hf τ).1 v hv.1) fun h => hτ ((hf1 τ v hv).1 h)
  · rw [hneg, hneg, neg_lt_neg_iff, (hf1 σ u hu).2 hσ]
    exact lt_of_le_of_ne ((hf τ).1 u hu.1) fun h => hτ ((hf1 τ u hu).1 h)

/-- The h-polynomial of the boundary complex and the links of two vertices that span no edge: the
difference is a sum of powers of `X`, one for each facet that contains neither `u` nor `v`. -/
theorem exists_hPolynomial_eq_link_add_link [DecidableEq E] (hP : Convex.IsPolytope P)
    (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hu : {u} ∈ boundaryComplex P) (hv : {v} ∈ boundaryComplex P)
    (huv : {u, v} ∉ boundaryComplex P) :
    ∃ (m : ℕ) (F R : Fin m → Finset E),
      (∀ σ : Finset E, σ ∈ boundaryComplex P ∧ #σ = d + 1 ↔ ∃ j, F j = σ) ∧
      (boundaryComplex P).hPolynomial (d + 1) = (link (boundaryComplex P) {v}).hPolynomial d +
        Polynomial.X * (link (boundaryComplex P) {u}).hPolynomial d +
        ∑ j with v ∉ F j ∧ u ∉ F j, Polynomial.X ^ #(R j) := by
  classical
  have := finite_facetIndex hP d
  have := Fintype.ofFinite (FacetIndex P d)
  have hext : ∀ w, {w} ∈ boundaryComplex P → w ∈ P.extremePoints ℝ := fun w hw => by
    simpa using hw.2.1
  obtain ⟨o, a, c, h, hav, hau⟩ :=
    exists_facetFunctionals_of_nonedge hP hsimp hd (hext u hu) (hext v hv) huv
  obtain ⟨e, he⟩ := FacetFunctionals.exists_strictAnti h.injective
  set F : Fin (Fintype.card (FacetIndex P d)) → Finset E := fun i => (e i).1 with hF
  have hK : boundaryComplex P = ofFacets F := SetLike.ext fun σ => by
    rw [mem_boundaryComplex_iff_exists_facet hP hsimp hd, mem_ofFacets_iff]
    exact and_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ⟨e.symm j, by simpa [hF] using hj⟩,
      fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  have hm : 0 < Fintype.card (FacetIndex P d) := by
    obtain ⟨-, τ, -⟩ := (mem_boundaryComplex_iff_exists_facet hP hsimp hd _).1 hu
    exact Fintype.card_pos_iff.2 ⟨τ⟩
  have hsh : IsShellingOrder d F := h.isShellingOrder he
  have hpart := isFacePartition_restrictionSet hm hsh
  rw [← hK] at hpart
  have hR : ∀ i w, w ∈ restrictionSet F i ↔ w ∈ F i ∧
      ∃ k, a (e i) c < a k c ∧ ∀ x ∈ F i, x ≠ w → x ∈ k.1 := fun i w =>
    FacetFunctionals.mem_restrictionSet_iff (F := fun σ : FacetIndex P d => σ.1) he
  -- a facet that contains all but one of the vertices of another facet
  have hne : ∀ i w k, a (e i) c < a k c → w ∈ F i → (∀ x ∈ F i, x ≠ w → x ∈ k.1) →
      w ∉ k.1 := by
    intro i w k hk hw hr hwk
    have h1 : F i ⊆ k.1 := fun x hx => by
      by_cases hxw : x = w
      · exact hxw ▸ hwk
      · exact hr x hx hxw
    have h2 : e i = k := Subtype.ext (Finset.eq_of_subset_of_card_le h1 (by
      rw [(e i).2.2, k.2.2]))
    exact absurd hk (h2 ▸ lt_irrefl _)
  refine ⟨_, F, restrictionSet F, fun σ => ⟨fun hσ => ⟨e.symm ⟨σ, hσ⟩, by simp [hF]⟩, ?_⟩,
    hPolynomial_eq_link_add_link hpart hv hu (fun i hi hiR => ?_) (fun i hi => ?_)
      fun i h1 h2 => ?_⟩
  · rintro ⟨i, rfl⟩
    exact (e i).2
  · obtain ⟨-, k, hk, hr⟩ := (hR i v).1 hiR
    exact lt_asymm hk (hav _ _ hi (hne i v k hk hi hr))
  · obtain ⟨k, hk, hr⟩ := h.exists_ridge (e i) u hi
    refine (hR i u).2 ⟨hi, k, hau _ _ hi fun hu' => hk ?_, hr⟩
    refine Subtype.ext (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by
      rw [(e i).2.2, k.2.2])).symm
    by_cases hxw : x = u
    · exact hxw ▸ hu'
    · exact hr x hx hxw
  · refine huv (((boundaryComplex P).isRelLowerSet_faces (e i).2.1).2 ?_ (insert_nonempty _ _))
    exact insert_subset h2 (singleton_subset_iff.2 h1)

/-- **The shelling inequality for two vertices that span no edge.** Let `u` and `v` be vertices of a
simplicial polytope `P` of dimension `d + 1` such that `uv` is not an edge. Then
`h(link v) + X h(link u) ≤ h(∂P)` holds for each coefficient. This is a part of Lemma 4.1 in
M. Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem coeff_link_add_link_le [DecidableEq E] (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hu : {u} ∈ boundaryComplex P) (hv : {v} ∈ boundaryComplex P)
    (huv : {u, v} ∉ boundaryComplex P) (k : ℕ) :
    ((link (boundaryComplex P) {v}).hPolynomial d +
      Polynomial.X * (link (boundaryComplex P) {u}).hPolynomial d).coeff k ≤
        ((boundaryComplex P).hPolynomial (d + 1)).coeff k := by
  obtain ⟨m, F, R, -, h⟩ := exists_hPolynomial_eq_link_add_link hP hsimp hd hu hv huv
  rw [h, Polynomial.coeff_add _ (∑ j with v ∉ F j ∧ u ∉ F j, _), coeff_sum_X_pow]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

/-- **Equality in the shelling inequality** holds if and only if every facet contains `u` or `v`,
that is, the boundary complex is a suspension over `u` and `v`. This is a part of Lemma 4.1 in M.
Chudnovsky, E. Nevo, *Induced equators in flag spheres*, arXiv:1908.08727. -/
theorem link_add_link_eq_iff [DecidableEq E] (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Convex.affineDim P = d + 1) (hu : {u} ∈ boundaryComplex P) (hv : {v} ∈ boundaryComplex P)
    (huv : {u, v} ∉ boundaryComplex P) :
    (link (boundaryComplex P) {v}).hPolynomial d +
      Polynomial.X * (link (boundaryComplex P) {u}).hPolynomial d =
        (boundaryComplex P).hPolynomial (d + 1) ↔
      ∀ σ ∈ boundaryComplex P, #σ = d + 1 → u ∈ σ ∨ v ∈ σ := by
  obtain ⟨m, F, R, hF, h⟩ := exists_hPolynomial_eq_link_add_link hP hsimp hd hu hv huv
  rw [h, left_eq_add]
  constructor
  · intro h0 σ hσ hc
    obtain ⟨j, rfl⟩ := (hF σ).1 ⟨hσ, hc⟩
    by_contra hj
    push Not at hj
    have h1 := congrArg (fun p : ℤ[X] => p.coeff #(R j)) h0
    simp only [coeff_sum_X_pow, Polynomial.coeff_zero, Nat.cast_eq_zero, card_eq_zero] at h1
    exact notMem_empty j (h1 ▸ mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hj.2, hj.1⟩, rfl⟩)
  · intro h0
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := (hF (F j)).2 ⟨j, rfl⟩
    have h2 := h0 _ h1.1 h1.2
    have h3 := (mem_filter.1 hj).2
    tauto

end Polytope

end TopComb.LinkInequalities
