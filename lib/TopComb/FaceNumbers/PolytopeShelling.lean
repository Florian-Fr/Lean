module

public import TopComb.FaceNumbers.LineShelling
public import TopComb.Polytope.BoundarySphere

/-!
# Boundary complexes of simplicial polytopes are shellable

H. Bruggesser and P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29 (1971),
197–205, for simplicial polytopes: the boundary complex of a simplicial polytope is shellable. The
polytope `P` may lie in a proper affine subspace; its dimension is `finrank ℝ (vectorSpan ℝ P)`.

* `TopComb.FaceNumbers.exists_facetFunctionals_boundaryComplex`: the functionals of the facets,
  normalized with respect to the barycenter of the vertices, and a generic vector.
* `TopComb.FaceNumbers.isShellable_boundaryComplex`: **the boundary complex is shellable**.
* `TopComb.FaceNumbers.hNumber_sub_eq_boundaryComplex`: the Dehn–Sommerville equations
  `h_{d-i} = h_i` for simplicial polytopes, from the shelling and its reverse.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.Polytope

namespace TopComb.FaceNumbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Set E} {d : ℕ}

/-- Every facet of the boundary complex has another facet across each ridge. -/
theorem exists_adjacent_facet (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) {σ : Finset E} (hσ : σ ∈ boundaryComplex P)
    (hc : σ.card = d + 1) {v : E} (hv : v ∈ σ) :
    ∃ τ ∈ boundaryComplex P, τ.card = d + 1 ∧ τ ≠ σ ∧ ∀ w ∈ σ, w ≠ v → w ∈ τ := by
  classical
  have hsph := isCombinatorialSphere_boundaryComplex hP hsimp (Nat.le_add_left 1 d) hd
  rw [Nat.add_sub_cancel] at hsph
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · obtain ⟨V, hV, hK⟩ := IsCombinatorialSphere.zero_iff.mp hsph
    rw [hK] at hσ ⊢
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc
    obtain rfl := Finset.mem_singleton.mp hv
    have hvV : v ∈ V := (mem_simplexBoundary.mp hσ).2.subset (Finset.mem_singleton_self v)
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_erase_of_mem hvV, hV] : (V.erase v).card = 1)
    have hwV : w ∈ V.erase v := hw ▸ Finset.mem_singleton_self w
    refine ⟨{w}, mem_simplexBoundary.mpr ⟨Finset.singleton_nonempty w, ?_⟩,
      Finset.card_singleton w, fun h => ?_, fun u hu hne => absurd (Finset.mem_singleton.mp hu) hne⟩
    · refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hwV), fun h => ?_⟩
      rw [← h, Finset.card_singleton] at hV
      omega
    · exact Finset.ne_of_mem_erase hwV (Finset.singleton_injective h)
  · have hcl := isClosedWeakPseudomanifold_iff.mp hsph.isClosedWeakPseudomanifold
    have hρc : (σ.erase v).card = d := by rw [Finset.card_erase_of_mem hv, hc]; rfl
    have hρ : (boundaryComplex P).IsRidge d (σ.erase v) :=
      isRidge_iff.mpr ⟨(boundaryComplex P).isRelLowerSet_faces hσ |>.2 (Finset.erase_subset v σ)
        (Finset.card_pos.mp (by omega)), hρc⟩
    have hnb := pseudomanifoldBoundary_eq_bot_iff.mp hcl.2 (σ.erase v)
    rw [isBoundaryRidge_iff_existsUnique] at hnb
    by_contra hcon
    push Not at hcon
    refine hnb ⟨hρ, σ, mem_incidentFacets_iff.mpr ⟨hσ, Finset.erase_subset v σ, hc⟩, fun τ hτ => ?_⟩
    obtain ⟨hτ, hsub, hτc⟩ := mem_incidentFacets_iff.mp hτ
    by_contra hne
    obtain ⟨w, hw, hwv, hwτ⟩ := hcon τ hτ hτc hne
    exact hwτ (hsub (Finset.mem_erase.mpr ⟨hwv, hw⟩))

/-- The facets of the boundary complex of a simplicial polytope of dimension `d + 1`. -/
abbrev FacetIndex (P : Set E) (d : ℕ) : Type _ :=
  {σ : Finset E // σ ∈ boundaryComplex P ∧ σ.card = d + 1}

omit [FiniteDimensional ℝ E] in
theorem finite_facetIndex (hP : Convex.IsPolytope P) (d : ℕ) : Finite (FacetIndex P d) :=
  ((finite_boundaryComplex hP).subset fun _ h => h.1 :
    {σ : Finset E | σ ∈ boundaryComplex P ∧ σ.card = d + 1}.Finite)

/-- The facets of a simplicial polytope of dimension `d + 1`, with the functionals that define them,
normalized with respect to a point `o` of the relative interior, and a generic vector. -/
theorem exists_facetFunctionals_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) :
    ∃ (o : E) (a : FacetIndex P d → E →ₗ[ℝ] ℝ) (c : E),
      FacetFunctionals d (fun σ : FacetIndex P d => σ.1) (fun v => v - o) a c := by
  classical
  have := finite_facetIndex hP d
  have hsph := isCombinatorialSphere_boundaryComplex hP hsimp (Nat.le_add_left 1 d) hd
  rw [Nat.add_sub_cancel] at hsph
  have hpure : (boundaryComplex P).IsPure d := (isClosedWeakPseudomanifold_iff.mp
    hsph.isClosedWeakPseudomanifold).1.isPure
  -- The barycenter of the vertices.
  set V := hP.extremePoints_finite.toFinset with hVdef
  have hV : ∀ v, v ∈ V ↔ v ∈ P.extremePoints ℝ := fun v => Set.Finite.mem_toFinset _
  have hVP : ∀ v ∈ V, v ∈ P := fun v hv => extremePoints_subset ((hV v).mp hv)
  have hPne : P.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, vectorSpan_empty, finrank_bot] at hd
    omega
  have hVne : V.Nonempty := by
    obtain ⟨v, hv, -⟩ := exists_vertex_of_isFace hP (Convex.isFace_self P) hPne
    exact ⟨v, (hV v).mpr hv⟩
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast hVne.card_pos
  set o : E := ∑ v ∈ V, (V.card : ℝ)⁻¹ • v with ho
  have hoP : o ∈ P := hP.convex.sum_mem (fun _ _ => (inv_pos.mpr hVpos).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hVpos.ne']) hVP
  -- The functional of a facet.
  have key : ∀ σ : FacetIndex P d, ∃ a : E →ₗ[ℝ] ℝ,
      (∀ v ∈ V, a (v - o) ≤ 1) ∧ ∀ v ∈ V, (a (v - o) = 1 ↔ v ∈ σ.1) := by
    rintro ⟨σ, ⟨hne, hσV, G, hG, hGP, hσG⟩, hc⟩
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨l, hl⟩ := hG ⟨v₀, hσG hv₀⟩
    have hle : ∀ v ∈ P, l v ≤ l v₀ := by
      have := hσG hv₀
      rw [hl] at this
      exact this.2
    have hGiff : ∀ v ∈ P, (l v = l v₀ ↔ v ∈ G) := by
      intro v hv
      rw [hl]
      exact ⟨fun h => ⟨hv, fun y hy => h ▸ hle y hy⟩,
        fun h => le_antisymm (hle v hv) (h.2 v₀ (hσG hv₀ |> hG.subset))⟩
    -- The vertices in `G` are those of `σ`.
    have hσiff : ∀ v ∈ V, (v ∈ G ↔ v ∈ σ) := by
      intro v hv
      refine ⟨fun hvG => ?_, fun h => hσG h⟩
      by_contra hvσ
      have hins : insert v σ ∈ boundaryComplex P := by
        refine ⟨Finset.insert_nonempty _ _, ?_, G, hG, hGP, ?_⟩
        · rw [Finset.coe_insert]
          exact Set.insert_subset ((hV v).mp hv) hσV
        · rw [Finset.coe_insert]
          exact Set.insert_subset hvG hσG
      have := hpure.card_le hins
      rw [Finset.card_insert_of_notMem hvσ] at this
      omega
    have ho_lt : l o < l v₀ := by
      obtain ⟨w, hw, hwG⟩ : ∃ w ∈ V, w ∉ G := by
        by_contra hcon
        push Not at hcon
        refine hGP (Set.Subset.antisymm hG.subset ?_)
        conv_lhs => rw [hP.convexHull_extremePoints]
        exact convexHull_min (fun v hv => hcon v ((hV v).mpr hv)) (hG.convex hP.convex)
      have hlt : ∑ v ∈ V, (V.card : ℝ)⁻¹ * l v < ∑ v ∈ V, (V.card : ℝ)⁻¹ * l v₀ := by
        refine Finset.sum_lt_sum
          (fun v hv => mul_le_mul_of_nonneg_left (hle v (hVP v hv)) (inv_pos.mpr hVpos).le)
          ⟨w, hw, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hle w (hVP w hw)) fun h =>
            hwG ((hGiff w (hVP w hw)).mp h)) (inv_pos.mpr hVpos)⟩
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hVpos.ne', one_mul] at hlt
      rw [ho, map_sum]
      simpa only [map_smul, smul_eq_mul] using hlt
    have hpos : 0 < l v₀ - l o := sub_pos.mpr ho_lt
    refine ⟨(l v₀ - l o)⁻¹ • l.toLinearMap, fun v hv => ?_, fun v hv => ?_⟩
    · change (l v₀ - l o)⁻¹ * l (v - o) ≤ 1
      rw [map_sub, inv_mul_le_iff₀ hpos, mul_one]
      linarith [hle v (hVP v hv)]
    · change (l v₀ - l o)⁻¹ * l (v - o) = 1 ↔ v ∈ σ
      rw [← hσiff v hv, ← hGiff v (hVP v hv), map_sub, inv_mul_eq_one₀ hpos.ne', eq_comm,
        sub_left_inj]
  choose a ha1 ha2 using key
  have hσV : ∀ σ : FacetIndex P d, ∀ v ∈ σ.1, v ∈ V := fun σ v hv => (hV v).mpr (σ.2.1.2.1 hv)
  -- The vertices of a facet span the direction of the polytope.
  have hspan : ∀ σ : FacetIndex P d,
      Submodule.span ℝ ((fun v => v - o) '' (σ.1 : Set E)) = vectorSpan ℝ P := by
    intro σ
    have hli : LinearIndependent ℝ fun v : σ.1 => (v : E) - o := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h1 : ∑ v, g v = 0 := by
        have := congrArg (a σ) hg
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [map_smul, (ha2 σ v (hσV σ v v.2)).mpr v.2, smul_eq_mul, mul_one]
      have h2 : ∑ v, g v • (v : E) = 0 := by
        simp only [smul_sub, Finset.sum_sub_distrib] at hg
        rwa [← Finset.sum_smul, h1, zero_smul, sub_zero] at hg
      have hind := (isFace_convexHull hP hsimp σ.2.1).2.2
      intro v
      exact (affineIndependent_iff.mp hind) Finset.univ g h1 h2 v (Finset.mem_univ v)
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      exact vsub_mem_vectorSpan ℝ (hVP v (hσV σ v hv)) hoP
    · have := finrank_span_eq_card hli
      rw [Fintype.card_coe, σ.2.2] at this
      refine Eq.trans ?_ (this.trans hd.symm)
      rw [Set.image_eq_range]
      rfl
  -- A generic vector.
  obtain ⟨c, hc, hgen⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (vectorSpan ℝ P)
    (fun ij : {ij : FacetIndex P d × FacetIndex P d // ij.1 ≠ ij.2} => a ij.1.1 - a ij.1.2) (by
      rintro ⟨⟨σ, τ⟩, hne⟩
      obtain ⟨v, hv, hvτ⟩ : ∃ v ∈ σ.1, v ∉ τ.1 := by
        by_contra hcon
        push Not at hcon
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hcon (by rw [σ.2.2, τ.2.2])))
      have hvV := hσV σ v hv
      refine ⟨v - o, vsub_mem_vectorSpan ℝ (hVP v hvV) hoP, ?_⟩
      change a σ (v - o) - a τ (v - o) ≠ 0
      rw [(ha2 σ v hvV).mpr hv]
      exact fun h => hvτ ((ha2 τ v hvV).mp (sub_eq_zero.mp h).symm))
  refine ⟨o, a, c, fun σ => σ.2.2, fun σ τ v hv => ha1 τ v (hσV σ v hv),
    fun σ τ v hv => ha2 τ v (hσV σ v hv), fun σ v hv => ?_, fun σ => by rw [hspan]; exact hc,
    fun σ τ h => ?_⟩
  · obtain ⟨τ, hτ, hτc, hne, hr⟩ := exists_adjacent_facet hP hsimp hd σ.2.1 σ.2.2 hv
    exact ⟨⟨τ, hτ, hτc⟩, fun h => hne (congrArg Subtype.val h), hr⟩
  · by_contra hne
    exact hgen ⟨(σ, τ), hne⟩ (sub_eq_zero.mpr h)

theorem mem_boundaryComplex_iff_exists_facet (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) (σ : Finset E) :
    σ ∈ boundaryComplex P ↔ σ.Nonempty ∧ ∃ τ : FacetIndex P d, σ ⊆ τ.1 := by
  classical
  have hsph := isCombinatorialSphere_boundaryComplex hP hsimp (Nat.le_add_left 1 d) hd
  rw [Nat.add_sub_cancel] at hsph
  constructor
  · intro h
    obtain ⟨τ, hτ, hs, hc⟩ := (isClosedWeakPseudomanifold_iff.mp
      hsph.isClosedWeakPseudomanifold).1.isPure.exists_coface h
    exact ⟨h.1, ⟨τ, hτ, hc⟩, hs⟩
  · rintro ⟨hne, τ, hs⟩
    exact ((boundaryComplex P).isRelLowerSet_faces τ.2.1).2 hs hne

/-- **Boundary complexes of simplicial polytopes are shellable** (H. Bruggesser and P. Mani, 1971).
If `P` is a simplicial polytope of dimension `d + 1`, its boundary complex is shellable of dimension
`d`. -/
theorem isShellable_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) : (boundaryComplex P).IsShellable d := by
  have := finite_facetIndex hP d
  have := Fintype.ofFinite (FacetIndex P d)
  obtain ⟨o, a, c, h⟩ := exists_facetFunctionals_boundaryComplex hP hsimp hd
  exact h.isShellable (mem_boundaryComplex_iff_exists_facet hP hsimp hd)

/-- The boundary complex of a polytope of positive dimension is not empty. -/
theorem boundaryComplex_ne_bot (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) : boundaryComplex P ≠ ⊥ := by
  classical
  have hsph := isCombinatorialSphere_boundaryComplex hP hsimp (Nat.le_add_left 1 d) hd
  exact hsph.ne_bot

/-- **The Dehn–Sommerville equations for simplicial polytopes**: `h_{d-i} = h_i` for the boundary
complex of a simplicial polytope of dimension `d`. (Stated for dimension `d + 1`.) -/
theorem hNumber_sub_eq_boundaryComplex (hP : Convex.IsPolytope P) (hsimp : IsSimplicial P)
    (hd : Module.finrank ℝ (vectorSpan ℝ P) = d + 1) {i : ℕ} (hi : i ≤ d + 1) :
    (boundaryComplex P).hNumber (d + 1) (d + 1 - i) = (boundaryComplex P).hNumber (d + 1) i := by
  have := finite_facetIndex hP d
  have := Fintype.ofFinite (FacetIndex P d)
  have hne : Nonempty (FacetIndex P d) := by
    by_contra hemp
    refine boundaryComplex_ne_bot hP hsimp hd (SetLike.ext fun σ => ⟨fun h => ?_, False.elim⟩)
    obtain ⟨-, τ, -⟩ := (mem_boundaryComplex_iff_exists_facet hP hsimp hd σ).mp h
    exact absurd ⟨τ⟩ hemp
  obtain ⟨o, a, c, h⟩ := exists_facetFunctionals_boundaryComplex hP hsimp hd
  exact h.hNumber_sub_eq (mem_boundaryComplex_iff_exists_facet hP hsimp hd) hi

end TopComb.FaceNumbers
