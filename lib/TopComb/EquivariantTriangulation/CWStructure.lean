module

public import TopComb.EquivariantTriangulation.Manifold
public import TopComb.EquivariantHomotopy.Suspension.RepresentationComplex
public import TopComb.GCW.SimplicialAction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

@[expose] public section

/-!
# `G`-CW structures on closed smooth manifolds with a finite group action

* `exists_realization_homeomorph`: the space of a finite geometric simplicial complex is
  homeomorphic to the realization of its vertex scheme, by the map that is affine on the simplices.
* `nonempty_gCWComplex_of_triangulation`: a space with an action of a discrete group and a finite
  equivariant triangulation, in which a vertex and its image under a group element lie in a common
  simplex only if they are equal, is a `G`-CW complex.
* `nonempty_gCWComplex_of_smooth`: a closed smooth manifold with a smooth action of a finite group
  is a `G`-CW complex.

## References

* T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.1.
* S. Illman, *Smooth equivariant triangulations of `G`-manifolds for `G` a finite group*, Ann. Acad.
  Sci. Fenn. 4 (1978).
-/

open Set Metric Geometry TauCeti Module Topology AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace TopComb.EquivariantTriangulation

universe u v w

section Realization

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type u}

/-- The vertex scheme of a geometric simplicial complex, for a labelling `p` of its vertices. -/
def vertexScheme (K : Geometry.SimplicialComplex ℝ E) (p : V ↪ E) (hp : ∀ v, {p v} ∈ K.faces) :
    AbstractSimplicialComplex V where
  faces := {σ | σ.map p ∈ K.faces}
  isRelLowerSet_faces := fun σ hσ => ⟨by
      have := K.nonempty_of_mem_faces hσ
      rwa [Finset.map_nonempty] at this, fun τ hτ hne =>
        K.down_closed hσ (Finset.map_subset_map.2 hτ) (Finset.map_nonempty.2 hne)⟩
  singleton_mem := fun v => by
    change Finset.map p {v} ∈ K.faces
    rw [Finset.map_singleton]
    exact hp v

/-- The space of a finite geometric simplicial complex is homeomorphic to the realization of its
vertex scheme, by the map that sends barycentric coordinates to the corresponding combination of the
vertices. -/
theorem exists_realization_homeomorph [Finite V] (K : Geometry.SimplicialComplex ℝ E) (p : V ↪ E)
    (hp : ∀ v, {p v} ∈ K.faces) (hp' : ∀ x, {x} ∈ K.faces → x ∈ range p) :
    ∃ e : (vertexScheme K p hp).Realization ≃ₜ K.space,
      ∀ x, (e x : E) = Finsupp.linearCombination ℝ p x.1 := by
  classical
  have := Fintype.ofFinite V
  set A := vertexScheme K p hp
  let Λ : (V →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ p
  have hΛ : ∀ σ : Finset V, Λ '' convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)) =
      convexHull ℝ (σ.map p : Set E) := by
    intro σ
    rw [Λ.image_convexHull, ← image_comp, Finset.coe_map]
    congr 1
    exact image_congr fun v _ => by simp [Λ]
  -- the vertices of a face are labelled
  have hface : ∀ s ∈ K.faces, ∃ σ : Finset V, σ.map p = s := by
    intro s hs
    refine ⟨Finset.univ.filter fun v => p v ∈ s, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx
      obtain ⟨v, rfl⟩ := hp' x (K.down_closed hs (Finset.singleton_subset_iff.2 hx)
        (Finset.singleton_nonempty x))
      exact ⟨v, hx, rfl⟩
  have hx : ∀ x : A.Realization, x.1.support ∈ A ∧
      x.1 ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (x.1.support : Set V)) := by
    intro x
    refine ⟨support_mem A x, ?_⟩
    have := mem_convexHull_carrier A x
    rwa [carrier_val, Finset.coe_image] at this
  have hmem : ∀ x : A.Realization, Λ x.1 ∈ K.space := fun x =>
    K.convexHull_subset_space (hx x).1 ((hΛ _).subset (mem_image_of_mem Λ (hx x).2))
  -- the map is injective on every simplex
  have hinjσ : ∀ σ ∈ A,
      InjOn Λ (convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V))) := by
    intro σ hσ x hx y hy hxy
    rw [mem_standardSimplex_iff] at hx hy
    have hind : AffineIndependent ℝ fun v : σ => p v :=
      (K.indep hσ).comp_embedding ⟨fun v : σ => (⟨p v, Finset.mem_map_of_mem p v.2⟩ :
        (σ.map p : Finset E)), fun a b h => Subtype.ext (p.injective (congrArg Subtype.val h))⟩
    have hsum : ∀ z : V →₀ ℝ, z.sum (fun _ r => r) = 1 → z.support ⊆ σ → ∑ v : σ, z v = 1 := by
      intro z hz hzσ
      rw [Finset.sum_coe_sort σ fun v => z v, ← hz]
      exact (Finsupp.sum_of_support_subset z hzσ (fun _ r => r) fun _ _ => rfl).symm
    have hlin : ∀ z : V →₀ ℝ, z.support ⊆ σ → ∑ v : σ, z v • p v = Λ z := by
      intro z hzσ
      rw [Finset.sum_coe_sort σ fun v => z v • p v]
      exact (Finsupp.sum_of_support_subset z hzσ (fun v r => r • p v)
        fun _ _ => zero_smul _ _).symm
    have h0 := affineIndependent_iff.1 hind Finset.univ (fun v => x v - y v)
      (by rw [Finset.sum_sub_distrib, hsum x hx.2.1 hx.2.2, hsum y hy.2.1 hy.2.2, sub_self])
      (by
        simp only [sub_smul]
        rw [Finset.sum_sub_distrib, hlin x hx.2.2, hlin y hy.2.2, hxy, sub_self])
    ext v
    by_cases hv : v ∈ σ
    · exact sub_eq_zero.1 (h0 ⟨v, hv⟩ (Finset.mem_univ _))
    · rw [Finsupp.notMem_support_iff.1 fun h => hv (hx.2.2 h),
        Finsupp.notMem_support_iff.1 fun h => hv (hy.2.2 h)]
  have hbij : Function.Bijective fun x : A.Realization => (⟨Λ x.1, hmem x⟩ : K.space) := by
    constructor
    · intro x y hxy
      have hxy' : Λ x.1 = Λ y.1 := congrArg Subtype.val hxy
      have h1 : Λ x.1 ∈ convexHull ℝ (((x.1.support ∩ y.1.support).map p : Finset E) : Set E) := by
        rw [Finset.map_inter, Finset.coe_inter]
        exact K.inter_subset_convexHull (hx x).1 (hx y).1
          ⟨(hΛ _).subset (mem_image_of_mem Λ (hx x).2),
            hxy' ▸ (hΛ _).subset (mem_image_of_mem Λ (hx y).2)⟩
      rw [← hΛ] at h1
      obtain ⟨z, hz, hzx⟩ := h1
      have h2 := hinjσ _ (hx x).1 (convexHull_mono (image_mono
        (Finset.coe_subset.2 Finset.inter_subset_left)) hz) (hx x).2 hzx
      have h3 := hinjσ _ (hx y).1 (convexHull_mono (image_mono
        (Finset.coe_subset.2 Finset.inter_subset_right)) hz) (hx y).2 (hzx.trans hxy')
      exact Subtype.ext (h2.symm.trans h3)
    · rintro ⟨y, hy⟩
      obtain ⟨s, hs, hys⟩ := K.mem_space_iff.1 hy
      obtain ⟨σ, rfl⟩ := hface s hs
      rw [← hΛ] at hys
      obtain ⟨x, hx, rfl⟩ := hys
      exact ⟨⟨x, mem_realization_iff.2 ⟨σ, hs, by rwa [Finset.coe_image]⟩⟩, rfl⟩
  have hcont : Continuous fun x : A.Realization => (⟨Λ x.1, hmem x⟩ : K.space) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : ∀ x : A.Realization, Λ x.1 = ∑ v, x.1 v • p v := fun x =>
      Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    simp only [h1]
    exact continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp (continuous_realization_coe A)).smul continuous_const
  have : CompactSpace A.Realization := A.compactSpace_realization_of_finite_faces (Set.toFinite _)
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij), fun _ => rfl⟩

end Realization

/-- **Equivariant triangulations are `G`-CW structures.** Let a discrete group `G` act by
homeomorphisms on a Hausdorff space `X`, let `K` be a finite geometric simplicial complex in a
representation `ρ` of `G` whose set of faces is invariant, and in which a vertex and its image under
a group element belong to a common face only if they are equal, and let `T` be an equivariant
homeomorphism from the space of `K` to `X`. Then `X` is a `G`-CW complex. -/
theorem nonempty_gCWComplex_of_triangulation {G : Type v} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Representation ℝ G E) {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hρ : ∀ g, ∀ s ∈ K.faces, ∃ t ∈ K.faces, (t : Set E) = ρ g '' s)
    (hr : ∀ g, ∀ s ∈ K.faces, ∀ v ∈ s, ρ g v ∈ s → ρ g v = v)
    {X : Type u} [TopologicalSpace X] [MulAction G X] (T : K.space ≃ₜ X)
    (hT : ∀ (g : G) (x y : K.space), (y : E) = ρ g x → T y = g • T x) :
    Nonempty (GCWComplex G (univ : Set X)) := by
  classical
  -- the vertices, labelled by a finite type in the universe of `X`
  have hfin : Finite {x : E // {x} ∈ K.faces} :=
    (hK.preimage (Finset.singleton_injective.injOn)).to_subtype
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin {x : E // {x} ∈ K.faces}
  let q' : ULift.{u} (Fin n) ≃ {x : E // {x} ∈ K.faces} := Equiv.ulift.trans q.symm
  let p : ULift.{u} (Fin n) ↪ E := q'.toEmbedding.trans (Function.Embedding.subtype _)
  have hp : ∀ v, {p v} ∈ K.faces := fun v => (q' v).2
  have hp' : ∀ x, {x} ∈ K.faces → x ∈ range p := fun x hx => ⟨q'.symm ⟨x, hx⟩, by simp [p]⟩
  obtain ⟨e, he⟩ := exists_realization_homeomorph K p hp hp'
  -- the action on the vertices
  have hvert : ∀ (g : G) (x : E), {x} ∈ K.faces → {ρ g x} ∈ K.faces := by
    intro g x hx
    obtain ⟨t, ht, hts⟩ := hρ g _ hx
    rw [Finset.coe_singleton, image_singleton, Finset.coe_eq_singleton] at hts
    rwa [← hts]
  let act : MulAction G {x : E // {x} ∈ K.faces} :=
    { smul := fun g x => ⟨ρ g x, hvert g x x.2⟩
      one_smul := fun x => Subtype.ext (by change ρ 1 (x : E) = x; rw [map_one]; rfl)
      mul_smul := fun g h x => Subtype.ext (by
        change ρ (g * h) (x : E) = ρ g (ρ h x); rw [map_mul]; rfl) }
  let act' : MulAction G (ULift.{u} (Fin n)) := q'.mulAction G
  have hpg : ∀ (g : G) v, p (g • v) = ρ g (p v) := fun g v => by
    change ((q' (q'.symm (g • q' v)) : {x : E // {x} ∈ K.faces}) : E) = _
    rw [q'.apply_symm_apply]
    rfl
  have hsimp : (vertexScheme K p hp).IsSimplicialAction G := ⟨fun g σ hσ => by
    obtain ⟨t, ht, hts⟩ := hρ g _ hσ
    have : (σ.map ⟨(g • ·), MulAction.injective g⟩).map p = t := by
      rw [← Finset.coe_inj, hts]
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, image_image, hpg]
    change (σ.map ⟨(g • ·), MulAction.injective g⟩).map p ∈ K.faces
    rwa [this]⟩
  let := (vertexScheme K p hp).realizationMulAction G
  obtain ⟨C⟩ := nonempty_gCWComplex_realization (vertexScheme K p hp) G fun g σ hσ hg v hv => by
    refine p.injective ?_
    rw [hpg]
    refine hr g _ hσ _ (Finset.mem_map_of_mem p hv) ?_
    rw [← hpg, ← hg]
    exact Finset.mem_map_of_mem p
      (Finset.mem_map_of_mem ⟨(g • ·), MulAction.injective g⟩ hv)
  have hequi : ∀ (g : G) x, (e.trans T) (g • x) = g • (e.trans T) x := by
    intro g x
    refine hT g (e x) (e (g • x)) ?_
    rw [he, he, realizationMulAction_smul_val, Finsupp.linearCombination_mapDomain,
      Finsupp.apply_linearCombination]
    congr 2
    funext v
    exact hpg g v
  exact ⟨(C.preimageHomeomorph (e.trans T).symm fun g x => (e.trans T).injective (by
    rw [Homeomorph.apply_symm_apply, hequi, Homeomorph.apply_symm_apply])).copy
      (by simp) (by simp)⟩

/-- **`G`-CW structures on closed smooth manifolds with a finite group action.** A closed smooth
manifold with a smooth action of a finite group `G` is a `G`-CW complex. -/
theorem nonempty_gCWComplex_of_smooth {G : Type v} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [MulAction G X]
    (hG : ∀ g : G, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun z : X => g • z) :
    Nonempty (GCWComplex G (univ : Set X)) := by
  have := Fintype.ofFinite G
  obtain ⟨m, K, T, hK, hf, hs, hr, hT⟩ := exists_equivariant_triangulation_closed hG
  refine nonempty_gCWComplex_of_triangulation (shiftRepresentation G (Fin m → ℝ)) hf hs hr T
    fun g x y hxy => ?_
  rw [← hT g x]
  exact congrArg T (Subtype.ext hxy)

end TopComb.EquivariantTriangulation
