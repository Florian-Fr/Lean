module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.PolyhedralSpaces.Simplices

/-!
# Simplicial complexes with given lengths of the edges

Let `K` be an abstract simplicial complex with the vertices `V`, and let `ℓ v w` be the length of
the edge between `v` and `w`. If each face of `K` has the edge lengths of a Euclidean simplex, then
the combinatorial scheme and the lengths of the edges determine a polyhedral metric on the
realization of `K`.

The Euclidean simplices are given by a family of affine bases `b t`, indexed by the isometry types.
A cell of the type `t` is an assignment of the vertices of the simplex to the vertices of a face
that preserves the lengths of the edges.

* `EdgeCell K ℓ b t`: the cells of the type `t`.
* `edgeAtlas K ℓ b h`: the atlas of the realization.
* `isSimplicial_edgeAtlas`: it describes a polyhedral space.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Section 3.2.1.
-/

@[expose] public section

open Set Filter Real TauCeti AbstractSimplicialComplex

namespace TopComb.PolyhedralSpaces

universe u

attribute [local instance] Classical.decEq

variable {V T : Type*} (K : AbstractSimplicialComplex V) (ℓ : V → V → ℝ) {X : T → Type u}
  [∀ t, NormedAddCommGroup (X t)] [∀ t, InnerProductSpace ℝ (X t)] {ι : T → Type*}
  [∀ t, Fintype (ι t)] (b : ∀ t, AffineBasis (ι t) ℝ (X t))

/-- A **cell of the type `t`**: a face of `K` with a numbering of its vertices by the vertices of
the Euclidean simplex `b t` that has the prescribed lengths of the edges. -/
structure EdgeCell (t : T) where
  /-- The vertex of `K` that corresponds to a vertex of the simplex. -/
  toFun : ι t → V
  injective : Function.Injective toFun
  image_mem : Finset.univ.image toFun ∈ K
  dist_eq : ∀ i j, dist (b t i) (b t j) = ℓ (toFun i) (toFun j)

variable {K ℓ b} {s t : T}

namespace EdgeCell

/-- The point of the realization with given barycentric coordinates in a cell. -/
noncomputable def coords (a : EdgeCell K ℓ b t) (p : X t) : V →₀ ℝ :=
  Finsupp.mapDomain a.toFun (Finsupp.equivFunOnFinite.symm fun i => (b t).coord i p)

theorem coords_apply (a : EdgeCell K ℓ b t) (p : X t) (i : ι t) :
    a.coords p (a.toFun i) = (b t).coord i p := by
  rw [coords, Finsupp.mapDomain_apply_of_injective a.injective]
  rfl

theorem coords_of_notMem (a : EdgeCell K ℓ b t) (p : X t) {v : V} (hv : v ∉ range a.toFun) :
    a.coords p v = 0 := Finsupp.mapDomain_of_notMem_range _ _ hv

theorem support_coords_subset (a : EdgeCell K ℓ b t) (p : X t) :
    ((a.coords p).support : Set V) ⊆ range a.toFun := fun v hv => by
  by_contra h
  exact Finsupp.mem_support_iff.1 hv (a.coords_of_notMem p h)

theorem coords_mem (a : EdgeCell K ℓ b t) {p : X t} (hp : p ∈ convexHull ℝ (range (b t))) :
    a.coords p ∈ (standardGeometricComplex K).space := by
  rw [(b t).convexHull_eq_nonneg_coord] at hp
  have hsum : ((a.coords p).sum fun _ r => r) = 1 := by
    rw [coords, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (b t).sum_coord_apply_eq_one p
  rw [mem_standardGeometricComplex_space_iff]
  refine ⟨fun v => ?_, hsum, ?_⟩
  · by_cases hv : v ∈ range a.toFun
    · obtain ⟨i, rfl⟩ := hv
      rw [coords_apply]
      exact hp i
    · exact (a.coords_of_notMem p hv).ge
  · refine K.isRelLowerSet_faces.mem_of_le a.image_mem (fun v hv => ?_) ?_
    · obtain ⟨i, rfl⟩ := a.support_coords_subset p hv
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · refine Finsupp.support_nonempty_iff.2 fun h => ?_
      rw [h, Finsupp.sum_zero_index] at hsum
      exact zero_ne_one hsum

/-- The square of the distance of two points of a cell by their coordinates and the lengths of the
edges. -/
theorem dist_sq (a : EdgeCell K ℓ b t) (p q : X t) {S : Finset V} (hS : range a.toFun ⊆ S) :
    dist p q ^ 2 = -(∑ v ∈ S, ∑ w ∈ S, (a.coords p v - a.coords q v) *
      (a.coords p w - a.coords q w) * ℓ v w ^ 2) / 2 := by
  have key (g : V → ℝ) (hg : ∀ v ∉ range a.toFun, g v = 0) :
      ∑ v ∈ S, g v = ∑ i, g (a.toFun i) := by
    rw [← Finset.sum_image (s := Finset.univ) (g := a.toFun) (f := g) a.injective.injOn]
    refine (Finset.sum_subset (fun v hv => ?_) fun v _ hv => hg v ?_).symm
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
      exact hS (mem_range_self i)
    · rintro ⟨i, rfl⟩
      exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [(b t).dist_sq_eq, key]
  · congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [key]
    · simp only [coords_apply, a.dist_eq]
    · intro v hv
      rw [a.coords_of_notMem p hv, a.coords_of_notMem q hv]
      ring
  · intro v hv
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [a.coords_of_notMem p hv, a.coords_of_notMem q hv]
    ring

/-- A point of the realization belongs to a cell if its support does. -/
theorem exists_coords_eq (a : EdgeCell K ℓ b t) {x : V →₀ ℝ}
    (hx : x ∈ (standardGeometricComplex K).space) (h : (x.support : Set V) ⊆ range a.toFun) :
    ∃ p ∈ convexHull ℝ (range (b t)), a.coords p = x := by
  rw [mem_standardGeometricComplex_space_iff] at hx
  obtain ⟨h0, h1, -⟩ := hx
  have hsum : ∑ i, x (a.toFun i) = 1 := by
    rw [← h1, Finsupp.sum, ← Finset.sum_image (s := Finset.univ) (g := a.toFun) (f := x)
      a.injective.injOn]
    refine (Finset.sum_subset (fun v hv => ?_) fun v _ hv => ?_).symm
    · obtain ⟨i, rfl⟩ := h hv
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exact Finsupp.notMem_support_iff.1 hv
  let p := Finset.univ.affineCombination ℝ (b t) fun i => x (a.toFun i)
  have hp (i : ι t) : (b t).coord i p = x (a.toFun i) :=
    (b t).coord_apply_combination_of_mem (Finset.mem_univ i) hsum
  refine ⟨p, ?_, Finsupp.ext fun v => ?_⟩
  · rw [(b t).convexHull_eq_nonneg_coord]
    exact fun i => (hp i).symm ▸ h0 _
  · by_cases hv : v ∈ range a.toFun
    · obtain ⟨i, rfl⟩ := hv
      rw [coords_apply, hp]
    · rw [a.coords_of_notMem p hv]
      exact (Finsupp.notMem_support_iff.1 fun h' => hv (h h')).symm

end EdgeCell

variable (K ℓ b) in
/-- **The polyhedral atlas of a simplicial complex with given lengths of the edges**: every face of
`K` has a numbering that identifies it with one of the Euclidean simplices `b t`. -/
noncomputable def edgeAtlas
    (h : ∀ σ ∈ K, ∃ (t : T) (a : EdgeCell K ℓ b t), (σ : Set V) = range a.toFun) :
    CellAtlas (Realization K) (fun t => convexHull ℝ (range (b t))) (EdgeCell K ℓ b) where
  chart a p := ⟨a.coords p, a.coords_mem p.2⟩
  exists_chart_eq x := by
    obtain ⟨t, a, ha⟩ := h _ (support_mem K x)
    obtain ⟨p, hp, hpx⟩ := a.exists_coords_eq x.2 ha.subset
    exact ⟨t, a, ⟨p, hp⟩, Subtype.ext hpx⟩
  dist_eq {s t a c p p' q q'} h1 h2 := by
    have h1 : a.coords p = c.coords q := congrArg Subtype.val h1
    have h2 : a.coords p' = c.coords q' := congrArg Subtype.val h2
    let S := Finset.univ.image a.toFun ∪ Finset.univ.image c.toFun
    have hd : dist (p : X s) p' ^ 2 = dist (q : X t) q' ^ 2 := by
      rw [a.dist_sq p p' (S := S) (by simp [S]), c.dist_sq q q' (S := S) (by simp [S]), h1, h2]
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hd

/-- The realization of a simplicial complex with given lengths of the edges is a polyhedral
space. -/
theorem isSimplicial_edgeAtlas
    (h : ∀ σ ∈ K, ∃ (t : T) (a : EdgeCell K ℓ b t), (σ : Set V) = range a.toFun) :
    (edgeAtlas K ℓ b h).IsSimplicial := by
  intro s t a c
  refine ⟨{i | a.toFun i ∈ range c.toFun}, ?_⟩
  ext p
  rw [(b s).mem_convexHull_image_iff]
  constructor
  · rintro ⟨x, ⟨hp, rfl⟩, q, ⟨hq, hx⟩⟩
    have hx : c.coords q = a.coords p := congrArg Subtype.val hx
    have hp' : p ∈ convexHull ℝ (range (b s)) := hp
    rw [(b s).convexHull_eq_nonneg_coord] at hp'
    refine ⟨hp', fun i hi => ?_⟩
    rw [← a.coords_apply, ← hx]
    exact c.coords_of_notMem q hi
  · rintro ⟨h0, h1⟩
    have hp : p ∈ convexHull ℝ (range (b s)) := by
      rw [(b s).convexHull_eq_nonneg_coord]
      exact h0
    obtain ⟨q, hq, hqx⟩ := c.exists_coords_eq (a.coords_mem hp) fun v hv => by
      obtain ⟨i, rfl⟩ := a.support_coords_subset p hv
      by_contra hi
      exact Finsupp.mem_support_iff.1 hv ((a.coords_apply p i).trans (h1 i hi))
    exact ⟨⟨a.coords p, a.coords_mem hp⟩, ⟨hp, rfl⟩, q, ⟨hq, Subtype.ext hqx⟩⟩

end TopComb.PolyhedralSpaces
