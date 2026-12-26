module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
public import TauCeti.Topology.Homotopy.Cube.Radius
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Neighborhood
public import TopComb.TransformationGroups.ExercisesIEquivariantApproximation

/-!
# Fine triangulations and the dual blocks of a cover

Let `W` be an open cover of the polyhedron of a finite simplicial complex `K` of dimension at most
`n`. In a sufficiently fine subdivision `K'` of `K` one can choose for every vertex `w` an index
`i w` such that the open star of `w` lies in `W (i w)`. The faces of the barycentric subdivision of
`K'` are the chains `c` of faces of `K'`. For such a chain let `I c` be the set of the `i w` for the
vertices `w` of the least element of `c`. Then the open simplex `c` lies in `W i` for all `i ∈ I c`,
the map `I` reverses inclusions, and `|I c| + |c| ≤ n + 2`
(`TopComb.OpenCovers.exists_fine_triangulation`).

## References

* A. Björner, *Nerves, fibers and homotopy groups*, J. Combin. Theory Ser. A 102 (2003), 88–93.
-/

@[expose] public section

noncomputable section

open Set Topology AbstractSimplicialComplex TauCeti.SetLike

open TauCeti.PreAbstractSimplicialComplex
  (card_le_of_mem_barycentricSubdivision subset_or_subset_of_mem_barycentricSubdivision)

namespace TopComb.OpenCovers

universe u

theorem card_le_of_mem_iteratedSubdivision {D : ℕ} : ∀ (r : ℕ) {V : Type u}
    (K : AbstractSimplicialComplex V), (∀ σ ∈ K, σ.card ≤ D) →
    ∀ σ ∈ iteratedSubdivision r K, σ.card ≤ D
  | 0, _, _, h => h
  | r + 1, _, K, h => card_le_of_mem_iteratedSubdivision r K.barycentricSubdivision
      fun _ hρ => card_le_of_mem_barycentricSubdivision h hρ

/-- A chain of faces has a least element. -/
theorem exists_least_mem {V : Type u} {K : AbstractSimplicialComplex V}
    (c : Face K.barycentricSubdivision) : ∃ σ ∈ c.1, ∀ τ ∈ c.1, σ.1 ⊆ τ.1 := by
  obtain ⟨σ, hσ, h⟩ := c.1.exists_min_image (fun σ => σ.1.card)
    (K.barycentricSubdivision.isRelLowerSet_faces.prop_of_mem c.2)
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  rcases subset_or_subset_of_mem_barycentricSubdivision c.2 hσ hτ with h1 | h1
  · exact h1
  · exact (Finset.eq_of_subset_of_card_le h1 (h τ hτ)).ge

/-- If a chain of faces with at most `n + 1` vertices has the least element `σ`, then it has at most
`n + 2 - |σ|` elements. -/
theorem card_add_card_le {V : Type u} {K : AbstractSimplicialComplex V} {n : ℕ}
    (hn : ∀ σ ∈ K, σ.card ≤ n + 1) (c : Face K.barycentricSubdivision) {σ : Face K}
    (hσ : ∀ τ ∈ c.1, σ.1 ⊆ τ.1) : σ.1.card + c.1.card ≤ n + 2 := by
  have hinj : InjOn (fun τ : Face K => τ.1.card) c.1 := fun τ hτ ρ hρ h => by
    rcases subset_or_subset_of_mem_barycentricSubdivision c.2 hτ hρ with h1 | h1
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h1 h.ge)
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le h1 h.le).symm
  have h1 : c.1.card ≤ (Finset.Icc σ.1.card (n + 1)).card :=
    Finset.card_le_card_of_injOn _ (fun τ hτ => Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨Finset.card_le_card (hσ τ hτ), hn _ τ.2⟩)) hinj
  rw [Nat.card_Icc] at h1
  have h2 := hn _ σ.2
  omega

/-- The coordinates of a point of `|K|` are linear in its coordinates in a subdivision. -/
theorem exists_coordinates {V : Type u} [Finite V] (K : AbstractSimplicialComplex V) (r : ℕ) :
    ∃ q : IteratedVertex r V K → V → ℝ, ∀ (x : (iteratedSubdivision r K).Realization) (v : V),
      (iteratedSubdivisionHomeomorph r K x).1 v =
        Finsupp.linearCombination ℝ (fun w => q w v) x.1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨q, hq, -⟩ := exists_iteratedSubdivision_mesh (D := Fintype.card V) r K
    (fun σ _ => Finset.card_le_univ σ) (fun v => (Pi.single v (1 : ℝ) : V → ℝ)) (d := 2) zero_le_two
    fun σ _ u _ v _ => (norm_sub_le _ _).trans (by simp [Pi.norm_single]; norm_num)
  refine ⟨q, fun x v => ?_⟩
  have h := congrFun (hq x) v
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, Finset.sum_apply, Finset.sum_apply] at h
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Eq.trans ?_ h.symm
  simp [Pi.single_apply]

/-- If a coordinate vanishes at a point of an open simplex of a subdivision, then it vanishes on the
closed simplex. -/
theorem coordinate_eq_zero {V : Type u} [Finite V] (K : AbstractSimplicialComplex V) (r : ℕ)
    {x y : (iteratedSubdivision r K).Realization} (hxy : x.1.support ⊆ y.1.support) {v : V}
    (hy : (iteratedSubdivisionHomeomorph r K y).1 v = 0) :
    (iteratedSubdivisionHomeomorph r K x).1 v = 0 := by
  obtain ⟨q, hq⟩ := exists_coordinates K r
  have h0 : ∀ w, 0 ≤ q w v := fun w => by
    have h := hq ((iteratedSubdivision r K).vertex w) v
    rw [vertex_val, Finsupp.linearCombination_single, one_smul] at h
    rw [← h]
    exact Realization.nonneg _ _ _
  rw [hq, Finsupp.linearCombination_apply, Finsupp.sum] at hy ⊢
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    smul_nonneg (Realization.nonneg _ y w) (h0 w)).1 hy
  refine Finset.sum_eq_zero fun w hw => ?_
  have h2 := (smul_eq_zero.1 (h1 w (hxy hw))).resolve_left (Finsupp.mem_support_iff.1 (hxy hw))
  rw [h2, smul_zero]

/-- The faces in the chain that carries a point `x` of the barycentric subdivision lie in `τ` if and
only if the carrier of the image of `x` lies in `τ`. -/
theorem support_subset_iff {V : Type u} (K : AbstractSimplicialComplex V)
    (x : K.barycentricSubdivision.Realization) (τ : Finset V) :
    (K.barycentricSubdivisionRealizationHomeomorph x).1.support ⊆ τ ↔
      ∀ σ ∈ x.1.support, σ.1 ⊆ τ := by
  have h := support_barycentricSubdivisionRealizationMap_mem_iff K
    (PreAbstractSimplicialComplex.simplex τ) x
  rw [barycentricSubdivisionRealizationHomeomorph_apply]
  constructor
  · intro h1 σ hσ
    have h2 := h.1 (PreAbstractSimplicialComplex.mem_simplex.2
      ⟨K.isRelLowerSet_faces.prop_of_mem (support_mem K _), h1⟩)
    exact (PreAbstractSimplicialComplex.mem_simplex.1 (h2 hσ)).2
  · exact fun h1 => (PreAbstractSimplicialComplex.mem_simplex.1 (h.2 fun σ hσ =>
      PreAbstractSimplicialComplex.mem_simplex.2
        ⟨K.isRelLowerSet_faces.prop_of_mem σ.2, h1 σ hσ⟩)).2

/-- **Fine triangulations and dual blocks.** Let `W` be an open cover of the polyhedron of a complex
`K` with finitely many vertices, whose faces have at most `n + 1` vertices. There are a complex `L`,
a homeomorphism `h : |L| ≃ |K|` and a map `I` that assigns to every face of `L` a nonempty finite
set of indices such that

* `I` reverses inclusions and `|I c| + |c| ≤ n + 2`;
* `h x ∈ W i` for all `i ∈ I c`, if `x` is a point of the open simplex `c`;
* the points with a coordinate `0` form a subcomplex: if the `v`-th coordinate of `h y` vanishes,
  then so does the `v`-th coordinate of `h x` for all points `x` of the closed simplex that contains
  `y` in its interior. -/
theorem exists_fine_triangulation {V : Type u} [Finite V] (K : AbstractSimplicialComplex V) {n : ℕ}
    (hn : ∀ σ ∈ K, σ.card ≤ n + 1) {ι : Type*} (W : ι → Set K.Realization)
    (hW : ∀ i, IsOpen (W i)) (hcov : ⋃ i, W i = univ) :
    ∃ (M : Type u) (L : AbstractSimplicialComplex M) (h : L.Realization ≃ₜ K.Realization)
      (I : Face L → Finset ι), Antitone I ∧ (∀ c, (I c).Nonempty) ∧
      (∀ c, (I c).card + c.1.card ≤ n + 2) ∧ (∀ x, ∀ i ∈ I (carrier L x), h x ∈ W i) ∧
      ∀ x y, x.1.support ⊆ y.1.support → ∀ v, (h y).1 v = 0 → (h x).1 v = 0 := by
  classical
  obtain ⟨r, hr⟩ := exists_iteratedSubdivision_star_subset K W hW hcov
  choose i hi using hr
  let K' := iteratedSubdivision r K
  choose m hm hle using exists_least_mem (K := K')
  let b := K'.barycentricSubdivisionRealizationHomeomorph
  refine ⟨Face K', K'.barycentricSubdivision, b.trans (iteratedSubdivisionHomeomorph r K),
    fun c => (m c).1.image i, fun c d hcd => Finset.image_subset_image (hle d _ (hcd (hm c))),
    fun c => (K'.isRelLowerSet_faces.prop_of_mem (m c).2).image i, fun c => ?_,
    fun x j hj => ?_, fun x y hxy v hv => ?_⟩
  · exact (Nat.add_le_add_right Finset.card_image_le _).trans
      (card_add_card_le (card_le_of_mem_iteratedSubdivision r K hn) c (hle c))
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hj
    refine hi w ?_
    -- `w` lies in all faces of the chain that carries `x`
    rw [mem_openStarRealization_iff_mem_support]
    by_contra hwx
    have h2 := hm (carrier _ x)
    rw [carrier_val] at h2
    exact hwx ((support_subset_iff K' x _).1 subset_rfl _ h2 hw)
  · exact coordinate_eq_zero K r ((support_subset_iff K' x _).2 fun σ hσ =>
      (support_subset_iff K' y _).1 subset_rfl σ (hxy hσ)) hv

end TopComb.OpenCovers
