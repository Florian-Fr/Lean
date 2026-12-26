module

public import TopComb.CellPosets.CWPosets
public import TopComb.EquivariantTriangulation.CWStructure
public import TopComb.Simplicial.Geometric

/-!
# Regular CW complexes as simplicial complexes in Euclidean space

* `TopComb.Simplicial.IsGeometricRealization.exists_homeomorph`: the space of a geometric
  realization of a finite simplicial complex is homeomorphic to its realization in barycentric
  coordinates, by a homeomorphism that is linear on the simplices.
* `TopComb.CellPosets.exists_simplicialComplex_euclidean`: **a finite regular CW complex of
  dimension at most `d` is homeomorphic to a simplicial complex in `ℝ^{2d+1}`** whose vertices
  correspond to the cells. Every closed cell `F` is the union of the simplices whose vertices belong
  to cells contained in `F`, and the boundary of `F` is the union of the simplices whose vertices
  belong to cells properly contained in `F`. Thus every closed cell is a triangulated ball, a cone
  over a triangulated sphere.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Section 12, item
  12.4.
* A. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand, 1969.
-/

public section

open Set Topology AbstractSimplicialComplex TauCeti
open TauCeti.AbstractSimplicialComplex (orderComplex mem_orderComplex_iff)

namespace TopComb

/-- **Geometric realizations.** Let the finite simplicial complex `K` be realized by the geometric
simplicial complex `Γ` through the vertex map `f`. The map that sends barycentric coordinates to the
corresponding combination of the points `f v` is a homeomorphism from the realization of `K` to the
space of `Γ`. A point is sent into the simplex of a face `σ` if and only if its support is contained
in `σ`. -/
theorem Simplicial.IsGeometricRealization.exists_homeomorph {V E : Type*} [Finite V]
    [DecidableEq V] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {K : AbstractSimplicialComplex V} {Γ : Geometry.SimplicialComplex ℝ E} {f : V → E}
    (h : IsGeometricRealization K Γ f) :
    ∃ e : K.Realization ≃ₜ Γ.space, (∀ x, (e x : E) = Finsupp.linearCombination ℝ f x.1) ∧
      ∀ x, ∀ σ ∈ K, (e x : E) ∈ convexHull ℝ (σ.image f : Set E) ↔ x.1.support ⊆ σ := by
  let p : V ↪ E := ⟨f, h.1⟩
  have hmap : ∀ σ : Finset V, σ.map p = σ.image f := fun σ => Finset.map_eq_image p σ
  have hmem : ∀ σ : Finset V, σ.map p ∈ Γ.faces ↔ σ ∈ K := fun σ => by
    rw [h.2]
    refine ⟨fun ⟨τ, hτ, he⟩ => ?_, fun hσ => ⟨σ, hσ, (hmap σ).symm⟩⟩
    rw [← hmap] at he
    exact Finset.map_injective p he ▸ hτ
  have hp : ∀ v, {p v} ∈ Γ.faces := fun v => by
    simpa using (hmem {v}).2 (K.singleton_mem v)
  have hK : EquivariantTriangulation.vertexScheme Γ p hp = K := SetLike.ext fun σ => hmem σ
  obtain ⟨e, he⟩ : ∃ e : K.Realization ≃ₜ Γ.space,
      ∀ x, (e x : E) = Finsupp.linearCombination ℝ f x.1 := by
    have h1 := EquivariantTriangulation.exists_realization_homeomorph Γ p hp fun x hx => by
      rw [h.2] at hx
      obtain ⟨τ, -, he⟩ := hx
      obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (he ▸ Finset.mem_singleton_self x)
      exact ⟨v, hv⟩
    rwa [hK] at h1
  refine ⟨e, he, fun x σ hσ => ?_⟩
  have himage : (Finsupp.linearCombination ℝ f) '' convexHull ℝ
      ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)) = convexHull ℝ (σ.image f : Set E) := by
    rw [LinearMap.image_convexHull, image_image, Finset.coe_image]
    simp
  have hreal : ∀ y ∈ convexHull ℝ ((fun v => Finsupp.single v (1 : ℝ)) '' (σ : Set V)),
      ∃ z : K.Realization, z.1 = y ∧ z.1.support ⊆ σ := fun y hy => by
    rw [← Finset.coe_image] at hy
    refine ⟨⟨y, mem_realization_iff.2 ⟨σ, hσ, by convert hy⟩⟩, rfl, ?_⟩
    exact StandardSimplex.support_subset ⟨y, by convert hy⟩
  constructor
  · intro hx
    rw [← himage] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨z, rfl, hz⟩ := hreal y hy
    have h1 : e z = e x := Subtype.ext ((he z).trans hyx)
    rwa [← e.injective h1]
  · intro hx
    rw [← himage, he]
    have h1 := mem_convexHull_carrier K x
    simp only [Finset.coe_image, carrier_val] at h1
    exact ⟨x.1, convexHull_mono (image_mono (Finset.coe_subset.2 hx)) h1, rfl⟩

namespace CellPosets

open CW

/-- **Regular CW complexes in Euclidean space** (A. Björner, *Topological methods*, Handbook of
Combinatorics, 1995, item 12.4). Let `X` be a finite regular CW complex with cells of dimension at
most `d`. There are a geometric simplicial complex `Γ` in `ℝ^{2d+1}`, whose vertices `f F` are
indexed by the closed cells `F` of `X` and whose simplices are spanned by the images of the chains
of cells, and a homeomorphism `e` from the space of `Γ` to `X`. A point is sent into the closed cell
`F` if and only if it lies in a simplex on a chain of cells contained in `F`, and it is sent into
the boundary of `F` if and only if it lies in a simplex on a chain of cells properly contained in
`F`. -/
theorem exists_simplicialComplex_euclidean {X : Type*} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [IsRegularCW (univ : Set X)] [DecidableEq (FacePoset X)]
    (hfin : RelCWComplex.Finite (univ : Set X)) {d : ℕ}
    (hd : ∀ (n : ℕ) (_ : RelCWComplex.cell (univ : Set X) n), n ≤ d) :
    ∃ (Γ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d + 1))))
      (f : FacePoset X → EuclideanSpace ℝ (Fin (2 * d + 1))) (e : Γ.space ≃ₜ X),
      Function.Injective f ∧ Γ.faces = {s | ∃ σ ∈ orderComplex (FacePoset X), σ.image f = s} ∧
      (∀ (x : Γ.space) (F : FacePoset X), e x ∈ F.1 ↔ ∃ σ ∈ orderComplex (FacePoset X),
        (∀ c ∈ σ, c ≤ F) ∧ (x : EuclideanSpace ℝ (Fin (2 * d + 1))) ∈ convexHull ℝ (σ.image f)) ∧
      ∀ (x : Γ.space) (F : FacePoset X), e x ∈ RelCWComplex.cellFrontier F.dim F.cell ↔
        ∃ σ ∈ orderComplex (FacePoset X), (∀ c ∈ σ, c < F) ∧
          (x : EuclideanSpace ℝ (Fin (2 * d + 1))) ∈ convexHull ℝ (σ.image f) := by
  have : Finite (FacePoset X) := FacePoset.finite_iff.1 hfin
  have hcard : ∀ σ ∈ orderComplex (FacePoset X), σ.card ≤ d + 1 := fun σ hσ => by
    have hinj : InjOn (fun F : FacePoset X => F.dim) σ := fun a ha b hb hab => by
      by_contra hne
      rcases (mem_orderComplex_iff.1 hσ).2 ha hb hne with h | h
      · exact (FacePoset.dim_lt_of_lt (lt_of_le_of_ne h hne)).ne hab
      · exact (FacePoset.dim_lt_of_lt (lt_of_le_of_ne h (Ne.symm hne))).ne hab.symm
    rw [← Finset.card_image_of_injOn hinj]
    refine (Finset.card_le_card (t := Finset.range (d + 1)) fun n hn => ?_).trans_eq
      (Finset.card_range _)
    obtain ⟨F, -, rfl⟩ := Finset.mem_image.1 hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (hd F.dim F.cell))
  obtain ⟨Γ, f, hΓ⟩ := Simplicial.exists_isGeometricRealization_euclidean _ hcard
  obtain ⟨e, -, he⟩ := hΓ.exists_homeomorph
  have key : ∀ (x : Γ.space) (S : Set (FacePoset X)),
      (∀ c, (e.symm x).1 c ≠ 0 → c ∈ S) ↔ ∃ σ ∈ orderComplex (FacePoset X),
        (∀ c ∈ σ, c ∈ S) ∧
          (x : EuclideanSpace ℝ (Fin (2 * d + 1))) ∈ convexHull ℝ (σ.image f) := fun x S => by
    constructor
    · intro h
      refine ⟨_, support_mem _ (e.symm x), fun c hc => h c (Finsupp.mem_support_iff.1 hc), ?_⟩
      have h1 := (he (e.symm x) _ (support_mem _ (e.symm x))).2 subset_rfl
      rwa [e.apply_symm_apply] at h1
    · rintro ⟨σ, hσ, hS, hx⟩ c hc
      rw [← e.apply_symm_apply x] at hx
      exact hS c ((he _ σ hσ).1 hx (Finsupp.mem_support_iff.2 hc))
  exact ⟨Γ, f, e.symm.trans (FacePoset.realizationHomeomorph X), hΓ.1, hΓ.2,
    fun x F => (FacePoset.realizationHomeomorph_mem_iff _ F).trans (key x (Iic F)),
    fun x F => (realizationHomeomorph_mem_cellFrontier_iff _ F).trans (key x (Iio F))⟩

end CellPosets

end TopComb
