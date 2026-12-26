module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
public import TopComb.CellPosets.EuclideanRealization
public import TopComb.Simplicial.Geometric
public import TopComb.SimplicialTopology.SkeletonEmbedding

/-!
# Section 9: simplicial complexes

A. Björner, *Topological methods*, item 9.1, pp. 1842–1843.
-/

@[expose] public section

open TauCeti TopComb.Simplicial
open AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TopologicalMethods

variable {V W : Type*}

/-- **9.1** (p. 1842), the notion: the abstract simplicial complexes on `V` are the families `Δ` of
nonempty finite subsets of `V` that contain with a set its nonempty subsets and whose union is
`V`. -/
theorem item_9_1_complex (Δ : Set (Finset V)) :
    (∃ K : AbstractSimplicialComplex V, K.faces = Δ) ↔
      (∀ σ ∈ Δ, σ.Nonempty) ∧ (∀ σ ∈ Δ, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ Δ) ∧ ∀ v, ∃ σ ∈ Δ, v ∈ σ := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨fun σ hσ => (K.isRelLowerSet_faces hσ).1,
      fun σ hσ τ hle hτ => (K.isRelLowerSet_faces hσ).2 hle hτ,
      fun v => ⟨{v}, K.singleton_mem v, by simp⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{ faces := Δ
              isRelLowerSet_faces := fun σ hσ => ⟨h1 σ hσ, fun τ hle hτ => h2 σ hσ τ hle hτ⟩
              singleton_mem := fun v => ?_ }, rfl⟩
    obtain ⟨σ, hσ, hv⟩ := h3 v
    exact h2 σ hσ _ (by simpa using hv) (by simp)

/-- **9.1** (p. 1843): the `k`-skeleton of `Δ` consists of the faces of dimension at most `k`, that
is, with at most `k + 1` vertices, and it is a subcomplex of `Δ`. -/
theorem item_9_1_skeleton (K : AbstractSimplicialComplex V) (k : ℕ) :
    (∀ σ, σ ∈ K.skeleton k ↔ σ ∈ K ∧ σ.card ≤ k + 1) ∧ K.skeleton k ≤ K :=
  ⟨fun _ => AbstractSimplicialComplex.mem_skeleton, AbstractSimplicialComplex.skeleton_le K k⟩

/-- **9.1** (p. 1843), rectilinear realization: a finite abstract simplicial complex of dimension
at most `d` is the abstract complex of a geometric simplicial complex in `ℝ^{2d+1}`. The injective
map `f` sends the vertices of `K` to those of `Γ`, and the faces of `Γ`, given by their vertices,
are the images of the faces of `K`. -/
theorem item_9_1_realization [Finite V] [DecidableEq V] (K : AbstractSimplicialComplex V)
    (d : ℕ) (hd : ∀ σ ∈ K, σ.card ≤ d + 1) :
    ∃ (Γ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d + 1))))
      (f : V → EuclideanSpace ℝ (Fin (2 * d + 1))),
      Function.Injective f ∧ Γ.faces = {s | ∃ σ ∈ K, σ.image f = s} :=
  exists_isGeometricRealization_euclidean K hd

/-- **9.1** (p. 1843), the space of a complex: if the finite complex `K` is realized by the
geometric complex `Γ` through the vertex map `f`, then `‖K‖` is homeomorphic to the space of `Γ`, by
the map that is affine on the simplices and equal to `f` on the vertices. -/
theorem item_9_1_space [Finite V] [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] {K : AbstractSimplicialComplex V}
    {Γ : Geometry.SimplicialComplex ℝ E} {f : V → E} (hf : Function.Injective f)
    (h : Γ.faces = {s | ∃ σ ∈ K, σ.image f = s}) :
    ∃ e : K.Realization ≃ₜ Γ.space, ∀ x, (e x : E) = x.1.sum fun v t => t • f v := by
  obtain ⟨e, he, -⟩ := IsGeometricRealization.exists_homeomorph (K := K) (Γ := Γ) (f := f) ⟨hf, h⟩
  exact ⟨e, he⟩

/-- **9.1** (p. 1843): the space of a geometric realization is unique up to a homeomorphism that is
affine on the simplices. -/
theorem item_9_1_unique [Finite V] [DecidableEq V] {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [DecidableEq E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [DecidableEq E']
    {K : AbstractSimplicialComplex V} {Γ : Geometry.SimplicialComplex ℝ E}
    {Γ' : Geometry.SimplicialComplex ℝ E'} {f : V → E} {f' : V → E'} (hf : Function.Injective f)
    (h : Γ.faces = {s | ∃ σ ∈ K, σ.image f = s}) (hf' : Function.Injective f')
    (h' : Γ'.faces = {s | ∃ σ ∈ K, σ.image f' = s}) :
    ∃ e : Γ.space ≃ₜ Γ'.space, ∀ (x : K.Realization) (y : Γ.space),
      (y : E) = (x.1.sum fun v t => t • f v) → (e y : E') = x.1.sum fun v t => t • f' v := by
  obtain ⟨g, hg⟩ := item_9_1_space hf h
  obtain ⟨g', hg'⟩ := item_9_1_space hf' h'
  refine ⟨g.symm.trans g', fun x y hy => ?_⟩
  have h1 : y = g x := Subtype.ext (by rw [hy, hg])
  rw [h1, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hg']

/-- **9.1** (p. 1843), simplicial maps: a map of the vertices that sends faces to faces induces a
continuous map of the spaces, the affine extension: the point `∑ t_v v` is sent to
`∑ t_v f(v)`. -/
theorem item_9_1_simplicial_map {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    [DecidableEq W] (f : V → W) (hf : ∀ σ ∈ K, σ.image f ∈ L) :
    ∃ F : C(K.Realization, L.Realization), ∀ x,
      (F x).1 = x.1.sum fun v t => t • Finsupp.single (f v) 1 := by
  refine ⟨SimplicialMap.realizationMap ⟨f, fun _ hσ => by convert hf _ hσ⟩, fun x => ?_⟩
  rw [SimplicialMap.realizationMap_val, Finsupp.mapDomain]
  exact Finset.sum_congr rfl fun v _ => by simp

/-- **9.1** (p. 1843), the van Kampen–Flores theorem: the `d`-skeleton of the simplex of dimension
`2d + 2` does not embed into `ℝ^{2d}`; it has no continuous injective map to `ℝ^{2d}`. -/
theorem item_9_1_van_kampen_flores (d : ℕ) :
    ¬ ∃ f : ((⊤ : AbstractSimplicialComplex (Fin (2 * d + 3))).skeleton d).Realization →
      EuclideanSpace ℝ (Fin (2 * d)), Continuous f ∧ Function.Injective f := by
  rintro ⟨f, hf, hinj⟩
  exact TopComb.SimplicialTopology.not_injective_realization_skeleton (by simp) ⟨f, hf⟩ hinj

/-- **9.1** (p. 1843): the dimension `2d + 1` is best possible: for every `d` there is a finite
simplicial complex of dimension at most `d` without a geometric realization in `ℝ^{2d}`. -/
theorem item_9_1_best_possible (d : ℕ) :
    ∃ K : AbstractSimplicialComplex (Fin (2 * d + 3)), (∀ σ ∈ K, σ.card ≤ d + 1) ∧
      ¬ ∃ (Γ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (2 * d))))
        (f : Fin (2 * d + 3) → EuclideanSpace ℝ (Fin (2 * d))),
        Function.Injective f ∧ Γ.faces = {s | ∃ σ ∈ K, σ.image f = s} := by
  classical
  refine ⟨(⊤ : AbstractSimplicialComplex _).skeleton d,
    fun σ hσ => (AbstractSimplicialComplex.mem_skeleton.1 hσ).2, ?_⟩
  rintro ⟨Γ, f, hf, h⟩
  obtain ⟨e, -⟩ := item_9_1_space hf h
  exact item_9_1_van_kampen_flores d ⟨fun x => (e x : EuclideanSpace ℝ (Fin (2 * d))),
    continuous_subtype_val.comp e.continuous, Subtype.val_injective.comp e.injective⟩

end TopologicalMethods
