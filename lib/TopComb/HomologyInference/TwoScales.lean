module

public import TopComb.HomologyInference.OffsetFiltrations
public import TopComb.Riemannian.Jung.Euclidean
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The homology of a set of positive reach from two scales

Let `X ⊆ ℝᵈ` be a set of reach at least `τ`, and let `c i` be points of `ℝᵈ` such that every point
of `X` has distance at most `ε` from one of them, and every one of them has distance at most `η`
from `X`. For one scale the Čech complex or the Vietoris–Rips complex of the points can have
homology that `X` does not have. The *image* of the homology of one scale in the homology of a
larger scale is the homology of `X` under weaker conditions.

* `exists_epi_mono_offset`: **offsets.** If `ε ≤ a`, `a + ε + η ≤ b` and `b + η < τ`, then the map
  in homology for the inclusion of the offsets of radii `a ≤ b` of the points is the composite of an
  epimorphism to the homology of `X` and a monomorphism.
* `exists_epi_mono_cech`: the same for the Čech complexes of finitely many points.
* `exists_epi_mono_of_le_nerve`: the same for complexes between Čech complexes.
* `exists_epi_mono_rips`: **Vietoris–Rips complexes** at the scales `α` and `β`, if `2 ε ≤ α`,
  `2 (θ α + ε + η) ≤ β` and `θ β + η < τ`. Here `θ ≥ 1 / 2` is a number with
  `d ≤ 2 (d + 1) θ²`; by Jung's theorem every set of diameter `α` lies in a ball of radius `θ α`.
  One can take `θ = 1 / √2` in all dimensions.
* `exists_epi_mono_rips_of_hausdorff`: for `ε = η` and `(3 + 2 √2) ε < τ` the scales `2 ε` and
  `(4 + 2 √2) ε` have this property.
* `isoImage`, `finrank_range_eq_of_epi_mono`: such a factorization gives an isomorphism of the
  homology of `X` with the image, and over a field the Betti numbers of `X` are the ranks of the
  maps. The ranks are computed from finite complexes.

F. Chazal and S. Y. Oudot, *Towards persistence-based reconstruction in Euclidean spaces*,
arXiv:0712.2638, prove such theorems for compact sets `X` and `ε = η`, with the weak feature size of
`X` in place of `τ`: for offsets and Čech complexes if `ε` is less than a quarter of it, and for
Vietoris–Rips complexes at the scales `α` and `4 α` if `ε` is less than a ninth of it.
-/

@[expose] public section

noncomputable section

open Set Metric CategoryTheory AlgebraicTopology AbstractSimplicialComplex
open TopComb.Nerve TopComb.Persistence
open scoped Classical ContinuousMap

universe u v w

namespace TopComb.HomologyInference

/-! ### Factorizations -/

section Sandwich

variable {C : Type v} [Category.{w} C]

/-- **The sandwich lemma.** In a sequence `V₁ → V₂ → V₃ → V₄ → V₅` such that `V₁ → V₃` and `V₃ → V₅`
are isomorphisms, the map `V₂ → V₃` is an epimorphism and the map `V₃ → V₄` is a monomorphism. -/
theorem epi_and_mono_of_isIso_comp {V₁ V₂ V₃ V₄ V₅ : C} (f₁ : V₁ ⟶ V₂) (f₂ : V₂ ⟶ V₃) (f₃ : V₃ ⟶ V₄)
    (f₄ : V₄ ⟶ V₅) (h : IsIso (f₁ ≫ f₂)) (h' : IsIso (f₃ ≫ f₄)) : Epi f₂ ∧ Mono f₃ :=
  ⟨epi_of_epi f₁ f₂, mono_of_mono f₃ f₄⟩

/-- If a morphism of an abelian category is an epimorphism to `V` followed by a monomorphism, then
its image is isomorphic to `V`. -/
def isoImage [Abelian C] {V W W' : C} {p : W ⟶ V} {j : V ⟶ W'} {f : W ⟶ W'} [Epi p] [Mono j]
    (h : p ≫ j = f) : V ≅ Limits.image f :=
  haveI := strongEpi_of_epi p
  Limits.image.isoStrongEpiMono p j h

/-- If a linear map is a surjective map to `V` followed by an injective map, then its rank is the
dimension of `V`. -/
theorem finrank_range_eq_of_epi_mono {k : Type u} [Field k] {V W W' : ModuleCat.{w} k} {p : W ⟶ V}
    {j : V ⟶ W'} {f : W ⟶ W'} (hp : Epi p) (hj : Mono j) (h : p ≫ j = f) :
    Module.finrank k (LinearMap.range f.hom) = Module.finrank k V := by
  subst h
  rw [ModuleCat.hom_comp, LinearMap.range_comp,
    LinearMap.range_eq_top.2 ((ModuleCat.epi_iff_surjective p).1 hp), Submodule.map_top]
  exact LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective j).1 hj)

end Sandwich

variable (C : Type v) [Category.{w} C]

/-! ### Maps in homology for inclusions -/

section Maps

variable [Limits.HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)
  {X ι : Type u}

/-- The map in singular homology for an inclusion of subsets of a topological space. -/
def inclusionHomologyMap [TopologicalSpace X] {B B' : Set X} (h : B ⊆ B') :
    ((singularHomologyFunctor C i).obj R).obj (TopCat.of B) ⟶
      ((singularHomologyFunctor C i).obj R).obj (TopCat.of B') :=
  ((singularHomologyFunctor C i).obj R).map
    (TopCat.ofHom (⟨inclusion h, continuous_inclusion h⟩ : C(B, B')))

theorem inclusionHomologyMap_comp [TopologicalSpace X] {B B' B'' : Set X} (h : B ⊆ B')
    (h' : B' ⊆ B'') : inclusionHomologyMap C R i h ≫ inclusionHomologyMap C R i h' =
      inclusionHomologyMap C R i (h.trans h') :=
  (CategoryTheory.Functor.map_comp _ _ _).symm

/-- If the inclusion of two subsets is a homotopy equivalence, then its map in homology is an
isomorphism. -/
theorem isIso_inclusionHomologyMap [TopologicalSpace X] {B B' : Set X} (h : B ⊆ B')
    (he : ∃ e : B ≃ₕ B', e.toFun = ⟨inclusion h, continuous_inclusion h⟩) :
    IsIso (inclusionHomologyMap C R i h) := isIso_singularHomologyMap C R i he

theorem image_id_mem_of_subcomplex {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    ∀ σ ∈ K, σ.image id ∈ L := fun σ hσ => by
  rw [Finset.image_id]
  exact h hσ

/-- The map in singular homology of the realizations for an inclusion of simplicial complexes. -/
def complexHomologyMap {K L : PreAbstractSimplicialComplex ι} (h : K ≤ L) :
    ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices K))) ⟶
      ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices L))) :=
  ((singularHomologyFunctor C i).obj R).map (realizationHom id (image_id_mem_of_subcomplex h))

theorem complexHomologyMap_comp {K L M : PreAbstractSimplicialComplex ι} (h : K ≤ L)
    (h' : L ≤ M) : complexHomologyMap C R i h ≫ complexHomologyMap C R i h' =
      complexHomologyMap C R i (h.trans h') := by
  rw [complexHomologyMap, complexHomologyMap, ← CategoryTheory.Functor.map_comp,
    realizationHom_comp _ _ (image_id_mem_of_subcomplex (h.trans h')) rfl]
  rfl

end Maps

/-! ### Two scales -/

section Reach

variable [Limits.HasCoproducts.{0} C] [Preadditive C] [CategoryWithHomology C] (R : C) (i : ℕ)
  {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {τ ε η : ℝ} {ι : Type}
  {c : ι → EuclideanSpace ℝ (Fin d)}

theorem iUnion_closedBall_subset_cthickening (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ η) (a : ℝ) :
    ⋃ i, closedBall (c i) a ⊆ cthickening (a + η) X := by
  refine iUnion_subset fun i y hy => ?_
  obtain ⟨x, hx, hcx⟩ := hc i
  exact mem_cthickening_of_dist_le y x _ _ hx
    ((dist_triangle y (c i) x).trans (add_le_add hy hcx))

theorem cthickening_subset_iUnion_closedBall (h : HasReachAtLeast X τ)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) {a b : ℝ} (ha : 0 ≤ a) (haτ : a < τ) (hab : a + ε ≤ b) :
    cthickening a X ⊆ ⋃ i, closedBall (c i) b := fun y hy => by
  obtain ⟨i, hi⟩ := hX _ (h.proj_mem (cthickening_subset_thickening' (ha.trans_lt haτ) haτ X hy))
  exact mem_iUnion.2 ⟨i, (dist_triangle y (h.proj y) (c i)).trans
    ((add_le_add (dist_proj_le_of_mem_cthickening h ha haτ hy) hi).trans hab)⟩

/-- For a set `X` of reach at least `τ`, the inclusion of `X` in its closed offset of radius `a < τ`
induces an isomorphism in homology. -/
theorem isIso_inclusionHomologyMap_cthickening (h : HasReachAtLeast X τ) {a : ℝ} (ha : 0 ≤ a)
    (haτ : a < τ) (hsub : X ⊆ cthickening a X) :
    IsIso (inclusionHomologyMap C R i hsub) := by
  obtain ⟨e, he⟩ := (deformsOnto_cthickening h ha haτ).exists_homotopyEquiv
  refine isIso_inclusionHomologyMap C R i hsub ⟨e, he.trans rfl⟩

/-- The five-term argument for a set `X` of positive reach: if the homology of `X` maps to `V`, and
`V` to the homology of a small offset, such that the composite is the map of the inclusion, and
similarly for this offset, `V'` and a larger offset, then the map `V → V'` is an epimorphism to the
homology of `X` followed by a monomorphism. -/
theorem exists_epi_mono_of_offsets (h : HasReachAtLeast X τ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbτ : b < τ) {V V' : C}
    (f₁ : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶ V)
    (f₂ : V ⟶ ((singularHomologyFunctor C i).obj R).obj (TopCat.of (cthickening a X)))
    (f₃ : ((singularHomologyFunctor C i).obj R).obj (TopCat.of (cthickening a X)) ⟶ V')
    (f₄ : V' ⟶ ((singularHomologyFunctor C i).obj R).obj (TopCat.of (cthickening b X)))
    (h₁₂ : f₁ ≫ f₂ = inclusionHomologyMap C R i (self_subset_cthickening X))
    (h₃₄ : f₃ ≫ f₄ = inclusionHomologyMap C R i (cthickening_mono hab X)) :
    ∃ (p : V ⟶ ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶ V'),
      Epi p ∧ Mono j ∧ p ≫ j = f₂ ≫ f₃ := by
  have ha' := isIso_inclusionHomologyMap_cthickening C R i h ha (hab.trans_lt hbτ)
    (self_subset_cthickening X)
  have hb' : IsIso (inclusionHomologyMap C R i (cthickening_mono hab X)) :=
    isIso_inclusionHomologyMap C R i _
      ((exists_homotopyEquiv_cthickening h ha hab hbτ).imp fun _ he => he.trans rfl)
  obtain ⟨hp, hj⟩ := epi_and_mono_of_isIso_comp f₁ f₂ f₃ f₄ (h₁₂ ▸ ha') (h₃₄ ▸ hb')
  let q := inclusionHomologyMap C R i (self_subset_cthickening (δ := a) X)
  exact ⟨f₂ ≫ inv q, q ≫ f₃, epi_comp _ _, mono_comp _ _, by simp⟩

/-- **The homology of `X` from two offsets of a sample.** Let `X ⊆ ℝᵈ` be a set of reach at least
`τ`. Let the points `c i` be such that every point of `X` has distance at most `ε` from one of them,
and every one of them has distance at most `η` from a point of `X`. If `ε ≤ a`, `a + η + ε ≤ b` and
`b + η < τ`, then the map in homology for the inclusion of the unions of the closed balls of radii
`a ≤ b` about the points `c i` is an epimorphism to the homology of `X` followed by a monomorphism.
So the homology of `X` is isomorphic to its image. -/
theorem exists_epi_mono_offset (h : HasReachAtLeast X τ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ η) {a b : ℝ}
    (ha : ε ≤ a) (hab : a + η + ε ≤ b) (hbτ : b + η < τ)
    (hsub : ⋃ i, closedBall (c i) a ⊆ ⋃ i, closedBall (c i) b) :
    ∃ (p : ((singularHomologyFunctor C i).obj R).obj (TopCat.of ↥(⋃ i, closedBall (c i) a)) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of ↥(⋃ i, closedBall (c i) b))),
      Epi p ∧ Mono j ∧ p ≫ j = inclusionHomologyMap C R i hsub := by
  have h1 : X ⊆ ⋃ i, closedBall (c i) a := fun x hx =>
    mem_iUnion.2 ((hX x hx).imp fun i hi => hi.trans ha)
  have h2 := iUnion_closedBall_subset_cthickening hc a
  have h3 := cthickening_subset_iUnion_closedBall h hX (a := a + η) (b := b) (by linarith)
    (by linarith) hab
  have h4 := iUnion_closedBall_subset_cthickening hc b
  have := exists_epi_mono_of_offsets C R i h (a := a + η) (b := b + η) (by linarith) (by linarith)
    hbτ (inclusionHomologyMap C R i h1) (inclusionHomologyMap C R i h2)
    (inclusionHomologyMap C R i h3) (inclusionHomologyMap C R i h4)
    (inclusionHomologyMap_comp C R i _ _) (inclusionHomologyMap_comp C R i _ _)
  rwa [inclusionHomologyMap_comp] at this

variable [Finite ι]

omit [Finite ι] in
/-- The nerves of the closed balls of radius `a` about the points increase with `a`. -/
theorem nerve_closedBall_mono (c : ι → EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a ≤ b) :
    PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a) ≤
      PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) b) :=
  PreAbstractSimplicialComplex.nerve_mono_cover fun _ _ => closedBall_subset_closedBall hab

/-- The isomorphisms of the homology of the offsets with the homology of the Čech complexes commute
with the maps for the inclusions of two scales. -/
theorem nerveHomologyIso_comp_complexHomologyMap (c : ι → EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (hab : a ≤ b) (hsub : ⋃ i, closedBall (c i) a ⊆ ⋃ i, closedBall (c i) b) :
    (nerveHomologyIso C R i (isNerveCover_closedBall c a)).hom ≫
        complexHomologyMap C R i (nerve_closedBall_mono c hab) =
      inclusionHomologyMap C R i hsub ≫
        (nerveHomologyIso C R i (isNerveCover_closedBall c b)).hom :=
  (nerveHomologyIso_naturality C R i (isNerveCover_closedBall c a) (isNerveCover_closedBall c b)
    fun _ => closedBall_subset_closedBall hab).symm

/-- **Complexes between Čech complexes.** Let `X ⊆ ℝᵈ` be a set of reach at least `τ`, and let `c i`
be finitely many points as in `exists_epi_mono_offset`. Let `N a` be the Čech complex of the points
at the scale `a`, the nerve of the closed balls of radius `a`. If `K ≤ L` are complexes with
`N a₁ ≤ K ≤ N a₂` and `N a₃ ≤ L ≤ N a₄`, where `ε ≤ a₁ ≤ a₂`, `a₂ + η + ε ≤ a₃ ≤ a₄` and
`a₄ + η < τ`, then the map from the homology of `K` to the homology of `L` is an epimorphism to the
homology of `X` followed by a monomorphism. -/
theorem exists_epi_mono_of_le_nerve (h : HasReachAtLeast X τ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ η)
    {K L : PreAbstractSimplicialComplex ι} {a₁ a₂ a₃ a₄ : ℝ}
    (hK₁ : PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a₁) ≤ K)
    (hK₂ : K ≤ PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a₂))
    (hL₁ : PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a₃) ≤ L)
    (hL₂ : L ≤ PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a₄))
    (ha₁ : ε ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂₃ : a₂ + η + ε ≤ a₃) (ha₃₄ : a₃ ≤ a₄) (ha₄ : a₄ + η < τ)
    (hKL : K ≤ L) :
    ∃ (p : ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices K))) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices L)))),
      Epi p ∧ Mono j ∧ p ≫ j = complexHomologyMap C R i hKL := by
  have h1 : X ⊆ ⋃ i, closedBall (c i) a₁ := fun x hx =>
    mem_iUnion.2 ((hX x hx).imp fun i hi => hi.trans ha₁)
  have h2 := iUnion_closedBall_subset_cthickening hc a₂
  have h3 := cthickening_subset_iUnion_closedBall h hX (a := a₂ + η) (b := a₃) (by linarith)
    (by linarith) ha₂₃
  have h4 := iUnion_closedBall_subset_cthickening hc a₄
  let e (a : ℝ) := nerveHomologyIso C R i (isNerveCover_closedBall c a)
  have key {a b : ℝ} (hab : a ≤ b) : (e a).hom ≫
      complexHomologyMap C R i (nerve_closedBall_mono c hab) ≫ (e b).inv =
        inclusionHomologyMap C R i (monotone_iUnion_closedBall c hab) := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact nerveHomologyIso_comp_complexHomologyMap C R i c hab _
  have := exists_epi_mono_of_offsets C R i h (a := a₂ + η) (b := a₄ + η) (by linarith)
    (by linarith) ha₄
    (inclusionHomologyMap C R i h1 ≫ (e a₁).hom ≫ complexHomologyMap C R i hK₁)
    (complexHomologyMap C R i hK₂ ≫ (e a₂).inv ≫ inclusionHomologyMap C R i h2)
    (inclusionHomologyMap C R i h3 ≫ (e a₃).hom ≫ complexHomologyMap C R i hL₁)
    (complexHomologyMap C R i hL₂ ≫ (e a₄).inv ≫ inclusionHomologyMap C R i h4)
    (by
      simp only [Category.assoc]
      rw [← Category.assoc (complexHomologyMap C R i hK₁), complexHomologyMap_comp,
        ← Category.assoc (complexHomologyMap C R i _) (e a₂).inv, ← Category.assoc (e a₁).hom,
        key ha₁₂, inclusionHomologyMap_comp, inclusionHomologyMap_comp])
    (by
      simp only [Category.assoc]
      rw [← Category.assoc (complexHomologyMap C R i hL₁), complexHomologyMap_comp,
        ← Category.assoc (complexHomologyMap C R i _) (e a₄).inv, ← Category.assoc (e a₃).hom,
        key ha₃₄, inclusionHomologyMap_comp, inclusionHomologyMap_comp])
  have h23 : a₂ ≤ a₃ := by linarith
  have h5 : (complexHomologyMap C R i hK₂ ≫ (e a₂).inv ≫ inclusionHomologyMap C R i h2) ≫
      inclusionHomologyMap C R i h3 ≫ (e a₃).hom ≫ complexHomologyMap C R i hL₁ =
        complexHomologyMap C R i hKL := by
    simp only [Category.assoc]
    rw [← Category.assoc (inclusionHomologyMap C R i h2), inclusionHomologyMap_comp, ← key h23]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [complexHomologyMap_comp, complexHomologyMap_comp]
  rwa [h5] at this

/-- **The homology of `X` from two Čech complexes of a sample.** Let `X ⊆ ℝᵈ` be a set of reach at
least `τ`, and let the finitely many points `c i` be such that every point of `X` has distance at
most `ε` from one of them, and every one of them has distance at most `η` from a point of `X`. If
`ε ≤ a`, `a + η + ε ≤ b` and `b + η < τ`, then the map in homology for the inclusion of the Čech
complexes at the scales `a ≤ b` is an epimorphism to the homology of `X` followed by a
monomorphism. -/
theorem exists_epi_mono_cech (h : HasReachAtLeast X τ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ η) {a b : ℝ}
    (ha : ε ≤ a) (hab : a + η + ε ≤ b) (hbτ : b + η < τ)
    (hle : PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a) ≤
      PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) b)) :
    ∃ (p : ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (PreAbstractSimplicialComplex.nerve univ fun i => closedBall (c i) a)))) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (PreAbstractSimplicialComplex.nerve univ fun i => closedBall (c i) b))))),
      Epi p ∧ Mono j ∧ p ≫ j = complexHomologyMap C R i hle :=
  exists_epi_mono_of_le_nerve C R i h hε hη hX hc le_rfl le_rfl le_rfl le_rfl ha le_rfl hab le_rfl
    hbτ hle

/-! ### Vietoris–Rips complexes -/

omit [Finite ι] in
/-- The Čech complex at the scale `a` is contained in the Vietoris–Rips complex at the scale
`2 a`. -/
theorem nerve_closedBall_le_ripsComplex (c : ι → EuclideanSpace ℝ (Fin d)) {a α : ℝ}
    (h : 2 * a ≤ α) :
    PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) a) ≤
      ripsComplex (fun i j => dist (c i) (c j)) α := by
  intro σ hσ
  obtain ⟨hne, -, x, hx⟩ := PreAbstractSimplicialComplex.mem_nerve_iff.1 hσ
  rw [mem_iInter₂] at hx
  refine ⟨hne, fun i hi j hj => ?_⟩
  have h1 : dist x (c i) ≤ a := hx i hi
  have h2 : dist x (c j) ≤ a := hx j hj
  linarith [dist_triangle_left (c i) (c j) x]

omit [Finite ι] in
/-- **Jung's theorem for Vietoris–Rips and Čech complexes.** Let `θ ≥ 0` be a number with
`d ≤ 2 (d + 1) θ²`. Then the Vietoris–Rips complex of points of `ℝᵈ` at the scale `α` is contained
in the Čech complex at the scale `θ α`. -/
theorem ripsComplex_le_nerve_closedBall (c : ι → EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hθd : (d : ℝ) ≤ 2 * (d + 1) * θ ^ 2) (α : ℝ) :
    ripsComplex (fun i j => dist (c i) (c j)) α ≤
      PreAbstractSimplicialComplex.nerve univ (fun i => closedBall (c i) (θ * α)) := by
  intro σ hσ
  obtain ⟨⟨i₀, hi₀⟩, hσ⟩ := hσ
  have hα : 0 ≤ α := dist_nonneg.trans (hσ i₀ hi₀ i₀ hi₀)
  let A : Set (EuclideanSpace ℝ (Fin d)) := c '' σ
  have hA : A.Finite := σ.finite_toSet.image c
  have hAne : A.Nonempty := ⟨_, i₀, hi₀, rfl⟩
  obtain ⟨x, hx⟩ := exists_isCircumcenter_of_proper hA.isBounded hAne
  have hdiam : diam A ≤ α := by
    refine diam_le_of_forall_dist_le hα ?_
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact hσ i hi j hj
  have hjung := Jung.euclidean_jung (EuclideanSpace ℝ (Fin d)) hA.isCompact
  rw [finrank_euclideanSpace_fin] at hjung
  have hd : (0 : ℝ) < 2 * (d + 1) := by positivity
  have h1 : circumradius A ^ 2 ≤ (θ * α) ^ 2 := by
    have h2 : diam A ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ diam_nonneg hdiam 2
    have h3 : (d : ℝ) * diam A ^ 2 ≤ 2 * (d + 1) * θ ^ 2 * α ^ 2 :=
      mul_le_mul hθd h2 (sq_nonneg _) (by positivity)
    refine le_of_mul_le_mul_left ?_ hd
    linarith [hjung.trans h3, show (2 : ℝ) * (d + 1) * (θ * α) ^ 2 =
      2 * (d + 1) * θ ^ 2 * α ^ 2 by ring]
  have h4 : circumradius A ≤ θ * α := (abs_le.1 (abs_le_of_sq_le_sq h1 (mul_nonneg hθ hα))).2
  refine PreAbstractSimplicialComplex.mem_nerve_iff.2 ⟨⟨i₀, hi₀⟩, subset_univ _, x,
    mem_iInter₂.2 fun i hi => ?_⟩
  rw [mem_closedBall, dist_comm]
  exact ((dist_le_radiusAt hA.isBounded ⟨i, hi, rfl⟩ x).trans_eq hx).trans h4

/-- **The homology of `X` from two Vietoris–Rips complexes of a sample.** Let `X ⊆ ℝᵈ` be a set of
reach at least `τ`, and let the finitely many points `c i` be such that every point of `X` has
distance at most `ε` from one of them, and every one of them has distance at most `η` from a point
of `X`. Let `θ ≥ 1 / 2` be a number with `d ≤ 2 (d + 1) θ²`; for example `θ = 1 / √2`, or for `d ≥
1` Jung's constant `√(d / (2 (d + 1)))`. If `2 ε ≤ α`, `2 (θ α + η + ε) ≤ β` and `θ β + η < τ`, then
the map in homology for the inclusion of the Vietoris–Rips complexes at the scales `α ≤ β` is an
epimorphism to the homology of `X` followed by a monomorphism. -/
theorem exists_epi_mono_rips (h : HasReachAtLeast X τ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ η) {θ α β : ℝ}
    (hθ : 1 / 2 ≤ θ) (hθd : (d : ℝ) ≤ 2 * (d + 1) * θ ^ 2) (hα : 2 * ε ≤ α)
    (hαβ : 2 * (θ * α + η + ε) ≤ β) (hβ : θ * β + η < τ)
    (hle : ripsComplex (fun i j => dist (c i) (c j)) α ≤
      ripsComplex (fun i j => dist (c i) (c j)) β) :
    ∃ (p : ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (ripsComplex (fun i j => dist (c i) (c j)) α)))) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (ripsComplex (fun i j => dist (c i) (c j)) β))))),
      Epi p ∧ Mono j ∧ p ≫ j = complexHomologyMap C R i hle := by
  have hθ0 : 0 ≤ θ := by linarith
  have h1 : 1 / 2 * α ≤ θ * α := mul_le_mul_of_nonneg_right hθ (by linarith)
  have h2 : 1 / 2 * β ≤ θ * β := mul_le_mul_of_nonneg_right hθ (by nlinarith)
  exact exists_epi_mono_of_le_nerve C R i h hε hη hX hc (a₁ := α / 2) (a₂ := θ * α) (a₃ := β / 2)
    (a₄ := θ * β) (nerve_closedBall_le_ripsComplex c (by linarith))
    (ripsComplex_le_nerve_closedBall c hθ0 hθd α) (nerve_closedBall_le_ripsComplex c (by linarith))
    (ripsComplex_le_nerve_closedBall c hθ0 hθd β) (by linarith) (by linarith) (by linarith)
    (by linarith) hβ hle

/-- **Two explicit scales for Vietoris–Rips complexes.** Let `X ⊆ ℝᵈ` be a set of reach at least
`τ`, and let the finitely many points `c i` be such that every point of `X` has distance at most `ε`
from one of them, and every one of them has distance at most `ε` from a point of `X`. If
`(3 + 2 √2) ε < τ`, then the map in homology for the inclusion of the Vietoris–Rips complexes at the
scales `2 ε` and `(4 + 2 √2) ε` is an epimorphism to the homology of `X` followed by a
monomorphism. -/
theorem exists_epi_mono_rips_of_hausdorff (h : HasReachAtLeast X τ) (hε : 0 ≤ ε)
    (hX : ∀ x ∈ X, ∃ i, dist x (c i) ≤ ε) (hc : ∀ i, ∃ x ∈ X, dist (c i) x ≤ ε)
    (hτ : (3 + 2 * √2) * ε < τ)
    (hle : ripsComplex (fun i j => dist (c i) (c j)) (2 * ε) ≤
      ripsComplex (fun i j => dist (c i) (c j)) ((4 + 2 * √2) * ε)) :
    ∃ (p : ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (ripsComplex (fun i j => dist (c i) (c j)) (2 * ε))))) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of X))
      (j : ((singularHomologyFunctor C i).obj R).obj (TopCat.of X) ⟶
        ((singularHomologyFunctor C i).obj R).obj (TopCat.of (Realization (onVertices
          (ripsComplex (fun i j => dist (c i) (c j)) ((4 + 2 * √2) * ε)))))),
      Epi p ∧ Mono j ∧ p ≫ j = complexHomologyMap C R i hle := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h1 : 1 ≤ √2 := Real.one_le_sqrt.2 one_le_two
  refine exists_epi_mono_rips C R i h hε hε hX hc (θ := √2 / 2) (by linarith) ?_ le_rfl
    (by nlinarith) (by nlinarith) hle
  rw [div_pow, h2]
  linarith

end Reach

end TopComb.HomologyInference
