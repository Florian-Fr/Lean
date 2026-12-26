module

public import TopComb.CohenMacaulay.Shellable
public import TopComb.ComplexClasses.FacetCollapses
public import TopComb.ComplexClasses.ShellingOrders
public import TopComb.ComplexClasses.Strictness
public import TopComb.StellarMoves.VertexDecomposable

/-!
# Section 11: shellable, vertex-decomposable and constructible complexes

A. Björner, *Topological methods*, item 11.2, p. 1854.

`K.IsPure d` says that every face of `K` lies in a face with `d + 1` vertices. `K.IsShellable d` is
shellability in dimension `d`. `IsConstructible K n` says that `K` is constructible of dimension
`n - 1`.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TopComb TopComb.Nerve TopComb.ComplexClasses
  TopologicalSpace
open scoped ContinuousMap

namespace TopologicalMethods

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {d k : ℕ}

/-! ### Collapses of facets, and shellability -/

/-- **11.2** (p. 1854), `(k, d)`-collapses: `K` is pure of dimension `d`, the face `σ` of dimension
`k` lies in exactly one face `τ` of dimension `d`, and `L = K ∖ {γ | σ ⊆ γ ⊆ τ}`. -/
theorem item_11_2_facetCollapse : IsFacetCollapse d k K L ↔ K.IsPure d ∧
    ∃ σ ∈ K, ∃ τ ∈ K, σ.card = k + 1 ∧ τ.card = d + 1 ∧ σ ⊆ τ ∧
      (∀ ρ ∈ K, ρ.card = d + 1 → σ ⊆ ρ → ρ = τ) ∧ ∀ γ, γ ∈ L ↔ γ ∈ K ∧ ¬ (σ ⊆ γ ∧ γ ⊆ τ) :=
  Iff.rfl

/-- **11.2** (p. 1854): a `(k, d)`-collapse with `σ ≠ τ`, which means `k < d`, does not change the
homotopy type. -/
theorem item_11_2_facetCollapse_homotopyEquiv (h : IsFacetCollapse d k K L) (hk : k < d) :
    Nonempty (Poly L ≃ₕ Poly K) :=
  h.nonempty_homotopyEquiv hk

/-- **11.2** (p. 1854), shellable complexes by collapses: a complex with at least one face is
shellable of dimension `d` if and only if it can be reduced to a single `d`-simplex by a sequence of
`(k, d)`-collapses with `0 ≤ k ≤ d`. -/
theorem item_11_2_shellable (hK : K ≠ ⊥) : K.IsShellable d ↔ ∃ V : Finset ι, V.card = d + 1 ∧
    Relation.ReflTransGen (fun A B => ∃ k ≤ d, IsFacetCollapse d k A B) K (simplex V) :=
  ⟨fun h => isShellable_iff_reflTransGen.1 ⟨h, hK⟩, fun h => (isShellable_iff_reflTransGen.2 h).1⟩

/-- **11.2** (p. 1854), shellings: a pure complex `K` of dimension `d` is shellable if and only if
its `d`-faces can be ordered `F 0, …, F (m - 1)` such that for `0 < k` the intersection of the
boundary complex of `F k` with the union of the boundary complexes of the earlier facets is pure of
dimension `d - 1`. The empty face is counted, with dimension `-1`. -/
theorem item_11_2_shelling (hK : K.IsPure d) : K.IsShellable d ↔
    ∃ (m : ℕ) (F : Fin m → Finset ι), Function.Injective F ∧
      Set.range F = {σ | σ ∈ K ∧ σ.card = d + 1} ∧ ∀ k : Fin m, 0 < k.1 →
        HasDimension (boundaryIntersection F k) (d - 1) ∧
          ∀ σ ∈ augFaces (boundaryIntersection F k), ∃ τ ∈ augFaces (boundaryIntersection F k),
            σ ⊆ τ ∧ τ.card = d := by
  constructor
  · intro h
    obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 h
    have hc := (isShellingOrder_iff.1 hF).1
    refine ⟨m, F, hF.injective, Set.ext fun σ => ⟨?_, ?_⟩,
      (isShellingOrder_iff_boundary hc hF.injective).1 hF⟩
    · rintro ⟨i, rfl⟩
      exact ⟨mem_ofFacets_iff.2 ⟨card_pos.1 (hc i ▸ Nat.succ_pos d), i, Subset.rfl⟩, hc i⟩
    · rintro ⟨hσ, hcard⟩
      obtain ⟨-, i, hi⟩ := mem_ofFacets_iff.1 hσ
      exact ⟨i, (eq_of_subset_of_card_le hi (by rw [hc, hcard])).symm⟩
  · rintro ⟨m, F, hinj, hF, h⟩
    have hmem : ∀ i, F i ∈ K ∧ (F i).card = d + 1 := fun i => by
      have : F i ∈ Set.range F := ⟨i, rfl⟩
      rwa [hF] at this
    refine isShellable_iff.2 ⟨m, F,
      (isShellingOrder_iff_boundary (fun i => (hmem i).2) hinj).2 h, SetLike.ext fun σ => ?_⟩
    rw [mem_ofFacets_iff]
    constructor
    · intro hσ
      obtain ⟨τ, hτ, hστ, hcard⟩ := hK.exists_coface hσ
      obtain ⟨i, rfl⟩ : τ ∈ Set.range F := hF ▸ ⟨hτ, hcard⟩
      exact ⟨(K.isRelLowerSet_faces hσ).1, i, hστ⟩
    · rintro ⟨hne, i, hi⟩
      exact (K.isRelLowerSet_faces (hmem i).1).2 hi hne

/-- **11.2** (p. 1854), the second description of shellings: an order `F 0, …, F (m - 1)` of sets
with `d + 1` elements is a shelling if and only if for all `i < k` there is `j < k` such that
`F i ∩ F k ⊆ F j ∩ F k` and `dim (F j ∩ F k) = d - 1`. -/
theorem item_11_2_shelling_iff [DecidableEq ι] {m : ℕ} {F : Fin m → Finset ι}
    (hF : ∀ i, (F i).card = d + 1) (hinj : Function.Injective F) :
    (∀ k : Fin m, 0 < k.1 → HasDimension (boundaryIntersection F k) (d - 1) ∧
        ∀ σ ∈ augFaces (boundaryIntersection F k), ∃ τ ∈ augFaces (boundaryIntersection F k),
          σ ⊆ τ ∧ τ.card = d) ↔
      ∀ i k, i < k → ∃ j < k, F i ∩ F k ⊆ F j ∩ F k ∧ (F j ∩ F k).card = d :=
  (isShellingOrder_iff_boundary hF hinj).symm.trans (isShellingOrder_iff_card_inter hF)

/-! ### Vertex-decomposable and constructible complexes -/

/-- **11.2** (p. 1854), vertex-decomposable complexes: `K` is vertex-decomposable if and only if it
is pure, and `K = ∅`, or `K` is a single vertex, or the link and the deletion of some vertex `x` are
vertex-decomposable. The class `IsVertexDecomposable` is the least one with this property. -/
theorem item_11_2_vertexDecomposable [DecidableEq ι] : IsVertexDecomposable K ↔
    (∃ d, K.IsPure d) ∧ (K = ⊥ ∨ (∃ v, K = point v) ∨
      ∃ x, {x} ∈ K ∧ IsVertexDecomposable (link K {x}) ∧
        IsVertexDecomposable (deletion K {x})) := by
  rw [isVertexDecomposable_iff]
  refine and_congr_right fun _ => ⟨fun h => h.imp_right .inr, ?_⟩
  rintro (h | ⟨v, rfl⟩ | h)
  · exact .inl h
  · have h := isVertexDecomposable_simplex ({v} : Finset ι)
    rw [show simplex {v} = point v from SetLike.ext fun σ => by
      rw [mem_simplex, mem_point]
      exact ⟨fun h => (subset_singleton_iff.1 h.2).resolve_left h.1.ne_empty,
        by rintro rfl; exact ⟨singleton_nonempty v, Subset.rfl⟩⟩] at h
    exact (isVertexDecomposable_iff.1 h).2
  · exact .inr h

/-- **11.2** (p. 1854), the least class: a property of complexes that holds for `∅`, and that passes
from the link and the deletion of a vertex to a pure complex, holds for all vertex-decomposable
complexes. -/
theorem item_11_2_vertexDecomposable_induction [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι → Prop} (h₁ : P ⊥)
    (h₂ : ∀ K x, (∃ d, K.IsPure d) → {x} ∈ K → P (link K {x}) → P (deletion K {x}) → P K)
    (h : IsVertexDecomposable K) : P K :=
  h.induction h₁ fun K v hp hv _ _ hl hd => h₂ K v hp hv hl hd

/-- **11.2** (p. 1854): every simplex is vertex-decomposable. -/
theorem item_11_2_simplex_vertexDecomposable (V : Finset ι) : IsVertexDecomposable (simplex V) := by
  classical
  exact isVertexDecomposable_simplex V

/-- **11.2** (p. 1854): every boundary of a simplex is vertex-decomposable. -/
theorem item_11_2_simplexBoundary_vertexDecomposable (V : Finset ι) :
    IsVertexDecomposable (simplexBoundary V) := by
  classical
  exact StellarMoves.isVertexDecomposable_simplexBoundary V

/-- **11.2** (p. 1854), constructible complexes: they form the least class that contains all
simplices, including the empty complex, and that contains `Y ∪ Z` if it contains `Y`, `Z` and
`Y ∩ Z` and `dim Y = dim Z = 1 + dim (Y ∩ Z)`. The dimension of the empty complex is `-1`. -/
theorem item_11_2_constructible : (∃ n, IsConstructible K n) ↔
    ∀ P : PreAbstractSimplicialComplex ι → Prop, (∀ V : Finset ι, P (simplex V)) →
      (∀ Y Z d, P Y → P Z → P (Y ⊓ Z) → HasDimension Y (1 + d) → HasDimension Z (1 + d) →
        HasDimension (Y ⊓ Z) d → P (Y ⊔ Z)) → P K :=
  exists_isConstructible_iff

/-- **11.2** (p. 1854), the parameter of `IsConstructible`: if `IsConstructible K n` holds, then `K`
has dimension `n - 1`. -/
theorem item_11_2_constructible_dimension {n : ℕ} (h : IsConstructible K n) :
    HasDimension K (n - 1) :=
  h.hasDimension

/-! ### The implications -/

/-- **11.2** (p. 1854): vertex-decomposable complexes are shellable. -/
theorem item_11_2_vertexDecomposable_shellable (hd : K.IsPure d) (h : IsVertexDecomposable K) :
    K.IsShellable d := by
  classical
  exact h.isShellable hd

/-- **11.2** (p. 1854), the converse is false: a complex with six vertices and ten triangles is
shellable, but not vertex-decomposable. -/
theorem item_11_2_shellable_not_vertexDecomposable :
    (ofFacets tenTriangles).IsShellable 2 ∧ ¬ IsVertexDecomposable (ofFacets tenTriangles) :=
  ⟨isShellable_tenTriangles, not_isVertexDecomposable_tenTriangles⟩

/-- **11.2** (p. 1854): shellable complexes with at least one face are constructible. -/
theorem item_11_2_shellable_constructible (hK : K ≠ ⊥) (h : K.IsShellable d) :
    IsConstructible K (d + 1) := by
  classical
  exact IsShellable.isConstructible h hK

/-- **11.2** (p. 1854), the converse is false: a complex with ten vertices and twenty-one triangles
is constructible, but not shellable. -/
theorem item_11_2_constructible_not_shellable :
    IsConstructible gluedTriangles 3 ∧ ∀ d, ¬ gluedTriangles.IsShellable d :=
  ⟨isConstructible_gluedTriangles, not_isShellable_gluedTriangles⟩

/-- **11.2** (p. 1854): constructible complexes of dimension `d` are `(d - 1)`-connected. -/
theorem item_11_2_constructible_connected (h : IsConstructible K (d + 1)) :
    IsConnBelow d (Poly K) :=
  h.isConnBelow_poly

/-- **11.2** (p. 1854), the converse is false: two triangles with a common vertex form a pure
complex of dimension `2` that is `1`-connected and even contractible, but not constructible. -/
theorem item_11_2_connected_not_constructible :
    twoTriangles.IsPure 2 ∧ ContractibleSpace (Poly twoTriangles) ∧
      IsConnBelow 2 (Poly twoTriangles) ∧ ∀ n, ¬ IsConstructible twoTriangles n :=
  ⟨isPure_twoTriangles, contractibleSpace_twoTriangles,
    have := contractibleSpace_twoTriangles
    IsConnBelow.of_contractibleSpace 2, not_isConstructible_twoTriangles⟩

/-! ### Links -/

/-- **11.2** (p. 1854): links of shellable complexes are shellable. The link of a facet is empty;
the statement holds for all finite sets `σ`, since the link of a set that is not a face is empty. -/
theorem item_11_2_link_shellable [DecidableEq ι] (h : K.IsShellable d) (σ : Finset ι) :
    (link K σ).IsShellable (d - σ.card) := by
  by_cases hd : σ.card ≤ d
  · exact isShellable_link h hd
  · have hbot : link K σ = ⊥ := by
      refine eq_bot_iff.2 fun τ hτ => ?_
      have h₁ := card_le_of_mem_link h.isPure hτ
      have h₂ := card_pos.2 ((link K σ).isRelLowerSet_faces hτ).1
      omega
    rw [hbot]
    exact isShellable_bot _

/-- **11.2** (p. 1854): links of constructible complexes are constructible. -/
theorem item_11_2_link_constructible [DecidableEq ι] {n : ℕ} (h : IsConstructible K n)
    {σ : Finset ι} (hσ : σ ∈ K) : IsConstructible (link K σ) (n - σ.card) :=
  h.link (.inr hσ)

end TopologicalMethods
