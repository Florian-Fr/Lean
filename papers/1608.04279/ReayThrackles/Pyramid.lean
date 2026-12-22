module

public import ReayThrackles.Thrackle.LinearBasic
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

/-!
# The square-pyramid remark after Theorem 5.1

Section 5 of arXiv:1608.04279 remarks that Theorem 5.1 fails if condition (ii) of a
`(d − 1)`-thrackle, that any two facets meet in a `(d − 2)`-ball, is weakened to a contractible
intersection: on the square pyramid with base `1, 2, 3, 4` in cyclic order and apex `5`, the four
triangles of the pyramid, the triangle `1, 2, 3` with its three cyclic copies and the triangles
`1, 3, 5` and `2, 4, 5` are ten facets with ten ridges, any two of them meet in a ball of dimension
at most two, and `3 · 10 > 2 · 10`.

* `WeakLinThrackle V d`: `LinThrackle V d` with condition (ii) weakened to a contractible
  intersection of any two facet images;
* `pyramid_remark`: the pyramid gives a `WeakLinThrackle (Fin 5) 3` with ten facets and ten ridges
  for which `3m ≤ 2n` fails; any two facet images meet in a set of affine dimension at most two.

The vertices `1, …, 5` are `0, …, 4` in Lean, with the base `(0,0,0), (2,0,0), (2,2,0), (0,2,0)`
and the apex `(1,1,1)`.
-/

noncomputable section

open Finset Module

namespace ReayThrackles

/-- A linear `(d − 1)`-thrackle in the weaker sense of the remark after Theorem 5.1 of
arXiv:1608.04279: as `LinThrackle V d`, but any two distinct facet images only need to meet in a
contractible set. -/
structure WeakLinThrackle (V : Type*) [DecidableEq V] (d : ℕ) where
  facets : Finset (Finset V)
  card_facet : ∀ σ ∈ facets, σ.card = d
  p : V → EuclideanSpace ℝ (Fin d)
  embed : ∀ σ ∈ facets, AffineIndependent ℝ (fun v : (σ : Set V) => p v)
  meet : ∀ σ ∈ facets, ∀ τ ∈ facets, σ ≠ τ →
    ContractibleSpace ↥(convexHull ℝ (p '' (σ : Set V)) ∩ convexHull ℝ (p '' (τ : Set V)))

/-- Three points of `ℝ³` whose difference vectors have a nonzero `2 × 2` minor are not
collinear. -/
theorem not_collinear_of_minor {x y z : EuclideanSpace ℝ (Fin 3)} (i j : Fin 3)
    (h : (y i - x i) * (z j - x j) - (y j - x j) * (z i - x i) ≠ 0) :
    ¬ Collinear ℝ ({x, y, z} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hc
  rw [collinear_iff_of_mem (p₀ := x) (by simp)] at hc
  obtain ⟨v, hv⟩ := hc
  obtain ⟨r, hr⟩ := hv y (by simp)
  obtain ⟨s, hs⟩ := hv z (by simp)
  apply h
  rw [hr, hs]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Affine independence of the three vertex images of a facet `{i, j, k}`, for an injective
placement. -/
theorem affineIndependent_triple {V : Type*} [DecidableEq V] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : V → E} (hp : Function.Injective p) {i j k : V}
    (h : AffineIndependent ℝ ![p i, p j, p k]) :
    AffineIndependent ℝ (fun v : (({i, j, k} : Finset V) : Set V) => p v) := by
  have hr := h.range
  have hmem : ∀ v : (({i, j, k} : Finset V) : Set V), p v ∈ Set.range ![p i, p j, p k] := by
    rintro ⟨v, hv⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let f : (({i, j, k} : Finset V) : Set V) ↪ Set.range ![p i, p j, p k] :=
    ⟨fun v => ⟨p v, hmem v⟩, fun v w hvw => Subtype.ext (hp (congrArg Subtype.val hvw))⟩
  exact hr.comp_embedding f

/-- The vertices of the square pyramid: the base `(0,0,0), (2,0,0), (2,2,0), (0,2,0)` in cyclic
order and the apex `(1,1,1)`. -/
def pyramidPoint : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 0, 0], !₂[2, 0, 0], !₂[2, 2, 0], !₂[0, 2, 0], !₂[1, 1, 1]]

/-- The ten facets of the remark: the four triangles of the pyramid, the triangle `0, 1, 2` with its
three cyclic copies, and the triangles `0, 2, 4` and `1, 3, 4`. -/
def pyramidFacets : Finset (Finset (Fin 5)) :=
  {{0, 1, 4}, {1, 2, 4}, {2, 3, 4}, {3, 0, 4}, {0, 1, 2}, {1, 2, 3}, {2, 3, 0}, {3, 0, 1},
    {0, 2, 4}, {1, 3, 4}}

theorem pyramidPoint_injective : Function.Injective pyramidPoint := by
  intro i j h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  fin_cases i <;> fin_cases j <;> simp [pyramidPoint] at h0 h1 h2 ⊢

theorem pyramid_share_vertex :
    ∀ σ ∈ pyramidFacets, ∀ τ ∈ pyramidFacets, ∃ v ∈ σ, v ∈ τ := by
  decide

theorem pyramid_embed (σ : Finset (Fin 5)) (hσ : σ ∈ pyramidFacets) :
    AffineIndependent ℝ (fun v : (σ : Set (Fin 5)) => pyramidPoint v) := by
  simp only [pyramidFacets, mem_insert, mem_singleton] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · refine affineIndependent_triple pyramidPoint_injective
      (affineIndependent_iff_not_collinear_set.2 ?_)
    first
    | (apply not_collinear_of_minor 0 1; norm_num [pyramidPoint]; done)
    | (apply not_collinear_of_minor 0 2; norm_num [pyramidPoint])

/-- The square pyramid of the remark as a `WeakLinThrackle (Fin 5) 3`. -/
def pyramidThrackle : WeakLinThrackle (Fin 5) 3 where
  facets := pyramidFacets
  card_facet := by decide
  p := pyramidPoint
  embed := pyramid_embed
  meet σ hσ τ hτ _ := by
    obtain ⟨v, hvσ, hvτ⟩ := pyramid_share_vertex σ hσ τ hτ
    exact ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).contractibleSpace
      ⟨pyramidPoint v, subset_convexHull ℝ _ ⟨v, hvσ, rfl⟩,
        subset_convexHull ℝ _ ⟨v, hvτ, rfl⟩⟩

/-- **The square-pyramid remark after Theorem 5.1** of arXiv:1608.04279: with condition (ii)
weakened to contractible intersections, the pyramid gives a `2`-thrackle in `ℝ³` with ten facets
and ten ridges, any two of whose facets meet in a set of affine dimension at most two, and the
inequality `dm ≤ 2n` of Theorem 5.1 (`d = 3`) fails. -/
theorem pyramid_remark :
    ∃ K : WeakLinThrackle (Fin 5) 3, K.facets.card = 10 ∧ (facetRidges 3 K.facets).card = 10 ∧
      ¬ 3 * K.facets.card ≤ 2 * (facetRidges 3 K.facets).card ∧
      ∀ σ ∈ K.facets, ∀ τ ∈ K.facets, finrank ℝ (vectorSpan ℝ
        (convexHull ℝ (K.p '' (σ : Set (Fin 5))) ∩
          convexHull ℝ (K.p '' (τ : Set (Fin 5))))) ≤ 2 := by
  refine ⟨pyramidThrackle, by decide, by decide, by decide, fun σ hσ τ _ => ?_⟩
  have hc : σ.card = 2 + 1 := pyramidThrackle.card_facet σ hσ
  have hle := finrank_vectorSpan_image_finset_le ℝ pyramidPoint σ hc
  have hsub : vectorSpan ℝ (convexHull ℝ (pyramidPoint '' (σ : Set (Fin 5))) ∩
      convexHull ℝ (pyramidPoint '' (τ : Set (Fin 5)))) ≤
      vectorSpan ℝ ((σ.image pyramidPoint : Finset _) : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine (vectorSpan_mono ℝ Set.inter_subset_left).trans (le_of_eq ?_)
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, coe_image]
  exact (Submodule.finrank_mono hsub).trans hle

end ReayThrackles
