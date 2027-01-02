module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TopComb.QuasitoricManifolds.Resolution.ChromaticNumbers

/-!
# Buchstaber numbers over a field

Let `F` be a field. For a simplicial complex `K` let `ℓ_F(K)` be the least `ℓ` such that the
vertices of `K` can be labelled by vectors of `F^ℓ` whose restriction to every simplex is linearly
independent, that is, such that `K` has a nondegenerate simplicial map to the complex of the
linearly independent subsets of `F^ℓ`. The Buchstaber number of `K` over `F` is the number of
vertices minus `ℓ_F(K)`; for `F = 𝔽_p` it is the mod `p` Buchstaber invariant.

## Main results

* `TopComb.QuasitoricManifolds.universalRank`, `TopComb.QuasitoricManifolds.fieldBuchstaberNumber`:
  the numbers.
* `TopComb.QuasitoricManifolds.universalRank_facetComplex_eq_iff`: for a simple polytope of
  dimension `n` the number `ℓ_F` of the complex of the facets is `n` if and only if there is a
  nonsingular labelling with values in `F^n`.

## References

* Dj. Baralić, A. Vavpetič, A. Vučić, *Universal complexes in toric topology*, Results Math. 78
  (2023), Paper No. 218.
* Dj. Baralić, A. Vavpetič, A. Vučić, *Mod p Buchstaber invariant*, Proc. Steklov Inst. Math. 326
  (2024), 21–36.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope

namespace TopComb.QuasitoricManifolds

variable (F : Type*) [Field F] {ι : Type*}

/-- **The number `ℓ_F(K)`**: the least `ℓ` for which there are vectors in `F^ℓ` for the vertices of
`K` such that the vectors of the vertices of every simplex are linearly independent. -/
noncomputable def universalRank (K : PreAbstractSimplicialComplex ι) : ℕ :=
  sInf {l | ∃ v : ι → Fin l → F, ∀ σ ∈ K, LinearIndepOn F v (σ : Set ι)}

/-- **The Buchstaber number of `K` over the field `F`**: the number of vertices minus
`ℓ_F(K)`. -/
noncomputable def fieldBuchstaberNumber [Fintype ι] (K : PreAbstractSimplicialComplex ι) : ℕ :=
  Fintype.card ι - universalRank F K

variable {F}

/-- The number `ℓ_F(K)` is attained. -/
theorem exists_linearIndepOn_universalRank [Fintype ι] (K : PreAbstractSimplicialComplex ι) :
    ∃ v : ι → Fin (universalRank F K) → F, ∀ σ ∈ K, LinearIndepOn F v (σ : Set ι) := by
  refine Nat.sInf_mem (s := {l | ∃ v : ι → Fin l → F, ∀ σ ∈ K, LinearIndepOn F v (σ : Set ι)})
    ⟨Fintype.card ι, fun i => Pi.basisFun F _ (Fintype.equivFin ι i), fun σ _ => ?_⟩
  exact ((Pi.basisFun F _).linearIndependent.comp _ (Fintype.equivFin ι).injective).linearIndepOn σ

/-- Vectors in `F^l` that are linearly independent on every simplex give `ℓ_F(K) ≤ l`. -/
theorem universalRank_le {K : PreAbstractSimplicialComplex ι} {l : ℕ} (v : ι → Fin l → F)
    (h : ∀ σ ∈ K, LinearIndepOn F v (σ : Set ι)) : universalRank F K ≤ l :=
  Nat.sInf_le ⟨v, h⟩

/-- The number `ℓ_F(K)` is at least the number of elements of any simplex. -/
theorem card_le_universalRank [Fintype ι] {K : PreAbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : σ.card ≤ universalRank F K := by
  obtain ⟨v, hv⟩ := exists_linearIndepOn_universalRank (F := F) K
  have h := (hv σ hσ).fintype_card_le_finrank
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- **Simple polytopes with the smallest possible number `ℓ_F`.** For the complex of the facets of a
simple polytope of dimension `n ≥ 1` the number `ℓ_F` is at least `n`, and it is `n` if and only if
there is a nonsingular labelling of the facets by vectors of `F^n`. -/
theorem universalRank_facetComplex_eq_iff [Fintype {G // IsFacet P G}] (hP : IsPolytope P)
    (hs : IsSimple P) {n : ℕ} (hd : affineDim P = n) (hn : 1 ≤ n) :
    n ≤ universalRank F (facetComplex P) ∧ (universalRank F (facetComplex P) = n ↔
      ∃ ν : Set E → Fin n → F, IsNonsingularLabelling F P ν) := by
  classical
  have hne : P.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [affineDim, vectorSpan_empty, finrank_bot] at hd
    omega
  -- the facets through a vertex
  let σ (v : E) : Finset {G // IsFacet P G} := {G | v ∈ G.1}
  have hmem (v : E) (G : {G // IsFacet P G}) : G ∈ σ v ↔ v ∈ G.1 := by simp [σ]
  have himage (v : E) : Subtype.val '' (σ v : Set {G // IsFacet P G}) =
      {G | IsFacet P G ∧ v ∈ G} := by
    ext G
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G.2, (hmem v G).1 hG⟩
    · rintro ⟨hG, hv⟩
      exact ⟨⟨G, hG⟩, (hmem v _).2 hv, rfl⟩
  have hcard {v : E} (hv : v ∈ P.extremePoints ℝ) : (σ v).card = n := by
    rw [← hd, ← (isSimpleVertex_iff_ncard_facets hP hv).1 (hs.isSimpleVertex hv), ← himage v,
      ncard_image_of_injective _ Subtype.val_injective, ncard_coe_finset]
  have hσ {v : E} (hv : v ∈ P.extremePoints ℝ) : σ v ∈ facetComplex P :=
    ⟨Finset.card_pos.1 (by rw [hcard hv]; omega), v, fun G hG => (hmem v G).1 hG⟩
  have h1 : n ≤ universalRank F (facetComplex P) := by
    obtain ⟨v, hv, -⟩ := exists_extremePoint_mem hP (isFace_self P) hne
    exact hcard hv ▸ card_le_universalRank (hσ hv)
  refine ⟨h1, fun h => ?_, ?_⟩
  · have h2 := exists_linearIndepOn_universalRank (F := F) (facetComplex P)
    rw [h] at h2
    obtain ⟨w, hw⟩ := h2
    let ν : Set E → Fin n → F := fun G => if hG : IsFacet P G then w ⟨G, hG⟩ else 0
    have hνw (G : {G // IsFacet P G}) : ν G.1 = w G := dite_eq_left G.2
    refine ⟨ν, fun v hv => ?_⟩
    have h3 : LinearIndepOn F (ν ∘ Subtype.val) (σ v : Set {G // IsFacet P G}) :=
      (hw _ (hσ hv)).congr fun G _ => (hνw G).symm
    rw [← himage v]
    refine ⟨h3.image_of_comp, ?_⟩
    rw [← image_comp, image_eq_range]
    refine LinearIndependent.span_eq_top_of_card_eq_finrank' h3 ?_
    simp [hcard hv]
  · rintro ⟨ν, hν⟩
    refine le_antisymm (universalRank_le (fun G => ν G.1) fun τ hτ => ?_) h1
    obtain ⟨-, v, hv, hτv⟩ := (mem_facetComplex_iff_exists_vertex hP).1 hτ
    have h2 := (himage v ▸ (hν v hv).1).comp_of_image Subtype.val_injective.injOn
    exact h2.mono fun G hG => (hmem v G).2 (hτv G hG)

end TopComb.QuasitoricManifolds
