module

public import TopComb.Embedding.Spaces
public import TopComb.Por.StretchedSeq

@[expose] public section

/-!
# Almost-embeddings on the stretched moment curve

If any two vertex-disjoint faces of a complex have at most `d + 1` vertices together, the linear
map sending the vertices to the stretched moment curve in `ℝ^d` is an almost-embedding: any
`d + 1` points of the curve are affinely independent (`affineIndependent_stretchedPts`). This
gives the almost-embeddings of Corollaries 1.1 and 1.2 of arXiv:2010.11996. The core lemma
`momentCurveMap_eq_of_card_le` also gives an embedding in `ℝ^(2p+1)` of every complex whose faces
have at most `p + 1` vertices, used for Theorem 1.9 of arXiv:2107.09816.
-/

noncomputable section

open Finset Topology

namespace TopComb.Embedding

/-- The linear map sending the vertex `v` to the point `v` of the stretched moment curve
in `ℝ^d`, restricted to the realization of a complex. -/
def momentCurveMap {N : ℕ} (K : Cx N) (d : ℕ) : C(K.space, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun x => WithLp.toLp 2 (∑ v, x.val v • stretchedPts d (N+1) v),
    (PiLp.continuous_toLp 2 _).comp (continuous_finsetSum _ fun v _ =>
      ((continuous_apply v).comp continuous_subtype_val).smul continuous_const)⟩

/-- Two points whose supports have at most `d + 1` vertices together are equal if their images
under the stretched moment-curve map in `ℝ^d` are equal: those vertices go to affinely
independent points. -/
theorem momentCurveMap_eq_of_card_le {N d : ℕ} (K : Cx N) {x y : K.space}
    (hS : (supp x.val ∪ supp y.val).card ≤ d + 1)
    (heq : momentCurveMap K d x = momentCurveMap K d y) : x = y := by
  classical
  set S := supp x.val ∪ supp y.val
  let p : Fin (N+1) → Fin d → ℝ := stretchedPts d (N+1)
  have hind : AffineIndependent ℝ (fun v : S => p v.val) := by
    have h := (affineIndependent_stretchedPts hS
      (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))).comp_embedding
      S.equivFin.toEmbedding
    convert h using 1
    funext v
    simp [p]
  have hsum (z : K.space) (hz : supp z.val ⊆ S) : ∑ v : S, z.val v.val = 1 := by
    rw [sum_coe_sort S (fun v => z.val v), ← z.property.2.1]
    exact sum_subset (subset_univ S) fun v _ hv => notMem_supp.mp fun h => hv (hz h)
  have hpts (z : K.space) (hz : supp z.val ⊆ S) :
      ∑ v : S, z.val v.val • p v.val = ∑ v, z.val v • p v := by
    rw [sum_coe_sort S (fun v => z.val v • p v)]
    exact sum_subset (subset_univ S) fun v _ hv => by
      rw [notMem_supp.mp fun h => hv (hz h), zero_smul]
  have hx : supp x.val ⊆ S := subset_union_left
  have hy : supp y.val ⊆ S := subset_union_right
  let w : S → ℝ := fun v => x.val v.val - y.val v.val
  have hw : ∑ v, w v = 0 := by
    simp only [w, sum_sub_distrib, hsum x hx, hsum y hy, sub_self]
  have hv : (univ : Finset S).weightedVSub (fun v : S => p v.val) w = 0 := by
    rw [weightedVSub_eq_linear_combination _ hw]
    simp only [w, sub_smul, sum_sub_distrib, hpts x hx, hpts y hy]
    exact sub_eq_zero.mpr (WithLp.toLp_injective 2 heq)
  have h0 := hind univ w hw hv
  apply Subtype.ext
  funext v
  by_cases hvS : v ∈ S
  · exact sub_eq_zero.mp (h0 ⟨v, hvS⟩ (mem_univ _))
  · rw [notMem_supp.mp fun h => hvS (hx h), notMem_supp.mp fun h => hvS (hy h)]

/-- The stretched moment curve gives an almost-embedding of a complex in `ℝ^d` when any two
vertex-disjoint faces have at most `d + 1` vertices together. The almost-embeddings of
Corollaries 1.1 and 1.2 of arXiv:2010.11996. -/
theorem momentCurveMap_mem_aemb {N d : ℕ} (K : Cx N)
    (hK : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, Disjoint σ τ → σ.card + τ.card ≤ d + 1) :
    momentCurveMap K d ∈ AEmb K d := by
  intro x y hxy heq
  have hS : (supp x.val ∪ supp y.val).card ≤ d + 1 := by
    rw [card_union_of_disjoint hxy]
    exact hK _ x.property.2.2 _ y.property.2.2 hxy
  obtain rfl := momentCurveMap_eq_of_card_le K hS heq
  obtain ⟨v, hv⟩ := K.nonempty_of_mem _ x.property.2.2
  exact disjoint_left.mp hxy hv hv

/-- The stretched moment curve in `ℝ^(2p+1)` is injective on a complex whose faces have at most
`p + 1` vertices. The embedding of finite complexes used in Theorem 1.9 of arXiv:2107.09816. -/
theorem momentCurveMap_injective {N p : ℕ} (K : Cx N) (hK : ∀ s ∈ K.faces, s.card ≤ p+1) :
    Function.Injective (momentCurveMap K (2*p+1)) := by
  intro x y h
  apply momentCurveMap_eq_of_card_le K _ h
  have hx := hK _ x.property.2.2
  have hy := hK _ y.property.2.2
  have hu := card_union_le (supp x.val) (supp y.val)
  omega

/-- Every finite complex whose faces have at most `p + 1` vertices embeds in `ℝ^(2p+1)`. -/
theorem momentCurveMap_isEmbedding {N p : ℕ} (K : Cx N) (hK : ∀ s ∈ K.faces, s.card ≤ p+1) :
    IsEmbedding (momentCurveMap K (2*p+1)) :=
  ((momentCurveMap K _).continuous.isClosedEmbedding (momentCurveMap_injective K hK)).isEmbedding

end TopComb.Embedding
