module

public import TopComb.Embedding.Spaces

@[expose] public section

/-!
# Complexes of codimension two in a simplex boundary

A complex on the vertices `0, …, n+1` none of whose faces contains all of `1, …, n+1` embeds
into `ℝ^n`. This covers every complex whose faces have at most `n` vertices, for instance the
`15`-vertex triangulations of `8`-manifolds in `ℝ^{13}` of Remark 6.1 of arXiv:2010.11996,
where the paper projects `∂Δ₁₄` minus an open facet stereographically. Here the map is linear:
the barycentric coordinates `u = (x₁, …, x_{n+1})` of a point of the complex have minimum `0`,
and `u` is determined up to adding a multiple of `(1, …, 1)` by the differences
`xⱼ - x_{n+1}`, `j = 1, …, n`; the minimum fixes the multiple. On a compact space the
continuous injection is an embedding.
-/

noncomputable section

open Topology

namespace TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The differences `xⱼ - x_{n+1}`, `j = 1, …, n`, of barycentric coordinates. -/
def differenceMap {n : ℕ} (K : Cx (n+1)) : C(K.space, E n) :=
  ⟨fun x => WithLp.toLp 2 (fun j : Fin n => x.val j.castSucc.succ - x.val (Fin.last n).succ),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ =>
      ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val))⟩

/-- If no face contains all of the vertices `1, …, n+1`, the differences of barycentric
coordinates are injective on the complex. -/
theorem differenceMap_injective {n : ℕ} (K : Cx (n+1))
    (hK : ∀ σ ∈ K.faces, ∃ i : Fin (n+1), i.succ ∉ σ) :
    Function.Injective (differenceMap K) := by
  intro x y h
  set c := x.val (Fin.last n).succ - y.val (Fin.last n).succ
  have hc (i : Fin (n+1)) : x.val i.succ - y.val i.succ = c := by
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      have := congrArg (fun v : E n => v j) h
      simp only [differenceMap, ContinuousMap.coe_mk, PiLp.toLp_apply] at this
      simp only [c]
      linarith
  have hzero (z : K.space) : ∃ i : Fin (n+1), z.val i.succ = 0 := by
    obtain ⟨i, hi⟩ := hK _ z.property.2.2
    exact ⟨i, by simpa [mem_supp] using hi⟩
  obtain ⟨i, hi⟩ := hzero x
  obtain ⟨j, hj⟩ := hzero y
  have hc0 : c = 0 := by
    have h1 := hc i
    have h2 := hc j
    have := x.property.1 j.succ
    have := y.property.1 i.succ
    linarith
  have ht (i : Fin (n+1)) : x.val i.succ = y.val i.succ := by
    have := hc i
    linarith
  have hs : (∑ i : Fin (n+1), x.val i.succ) = ∑ i : Fin (n+1), y.val i.succ :=
    Finset.sum_congr rfl (fun i _ => ht i)
  have hx : x.val 0 + ∑ i : Fin (n+1), x.val i.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using x.property.2.1
  have hy : y.val 0 + ∑ i : Fin (n+1), y.val i.succ = 1 := by
    simpa only [Fin.sum_univ_succ] using y.property.2.1
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ ht i
  linarith

/-- A complex none of whose faces contains all of the vertices `1, …, n+1` embeds into
`ℝ^n`. -/
theorem differenceMap_isEmbedding {n : ℕ} (K : Cx (n+1))
    (hK : ∀ σ ∈ K.faces, ∃ i : Fin (n+1), i.succ ∉ σ) : IsEmbedding (differenceMap K) :=
  ((differenceMap K).continuous.isClosedEmbedding (differenceMap_injective K hK)).isEmbedding

/-- A complex on `n + 2` vertices whose faces have at most `n` vertices embeds into `ℝ^n`.
Remark 6.1 of arXiv:2010.11996 uses this for `n = 13`. -/
theorem exists_isEmbedding_of_card_le {n : ℕ} (K : Cx (n+1))
    (hK : ∀ σ ∈ K.faces, σ.card ≤ n) : ∃ ι : C(K.space, E n), IsEmbedding ι := by
  refine ⟨differenceMap K, differenceMap_isEmbedding K fun σ hσ => ?_⟩
  by_contra hall
  push Not at hall
  have hsub : Finset.univ.map (Fin.succEmb (n+1)) ⊆ σ := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact hall i
  have := Finset.card_le_card hsub
  simp at this
  have := hK σ hσ
  omega

end TopComb.Embedding
