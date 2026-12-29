module

public import TopComb.Probability.RandomGraph.NewmanFlagCone
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The degree-sum contradiction in Newman's small-density lemma

If every supported vertex has degree at least `2d` and every degree-`2d`
vertex has a neighbor of larger degree, counting fibers of the chosen
neighbor map gives the second degree-sum estimate in Lemma 3.5 of
arXiv:2108.04299v2. Combining the two degree-sum estimates proves density
at least `d + 1/(4+4d)` without any rounding or real arithmetic.
-/

@[expose] public section
noncomputable section
open Finset Set
open scoped Classical

namespace TopComb.RandomGraph

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The essential density condition in exact degree-sum form. On every
nonempty supported induced vertex set the sum of degrees is strictly below
`(2d+1/(2d+2))` times the number of vertices. -/
def NewmanDegreeDensity (d : ℕ) (K : Set (Finset α)) : Prop :=
  ∀ W : Finset α, W.Nonempty → W ⊆ newmanVertices K →
    (2*d+2) * (∑ v ∈ W, newmanDegree (inducedFaces K (↑W : Set α)) v) <
      (2*d*(2*d+2)+1)*W.card

/-- Neighbor membership is symmetric. -/
theorem newmanNeighbors_symm {K : Set (Finset α)} {u v : α} :
    u ∈ newmanNeighbors K v ↔ v ∈ newmanNeighbors K u := by
  simp [Finset.pair_comm,ne_comm]

omit [DecidableEq α] in
/-- Restriction to the full supported vertex set does not change any face. -/
theorem inducedFaces_newmanVertices {K : Set (Finset α)} (hK : DownwardFaces K) :
    inducedFaces K (↑(newmanVertices K) : Set α) = K := by
  ext s
  exact ⟨fun h => h.1,fun h => ⟨h,Finset.coe_subset.mpr (face_subset_newmanVertices hK h)⟩⟩

/-- The degree-sum inequality used at the end of Newman's proof. All the
counting is on the actual graph of the face set. -/
theorem newmanDegree_sum_lower {d : ℕ} {K : Set (Finset α)}
    (hmin : ∀ v ∈ newmanVertices K, 2*d ≤ newmanDegree K v)
    (hneighbor : ∀ v ∈ newmanVertices K, newmanDegree K v = 2*d →
      ∃ w ∈ newmanVertices K, w ∈ newmanNeighbors K v ∧ 2*d < newmanDegree K w) :
    (2*d*(2*d+2)+1)*(newmanVertices K).card ≤
      (2*d+2) * (∑ v ∈ newmanVertices K, newmanDegree K v) := by
  classical
  let V := newmanVertices K
  let Lo := V.filter (fun v => newmanDegree K v = 2*d)
  let Hi := V.filter (fun v => newmanDegree K v ≠ 2*d)
  have hpart : Lo.card+Hi.card = V.card := card_filter_add_card_filter_not _
  have hsum : (∑ v ∈ Lo, newmanDegree K v) + (∑ v ∈ Hi, newmanDegree K v) =
      ∑ v ∈ V, newmanDegree K v := sum_filter_add_sum_filter_not _ _ _
  have hlo : (∑ v ∈ Lo, newmanDegree K v) = 2*d*Lo.card := by
    calc
      _ = ∑ _ ∈ Lo, 2*d := sum_congr rfl (fun v hv => (mem_filter.mp hv).2)
      _ = _ := by simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  have hhigh : ∀ v ∈ Hi, 2*d+1 ≤ newmanDegree K v := by
    intro v hv
    have hm := hmin v (mem_filter.mp hv).1
    have hn := (mem_filter.mp hv).2
    omega
  have hh1 : (2*d+1)*Hi.card ≤ ∑ v ∈ Hi, newmanDegree K v := by
    calc
      _ = ∑ _ ∈ Hi, (2*d+1) := by simp only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
      _ ≤ _ := sum_le_sum hhigh
  have hex (v : α) (hv : v ∈ Lo) : ∃ w ∈ Hi, v ∈ newmanNeighbors K w := by
    obtain ⟨w,hw,hvw,hd⟩ := hneighbor v (mem_filter.mp hv).1 (mem_filter.mp hv).2
    exact ⟨w,mem_filter.mpr ⟨hw,ne_of_gt hd⟩,newmanNeighbors_symm.mp hvw⟩
  let f (v : α) := if hv : v ∈ Lo then (hex v hv).choose else v
  have hf (v : α) (hv : v ∈ Lo) : f v ∈ Hi ∧ v ∈ newmanNeighbors K (f v) := by
    dsimp [f]
    rw [dite_eq_left hv]
    exact (hex v hv).choose_spec
  have hinto : ∀ v ∈ Lo, f v ∈ Hi := fun v hv => (hf v hv).1
  have hh2 : Lo.card ≤ ∑ v ∈ Hi, newmanDegree K v := by
    rw [card_eq_sum_card_fiberwise hinto]
    apply sum_le_sum
    intro w hw
    apply card_le_card
    intro x hx
    obtain ⟨hxL,hxF⟩ := mem_filter.mp hx
    exact hxF ▸ (hf x hxL).2
  change (2*d*(2*d+2)+1)*V.card ≤ _
  rw [← hsum,hlo]
  have ha : 2*d*V.card + Hi.card ≤ 2*d*Lo.card + ∑ v ∈ Hi, newmanDegree K v := by
    rw [← hpart]
    nlinarith
  have hb : (2*d+1)*Lo.card ≤ 2*d*Lo.card + ∑ v ∈ Hi, newmanDegree K v := by nlinarith
  have hc := Nat.add_le_add (Nat.mul_le_mul_left (2*d+1) ha) hb
  rw [← hpart] at hc ⊢
  ring_nf at hc ⊢
  exact hc

/-- Such a graph contradicts the strict essential density assumption. -/
theorem not_newmanDegreeDensity_of_min_and_high_neighbor {d : ℕ} {K : Set (Finset α)}
    (hK : DownwardFaces K) (hne : (newmanVertices K).Nonempty)
    (hmin : ∀ v ∈ newmanVertices K, 2*d ≤ newmanDegree K v)
    (hneighbor : ∀ v ∈ newmanVertices K, newmanDegree K v = 2*d →
      ∃ w ∈ newmanVertices K, w ∈ newmanNeighbors K v ∧ 2*d < newmanDegree K w) :
    ¬ NewmanDegreeDensity d K := by
  intro h
  have hlt := h _ hne (Finset.Subset.refl _)
  rw [inducedFaces_newmanVertices hK] at hlt
  exact (not_lt_of_ge (newmanDegree_sum_lower hmin hneighbor)) hlt

end TopComb.RandomGraph
