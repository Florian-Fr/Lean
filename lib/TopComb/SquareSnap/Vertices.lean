module

public import TopComb.SquareSnap.Cells
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the vertices of the carrier cells

For each site, the closed carrier consumes one, two or four
vertices. These vertices are pairwise disjoint across the sites.
-/

@[expose] public section

noncomputable section

open Finset

namespace TopComb.SquareSnap

variable {n w h : ℕ}

/-- Integer vertices of the closed cubical carrier. -/
def vertices (u : Pt) : Finset (ℕ × ℕ) :=
  ({⌊u.1⌋₊,⌈u.1⌉₊} : Finset ℕ) ×ˢ ({⌊u.2⌋₊,⌈u.2⌉₊} : Finset ℕ)

theorem vertex_axis {k : ℕ} {x : ℝ} (h : k ∈ ({⌊x⌋₊,⌈x⌉₊} : Finset ℕ)) :
    (k:ℝ) ∈ interval x := by
  have hu : (⌊x⌋₊:ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast Nat.floor_le_ceil x
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨le_rfl,hu⟩
  exact ⟨hu,le_rfl⟩

theorem vertex_mem {v : ℕ × ℕ} {u : Pt} (h : v ∈ vertices u) :
    ((v.1:ℝ),(v.2:ℝ)) ∈ carrier u :=
  ⟨vertex_axis (Finset.mem_product.mp h).1,vertex_axis (Finset.mem_product.mp h).2⟩

theorem vertex_count (p : Discrete n w h) :
    ∑ i, (vertices (p.val i)).card ≤ (w+1)*(h+1) := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => vertices (p.val i)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      Set.disjoint_left.mp (cubical p i j hij) (vertex_mem ha) (vertex_mem hb)
  have hu : univ.biUnion (fun i => vertices (p.val i)) ⊆
      Finset.range (w+1) ×ˢ Finset.range (h+1) := by
    intro v hv
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
    have hm := vertex_mem hi
    have he {x : ℝ} {k m : ℕ} (hx : x ≤ m) (hk : (k:ℝ) ∈ interval x) : k ∈ Finset.range (m+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.cast_le.mp hk.2).trans (Nat.ceil_le.mpr hx)))
    exact mem_product.mpr ⟨he (p.property.1 i).1.2 hm.1,he (p.property.1 i).2.2 hm.2⟩
  simpa only [Finset.card_biUnion hd,Finset.card_product,Finset.card_range] using card_le_card hu

/-- A carrier with a square ingredient costs at least three spare sites. -/
theorem square_cost (p : Discrete n w h) (i : Fin n)
    (hx : ⌊(p.val i).1⌋₊ ≠ ⌈(p.val i).1⌉₊)
    (hy : ⌊(p.val i).2⌋₊ ≠ ⌈(p.val i).2⌉₊) :
    n+3 ≤ (w+1)*(h+1) := by
  have he : ∑ j : Fin n, (1 + if j = i then 3 else 0 : ℕ) ≤
      ∑ j, (vertices (p.val j)).card := by
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · simp [hj,vertices,card_product,hx,hy]
    simp only [hj,ite_false,add_zero]
    exact Finset.card_pos.mpr ⟨(⌊(p.val j).1⌋₊,⌊(p.val j).2⌋₊),by simp [vertices]⟩
  simpa [Finset.sum_add_distrib] using he.trans (vertex_count p)

/-- Remark 4.2 of arXiv:2504.12201. With at most two vacancies every
ingredient lies in the graph formed by the vertices and edges. -/
theorem skeleton (p : Discrete n w h) (hn : (w+1)*(h+1)-2 ≤ n) (i : Fin n) :
    (∃ k : ℕ, (p.val i).1 = k) ∨ ∃ k : ℕ, (p.val i).2 = k := by
  have he (x : ℝ) (hx : 0 ≤ x) (hf : ⌊x⌋₊ = ⌈x⌉₊) : ∃ k : ℕ, x = k :=
    ⟨⌊x⌋₊,le_antisymm (by rw [hf]; exact Nat.le_ceil _) (Nat.floor_le hx)⟩
  by_contra! hc
  have hc' := square_cost p i
    (fun h => hc.1 _ (he _ (p.property.1 i).1.1 h).choose_spec)
    (fun h => hc.2 _ (he _ (p.property.1 i).2.1 h).choose_spec)
  omega

end TopComb.SquareSnap
