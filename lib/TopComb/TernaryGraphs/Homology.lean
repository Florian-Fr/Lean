module

public import TopComb.BoundedIndependence.HomologyInOneDegree
public import TopComb.Simplicial.Homology.RedHomVanishing

/-! # Degree labels for complexes with at most one reduced Betti number -/

@[expose] public section

noncomputable section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray BoundedIndependence

variable {V : Type*} [LinearOrder V] [Fintype V] {S : Set (Finset V)}

/-- Alternating sum over faces, including the empty face. -/
def weight (S : Set (Finset V)) : ℤ := by
  classical
  exact ∑ s : Finset V with s ∈ S, (-1 : ℤ) ^ #s

theorem weight_split (S : Set (Finset V)) (v : V) :
    weight S = weight (vertexDeletion S v) - weight (vertexLink S v) := by
  classical
  have hm : ∑ s : Finset V with s ∈ S ∧ v ∈ s, (-1 : ℤ) ^ #s =
      -weight (vertexLink S v) := by
    unfold weight
    rw [← sum_neg_distrib]
    refine sum_bij' (fun s _ => s.erase v) (fun s _ => insert v s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hs, hv⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _, notMem_erase _ _, (insert_erase hv).symm ▸ hs⟩
    · intro s hs
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hs).2.2, mem_insert_self _ _⟩
    · exact fun _ hs => insert_erase (mem_filter.mp hs).2.2
    · exact fun _ hs => erase_insert (mem_filter.mp hs).2.1
    · intro s hs
      have h := (mem_filter.mp hs).2.2
      have he : #(s.erase v) + 1 = #s := card_erase_add_one h
      conv => lhs; rw [← he, pow_succ]
      ring
  rw [sub_eq_add_neg, ← hm]
  unfold weight
  rw [← sum_filter_add_sum_filter_not _ (fun s => v ∉ s)]
  simp [filter_filter]
  congr 1
  ext
  simp [mem_vertexDeletion]

variable (K : Type*) [Field K]

/-- Sum of the dimensions of the reduced simplicial homology groups in
nonnegative degrees. Degrees `i ≥ |V|` have no faces with `i+1` vertices. -/
def betti (S : Set (Finset V)) : ℕ :=
  ∑ i ∈ range (Fintype.card V), Module.finrank K (RedHom K S i)

/-- Vanishing label `-1`, or the face cardinality of the only possible nonzero
homology group, with the alternating face sum bounded in absolute value. -/
structure Tag (S : Set (Finset V)) (d : ℤ) : Prop where
  /-- Lower bound on a label. -/
  lo : -1 ≤ d
  /-- Bound on the alternating face sum. -/
  bound : |weight S| ≤ 1
  /-- The vanishing label is distinguished by the face sum. -/
  star : weight S = 0 ↔ d = -1
  /-- Vanishing outside the labeled degree. -/
  vanish : ∀ i : ℕ, (i : ℤ) ≠ d → Acyc K S i

/-- All homology is concentrated in at most one degree with rank at most one. -/
def Good (S : Set (Finset V)) : Prop := ∃ d, Tag K S d

variable {K} {d e : ℤ}

omit [Fintype V] in
theorem rank_zero {i : ℕ} (h : Acyc K S (i + 1)) :
    Module.finrank K (RedHom K S i) = 0 := by
  have : Subsingleton (RedHom K S i) := subsingleton_redHom_iff.mpr h
  exact Module.finrank_zero_of_subsingleton

theorem weight_rank (hS : IsLowerSet S) {i : ℕ} (h : ∀ j, j ≠ i + 1 → Acyc K S j) :
    |weight S| = (Module.finrank K (RedHom K S i) : ℤ) := by
  classical
  have he : (-1 : ℤ) ^ (i + 1) * Module.finrank K (RedHom K S i) = weight S :=
    finrank_redHom_of_forall_ne (fun _ hs _ ht => hS ht hs) h
  rw [← he]
  simp [abs_mul, abs_pow]

theorem tag_vanishing (hS : IsLowerSet S) (h : ∀ i, Acyc K S i) : Tag K S (-1) := by
  have he := weight_rank (K := K) (i := 0) hS (fun j _ => h j)
  rw [rank_zero (h _), Nat.cast_zero, abs_eq_zero] at he
  exact ⟨le_rfl, by simp [he], by simp [he], fun j _ => h j⟩

theorem Tag.unique (hS : IsLowerSet S) (hd : Tag K S d) (he : Tag K S e) : d = e := by
  by_contra hn
  have h := tag_vanishing (K := K) hS (fun j =>
    if h : (j : ℤ) = d then he.vanish j (h ▸ hn) else hd.vanish j h)
  exact hn ((hd.star.mp (h.star.mpr rfl)).trans (he.star.mp (h.star.mpr rfl)).symm)

theorem Tag.betti_le (h : Tag K S d) (hS : IsLowerSet S) : betti K S ≤ 1 := by
  let I := range (Fintype.card V)
  by_cases he : ∃ i ∈ I, (↑(i + 1 : ℕ) : ℤ) = d
  · obtain ⟨i, hi, rfl⟩ := he
    have hr := weight_rank (K := K) (i := i) hS (fun j hj => h.vanish j (by omega))
    unfold betti
    rw [sum_eq_single_of_mem i hi (fun j _ hj => rank_zero (h.vanish _ (by omega)))]
    have hu := h.bound
    omega
  · unfold betti
    rw [sum_eq_zero (fun j hj => rank_zero (h.vanish _ (fun h => he ⟨j, hj, h⟩)))]
    omega

end TopComb.TernaryGraphs
