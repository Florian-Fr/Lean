module

public import TopComb.TernaryGraphs.Bound

/-! # Paths and cycles as vertex sequences -/

@[expose] public section

namespace TopComb.TernaryGraphs
open Finset SetChain Leray

variable {V : Type*} {G : SimpleGraph V} {x : ℕ → V} {n : ℕ} {close : Prop}

/-- An induced path, with the extra closing edge in the cycle case. -/
def Polygon (G : SimpleGraph V) (x : ℕ → V) (n : ℕ) (close : Prop) : Prop :=
  ∀ i j, i < j → j < n →
    x i ≠ x j ∧ (G.Adj (x i) (x j) ↔ i + 1 = j ∨ close ∧ i = 0 ∧ j + 1 = n)

theorem Polygon.inj (h : Polygon G x n close) {i j : ℕ} (hi : i < n) (hj : j < n) :
    x i = x j ↔ i = j := by
  refine ⟨fun e => ?_, congrArg _⟩
  rcases lt_trichotomy i j with h' | h' | h'
  · exact ((h i j h' hj).1 e).elim
  · exact h'
  exact ((h j i h' hi).1 e.symm).elim

theorem Polygon.adj (h : Polygon G x n close) (hn : 2 ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    G.Adj (x i) (x j) ↔ i + 1 = j ∨ j + 1 = i ∨
      close ∧ ((i = 0 ∧ j + 1 = n) ∨ (j = 0 ∧ i + 1 = n)) := by
  rcases lt_trichotomy i j with h' | rfl | h'
  · rw [(h i j h' hj).2]
    grind
  · simp
    grind
  · rw [G.adj_comm, (h j i h' hi).2]
    grind

theorem Polygon.tail (h : Polygon G x n close) {m t : ℕ} (ht : 0 < t) (hm : t + m ≤ n) :
    Polygon G (fun i => x (t+i)) m False := by
  intro i j hij hj
  obtain ⟨he, ha⟩ := h (t+i) (t+j) (by omega) (by omega)
  exact ⟨he, by simpa [show t ≠ 0 by omega, add_assoc] using ha⟩

variable [LinearOrder V] {W U : Finset V} {v : V}

/-- Vertex set of the first `n` terms of a sequence. -/
def vertices (x : ℕ → V) (n : ℕ) : Finset V := (range n).image x

theorem mem_vertices : v ∈ vertices x n ↔ ∃ i < n, x i = v := by
  simp [vertices]

theorem mem_tail {m t : ℕ} :
    v ∈ vertices (fun i => x (t+i)) m ↔ ∃ i, t ≤ i ∧ i < t + m ∧ x i = v := by
  rw [mem_vertices]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨t+i, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, hi', rfl⟩
    exact ⟨i-t, by omega, by rw [Nat.add_sub_of_le hi]⟩

theorem card_vertices (h : Polygon G x n close) : #(vertices x n) = n := by
  unfold vertices
  rw [card_image_of_injOn, card_range]
  exact fun _ hi _ hj => (h.inj (mem_range.mp hi) (mem_range.mp hj)).mp

/-- The vertex link in an independence complex deletes the closed neighborhood. -/
theorem indep_link (hv : v ∈ W) (h : ∀ w, w ∈ U ↔ w ∈ W ∧ w ≠ v ∧ ¬ G.Adj v w) :
    vertexLink (indep G W) v = indep G U := by
  ext s
  constructor
  · rintro ⟨hv', he⟩
    refine ⟨fun w hw => (h w).mpr ⟨he.1 (mem_insert_of_mem hw), ?_, ?_⟩,
      (lower_indep _ _ (subset_insert _ _) he).2⟩
    · rintro rfl
      contradiction
    exact fun ha => he.2 (mem_insert_self _ _) (mem_insert_of_mem hw) ha.ne ha
  · rintro ⟨hs, hi⟩
    have hf (w) (hw : w ∈ s) := (h w).mp (hs hw)
    refine ⟨fun he => (hf v he).2.1 rfl, insert_subset hv (fun w hw => (hf w hw).1), ?_⟩
    intro a ha b hb hn he
    rcases mem_insert.mp ha with rfl | ha'
    · rcases mem_insert.mp hb with rfl | hb'
      · contradiction
      exact (hf b hb').2.2 he
    rcases mem_insert.mp hb with rfl | hb'
    · exact (hf a ha').2.2 he.symm
    exact hi ha' hb' hn he

theorem indep_delete (G : SimpleGraph V) (W) (v) :
    vertexDeletion (indep G W) v = indep G (W.erase v) := by
  ext s
  constructor
  · rintro ⟨⟨hs, hi⟩, hv⟩
    exact ⟨fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction, hs ha⟩, hi⟩
  · rintro ⟨hs, hi⟩
    exact ⟨⟨hs.trans (erase_subset _ _), hi⟩, fun h => notMem_erase v W (hs h)⟩

/-- Exactly the vertex sets inducing a single cycle of length divisible by three. -/
def RingSet (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ n : ℕ, 3 ≤ n ∧ 3 ∣ n ∧ ∃ x : ℕ → V, Polygon G x n True ∧ W = vertices x n

end TopComb.TernaryGraphs
