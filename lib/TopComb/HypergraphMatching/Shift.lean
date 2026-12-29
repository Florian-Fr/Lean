module

public import TopComb.HypergraphMatching.Basic
public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Mathlib.Logic.Equiv.Basic

/-! # Simultaneous shifts of several colors

For Lemma 2.1 of arXiv:1107.5544, a matching in the shifted families
either already lies in the original families or returns to them by a
single transposition applied to every edge.
-/

@[expose] public section
namespace TopComb.HypergraphMatching

open Finset Equiv

variable {α ι : Type*} [DecidableEq α]
  {V A : Finset α} {I : Finset ι} {x y : α} {G : Finset (Finset α)}

/-- Shift from `x` to `y`. -/
def shift (x y : α) (G : Finset (Finset α)) :=
  UV.compression ({y} : Finset α) {x} G

private theorem old (h : A ∈ shift x y G) (hx : x ∈ A) : A ∈ G :=
  UV.mem_of_mem_compression h (singleton_subset_iff.mpr hx) (by simp)

private theorem stay (h : A ∈ G) (hx : x ∉ A) : A ∈ shift x y G := by
  apply UV.mem_compression.mpr
  exact .inl ⟨h,by simpa [UV.compress,singleton_subset_iff,hx] using h⟩

private theorem map_swap (hx : x ∈ A) (hy : y ∉ A) :
    A.map (swap x y).toEmbedding = (A ⊔ {y}) \ {x} := by
  ext z
  simp [swap_apply_def]
  grind

private theorem moved (h : A ∈ shift x y G) (ha : A ∉ G) :
    y ∈ A ∧ A.map (swap x y).toEmbedding ∈ G := by
  have hy := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem h ha)
  have hx : x ∉ A := fun hx => ha (old h hx)
  rw [swap_comm,map_swap hy hx]
  exact ⟨hy,UV.sup_sdiff_mem_of_mem_compression_of_notMem h ha⟩

private theorem without_target (h : A ∈ shift x y G) (hy : y ∉ A) :
    A.map (swap x y).toEmbedding ∈ G := by
  by_cases hx : x ∈ A
  · rw [map_swap hx hy]
    exact UV.sup_sdiff_mem_of_mem_compression h (singleton_subset_iff.mpr hx)
      (disjoint_singleton_left.mpr hy)
  have he : A.map (swap x y).toEmbedding = A := by
    ext z
    simp [swap_apply_def]
    grind
  rw [he]
  exact by_contra fun hn => hy (moved h hn).1

theorem undo_shift {F : ι → Finset (Finset α)}
    (h : Rainbow I (fun i => shift x y (F i))) : Rainbow I F := by
  obtain ⟨f,hf,hd⟩ := h
  by_cases h' : ∀ i ∈ I, f i ∈ F i
  · exact ⟨f,h',hd⟩
  push Not at h'
  obtain ⟨i,hi,hn⟩ := h'
  have hm := moved (hf i hi) hn
  refine ⟨fun j => (f j).map (swap x y).toEmbedding,?_,
    fun _ hj _ hk hne => (disjoint_map _).mpr (hd hj hk hne)⟩
  intro j hj
  rcases eq_or_ne i j with rfl|hne
  · exact hm.2
  exact without_target (hf j hj) (disjoint_left.mp (hd hi hj hne) hm.1)

theorem Uniform.shift {k : ℕ} (h : Uniform V k G) (hy : y ∈ V) :
    Uniform V k (shift x y G) := by
  intro A hA
  rcases UV.mem_compression.mp hA with ⟨ha,_⟩|⟨_,B,hB,rfl⟩
  · exact h A ha
  refine ⟨?_,(UV.card_compress (by simp) _).trans (h B hB).2⟩
  unfold UV.compress
  split
  · exact sdiff_subset.trans (union_subset (h B hB).1 (singleton_subset_iff.mpr hy))
  exact (h B hB).1

/-- Closure under replacing the distinguished point by an unused point of `S`. -/
def ClosedAt (x : α) (S : Finset α) (G : Finset (Finset α)) :=
  ∀ A ∈ G, x ∈ A → ∀ y ∈ S, y ∉ A → insert y (A.erase x) ∈ G

theorem ClosedAt.shift {S : Finset α} (h : ClosedAt x S G) :
    ClosedAt x (insert y S) (shift x y G) := by
  intro A hA hx z hz hn
  apply stay _ (by simp [ne_of_mem_of_not_mem hx hn])
  rcases mem_insert.mp hz with rfl|hz
  · have he : insert z (A.erase x) = (A ⊔ {z}) \ {x} := by
      ext w
      simp
      grind
    rw [he]
    exact UV.sup_sdiff_mem_of_mem_compression hA (singleton_subset_iff.mpr hx)
      (disjoint_singleton_left.mpr hn)
  exact h A (old hA hx) hx z hz hn

theorem simultaneous (x : α) {F : ι → Finset (Finset α)} {k : ι → ℕ}
    (hu : ∀ i ∈ I, Uniform V (k i) (F i)) :
    ∃ G : ι → Finset (Finset α),
      (∀ i ∈ I, Uniform V (k i) (G i) ∧ #(G i) = #(F i) ∧ ClosedAt x V (G i)) ∧
      (Rainbow I G → Rainbow I F) := by
  suffices h : ∀ S : Finset α, S ⊆ V → ∃ G : ι → Finset (Finset α),
      (∀ i ∈ I, Uniform V (k i) (G i) ∧ #(G i) = #(F i) ∧ ClosedAt x S (G i)) ∧
      (Rainbow I G → Rainbow I F) from h V Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨F,fun i hi => ⟨hu i hi,rfl,by simp [ClosedAt]⟩,id⟩
  | @insert y S _ ih =>
    intro hs
    obtain ⟨G,hG,hR⟩ := ih ((subset_insert _ _).trans hs)
    refine ⟨fun i => shift x y (G i),fun i hi => ?_,fun h => hR (undo_shift h)⟩
    obtain ⟨ha,hb,hc⟩ := hG i hi
    exact ⟨ha.shift (hs (mem_insert_self _ _)),(UV.card_compression _ _ _).trans hb,hc.shift⟩

end TopComb.HypergraphMatching
