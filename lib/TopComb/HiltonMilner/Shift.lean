module

public import TopComb.HiltonMilner.Basic

/-! # Singleton compressions preserve cross-intersection and shadow containment -/

@[expose] public section
namespace TopComb.HiltonMilner
open Finset

variable {V s t : Finset ℕ} {A B F : Family} {i j k m n q : ℕ}

/-- Replace `j` by `i`. -/
def swap (i j : ℕ) (s : Finset ℕ) := insert i (s.erase j)

/-- The shift toward `i` from `j`, retaining a set whose replacement belongs to the family. -/
def shift (i j : ℕ) (F : Family) : Family := UV.compression {i} {j} F

/-- Closure of a family under replacing `j` by `i`. -/
def Stable (i j : ℕ) (F : Family) : Prop :=
  ∀ s ∈ F, i ∉ s → j ∈ s → swap i j s ∈ F

theorem compress_eq (h : i ∉ s) (hj : j ∈ s) :
    UV.compress {i} {j} s = swap i j s := by
  have he := ne_of_mem_of_not_mem hj h
  rw [UV.compress_of_disjoint_of_le (disjoint_singleton_left.mpr h) (singleton_subset_iff.mpr hj),
    sdiff_singleton_eq_erase]
  ext k
  simp only [swap, mem_erase, mem_union, mem_singleton, mem_insert]
  grind

@[simp] theorem card_shift (i j : ℕ) (F : Family) : (shift i j F).card = F.card :=
  UV.card_compression _ _ _

theorem compress_fixed (h : i ∈ s ∨ j ∉ s) : UV.compress {i} {j} s = s := by
  simp only [UV.compress, disjoint_singleton_left, singleton_subset_iff]
  grind

theorem stays (hs : s ∈ F) (h : i ∈ s ∨ j ∉ s) : s ∈ shift i j F :=
  UV.mem_compression.mpr (.inl ⟨hs, (compress_fixed h).symm ▸ hs⟩)

theorem shifted_mem (hs : s ∈ F) (hi : i ∉ s) (hj : j ∈ s) :
    swap i j s ∈ shift i j F :=
  compress_eq hi hj ▸ UV.compress_mem_compression hs

theorem retained (hs : s ∈ F) (hi : i ∉ s) (hj : j ∈ s) :
    s ∈ shift i j F ↔ swap i j s ∈ F := by
  simp [shift, UV.mem_compression, hs, compress_eq hi hj]

theorem gained (hs : s ∈ shift i j F) (hn : s ∉ F) :
    i ∈ s ∧ j ∉ s ∧ swap j i s ∈ F := by
  have hi := singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hs hn)
  have hj := disjoint_singleton_left.mp (UV.disjoint_of_mem_compression_of_notMem hs hn)
  refine ⟨hi,hj,?_⟩
  have he : swap j i s = (s ⊔ {j}) \ {i} := by
    ext l
    simp only [swap, mem_insert, mem_erase, mem_sdiff, mem_union, mem_singleton]
    grind
  rw [he]
  exact UV.sup_sdiff_mem_of_mem_compression_of_notMem hs hn

theorem shift_mono (h : A ⊆ B) (i j : ℕ) : shift i j A ⊆ shift i j B := by
  intro s hs
  rcases UV.mem_compression.mp hs with ⟨hs, ht⟩|⟨_, u, hu, rfl⟩
  · exact UV.mem_compression.mpr (.inl ⟨h hs, h ht⟩)
  exact UV.compress_mem_compression (h hu)

theorem shadow_shift (h : B.shadow ⊆ A) (i j : ℕ) : (shift i j B).shadow ⊆ shift i j A := by
  refine Subset.trans (UV.shadow_compression_subset_compression_shadow {i} {j} ?_)
    (shift_mono h i j)
  intro x hx
  obtain rfl := mem_singleton.mp hx
  exact ⟨j, mem_singleton_self _, by simp [UV.isCompressed_self]⟩

theorem Uniform.shifted (h : Uniform V k F) (hi : i ∈ V) (j : ℕ) :
    Uniform V k (shift i j F) := by
  intro s hs
  rcases UV.mem_compression.mp hs with ⟨hs,_⟩|⟨_, u, hu, rfl⟩
  · exact h _ hs
  refine ⟨?_, (UV.card_compress (by simp : #({i} : Finset ℕ) = #({j} : Finset ℕ)) u).trans
    (h.size hu)⟩
  unfold UV.compress
  split
  · exact Subset.trans sdiff_subset (union_subset (h.sub hu) (singleton_subset_iff.mpr hi))
  exact h.sub hu

private theorem conflict (h : Cross A B) (hs : s ∈ shift i j A) (hn : s ∉ A)
    (ht : t ∈ shift i j B) (hd : Disjoint s t) : False := by
  obtain ⟨hi,hj,hb⟩ := gained hs hn
  have hit : i ∉ t := disjoint_left.mp hd hi
  have ht' : t ∈ B := by_contra fun e => hit (gained ht e).1
  by_cases hjt : j ∈ t
  · apply h _ hb _ ((retained ht' hit hjt).mp ht)
    rw [disjoint_left] at *
    simp only [swap, mem_insert, mem_erase]
    grind
  apply h _ hb _ ht'
  rw [disjoint_left] at *
  simp only [swap, mem_insert, mem_erase]
  grind

theorem Cross.shifted (h : Cross A B) (i j : ℕ) :
    Cross (shift i j A) (shift i j B) := by
  intro s hs t ht hd
  by_cases hs' : s ∈ A
  · by_cases ht' : t ∈ B
    · exact h _ hs' _ ht' hd
    exact conflict h.symm ht ht' hs hd.symm
  exact conflict h hs hs' ht hd

end TopComb.HiltonMilner
