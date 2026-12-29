module

public import TopComb.Expansion.Multipartite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The multipartite expansion constant in the facet norm of arXiv:1610.05053 -/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach
open Finset Expansion SetChain
open scoped Pointwise

variable {κ β : Type} [DecidableEq κ] [Fintype κ] [DecidableEq β] [Fintype β]

private theorem invariant {s t : Finset (κ × β)}
    (hs : s ∈ multipartite κ β) (ht : t ∈ multipartite κ β) (hc : #s = #t) (r : ℕ) :
    #((facesFin (multipartite κ β) r).filter (s ⊆ ·)) =
    #((facesFin (multipartite κ β) r).filter (t ⊆ ·)) := by
  obtain ⟨g, rfl⟩ := exists_multipartiteAut hs ht hc
  symm
  apply card_facets_smul _ g s
  intro h u hu
  have he : (h : Equiv.Perm (κ × β)) • multipartite κ β = multipartite κ β := h.2
  change (h : Equiv.Perm (κ × β)) • u ∈ multipartite κ β
  rw [← he]
  exact Set.smul_mem_smul_set hu

/-- On a complete multipartite complex with equal part sizes, all faces of a
fixed dimension belong to the same number of facets. -/
theorem norm_eq {m r : ℕ} (hm : m ≤ r) (ht : (facesFin (multipartite κ β) r).Nonempty)
    (φ : Finset (κ × β) → ZMod 2) :
    (topNorm (multipartite κ β) r).norm (multipartite κ β) m φ =
    (normalizedNorm (multipartite κ β)).norm (multipartite κ β) m φ := by
  classical
  let S := multipartite κ β
  let A := facesFin S m
  obtain h|⟨s, hs⟩ := A.eq_empty_or_nonempty
  · change facesFin (multipartite κ β) m = ∅ at h
    simp [FaceNorm.norm, h]
  let c := (#((facesFin S r).filter (s ⊆ ·)) : ℝ) /
    (r.choose m * #(facesFin S r))
  have he (f : Finset (κ × β) → ZMod 2) :
      (topNorm S r).norm S m f = #((facesFin S m).filter fun t => f t ≠ 0) * c := by
    rw [FaceNorm.norm, topNorm, FaceNorm.ofWeight_apply, ← nsmul_eq_mul]
    refine sum_eq_card_nsmul fun t ht => ?_
    obtain ⟨ht, htm⟩ := mem_facesFin.mp (mem_filter.mp ht).1
    obtain ⟨hs, hsm⟩ := mem_facesFin.mp hs
    unfold c S
    rw [htm]
    congr 2
    convert invariant ht hs (htm.trans hsm.symm) r using 1
    congr 1
    ext
    simp
  have hc := topNorm_norm_one S r multipartite_down hm ht
  rw [he, filter_true_of_mem (by simp)] at hc
  rw [he, normalizedNorm_norm]
  have hpos : 0 < (#A:ℝ) := by exact_mod_cast card_pos.mpr ⟨s, hs⟩
  apply (eq_div_iff hpos.ne').mpr
  change _ * (#(facesFin S m):ℝ) = _
  rw [mul_assoc, mul_comm c, hc, mul_one]

private def denominator (d m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (2:ℝ)^j * (d-j).choose (m-j)

private theorem expand {n d m : ℕ} [NeZero n] (hm : m ≤ d) :
    IsExpanding (normalizedNorm (multipartite (Fin (d+1)) (Fin n)))
      (multipartite (Fin (d+1)) (Fin n)) (n := m) (1 / denominator d m) := by
  apply (isExpanding_multipartite (by simp; omega)).mono
  rw [Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel]
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have ha : 0 ≤ 2*((n:ℝ)-1)/n := by positivity
  have hb : 2*((n:ℝ)-1)/n ≤ 2 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr (by linarith)
  have hc : 0 < ∑ j ∈ range (m+1), (2*((n:ℝ)-1)/n)^j * (d-j).choose (m-j) := by
    apply sum_pos' (fun _ _ => by positivity)
    exact ⟨0, by simp, by simpa using Nat.choose_pos hm⟩
  refine div_le_div₀ (by positivity) (by exact_mod_cast Nat.choose_pos (hm.trans (Nat.le_succ d)))
    hc (sum_le_sum fun j _ => ?_)
  gcongr

/-- The positive expansion bound depends only on the dimension. -/
theorem uniform_expansion (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) [NeZero n],
      let S := multipartite (Fin (d+1)) (Fin n)
      (facesFin S (d+1)).Nonempty → ∀ m, 1 ≤ m → m ≤ d → IsExpanding (topNorm S (d+1)) S m c := by
  let f (m : ℕ) := 1 / denominator d m
  obtain ⟨k, hk, hmin⟩ := exists_min_image (range (d+1)) f nonempty_range_add_one
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hpos : 0 < denominator d k := by
    apply sum_pos' (fun _ _ => by positivity)
    exact ⟨0, by simp, by simpa using Nat.choose_pos hk'⟩
  refine ⟨f k, one_div_pos.mpr hpos, ?_⟩
  intro n _ S h m _ hm φ
  have h₁ := (expand (n := n) hm).mono (hmin m (mem_range.mpr (Nat.lt_succ_of_le hm))) φ
  unfold S at *
  simpa only [classNorm, norm_eq (hm.trans (Nat.le_succ d)) h,
    norm_eq (Nat.succ_le_succ hm) h] using h₁

end TopComb.TopologicalPach
