module

public import TopComb.RealPyramid.Fold

/-!
# Invariance under occurrence bijections

Matching identical intervals costs zero, including after applying a
common restriction. The triangle inequality transfers any bottleneck
comparison across separate bijections on the two sides.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open scoped ENNReal NNReal

variable {A B D E : Type*} {I : A → Set ℝ} {J : B → Set ℝ}
    {K : D → Set ℝ} {L : E → Set ℝ}

theorem zero (e : A ≃ B) (h : ∀ i, I i = J (e i)) : bottleneckDist I J = 0 := by
  let f := pequivOfRel (fun a b => e a = b) (fun _ _ _ g l => g.symm.trans l)
    (fun _ _ _ g l => e.injective (g.trans l.symm))
  have hm : IsBarMatching 0 I J f := by
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      unfold f at hij
      rw [mem_pequivOfRel] at hij
      rw [h i,hij]
      exact IsClose.refl le_rfl _
    · exact fun i g => (g (e i) (mem_pequivOfRel.mpr rfl)).elim
    exact fun j g => (g (e.symm j) (mem_pequivOfRel.mpr (e.apply_symm_apply j))).elim
  exact le_antisymm ((bottleneckDist_le (δ := 0) hm).trans_eq (by simp)) bot_le

theorem reindex_le (e : A ≃ B) (d : D ≃ E)
    (h : ∀ i, I i = J (e i)) (g : ∀ i, K i = L (d i))
    (hj : ∀ i, (J i).OrdConnected) (hl : ∀ i, (L i).OrdConnected) :
    bottleneckDist I K ≤ bottleneckDist J L := by
  have hi (i : A) : (I i).OrdConnected := (h i).symm ▸ hj (e i)
  have hk (i : D) : (K i).OrdConnected := (g i).symm ▸ hl (d i)
  have h₁ := bottleneckDist_triangle hi hj hk
  have h₂ := bottleneckDist_triangle hj hl hk
  rw [zero e h,zero_add] at h₁
  rw [bottleneckDist_comm L K,zero d g,add_zero] at h₂
  exact h₁.trans h₂

theorem relabel (e : A ≃ B) (d : D ≃ E)
    (h : ∀ i, I i = J (e i)) (g : ∀ i, K i = L (d i))
    (hj : ∀ i, (J i).OrdConnected) (hl : ∀ i, (L i).OrdConnected) :
    bottleneckDist I K = bottleneckDist J L := by
  refine le_antisymm (reindex_le e d h g hj hl) (reindex_le e.symm d.symm ?_ ?_ ?_ ?_)
  · intro i
    rw [h,e.apply_symm_apply]
  · intro i
    rw [g,d.apply_symm_apply]
  · intro i
    rw [h]
    exact hj _
  intro i
  rw [g]
  exact hl _

end TopComb.RealPyramid
