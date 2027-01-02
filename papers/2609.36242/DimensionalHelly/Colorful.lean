module

public import DimensionalHelly.TopDimensional
public import TopComb.ColorfulHelly.SetDimension

/-!
# The dimensional colorful Helly theorem

* `theorem_1_5`: Theorem 1.5 of arXiv:2609.36242. For `d + 1` finite families of convex sets in a
  real vector space of dimension `d`, such that any choice of one set from each family has a common
  point, the sum of the dimensions of the intersections of the families is not negative.
* `theorem_1_1`: the colorful Helly theorem, as a consequence.
-/

@[expose] public section

noncomputable section

open Module Finset TopComb TopComb.Leray

namespace DimensionalHelly

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  {κ : Type*} [Fintype κ] {ι : κ → Type*} [∀ k, Finite (ι k)]

/-- **Theorem 1.5 of arXiv:2609.36242.** Let `𝒞_k` be `d + 1` finite families of convex sets in a
real vector space of dimension `d`. If any choice of one set from each family has a common point,
then the sum of the dimensions of the `d + 1` sets `⋂ 𝒞_k` is not negative, where the empty set has
the dimension `-1`. Families may be empty; the intersection of an empty family is the whole space.
-/
theorem theorem_1_5 (hκ : Fintype.card κ = finrank ℝ E + 1) {C : ∀ k, ι k → Set E}
    (hC : ∀ k i, Convex ℝ (C k i)) (h : ∀ f : ∀ k, ι k, (⋂ k, C k (f k)).Nonempty) :
    0 ≤ ∑ k, setDim (⋂ i, C k i) := by
  classical
  by_cases hne : ∀ k, Nonempty (ι k)
  · have : Fintype (Σ k, ι k) := Fintype.ofFinite _
    let _ : LinearOrder (Σ k, ι k) :=
      LinearOrder.lift' (Fintype.equivFin (Σ k, ι k)) (Equiv.injective _)
    let U (p : Σ k, ι k) : Set E := C p.1 p.2
    have hU (p) : Convex ℝ (U p) := hC p.1 p.2
    refine (corollary_2_5 ℤ hκ.ge (isLowerSet_nerveFaces U)
      (isLeray_nerveFaces_of_convex ℤ hU) Sigma.fst fun s hs => ?_).trans
      (sum_le_sum fun k _ => ?_)
    · -- a set with at most one member of each family is part of a choice
      let f (k : κ) : ι k := if hk : ∃ i, (⟨k, i⟩ : Σ k, ι k) ∈ s then hk.choose
        else Classical.choice (hne k)
      obtain ⟨x, hx⟩ := h f
      refine ⟨x, Set.mem_iInter₂.2 ?_⟩
      rintro ⟨k, i⟩ hi
      have hk : ∃ i, (⟨k, i⟩ : Σ k, ι k) ∈ s := ⟨i, hi⟩
      have hfi : (⟨k, f k⟩ : Σ k, ι k) = ⟨k, i⟩ := by
        refine hs ?_ hi rfl
        simp only [f, hk, ↓reduceDIte]
        exact hk.choose_spec
      have h1 : x ∈ U ⟨k, f k⟩ := Set.mem_iInter.1 hx k
      rwa [hfi] at h1
    · refine (linkLerayDim_nerveFaces_le_setDim ℤ hU _).trans (setDim_mono fun x hx => ?_)
      rw [Set.mem_iInter₂] at hx
      exact Set.mem_iInter.2 fun i => hx ⟨k, i⟩ (by simp)
  · push Not at hne
    obtain ⟨k, hk⟩ := hne
    -- an empty family has the whole space as intersection
    rw [← add_sum_erase _ _ (mem_univ k)]
    have h1 : setDim (⋂ i, C k i) = finrank ℝ E := by
      rw [Set.iInter_of_empty, setDim_of_nonempty Set.univ_nonempty,
        ← direction_affineSpan, AffineSubspace.span_univ, AffineSubspace.direction_top, finrank_top]
    have h2 := card_nsmul_le_sum (univ.erase k) (fun k => setDim (⋂ i, C k i)) (-1)
      fun k _ => neg_one_le_setDim _
    rw [card_erase_of_mem (mem_univ k), card_univ, hκ, nsmul_eq_mul] at h2
    rw [h1]
    push_cast at h2
    linarith

/-- **Theorem 1.1 of arXiv:2609.36242, the colorful Helly theorem** (L. Lovász, I. Bárány): some
dimension in Theorem 1.5 is not negative. -/
theorem theorem_1_1 (hκ : Fintype.card κ = finrank ℝ E + 1) {C : ∀ k, ι k → Set E}
    (hC : ∀ k i, Convex ℝ (C k i)) (h : ∀ f : ∀ k, ι k, (⋂ k, C k (f k)).Nonempty) :
    ∃ k, (⋂ i, C k i).Nonempty := by
  have : Nonempty κ := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨k, -, hk⟩ := exists_le_of_sum_le (s := univ) (f := fun _ : κ => (0 : ℤ))
    (g := fun k => setDim (⋂ i, C k i)) univ_nonempty
    (by rw [sum_const_zero]; exact theorem_1_5 hκ hC h)
  exact ⟨k, setDim_nonneg_iff.1 hk⟩

end DimensionalHelly
