module

public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# Coordinate embeddings and the linear model

`TopComb.MW.L4.Finger.embL e : ℝ^m →L ℝ^d` places the coordinates of `x` along an injection
`e : Fin m → Fin d` and puts `0` elsewhere. It is a sup-norm isometry, and
`‖o + embL e x‖ = max ‖o‖ ‖x‖` when `o` vanishes on the range of `e`
(`TopComb.MW.L4.Finger.norm_add_embL`). The fixed sheets of `LinModel` are coordinate embeddings
(`TopComb.MW.L4.Finger.LinModel.ι_eq_embL`).
-/

noncomputable section

namespace TopComb.MW.L4.Finger

open Set Metric Function

variable {m d : ℕ}

/-- The coordinate embedding `ℝ^m → ℝ^d` along `e : Fin m → Fin d`. -/
def embL (e : Fin m → Fin d) : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k).smulRight
    (Pi.single (e k) (1 : ℝ))

theorem embL_apply (e : Fin m → Fin d) (x : Fin m → ℝ) (j : Fin d) :
    embL e x j = ∑ k, if e k = j then x k else 0 := by
  simp only [embL, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun k _ => by
    by_cases h : e k = j
    · simp [h]
    · simp [h, Ne.symm h]

theorem embL_apply_self {e : Fin m → Fin d} (he : Injective e) (x : Fin m → ℝ) (k : Fin m) :
    embL e x (e k) = x k := by
  rw [embL_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [he.ne hb]
  · simp

theorem embL_apply_of_forall_ne {e : Fin m → Fin d} (x : Fin m → ℝ) {j : Fin d}
    (hj : ∀ k, e k ≠ j) : embL e x j = 0 := by
  rw [embL_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [hj k]

/-- `‖o + embL e x‖ = max ‖o‖ ‖x‖` when `o` vanishes on the range of `e`. -/
theorem norm_add_embL {e : Fin m → Fin d} (he : Injective e) (o : Fin d → ℝ)
    (ho : ∀ k, o (e k) = 0) (x : Fin m → ℝ) : ‖o + embL e x‖ = max ‖o‖ ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).2 fun j => ?_
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      rw [Pi.add_apply, ho, zero_add, embL_apply_self he]
      exact (norm_le_pi_norm x k).trans (le_max_right _ _)
    · push Not at hj
      rw [Pi.add_apply, embL_apply_of_forall_ne x hj, add_zero]
      exact (norm_le_pi_norm o j).trans (le_max_left _ _)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    · by_cases hj : ∃ k, e k = j
      · obtain ⟨k, rfl⟩ := hj
        rw [ho, norm_zero]
        exact norm_nonneg _
      · push Not at hj
        have := norm_le_pi_norm (o + embL e x) j
        rwa [Pi.add_apply, embL_apply_of_forall_ne x hj, add_zero] at this
    · have := norm_le_pi_norm (o + embL e x) (e k)
      rwa [Pi.add_apply, ho, zero_add, embL_apply_self he] at this

theorem norm_embL {e : Fin m → Fin d} (he : Injective e) (x : Fin m → ℝ) : ‖embL e x‖ = ‖x‖ := by
  have := norm_add_embL he 0 (fun _ => rfl) x
  rwa [zero_add, norm_zero, max_eq_right (norm_nonneg _)] at this

/-! ### The fixed sheets of `LinModel` -/

end TopComb.MW.L4.Finger

namespace TopComb.MW.L4.LinModel

open Function TopComb.MW.L4.Finger

variable {d q : ℕ} {n : Fin q → ℕ} (L : L4.LinModel q d n)

/-- The coordinates of the fixed sheet `i`. -/
def coord (i : Fin q) (k : Fin (n i)) : Fin d := (L.emb i k).1

theorem coord_injective (i : Fin q) : Injective (L.coord i) := fun _ _ h =>
  (L.emb i).injective (Subtype.ext h)

theorem blk_coord (i : Fin q) (k : Fin (n i)) : L.blk (L.coord i k) ≠ some i := (L.emb i k).2

/-- **The fixed sheet `i` is the coordinate embedding along `coord i`.** -/
theorem ι_eq_embL (i : Fin q) (x : Fin (n i) → ℝ) : L.ι i x = embL (L.coord i) x := by
  funext j
  by_cases h : L.blk j = some i
  · rw [embL_apply_of_forall_ne]
    · simp [L4.LinModel.ι, h]
    intro k hk
    exact L.blk_coord i k (hk ▸ h)
  · simp only [L4.LinModel.ι, h, ↓reduceDIte]
    have hj : L.coord i ((L.emb i).symm ⟨j, h⟩) = j := by
      simp [coord]
    conv_rhs => rw [← hj]
    rw [embL_apply_self (L.coord_injective i)]

/-- The fixed sheet `i` vanishes on the block `i`. -/
theorem ι_apply_of_blk (i : Fin q) (x : Fin (n i) → ℝ) {j : Fin d} (h : L.blk j = some i) :
    L.ι i x j = 0 := by
  simp [L4.LinModel.ι, h]

/-- The block `i` has `d − n i` coordinates. -/
theorem card_blk (i : Fin q) :
    (Finset.univ.filter fun j => L.blk j = some i).card + n i = d := by
  have h1 := Fintype.card_congr (L.emb i)
  rw [Fintype.card_fin, Fintype.card_subtype] at h1
  rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

end TopComb.MW.L4.LinModel
