module

public import TopComb.PLTop.Whitney.MidIndep
public import TopComb.PLTop.Whitney.RailMid

@[expose] public section

/-!
# Generic choices for the middle of the core

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) depends on a
parameter `π = (c', e')` (the segment rail, `PLTop/Whitney/CoreRails.lean`) and its frame on a
correction with columns `v` (`PLTop/Whitney/FrameGeneric.lean`). This file makes the two generic
choices.

* `exists_strata_cols`: on a rail surface with one-sided `t`-derivatives `sl k σ` and
  `σ`-derivatives `u j t`, generic columns `v` make the frame map of every pair of mixtures
  injective wherever the mixtures are independent and the correction does not vanish. The count
  runs over the two-dimensional strata (`t` or the weight at a crease, `σ` or the weight at a
  rail), as in `exists_bad_mid_indep` (`PLTop/Whitney/MidIndep.lean`); each stratum has
  dimension `2`, its spanning vectors are the two mixtures, so `p' + 4 ≤ dim V` suffices.
* `exists_mem_ball_notMem`: a point of a given ball outside finitely many sets of small
  Hausdorff dimension (the generic `π`).
* `exists_bad_junction_shift`: the junction condition of `exists_bad_junction`
  (`PLTop/Whitney/RailMid.lean`) at the far end of the segment rail, where the lift points
  towards `c' + l e'`, by a linear change of the parameter.
-/

noncomputable section

open Set Metric Module
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Columns -/

theorem colMap_sub {p' : ℕ} (v v' : Fin p' → V) : colMap v - colMap v' = colMap (v - v') := by
  ext z
  simp only [sub_apply, colMap_apply, Pi.sub_apply, smul_sub,
    Finset.sum_sub_distrib]

theorem norm_colMap_le {p' : ℕ} (v : Fin p' → V) : ‖colMap v‖ ≤ ∑ i, ‖v i‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    fun z => ?_
  rw [colMap_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (norm_nonneg _)

theorem norm_colMap_two_le (a b : V) : ‖colMap ![a, b]‖ ≤ ‖a‖ + ‖b‖ := by
  simpa [Fin.sum_univ_two] using norm_colMap_le ![a, b]

/-- `exists_generic_cols` for families indexed by a finite type, with constant `m` and `n`. -/
theorem exists_generic_cols_finite [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι] {p' m n : ℕ}
    (hdim : m + n + p' ≤ finrank ℝ V)
    {P : ι → Set (Fin m → ℝ)} {U : ι → (Fin m → ℝ) → (Fin n → ℝ) →L[ℝ] V}
    {Mb : ι → (Fin m → ℝ) → (Fin p' → ℝ) →L[ℝ] V} {κ : ι → (Fin m → ℝ) → ℝ}
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hU : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖U i x - U i x'‖ ≤ L * dist x x')
    (hUb : ∀ i, ∀ x ∈ P i, ‖U i x‖ ≤ C)
    (hM : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖Mb i x - Mb i x'‖ ≤ L * dist x x')
    (hMb : ∀ i, ∀ x ∈ P i, ‖Mb i x‖ ≤ C)
    (hκ : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, |κ i x - κ i x'| ≤ L * dist x x')
    (hκb : ∀ i, ∀ x ∈ P i, |κ i x| ≤ C) :
    ∃ v : Fin p' → V, ∀ i, ∀ x ∈ P i, κ i x ≠ 0 → ∀ (j : Fin p') (y : Fin n → ℝ)
      (z : Fin p' → ℝ), (∀ l, j ≤ l → z l = 0) →
      (Mb i x + κ i x • colMap v) (Pi.single j 1) ≠
        U i x y + (Mb i x + κ i x • colMap v) z := by
  set e := Fintype.equivFin ι
  obtain ⟨v, hv⟩ := exists_generic_cols (K := Fintype.card ι) (m := fun _ => m) (n := fun _ => n)
    (fun _ => hdim) (P := fun i => P (e.symm i)) (U := fun i => U (e.symm i))
    (Mb := fun i => Mb (e.symm i)) (κ := fun i => κ (e.symm i)) hL hC
    (fun i => hU _) (fun i => hUb _) (fun i => hM _) (fun i => hMb _) (fun i => hκ _)
    (fun i => hκb _)
  refine ⟨v, fun i x hx hκx j y z hz => ?_⟩
  have := hv (e i) x (by simpa using hx) (by simpa using hκx) j y z hz
  simpa using this

/-- **Generic columns on the strata of a rail surface.** Let `sl k σ` (the `t`-derivative on the
piece `k`) be Lipschitz in `σ`, `u j t` (the `σ`-derivative on the band `j`) Lipschitz in `t` on
each piece, and the base frame `Mb` and the factor `κ` Lipschitz on each piece. If
`p' + 4 ≤ dim V`, some columns `v` make the frame map of every pair of mixtures of one-sided
derivatives and `Mb + κ colMap v` injective, wherever the two mixtures are independent and
`κ ≠ 0`. -/
theorem exists_strata_cols [FiniteDimensional ℝ V] {p' N J : ℕ} (hdim : 4 + p' ≤ finrank ℝ V)
    {τ : ℕ → ℝ} {g : ℝ} (hg : 0 < g) (hgap : ∀ k < N, g ≤ τ (k + 1) - τ k)
    {sl u : ℕ → ℝ → V} {Mb : ℝ × ℝ → (Fin p' → ℝ) →L[ℝ] V} {κ : ℝ × ℝ → ℝ} {L C : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsl : ∀ k < N, ∀ σ ∈ Icc (0 : ℝ) J, ∀ σ' ∈ Icc (0 : ℝ) J,
      ‖sl k σ - sl k σ'‖ ≤ L * |σ - σ'|)
    (hslb : ∀ k < N, ∀ σ ∈ Icc (0 : ℝ) J, ‖sl k σ‖ ≤ C)
    (hu : ∀ k < N, ∀ j < J, ∀ t ∈ Icc (τ k) (τ (k + 1)), ∀ t' ∈ Icc (τ k) (τ (k + 1)),
      ‖u j t - u j t'‖ ≤ L * |t - t'|)
    (hub : ∀ k < N, ∀ j < J, ∀ t ∈ Icc (τ k) (τ (k + 1)), ‖u j t‖ ≤ C)
    (hM : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J,
      ∀ b' ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J, ‖Mb b - Mb b'‖ ≤ L * dist b b')
    (hMb : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J, ‖Mb b‖ ≤ C)
    (hκ : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J,
      ∀ b' ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J, |κ b - κ b'| ≤ L * dist b b')
    (hκb : ∀ k < N, ∀ b ∈ Icc (τ k) (τ (k + 1)) ×ˢ Icc (0 : ℝ) J, |κ b| ≤ C) :
    ∃ v : Fin p' → V, ∀ k < N, ∀ k' < N, ∀ j < J, ∀ j' < J,
      ∀ t ∈ Icc (τ k) (τ (k + 1)) ∩ Icc (τ k') (τ (k' + 1)),
      ∀ σ ∈ Icc (j : ℝ) (j + 1) ∩ Icc (j' : ℝ) (j' + 1), ∀ θ ∈ Icc (0 : ℝ) 1,
      ∀ θ' ∈ Icc (0 : ℝ) 1,
      (∀ x y : ℝ, x • (θ • sl k σ + (1 - θ) • sl k' σ) +
        y • (θ' • u j t + (1 - θ') • u j' t) = 0 → x = 0 ∧ y = 0) →
      κ (t, σ) ≠ 0 → ∀ w z, frameMap (θ • sl k σ + (1 - θ) • sl k' σ)
        (θ' • u j t + (1 - θ') • u j' t) (Mb (t, σ) + κ (t, σ) • colMap v) w z = 0 →
        w = 0 ∧ z = 0 := by
  classical
  -- the strata: two free coordinates among `t`, `θ`, `σ`, `θ'`
  let T (k k' : ℕ) (x : Fin 2 → ℝ) : ℝ := if k = k' then x 0 else τ (max k k')
  let Θ (k k' : ℕ) (x : Fin 2 → ℝ) : ℝ := if k = k' then 1 else x 0
  let S (j j' : ℕ) (x : Fin 2 → ℝ) : ℝ := if j = j' then x 1 else ((max j j' : ℕ) : ℝ)
  let Θ' (j j' : ℕ) (x : Fin 2 → ℝ) : ℝ := if j = j' then 1 else x 1
  let ι := Fin N × Fin N × Fin J × Fin J
  let P (i : ι) : Set (Fin 2 → ℝ) :=
    {x | T i.1 i.2.1 x ∈ Icc (τ i.1) (τ (i.1 + 1)) ∩ Icc (τ i.2.1) (τ (i.2.1 + 1)) ∧
      Θ i.1 i.2.1 x ∈ Icc (0 : ℝ) 1 ∧
      S i.2.2.1 i.2.2.2 x ∈ Icc (i.2.2.1 : ℝ) (i.2.2.1 + 1) ∩ Icc (i.2.2.2 : ℝ) (i.2.2.2 + 1) ∧
      Θ' i.2.2.1 i.2.2.2 x ∈ Icc (0 : ℝ) 1}
  have h0 : ∀ x x' : Fin 2 → ℝ, |x 0 - x' 0| ≤ dist x x' := fun x x' => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x x' 0
  have h1 : ∀ x x' : Fin 2 → ℝ, |x 1 - x' 1| ≤ dist x x' := fun x x' => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist x x' 1
  have hT : ∀ k k' x x', |T k k' x - T k k' x'| ≤ dist x x' := fun k k' x x' => by
    simp only [T]; split_ifs
    · exact h0 x x'
    · simp
  have hΘ : ∀ k k' x x', |Θ k k' x - Θ k k' x'| ≤ dist x x' := fun k k' x x' => by
    simp only [Θ]; split_ifs
    · simp
    · exact h0 x x'
  have hS : ∀ j j' x x', |S j j' x - S j j' x'| ≤ dist x x' := fun j j' x x' => by
    simp only [S]; split_ifs
    · exact h1 x x'
    · simp
  have hΘ' : ∀ j j' x x', |Θ' j j' x - Θ' j j' x'| ≤ dist x x' := fun j j' x x' => by
    simp only [Θ']; split_ifs
    · simp
    · exact h1 x x'
  have hTS : ∀ k k' j j' x x', dist (T k k' x, S j j' x) (T k k' x', S j j' x') ≤ dist x x' :=
    fun k k' j j' x x' => by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_le (hT k k' x x') (hS j j' x x')
  -- the data on the strata
  let c₁ (i : ι) (x : Fin 2 → ℝ) : V :=
    Θ i.1 i.2.1 x • sl i.1 (S i.2.2.1 i.2.2.2 x) +
      (1 - Θ i.1 i.2.1 x) • sl i.2.1 (S i.2.2.1 i.2.2.2 x)
  let c₂ (i : ι) (x : Fin 2 → ℝ) : V :=
    Θ' i.2.2.1 i.2.2.2 x • u i.2.2.1 (T i.1 i.2.1 x) +
      (1 - Θ' i.2.2.1 i.2.2.2 x) • u i.2.2.2 (T i.1 i.2.1 x)
  have hSJ : ∀ i : ι, ∀ x ∈ P i, S i.2.2.1 i.2.2.2 x ∈ Icc (0 : ℝ) J := fun i x hx => by
    have hj := i.2.2.1.isLt
    have hjJ : ((i.2.2.1 : ℕ) : ℝ) + 1 ≤ J := by exact_mod_cast hj
    exact ⟨(Nat.cast_nonneg _).trans hx.2.2.1.1.1, hx.2.2.1.1.2.trans hjJ⟩
  have hc₁ : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖c₁ i x - c₁ i x'‖ ≤ (2 * C + 2 * L) * dist x x' := by
    intro i x hx x' hx'
    have h := norm_mix_sub_le (Θ := Θ i.1 i.2.1 x) (Θ' := Θ i.1 i.2.1 x')
      (X := sl i.1 (S i.2.2.1 i.2.2.2 x)) (Y := sl i.2.1 (S i.2.2.1 i.2.2.2 x))
      (X' := sl i.1 (S i.2.2.1 i.2.2.2 x')) (Y' := sl i.2.1 (S i.2.2.1 i.2.2.2 x')) hx'.2.1
      (hslb _ i.1.isLt _ (hSJ i x hx)) (hslb _ i.2.1.isLt _ (hSJ i x hx))
    refine h.trans ?_
    have e1 := hsl _ i.1.isLt _ (hSJ i x hx) _ (hSJ i x' hx')
    have e2 := hsl _ i.2.1.isLt _ (hSJ i x hx) _ (hSJ i x' hx')
    have f1 := hΘ i.1 i.2.1 x x'
    have f2 := hS i.2.2.1 i.2.2.2 x x'
    have : 0 ≤ dist x x' := dist_nonneg
    nlinarith [abs_nonneg (Θ i.1 i.2.1 x - Θ i.1 i.2.1 x'),
      abs_nonneg (S i.2.2.1 i.2.2.2 x - S i.2.2.1 i.2.2.2 x')]
  have hc₁b : ∀ i, ∀ x ∈ P i, ‖c₁ i x‖ ≤ C := by
    intro i x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.2.1.1,
      abs_of_nonneg (sub_nonneg.2 hx.2.1.2)]
    have e1 := hslb _ i.1.isLt _ (hSJ i x hx)
    have e2 := hslb _ i.2.1.isLt _ (hSJ i x hx)
    nlinarith [hx.2.1.1, hx.2.1.2]
  have hc₂ : ∀ i, ∀ x ∈ P i, ∀ x' ∈ P i, ‖c₂ i x - c₂ i x'‖ ≤ (2 * C + 2 * L) * dist x x' := by
    intro i x hx x' hx'
    have hj := i.2.2.1.isLt
    have hj' := i.2.2.2.isLt
    have h := norm_mix_sub_le (Θ := Θ' i.2.2.1 i.2.2.2 x) (Θ' := Θ' i.2.2.1 i.2.2.2 x')
      (X := u i.2.2.1 (T i.1 i.2.1 x)) (Y := u i.2.2.2 (T i.1 i.2.1 x))
      (X' := u i.2.2.1 (T i.1 i.2.1 x')) (Y' := u i.2.2.2 (T i.1 i.2.1 x')) hx'.2.2.2
      (hub _ i.1.isLt _ hj _ hx.1.1) (hub _ i.1.isLt _ hj' _ hx.1.1)
    refine h.trans ?_
    have e1 := hu _ i.1.isLt _ hj _ hx.1.1 _ hx'.1.1
    have e2 := hu _ i.1.isLt _ hj' _ hx.1.1 _ hx'.1.1
    have f1 := hΘ' i.2.2.1 i.2.2.2 x x'
    have f2 := hT i.1 i.2.1 x x'
    have : 0 ≤ dist x x' := dist_nonneg
    nlinarith [abs_nonneg (Θ' i.2.2.1 i.2.2.2 x - Θ' i.2.2.1 i.2.2.2 x'),
      abs_nonneg (T i.1 i.2.1 x - T i.1 i.2.1 x')]
  have hc₂b : ∀ i, ∀ x ∈ P i, ‖c₂ i x‖ ≤ C := by
    intro i x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx.2.2.2.1,
      abs_of_nonneg (sub_nonneg.2 hx.2.2.2.2)]
    have e1 := hub _ i.1.isLt _ i.2.2.1.isLt _ hx.1.1
    have e2 := hub _ i.1.isLt _ i.2.2.2.isLt _ hx.1.1
    nlinarith [hx.2.2.2.1, hx.2.2.2.2]
  have hbP : ∀ i, ∀ x ∈ P i,
      (T i.1 i.2.1 x, S i.2.2.1 i.2.2.2 x) ∈ Icc (τ i.1) (τ (i.1 + 1)) ×ˢ Icc (0 : ℝ) J :=
    fun i x hx => ⟨hx.1.1, hSJ i x hx⟩
  obtain ⟨v, hv⟩ := exists_generic_cols_finite (ι := ι) (m := 2) (n := 2) (p' := p')
    (by omega) (P := P) (U := fun i x => colMap ![c₁ i x, c₂ i x])
    (Mb := fun i x => Mb (T i.1 i.2.1 x, S i.2.2.1 i.2.2.2 x))
    (κ := fun i x => κ (T i.1 i.2.1 x, S i.2.2.1 i.2.2.2 x))
    (L := 4 * C + 4 * L + L) (C := 2 * C + C) (by positivity) (by positivity)
    (fun i x hx x' hx' => by
      rw [colMap_sub]
      have e : (![c₁ i x, c₂ i x] - ![c₁ i x', c₂ i x'] : Fin 2 → V) =
          ![c₁ i x - c₁ i x', c₂ i x - c₂ i x'] := by
        ext l; fin_cases l <;> rfl
      rw [e]
      refine (norm_colMap_two_le _ _).trans ?_
      have := hc₁ i x hx x' hx'
      have := hc₂ i x hx x' hx'
      have : 0 ≤ dist x x' := dist_nonneg
      nlinarith)
    (fun i x hx => (norm_colMap_two_le _ _).trans (by linarith [hc₁b i x hx, hc₂b i x hx]))
    (fun i x hx x' hx' => (hM _ i.1.isLt _ (hbP i x hx) _ (hbP i x' hx')).trans
      (mul_le_mul (by linarith) (hTS _ _ _ _ x x') dist_nonneg (by positivity)))
    (fun i x hx => (hMb _ i.1.isLt _ (hbP i x hx)).trans (by linarith))
    (fun i x hx x' hx' => (hκ _ i.1.isLt _ (hbP i x hx) _ (hbP i x' hx')).trans
      (mul_le_mul (by linarith) (hTS _ _ _ _ x x') dist_nonneg (by positivity)))
    (fun i x hx => (hκb _ i.1.isLt _ (hbP i x hx)).trans (by linarith))
  refine ⟨v, fun k hk k' hk' j hj j' hj' t ht σ hσ θ hθ θ' hθ' hind hκ0 w z hwz => ?_⟩
  -- the point of the stratum
  set x : Fin 2 → ℝ := ![if k = k' then t else θ, if j = j' then σ else θ'] with hxdef
  have hTx : T k k' x = t := by
    simp only [T, hxdef, Matrix.cons_val_zero]
    split_ifs with h
    · rfl
    · rcases lt_or_gt_of_ne h with h' | h'
      · obtain ⟨e1, e2⟩ := piece_adj hg hgap hk' h' ht.1 ht.2
        rw [max_eq_right h'.le, e2, e1]
      · obtain ⟨e1, e2⟩ := piece_adj hg hgap hk h' ht.2 ht.1
        rw [max_eq_left h'.le, e2, e1]
  have hSx : S j j' x = σ := by
    simp only [S, hxdef, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs with h
    · rfl
    · rcases lt_or_gt_of_ne h with h' | h'
      · have e : j' = j + 1 := by
          by_contra hne
          have : (j : ℝ) + 1 + 1 ≤ j' := by exact_mod_cast (show j + 1 + 1 ≤ j' by omega)
          linarith [hσ.1.2, hσ.2.1]
        subst e
        rw [max_eq_right h'.le]
        have := hσ.2.1
        push_cast at this ⊢
        linarith [hσ.1.2]
      · have e : j = j' + 1 := by
          by_contra hne
          have : (j' : ℝ) + 1 + 1 ≤ j := by exact_mod_cast (show j' + 1 + 1 ≤ j by omega)
          linarith [hσ.2.2, hσ.1.1]
        subst e
        rw [max_eq_left h'.le]
        have := hσ.1.1
        push_cast at this ⊢
        linarith [hσ.2.2]
  set i : ι := (⟨k, hk⟩, ⟨k', hk'⟩, ⟨j, hj⟩, ⟨j', hj'⟩) with hidef
  have hxP : x ∈ P i := by
    refine ⟨by simpa only [hidef] using (hTx ▸ ht), ?_, by simpa only [hidef] using
      (hSx ▸ hσ), ?_⟩
    · simp only [Θ, hxdef, Matrix.cons_val_zero, hidef]; split_ifs with h
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hθ
    · simp only [Θ', hxdef, Matrix.cons_val_one, Matrix.cons_val_zero, hidef]; split_ifs with h
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hθ'
  have hc₁x : c₁ i x = θ • sl k σ + (1 - θ) • sl k' σ := by
    simp only [c₁, hidef, hSx]
    by_cases hkk : k = k'
    · subst hkk; simp only [Θ, ↓reduceIte, one_smul, sub_self, zero_smul, add_zero]
      exact (mix_self θ _).symm
    · simp only [Θ, hxdef, hkk, ↓reduceIte, Matrix.cons_val_zero]
  have hc₂x : c₂ i x = θ' • u j t + (1 - θ') • u j' t := by
    simp only [c₂, hidef, hTx]
    by_cases hjj : j = j'
    · subst hjj; simp only [Θ', ↓reduceIte, one_smul, sub_self, zero_smul, add_zero]
      exact (mix_self θ' _).symm
    · simp only [Θ', hxdef, hjj, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hTSx : (T i.1 i.2.1 x, S i.2.2.1 i.2.2.2 x) = (t, σ) := by
    simp only [hidef]; rw [hTx, hSx]
  have hcol := hv i x hxP (by simpa only [hTSx] using hκ0)
  rw [hTSx] at hcol
  have e1 : colMap ![c₁ i x, c₂ i x] (Pi.single 0 1) = θ • sl k σ + (1 - θ) • sl k' σ := by
    rw [colMap_single]; simpa using hc₁x
  have e2 : colMap ![c₁ i x, c₂ i x] (Pi.single 1 1) = θ' • u j t + (1 - θ') • u j' t := by
    rw [colMap_single]; simpa using hc₂x
  rw [← e1, ← e2] at hwz hind
  exact frameMap_eq_zero_of_cols hind hcol hwz

/-! ### Generic points -/

/-- **A generic point in a ball.** Finitely many sets of Hausdorff dimension `< dim W` leave a
point of every open ball. -/
theorem exists_mem_ball_notMem {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {ι : Type*} [Finite ι] {B : ι → Set W}
    (hB : ∀ i, dimH (B i) < finrank ℝ W) (w₀ : W) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ ball w₀ r, ∀ i, w ∉ B i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨w₀, mem_ball_self hr, fun i => isEmptyElim i⟩
  have hU : dimH (⋃ i, B i) < finrank ℝ W := by
    rw [dimH_iUnion]
    cases nonempty_fintype ι
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => dimH (B i))
      Finset.univ_nonempty
    exact lt_of_le_of_lt (iSup_le fun i => hi₀ i (Finset.mem_univ _)) (hB i₀)
  obtain ⟨w, hwU, hwB⟩ := (dense_compl_of_dimH_lt_finrank hU).inter_open_nonempty
    (ball w₀ r) isOpen_ball ⟨w₀, mem_ball_self hr⟩
  exact ⟨w, hwU, fun i hi => hwB (mem_iUnion.2 ⟨i, hi⟩)⟩

/-! ### The junction at the far end -/

/-- **The junction at the far end of the segment rail.** The condition of `exists_bad_junction`
with `π.1 + l π.2` in place of `π.1`: the lift towards `c' + l e'` and the slope `e'` are
independent of the plane and the frame for `π = (c', e')` outside a set of dimension
`≤ dim V + dim Z + 3`. -/
theorem exists_bad_junction_shift {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] (g n m : V) (l : ℝ)
    (E : Z →L[ℝ] V) (hE : ∀ (a b : ℝ) (z : Z), a • g + b • n + E z = 0 → a = 0 ∧ b = 0 ∧ z = 0) :
    ∃ B : Set (V × V), dimH B ≤ (finrank ℝ V + finrank ℝ Z + 3 : ℕ) ∧
      ∀ π ∉ B, ∀ (a b r s : ℝ) (z : Z),
        a • g + b • n + r • (π.1 + l • π.2 - m) + s • π.2 + E z = 0 →
        a = 0 ∧ b = 0 ∧ r = 0 ∧ s = 0 ∧ z = 0 := by
  obtain ⟨B, hB, hπ⟩ := exists_bad_junction g n m E hE
  let ψ : V × V →L[ℝ] V × V :=
    ((ContinuousLinearMap.fst ℝ V V) - l • ContinuousLinearMap.snd ℝ V V).prod
      (ContinuousLinearMap.snd ℝ V V)
  refine ⟨ψ '' B, (ψ.lipschitzWith.dimH_image_le B).trans hB, fun π hπB a b r s z h => ?_⟩
  have hmem : ((π.1 + l • π.2, π.2) : V × V) ∉ B := fun hB' => hπB ⟨_, hB', by
    ext <;> simp [ψ]⟩
  exact hπ _ hmem a b r s z h

end InjMove

end TopComb
