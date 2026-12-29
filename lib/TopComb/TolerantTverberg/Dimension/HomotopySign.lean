module

public import TopComb.TolerantTverberg.Dimension.Interfaces
public import TopComb.PLTop.CrossMatrix
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Signs of crossings: permutations and changes of the time

Two facts on the crossings of a homotopy that the concatenation of homotopies (`homotopyStmt`)
needs.

* `crossSign_tupAct`: permuting the factors changes the sign of a crossing by the sign
  `TopComb.twist`, as for `localSign` (`TopComb.localSign_tupAct`). The time column stays the last
  one.
* `IsTransverseCrossing.tupAct`, `crossNum_tupAct`: the same for transverse crossings and for the
  number of crossings.
* `crossSign_of_eventually_time`, `IsTransverseCrossing.of_eventually_time`: a change `t ↦ a t + b`
  of the time with `a > 0` keeps transverse crossings and their signs.
-/

@[expose] public section

noncomputable section

open Finset TopComb Topology

namespace TopComb.TolerantTverberg.Dimension

variable {r N d : ℕ}

/-! ### Permutations of the factors -/

/-- Permuting the factors permutes the `r`-fold points of a homotopy. -/
theorem homInterPts_tupAct (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) :
    homInterPts H (tupAct π σ) = (fun p => (p.1, tupAct π p.2)) '' homInterPts H σ := by
  ext ⟨t, x⟩
  simp only [homInterPts, interPts_tupAct, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨ht, y, hy, rfl⟩
    exact ⟨t, y, ⟨ht, hy⟩, rfl, rfl⟩
  · rintro ⟨t', y, ⟨ht, hy⟩, rfl, rfl⟩
    exact ⟨ht, y, hy, rfl⟩

/-- The inversions of the relabelling of the columns, with the time column: the time label is the
largest one and is fixed, so the sign is that without the time column. -/
theorem prod_crossColSet_eq_blockSign (π : Equiv.Perm (Fin r)) (σ : Fin r → Finset (Fin (N + 1)))
    {β : ColIdx r ≃ ColIdx r}
    (hβ : ∀ (i : Fin r) (n : ℕ),
      β (toLex ((i : WithTop (Fin r)), n)) = toLex (((π i : Fin r) : WithTop (Fin r)), n))
    (hβtop : ∀ n : ℕ, β (toLex ((⊤ : WithTop (Fin r)), n)) = toLex ((⊤ : WithTop (Fin r)), n)) :
    ∏ c ∈ crossColSet d σ, ∏ c' ∈ crossColSet d σ,
      (if c < c' ∧ β c' < β c then (-1 : ℤ) else 1) = blockSign (dims σ) π := by
  have htime : β (timeIdx r d) = timeIdx r d := hβtop d
  have hlt : ∀ c ∈ colSet d σ, c < timeIdx r d ∧ β c < timeIdx r d := by
    intro c hc
    rcases mem_colSet.1 hc with ⟨j, v, -, rfl⟩ | ⟨k, rfl⟩
    · rw [hβ]
      simp [timeIdx, Prod.Lex.toLex_lt_toLex]
    · rw [hβtop]
      simp [timeIdx, Prod.Lex.toLex_lt_toLex]
  rw [crossColSet, prod_insert (timeIdx_notMem_colSet σ), prod_eq_one, one_mul,
    ← prod_colSet_eq_blockSign (d := d) π σ hβ hβtop]
  · refine prod_congr rfl fun c hc => ?_
    rw [prod_insert (timeIdx_notMem_colSet σ), ite_eq_right, one_mul]
    rw [htime]
    exact fun h => lt_asymm h.2 (hlt c hc).2
  · intro c hc
    refine ite_eq_right fun h => ?_
    rcases mem_insert.1 hc with rfl | hc
    · exact lt_irrefl _ h.1
    · exact lt_asymm h.1 (hlt c hc).1

/-- Permuting the factors changes the sign of a crossing by `twist`. -/
theorem crossSign_tupAct (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) (t : ℝ) (x : Fin r → Fin (N + 1) → ℝ) :
    crossSign H (tupAct π σ) (t, tupAct π x) = twist d π σ * crossSign H σ (t, x) := by
  obtain ⟨β, hβ, hβtop⟩ := exists_colPerm π
  have htime : β (timeIdx r d) = timeIdx r d := hβtop d
  have hcol : crossColSet d (tupAct π σ) = (crossColSet d σ).map β.toEmbedding := by
    rw [crossColSet, crossColSet, colSet_tupAct (d := d) π σ hβ hβtop, map_insert]
    simp [htime]
  have hvec : ∀ (c : ColIdx r) (a : Fin r × Fin d),
      crossVec H (tupAct π σ) (t, tupAct π x) (β c) a =
        crossVec H σ (t, x) c (π.symm a.1, a.2) := by
    intro c a
    by_cases hc : c = timeIdx r d
    · subst hc
      simp only [crossVec, htime, ite_true, tupAct_apply]
    · have hc' : β c ≠ timeIdx r d := fun h => hc (β.injective (h.trans htime.symm))
      simp only [crossVec, hc, hc', ite_false]
      exact colVec_tupAct (H t) π σ x hβ hβtop c a
  have hmem : ∀ c, c ∈ crossColSet d σ ↔ β c ∈ crossColSet d (tupAct π σ) := by
    intro c; rw [hcol]; simp
  unfold crossSign
  by_cases h : #(crossColSet d σ) = r * d
  swap
  · have h' : ¬ #(crossColSet d (tupAct π σ)) = r * d := by rwa [hcol, card_map]
    simp [h, h']
  have h' : #(crossColSet d (tupAct π σ)) = r * d := by rwa [hcol, card_map]
  simp only [h, h', dite_true]
  set τ₁ : Equiv.Perm (Fin (r * d)) := (((crossColSet d σ).orderIsoOfFin h).toEquiv.trans
    (β.subtypeEquiv hmem)).trans ((crossColSet d (tupAct π σ)).orderIsoOfFin h').toEquiv.symm
    with hτ₁
  have key : ∀ k, (crossColSet d (tupAct π σ)).orderEmbOfFin h' (τ₁ k) =
      β ((crossColSet d σ).orderEmbOfFin h k) := by
    intro k
    rw [← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply]
    simp [τ₁]
  set τ : Equiv.Perm (Fin r × Fin d) := finProdFinEquiv.symm.permCongr τ₁.symm with hτ
  set ρ : Equiv.Perm (Fin r × Fin d) := Equiv.prodCongrLeft fun _ => π.symm with hρ
  have hM : crossMatrix H (tupAct π σ) (t, tupAct π x) h' =
      ((crossMatrix H σ (t, x) h).submatrix ρ id).submatrix id τ := by
    ext a b
    simp only [crossMatrix, Matrix.submatrix_apply, Matrix.of_apply, id]
    have : (crossColSet d (tupAct π σ)).orderEmbOfFin h' (finProdFinEquiv b) =
        β ((crossColSet d σ).orderEmbOfFin h (finProdFinEquiv (τ b))) := by
      rw [← key]
      simp only [τ, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    rw [this, hvec]
    rfl
  rw [hM, Matrix.det_permute', Matrix.det_permute]
  have hsτ : ((Equiv.Perm.sign τ : ℤˣ) : ℤ) = blockSign (dims σ) π := by
    rw [hτ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_symm, hτ₁, sign_orderIso_trans,
      prod_crossColSet_eq_blockSign π σ hβ hβtop]
  have hsρ : ((Equiv.Perm.sign ρ : ℤˣ) : ℤ) = ((Equiv.Perm.sign π : ℤˣ) : ℤ) ^ d := by
    rw [hρ, Equiv.Perm.sign_prodCongrLeft]; simp
  rw [sign_mul, sign_mul]
  push_cast [sign_units_cast]
  rw [twist, ← hsτ, ← hsρ]
  ring

/-- Permuting the factors keeps transverse crossings. -/
theorem _root_.TopComb.IsTransverseCrossing.tupAct {H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ}
    {σ : Fin r → Finset (Fin (N + 1))} {t : ℝ} {x : Fin r → Fin (N + 1) → ℝ}
    (h : IsTransverseCrossing H σ (t, x)) (π : Equiv.Perm (Fin r)) :
    IsTransverseCrossing H (TopComb.tupAct π σ) (t, TopComb.tupAct π x) := by
  refine ⟨h.1, fun i => h.2.1 (π.symm i), fun i => h.2.2.1 (π.symm i), ?_⟩
  rw [crossSign_tupAct]
  refine mul_ne_zero ?_ h.2.2.2
  rcases twist_eq_one_or d π σ with h | h <;> simp [h]

/-- Permuting the factors changes the number of crossings by the sign `twist`. -/
theorem crossNum_tupAct (H : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ) (π : Equiv.Perm (Fin r))
    (σ : Fin r → Finset (Fin (N + 1))) :
    crossNum H (tupAct π σ) = twist d π σ * crossNum H σ := by
  have hinj : Function.Injective fun p : ℝ × (Fin r → Fin (N + 1) → ℝ) =>
      (p.1, tupAct π p.2) := fun p q h =>
    Prod.ext (Prod.mk.inj h).1 (tupAct_injective π (Prod.mk.inj h).2)
  unfold crossNum
  rw [homInterPts_tupAct, finsum_mem_image hinj.injOn, mul_finsum_mem]
  exact finsum_mem_congr rfl fun p _ => crossSign_tupAct H π σ p.1 p.2

/-! ### Changes of the time -/

/-- If `H'` at times `t` near `t₀` is `H` at time `a t + b` with `a > 0`, then the crossings of `H'`
at time `t₀` have the signs of those of `H` at time `a t₀ + b`. -/
theorem crossSign_of_eventually_time {H H' : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ} {a b t₀ : ℝ}
    (ha : 0 < a) (h : ∀ᶠ t in 𝓝 t₀, H' t = H (a * t + b)) (σ : Fin r → Finset (Fin (N + 1)))
    (x : Fin r → Fin (N + 1) → ℝ) : crossSign H' σ (t₀, x) = crossSign H σ (a * t₀ + b, x) := by
  have hvec : ∀ c, crossVec H' σ (t₀, x) c = fun p =>
      crossVec H σ (a * t₀ + b, x) c p * (if c = timeIdx r d then a else 1) := by
    intro c
    funext p
    by_cases hc : c = timeIdx r d
    · simp only [crossVec, hc, ite_true]
      have h1 : (fun t => H' t (x p.1) p.2) =ᶠ[𝓝 t₀] fun t => H (a * t + b) (x p.1) p.2 := by
        filter_upwards [h] with t ht
        rw [ht]
      rw [h1.deriv_eq]
      have h2 := deriv_comp_mul_left a (fun s => H (s + b) (x p.1) p.2) t₀
      have h3 := deriv_comp_add_const (f := fun s => H s (x p.1) p.2) b (a * t₀)
      rw [h2, h3, smul_eq_mul, mul_comm]
    · simp only [crossVec, hc, ite_false, mul_one]
      rw [h.self_of_nhds]
  unfold crossSign
  split_ifs with hc
  · have hM : crossMatrix H' σ (t₀, x) hc = crossMatrix H σ (a * t₀ + b, x) hc *
        Matrix.diagonal fun q => if crossLabel hc q = timeIdx r d then a else 1 := by
      ext p q
      rw [Matrix.mul_diagonal]
      simp only [crossMatrix, Matrix.of_apply, crossLabel]
      rw [hvec]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, prod_crossLabel_ite hc timeIdx_mem_crossColSet,
      sign_mul, sign_pos ha, mul_one]
  · rfl

/-- If `H'` at times `t` near `t₀` is `H` at time `a t + b` with `a > 0`, then a transverse crossing
of `H` at time `a t₀ + b` gives a transverse crossing of `H'` at time `t₀`. -/
theorem _root_.TopComb.IsTransverseCrossing.of_eventually_time
    {H H' : ℝ → (Fin (N + 1) → ℝ) → Fin d → ℝ} {a b t₀ : ℝ} {σ : Fin r → Finset (Fin (N + 1))}
    {x : Fin r → Fin (N + 1) → ℝ} (hx : IsTransverseCrossing H σ (a * t₀ + b, x)) (ha : 0 < a)
    (h : ∀ᶠ t in 𝓝 t₀, H' t = H (a * t + b)) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    IsTransverseCrossing H' σ (t₀, x) := by
  refine ⟨ht₀, hx.2.1, fun i => ?_, by rw [crossSign_of_eventually_time ha h]; exact hx.2.2.2⟩
  obtain ⟨ε, hε, A, hA⟩ := hx.2.2.1 i
  obtain ⟨δ, hδ, hδh⟩ := Metric.eventually_nhds_iff.1 h
  let T : ℝ × (Fin (N + 1) → ℝ) →ᵃ[ℝ] ℝ × (Fin (N + 1) → ℝ) :=
    ((a • LinearMap.fst ℝ ℝ (Fin (N + 1) → ℝ)).prod
      (LinearMap.snd ℝ ℝ (Fin (N + 1) → ℝ))).toAffineMap + AffineMap.const ℝ _ (b, 0)
  have hT : ∀ t z, T (t, z) = (a * t + b, z) := fun t z => by simp [T]
  refine ⟨min (min δ ε) (ε / a), by positivity, A.comp T, fun t z ht hz hzx => ?_⟩
  have ht1 : |t - t₀| < δ := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : |t - t₀| < ε / a := ht.trans_le (min_le_right _ _)
  rw [hδh (by rwa [Real.dist_eq]), AffineMap.comp_apply, hT]
  refine hA _ _ ?_ hz (hzx.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have h1 : a * t + b - (a * t₀ + b) = a * (t - t₀) := by ring
  change |a * t + b - (a * t₀ + b)| < ε
  rw [h1, abs_mul, abs_of_pos ha]
  rwa [lt_div_iff₀' ha] at ht2

end TopComb.TolerantTverberg.Dimension
