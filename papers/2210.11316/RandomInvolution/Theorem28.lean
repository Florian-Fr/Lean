module

public import RandomInvolution.FaceCount

/-!
# Theorem 28 of arXiv:2210.11316: the face numbers of `Z̃(2n, n^{-α})`

**Theorem 28.** For `d ≥ 1`, `Z̃ ∼ Z̃(2n, n^{-α})`: if `α < 1/d` then `f_i(Z̃) ≫ f_{i−1}(Z̃)` for
`i ≤ 2d + 1`, and if `1/(d + 1) < α` then `f_i(Z̃) ≪ f_{i−1}(Z̃)` for `i ≥ 2d + 2`. The same holds
for `Z ∼ Z(n, n^{-α})`.

This file proves the estimates behind it, with high probability:

* `splitCount_lower`: the lower tail of the number of faces of a split `(k, ℓ)` with `k, ℓ ≤ K`
  and `α (K − 1) < 2`, by Chebyshev's inequality and the second-moment bound of `FaceCount.lean`;
* `faceCount_upper`: the upper tail of the number of faces with `m` vertices, by Markov's
  inequality and the minimality of the balanced split;
* `theorem_28_lower`, `theorem_28_upper`: the two comparisons `n^γ f_{i−1} ≤ f_i` and
  `n^γ f_{2d+2} ≤ f_{2d+1}`.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace RandomInvolution

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Finset Filter TopComb
  TopComb.RandomGraph

/-! ### Counting the overlapping pairs -/

theorem card_union_samePairs_ge {V : Type} [Fintype V] {k ℓ K : ℕ} {x y : Finset V × Finset V}
    (hx : x ∈ splitIdx V k ℓ) (hy : y ∈ splitIdx V k ℓ) (hk : k ≤ K) (hl : ℓ ≤ K) :
    4 * (k.choose 2 + ℓ.choose 2) ≤
      2 * #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) +
        #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) * (K - 1) := by
  obtain ⟨hx1, hx2, hx'⟩ := mem_splitIdx.1 hx
  obtain ⟨hy1, hy2, hy'⟩ := mem_splitIdx.1 hy
  have h1 := card_union_add_card_inter (samePairs x.1 x.2) (samePairs y.1 y.2)
  rw [card_samePairs hx', card_samePairs hy', hx1, hx2, hy1, hy2] at h1
  have h2 : samePairs x.1 x.2 ∩ samePairs y.1 y.2 ⊆ samePairs y.1 y.2 ∩ pairsIn (x.1 ∪ x.2) :=
    fun e he => mem_inter.2 ⟨(mem_inter.1 he).2, samePairs_subset (mem_inter.1 he).1⟩
  have h3 := card_samePairs_inter_pairsIn_le (S := x.1 ∪ x.2) hy' (hy1.le.trans hk)
    (hy2.le.trans hl)
  rw [inter_comm (y.1 ∪ y.2)] at h3
  have h4 := card_le_card h2
  omega

variable {α : ℝ}

theorem pow_card_union_le {V : Type} [Fintype V] {n : ℕ} (hn : 1 ≤ n) (hα0 : 0 < α) {k ℓ K : ℕ}
    {x y : Finset V × Finset V} (hx : x ∈ splitIdx V k ℓ)
    (hy : y ∈ splitIdx V k ℓ) (hk : k ≤ K) (hl : ℓ ≤ K) (hK : 1 ≤ K) :
    (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) ≤
      (n : ℝ) ^ (-(2 * α * (k.choose 2 + ℓ.choose 2 : ℕ)) +
        α * ((K : ℝ) - 1) / 2 * #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2))) := by
  have h := card_union_samePairs_ge hx hy hk hl
  have h' : (4 * (k.choose 2 + ℓ.choose 2 : ℕ) : ℝ) ≤
      2 * (#(samePairs x.1 x.2 ∪ samePairs y.1 y.2) : ℝ) +
        (#((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) : ℝ) * ((K : ℝ) - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 h
    push_cast [Nat.cast_sub hK] at this ⊢
    simpa using this
  rw [pw_pow hα0.le hn]
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  nlinarith

theorem sum_overlap_le {V : Type} [Fintype V] {n : ℕ} (hnV : Fintype.card V = n) (hn : 1 ≤ n)
    (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K)
    (hK : 1 ≤ K) (hθ : α * ((K : ℝ) - 1) ≤ 2) :
    ∑ x ∈ splitIdx V k ℓ, ∑ y ∈ splitIdx V k ℓ,
        (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
          (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) ≤
      ((k + ℓ + 1) * 8 ^ (k + ℓ) : ℝ) * (n : ℝ) ^ (2 * ((k + ℓ : ℕ) : ℝ) -
        2 * α * (k.choose 2 + ℓ.choose 2 : ℕ) - 2 * (1 - α * ((K : ℝ) - 1) / 2)) := by
  set m := k + ℓ
  set a := k.choose 2 + ℓ.choose 2
  set θ := α * ((K : ℝ) - 1) / 2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set B : ℝ := (n : ℝ) ^ ((m : ℝ) - 2 * α * a - 2 * (1 - θ))
  have hB : 0 ≤ B := Real.rpow_nonneg hn0.le _
  -- the bound for one `x`
  have hone : ∀ x ∈ splitIdx V k ℓ, ∑ y ∈ splitIdx V k ℓ,
      (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
        (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) ≤
      ((m + 1) * 8 ^ m : ℝ) * B := by
    intro x hx
    obtain ⟨hx1, hx2, hx'⟩ := mem_splitIdx.1 hx
    have hSx : #(x.1 ∪ x.2) = m := by rw [card_union_of_disjoint hx', hx1, hx2]
    have hmaps : ∀ y ∈ splitIdx V k ℓ, #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) ∈ range (m + 1) := by
      intro y _
      exact mem_range.2 (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans hSx.le))
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ s ∈ range (m + 1), ∑ y ∈ (splitIdx V k ℓ).filter
        (fun y => #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) = s),
        (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
          (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) ≤ 8 ^ m * B := by
      intro s hs
      have hsm : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
      by_cases h2 : 2 ≤ s
      · have hle : ∀ y ∈ (splitIdx V k ℓ).filter
            (fun y => #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) = s),
            (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
              (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) ≤
            (n : ℝ) ^ (-(2 * α * a) + θ * s) := by
          intro y hy
          obtain ⟨hy, hys⟩ := mem_filter.1 hy
          split_ifs with hh
          · rw [← hys]
            exact pow_card_union_le hn hα0 hx hy hk hl hK
          · exact absurd (hys ▸ h2) hh
        refine (sum_le_sum hle).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hc := card_splitIdx_inter_eq_le (V := V) k ℓ s (x.1 ∪ x.2)
        rw [hSx, hnV] at hc
        have hc' : (#((splitIdx V k ℓ).filter
            (fun y => #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) = s)) : ℝ) ≤
            4 ^ m * 2 ^ m * (n : ℝ) ^ ((m : ℝ) - s) := by
          have := (Nat.cast_le (α := ℝ)).2 hc
          push_cast at this
          have hns : (n : ℝ) ^ ((m : ℝ) - s) = (n : ℝ) ^ (m - s) := by
            rw [← Nat.cast_sub hsm, Real.rpow_natCast]
          rw [hns]
          refine (show _ ≤ (4 : ℝ) ^ m * (2 * (n : ℝ)) ^ (m - s) from this).trans ?_
          rw [mul_pow, ← mul_assoc]
          have h2pow : (2 : ℝ) ^ (m - s) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
          gcongr
        calc (#((splitIdx V k ℓ).filter
                (fun y => #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) = s)) : ℝ) *
              (n : ℝ) ^ (-(2 * α * a) + θ * s)
            ≤ 4 ^ m * 2 ^ m * (n : ℝ) ^ ((m : ℝ) - s) * (n : ℝ) ^ (-(2 * α * a) + θ * s) :=
              mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hn0.le _)
          _ = 8 ^ m * (n : ℝ) ^ ((m : ℝ) - 2 * α * a - s * (1 - θ)) := by
              rw [mul_assoc, ← Real.rpow_add hn0, show (4 : ℝ) ^ m * 2 ^ m = 8 ^ m by
                rw [← mul_pow]; norm_num]
              ring_nf
          _ ≤ 8 ^ m * B := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 ?_)
                (by positivity)
              have : (2 : ℝ) ≤ s := by exact_mod_cast h2
              have : 0 ≤ 1 - θ := by simp only [θ]; linarith
              nlinarith
      · have h0 : ∀ y ∈ (splitIdx V k ℓ).filter
            (fun y => #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) = s),
            (if 2 ≤ #((x.1 ∪ x.2) ∩ (y.1 ∪ y.2)) then
              (pw α n : ℝ) ^ #(samePairs x.1 x.2 ∪ samePairs y.1 y.2) else 0) = 0 := by
          intro y hy
          simp [(mem_filter.1 hy).2, h2]
        rw [sum_congr rfl h0, sum_const_zero]
        exact mul_nonneg (by positivity) hB
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    linarith
  refine (sum_le_sum hone).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc := card_splitIdx_le (V := V) k ℓ
  rw [hnV] at hc
  calc (#(splitIdx V k ℓ) : ℝ) * (((m + 1) * 8 ^ m : ℝ) * B)
      ≤ (n : ℝ) ^ m * (((m + 1) * 8 ^ m : ℝ) * B) := by gcongr
    _ = _ := by
      simp only [B]
      rw [← Real.rpow_natCast, mul_left_comm, ← Real.rpow_add hn0]
      have hm : (m : ℝ) = k + ℓ := by simp [m]
      simp only [hm]
      ring_nf

theorem two_mul_choose_two_le {j K : ℕ} (hj : j ≤ K) : 2 * j.choose 2 ≤ j * (K - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sum_real_splitEvent {V : Type} [Fintype V] (p : I) (k ℓ : ℕ) :
    ∑ x ∈ splitIdx V k ℓ, (G(V, p)).real (splitEvent x) = ∫ G, splitCount k ℓ G ∂(G(V, p)) :=
  (PaperLib.ProbabilityTheory.integral_sum_indicator_one _ _ _
    (fun _ _ => measurableSet_graph _)).symm

theorem tendsto_natCast_rpow_neg {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop

/-- **Lower tail of the count of faces of a split.** Let `k, ℓ ≤ K` with `k + ℓ ≥ 1` and
`α (K − 1) < 2`. With high probability, `G(n, n^{-α})` has at least
`c n^{k+ℓ} n^{-α (C(k,2) + C(ℓ,2))}` faces of split `(k, ℓ)`, `c = 1/(4 · 4^{k+ℓ} k! ℓ!)`. -/
theorem splitCount_lower (hα0 : 0 < α) {k ℓ K : ℕ} (hk : k ≤ K) (hl : ℓ ≤ K) (hm : 1 ≤ k + ℓ)
    (hK : α * ((K : ℝ) - 1) < 2) :
    WHP (pw α) fun n G => 1 / (4 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) *
      (n : ℝ) ^ (k + ℓ) * (pw α n : ℝ) ^ (k.choose 2 + ℓ.choose 2) ≤ splitCount k ℓ G := by
  have hK1 : 1 ≤ K := by omega
  set m := k + ℓ with hmdef
  set a := k.choose 2 + ℓ.choose 2 with hadef
  set β := 1 - α * ((K : ℝ) - 1) / 2 with hβdef
  have hβ : 0 < β := by simp only [β]; linarith
  set c0 : ℝ := 1 / (2 * 4 ^ m * (k.factorial * ℓ.factorial)) with hc0def
  have hc0 : 0 < c0 := by positivity
  have h2a : (2 * a : ℝ) ≤ m * ((K : ℝ) - 1) := by
    have h1 := two_mul_choose_two_le hk
    have h2 := two_mul_choose_two_le hl
    have : ((2 * a : ℕ) : ℝ) ≤ ((m * (K - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * a ≤ m * (K - 1) by simp only [a, m]; rw [add_mul]; omega)
    push_cast [Nat.cast_sub hK1] at this
    exact this
  set γ1 := (m : ℝ) - α * a with hγ1def
  have hγ1 : 0 < γ1 := by
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    simp only [γ1]
    nlinarith
  set C2 : ℝ := ((m + 1) * 8 ^ m : ℝ) with hC2def
  rw [whp_iff_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => 4 / c0 * (n : ℝ) ^ (-γ1) + 4 * C2 / c0 ^ 2 *
      (n : ℝ) ^ (-(2 * β))) atTop (nhds 0) := by
    simpa using ((tendsto_natCast_rpow_neg hγ1).const_mul (4 / c0)).add
      ((tendsto_natCast_rpow_neg (by positivity : 0 < 2 * β)).const_mul (4 * C2 / c0 ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (4 * m), eventually_ge_atTop 1,
    eventually_one_sub_pw_pow_ge hα0 (k * ℓ)] with n hn4 hn1 hq
  set μ := G(Fin n, pw α n)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  set p := pw α n
  set Q : ℝ := (n : ℝ) ^ γ1 with hQdef
  have hQ : 0 < Q := Real.rpow_pos_of_pos hn0 _
  have hQeq : (n : ℝ) ^ m * (p : ℝ) ^ a = Q := by
    rw [pw_pow hα0.le hn1, ← Real.rpow_natCast, ← Real.rpow_add hn0]
    congr 1
    rw [hγ1def]; ring
  set E := ∫ G, splitCount k ℓ G ∂μ with hEdef
  have hE : c0 * Q ≤ E := by
    rw [hEdef, integral_splitCount, ← hQeq]
    have hc := card_splitIdx_ge (V := Fin n) k ℓ (by rw [Fintype.card_fin]; exact hn4)
    rw [Fintype.card_fin] at hc
    have hpa : (0 : ℝ) ≤ (p : ℝ) ^ a := pow_nonneg (pw_nonneg α n) _
    calc c0 * ((n : ℝ) ^ m * (p : ℝ) ^ a)
        = ((n : ℝ) / 4) ^ m / (k.factorial * ℓ.factorial) * ((p : ℝ) ^ a * (1 / 2)) := by
          simp only [c0]; rw [div_pow]; field_simp
      _ ≤ #(splitIdx (Fin n) k ℓ) * ((p : ℝ) ^ a * (1 - p) ^ (k * ℓ)) := by
          gcongr
  have hEpos : 0 < E := lt_of_lt_of_le (mul_pos hc0 hQ) hE
  -- the overlap sum
  have hV2 := sum_overlap_le (V := Fin n) (Fintype.card_fin n) hn1 hα0 hk hl hK1 hK.le
  have hV2' : (n : ℝ) ^ (2 * ((k + ℓ : ℕ) : ℝ) - 2 * α * (k.choose 2 + ℓ.choose 2 : ℕ) -
      2 * (1 - α * ((K : ℝ) - 1) / 2)) = Q ^ 2 * (n : ℝ) ^ (-(2 * β)) := by
    rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    congr 1; simp only [γ1, β, m, a]; push_cast; ring
  rw [hV2'] at hV2
  have hvar := variance_splitCount_le (V := Fin n) (pw α n) k ℓ
  rw [sum_real_splitEvent] at hvar
  -- Chebyshev
  have hsub : {G : SimpleGraph (Fin n) | ¬ (1 / (4 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) *
      (n : ℝ) ^ (k + ℓ) * (p : ℝ) ^ (k.choose 2 + ℓ.choose 2) ≤ splitCount k ℓ G)} ⊆
      {G | E / 2 ≤ |splitCount k ℓ G - μ[splitCount k ℓ]|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, not_le] at hG ⊢
    have h1 : 1 / (4 * 4 ^ (k + ℓ) * (k.factorial * ℓ.factorial)) * (n : ℝ) ^ (k + ℓ) *
        (p : ℝ) ^ (k.choose 2 + ℓ.choose 2) = c0 * Q / 2 := by
      rw [← hQeq]; simp only [c0, m, a]; field_simp; ring
    rw [h1] at hG
    rw [abs_sub_comm, ← hEdef]
    exact le_trans (by linarith) (le_abs_self _)
  have hcheb := meas_ge_le_variance_div_sq (μ := μ) (memLp_splitCount (pw α n) k ℓ)
    (half_pos hEpos)
  have hcheb' : μ.real {G | E / 2 ≤ |splitCount k ℓ G - μ[splitCount k ℓ]|} ≤
      Var[splitCount k ℓ; μ] / (E / 2) ^ 2 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hcheb
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hcheb'.trans ?_)
  have hVar : Var[splitCount k ℓ; μ] ≤ E + C2 * (Q ^ 2 * (n : ℝ) ^ (-(2 * β))) :=
    hvar.trans (add_le_add le_rfl (hV2.trans_eq (by simp only [C2, m]; push_cast; ring)))
  have hnb : 0 ≤ (n : ℝ) ^ (-(2 * β)) := Real.rpow_nonneg hn0.le _
  have hC2 : 0 ≤ C2 := by positivity
  calc Var[splitCount k ℓ; μ] / (E / 2) ^ 2
      ≤ (E + C2 * (Q ^ 2 * (n : ℝ) ^ (-(2 * β)))) / (E / 2) ^ 2 := by gcongr
    _ = 4 / E + 4 * C2 * Q ^ 2 * (n : ℝ) ^ (-(2 * β)) / E ^ 2 := by field_simp; ring
    _ ≤ 4 / (c0 * Q) + 4 * C2 * Q ^ 2 * (n : ℝ) ^ (-(2 * β)) / (c0 * Q) ^ 2 := by
        gcongr
    _ = 4 / c0 * (n : ℝ) ^ (-γ1) + 4 * C2 / c0 ^ 2 * (n : ℝ) ^ (-(2 * β)) := by
        rw [Real.rpow_neg hn0.le γ1, ← hQdef]
        field_simp

/-! ### Upper tails and the comparison of face numbers -/

/-- The number of faces of `Z̃(G)` with `m` vertices (the `(m − 1)`-dimensional faces). -/
def faceCount {V : Type} [Fintype V] (m : ℕ) (G : SimpleGraph V) : ℝ :=
  ∑ k ∈ range (m + 1), splitCount k (m - k) G

theorem faceCount_nonneg {V : Type} [Fintype V] (m : ℕ) (G : SimpleGraph V) :
    0 ≤ faceCount m G :=
  sum_nonneg fun _ _ => splitCount_nonneg _ _ _

theorem splitCount_le_faceCount {V : Type} [Fintype V] {k m : ℕ} (hk : k ≤ m)
    (G : SimpleGraph V) : splitCount k (m - k) G ≤ faceCount m G :=
  single_le_sum (f := fun k => splitCount k (m - k) G) (fun _ _ => splitCount_nonneg _ _ _)
    (mem_range.2 (Nat.lt_succ_of_le hk))

/-- The number of same-sign pairs of a balanced split of `m` vertices, `C(⌈m/2⌉, 2) + C(⌊m/2⌋, 2)`:
the least number of edges a face with `m` vertices requires. -/
def bal (m : ℕ) : ℕ := ((m + 1) / 2).choose 2 + (m / 2).choose 2

theorem two_mul_choose_two_add (j : ℕ) : 2 * j.choose 2 + j = j * j := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd]
  rcases j with _ | j
  · rfl
  · simp only [Nat.add_sub_cancel]; ring

theorem bal_le {k m : ℕ} (hk : k ≤ m) : bal m ≤ k.choose 2 + (m - k).choose 2 := by
  have h1 := two_mul_choose_two_add k
  have h2 := two_mul_choose_two_add (m - k)
  have h3 := two_mul_choose_two_add ((m + 1) / 2)
  have h4 := two_mul_choose_two_add (m / 2)
  have hq : (m + 1) / 2 + m / 2 = m := by omega
  have hq' : (m + 1) / 2 ≤ m / 2 + 1 := by omega
  have hq'' : m / 2 ≤ (m + 1) / 2 := by omega
  suffices h : (m + 1) / 2 * ((m + 1) / 2) + m / 2 * (m / 2) ≤ k * k + (m - k) * (m - k) by
    unfold bal; omega
  zify [hk] at h1 h2 h3 h4 hq hq' hq'' ⊢
  have key : 0 ≤ ((k : ℤ) - (m / 2 : ℕ)) * ((k : ℤ) - ((m + 1) / 2 : ℕ)) := by
    rcases le_or_gt (k : ℤ) ((m / 2 : ℕ) : ℤ) with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by push_cast at h ⊢; omega)
    · exact mul_nonneg (by linarith) (by push_cast at h ⊢; omega)
  push_cast at key hq ⊢
  nlinarith

theorem bal_succ (i : ℕ) : bal (i + 1) = bal i + i / 2 := by
  unfold bal
  rcases Nat.even_or_odd' i with ⟨r, rfl | rfl⟩
  · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega,
      show 2 * r / 2 = r by omega]
    linarith [two_mul_choose_two_add r, two_mul_choose_two_add (r + 1)]
  · rw [show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
      show (2 * r + 1) / 2 = r by omega]
    linarith [two_mul_choose_two_add r, two_mul_choose_two_add (r + 1)]

theorem integrable_faceCount {V : Type} [Fintype V] (p : I) (m : ℕ) :
    Integrable (faceCount m) (G(V, p)) :=
  integrable_finsetSum _ fun _ _ => (memLp_splitCount p _ _).integrable one_le_two

/-- The expected number of faces with `m` vertices is at most `(m + 1) n^m p^{bal m}`. -/
theorem integral_faceCount_le {V : Type} [Fintype V] (p : I) (m : ℕ) :
    ∫ G, faceCount m G ∂(G(V, p)) ≤
      (m + 1) * (Fintype.card V : ℝ) ^ m * (p : ℝ) ^ bal m := by
  rw [show (fun G => faceCount m G) = fun G => ∑ k ∈ range (m + 1), splitCount k (m - k) G from rfl,
    integral_finsetSum _ fun _ _ => (memLp_splitCount p _ _).integrable one_le_two]
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  calc ∑ k ∈ range (m + 1), ∫ G, splitCount k (m - k) G ∂(G(V, p))
      ≤ ∑ _k ∈ range (m + 1), (Fintype.card V : ℝ) ^ m * (p : ℝ) ^ bal m := by
        refine sum_le_sum fun k hk => ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hk)
        rw [integral_splitCount]
        have hc := card_splitIdx_le (V := V) k (m - k)
        rw [Nat.add_sub_cancel' hkm] at hc
        have h1 : (p : ℝ) ^ (k.choose 2 + (m - k).choose 2) ≤ (p : ℝ) ^ bal m :=
          pow_le_pow_of_le_one hp0 hp1 (bal_le hkm)
        have h2 : (1 - (p : ℝ)) ^ (k * (m - k)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        calc (#(splitIdx V k (m - k)) : ℝ) *
              ((p : ℝ) ^ (k.choose 2 + (m - k).choose 2) * (1 - p) ^ (k * (m - k)))
            ≤ (Fintype.card V : ℝ) ^ m * ((p : ℝ) ^ bal m * 1) := by
              gcongr
          _ = _ := by ring
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem whp_of_eventually {Q : ℕ → Prop} (h : ∀ᶠ n in atTop, Q n) :
    WHP (pw α) fun n (_ : SimpleGraph (Fin n)) => Q n := by
  unfold WHP
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with n hn
  simp [hn]

/-- **Upper tail of the face numbers** (Markov's inequality): for every `δ > 0`, with high
probability `G(n, n^{-α})` has at most `n^δ (m + 1) n^m n^{-α bal m}` faces with `m` vertices. -/
theorem faceCount_upper (hα0 : 0 < α) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    WHP (pw α) fun n G => faceCount m G ≤
      (n : ℝ) ^ δ * ((m + 1) * (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m) := by
  rw [whp_iff_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_natCast_rpow_neg hδ) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < pw α n := by rw [pw_coe hα0.le hn1]; exact Real.rpow_pos_of_pos hn0 _
  set T := (n : ℝ) ^ δ * ((m + 1) * (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m)
  have hT : 0 < T := by positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := G(Fin n, pw α n))
    (Eventually.of_forall fun G => faceCount_nonneg m G) (integrable_faceCount _ m) T
  have hE := integral_faceCount_le (V := Fin n) (pw α n) m
  rw [Fintype.card_fin] at hE
  calc (G(Fin n, pw α n)).real {G | ¬ faceCount m G ≤ T}
      ≤ (G(Fin n, pw α n)).real {G | T ≤ faceCount m G} :=
        measureReal_mono (fun G hG => le_of_lt (not_le.1 hG)) (measure_ne_top _ _)
    _ ≤ ((m + 1) * (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m) / T := by
        rw [le_div_iff₀ hT, mul_comm]; exact hmk.trans hE
    _ = (n : ℝ) ^ (-δ) := by
        rw [Real.rpow_neg hn0.le]; simp only [T]; field_simp

/-- **Comparison of two counts.** If `Y ≥ c n^M p^A` with high probability, `X` satisfies the
Markov bounds `X ≤ n^δ C n^{M'} p^{A'}` for every `δ > 0`, and
`γ + (M' − α A') < M − α A`, then `n^γ X ≤ Y` with high probability. -/
theorem whp_rpow_mul_le (hα0 : 0 < α) {M A M' A' : ℕ} {c C γ : ℝ} (hc : 0 < c)
    (hgap : γ + ((M' : ℝ) - α * A') < (M : ℝ) - α * A)
    {X Y : ∀ n, SimpleGraph (Fin n) → ℝ}
    (hlow : WHP (pw α) fun n G => c * (n : ℝ) ^ M * (pw α n : ℝ) ^ A ≤ Y n G)
    (hup : ∀ δ : ℝ, 0 < δ → WHP (pw α) fun n G =>
      X n G ≤ (n : ℝ) ^ δ * (C * (n : ℝ) ^ M' * (pw α n : ℝ) ^ A')) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * X n G ≤ Y n G := by
  set g := (M : ℝ) - α * A - (γ + ((M' : ℝ) - α * A'))
  have hg : 0 < g := by simp only [g]; linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (g / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hg)).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ C / c ≤ (n : ℝ) ^ (g / 2) :=
    (eventually_ge_atTop 1).and (ht.eventually_ge_atTop (C / c))
  refine ((hlow.and (hup (g / 2) (half_pos hg))).and (whp_of_eventually hev)).mono ?_
  rintro n G ⟨⟨hY, hX⟩, hn1, hCc⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hγ0 : 0 ≤ (n : ℝ) ^ γ := Real.rpow_nonneg hn0.le _
  refine le_trans ?_ hY
  calc (n : ℝ) ^ γ * X n G
      ≤ (n : ℝ) ^ γ * ((n : ℝ) ^ (g / 2) * (C * (n : ℝ) ^ M' * (pw α n : ℝ) ^ A')) :=
        mul_le_mul_of_nonneg_left hX hγ0
    _ = C * (n : ℝ) ^ (γ + g / 2 + ((M' : ℝ) - α * A')) := by
        rw [pw_pow hα0.le hn1, ← Real.rpow_natCast, Real.rpow_add hn0, Real.rpow_add hn0,
          Real.rpow_sub hn0, Real.rpow_neg hn0.le]
        ring_nf
    _ ≤ c * (n : ℝ) ^ (g / 2) * (n : ℝ) ^ (γ + g / 2 + ((M' : ℝ) - α * A')) := by
        gcongr
        rw [div_le_iff₀ hc] at hCc; linarith
    _ = c * (n : ℝ) ^ M * (pw α n : ℝ) ^ A := by
        rw [mul_assoc, ← Real.rpow_add hn0, pw_pow hα0.le hn1, ← Real.rpow_natCast, mul_assoc,
          ← Real.rpow_add hn0]
        congr 2
        simp only [g]; ring

/-! ### Theorem 28 -/

/-- With high probability, `G(n, n^{-α})` has at least `c n^m n^{-α bal m}` faces with `m`
vertices, if `⌈m/2⌉ ≤ K` and `α (K − 1) < 2`. -/
theorem faceCount_lower (hα0 : 0 < α) {m K : ℕ} (hm : 1 ≤ m) (hmK : (m + 1) / 2 ≤ K)
    (hK : α * ((K : ℝ) - 1) < 2) :
    WHP (pw α) fun n G => 1 / (4 * 4 ^ m * (((m + 1) / 2).factorial * (m / 2).factorial)) *
      (n : ℝ) ^ m * (pw α n : ℝ) ^ bal m ≤ faceCount m G := by
  have hkl : (m + 1) / 2 + m / 2 = m := by omega
  have h := splitCount_lower hα0 (k := (m + 1) / 2) (ℓ := m / 2) hmK (by omega) (by omega) hK
  rw [hkl] at h
  refine h.mono fun n G hG => hG.trans ?_
  have := splitCount_le_faceCount (k := (m + 1) / 2) (m := m) (by omega) G
  rwa [show m - (m + 1) / 2 = m / 2 by omega] at this

/-- **Theorem 28, first part** (with high probability). If `α d < 1` and `i ≤ 2d + 1`, then for
every `γ < 1 − α ⌊i/2⌋`, with high probability `n^γ f_{i−1}(Z̃) ≤ f_i(Z̃)` for
`Z̃ = Z̃(G)`, `G ∼ G(n, n^{-α})`; here `f_{i−1} = faceCount i` and `f_i = faceCount (i + 1)`.
In particular `f_i ≫ f_{i−1}`. -/
theorem theorem_28_lower {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) {i : ℕ} (hi : i ≤ 2 * d + 1)
    {γ : ℝ} (hγ : γ < 1 - α * (i / 2 : ℕ)) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount i G ≤ faceCount (i + 1) G := by
  have hlow := faceCount_lower hα0 (m := i + 1) (K := d + 1) (by omega) (by omega)
    (by push_cast; linarith)
  refine whp_rpow_mul_le hα0 (M' := i) (A' := bal i) (C := (i : ℝ) + 1) (by positivity) ?_ hlow
    fun δ hδ => faceCount_upper hα0 i hδ
  rw [bal_succ]
  push_cast
  linarith

/-- **Theorem 28, second part** (with high probability). If `i ≥ 1` and
`α (⌈i/2⌉ − 1) < 2`, then for every `γ < α ⌊i/2⌋ − 1`, with high probability
`n^γ f_i(Z̃) ≤ f_{i−1}(Z̃)`. For `1/(d + 1) < α` and `i ≥ 2d + 2` the bound `α ⌊i/2⌋ − 1` is
positive, so `f_i ≪ f_{i−1}`. -/
theorem theorem_28_upper (hα0 : 0 < α) {i : ℕ} (hi : 1 ≤ i)
    (hK : α * ((((i + 1) / 2 : ℕ) : ℝ) - 1) < 2) {γ : ℝ} (hγ : γ < α * (i / 2 : ℕ) - 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (i + 1) G ≤ faceCount i G := by
  have hlow := faceCount_lower hα0 (m := i) (K := (i + 1) / 2) hi le_rfl hK
  refine whp_rpow_mul_le hα0 (M' := i + 1) (A' := bal (i + 1)) (C := ((i + 1 : ℕ) : ℝ) + 1)
    (by positivity) ?_ hlow fun δ hδ => faceCount_upper hα0 (i + 1) hδ
  rw [bal_succ]
  push_cast
  linarith

/-- **Theorem 28, second part, at `i = 2d + 2`**: for `1/(d + 1) < α < 1/d` and
`γ < α (d + 1) − 1`, with high probability `n^γ f_{2d+2}(Z̃) ≤ f_{2d+1}(Z̃)`. -/
theorem theorem_28_upper_two_d_two {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1) {γ : ℝ}
    (hγ : γ < α * (d + 1) - 1) :
    WHP (pw α) fun n G => (n : ℝ) ^ γ * faceCount (2 * d + 3) G ≤ faceCount (2 * d + 2) G := by
  have h := theorem_28_upper hα0 (i := 2 * d + 2) (by omega)
    (by rw [show (2 * d + 2 + 1) / 2 = d + 1 by omega]; push_cast; linarith)
    (γ := γ) (by rw [show (2 * d + 2) / 2 = d + 1 by omega]; push_cast; linarith)
  simpa using h

/-- For `1/(d + 1) < α < 1/d`, with high probability `f_{2d}(Z̃) + f_{2d+2}(Z̃) < f_{2d+1}(Z̃)`:
the face-number inequality behind Theorem 9 (4). -/
theorem faceCount_middle_dominates {d : ℕ} (hα0 : 0 < α) (hα : α * d < 1)
    (hα1 : 1 < α * (d + 1)) :
    WHP (pw α) fun _ G =>
      faceCount (2 * d + 1) G + faceCount (2 * d + 3) G < faceCount (2 * d + 2) G := by
  set γ := min (1 - α * d) (α * (d + 1) - 1) / 2 with hγdef
  have hγ : 0 < γ := by simp only [γ]; exact half_pos (lt_min (by linarith) (by linarith))
  have h1 := theorem_28_lower (d := d) hα0 hα (i := 2 * d + 1) le_rfl (γ := γ)
    (by rw [show (2 * d + 1) / 2 = d by omega]
        have := min_le_left (1 - α * d) (α * (d + 1) - 1); simp only [γ]; linarith)
  have h2 := theorem_28_upper_two_d_two (d := d) hα0 hα (γ := γ)
    (by have := min_le_right (1 - α * d) (α * (d + 1) - 1); simp only [γ]; linarith)
  have h3 := faceCount_lower hα0 (m := 2 * d + 2) (K := d + 1) (by omega) (by omega)
    (by push_cast; linarith)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 3 ≤ (n : ℝ) ^ γ :=
    (eventually_ge_atTop 1).and (ht.eventually_ge_atTop 3)
  refine (((h1.and h2).and h3).and (whp_of_eventually hev)).mono ?_
  rintro n G ⟨⟨⟨hA, hB⟩, hC⟩, hn1, h3n⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp : (0 : ℝ) < pw α n := by rw [pw_coe hα0.le hn1]; exact Real.rpow_pos_of_pos hn0 _
  have hpos : 0 < faceCount (2 * d + 2) G := lt_of_lt_of_le (by positivity) hC
  have e1 := faceCount_nonneg (2 * d + 1) G
  have e3 := faceCount_nonneg (2 * d + 3) G
  rw [show 2 * d + 1 + 1 = 2 * d + 2 by ring] at hA
  nlinarith

end RandomInvolution
