module

public import FanCovering.Main

@[expose] public section

/-!
# Odd maps without common zeros, and the case `m = d + 1`: Corollaries 3.7, 3.9, Remark 3.10

* `AntipodalCover.ofOdd`: the covering by the sets `{fᵢ = max_j |f_j|}` of odd maps without a
  common zero; `card_le_of_sum_eq_zero` bounds how many of these sets meet when the `fᵢ` over a
  block sum to zero.
* Corollary 3.7 of arXiv:2509.07247 from Theorem 1.2.
* Corollary 3.9 and Remark 3.10 (`m = d + 1`: every sign pattern occurs).
-/

noncomputable section

open Set Finset TopComb TopComb.Examples

namespace FanCovering

variable {n M : ℕ}

theorem forall_abs_le_iff_eq_iSup (g : Fin (M + 1) → ℝ) (i : Fin (M + 1)) :
    (∀ j, |g j| ≤ g i) ↔ g i = ⨆ j, |g j| := by
  refine ⟨fun h => le_antisymm ((le_abs_self _).trans
    (le_ciSup (Finite.bddAbove_range (fun j => |g j|)) i)) (ciSup_le h), fun h j => ?_⟩
  rw [h]
  exact le_ciSup (Finite.bddAbove_range (fun j => |g j|)) j

/-- The covering `Aᵢ = {y | fᵢ(y) = max_j |f_j(y)|}` of `Sⁿ` defined by odd continuous maps
`f₀, …, f_M : Sⁿ → ℝ` without a common zero. -/
def AntipodalCover.ofOdd (f : Fin (M + 1) → C(Sphere n, ℝ)) (hodd : ∀ i y, f i (-y) = -f i y)
    (hnz : ∀ y, ∃ i, f i y ≠ 0) : AntipodalCover n M where
  A i := {y | ∀ j, |f j y| ≤ f i y}
  closed i := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (f j).continuous.abs (f i).continuous
  disj i y hy hy' := by
    obtain ⟨k, hk⟩ := hnz y
    have h₁ := hy k
    have h₂ := hy' k
    have h₃ := hy i
    have h₄ := hy' i
    simp only [hodd, abs_neg] at h₂ h₄
    exact hk (abs_eq_zero.1 (le_antisymm (by linarith [le_abs_self (f i y), neg_abs_le (f i y)])
      (abs_nonneg _)))
  cover y := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => |f j y|) univ_nonempty
    refine ⟨j, ?_⟩
    rcases le_or_gt 0 (f j y) with h | h
    · exact Or.inl fun k => (hj k (mem_univ k)).trans (abs_of_nonneg h).le
    · refine Or.inr fun k => ?_
      simp only [hodd, abs_neg]
      exact (hj k (mem_univ k)).trans (abs_of_neg h).le

theorem AntipodalCover.mem_ofOdd {f : Fin (M + 1) → C(Sphere n, ℝ)} {hodd hnz} {i : Fin (M + 1)}
    {y : Sphere n} : y ∈ (AntipodalCover.ofOdd f hodd hnz).A i ↔ ∀ j, |f j y| ≤ f i y :=
  Iff.rfl

/-- If the `fᵢ`, `i ∈ I`, sum to zero, then at most half of the sets `{fᵢ = max_j |f_j|}`,
`i ∈ I`, contain a common point: `y ∈ Aᵢ` for all `i ∈ J ⊆ I` forces `2 #J ≤ #I`. -/
theorem card_le_of_sum_eq_zero {f : Fin (M + 1) → C(Sphere n, ℝ)} {hodd hnz}
    {I J : Finset (Fin (M + 1))} (hJI : J ⊆ I) {y : Sphere n} (hsum : ∑ i ∈ I, f i y = 0)
    (hy : ∀ i ∈ J, y ∈ (AntipodalCover.ofOdd f hodd hnz).A i) : 2 * #J ≤ #I := by
  rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  set m := f i₀ y
  have hm : ∀ i ∈ J, f i y = m := fun i hi =>
    le_antisymm ((le_abs_self _).trans (hy i₀ hi₀ i)) ((le_abs_self _).trans (hy i hi i₀))
  have hpos : 0 < m := by
    obtain ⟨k, hk⟩ := hnz y
    exact lt_of_lt_of_le (abs_pos.2 hk) (hy i₀ hi₀ k)
  have hlow : ∀ k, -m ≤ f k y := fun k => by
    linarith [neg_abs_le (f k y), hy i₀ hi₀ k]
  have hsplit : ∑ i ∈ I, f i y = ∑ i ∈ J, f i y + ∑ i ∈ I \ J, f i y :=
    (add_comm (∑ i ∈ J, f i y) _).symm ▸ (Finset.sum_sdiff hJI).symm
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul] at hsplit
  have hrest : -(#(I \ J) : ℝ) * m ≤ ∑ i ∈ I \ J, f i y := by
    have := Finset.card_nsmul_le_sum (I \ J) (fun i => f i y) (-m) fun i _ => hlow i
    rw [nsmul_eq_mul] at this
    linarith
  have hcard : (#(I \ J) : ℝ) = #I - #J := by
    rw [Finset.card_sdiff_of_subset hJI, Nat.cast_sub (Finset.card_le_card hJI)]
  rw [hcard] at hrest
  have : ((2 * #J : ℕ) : ℝ) ≤ #I := by
    push_cast
    nlinarith
  exact_mod_cast this

/-- **Corollary 3.7.** Let `f₀, …, f_M : S^{e+1} → ℝ` be odd continuous maps without a common
zero and `x₀, …, x_M ∈ ℝᵉ`. Then there are disjoint `S`, `T` with
`conv{xᵢ | i ∈ S} ∩ conv{xᵢ | i ∈ T} ≠ ∅` and a point `y` with `fᵢ(y) = max_j |f_j(y)|` for
`i ∈ S` and `fᵢ(y) = −max_j |f_j(y)|` for `i ∈ T`. Corollary 3.7 of arXiv:2509.07247. -/
theorem corollary_3_7 {e : ℕ} (x : Fin (M + 1) → Fin e → ℝ)
    (f : Fin (M + 1) → C(Sphere (e + 1), ℝ)) (hodd : ∀ i y, f i (-y) = -f i y)
    (hnz : ∀ y, ∃ i, f i y ≠ 0) :
    ∃ S T : Finset (Fin (M + 1)), Disjoint S T ∧
      (convexHull ℝ (x '' S) ∩ convexHull ℝ (x '' T)).Nonempty ∧
      ∃ y, (∀ i ∈ S, f i y = ⨆ j, |f j y|) ∧ ∀ i ∈ T, f i y = -⨆ j, |f j y| := by
  obtain ⟨S, T, hST, hmeet, y, hS, hT⟩ := theorem_1_2 (AntipodalCover.ofOdd f hodd hnz) x
  refine ⟨S, T, hST, hmeet, y, fun i hi => (forall_abs_le_iff_eq_iSup _ i).1 (hS i hi),
    fun i hi => ?_⟩
  have h := (forall_abs_le_iff_eq_iSup (fun j => f j (-y)) i).1 (hT i hi)
  simp only [hodd, abs_neg] at h
  linarith

/-! ### The case `m = d + 1` -/

/-- Exchanging `Aᵢ` and `−Aᵢ` for `i ∈ F`. -/
def AntipodalCover.flip (C : AntipodalCover n M) (F : Finset (Fin (M + 1))) :
    AntipodalCover n M where
  A i := if i ∈ F then {y | -y ∈ C.A i} else C.A i
  closed i := by
    split_ifs
    · exact (C.closed i).preimage continuous_neg
    · exact C.closed i
  disj i y hy hy' := by
    split_ifs at hy hy' with h
    · exact C.disj i _ hy (by simpa using hy')
    · exact C.disj i y hy hy'
  cover y := by
    obtain ⟨i, hi⟩ := C.cover y
    refine ⟨i, ?_⟩
    by_cases h : i ∈ F
    · simp only [h, ite_true, mem_ofPred_eq, neg_neg]
      exact hi.symm
    · simpa [h] using hi

/-- **Corollary 3.9.** If `A₀, …, A_d ⊆ Sᵈ` are closed with `Aᵢ ∩ −Aᵢ = ∅` and the `±Aᵢ` cover
`Sᵈ`, then `⋂ Aᵢ ≠ ∅`. Corollary 3.9 of arXiv:2509.07247. -/
theorem corollary_3_9 {d : ℕ} (C : AntipodalCover d d) : ∃ y, ∀ i, y ∈ C.A i := by
  -- The odd linear map `z ↦ (zⱼ − z_d)ⱼ` vanishes exactly on the line of `(1, …, 1)`.
  let f : (Fin (d + 1) → ℝ) → Fin d → ℝ := fun z j => z (Fin.castSucc j) - z (Fin.last _)
  have hf : Continuous f := continuous_pi fun j => (continuous_apply _).sub (continuous_apply _)
  have hconst : ∀ z, f z = 0 → ∀ i, z i = z (Fin.last _) := fun z hz i => by
    refine Fin.lastCases rfl (fun j => ?_) i
    exact sub_eq_zero.1 (congrFun hz j)
  obtain ⟨S, T, hP, y, hS, hT⟩ := exists_pattern_of_odd C.A C.closed C.disj C.cover f
    hf.continuousOn (fun z _ => by funext j; simp only [f, Pi.neg_apply]; ring)
    (fun S T => S = Finset.univ ∨ T = Finset.univ) (fun z hz h0 => by
      have hc := hconst z h0
      have hl : z (Fin.last _) ≠ 0 := fun h => hz (funext fun i => by rw [hc i, h]; rfl)
      rcases hl.lt_or_gt with hl | hl
      · right; ext i; simp [hc i, hl]
      · left; ext i; simp [hc i, hl])
  rcases hP with rfl | rfl
  · exact ⟨y, fun i => hS i (mem_univ i)⟩
  · exact ⟨-y, fun i => hT i (mem_univ i)⟩

/-- **Remark 3.10.** If `A₀, …, A_d ⊆ Sᵈ` are closed with `Aᵢ ∩ −Aᵢ = ∅` and the `±Aᵢ` cover
`Sᵈ`, then for every partition `S ⊔ T` of the indices (parts may be empty)
`⋂_{i ∈ S} Aᵢ ∩ ⋂_{i ∈ T} (−Aᵢ) ≠ ∅`. Remark 3.10 of arXiv:2509.07247. -/
theorem remark_3_10 {d : ℕ} (C : AntipodalCover d d) (S : Finset (Fin (d + 1))) :
    ∃ y, (∀ i ∈ S, y ∈ C.A i) ∧ ∀ i ∉ S, -y ∈ C.A i := by
  obtain ⟨y, hy⟩ := corollary_3_9 (C.flip Sᶜ)
  refine ⟨y, fun i hi => ?_, fun i hi => ?_⟩
  · have := hy i
    simpa [AntipodalCover.flip, hi] using this
  · have := hy i
    simpa [AntipodalCover.flip, hi] using this

end FanCovering
