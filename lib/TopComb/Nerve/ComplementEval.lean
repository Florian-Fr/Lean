module

public import TopComb.Nerve.ComplementDual

@[expose] public section

/-!
# The subdivision map is a section of `dual`

For a point `q` of the order complex `|Δ(S)|` (`chainCx S`) of a set `S` of nonempty faces on a
finite vertex type `U`, the point `eval q = Σ_σ q_σ · b(σ)` of the simplex on `U` (`b(σ)` the
barycenter of `σ`) is the image of `q` under the standard map `|sd T| → |T|`. Its support is the
largest face of the chain of `q` (`supp_eval`), and `dual S (eval q) = q` (`dual_eval`): the
faces of the chain of `q` are the upper level sets of `eval q`, with gaps `q_σ / |σ|`, and every
other face has gap `≤ 0`.

Used to show that the codimension-one spine of `Z_{d,k}` is a retract of `Z_{d,k}`
(arXiv:1502.02975, Section 6).
-/

noncomputable section

open Finset TopComb.AKS Classical

namespace TopComb.ComplementDual

/-- The weight of the barycenter of `τ` at the vertex `u`. -/
def bw {U : Type*} [DecidableEq U] (τ : Finset U) (u : U) : ℝ := if u ∈ τ then (τ.card : ℝ)⁻¹ else 0

theorem bw_nonneg {U : Type*} [DecidableEq U] (τ : Finset U) (u : U) : 0 ≤ bw τ u := by
  unfold bw
  split_ifs
  · positivity
  · exact le_rfl

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The point `Σ_σ q_σ · b(σ)` of the simplex on `U`. -/
def eval (q : Finset U → ℝ) : U → ℝ := fun u => ∑ τ, q τ * bw τ u

theorem continuous_eval : Continuous (eval (U := U)) :=
  continuous_pi fun _ => continuous_finsetSum _ fun τ _ => (continuous_apply τ).mul continuous_const

variable {S : Set (Finset U)} {q : Finset U → ℝ}

section Chain


theorem comparable_of_mem_supp (hq : q ∈ Realization (chainCx S))
    {σ τ : Finset U} (hσ : σ ∈ supp q) (hτ : τ ∈ supp q) :
    σ ⊆ τ ∨ τ ⊆ σ := by
  by_cases h : σ = τ
  · exact Or.inl h.le
  · exact hq.2.2.1.2 hσ hτ h

omit [DecidableEq U] in
theorem eq_zero_of_notMem_supp {τ : Finset U} (h : τ ∉ supp q) : q τ = 0 :=
  notMem_supp.1 h

theorem eval_nonneg (hq : q ∈ Realization (chainCx S)) (u : U) : 0 ≤ eval q u :=
  sum_nonneg fun τ _ => mul_nonneg (hq.1 τ) (bw_nonneg τ u)

/-- Termwise comparison: `eval q u ≤ eval q v` if every face of the chain containing `u` contains
`v`. -/
theorem eval_le_eval (hq : q ∈ Realization (chainCx S))
    {u v : U} (h : ∀ τ ∈ supp q, u ∈ τ → v ∈ τ) : eval q u ≤ eval q v := by
  refine sum_le_sum fun τ _ => ?_
  by_cases hτ : τ ∈ supp q
  · refine mul_le_mul_of_nonneg_left ?_ (hq.1 τ)
    unfold bw
    by_cases hu : u ∈ τ
    · simp [hu, h τ hτ hu]
    · simp only [hu, ↓reduceIte]
      exact bw_nonneg τ v
  · simp [eq_zero_of_notMem_supp hτ]

theorem eval_eq_zero {u : U} (h : ∀ τ ∈ supp q, u ∉ τ) : eval q u = 0 := by
  refine sum_eq_zero fun τ _ => ?_
  by_cases hτ : τ ∈ supp q
  · simp [bw, h τ hτ]
  · simp [eq_zero_of_notMem_supp hτ]

/-- The largest face of the chain. -/
theorem exists_top (hq : q ∈ Realization (chainCx S)) : ∃ μ ∈ supp q, ∀ τ ∈ supp q, τ ⊆ μ := by
  obtain ⟨μ, hμ, hmax⟩ := exists_max_image (supp q) card hq.2.2.1.1
  refine ⟨μ, hμ, fun τ hτ => ?_⟩
  rcases comparable_of_mem_supp hq hτ hμ with h | h
  · exact h
  · exact (eq_of_subset_of_card_le h (hmax τ hτ)).symm.le

/-- **The support of `eval q` is the largest face of the chain of `q`.** -/
theorem supp_eval (hq : q ∈ Realization (chainCx S)) : ∃ μ ∈ supp q, supp (eval q) = μ := by
  obtain ⟨μ, hμ, htop⟩ := exists_top hq
  refine ⟨μ, hμ, ?_⟩
  ext u
  rw [mem_supp]
  constructor
  · intro hu
    by_contra h
    exact hu (eval_eq_zero fun τ hτ hτu => h (htop τ hτ hτu))
  · intro hu
    refine (lt_of_lt_of_le ?_ (single_le_sum (fun τ _ => mul_nonneg (hq.1 τ) (bw_nonneg τ u))
      (mem_univ μ))).ne'
    have hq0 : 0 < q μ := lt_of_le_of_ne (hq.1 μ) (Ne.symm (mem_supp.1 hμ))
    have hc : (0 : ℝ) < μ.card := Nat.cast_pos.2 (card_pos.2 ⟨u, hu⟩)
    simp only [bw, hu, ↓reduceIte]
    positivity

theorem sum_eval (hSne : ∀ σ ∈ S, σ.Nonempty) (hq : q ∈ Realization (chainCx S))
    : ∑ u, eval q u = 1 := by
  unfold eval
  rw [sum_comm, ← hq.2.1]
  refine sum_congr rfl fun τ _ => ?_
  rw [← mul_sum]
  by_cases hτ : τ ∈ supp q
  · have hne := hSne τ (hq.2.2.2 τ hτ)
    have hc : (τ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hne)
    have : ∑ u, bw τ u = 1 := by
      simp only [bw]
      rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]
    rw [this, mul_one]
  · simp [eq_zero_of_notMem_supp hτ]

/-- **`eval q` is a point of the simplex on `U` with support in `S`.** -/
theorem eval_mem_realization (hSne : ∀ σ ∈ S, σ.Nonempty) (hq : q ∈ Realization (chainCx S))
    : eval q ∈ Realization S := by
  obtain ⟨μ, hμ, he⟩ := supp_eval hq
  exact ⟨eval_nonneg hq, sum_eval hSne hq, by rw [he]; exact hq.2.2.2 μ hμ⟩

/-- A face `σ` of the chain has a vertex lying only in the faces of the chain containing `σ`. -/
theorem exists_mem_forall_subset (hq : q ∈ Realization (chainCx S))
    {σ : Finset U} (hσ : σ ∈ supp q) (hne : σ.Nonempty) :
    ∃ c ∈ σ, ∀ τ ∈ supp q, c ∈ τ → σ ⊆ τ := by
  by_cases hT : ((supp q).filter (· ⊂ σ)).Nonempty
  · obtain ⟨μ, hμ, hmax⟩ := exists_max_image _ card hT
    have hμσ := (mem_filter.1 hμ).2
    obtain ⟨c, hcσ, hcμ⟩ := exists_of_ssubset hμσ
    refine ⟨c, hcσ, fun τ hτ hcτ => ?_⟩
    rcases comparable_of_mem_supp hq hσ hτ with h | h
    · exact h
    · by_cases he : τ = σ
      · exact he.ge
      · have hτT : τ ∈ (supp q).filter (· ⊂ σ) := mem_filter.2 ⟨hτ, ssubset_of_subset_of_ne h he⟩
        rcases comparable_of_mem_supp hq hτ (mem_filter.1 hμ).1 with h' | h'
        · exact absurd (h' hcτ) hcμ
        · have := eq_of_subset_of_card_le h' (hmax τ hτT)
          exact absurd (this ▸ hcτ) hcμ
  · obtain ⟨c, hc⟩ := hne
    refine ⟨c, hc, fun τ hτ _ => ?_⟩
    rcases comparable_of_mem_supp hq hσ hτ with h | h
    · exact h
    · by_contra hne'
      exact hT ⟨τ, mem_filter.2 ⟨hτ, ssubset_of_subset_of_ne h fun he => hne' he.ge⟩⟩

/-- A face `σ` of the chain below a larger face of the chain has an outside vertex lying in every
larger face of the chain. -/
theorem exists_notMem_forall_mem (hq : q ∈ Realization (chainCx S)) {σ : Finset U}
    (hT : ((supp q).filter (σ ⊂ ·)).Nonempty) :
    ∃ c ∉ σ, ∀ τ ∈ supp q, σ ⊂ τ → c ∈ τ := by
  obtain ⟨ν, hν, hmin⟩ := exists_min_image _ card hT
  obtain ⟨c, hcν, hcσ⟩ := exists_of_ssubset (mem_filter.1 hν).2
  refine ⟨c, hcσ, fun τ hτ hστ => ?_⟩
  rcases comparable_of_mem_supp hq (mem_filter.1 hν).1 hτ with h | h
  · exact h hcν
  · have := eq_of_subset_of_card_le h (hmin τ (mem_filter.2 ⟨hτ, hστ⟩))
    exact this ▸ hcν

/-- A face outside the chain has a vertex lying in no face of the chain inside it. -/
theorem exists_mem_forall_not_subset (hq : q ∈ Realization (chainCx S))
    {σ : Finset U} (hσ : σ ∉ supp q) (hne : σ.Nonempty) :
    ∃ c ∈ σ, ∀ τ ∈ supp q, c ∈ τ → ¬ τ ⊆ σ := by
  by_contra h
  push Not at h
  have hD : ((supp q).filter (· ⊆ σ)).Nonempty := by
    obtain ⟨c, hc⟩ := hne
    obtain ⟨τ, hτ, -, hτσ⟩ := h c hc
    exact ⟨τ, mem_filter.2 ⟨hτ, hτσ⟩⟩
  obtain ⟨μ, hμ, hmax⟩ := exists_max_image _ card hD
  have hμσ := (mem_filter.1 hμ).2
  have hσμ : σ ⊆ μ := by
    intro c hc
    obtain ⟨τ, hτ, hcτ, hτσ⟩ := h c hc
    rcases comparable_of_mem_supp hq hτ (mem_filter.1 hμ).1 with h' | h'
    · exact h' hcτ
    · have := eq_of_subset_of_card_le h' (hmax τ (mem_filter.2 ⟨hτ, hτσ⟩))
      exact this ▸ hcτ
  exact hσ (le_antisymm hμσ hσμ ▸ (mem_filter.1 hμ).1)

/-- The value `Σ_{τ ⊇ σ} q_τ / |τ|`. -/
def upSum (q : Finset U → ℝ) (σ : Finset U) : ℝ :=
  ∑ τ, q τ * if σ ⊆ τ then (τ.card : ℝ)⁻¹ else 0

/-- The value `Σ_{τ ⊋ σ} q_τ / |τ|`. -/
def upSum' (q : Finset U → ℝ) (σ : Finset U) : ℝ :=
  ∑ τ, q τ * if σ ⊂ τ then (τ.card : ℝ)⁻¹ else 0

theorem upSum_sub_upSum' (σ : Finset U) : upSum q σ - upSum' q σ = q σ * (σ.card : ℝ)⁻¹ := by
  unfold upSum upSum'
  rw [← sum_sub_distrib, sum_eq_single σ]
  · simp
  · intro τ _ hτ
    by_cases h : σ ⊆ τ
    · have : σ ⊂ τ := ssubset_of_subset_of_ne h (Ne.symm hτ)
      simp [h, this]
    · have : ¬ σ ⊂ τ := fun h' => h h'.subset
      simp [h, this]
  · simp

/-- **The gap of a face of the chain** is `q_σ / |σ|`. -/
theorem gap_eval_of_mem (hq : q ∈ Realization (chainCx S))
    {σ : Finset U} (hσ : σ ∈ supp q) (hne : σ.Nonempty) :
    gap σ (eval q) = q σ * (σ.card : ℝ)⁻¹ := by
  have hlow : ∀ c ∈ σ, upSum q σ ≤ eval q c := fun c hc => by
    refine sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left ?_ (hq.1 τ)
    unfold bw
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1 hc) h2
    · positivity
    · exact le_rfl
  have hup : ∀ c ∉ σ, eval q c ≤ upSum' q σ := fun c hc => by
    refine sum_le_sum fun τ _ => ?_
    by_cases hτ : τ ∈ supp q
    · refine mul_le_mul_of_nonneg_left ?_ (hq.1 τ)
      unfold bw
      by_cases hcτ : c ∈ τ
      · have hστ : σ ⊂ τ := by
          rcases comparable_of_mem_supp hq hσ hτ with h | h
          · exact ssubset_of_subset_of_ne h fun he => hc (he ▸ hcτ)
          · exact absurd (h hcτ) hc
        simp [hcτ, hστ]
      · simp only [hcτ, ↓reduceIte]
        split_ifs <;> positivity
    · simp [eq_zero_of_notMem_supp hτ]
  obtain ⟨c₀, hc₀, hc₀τ⟩ := exists_mem_forall_subset hq hσ hne
  have hmin : σ.inf' hne (eval q) = upSum q σ := by
    refine le_antisymm (le_trans (inf'_le _ hc₀) (le_of_eq ?_)) (le_inf' _ _ hlow)
    refine sum_congr rfl fun τ _ => ?_
    by_cases hτ : τ ∈ supp q
    · congr 1
      unfold bw
      by_cases hcτ : c₀ ∈ τ
      · simp [hcτ, hc₀τ τ hτ hcτ]
      · have : ¬ σ ⊆ τ := fun h => hcτ (h hc₀)
        simp [hcτ, this]
    · simp [eq_zero_of_notMem_supp hτ]
  have hmax : (if h : (univ.filter (· ∉ σ)).Nonempty then (univ.filter (· ∉ σ)).sup' h (eval q)
      else 0) = upSum' q σ := by
    by_cases hT : ((supp q).filter (σ ⊂ ·)).Nonempty
    · obtain ⟨c, hcσ, hcτ⟩ := exists_notMem_forall_mem hq hT
      have hc : c ∈ univ.filter (· ∉ σ) := mem_filter.2 ⟨mem_univ c, hcσ⟩
      have hne' : (univ.filter (· ∉ σ)).Nonempty := ⟨c, hc⟩
      simp only [hne', ↓reduceDIte]
      refine le_antisymm (sup'_le _ _ fun c' hc' => hup c' (mem_filter.1 hc').2)
        (le_trans ?_ (le_sup' _ hc))
      refine sum_le_sum fun τ _ => ?_
      by_cases hτ : τ ∈ supp q
      · refine mul_le_mul_of_nonneg_left ?_ (hq.1 τ)
        unfold bw
        by_cases hστ : σ ⊂ τ
        · simp [hστ, hcτ τ hτ hστ]
        · simp only [hστ, ↓reduceIte]
          exact bw_nonneg τ c
      · simp [eq_zero_of_notMem_supp hτ]
    · have h0 : upSum' q σ = 0 := by
        refine sum_eq_zero fun τ _ => ?_
        by_cases hτ : τ ∈ supp q
        · have : ¬ σ ⊂ τ := fun h => hT ⟨τ, mem_filter.2 ⟨hτ, h⟩⟩
          simp [this]
        · simp [eq_zero_of_notMem_supp hτ]
      rw [h0]
      split_ifs with hne'
      · refine le_antisymm (sup'_le _ _ fun c' hc' => h0 ▸ hup c' (mem_filter.1 hc').2) ?_
        obtain ⟨c', hc'⟩ := hne'
        exact le_trans (eval_nonneg hq c') (le_sup' _ hc')
      · rfl
  unfold gap
  simp only [hne, ↓reduceDIte]
  rw [hmin, hmax, upSum_sub_upSum']

/-- **A face outside the chain has gap `≤ 0`.** -/
theorem gap_eval_nonpos (hq : q ∈ Realization (chainCx S))
    {σ : Finset U} (hσ : σ ∉ supp q) : gap σ (eval q) ≤ 0 := by
  unfold gap
  by_cases hne : σ.Nonempty
  · obtain ⟨c, hcσ, hc⟩ := exists_mem_forall_not_subset hq hσ hne
    simp only [hne, ↓reduceDIte]
    refine sub_nonpos.2 (le_trans (inf'_le _ hcσ) ?_)
    split_ifs with hne'
    · by_cases hT : ((supp q).filter (¬ · ⊆ σ)).Nonempty
      · obtain ⟨ρ, hρ, hmin⟩ := exists_min_image _ card hT
        obtain ⟨c', hc'ρ, hc'σ⟩ := not_subset.1 (mem_filter.1 hρ).2
        refine le_trans ?_ (le_sup' _ (mem_filter.2 ⟨mem_univ c', hc'σ⟩))
        refine eval_le_eval hq fun τ hτ hcτ => ?_
        rcases comparable_of_mem_supp hq (mem_filter.1 hρ).1 hτ with h | h
        · exact h hc'ρ
        · have := eq_of_subset_of_card_le h (hmin τ (mem_filter.2 ⟨hτ, hc τ hτ hcτ⟩))
          exact this ▸ hc'ρ
      · rw [eval_eq_zero fun τ hτ hcτ => hT ⟨τ, mem_filter.2 ⟨hτ, hc τ hτ hcτ⟩⟩]
        obtain ⟨c', hc'⟩ := hne'
        exact le_trans (eval_nonneg hq c') (le_sup' _ hc')
    · rw [eval_eq_zero fun τ hτ hcτ => hc τ hτ hcτ fun u _ => ?_]
      by_contra hu
      exact hne' ⟨u, mem_filter.2 ⟨mem_univ u, hu⟩⟩
  · simp only [hne, ↓reduceDIte, zero_sub, neg_nonpos]
    split_ifs with hne'
    · obtain ⟨c, hc⟩ := hne'
      exact le_trans (eval_nonneg hq c) (le_sup' _ hc)
    · exact le_rfl

/-- **`dual S` inverts the subdivision map** on `|Δ(S)|`. -/
theorem dual_eval (hSne : ∀ σ ∈ S, σ.Nonempty) (hq : q ∈ Realization (chainCx S))
    : dual S (eval q) = q := by
  have hwt : ∀ σ, wt S σ (eval q) = q σ := fun σ => by
    unfold wt
    by_cases hσ : σ ∈ supp q
    · have hS := hq.2.2.2 σ hσ
      have hne := hSne σ hS
      have hc : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 hne)
      simp only [hS, ↓reduceIte]
      rw [gap_eval_of_mem hq hσ hne, max_eq_left (mul_nonneg (hq.1 σ) (by positivity)),
        mul_comm, mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · rw [eq_zero_of_notMem_supp hσ]
      split_ifs
      · rw [max_eq_right (gap_eval_nonpos hq hσ), mul_zero]
      · rfl
  funext σ
  simp only [dual, hwt, hq.2.1, div_one]

end Chain

end TopComb.ComplementDual
