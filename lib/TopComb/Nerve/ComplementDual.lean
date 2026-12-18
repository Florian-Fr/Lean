module

public import TopComb.Nerve.ProductChains
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

@[expose] public section

/-!
# The complement of a subcomplex maps to the order complex of the remaining faces

Let `S` be a set of faces on a finite vertex type `U` (in the application, the faces of a complex
`T` that are not in a subcomplex `L`). A point `p` of a realization whose support lies in `S` is
sent to the point `dual S p` of the order complex `Δ(S)` (`chainCx S`) with weights
`wt S σ p = |σ| · max(0, min_σ p − max_{U ∖ σ} p)` on the faces `σ ∈ S`, normalized. Without the
restriction to `S` these are the coordinates of the standard homeomorphism `|T| ≅ |sd T|`: the
faces with positive weight are the upper level sets of `p`, a chain. The map is continuous where
the total weight is positive (`continuousOn_dual`), takes values in `|Δ(S)|`
(`dual_mem_realization`) and is equivariant for a group acting on `U` and preserving `S`
(`dual_pAct`).

Used for the free part `Z_{d,k} = |T| ∖ |L|` of `(S^d)^k` (arXiv:1502.02975, Section 6, step 2
of the plan for Theorem 6.1).
-/

noncomputable section

open Finset TopComb.AKS Classical Pointwise

namespace TopComb.ComplementDual

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The faces of the order complex `Δ(S)`: nonempty chains (for `⊆`) of elements of `S`. -/
def chainCx (S : Set (Finset U)) : Set (Finset (Finset U)) :=
  {C | C ∈ ProductChains.chains (Finset U) ∧ ∀ σ ∈ C, σ ∈ S}

/-- The least value of `p` on `σ` minus the largest value off `σ` (`0` if there is none). -/
def gap (σ : Finset U) (p : U → ℝ) : ℝ :=
  (if h : σ.Nonempty then σ.inf' h p else 0) -
    if h : (univ.filter (· ∉ σ)).Nonempty then (univ.filter (· ∉ σ)).sup' h p else 0

/-- The weight of the face `σ ∈ S` at `p`. -/
def wt (S : Set (Finset U)) (σ : Finset U) (p : U → ℝ) : ℝ :=
  if σ ∈ S then (σ.card : ℝ) * max (gap σ p) 0 else 0

/-- The point of `|Δ(S)|` attached to `p`. -/
def dual (S : Set (Finset U)) (p : U → ℝ) : Finset U → ℝ :=
  fun σ => wt S σ p / ∑ τ, wt S τ p

theorem wt_nonneg (S : Set (Finset U)) (σ : Finset U) (p : U → ℝ) : 0 ≤ wt S σ p := by
  unfold wt
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  · exact le_rfl

theorem continuous_gap (σ : Finset U) : Continuous (gap σ) := by
  unfold gap
  refine Continuous.sub ?_ ?_
  · split_ifs with h
    · exact Continuous.finset_inf'_apply h fun v _ => continuous_apply v
    · exact continuous_const
  · split_ifs with h
    · exact Continuous.finset_sup'_apply h fun v _ => continuous_apply v
    · exact continuous_const

theorem continuous_wt (S : Set (Finset U)) (σ : Finset U) : Continuous (wt S σ) := by
  unfold wt
  split_ifs
  · exact continuous_const.mul ((continuous_gap σ).max continuous_const)
  · exact continuous_const

theorem continuousOn_dual (S : Set (Finset U)) :
    ContinuousOn (dual S) {p | 0 < ∑ τ, wt S τ p} :=
  continuousOn_pi.2 fun σ => (continuous_wt S σ).continuousOn.div
    (continuous_finsetSum _ fun τ _ => continuous_wt S τ).continuousOn fun _ hp => hp.ne'

/-- A positive gap at `σ` separates the values on `σ` from those off `σ`. -/
theorem lt_of_gap_pos {σ : Finset U} {p : U → ℝ} (h : 0 < gap σ p) {a b : U} (ha : a ∈ σ)
    (hb : b ∉ σ) : p b < p a := by
  have hne : σ.Nonempty := ⟨a, ha⟩
  have hne' : (univ.filter (· ∉ σ)).Nonempty :=
    ⟨b, (mem_filter.2 ⟨mem_univ b, hb⟩ : b ∈ univ.filter (· ∉ σ))⟩
  unfold gap at h
  simp only [hne, hne', ↓reduceDIte] at h
  have h1 := inf'_le p ha
  have h2 := le_sup' p (mem_filter.2 ⟨mem_univ b, hb⟩ : b ∈ univ.filter (· ∉ σ))
  linarith

theorem gap_pos_of_wt_pos {S : Set (Finset U)} {σ : Finset U} {p : U → ℝ} (h : 0 < wt S σ p) :
    σ ∈ S ∧ 0 < gap σ p := by
  unfold wt at h
  split_ifs at h with hS
  · refine ⟨hS, ?_⟩
    by_contra hg
    push Not at hg
    rw [max_eq_right hg, mul_zero] at h
    exact lt_irrefl _ h
  · exact absurd h (lt_irrefl _)

/-- The support of a point of a realization has positive gap. -/
theorem gap_supp_pos {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u) (hne : (supp p).Nonempty) :
    0 < gap (supp p) p := by
  unfold gap
  simp only [hne, ↓reduceDIte]
  have hpos : 0 < (supp p).inf' hne p := by
    obtain ⟨v, hv, hvm⟩ := exists_mem_eq_inf' hne p
    rw [hvm]
    exact lt_of_le_of_ne (h0 v) (Ne.symm (mem_supp.1 hv))
  have hzero : (if h : (univ.filter (· ∉ supp p)).Nonempty then
      (univ.filter (· ∉ supp p)).sup' h p else 0) = 0 := by
    split_ifs with h
    · obtain ⟨v, hv, hvm⟩ := exists_mem_eq_sup' h p
      rw [hvm]
      have := (mem_filter.1 hv).2
      rw [mem_supp, not_not] at this
      exact this
    · rfl
  rw [hzero, sub_zero]
  exact hpos

theorem sum_wt_pos {S : Set (Finset U)} {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u)
    (hne : (supp p).Nonempty) (hS : supp p ∈ S) : 0 < ∑ τ, wt S τ p := by
  refine lt_of_lt_of_le ?_ (single_le_sum (fun τ _ => wt_nonneg S τ p) (mem_univ (supp p)))
  unfold wt
  simp only [hS, ↓reduceIte]
  exact mul_pos (Nat.cast_pos.2 (card_pos.2 hne)) (lt_max_of_lt_left (gap_supp_pos h0 hne))

/-- **`dual S p` is a point of `|Δ(S)|`** when the support of `p` lies in `S`. -/
theorem dual_mem_realization {S : Set (Finset U)} {p : U → ℝ} (h0 : ∀ u, 0 ≤ p u)
    (hne : (supp p).Nonempty) (hS : supp p ∈ S) : dual S p ∈ Realization (chainCx S) := by
  have hpos := sum_wt_pos h0 hne hS
  have h1 : ∑ σ, dual S p σ = 1 := by
    simp only [dual, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hsupp : ∀ σ, σ ∈ supp (dual S p) → 0 < wt S σ p := by
    intro σ hσ
    rw [mem_supp, dual, div_ne_zero_iff] at hσ
    exact lt_of_le_of_ne (wt_nonneg S σ p) (Ne.symm hσ.1)
  refine ⟨fun σ => div_nonneg (wt_nonneg S σ p) hpos.le, h1,
    ⟨⟨supp_nonempty_of_sum h1, ?_⟩, fun σ hσ => (gap_pos_of_wt_pos (hsupp σ hσ)).1⟩⟩
  intro σ hσ τ hτ _
  have hσ' := (gap_pos_of_wt_pos (hsupp σ hσ)).2
  have hτ' := (gap_pos_of_wt_pos (hsupp τ hτ)).2
  by_contra h
  simp only [not_or] at h
  obtain ⟨a, ha, haτ⟩ := not_subset.1 h.1
  obtain ⟨b, hb, hbσ⟩ := not_subset.1 h.2
  exact lt_asymm (lt_of_gap_pos hσ' ha hbσ) (lt_of_gap_pos hτ' hb haτ)

/-! ## Equivariance -/

variable {G : Type*} [Group G] [MulAction G U]

theorem filter_notMem_smul (g : G) (σ : Finset U) :
    univ.filter (· ∉ g • σ) = (univ.filter (· ∉ σ)).image (g • ·) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hv
    refine ⟨g⁻¹ • v, fun h => hv ?_, smul_inv_smul g v⟩
    rw [← smul_inv_smul g v]
    exact smul_mem_smul_finset h
  · rintro ⟨u, hu, rfl⟩ h
    exact hu ((smul_mem_smul_finset_iff g).1 h)

theorem gap_smul (g : G) (σ : Finset U) (p : U → ℝ) :
    gap (g • σ) p = gap σ (fun u => p (g • u)) := by
  unfold gap
  congr 1
  · by_cases h : σ.Nonempty
    · have h' : (σ.image (g • ·)).Nonempty := h.image _
      simp only [smul_finset_def, h, h', ↓reduceDIte, inf'_image, Function.comp_def]
    · have h' : ¬ (g • σ).Nonempty := fun h' => h (smul_finset_nonempty.1 h')
      simp only [h, h', ↓reduceDIte]
  · rw [filter_notMem_smul]
    by_cases h : (univ.filter (· ∉ σ)).Nonempty
    · have h' : ((univ.filter (· ∉ σ)).image (g • ·)).Nonempty := h.image _
      simp only [h, h', ↓reduceDIte]
      exact sup'_image _ _
    · have h' : ¬ ((univ.filter (· ∉ σ)).image (g • ·)).Nonempty :=
        fun h' => h (image_nonempty.1 h')
      simp only [h, h', ↓reduceDIte]

theorem wt_pAct {S : Set (Finset U)} (hS : ∀ (g : G) σ, σ ∈ S → g • σ ∈ S) (g : G)
    (σ : Finset U) (p : U → ℝ) : wt S σ (pAct g p) = wt S (g⁻¹ • σ) p := by
  have hmem : σ ∈ S ↔ g⁻¹ • σ ∈ S :=
    ⟨hS _ σ, fun h => by simpa using hS g _ h⟩
  have hgap : gap σ (pAct g p) = gap (g⁻¹ • σ) p := by
    rw [gap_smul]; rfl
  unfold wt
  rw [hgap, card_smul_finset]
  by_cases h : σ ∈ S
  · simp only [h, hmem.1 h, ↓reduceIte]
  · have h' : g⁻¹ • σ ∉ S := fun h' => h (hmem.2 h')
    simp only [h, h', ↓reduceIte]

/-- **`dual S` is equivariant** for an action preserving `S`. -/
theorem dual_pAct {S : Set (Finset U)} (hS : ∀ (g : G) σ, σ ∈ S → g • σ ∈ S) (g : G)
    (p : U → ℝ) : dual S (pAct g p) = pAct g (dual S p) := by
  funext σ
  simp only [dual, pAct, wt_pAct hS]
  congr 1
  exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun τ => wt S τ p)

end TopComb.ComplementDual
