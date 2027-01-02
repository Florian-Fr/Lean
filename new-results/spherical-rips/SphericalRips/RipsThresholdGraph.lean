import SphericalRips.RipsThresholdBand

/-!
# Pentagon threshold: the non-tight graph and the kernel blocks

Proof of Proposition `prop:pentstress` of the manuscript (`SphericalRips.tex`), first
steps.  `X = (x_i)` is a positively stressed configuration of `d + 3` unit vectors in the band
(`PosStressSupport`).  We write `A = G + αJ`, whose entries are `coef i j = ⟪xᵢ, xⱼ⟫ + α`;
its kernel is the plane `V₀` of `P(X)` (`coef_kernel`) and `A` is positive semidefinite
(`qf_nonneg`).  The non-tight graph `NT` is contained in the graph `ZS` of pairs with zero
stress, which has maximum degree two (`ZS_no_three`, from Lemma `lem:norm` applied to a column
of the stress matrix).

*Kernel blocks* (`restrict_mem_V0`): a variation restricted to a set of coordinates with no
non-tight pair leaving it towards its support is again a variation.

*Two blocks give at most four vertices* (`false_of_noBranch`): if no point has two non-tight
neighbours whose coordinates are independent on `V₀`, then every coordinate functional lies on
one of two lines, the polygon `P(X)` is a parallelogram, and it cannot have five distinct
vertices.  This is the manuscript's "if two blocks each had a one-dimensional kernel ... the
polar polygon would have at most four vertices".
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positively stressed configuration in the band (the hypotheses of Proposition
`prop:pentstress`, apart from the polygon condition). -/
structure PosStressSupport (x : ι → Eu d) (α : ℝ) (w : ι → ι → ℝ) : Prop
    extends BandConfig x α where
  stress : IsStress x α w
  deg : ∀ i, 0 < ∑ j, w i j

variable {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}

/-- Entries of `A = G + αJ`. -/
def coef (x : ι → Eu d) (α : ℝ) (i j : ι) : ℝ := ⟪x i, x j⟫ + α

/-- Non-tight pairs. -/
def NT (x : ι → Eu d) (α : ℝ) (i j : ι) : Prop := i ≠ j ∧ ⟪x i, x j⟫ ≠ -α

/-- Pairs with zero stress. -/
def ZS (w : ι → ι → ℝ) (i j : ι) : Prop := i ≠ j ∧ w i j = 0

theorem NT.symm {i j : ι} (h : NT x α i j) : NT x α j i :=
  ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩

theorem coef_symm (i j : ι) : coef x α i j = coef x α j i := by
  simp only [coef, real_inner_comm]

theorem BandConfig.coef_self (hB : BandConfig x α) (i : ι) : coef x α i i = 1 + α := by
  simp only [coef, real_inner_self_eq_norm_sq, hB.unit i]; ring

theorem BandConfig.coef_nonneg (hB : BandConfig x α) {i j : ι} (hij : i ≠ j) :
    0 ≤ coef x α i j := by
  have := hB.pair i j hij; simp only [coef]; linarith

theorem BandConfig.coef_pos (hB : BandConfig x α) {i j : ι} (h : NT x α i j) :
    0 < coef x α i j := by
  have h1 := hB.pair i j h.1
  have h2 : ⟪x i, x j⟫ ≠ -α := h.2
  simp only [coef]
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · linarith
  · linarith

theorem coef_eq_zero_of_not_NT {i j : ι} (hij : i ≠ j) (h : ¬NT x α i j) : coef x α i j = 0 := by
  simp only [NT, not_and, not_not] at h
  simp only [coef, h hij]; ring

/-- The kernel equations `A v = 0` for a variation `v ∈ V₀`. -/
theorem coef_kernel {v : ι → ℝ} (hv : v ∈ V0 x) (k : ι) : ∑ j, coef x α k j * v j = 0 := by
  rw [mem_V0] at hv
  have e : ∑ j, coef x α k j * v j = ⟪x k, ∑ j, v j • x j⟫ + α * ∑ j, v j := by
    simp only [coef, inner_sum, real_inner_smul_right, add_mul, sum_add_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun j _ => by ring
  rw [e, hv.1, hv.2, inner_zero_right]; ring

/-- The kernel equation restricted to a set of coordinates containing all non-tight
neighbours. -/
theorem kernel_sub (hB : BandConfig x α) {v : ι → ℝ} (hv : v ∈ V0 x) (k : ι) (T : Finset ι)
    (hT : ∀ j ∉ T, j ≠ k ∧ ¬NT x α k j) : ∑ j ∈ T, coef x α k j * v j = 0 := by
  rw [← coef_kernel (α := α) hv k]
  have _ := hB
  exact sum_subset (subset_univ T) fun j _ hj => by
    rw [coef_eq_zero_of_not_NT (hT j hj).1.symm (hT j hj).2, zero_mul]

/-! ## The quadratic form of `A` -/

/-- The bilinear form of `A`. -/
def bform (x : ι → Eu d) (α : ℝ) (u v : ι → ℝ) : ℝ :=
  ⟪∑ i, u i • x i, ∑ j, v j • x j⟫ + α * ((∑ i, u i) * ∑ j, v j)

theorem bform_eq (u v : ι → ℝ) : bform x α u v = ∑ i, ∑ j, u i * v j * coef x α i j := by
  rw [bform, sum_mul_sum, mul_sum, sum_inner, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, coef]; ring

theorem bform_self_nonneg (hα : 0 ≤ α) (u : ι → ℝ) : 0 ≤ bform x α u u := by
  simp only [bform, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hα (mul_self_nonneg _))

theorem mem_V0_of_bform (hα : 0 < α) {u : ι → ℝ} (h : bform x α u u = 0) : u ∈ V0 x := by
  simp only [bform, real_inner_self_eq_norm_sq] at h
  have h1 : 0 ≤ ‖∑ i, u i • x i‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ α * ((∑ i, u i) * ∑ j, u j) := mul_nonneg hα.le (mul_self_nonneg _)
  rw [mem_V0]
  constructor
  · have : ‖∑ i, u i • x i‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · have : α * ((∑ i, u i) * ∑ j, u j) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hα.ne'
    · exact mul_self_eq_zero.mp h

theorem bform_V0 {u : ι → ℝ} (hu : u ∈ V0 x) : bform x α u u = 0 := by
  rw [mem_V0] at hu; simp [bform, hu.1, hu.2]

theorem bform_add (u r : ι → ℝ) :
    bform x α (u + r) (u + r) = bform x α u u + bform x α r r + 2 * bform x α u r := by
  have e1 : ∑ i, (u + r) i • x i = ∑ i, u i • x i + ∑ i, r i • x i := by
    simp [add_smul, sum_add_distrib]
  have e2 : ∑ i, (u + r) i = ∑ i, u i + ∑ i, r i := by simp [sum_add_distrib]
  simp only [bform, e1, e2, inner_add_left, inner_add_right,
    real_inner_comm (∑ i, r i • x i) (∑ i, u i • x i)]
  ring

/-- **Kernel blocks.**  Restricting a variation to a set `T` of coordinates from which no
non-tight pair leads to the support of the variation outside `T` gives a variation. -/
theorem restrict_mem_V0 (hB : BandConfig x α) {v : ι → ℝ} (hv : v ∈ V0 x) (T : Finset ι)
    (hT : ∀ i ∈ T, ∀ j ∉ T, v j ≠ 0 → coef x α i j = 0) :
    (fun i => if i ∈ T then v i else 0) ∈ V0 x := by
  set u : ι → ℝ := fun i => if i ∈ T then v i else 0
  set r : ι → ℝ := v - u
  have hvr : v = u + r := by simp [r]
  have hcross : bform x α u r = 0 := by
    rw [bform_eq]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · simp [r, u, hj]
      · by_cases hvj : v j = 0
        · simp [r, u, hj, hvj]
        · rw [hT i hi j hj hvj, mul_zero]
    · simp [u, hi]
  have h0 := bform_V0 (α := α) hv
  rw [hvr, bform_add, hcross] at h0
  have h1 := bform_self_nonneg (x := x) hB.pos.le u
  have h2 := bform_self_nonneg (x := x) hB.pos.le r
  exact mem_V0_of_bform hB.pos (by linarith)

/-! ## The stress graph -/

/-- The `i`-th column of the stress matrix `M` (diagonal `α hᵢ`, off-diagonal `wᵢⱼ`). -/
def col (α : ℝ) (w : ι → ι → ℝ) (i j : ι) : ℝ := w i j + if j = i then α * ∑ k, w i k else 0

theorem PosStressSupport.w_self (hS : PosStressSupport x α w) (i : ι) : w i i = 0 := by
  by_contra h; exact (hS.stress.2.2.1 i i h).1 rfl

theorem PosStressSupport.col_nonneg (hS : PosStressSupport x α w) (i j : ι) :
    0 ≤ col α w i j := by
  have := hS.stress.2.1 i j
  have := hS.deg i
  unfold col; split_ifs <;> nlinarith [hS.pos]

theorem col_sum (i : ι) :
    ∑ j, col α w i j = (1 + α) * ∑ k, w i k := by
  simp only [col, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring

theorem PosStressSupport.col_bal (hS : PosStressSupport x α w) (i : ι) :
    ∑ j, col α w i j • x j = 0 := by
  simp only [col, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
    ite_true, hS.stress.2.2.2 i]
  rw [← add_smul]; ring_nf; simp

theorem PosStressSupport.col_sum_pos (hS : PosStressSupport x α w) (i : ι) :
    0 < ∑ j, col α w i j := by
  rw [col_sum]; exact mul_pos (by linarith [hS.pos]) (hS.deg i)

theorem PosStressSupport.w_eq_zero_of_NT (hS : PosStressSupport x α w) {i j : ι}
    (h : NT x α i j) : w i j = 0 := by
  by_contra hw; exact h.2 (hS.stress.2.2.1 i j hw).2

theorem PosStressSupport.ZS_of_NT (hS : PosStressSupport x α w) {i j : ι} (h : NT x α i j) :
    ZS w i j := ⟨h.1, hS.w_eq_zero_of_NT h⟩

/-- The graph of zero-stress pairs has maximum degree two. -/
theorem PosStressSupport.ZS_no_three (hS : PosStressSupport x α w) {i a b c : ι}
    (ha : ZS w i a) (hb : ZS w i b) (hc : ZS w i c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    False := by
  have hz : ∀ j, ZS w i j → col α w i j = 0 := fun j hj => by
    have : j ≠ i := hj.1.symm
    simp [col, hj.2, this]
  exact hS.no_three_zeros (hS.col_nonneg i) (hS.col_sum_pos i) (hS.col_bal i) hab hac hbc
    (hz a ha) (hz b hb) (hz c hc)

theorem PosStressSupport.ZS_mem_pair (hS : PosStressSupport x α w) {i a b c : ι}
    (ha : ZS w i a) (hb : ZS w i b) (hab : a ≠ b) (hc : ZS w i c) : c = a ∨ c = b := by
  by_contra h; push Not at h
  exact hS.ZS_no_three ha hb hc hab (Ne.symm h.1) (Ne.symm h.2)

theorem PosStressSupport.NT_mem_pair (hS : PosStressSupport x α w) {i a b c : ι}
    (ha : NT x α i a) (hb : NT x α i b) (hab : a ≠ b) (hc : NT x α i c) : c = a ∨ c = b :=
  hS.ZS_mem_pair (hS.ZS_of_NT ha) (hS.ZS_of_NT hb) hab (hS.ZS_of_NT hc)

/-- The kernel equation at a point with at most the two non-tight neighbours `a`, `b`. -/
theorem PosStressSupport.kernel_two (hS : PosStressSupport x α w) {v : ι → ℝ} (hv : v ∈ V0 x)
    {k a b : ι} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (hnb : ∀ c, NT x α k c → c = a ∨ c = b) :
    (1 + α) * v k + coef x α k a * v a + coef x α k b * v b = 0 := by
  have := kernel_sub hS.toBandConfig hv k {k, a, b} (fun j hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact ⟨hj.1, fun h => by rcases hnb j h with e | e <;> simp_all⟩)
  rw [sum_insert (by simp [hka, hkb]), sum_pair hab, hS.coef_self] at this
  linarith

/-- The kernel equation at a point with at most one non-tight neighbour `a`. -/
theorem PosStressSupport.kernel_one (hS : PosStressSupport x α w) {v : ι → ℝ} (hv : v ∈ V0 x)
    {k a : ι} (hka : k ≠ a) (hnb : ∀ c, NT x α k c → c = a) :
    (1 + α) * v k + coef x α k a * v a = 0 := by
  have := kernel_sub hS.toBandConfig hv k {k, a} (fun j hj => by
    simp only [mem_insert, mem_singleton, not_or] at hj
    exact ⟨hj.1, fun h => hj.2 (hnb j h)⟩)
  rw [sum_pair hka, hS.coef_self] at this
  linarith

/-! ## Two kernel blocks give at most four vertices -/

/-- The balancing polytope has five distinct vertices (a polygon with `m ≥ 5` vertices). -/
def FiveVertices (x : ι → Eu d) : Prop :=
  ∃ p : Fin 5 → ι → ℝ, Function.Injective p ∧ ∀ k, IsVertex x (p k)

/-- Five reals without a strict three-chain take at most two values. -/
theorem two_values (f : Fin 5 → ℝ) (h : ∀ k l n, f k < f l → f l < f n → False) :
    ∃ u u', ∀ k, f k = u ∨ f k = u' := by
  by_cases hall : ∀ k, f k = f 0
  · exact ⟨f 0, f 0, fun k => Or.inl (hall k)⟩
  push Not at hall
  obtain ⟨k₁, hk₁⟩ := hall
  refine ⟨f 0, f k₁, fun k => ?_⟩
  by_contra hc; push Not at hc
  rcases lt_or_gt_of_ne hk₁ with h1 | h1 <;> rcases lt_or_gt_of_ne hc.1 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hc.2 with h3 | h3
  all_goals first
    | exact h _ _ _ h1 h3 | exact h _ _ _ h3 h1 | exact h _ _ _ h2 h1 | exact h _ _ _ h1 h2
    | exact h _ _ _ h3 h2 | exact h _ _ _ h2 h3

/-- Parallel coordinate functionals are transitive through a nonzero one. -/
theorem det_trans {gi hi gj hj gk hk : ℝ} (hj0 : gj ≠ 0 ∨ hj ≠ 0) (h1 : gj * hi - hj * gi = 0)
    (h2 : gj * hk - hj * gk = 0) : gk * hi - hk * gi = 0 := by
  rcases hj0 with h | h
  · have : gj * (gk * hi - hk * gi) = 0 := by linear_combination gk * h1 - gi * h2
    exact (mul_eq_zero.mp this).resolve_left h
  · have : hj * (gk * hi - hk * gi) = 0 := by linear_combination hk * h1 - hi * h2
    exact (mul_eq_zero.mp this).resolve_left h

/-- **At most four vertices without a branching point.**  If no point has two non-tight
neighbours with independent coordinates on `V₀`, the balancing polytope has no five distinct
vertices. -/
theorem PosStressSupport.false_of_noBranch (hS : PosStressSupport x α w) (hV : FiveVertices x)
    (hnb : ∀ i j k, NT x α i j → NT x α i k → j ≠ k → ¬InjPair x j k) : False := by
  obtain ⟨p, hpinj, hpv⟩ := hV
  obtain ⟨hp0, a0, b0, hab0, ha0, hb0⟩ := hpv 0
  have hinj0 := hS.injPair_of_vertex hp0 hab0 ha0 hb0
  obtain ⟨g, hg, hga, hgb⟩ := hS.exists_of_inj hinj0 1 0
  obtain ⟨h, hh, hha, hhb⟩ := hS.exists_of_inj hinj0 0 1
  have hrep : ∀ v ∈ V0 x, v = v a0 • g + v b0 • h := by
    intro v hv
    have hmem : v - (v a0 • g + v b0 • h) ∈ V0 x :=
      sub_mem hv (add_mem (Submodule.smul_mem _ _ hg) (Submodule.smul_mem _ _ hh))
    have := hS.eq_zero_of_vertex hp0 hab0 ha0 hb0 hmem (by simp [hga, hha]) (by simp [hgb, hhb])
    exact sub_eq_zero.mp this
  set D : ι → ι → ℝ := fun i j => g i * h j - h i * g j with hD
  have hD_of_not_inj : ∀ j k, ¬InjPair x j k → D j k = 0 := by
    intro j k hjk
    simp only [InjPair, not_forall] at hjk
    obtain ⟨v, hv, hvj, hvk, hv0⟩ := hjk
    have e := hrep v hv
    have ej := congrFun e j; have ek := congrFun e k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ej ek
    rw [hvj] at ej; rw [hvk] at ek
    by_cases hs : v a0 = 0
    · have ht : v b0 ≠ 0 := by
        intro ht; apply hv0; rw [e, hs, ht]; simp
      have : v b0 * D j k = 0 := by simp only [hD]; linear_combination (-g j) * ek + (g k) * ej
      exact (mul_eq_zero.mp this).resolve_left ht
    · have : v a0 * D j k = 0 := by simp only [hD]; linear_combination (-h k) * ej + (h j) * ek
      exact (mul_eq_zero.mp this).resolve_left hs
  have hα : (1 + α) ≠ 0 := by linarith [hS.pos]
  have hD_NT : ∀ i j, NT x α i j → D i j = 0 := by
    intro i j hij
    by_cases hex : ∃ j', NT x α i j' ∧ j' ≠ j
    · obtain ⟨j', hij', hne⟩ := hex
      have hD' := hD_of_not_inj j j' (hnb i j j' hij hij' hne.symm)
      have hnbr : ∀ c, NT x α i c → c = j ∨ c = j' := fun c hc =>
        hS.NT_mem_pair hij hij' hne.symm hc
      have eg := hS.kernel_two hg hij.1 hij'.1 hne.symm hnbr
      have eh := hS.kernel_two hh hij.1 hij'.1 hne.symm hnbr
      have : (1 + α) * D i j = 0 := by
        simp only [hD] at hD' ⊢
        linear_combination (h j) * eg - (g j) * eh + (coef x α i j') * hD'
      exact (mul_eq_zero.mp this).resolve_left hα
    · push Not at hex
      have eg := hS.kernel_one hg hij.1 hex
      have eh := hS.kernel_one hh hij.1 hex
      have : (1 + α) * D i j = 0 := by
        simp only [hD]; linear_combination (h j) * eg - (g j) * eh
      exact (mul_eq_zero.mp this).resolve_left hα
  -- every coordinate functional lies on one of the two axes
  have hbox : ∀ i, g i = 0 ∨ h i = 0 := by
    intro i; by_contra hc; push Not at hc; obtain ⟨hgi, hhi⟩ := hc
    set T := univ.filter fun j => D j i = 0 ∧ (g j ≠ 0 ∨ h j ≠ 0) with hT
    have hclos : ∀ j ∈ T, ∀ k ∉ T, g k ≠ 0 → coef x α j k = 0 := by
      intro j hj k hk hgk
      simp only [hT, mem_filter, mem_univ, true_and] at hj hk
      by_contra hc
      have hjk : j ≠ k := fun e => by subst e; exact hk ⟨hj.1, Or.inl hgk⟩
      have hNT : NT x α j k := ⟨hjk, fun e => hc (by simp [coef, e])⟩
      have h1 := hD_NT j k hNT
      exact hk ⟨det_trans hj.2 hj.1 h1, Or.inl hgk⟩
    have hu := restrict_mem_V0 hS.toBandConfig hg T hclos
    have ha0T : a0 ∉ T := by
      simp only [hT, mem_filter, mem_univ, true_and, not_and]
      intro hd; simp only [hD, hga, hha] at hd; exact absurd (by linarith : h i = 0) hhi
    have hb0T : b0 ∉ T := by
      simp only [hT, mem_filter, mem_univ, true_and, not_and]
      intro hd; simp only [hD, hgb, hhb] at hd; exact absurd (by linarith : g i = 0) hgi
    have hiT : i ∈ T := by
      simp only [hT, mem_filter, mem_univ, true_and]; exact ⟨by simp only [hD]; ring, Or.inl hgi⟩
    have h0 := hS.eq_zero_of_vertex hp0 hab0 ha0 hb0 hu (by simp [ha0T]) (by simp [hb0T])
    have := congrFun h0 i
    simp only [hiT, ite_true, Pi.zero_apply] at this
    exact hgi this
  -- coordinates of the vertices
  have coord : ∀ k i, p k i = p 0 i + p k a0 * g i + p k b0 * h i := by
    intro k i
    have e := hrep _ ((hpv k).1.sub_mem_V0 hp0)
    have := congrFun e i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha0, hb0, sub_zero] at this
    linarith
  -- no three vertices with distinct first (second) parameters
  have hchain : ∀ (f o : ι → ℝ) (c c' : ι), f ∈ V0 x → f c ≠ 0 →
      (∀ k i, p k i = p 0 i + p k c * f i + p k c' * o i) → (∀ i, f i = 0 ∨ o i = 0) →
      ∀ k l n, p k c < p l c → p l c < p n c → False := by
    intro f o c c' hf hfc hco hfo k l n hkl hln
    obtain ⟨hpl, a, b, hab, ha, hb⟩ := hpv l
    have hz : ∀ e, p l e = 0 → f e = 0 := by
      intro e he
      by_contra hfe
      have hoe := (hfo e).resolve_left hfe
      have e1 := hco k e; have e2 := hco l e; have e3 := hco n e
      rw [hoe, mul_zero, add_zero] at e1 e2 e3
      have n1 := (hpv k).1.1 e; have n3 := (hpv n).1.1 e
      have i1 : 0 ≤ (p k c - p l c) * f e := by nlinarith
      have i3 : 0 ≤ (p n c - p l c) * f e := by nlinarith
      have hle : f e ≤ 0 := by nlinarith
      have hge : 0 ≤ f e := by nlinarith
      exact hfe (le_antisymm hle hge)
    have := hS.eq_zero_of_vertex hpl hab ha hb hf (hz a ha) (hz b hb)
    exact hfc (by rw [this]; rfl)
  have hσ := hchain g h a0 b0 hg (by rw [hga]; exact one_ne_zero) coord hbox
  have hτ := hchain h g b0 a0 hh (by rw [hhb]; exact one_ne_zero)
    (fun k i => by rw [coord k i]; ring) (fun i => (hbox i).symm)
  obtain ⟨u, u', hu⟩ := two_values (fun k => p k a0) hσ
  obtain ⟨v, v', hv⟩ := two_values (fun k => p k b0) hτ
  obtain ⟨k, l, hkl, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k => (decide (p k a0 = u), decide (p k b0 = v))) (by simp)
  simp only [Prod.mk.injEq] at hF
  have e1 : p k a0 = p l a0 := by
    rcases hu k with h1 | h1 <;> rcases hu l with h2 | h2
    · rw [h1, h2]
    · by_cases huu : u = u'
      · rw [h1, h2, huu]
      · rw [h1, h2] at hF; simp at hF
        first | exact absurd hF.1 huu | exact absurd hF.1.symm huu
    · by_cases huu : u = u'
      · rw [h1, h2, huu]
      · rw [h1, h2] at hF; simp at hF
        first | exact absurd hF.1 huu | exact absurd hF.1.symm huu
    · rw [h1, h2]
  have e2 : p k b0 = p l b0 := by
    rcases hv k with h1 | h1 <;> rcases hv l with h2 | h2
    · rw [h1, h2]
    · by_cases hvv : v = v'
      · rw [h1, h2, hvv]
      · rw [h1, h2] at hF; simp at hF
        first | exact absurd hF.2 hvv | exact absurd hF.2.symm hvv
    · by_cases hvv : v = v'
      · rw [h1, h2, hvv]
      · rw [h1, h2] at hF; simp at hF
        first | exact absurd hF.2 hvv | exact absurd hF.2.symm hvv
    · rw [h1, h2]
  exact hkl (hpinj (funext fun i => by rw [coord k i, coord l i, e1, e2]))

end SphericalRips
