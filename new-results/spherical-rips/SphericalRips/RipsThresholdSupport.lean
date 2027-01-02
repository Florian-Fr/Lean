import SphericalRips.RipsThresholdCore
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Combinatorics.Pigeonhole

/-!
# Pentagon threshold: vertices, distinct points and stressed supports

Auxiliary statements for the proof of Theorem `thm:pent` of the manuscript
(`SphericalRips.tex`).

* `BandConfig.coord2`: no coordinate vanishes at three distinct vertices of `P(X)` (an edge of
  a polygon has two endpoints; Lemma `lem:band`(1): distinct active coordinates give distinct
  edges).
* `BandConfig.injective_of_five`: a configuration with five distinct vertices has distinct
  points (manuscript: "if the number of distinct points dropped ... producing a triangle or a
  quadrilateral").
* `PosStressSupport.not_six`: in Proposition `prop:pentstress` the polygon is a pentagon
  (`m = 5`).
* `BandConfig.posStress_of_stress`: the stressed support of a nonzero stress on a configuration
  of `d + 3` distinct points with five vertices is everything (proof of Theorem `thm:pent`:
  "if there are exactly `d + 1` ... if there are exactly `d + 2` ... hence every point has
  positive stressed degree").
* `BandConfig.mem_extremePoints_iff`: vertices are the extreme points of `P(X)`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}

/-- A vertex vanishing at `a` has exactly one further zero. -/
theorem BandConfig.vertex_other_zero (hB : BandConfig x α) {p : ι → ℝ} (hp : IsVertex x p)
    {a : ι} (ha : p a = 0) :
    ∃ b, b ≠ a ∧ p b = 0 ∧ ∀ c, p c = 0 → c = a ∨ c = b := by
  obtain ⟨hb, a₁, b₁, hab₁, ha₁, hb₁⟩ := hp
  have only : ∀ c, p c = 0 → c = a₁ ∨ c = b₁ := by
    intro c hc; by_contra h; push Not at h
    exact hB.no_three_zeros hb.1 hb.sum_pos hb.2.2 hab₁ (Ne.symm h.1) (Ne.symm h.2) ha₁ hb₁ hc
  rcases only a ha with e | e
  · subst e; exact ⟨b₁, hab₁.symm, hb₁, only⟩
  · subst e; exact ⟨a₁, hab₁, ha₁, fun c hc => (only c hc).symm⟩

/-- **An edge has two endpoints**: no coordinate vanishes at three distinct vertices. -/
theorem BandConfig.coord2 (hB : BandConfig x α) {p q r : ι → ℝ} (hp : IsVertex x p)
    (hq : IsVertex x q) (hr : IsVertex x r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {a : ι}
    (ha : p a = 0) (hqa : q a = 0) (hra : r a = 0) : False := by
  obtain ⟨b, hba, hpb, honly⟩ := hB.vertex_other_zero hp ha
  have hinj := hB.injPair_of_vertex hp.1 hba.symm ha hpb
  obtain ⟨h, hh, hha, hhb⟩ := hB.exists_of_inj hinj 0 1
  have hline : ∀ s : ι → ℝ, IsVertex x s → s a = 0 → s = p + s b • h := by
    intro s hs hsa
    have hv := hs.1.sub_mem_V0 hp.1
    have := hinj _ (sub_mem hv (Submodule.smul_mem _ (s b) hh))
      (by simp [hsa, ha, hha]) (by simp [hpb, hhb])
    rw [sub_eq_zero, sub_eq_iff_eq_add'] at this; exact this
  have hq' := hline q hq hqa
  have hr' := hline r hr hra
  have hqb : 0 < q b := lt_of_le_of_ne (hq.1.1 b) (fun e => hpq (by rw [hq', ← e]; simp))
  have hrb : 0 < r b := lt_of_le_of_ne (hr.1.1 b) (fun e => hpr (by rw [hr', ← e]; simp))
  have hne : q b ≠ r b := fun e => hqr (by rw [hq', hr', e])
  -- the one in the middle
  have mid : ∀ s t : ι → ℝ, IsVertex x s → IsVertex x t → s = p + s b • h →
      t = p + t b • h → 0 < s b → s b < t b → s a = 0 → False := by
    intro s t hs ht hs' ht' hsb hst hsa
    obtain ⟨b', hb'a, hsb', -⟩ := hB.vertex_other_zero hs hsa
    have hconv : s = (1 - s b / t b) • p + (s b / t b) • t := by
      have htb : t b ≠ 0 := by linarith
      generalize hσ : s b = σ at hs' ⊢
      generalize hτ : t b = τ at ht' htb ⊢
      ext k
      have e1 := congrFun hs' k; have e2 := congrFun ht' k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
      rw [e1, e2]; field_simp; ring
    have e := congrFun hconv b'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have hc1 : 0 < 1 - s b / t b := by rw [sub_pos, div_lt_one (by linarith)]; exact hst
    have hc2 : 0 < s b / t b := div_pos hsb (by linarith)
    have h1 := hp.1.1 b'; have h2 := ht.1.1 b'
    have hpb' : p b' = 0 := by nlinarith
    rcases honly b' hpb' with e' | e'
    · exact hb'a e'
    · rw [e'] at hsb'; linarith
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact mid q r hq hr hq' hr' hqb h1 hqa
  · exact mid r q hr hq hr' hq' hrb h1 hra

/-- Three distinct indices in a fiber of a map on a finset. -/
theorem exists_three_of_fiber {α β : Type*} [DecidableEq β] {s : Finset α} {f : α → β}
    {y : β} (h : 2 < (s.filter fun a => f a = y).card) :
    ∃ a b c, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a = y ∧ f b = y ∧ f c = y := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at ha hb hc
  exact ⟨a, b, c, ha.1, hb.1, hc.1, hab, hac, hbc, ha.2, hb.2, hc.2⟩

/-- **Five vertices force distinct points.** -/
theorem BandConfig.injective_of_five (hB : BandConfig x α) (hV : FiveVertices x) :
    Function.Injective x := by
  obtain ⟨p, hpinj, hpv⟩ := hV
  intro i j hij
  by_contra hne
  set g : ι → ℝ := Pi.single i 1 - Pi.single j 1 with hg
  have hgV : g ∈ V0 x := by
    rw [mem_V0]; constructor
    · simp [hg, sub_smul, sum_sub_distrib, Pi.single_apply, hij]
    · simp [hg, sum_sub_distrib]
  have hij0 : ∀ k, p k i = 0 ∨ p k j = 0 := by
    intro k
    obtain ⟨hb, a, b, hab, ha, hb0⟩ := hpv k
    by_contra hc; push Not at hc
    have hai : a ≠ i := fun e => hc.1 (e ▸ ha)
    have haj : a ≠ j := fun e => hc.2 (e ▸ ha)
    have hbi : b ≠ i := fun e => hc.1 (e ▸ hb0)
    have hbj : b ≠ j := fun e => hc.2 (e ▸ hb0)
    have := hB.eq_zero_of_vertex hb hab ha hb0 hgV (by simp [hg, hai, haj])
      (by simp [hg, hbi, hbj])
    have := congrFun this i
    simp [hg, hne] at this
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin 5))) (t := (univ : Finset Bool)) (n := 2)
    (f := fun k => decide (p k i = 0)) (fun _ _ => mem_univ _) (by simp)
  obtain ⟨a, b, c, -, -, -, hab, hac, hbc, fa, fb, fc⟩ := exists_three_of_fiber hy
  have hne' : ∀ k l : Fin 5, k ≠ l → p k ≠ p l := fun k l h e => h (hpinj e)
  cases y with
  | true =>
    simp only [decide_eq_true_eq] at fa fb fc
    exact hB.coord2 (hpv a) (hpv b) (hpv c) (hne' _ _ hab) (hne' _ _ hac) (hne' _ _ hbc) fa fb fc
  | false =>
    simp only [decide_eq_false_iff_not] at fa fb fc
    exact hB.coord2 (hpv a) (hpv b) (hpv c) (hne' _ _ hab) (hne' _ _ hac) (hne' _ _ hbc)
      ((hij0 a).resolve_left fa) ((hij0 b).resolve_left fb) ((hij0 c).resolve_left fc)

/-- **The polygon is a pentagon** (`m = 5` in Proposition `prop:pentstress`): a positively
stressed configuration has no six distinct vertices. -/
theorem PosStressSupport.not_six (hS : PosStressSupport x α w) (hV : FiveVertices x)
    (p : Fin 6 → ι → ℝ) (hpinj : Function.Injective p) (hpv : ∀ k, IsVertex x (p k)) :
    False := by
  obtain ⟨-, u, hiff, -, -, hzero⟩ := hS.pentstress hV
  have hzs : ∀ k, ∃ a b, a ≠ b ∧ p k a = 0 ∧ p k b = 0 := fun k => (hpv k).2
  choose a b hab ha hb using hzs
  have ht : ∀ k (e : Fin 2), ∃ t, u t = (if e = 0 then a k else b k) := by
    intro k e; split_ifs
    · exact hzero _ (hpv k) _ (ha k)
    · exact hzero _ (hpv k) _ (hb k)
  choose t ht using ht
  set f : Fin 6 × Fin 2 → Fin 5 := fun ke => ⟨t ke.1 ke.2 % 5, Nat.mod_lt _ (by omega)⟩
  obtain ⟨y, -, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (univ : Finset (Fin 6 × Fin 2))) (t := (univ : Finset (Fin 5))) (n := 2)
    (f := f) (fun _ _ => mem_univ _) (by simp)
  obtain ⟨e1, e2, e3, -, -, -, h12, h13, h23, f1, f2, f3⟩ := exists_three_of_fiber hy
  -- the zero coordinate at position `y`
  have hz : ∀ ke : Fin 6 × Fin 2, f ke = y → p ke.1 (u y) = 0 := by
    intro ke hke
    have e := ht ke.1 ke.2
    have : u (t ke.1 ke.2) = u y := by
      rw [hiff]; have := congrArg Fin.val hke; simp only [f] at this
      rw [this, Nat.mod_eq_of_lt y.isLt]
    rw [← this, e]; split_ifs
    · exact ha _
    · exact hb _
  -- two fibre elements with the same vertex differ in the second coordinate
  have hk : ∀ k₁ k₂ : Fin 6 × Fin 2, k₁ ≠ k₂ → f k₁ = y → f k₂ = y → k₁.1 ≠ k₂.1 := by
    intro k₁ k₂ hne h1 h2 e
    have hs : k₁.2 ≠ k₂.2 := fun e' => hne (Prod.ext e e')
    have hu : u (t k₁.1 k₁.2) = u (t k₂.1 k₂.2) := by
      rw [hiff]; have a1 := congrArg Fin.val h1; have a2 := congrArg Fin.val h2
      simp only [f] at a1 a2; rw [a1, a2]
    rw [ht, ht, e] at hu
    have : k₁.2 = 0 ∨ k₁.2 = 1 := by omega
    rcases this with s1 | s1 <;> have : k₂.2 = 0 ∨ k₂.2 = 1 := by omega
    all_goals rcases this with s2 | s2
    all_goals simp only [s1, s2] at hs hu
    all_goals first | exact hs rfl | exact hab _ hu | exact hab _ hu.symm
    all_goals simp at hu
  have hne' : ∀ k l : Fin 6, k ≠ l → p k ≠ p l := fun k l h e => h (hpinj e)
  exact hS.coord2 (hpv _) (hpv _) (hpv _) (hne' _ _ (hk _ _ h12 f1 f2))
    (hne' _ _ (hk _ _ h13 f1 f3))
    (hne' _ _ (hk _ _ h23 f2 f3)) (hz _ f1) (hz _ f2) (hz _ f3)

/-! ## The stressed support is everything -/

theorem ifPos {P : Prop} [Decidable P] {β : Type*} {a b : β} (h : P) :
    (if P then a else b) = a := by simp [h]

theorem ifNeg {P : Prop} [Decidable P] {β : Type*} {a b : β} (h : ¬P) :
    (if P then a else b) = b := by simp [h]

theorem col_bal_of_stress (hw : IsStress x α w) (i : ι) : ∑ j, col α w i j • x j = 0 := by
  simp only [col, add_smul, sum_add_distrib, ite_smul, zero_smul, sum_ite_eq', mem_univ,
    ite_true, hw.2.2.2 i]
  rw [← add_smul]; ring_nf; simp

theorem BandConfig.exists_V0_zero_at (hB : BandConfig x α) {a b : ι} (hab : InjPair x a b)
    (z : ι) : ∃ v ∈ V0 x, v ≠ 0 ∧ v z = 0 := by
  obtain ⟨g, hg, hga, hgb⟩ := hB.exists_of_inj hab 1 0
  obtain ⟨h, hh, hha, hhb⟩ := hB.exists_of_inj hab 0 1
  by_cases h0 : g z = 0
  · exact ⟨g, hg, fun e => by rw [e] at hga; simp at hga, h0⟩
  · refine ⟨h z • g - g z • h, sub_mem (Submodule.smul_mem _ _ hg) (Submodule.smul_mem _ _ hh),
      fun e => ?_, by simp; ring⟩
    have := congrFun e b
    simp [hgb, hhb] at this
    exact h0 this

theorem inner_lt_one_of_ne (hx : IsUnit x) (hinj : Function.Injective x) {i j : ι}
    (hij : i ≠ j) : ⟪x i, x j⟫ < 1 := by
  by_contra h; push Not at h
  have h1 := real_inner_le_norm (x i) (x j)
  rw [hx i, hx j, one_mul] at h1
  have : ‖x i - x j‖ ^ 2 = 0 := by
    rw [@norm_sub_sq_real, hx i, hx j]; linarith
  exact hij (hinj (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))))

/-- **Every point has positive stressed degree** (proof of Theorem `thm:pent`).  A nonzero
equilibrium stress on `d + 3` distinct points in the band whose balancing polytope has five
distinct vertices is positive at every point. -/
theorem BandConfig.posStress_of_stress (hB : BandConfig x α) (hinj : Function.Injective x)
    (hV : FiveVertices x) (hw : IsStress x α w) (hw0 : w ≠ 0) : PosStressSupport x α w := by
  have hdeg0 : ∀ i, 0 ≤ ∑ j, w i j := fun i => sum_nonneg fun j _ => hw.2.1 i j
  have hwz : ∀ i j, ∑ k, w j k = 0 → w i j = 0 := by
    intro i j h
    rw [hw.1]; exact (sum_eq_zero_iff_of_nonneg fun k _ => hw.2.1 j k).mp h i (mem_univ _)
  have hwii : ∀ i, w i i = 0 := fun i => by
    by_contra h; exact (hw.2.2.1 i i h).1 rfl
  have hcol_nn : ∀ i j, 0 ≤ col α w i j := fun i j => by
    unfold col; have := hw.2.1 i j; have := hdeg0 i; split_ifs <;> nlinarith [hB.pos]
  have hcol_sum : ∀ i, 0 < ∑ k, w i k → 0 < ∑ j, col α w i j := fun i h => by
    rw [col_sum]; exact mul_pos (by linarith [hB.pos]) h
  have hcol_zero : ∀ i j, j ≠ i → w i j = 0 → col α w i j = 0 := fun i j hji h => by
    simp [col, h, hji]
  -- a point of positive degree
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < ∑ k, w i k := by
    by_contra h; push Not at h
    apply hw0; funext i j
    show w i j = 0
    exact hwz i j (le_antisymm (h j) (hdeg0 j))
  refine ⟨hB, hw, ?_⟩
  by_contra hall; push Not at hall
  obtain ⟨z, hz⟩ := hall
  have hz0 : ∑ k, w z k = 0 := le_antisymm hz (hdeg0 z)
  -- the column of a positive point vanishes at zero-degree points
  have hnz : ∀ i, 0 < ∑ k, w i k → ∀ j, ∑ k, w j k = 0 → col α w i j = 0 := by
    intro i hi j hj
    have hji : j ≠ i := fun e => by rw [e] at hj; linarith
    exact hcol_zero i j hji (hwz i j hj)
  have no3 : ∀ i, 0 < ∑ k, w i k → ∀ {a b c : ι}, a ≠ b → a ≠ c → b ≠ c →
      col α w i a = 0 → col α w i b = 0 → col α w i c = 0 → False :=
    fun i hi _ _ _ => hB.no_three_zeros (hcol_nn i) (hcol_sum i hi) (col_bal_of_stress hw i)
  by_cases h2 : ∃ z', z' ≠ z ∧ ∑ k, w z' k = 0
  · obtain ⟨z', hz'z, hz'0⟩ := h2
    -- at most two zero-degree points
    have hpos : ∀ i, i ≠ z → i ≠ z' → 0 < ∑ k, w i k := by
      intro i hiz hiz'
      by_contra h; push Not at h
      have h0 := le_antisymm h (hdeg0 i)
      have hiz0 : i₀ ≠ z := fun e => by rw [e] at hi₀; linarith
      exact no3 i₀ hi₀ hz'z (Ne.symm hiz') (Ne.symm hiz) (hnz i₀ hi₀ z' hz'0)
        (hnz i₀ hi₀ z hz0) (hnz i₀ hi₀ i h0)
    -- all pairs of positive points are tight
    have htight : ∀ i j, i ≠ z → i ≠ z' → j ≠ z → j ≠ z' → i ≠ j → ⟪x i, x j⟫ = -α := by
      intro i j hiz hiz' hjz hjz' hij
      have : w i j ≠ 0 := by
        intro h0
        exact no3 i (hpos i hiz hiz') hz'z.symm (Ne.symm hjz) (Ne.symm hjz')
          (hnz i (hpos i hiz hiz') z hz0) (hnz i (hpos i hiz hiz') z' hz'0)
          (hcol_zero i j (Ne.symm hij) h0)
      exact (hw.2.2.1 i j this).2
    have hinjzz : InjPair x z z' := by
      intro v hv hvz hvz'
      have hb : bform x α v v = ∑ i, v i ^ 2 * (1 + α) := by
        rw [bform_eq]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single i]
        · rw [hB.coef_self]; ring
        · intro j _ hji
          by_cases hvi : v i = 0
          · simp [hvi]
          by_cases hvj : v j = 0
          · simp [hvj]
          have hiz : i ≠ z := fun e => hvi (e ▸ hvz)
          have hiz' : i ≠ z' := fun e => hvi (e ▸ hvz')
          have hjz : j ≠ z := fun e => hvj (e ▸ hvz)
          have hjz' : j ≠ z' := fun e => hvj (e ▸ hvz')
          simp [coef, htight i j hiz hiz' hjz hjz' (Ne.symm hji)]
        · simp
      have h0 := bform_V0 (α := α) hv
      rw [hb] at h0
      funext i
      have hnn : ∀ k ∈ univ, 0 ≤ v k ^ 2 * (1 + α) := fun k _ =>
        mul_nonneg (sq_nonneg _) (by linarith [hB.pos])
      have := (sum_eq_zero_iff_of_nonneg hnn).mp h0 i (mem_univ _)
      have h1 : (1 + α) ≠ 0 := by linarith [hB.pos]
      simpa [h1] using this
    obtain ⟨v, hv, hvz, hvz'⟩ := hB.exists_of_inj hinjzz 1 0
    rw [mem_V0] at hv
    set β : ι → ℝ := fun k => if k = z then 0 else -v k with hβ
    have hβz' : β z' = 0 := by simp [hβ, hz'z, hvz']
    have hxz : x z = ∑ k, β k • x k := by
      have e := hv.1
      rw [← add_sum_erase _ _ (mem_univ z), hvz, one_smul] at e
      rw [← add_sum_erase _ _ (mem_univ z)]
      simp only [hβ, ite_true, zero_smul, zero_add]
      rw [eq_neg_of_add_eq_zero_left e, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [ifNeg (ne_of_mem_erase hk), neg_smul]
    have hβsum : ∑ k, β k = 1 := by
      have e := hv.2
      rw [← add_sum_erase _ _ (mem_univ z), hvz] at e
      rw [← add_sum_erase _ _ (mem_univ z)]
      simp only [hβ, ite_true, zero_add]
      rw [sum_congr rfl fun k hk => ifNeg (ne_of_mem_erase hk), sum_neg_distrib]; linarith
    have hsupp : ∀ k, β k ≠ 0 → k ≠ z ∧ k ≠ z' := fun k hk =>
      ⟨fun e => hk (by simp [hβ, e]), fun e => hk (by rw [e]; exact hβz')⟩
    have hinner : ∀ a, a ≠ z → a ≠ z' → ⟪x z, x a⟫ = β a * (1 + α) - α := by
      intro a haz haz'
      rw [hxz, sum_inner]
      have : ∀ k, β k * ⟪x k, x a⟫ = β k * (if k = a then 1 else -α) := by
        intro k
        by_cases hk : β k = 0
        · simp [hk]
        · obtain ⟨hkz, hkz'⟩ := hsupp k hk
          split_ifs with hka
          · rw [hka, real_inner_self_eq_norm_sq, hB.unit a, one_pow]
          · rw [htight k a hkz hkz' haz haz' hka]
      simp only [real_inner_smul_left, this, mul_ite, mul_one]
      have e : ∑ k, β k * -α = -α := by rw [← sum_mul, hβsum]; ring
      rw [show (∑ k, if k = a then β k else β k * -α)
          = β a + α * β a + ∑ k, β k * -α by
        rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun k => β k * -α) (mem_univ a)]
        simp only [ite_true]
        rw [sum_congr rfl fun k hk => ifNeg (ne_of_mem_erase hk)]; ring, e]; ring
    have hβnn : ∀ a, 0 ≤ β a := by
      intro a
      by_cases haz : a = z
      · simp [hβ, haz]
      by_cases haz' : a = z'
      · rw [haz', hβz']
      have := hB.pair z a (Ne.symm haz)
      rw [hinner a haz haz'] at this
      nlinarith [hB.pos]
    have hsq : ∑ a, β a ^ 2 = 1 := by
      have e : ‖x z‖ ^ 2 = 1 := by rw [hB.unit z, one_pow]
      rw [← real_inner_self_eq_norm_sq] at e
      nth_rewrite 2 [hxz] at e
      rw [inner_sum] at e
      have : ∀ a, ⟪x z, β a • x a⟫ = β a * (β a * (1 + α) - α) := by
        intro a
        rw [real_inner_smul_right]
        by_cases ha : β a = 0
        · simp [ha]
        · obtain ⟨h1, h2⟩ := hsupp a ha; rw [hinner a h1 h2]
      simp only [this] at e
      have e2 : ∑ a, β a * (β a * (1 + α) - α) = (1 + α) * ∑ a, β a ^ 2 - α := by
        have h' : ∀ a, β a * (β a * (1 + α) - α) = (1 + α) * β a ^ 2 - α * β a := fun a => by
          ring
        simp only [h', sum_sub_distrib, ← mul_sum, hβsum, mul_one]
      rw [e2] at e
      have h3 : (1 + α) * (∑ a, β a ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · linarith [hB.pos]
      · linarith
    -- `β` is a unit vector of the standard basis
    have hle1 : ∀ a, β a ≤ 1 := fun a => by
      rw [← hβsum]; exact single_le_sum (fun k _ => hβnn k) (mem_univ a)
    have h01 : ∀ a, β a * (1 - β a) = 0 := by
      have hnn : ∀ a ∈ univ, 0 ≤ β a * (1 - β a) := fun a _ =>
        mul_nonneg (hβnn a) (by linarith [hle1 a])
      have : ∑ a, β a * (1 - β a) = 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hβsum, ← sq, hsq, sub_self]
      exact fun a => (sum_eq_zero_iff_of_nonneg hnn).mp this a (mem_univ a)
    obtain ⟨a, ha⟩ : ∃ a, β a = 1 := by
      by_contra h; push Not at h
      have : ∀ a, β a = 0 := fun a => by
        rcases mul_eq_zero.mp (h01 a) with e | e
        · exact e
        · exact absurd (by linarith) (h a)
      rw [sum_eq_zero fun a _ => this a] at hβsum; exact zero_ne_one hβsum
    have hothers : ∀ k, k ≠ a → β k = 0 := by
      intro k hk
      have := hβsum
      rw [← add_sum_erase _ _ (mem_univ a), ha] at this
      have h0 : ∑ j ∈ univ.erase a, β j = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun j _ => hβnn j).mp h0 k (mem_erase.mpr ⟨hk, mem_univ k⟩)
    have hxa : x z = x a := by
      rw [hxz, sum_eq_single a (fun k _ hk => by rw [hothers k hk, zero_smul]) (by simp), ha,
        one_smul]
    have haz : a ≠ z := fun e => by rw [e] at ha; simp [hβ] at ha
    exact haz (hinj hxa).symm
  · -- exactly one zero-degree point: the non-tight pairs among the others form a matching
    push Not at h2
    have hpos : ∀ i, i ≠ z → 0 < ∑ k, w i k := by
      intro i hi
      by_contra h; push Not at h
      exact h2 i hi (le_antisymm h (hdeg0 i))
    obtain ⟨p0, -, hp0⟩ := hV
    obtain ⟨hb0, a0, b0, hab0, ha0, hb0'⟩ := hp0 0
    obtain ⟨v, hv, hv0, hvz⟩ := hB.exists_V0_zero_at (hB.injPair_of_vertex hb0 hab0 ha0 hb0') z
    set c' : ι → ι → ℝ := fun i j => if i = j ∨ i = z ∨ j = z then 0 else coef x α i j with hc'
    have hc'nn : ∀ i j, 0 ≤ c' i j := fun i j => by
      simp only [hc']; split_ifs with h
      · exact le_rfl
      · push Not at h; exact hB.coef_nonneg h.1
    have hc'symm : ∀ i j, c' i j = c' j i := fun i j => by
      simp only [hc', coef_symm i j]
      by_cases h : i = j ∨ i = z ∨ j = z
      · have h' : j = i ∨ j = z ∨ i = z := by tauto
        rw [ifPos h, ifPos h']
      · have h' : ¬(j = i ∨ j = z ∨ i = z) := by tauto
        rw [ifNeg h, ifNeg h']
    have hrow : ∀ i, i ≠ z → ∑ j, c' i j < 1 + α := by
      intro i hiz
      have hi := hpos i hiz
      by_cases hex : ∃ j, c' i j ≠ 0
      · obtain ⟨j, hj⟩ := hex
        have hj' : ¬(i = j ∨ i = z ∨ j = z) := fun h => hj (by simp [hc', h])
        push Not at hj'
        have hcj : c' i j = coef x α i j := by simp [hc', hj'.1, hj'.2.1, hj'.2.2]
        have hwij : w i j = 0 := by
          by_contra hne; have := (hw.2.2.1 i j hne).2
          apply hj; simp [hc', hj'.1, hj'.2.1, hj'.2.2, coef, this]
        have honly : ∀ k, k ≠ j → c' i k = 0 := by
          intro k hkj
          by_contra hk
          have hk' : ¬(i = k ∨ i = z ∨ k = z) := fun h => hk (by simp [hc', h])
          push Not at hk'
          have hwik : w i k = 0 := by
            by_contra hne; have := (hw.2.2.1 i k hne).2
            apply hk; simp [hc', hk'.1, hk'.2.1, hk'.2.2, coef, this]
          exact no3 i hi (Ne.symm hj'.2.2) (Ne.symm hk'.2.2) hkj.symm (hnz i hi z hz0)
            (hcol_zero i j (Ne.symm hj'.1) hwij) (hcol_zero i k (Ne.symm hk'.1) hwik)
        rw [sum_eq_single j (fun k _ hk => honly k hk) (by simp), hcj]
        have := inner_lt_one_of_ne hB.unit hinj hj'.1
        simp only [coef]; linarith
      · push Not at hex; rw [sum_eq_zero fun j _ => hex j]; linarith [hB.pos]
    have hbf : bform x α v v = ∑ i, v i ^ 2 * (1 + α) + ∑ i, ∑ j, v i * v j * c' i j := by
      rw [bform_eq, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => v i * v j * c' i j)
        (mem_univ i)]
      simp only [hc', true_or, ite_true, mul_zero, hB.coef_self]
      rw [sum_congr rfl fun j hj => ?_]
      · ring
      · have hji := ne_of_mem_erase hj
        by_cases hz' : i = z ∨ j = z
        · rcases hz' with e | e
          · rw [e, hvz]; simp
          · rw [e, hvz]; simp
        · push Not at hz'; simp [Ne.symm hji, hz'.1, hz'.2]
    have hamgm : ∑ i, ∑ j, v i * v j * c' i j ≥ -∑ i, v i ^ 2 * ∑ j, c' i j := by
      have h1 : ∀ i j, v i * v j * c' i j ≥ -((v i ^ 2 + v j ^ 2) / 2 * c' i j) := fun i j => by
        nlinarith [sq_nonneg (v i + v j), hc'nn i j, mul_nonneg (sq_nonneg (v i + v j)) (hc'nn i j)]
      have h2 : ∑ i, ∑ j, (v i ^ 2 + v j ^ 2) / 2 * c' i j = ∑ i, v i ^ 2 * ∑ j, c' i j := by
        have e1 : ∑ i, ∑ j, v j ^ 2 * c' i j = ∑ i, ∑ j, v i ^ 2 * c' i j := by
          rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
            rw [hc'symm]
        rw [show (∑ i, v i ^ 2 * ∑ j, c' i j) = ∑ i, ∑ j, v i ^ 2 * c' i j from
          sum_congr rfl fun i _ => mul_sum _ _ _]
        have e3 : ∀ i, ∑ j, (v i ^ 2 + v j ^ 2) / 2 * c' i j
            = (∑ j, v i ^ 2 * c' i j + ∑ j, v j ^ 2 * c' i j) / 2 := fun i => by
          rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun j _ => by ring
        rw [sum_congr rfl fun i _ => e3 i, ← sum_div, sum_add_distrib, e1]; ring
      calc ∑ i, ∑ j, v i * v j * c' i j ≥ ∑ i, ∑ j, -((v i ^ 2 + v j ^ 2) / 2 * c' i j) :=
            sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
        _ = -∑ i, v i ^ 2 * ∑ j, c' i j := by
            rw [← h2, ← sum_neg_distrib]
            exact sum_congr rfl fun i _ => by rw [sum_neg_distrib]
    have h0 := bform_V0 (α := α) hv
    rw [hbf] at h0
    have hlow : 0 < ∑ i, v i ^ 2 * (1 + α - ∑ j, c' i j) := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (funext h)
      have hiz : i ≠ z := fun e => hi (e ▸ hvz)
      apply sum_pos' (fun k _ => ?_) ⟨i, mem_univ _, mul_pos (by positivity)
        (by linarith [hrow i hiz])⟩
      by_cases hkz : k = z
      · rw [hkz, hvz]; simp
      · exact mul_nonneg (sq_nonneg _) (by linarith [hrow k hkz])
    have : ∑ i, v i ^ 2 * (1 + α - ∑ j, c' i j)
        = ∑ i, v i ^ 2 * (1 + α) - ∑ i, v i ^ 2 * ∑ j, c' i j := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith

end SphericalRips
