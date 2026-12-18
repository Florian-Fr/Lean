module

public import TopComb.PLTop.Whitney.InjGeneric

@[expose] public section

/-!
# Generic injectivity of a two-parameter family of surfaces

The core of the injective Whitney move (`PLTop/Whitney/InjStatement.lean`) depends on the
endpoints `π = (c', c'')` of the `c`-rail near the cone apex: it is a family
`famW W₀ φ₁ φ₂ π b = W₀ b + φ₁ b • c' + φ₂ b • c''` of surfaces over a compact parameter set
`S ⊆ ℝ²`, affine in `π` with scalar coefficients. Two points `b ≠ b'` whose coefficients agree have
images differing by `W₀ b - W₀ b'`, independently of `π`; for the other pairs, equality of the
images is one linear condition of codimension `d` on `π ∈ ℝ^d × ℝ^d`, so for `4 + d < 2d` the bad
parameters form a set of dimension `≤ 4 + d` (a Lipschitz graph over the pairs and the other
parameter).

`exists_bad_injOn`: if `W₀`, `φ₁`, `φ₂` are Lipschitz on `S` and `W₀` separates the pairs with
equal coefficients, then for every `R` the parameters `π` with `‖π‖ ≤ R` outside a set of Hausdorff
dimension `≤ 4 + d` give injective surfaces. Combined with the other genericity conditions it is
used through `dense_compl_of_dimH_lt_finrank`.
-/

noncomputable section

open Set Filter Topology Module Metric
open scoped NNReal ENNReal

namespace TopComb

namespace InjMove

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The surface `b ↦ W₀ b + φ₁ b • π.1 + φ₂ b • π.2` of the family. -/
def famW (W₀ : ℝ × ℝ → V) (φ₁ φ₂ : ℝ × ℝ → ℝ) (π : V × V) (b : ℝ × ℝ) : V :=
  W₀ b + φ₁ b • π.1 + φ₂ b • π.2

/-- A continuous positive function on a compact set has a positive lower bound. -/
theorem exists_pos_le_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => isMinOn_iff.1 hmin x hx⟩

theorem dist_fst_le' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X × Y) :
    dist x.1 x'.1 ≤ dist x x' := (le_max_left _ _).trans_eq Prod.dist_eq.symm

theorem dist_snd_le' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (x x' : X × Y) :
    dist x.2 x'.2 ≤ dist x x' := (le_max_right _ _).trans_eq Prod.dist_eq.symm

/-- Differences over pairs of a Lipschitz map are Lipschitz. -/
theorem lipschitzOnWith_pair_sub {E : Type*} [NormedAddCommGroup E] {S : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → E} {L : ℝ≥0} (hf : LipschitzOnWith L f S) :
    LipschitzOnWith (2 * L) (fun x : (ℝ × ℝ) × (ℝ × ℝ) => f x.1 - f x.2) (S ×ˢ S) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => ?_
  rw [dist_eq_norm, show f x.1 - f x.2 - (f x'.1 - f x'.2) = (f x.1 - f x'.1) - (f x.2 - f x'.2)
    by abel]
  have h1 := hf.dist_le_mul x.1 hx.1 x'.1 hx'.1
  have h2 := hf.dist_le_mul x.2 hx.2 x'.2 hx'.2
  rw [dist_eq_norm] at h1 h2
  have d1 : dist x.1 x'.1 ≤ dist x x' := dist_fst_le' x x'
  have d2 : dist x.2 x'.2 ≤ dist x x' := dist_snd_le' x x'
  have hL : (0 : ℝ) ≤ L := L.2
  push_cast
  calc ‖(f x.1 - f x'.1) - (f x.2 - f x'.2)‖ ≤ ‖f x.1 - f x'.1‖ + ‖f x.2 - f x'.2‖ :=
        norm_sub_le _ _
    _ ≤ L * dist x x' + L * dist x x' := by gcongr <;> nlinarith
    _ = 2 * L * dist x x' := by ring

variable [FiniteDimensional ℝ V]

/-- **The bad parameters of a set of pairs.** If on a set `A` of pairs the first coefficient
difference `a` is bounded away from `0`, the parameters `π` with `Δ x + a x • π.1 + c x • π.2 = 0`
for some `x ∈ A` form a Lipschitz graph over `A × V`, of Hausdorff dimension `≤ 4 + d`. -/
theorem dimH_bad_le {S : Set (ℝ × ℝ)} (hS : IsCompact S) {Δ : (ℝ × ℝ) × (ℝ × ℝ) → V}
    {a c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {L : ℝ≥0} (hΔ : LipschitzOnWith L Δ (S ×ˢ S))
    (ha : LipschitzOnWith L a (S ×ˢ S)) (hc : LipschitzOnWith L c (S ×ˢ S))
    {A : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hAS : A ⊆ S ×ˢ S) {η : ℝ} (hη : 0 < η)
    (hA : ∀ x ∈ A, η ≤ |a x|) :
    dimH {π : V × V | ∃ x ∈ A, Δ x + a x • π.1 + c x • π.2 = 0} ≤ (4 + finrank ℝ V : ℕ) := by
  have hSS : IsCompact (S ×ˢ S) := hS.prod hS
  obtain ⟨MΔ, hMΔ⟩ := hSS.exists_bound_of_continuousOn hΔ.continuousOn
  obtain ⟨Mc, hMc⟩ := hSS.exists_bound_of_continuousOn hc.continuousOn
  set g : ((ℝ × ℝ) × (ℝ × ℝ)) × V → V × V :=
    fun z => (-(a z.1)⁻¹ • (Δ z.1 + c z.1 • z.2), z.2) with hg
  have hsub : {π : V × V | ∃ x ∈ A, Δ x + a x • π.1 + c x • π.2 = 0} ⊆ g '' (A ×ˢ univ) := by
    rintro π ⟨x, hx, he⟩
    refine ⟨(x, π.2), ⟨hx, mem_univ _⟩, ?_⟩
    have ha0 : a x ≠ 0 := fun h0 => by have := hA x hx; rw [h0, abs_zero] at this; linarith
    have e1 : a x • π.1 = -(Δ x + c x • π.2) := by
      rw [← sub_eq_zero, sub_neg_eq_add]; rw [← he]; abel
    refine Prod.ext ?_ rfl
    show -(a x)⁻¹ • (Δ x + c x • π.2) = π.1
    rw [neg_smul, ← smul_neg, ← e1, smul_smul, inv_mul_cancel₀ ha0, one_smul]
  refine (dimH_mono hsub).trans ((dimH_image_le_of_locally_lipschitzOn fun z hz => ?_).trans ?_)
  · -- `g` is Lipschitz near each point
    have hL : (0 : ℝ) ≤ L := L.2
    have hMΔ0 : 0 ≤ MΔ := by
      obtain ⟨x, hx⟩ : (S ×ˢ S).Nonempty := ⟨z.1, hAS hz.1⟩
      exact (norm_nonneg _).trans (hMΔ x hx)
    have hMc0 : 0 ≤ Mc := by
      exact (norm_nonneg _).trans (hMc z.1 (hAS hz.1))
    set Y := ‖z.2‖ + 1 with hY
    set C : ℝ := L * (MΔ + Mc * Y) / η ^ 2 + (L + L * Y + Mc) / η + 1 with hC
    have hC0 : 0 ≤ C := by positivity
    refine ⟨C.toNNReal, A ×ˢ ball z.2 1, ?_, LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_⟩
    · refine mem_nhdsWithin.2 ⟨univ ×ˢ ball z.2 1, isOpen_univ.prod isOpen_ball,
        ⟨mem_univ _, mem_ball_self one_pos⟩, fun w hw => ⟨hw.2.1, hw.1.2⟩⟩
    obtain ⟨hwA, hwb⟩ := hw
    obtain ⟨hwA', hwb'⟩ := hw'
    rw [Real.coe_toNNReal _ hC0]
    set D := dist w w' with hD
    have hD1 : dist w.1 w'.1 ≤ D := dist_fst_le' w w'
    have hD2 : ‖w.2 - w'.2‖ ≤ D := by rw [← dist_eq_norm]; exact dist_snd_le' w w'
    have hy : ‖w.2‖ ≤ Y := by
      have := norm_le_norm_add_norm_sub' w.2 z.2
      rw [mem_ball, dist_eq_norm] at hwb
      linarith
    have hy' : ‖w'.2‖ ≤ Y := by
      have := norm_le_norm_add_norm_sub' w'.2 z.2
      rw [mem_ball, dist_eq_norm] at hwb'
      linarith
    have hS1 := hAS hwA
    have hS2 := hAS hwA'
    have ha1 := hA _ hwA
    have ha2 := hA _ hwA'
    have hpos1 : 0 < |a w.1| := hη.trans_le ha1
    have hpos2 : 0 < |a w'.1| := hη.trans_le ha2
    -- the pieces
    set u := Δ w.1 + c w.1 • w.2 with hu
    set u' := Δ w'.1 + c w'.1 • w'.2 with hu'
    have hnu : ‖u‖ ≤ MΔ + Mc * Y := by
      refine (norm_add_le _ _).trans (add_le_add (hMΔ _ hS1) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by rw [← Real.norm_eq_abs]; exact hMc _ hS1) hy (norm_nonneg _) hMc0
    have hΔd : ‖Δ w.1 - Δ w'.1‖ ≤ L * D := by
      rw [← dist_eq_norm]
      exact (hΔ.dist_le_mul _ hS1 _ hS2).trans (mul_le_mul_of_nonneg_left hD1 hL)
    have had : |a w.1 - a w'.1| ≤ L * D := by
      rw [← Real.dist_eq]
      exact (ha.dist_le_mul _ hS1 _ hS2).trans (mul_le_mul_of_nonneg_left hD1 hL)
    have hcd : |c w.1 - c w'.1| ≤ L * D := by
      rw [← Real.dist_eq]
      exact (hc.dist_le_mul _ hS1 _ hS2).trans (mul_le_mul_of_nonneg_left hD1 hL)
    have hc' : |c w'.1| ≤ Mc := by rw [← Real.norm_eq_abs]; exact hMc _ hS2
    have hud : ‖u - u'‖ ≤ (L + L * Y + Mc) * D := by
      have e : u - u' = (Δ w.1 - Δ w'.1) + ((c w.1 - c w'.1) • w.2 + c w'.1 • (w.2 - w'.2)) := by
        rw [hu, hu', smul_sub, sub_smul]; abel
      rw [e]
      have hB : ‖(c w.1 - c w'.1) • w.2‖ ≤ L * D * Y := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hcd hy (norm_nonneg _) (by positivity)
      have hC' : ‖c w'.1 • (w.2 - w'.2)‖ ≤ Mc * D := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hc' hD2 (norm_nonneg _) hMc0
      calc _ ≤ ‖Δ w.1 - Δ w'.1‖ + ‖(c w.1 - c w'.1) • w.2 + c w'.1 • (w.2 - w'.2)‖ :=
            norm_add_le _ _
        _ ≤ L * D + (L * D * Y + Mc * D) :=
            add_le_add hΔd ((norm_add_le _ _).trans (add_le_add hB hC'))
        _ = (L + L * Y + Mc) * D := by ring
    have hk : |(a w'.1)⁻¹ - (a w.1)⁻¹| ≤ L * D / η ^ 2 := by
      have hne1 : a w.1 ≠ 0 := abs_pos.1 hpos1
      have hne2 : a w'.1 ≠ 0 := abs_pos.1 hpos2
      rw [inv_sub_inv hne2 hne1, abs_div, abs_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      have hηη : η ^ 2 ≤ |a w'.1| * |a w.1| := by
        rw [sq]; exact mul_le_mul ha2 ha1 hη.le (abs_nonneg _)
      exact mul_le_mul had hηη (by positivity) (by positivity)
    have hk' : |(a w'.1)⁻¹| ≤ 1 / η := by
      rw [abs_inv, one_div]; exact inv_anti₀ hη ha2
    have h1 : ‖-(a w.1)⁻¹ • u - -(a w'.1)⁻¹ • u'‖ ≤ (C - 1) * D := by
      have e : -(a w.1)⁻¹ • u - -(a w'.1)⁻¹ • u' =
          ((a w'.1)⁻¹ - (a w.1)⁻¹) • u + (a w'.1)⁻¹ • (u' - u) := by
        simp only [neg_smul, sub_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_sub_rev u' u]
      have t1 : |(a w'.1)⁻¹ - (a w.1)⁻¹| * ‖u‖ ≤ L * D / η ^ 2 * (MΔ + Mc * Y) :=
        mul_le_mul hk hnu (norm_nonneg _) (by positivity)
      have t2 : |(a w'.1)⁻¹| * ‖u - u'‖ ≤ 1 / η * ((L + L * Y + Mc) * D) :=
        mul_le_mul hk' hud (norm_nonneg _) (by positivity)
      have : L * D / η ^ 2 * (MΔ + Mc * Y) + 1 / η * ((L + L * Y + Mc) * D) = (C - 1) * D := by
        rw [hC]; field_simp; ring
      linarith
    have hD0 : 0 ≤ D := dist_nonneg
    rw [Prod.dist_eq]
    change max (dist (-(a w.1)⁻¹ • u) (-(a w'.1)⁻¹ • u')) (dist w.2 w'.2) ≤ C * D
    rw [dist_eq_norm, dist_eq_norm]
    refine max_le (h1.trans (by nlinarith)) (hD2.trans ?_)
    have h0 : 0 ≤ (L : ℝ) * (MΔ + Mc * Y) / η ^ 2 + (L + L * Y + Mc) / η := by positivity
    have : 1 ≤ C := by rw [hC]; linarith
    nlinarith
  · calc dimH (A ×ˢ (univ : Set V)) ≤ dimH (univ : Set (((ℝ × ℝ) × (ℝ × ℝ)) × V)) :=
          dimH_mono (subset_univ _)
      _ = (finrank ℝ (((ℝ × ℝ) × (ℝ × ℝ)) × V) : ℝ≥0∞) := Real.dimH_univ_eq_finrank _
      _ = ((4 + finrank ℝ V : ℕ) : ℝ≥0∞) := by
          congr 1
          simp only [Module.finrank_prod, Module.finrank_self]

/-- **Generic injectivity of the family.** Let `W₀`, `φ₁`, `φ₂` be Lipschitz on a compact
`S ⊆ ℝ²`, and let `W₀` separate the pairs of distinct points of `S` with equal coefficients. Then
for every `R` there is a set `B` of parameters, of Hausdorff dimension `≤ 4 + d`, such that every
`π ∉ B` with `‖π‖ ≤ R` gives a surface `famW W₀ φ₁ φ₂ π` injective on `S`. -/
theorem exists_bad_injOn {S : Set (ℝ × ℝ)} (hS : IsCompact S) {W₀ : ℝ × ℝ → V}
    {φ₁ φ₂ : ℝ × ℝ → ℝ} {L : ℝ≥0} (hW : LipschitzOnWith L W₀ S)
    (h1 : LipschitzOnWith L φ₁ S) (h2 : LipschitzOnWith L φ₂ S)
    (hsep : ∀ b ∈ S, ∀ b' ∈ S, b ≠ b' → φ₁ b = φ₁ b' → φ₂ b = φ₂ b' → W₀ b ≠ W₀ b')
    (R : ℝ) :
    ∃ B : Set (V × V), dimH B ≤ (4 + finrank ℝ V : ℕ) ∧
      ∀ π : V × V, ‖π‖ ≤ R → π ∉ B → InjOn (famW W₀ φ₁ φ₂ π) S := by
  classical
  set Δ : (ℝ × ℝ) × (ℝ × ℝ) → V := fun x => W₀ x.1 - W₀ x.2 with hΔ
  set a : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => φ₁ x.1 - φ₁ x.2 with ha
  set c : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => φ₂ x.1 - φ₂ x.2 with hc
  have hΔL := lipschitzOnWith_pair_sub hW
  have haL := lipschitzOnWith_pair_sub h1
  have hcL := lipschitzOnWith_pair_sub h2
  have hSS : IsCompact (S ×ˢ S) := hS.prod hS
  set P : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    fun n => (S ×ˢ S) ∩ {x | 1 / ((n : ℝ) + 1) ≤ dist x.1 x.2} with hP
  have hPc : ∀ n, IsCompact (P n) := fun n =>
    hSS.inter_right (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hPS : ∀ n, P n ⊆ S ×ˢ S := fun n => inter_subset_left
  -- pairs with small coefficient differences
  have hsmall : ∀ n, ∃ η > 0, ∀ x ∈ P n, |a x| < η → |c x| < η → ∀ π : V × V, ‖π‖ ≤ R →
      Δ x + a x • π.1 + c x • π.2 ≠ 0 := by
    intro n
    have hdist : ∀ x ∈ P n, x.1 ≠ x.2 := fun x hx h0 => by
      have : 1 / ((n : ℝ) + 1) ≤ dist x.1 x.2 := hx.2
      rw [h0, dist_self] at this
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    set Q := P n ∩ (fun x => (a x, c x)) ⁻¹' {(0, 0)} with hQ
    have hQc : IsCompact Q := (hPc n).of_isClosed_subset
      ((haL.continuousOn.prodMk hcL.continuousOn).mono (hPS n) |>.preimage_isClosed_of_isClosed
        (hPc n).isClosed isClosed_singleton) inter_subset_left
    obtain ⟨m, hm, hmQ⟩ := exists_pos_le_of_isCompact hQc (f := fun x => ‖Δ x‖)
      (hΔL.continuousOn.norm.mono (inter_subset_left.trans (hPS n))) (by
        rintro x ⟨hxP, hx0⟩
        simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at hx0
        refine norm_pos_iff.2 (sub_ne_zero.2 (hsep _ (hPS n hxP).1 _ (hPS n hxP).2 (hdist x hxP)
          (sub_eq_zero.1 hx0.1) (sub_eq_zero.1 hx0.2))))
    set T := P n ∩ (fun x => ‖Δ x‖) ⁻¹' Iic (m / 2) with hT
    have hTc : IsCompact T := (hPc n).of_isClosed_subset
      ((hΔL.continuousOn.norm.mono (hPS n)).preimage_isClosed_of_isClosed (hPc n).isClosed
        isClosed_Iic) inter_subset_left
    obtain ⟨η', hη', hη'T⟩ := exists_pos_le_of_isCompact hTc (f := fun x => max |a x| |c x|)
      ((ContinuousOn.sup (continuous_abs.comp_continuousOn haL.continuousOn)
        (continuous_abs.comp_continuousOn hcL.continuousOn)).mono (inter_subset_left.trans (hPS n)))
      (by
        rintro x ⟨hxP, hxm⟩
        simp only [mem_preimage, mem_Iic] at hxm
        by_contra hle
        push Not at hle
        have ha0 : a x = 0 := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hle)
          (abs_nonneg _))
        have hc0 : c x = 0 := abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle)
          (abs_nonneg _))
        have := hmQ x ⟨hxP, by simp [ha0, hc0]⟩
        linarith)
    refine ⟨min η' (m / (8 * (|R| + 1))), lt_min hη' (by positivity), fun x hx hax hcx π hπ => ?_⟩
    have hxT : x ∉ T := fun hxT => by
      have := hη'T x hxT
      have : max |a x| |c x| < η' := max_lt (hax.trans_le (min_le_left _ _))
        (hcx.trans_le (min_le_left _ _))
      linarith
    have hΔx : m / 2 < ‖Δ x‖ := by
      by_contra hle; push Not at hle; exact hxT ⟨hx, hle⟩
    have hR : ‖π.1‖ ≤ |R| ∧ ‖π.2‖ ≤ |R| :=
      ⟨(norm_fst_le π).trans (hπ.trans (le_abs_self R)),
        (norm_snd_le π).trans (hπ.trans (le_abs_self R))⟩
    have hηm : min η' (m / (8 * (|R| + 1))) * (|R| + 1) ≤ m / 8 := by
      have := min_le_right η' (m / (8 * (|R| + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    intro he
    have hb : ‖a x • π.1 + c x • π.2‖ ≤ m / 4 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      have e1 : |a x| * ‖π.1‖ ≤ min η' (m / (8 * (|R| + 1))) * (|R| + 1) :=
        mul_le_mul hax.le (hR.1.trans (by linarith)) (norm_nonneg _) (by positivity)
      have e2 : |c x| * ‖π.2‖ ≤ min η' (m / (8 * (|R| + 1))) * (|R| + 1) :=
        mul_le_mul hcx.le (hR.2.trans (by linarith)) (norm_nonneg _) (by positivity)
      linarith
    have : Δ x = -(a x • π.1 + c x • π.2) := by
      rw [← sub_eq_zero, sub_neg_eq_add, ← add_assoc]; exact he
    rw [this, norm_neg] at hΔx
    linarith
  choose η hη hηP using hsmall
  set A₁ : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun n => P n ∩ {x | η n ≤ |a x|} with hA₁
  set A₂ : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun n => P n ∩ {x | η n ≤ |c x|} with hA₂
  set B₁ : ℕ → Set (V × V) :=
    fun n => {π | ∃ x ∈ A₁ n, Δ x + a x • π.1 + c x • π.2 = 0} with hB₁
  set B₂ : ℕ → Set (V × V) :=
    fun n => {π | ∃ x ∈ A₂ n, Δ x + c x • π.1 + a x • π.2 = 0} with hB₂
  refine ⟨⋃ n, (B₁ n ∪ Prod.swap '' B₂ n), ?_, fun π hπ hB => ?_⟩
  · rw [dimH_iUnion]
    refine iSup_le fun n => ?_
    rw [dimH_union]
    refine max_le (dimH_bad_le hS hΔL haL hcL (fun x hx => hPS n hx.1) (hη n) fun x hx => hx.2) ?_
    refine (dimH_image_le_of_locally_lipschitzOn fun z _ => ⟨1, univ, univ_mem' fun _ => trivial,
      LipschitzOnWith.of_dist_le_mul fun w _ w' _ => ?_⟩).trans ?_
    · rw [Prod.dist_eq, Prod.dist_eq, NNReal.coe_one, one_mul]
      exact le_of_eq (max_comm _ _)
    · exact dimH_bad_le hS hΔL hcL haL (fun x hx => hPS n hx.1) (hη n) fun x hx => hx.2
  · intro b hb b' hb' he
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
    have hxP : (b, b') ∈ P n := ⟨⟨hb, hb'⟩, hn.le⟩
    have heq : Δ (b, b') + a (b, b') • π.1 + c (b, b') • π.2 = 0 := by
      simp only [hΔ, ha, hc, sub_smul]
      have := sub_eq_zero.2 he
      rw [← this]; simp only [famW]; abel
    by_cases h1n : η n ≤ |a (b, b')|
    · exact hB (mem_iUnion.2 ⟨n, Or.inl ⟨(b, b'), ⟨hxP, h1n⟩, heq⟩⟩)
    by_cases h2n : η n ≤ |c (b, b')|
    · refine hB (mem_iUnion.2 ⟨n, Or.inr ⟨π.swap, ⟨(b, b'), ⟨hxP, h2n⟩, ?_⟩, Prod.swap_swap π⟩⟩)
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [← heq]; abel
    push Not at h1n h2n
    exact hηP n _ hxP h1n h2n π hπ heq

end InjMove

end TopComb
