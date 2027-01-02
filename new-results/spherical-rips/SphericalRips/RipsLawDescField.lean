import SphericalRips.RipsMWStep

/-!
# Descent in the balanced law spaces, I: stationary values and ascent fields on a condition

The input of the descent of Proposition
`prop:descent` of the manuscript restricted to the labeled configurations in a set `K` of
`N`-tuples (in the application, the tuples of diameter at most `b` with full positive span and
property `C`). The hypothesis of `prop:descent` only excludes stationary configurations *with
property `C` and full positive span*, so the fixed-label ascent field of `RipsMWField`
(`exists_ascentField`) has to be built from the Gordan alternative on `K` only.

* `StationaryOn n N K D`: some `N`-label configuration in `K` of diameter `D` carries a nonzero
  equilibrium stress (the stress form `eq:stress`, (MW2)); `StressedCosOn`;
* `isClosed_stressedCosOn`: for closed `K` the stressed values are closed, hence a
  non-stationary band has room below it (`exists_room_below_on`, `exists_room_below_Icc_on`);
* `exists_ascentField_on`: for closed, relabeling-invariant `K` and no stationary value on `K`
  in `[a, b]`, an `S_N`-equivariant Lipschitz tangent field ascending uniformly on the
  near-tight pairs of every tuple of `K` with diameter in `[a, b]`.

The proofs follow `RipsMWGordan` and `RipsMWField`, with the compact band replaced by its
intersection with `K`.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips.Law

/-! ## Stationary values on a set of configurations -/

section Stationary

variable {n N : ℕ}

/-- `D ∈ (0, π)` is an *`N`-label stationary diameter on `K`*: some unit tuple in `K` with all
pair inner products at least `cos D` carries a nonzero equilibrium stress at `cos D`. -/
def StationaryOn (n N : ℕ) (K : Set (Fin N → Eu (n + 1))) (D : ℝ) : Prop :=
  0 < D ∧ D < π ∧
    ∃ x ∈ K, IsUnit x ∧ PairBound x (-cos D) ∧ ∃ w, IsStress x (-cos D) w ∧ w ≠ 0

/-- The stressed values `c` of configurations in `K`. -/
def StressedCosOn (n N : ℕ) (K : Set (Fin N → Eu (n + 1))) : Set ℝ :=
  {c | ∃ x ∈ K, IsUnit x ∧ PairBound x (-c) ∧ ∃ w, IsStress x (-c) w ∧ w ≠ 0}

theorem stationaryOn_iff {K : Set (Fin N → Eu (n + 1))} {D : ℝ} :
    StationaryOn n N K D ↔ 0 < D ∧ D < π ∧ cos D ∈ StressedCosOn n N K := Iff.rfl

theorem StationaryOn.stationaryN {K : Set (Fin N → Eu (n + 1))} {D : ℝ}
    (h : StationaryOn n N K D) : StationaryN n N D := by
  obtain ⟨h0, hπ, x, -, hx, hb, w, hw, hw0⟩ := h
  exact ⟨h0, hπ, x, hx, hb, w, hw, hw0⟩

theorem StationaryOn.mono {K K' : Set (Fin N → Eu (n + 1))} {D : ℝ}
    (h : StationaryOn n N K D) (hK : K ⊆ K') : StationaryOn n N K' D := by
  obtain ⟨h0, hπ, x, hxK, hx, hb, w, hw, hw0⟩ := h
  exact ⟨h0, hπ, x, hK hxK, hx, hb, w, hw, hw0⟩

/-- The compact set of normalized stressed configurations (as in `RipsMWGordan`). -/
private def stressedDataL (n N : ℕ) :
    Set (ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ)) :=
  {z | z.1 ∈ Set.Icc (-1) 1 ∧ (∀ i, ‖z.2.1 i‖ = 1) ∧
    (∀ i j, z.1 ≤ ⟪z.2.1 i, z.2.1 j⟫ ∨ i = j) ∧ (∀ i j, z.2.2 i j = z.2.2 j i) ∧
    (∀ i j, 0 ≤ z.2.2 i j) ∧ (∀ i, z.2.2 i i = 0) ∧
    (∀ i j, z.2.2 i j * (⟪z.2.1 i, z.2.1 j⟫ - z.1) = 0) ∧
    (∀ i, ∑ j, z.2.2 i j • z.2.1 j = (z.1 * ∑ j, z.2.2 i j) • z.2.1 i) ∧
    ∑ i, ∑ j, z.2.2 i j = 1}

private theorem isClosed_stressedDataL (n N : ℕ) : IsClosed (stressedDataL n N) := by
  have hc1 : Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.1 :=
    continuous_fst
  have hx : ∀ i, Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.2.1 i :=
    fun i => (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hw : ∀ i j,
      Continuous fun z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) => z.2.2 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp
      (continuous_snd.comp continuous_snd))
  simp only [stressedDataL, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))))))
  · exact isClosed_Icc.preimage hc1
  · exact isClosed_iInter fun i => isClosed_eq (hx i).norm continuous_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_le hc1 ((hx i).inner (hx j))).union isClosed_const
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hw i j) (hw j i)
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const (hw i j)
  · exact isClosed_iInter fun i => isClosed_eq (hw i i) continuous_const
  · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ continuous_const
    exact (hw i j).mul (((hx i).inner (hx j)).sub hc1)
  · refine isClosed_iInter fun i => isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun j _ => (hw i j).smul (hx j)
    · exact (hc1.mul (continuous_finsetSum _ fun j _ => hw i j)).smul (hx i)
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hw i j)
      continuous_const

private theorem isCompact_stressedDataL (n N : ℕ) : IsCompact (stressedDataL n N) := by
  refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    ((isCompact_closedBall (0 : Fin N → Eu (n + 1)) 1).prod
      (isCompact_closedBall (0 : Fin N → Fin N → ℝ) 1))) (isClosed_stressedDataL n N) ?_
  rintro ⟨c, x, w⟩ ⟨hc, hx, -, -, hw0, -, -, -, hsum⟩
  refine ⟨hc, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hx i).le
  · rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i j)]
    calc w i j ≤ ∑ j', w i j' := single_le_sum (fun j' _ => hw0 i j') (mem_univ j)
      _ ≤ ∑ i', ∑ j', w i' j' :=
          single_le_sum (f := fun i' => ∑ j', w i' j')
            (fun i' _ => sum_nonneg fun j' _ => hw0 i' j') (mem_univ i)
      _ = 1 := hsum

private theorem stressedCosOn_eq_image (K : Set (Fin N → Eu (n + 1))) :
    StressedCosOn n N K = Prod.fst '' (stressedDataL n N ∩ {z | z.2.1 ∈ K}) := by
  ext c
  constructor
  · rintro ⟨x, hxK, hx, hb, w, ⟨hs, hn, hsupp, heq⟩, hw0⟩
    obtain ⟨i₀, j₀, hij⟩ : ∃ i j, w i j ≠ 0 := by
      by_contra h; push Not at h; exact hw0 (funext fun i => funext fun j => h i j)
    obtain ⟨hne₀, hin₀⟩ := hsupp i₀ j₀ hij
    rw [neg_neg] at hin₀
    have hcle : c ∈ Set.Icc (-1) 1 := by
      have := abs_real_inner_le_norm (x i₀) (x j₀)
      rw [hx i₀, hx j₀, mul_one, hin₀] at this
      exact abs_le.1 this
    set s := ∑ i, ∑ j, w i j with hsdef
    have hspos : 0 < s := by
      have h1 : 0 < w i₀ j₀ := lt_of_le_of_ne (hn _ _) (Ne.symm hij)
      calc 0 < w i₀ j₀ := h1
        _ ≤ ∑ j, w i₀ j := single_le_sum (fun j _ => hn i₀ j) (mem_univ j₀)
        _ ≤ s := single_le_sum (f := fun i => ∑ j, w i j)
            (fun i _ => sum_nonneg fun j _ => hn i j) (mem_univ i₀)
    refine ⟨(c, x, fun i j => s⁻¹ * w i j), ⟨⟨hcle, hx, fun i j => ?_,
      fun i j => by simp only [hs i j], fun i j => mul_nonneg (inv_nonneg.2 hspos.le) (hn i j),
      fun i => ?_, fun i j => ?_, fun i => ?_, ?_⟩, hxK⟩, rfl⟩
    · by_cases h : i = j
      · exact Or.inr h
      · left; have := hb i j h; rwa [neg_neg] at this
    · by_contra h
      have h' : w i i ≠ 0 := fun h0 => h (by simp [h0])
      exact (hsupp i i h').1 rfl
    · by_cases h : w i j = 0
      · simp [h]
      · rw [(hsupp i j h).2, neg_neg, sub_self, mul_zero]
    · simp only [mul_smul, ← smul_sum, heq i, neg_neg, ← mul_sum]
      simp only [smul_smul]; congr 1; ring
    · simp only [← mul_sum]; exact inv_mul_cancel₀ hspos.ne'
  · rintro ⟨⟨c', x, w⟩, ⟨⟨-, hx, hb, hs, hn, hdiag, hprod, heq, hsum⟩, hxK⟩, rfl⟩
    refine ⟨x, hxK, hx, fun i j hij => ?_, w, ⟨hs, hn, fun i j h => ?_, fun i => ?_⟩, ?_⟩
    · rw [neg_neg]; exact (hb i j).resolve_right hij
    · refine ⟨fun hij => h (hij ▸ hdiag i), ?_⟩
      have := hprod i j
      rw [neg_neg]
      have := (mul_eq_zero.1 this).resolve_left h
      linarith
    · rw [neg_neg]; exact heq i
    · intro h; simp [h] at hsum

/-- **Closedness of the stressed values on a closed set of configurations.** -/
theorem isClosed_stressedCosOn {K : Set (Fin N → Eu (n + 1))} (hK : IsClosed K) :
    IsClosed (StressedCosOn n N K) := by
  rw [stressedCosOn_eq_image]
  have hc : IsClosed {z : ℝ × (Fin N → Eu (n + 1)) × (Fin N → Fin N → ℝ) | z.2.1 ∈ K} :=
    hK.preimage (continuous_fst.comp continuous_snd)
  exact (((isCompact_stressedDataL n N).inter_right hc).image continuous_fst).isClosed

/-- **Room below a non-stationary value** (on a closed set `K`). -/
theorem exists_room_below_on {K : Set (Fin N → Eu (n + 1))} (hK : IsClosed K) {a : ℝ}
    (h0 : 0 < a) (hπ : a < π) (ha : ¬ StationaryOn n N K a) :
    ∃ a', 0 < a' ∧ a' < a ∧ ∀ D, a' ≤ D → D < a → ¬ StationaryOn n N K D := by
  have hnot : a ∈ {D : ℝ | cos D ∈ StressedCosOn n N K}ᶜ := fun h => ha ⟨h0, hπ, h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((isClosed_stressedCosOn hK).preimage continuous_cos).isOpen_compl a hnot
  refine ⟨max (a - ε / 2) (a / 2), lt_max_of_lt_right (by linarith),
    max_lt (by linarith) (by linarith), fun D hD1 hD2 hD => ?_⟩
  have hmem : D ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (a - ε / 2) (a / 2)]
  exact hball hmem hD.2.2

/-- Closed form of the room below (on a closed set `K`). -/
theorem exists_room_below_Icc_on {K : Set (Fin N → Eu (n + 1))} (hK : IsClosed K) {a b : ℝ}
    (h0 : 0 < a) (hab : a ≤ b) (hb : b < π)
    (h : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D) :
    ∃ a', 0 < a' ∧ a' < a ∧ ∀ D, a' ≤ D → D ≤ b → ¬ StationaryOn n N K D := by
  obtain ⟨a', h0', ha', hroom⟩ :=
    exists_room_below_on hK h0 (hab.trans_lt hb) (h a le_rfl hab)
  refine ⟨a', h0', ha', fun D hD1 hD2 => ?_⟩
  rcases lt_or_ge D a with hDa | hDa
  · exact hroom D hD1 hDa
  · exact h D hDa hD2

end Stationary

/-! ## Local ascent directions on `K` -/

section Local

variable {n N : ℕ}

/-- **Local ascent on `K`** (from the Gordan alternative): at every tuple of `K` of diameter in
a band `[a, b]` without stationary values on `K`, some fixed variation is, after tangential
projection, uniformly ascending on the `η`-near-tight pairs of all tuples in a ball. -/
theorem local_ascent_on {K : Set (Fin N → Eu (n + 1))} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < π) (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D)
    (x : Fin N → Eu (n + 1)) :
    ∃ v : Fin N → Eu (n + 1), ∃ η > 0, ∃ σ > 0, ∃ r > 0, x ∈ DiamBand n N a b ∩ K →
      ∀ y ∈ Metric.ball x r, ∀ i j, NearTight y η i j → σ < pairVar y (tproj y v) i j := by
  classical
  by_cases hK : x ∈ DiamBand n N a b ∩ K
  swap
  · exact ⟨0, 1, one_pos, 1, one_pos, 1, one_pos, fun h => absurd h hK⟩
  obtain ⟨⟨hx, hb1, ha1⟩, hxK⟩ := hK
  set c := minIn x with hc
  have hc1 : c < 1 := ha1.trans_lt (cos_lt_one_of_pos ha (hab.trans hb.le))
  have hcm1 : -1 < c := (neg_one_lt_cos_of_lt_pi (ha.le.trans hab) hb).trans_le hb1
  have hns : ∀ w, IsStress x (-c) w → w = 0 := by
    intro w hw
    by_contra hw0
    set D := arccos c
    have hcosD : cos D = c := cos_arccos hcm1.le hc1.le
    have haD : a ≤ D := by
      have := arccos_le_arccos ha1
      rwa [arccos_cos (ha.le) (hab.trans hb.le)] at this
    have hDb : D ≤ b := by
      have := arccos_le_arccos hb1
      rwa [arccos_cos (ha.le.trans hab) hb.le] at this
    refine hst D haD hDb ⟨ha.trans_le haD, hDb.trans_lt hb, x, hxK, hx, ?_, w, ?_, hw0⟩
    · rw [hcosD]
      exact fun i j _ => by rw [neg_neg]; exact minIn_le_inner x i j
    · rw [hcosD]; exact hw
  obtain ⟨v, hvt, hv⟩ := exists_ascent_of_not_stressed hx hns
  let Tight : Fin N × Fin N → Prop := fun p => p.1 ≠ p.2 ∧ ⟪x p.1, x p.2⟫ = c
  obtain ⟨σ₀, hσ₀, hσ₀le⟩ := exists_pos_le_of_fintype
    (fun p : Fin N × Fin N => if Tight p then pairVar x v p.1 p.2 else 1) (fun p => by
      split_ifs with h
      · exact hv p.1 p.2 h.1 h.2
      · exact one_pos)
  obtain ⟨η₀, hη₀, hη₀le⟩ := exists_pos_le_of_fintype
    (fun p : Fin N × Fin N => if Tight p then 1 else ⟪x p.1, x p.2⟫ - c) (fun p => by
      split_ifs with h
      · exact one_pos
      · have hle : c ≤ ⟪x p.1, x p.2⟫ := minIn_le_inner x p.1 p.2
        by_cases hp : p.1 = p.2
        · rw [hp, real_inner_self_eq_norm_sq, hx]; linarith
        · have : ⟪x p.1, x p.2⟫ ≠ c := fun he => h ⟨hp, he⟩
          exact sub_pos.2 (lt_of_le_of_ne hle (Ne.symm this)))
  set η := η₀ / 3 with hηdef
  set σ := σ₀ / 2 with hσdef
  have hclose : ∀ᶠ y in nhds x, ∀ i j, |⟪y i, y j⟫ - ⟪x i, x j⟫| < η := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hcont : Continuous fun y : Fin N → Eu (n + 1) => ⟪y i, y j⟫ := by fun_prop
    have := hcont.continuousAt.eventually (Metric.ball_mem_nhds (⟪x i, x j⟫)
      (show (0 : ℝ) < η by positivity))
    filter_upwards [this] with y hy
    rwa [Real.dist_eq] at hy
  have hasc : ∀ᶠ y in nhds x, ∀ i j, Tight (i, j) → σ < pairVar y (tproj y v) i j := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases ht : Tight (i, j)
    · have hcont : Continuous fun y : Fin N → Eu (n + 1) => pairVar y (tproj y v) i j := by
        unfold pairVar tproj; fun_prop
      have hval : σ < pairVar x (tproj x v) i j := by
        rw [tproj_eq_self hvt]
        have := hσ₀le (i, j)
        simp only [ht, ↓reduceIte] at this
        rw [hσdef]
        linarith
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hval)] with y hy
      exact fun _ => hy
    · exact Filter.Eventually.of_forall fun y h => absurd h ht
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hclose.and hasc)
  refine ⟨v, η, by positivity, σ, by positivity, r, hr, fun _ y hy i j hnt => ?_⟩
  obtain ⟨hyc, hya⟩ := hball y hy
  obtain ⟨i₀, j₀, h₀⟩ := exists_inner_eq_minIn (x := x) hc1
  have hmin : minIn y < c + η := by
    have := hyc i₀ j₀
    rw [h₀] at this
    have h2 := minIn_le_inner y i₀ j₀
    linarith [(abs_lt.1 this).2]
  refine hya i j ?_
  by_contra hnt'
  have h1 := hη₀le (i, j)
  simp only [hnt', ↓reduceIte] at h1
  have h2 := (abs_lt.1 (hyc i j)).1
  have h3 := hnt.2
  linarith

end Local

/-! ## The global field on `K` -/

section Field

variable {n N : ℕ}

/-- **Equivariant Lipschitz ascent field on a condition** (manuscript, proof of
Proposition `prop:descent`, *A descending flow*, in discrete form). Let `K` be a
closed, relabeling-invariant set of `N`-tuples and `[a, b] ⊂ (0, π)` contain no stationary value
on `K`. There is a field `V` on `N`-tuples which on unit tuples is tangent, bounded by `M` and
`L`-Lipschitz, which commutes with relabelings, and which pushes apart at rate at least `σ` every
`η`-near-tight pair of every tuple of `K` with diameter in `[a, b]`. -/
theorem exists_ascentField_on {K : Set (Fin N → Eu (n + 1))} (hKc : IsClosed K)
    (hKp : ∀ x ∈ K, ∀ τ : Equiv.Perm (Fin N), (fun i => x (τ i)) ∈ K)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryOn n N K D) :
    ∃ (V : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1)) (σ η M : ℝ) (L : NNReal),
      0 < σ ∧ 0 < η ∧ 0 < M ∧
      (∀ x, IsUnit x → ∀ i, ⟪V x i, x i⟫ = 0) ∧
      (∀ x, IsUnit x → ∀ i, ‖V x i‖ ≤ M) ∧
      LipschitzOnWith L V {x | IsUnit x} ∧
      (∀ (τ : Equiv.Perm (Fin N)) x, V (fun i => x (τ i)) = fun i => V x (τ i)) ∧
      (∀ x, x ∈ DiamBand n N a b → x ∈ K → ∀ i j, NearTight x η i j →
        σ ≤ pairVar x (V x) i j) := by
  classical
  choose v η hη σ hσ r hr hloc using local_ascent_on ha hab hb hst
  set K' := DiamBand n N a b ∩ K with hKdef
  have hK'c : IsCompact K' := (isCompact_diamBand n N a b).inter_right hKc
  obtain ⟨t, htK, hcover⟩ := hK'c.elim_nhds_subcover
    (fun x => Metric.ball x (r x)) (fun x _ => Metric.ball_mem_nhds x (hr x))
  obtain ⟨ηt, hηt, hηtle⟩ := exists_pos_le_of_finset t η (fun k _ => hη k)
  obtain ⟨σt, hσt, hσtle⟩ := exists_pos_le_of_finset t σ (fun k _ => hσ k)
  set ρ : (Fin N → Eu (n + 1)) → (Fin N → Eu (n + 1)) → ℝ :=
    fun k y => max 0 (r k - dist y k) with hρ
  have hρ0 : ∀ k y, 0 ≤ ρ k y := fun k y => le_max_left _ _
  have hρcont : ∀ k, Continuous (ρ k) := fun k => by
    simp only [hρ]; fun_prop
  have hρlip : ∀ k y z, |ρ k y - ρ k z| ≤ dist y z := fun k y z => by
    simp only [hρ]
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [show r k - dist y k - (r k - dist z k) = -(dist y k - dist z k) by ring, abs_neg]
    exact abs_dist_sub_le y z k
  set S : (Fin N → Eu (n + 1)) → ℝ := fun y => ∑ k ∈ t, ρ k y with hS
  have hρS : ∀ k ∈ t, ∀ y, ρ k y ≤ S y := fun k hk y =>
    single_le_sum (f := fun k => ρ k y) (fun k _ => hρ0 k y) hk
  have hScont : Continuous S := continuous_finsetSum _ fun k _ => hρcont k
  have hSlip : ∀ y z, |S y - S z| ≤ (t.card : ℝ) * dist y z := fun y z => by
    simp only [hS, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ t, |ρ k y - ρ k z| ≤ ∑ _k ∈ t, dist y z := sum_le_sum fun k _ => hρlip k y z
      _ = (t.card : ℝ) * dist y z := by rw [sum_const, nsmul_eq_mul]
  have hSpos : ∀ y ∈ K', 0 < S y := by
    intro y hy
    obtain ⟨k, hkt, hyk⟩ : ∃ k ∈ t, y ∈ Metric.ball k (r k) := by
      have := hcover hy
      simp only [Set.mem_iUnion] at this
      obtain ⟨k, hk, h⟩ := this
      exact ⟨k, hk, h⟩
    have : 0 < ρ k y := by
      rw [Metric.mem_ball] at hyk
      exact lt_max_of_lt_right (by linarith)
    exact this.trans_le (hρS k hkt y)
  obtain ⟨β, hβ, hβle⟩ := exists_pos_le_on_compact hK'c hScont hSpos
  set Dn : (Fin N → Eu (n + 1)) → ℝ := fun y => max (S y) β with hDn
  have hDnβ : ∀ y, β ≤ Dn y := fun y => le_max_right _ _
  have hDnpos : ∀ y, 0 < Dn y := fun y => hβ.trans_le (hDnβ y)
  have hDnlip : ∀ y z, |Dn y - Dn z| ≤ (t.card : ℝ) * dist y z := fun y z =>
    (abs_max_sub_max_le_abs _ _ _).trans (hSlip y z)
  have hDnK : ∀ y ∈ K', Dn y = S y := fun y hy => max_eq_left (hβle y hy)
  set θ : (Fin N → Eu (n + 1)) → (Fin N → Eu (n + 1)) → ℝ := fun k y => ρ k y / Dn y with hθ
  have hθ0 : ∀ k y, 0 ≤ θ k y := fun k y => div_nonneg (hρ0 k y) (hDnpos y).le
  have hθ1 : ∀ k ∈ t, ∀ y, θ k y ≤ 1 := fun k hk y =>
    (div_le_one (hDnpos y)).2 ((hρS k hk y).trans (le_max_left _ _))
  set Lθ : ℝ := (1 + t.card) / β with hLθ
  have hLθ0 : 0 ≤ Lθ := div_nonneg (by positivity) hβ.le
  have hθlip : ∀ k ∈ t, ∀ y z, |θ k y - θ k z| ≤ Lθ * dist y z := fun k hk y z =>
    abs_div_sub_div_le hβ (hDnβ y) (hDnβ z) (hρ0 k z) ((hρS k hk z).trans (le_max_left _ _))
      (hρlip k y z) (hDnlip y z)
  have hθsum : ∀ y ∈ K', ∑ k ∈ t, θ k y = 1 := fun y hy => by
    simp only [hθ, ← sum_div, hDnK y hy]
    exact div_self (hSpos y hy).ne'
  set W : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1) := fun y => ∑ k ∈ t, θ k y • v k with hW
  set B : ℝ := ∑ k ∈ t, ‖v k‖ with hB
  have hB0 : 0 ≤ B := sum_nonneg fun k _ => norm_nonneg _
  have hWb : ∀ y i, ‖W y i‖ ≤ B := fun y i => by
    simp only [hW, Finset.sum_apply, Pi.smul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ0 k y)]
    exact (mul_le_mul (hθ1 k hk y) (norm_le_pi_norm (v k) i) (norm_nonneg _) zero_le_one).trans
      (one_mul _).le
  have hWlip : ∀ y z, ‖W y - W z‖ ≤ Lθ * B * dist y z := fun y z => by
    simp only [hW, ← sum_sub_distrib, ← sub_smul]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ t, ‖(θ k y - θ k z) • v k‖ ≤ ∑ k ∈ t, Lθ * dist y z * ‖v k‖ := by
          refine sum_le_sum fun k hk => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hθlip k hk y z) (norm_nonneg _)
      _ = Lθ * B * dist y z := by
          rw [hB, mul_sum, sum_mul]; exact sum_congr rfl fun k _ => by ring
  set V₀ : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1) := fun y => tproj y (W y) with hV₀
  set L₀ : ℝ := 2 * (Lθ * B) + 2 * B with hL₀
  have hL₀0 : 0 ≤ L₀ := by positivity
  have hV₀b : ∀ y, IsUnit y → ∀ i, ‖V₀ y i‖ ≤ 2 * B := fun y hy i =>
    (norm_tproj_le (hy i)).trans (by linarith [hWb y i])
  have hV₀lip : ∀ y z, IsUnit y → IsUnit z → ‖V₀ y - V₀ z‖ ≤ L₀ * dist y z := by
    intro y z hy hz
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have h1 := norm_tproj_sub_le (u := W y i) (w := W z i) (hy i) (hz i)
    have h2 : ‖W y i - W z i‖ ≤ Lθ * B * dist y z :=
      (norm_le_pi_norm (W y - W z) i).trans (hWlip y z)
    have h3 : ‖y i - z i‖ ≤ dist y z := by
      rw [dist_eq_norm]; exact norm_le_pi_norm (y - z) i
    have h4 := hWb z i
    have h5 : ‖W z i‖ * ‖y i - z i‖ ≤ B * dist y z :=
      mul_le_mul h4 h3 (norm_nonneg _) hB0
    have h6 : V₀ y i - V₀ z i = (W y i - ⟪W y i, y i⟫ • y i) - (W z i - ⟪W z i, z i⟫ • z i) :=
      rfl
    rw [Pi.sub_apply, h6, hL₀]
    linarith
  have hV₀asc : ∀ y ∈ K', ∀ i j, NearTight y ηt i j → σt ≤ pairVar y (V₀ y) i j := by
    intro y hy i j hnt
    simp only [hV₀, hW]
    rw [pairVar_tproj_sum]
    calc σt = ∑ k ∈ t, θ k y * σt := by rw [← sum_mul, hθsum y hy, one_mul]
      _ ≤ ∑ k ∈ t, θ k y * pairVar y (tproj y (v k)) i j := by
          refine sum_le_sum fun k hk => ?_
          rcases (hθ0 k y).lt_or_eq with hpos | hzero
          · refine mul_le_mul_of_nonneg_left ?_ (hθ0 k y)
            have hρpos : 0 < ρ k y := by
              by_contra h
              have : ρ k y = 0 := le_antisymm (not_lt.1 h) (hρ0 k y)
              simp [hθ, this] at hpos
            have hyb : y ∈ Metric.ball k (r k) := by
              rw [Metric.mem_ball]
              by_contra h
              have : r k - dist y k ≤ 0 := by linarith [not_lt.1 h]
              have : ρ k y = 0 := max_eq_left this
              linarith
            exact (hσtle k hk).trans (hloc k (htK k hk) y hyb i j
              (hnt.mono (hηtle k hk))).le
          · rw [← hzero, zero_mul, zero_mul]
  refine ⟨avgField V₀, σt, ηt, 2 * B + 1, Real.toNNReal L₀, hσt, hηt, by positivity,
    fun y hy i => inner_avgField (fun y hy i => inner_tproj_self hy (W y) i) hy i,
    fun y hy i => (norm_avgField_le hV₀b hy i).trans (by linarith), ?_,
    fun p y => avgField_comp_perm V₀ p y, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [Real.coe_toNNReal _ hL₀0, dist_eq_norm (avgField V₀ y)]
    exact norm_avgField_sub_le hL₀0 hV₀lip hy hz
  · intro y hy hyK i j hnt
    rw [pairVar_avgField]
    have hterm : ∀ τ : Equiv.Perm (Fin N), σt ≤
        pairVar (fun k => y (τ k)) (V₀ fun k => y (τ k)) (τ.symm i) (τ.symm j) := by
      intro τ
      refine hV₀asc _ ⟨diamBand_comp_perm hy τ, hKp y hyK τ⟩ _ _
        ⟨fun h => hnt.1 (τ.symm.injective h), ?_⟩
      rw [minIn_comp_perm]
      simpa using hnt.2
    calc σt = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
          ∑ _τ : Equiv.Perm (Fin N), σt := (avg_const _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => hterm τ)
          (inv_nonneg.2 card_perm_pos.le)

end Field

end SphericalRips.Law
