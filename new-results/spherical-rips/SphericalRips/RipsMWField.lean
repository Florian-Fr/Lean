import SphericalRips.RipsMWGordan

/-!
# Descent without flows, II: an equivariant Lipschitz ascent field

For a fixed number `N` of labels and an
interval `[a, b] ⊂ (0, π)` containing no `N`-label stationary diameter (`StationaryN`), we build
a vector field `V` on `N`-tuples of points of `S^n ⊂ ℝⁿ⁺¹` (`exists_ascentField`) which is

* tangent (`⟪V x i, x i⟫ = 0`) and bounded on unit tuples,
* Lipschitz on unit tuples (sup metric),
* equivariant under relabeling (`V (x ∘ τ) = V x ∘ τ` for `τ ∈ S_N`),
* uniformly ascending on near-tight pairs: for every unit tuple of diameter in `[a, b]`, every
  pair of distinct labels whose inner product is within `η` of the minimum is pushed apart at
  rate at least `σ` (`pairVar x (V x) i j ≥ σ`).

The diameter of a unit tuple `x` is `arccos (minIn x)`, where `minIn x` is the minimum pair inner
product (`minIn`, capped at `1`). The construction: the Gordan alternative
(`exists_ascent_of_not_stressed`) gives a first-order ascent direction at each tuple of the
compact band, valid on a ball around it; a Lipschitz partition of unity glues finitely many of
them, and averaging over `S_N` makes the field equivariant.
-/

noncomputable section

open Real Finset
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The minimum pair inner product -/

section MinIn

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- The minimum pair inner product of a tuple (over all pairs of labels, capped at `1`); for a
unit tuple it is `cos` of its geodesic diameter. -/
def minIn (x : ι → Eu m) : ℝ := (univ : Finset (ι × ι)).fold min 1 fun p => ⟪x p.1, x p.2⟫

theorem le_minIn_iff {x : ι → Eu m} {c : ℝ} :
    c ≤ minIn x ↔ c ≤ 1 ∧ ∀ i j, c ≤ ⟪x i, x j⟫ := by
  rw [minIn, Finset.le_fold_min]
  simp

theorem minIn_le_one (x : ι → Eu m) : minIn x ≤ 1 := (le_minIn_iff.1 le_rfl).1

theorem minIn_le_inner (x : ι → Eu m) (i j : ι) : minIn x ≤ ⟪x i, x j⟫ :=
  (le_minIn_iff.1 le_rfl).2 i j

/-- Below `1`, the minimum pair inner product is attained. -/
theorem exists_inner_eq_minIn {x : ι → Eu m} (h : minIn x < 1) :
    ∃ i j, ⟪x i, x j⟫ = minIn x := by
  have := (Finset.fold_min_le (f := fun p : ι × ι => ⟪x p.1, x p.2⟫) (b := 1)
    (s := univ) (minIn x)).1 le_rfl
  rcases this with h1 | ⟨p, -, hp⟩
  · exact absurd h1 (not_le.2 h)
  · exact ⟨p.1, p.2, le_antisymm hp (minIn_le_inner x p.1 p.2)⟩

/-- For a unit tuple, a minimum below `1` is attained at two distinct labels. -/
theorem exists_ne_inner_eq_minIn {x : ι → Eu m} (hx : IsUnit x) (h : minIn x < 1) :
    ∃ i j, i ≠ j ∧ ⟪x i, x j⟫ = minIn x := by
  obtain ⟨i, j, hij⟩ := exists_inner_eq_minIn h
  refine ⟨i, j, fun he => ?_, hij⟩
  subst he
  rw [real_inner_self_eq_norm_sq, hx i] at hij
  linarith

omit [Fintype ι] in
theorem continuous_fold_min {X α : Type*} [TopologicalSpace X] (s : Finset α) (b : ℝ)
    (f : α → X → ℝ) (hf : ∀ a, Continuous (f a)) :
    Continuous fun x => s.fold min b fun a => f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact (hf a).min ih

theorem continuous_minIn : Continuous (minIn : (ι → Eu m) → ℝ) :=
  continuous_fold_min (X := ι → Eu m) _ _ (fun (p : ι × ι) (x : ι → Eu m) => ⟪x p.1, x p.2⟫)
    (fun _ => by fun_prop)

/-- The minimum pair inner product is invariant under relabeling. -/
theorem minIn_comp_perm (x : ι → Eu m) (τ : Equiv.Perm ι) :
    minIn (fun i => x (τ i)) = minIn x := by
  refine le_antisymm ?_ ?_
  · refine le_minIn_iff.2 ⟨minIn_le_one _, fun i j => ?_⟩
    have := minIn_le_inner (fun i => x (τ i)) (τ.symm i) (τ.symm j)
    simpa using this
  · exact le_minIn_iff.2 ⟨minIn_le_one _, fun i j => minIn_le_inner x (τ i) (τ j)⟩

/-- For a unit tuple, the pair bound `-a` (with `-a ≤ 1`) says exactly `-a ≤ minIn x`. -/
theorem pairBound_iff_le_minIn {x : ι → Eu m} (hx : IsUnit x) {a : ℝ} (ha : -a ≤ 1) :
    PairBound x a ↔ -a ≤ minIn x := by
  refine ⟨fun h => le_minIn_iff.2 ⟨ha, fun i j => ?_⟩, fun h i j _ => h.trans
    (minIn_le_inner x i j)⟩
  by_cases hij : i = j
  · subst hij; rw [real_inner_self_eq_norm_sq, hx i]; simpa using ha
  · exact h i j hij

omit [Fintype ι] in
theorem isClosed_isUnit : IsClosed {x : ι → Eu m | IsUnit x} := by
  simp only [IsUnit, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i).norm) continuous_const

theorem norm_le_one_of_isUnit {x : ι → Eu m} (hx : IsUnit x) : ‖x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (hx i).le

omit [Fintype ι] in
theorem isUnit_comp_perm {x : ι → Eu m} (hx : IsUnit x) (τ : Equiv.Perm ι) :
    IsUnit fun i => x (τ i) := fun i => hx (τ i)

/-- Relabeling is an isometry for the sup norm. -/
theorem norm_comp_perm {E : Type*} [SeminormedAddCommGroup E] (f : ι → E) (τ : Equiv.Perm ι) :
    ‖fun i => f (τ i)‖ = ‖f‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    norm_le_pi_norm f (τ i)) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  have := norm_le_pi_norm (fun i => f (τ i)) (τ.symm i)
  simpa using this

end MinIn

/-! ## Near-tight pairs and linearity of the pair variation -/

section Pairs

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- A pair of distinct labels is `η`-near-tight if its inner product is within `η` of the
minimum pair inner product (i.e. its distance is within `O(η)` of the diameter). -/
def NearTight (x : ι → Eu m) (η : ℝ) (i j : ι) : Prop := i ≠ j ∧ ⟪x i, x j⟫ ≤ minIn x + η

theorem NearTight.mono {x : ι → Eu m} {η η' : ℝ} {i j : ι} (h : NearTight x η i j)
    (hη : η ≤ η') : NearTight x η' i j := ⟨h.1, h.2.trans (by linarith)⟩

omit [Fintype ι] in
theorem pairVar_zero (x : ι → Eu m) (i j : ι) : pairVar x 0 i j = 0 := by simp [pairVar]

omit [Fintype ι] in
theorem pairVar_sum {κ : Type*} (x : ι → Eu m) (s : Finset κ) (F : κ → ι → Eu m) (i j : ι) :
    pairVar x (∑ k ∈ s, F k) i j = ∑ k ∈ s, pairVar x (F k) i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairVar_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, pairVar_add, ih]

omit [Fintype ι] in
theorem pairVar_tproj_sum {κ : Type*} (x : ι → Eu m) (s : Finset κ) (θ : κ → ℝ)
    (v : κ → ι → Eu m) (i j : ι) :
    pairVar x (tproj x (∑ k ∈ s, θ k • v k)) i j =
      ∑ k ∈ s, θ k * pairVar x (tproj x (v k)) i j := by
  have := map_sum (pairVarL x i j) (fun k => θ k • v k) s
  simp only [map_smul, smul_eq_mul] at this
  exact this

end Pairs

/-! ## Lipschitz estimates -/

section Estimates

variable {m : ℕ}

/-- The tangential projection is Lipschitz in the base point and the vector, on unit base
points. -/
theorem norm_tproj_sub_le {p q u w : Eu m} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖(u - ⟪u, p⟫ • p) - (w - ⟪w, q⟫ • q)‖ ≤ 2 * ‖u - w‖ + 2 * ‖w‖ * ‖p - q‖ := by
  have e : (u - ⟪u, p⟫ • p) - (w - ⟪w, q⟫ • q) =
      (u - w) - (⟪u - w, p⟫ • p + ⟪w, p - q⟫ • p + ⟪w, q⟫ • (p - q)) := by
    simp only [inner_sub_left, inner_sub_right, sub_smul, smul_sub]; abel
  rw [e]
  have h1 : ‖⟪u - w, p⟫ • p‖ ≤ ‖u - w‖ := by
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs]
    simpa [hp] using abs_real_inner_le_norm (u - w) p
  have h2 : ‖⟪w, p - q⟫ • p‖ ≤ ‖w‖ * ‖p - q‖ := by
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs]
    exact abs_real_inner_le_norm w (p - q)
  have h3 : ‖⟪w, q⟫ • (p - q)‖ ≤ ‖w‖ * ‖p - q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have := abs_real_inner_le_norm w q
    rw [hq, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  have h4 := norm_sub_le (u - w) (⟪u - w, p⟫ • p + ⟪w, p - q⟫ • p + ⟪w, q⟫ • (p - q))
  have h5 := norm_add_le (⟪u - w, p⟫ • p + ⟪w, p - q⟫ • p) (⟪w, q⟫ • (p - q))
  have h6 := norm_add_le (⟪u - w, p⟫ • p) (⟪w, p - q⟫ • p)
  linarith

theorem norm_tproj_le {p u : Eu m} (hp : ‖p‖ = 1) : ‖u - ⟪u, p⟫ • p‖ ≤ 2 * ‖u‖ := by
  have := norm_tproj_sub_le (u := u) (w := 0) hp hp
  simpa using this

/-- A compact set on which a continuous function is positive has a positive lower bound. -/
theorem exists_pos_le_on_compact {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) : ∃ β > 0, ∀ x ∈ K, β ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  exact ⟨f x₀, hpos x₀ hx₀, fun x hx => hmin hx⟩

/-- Quotients by a function bounded below are Lipschitz. -/
theorem abs_div_sub_div_le {ρy ρz Dy Dz β d C : ℝ} (hβ : 0 < β) (hDy : β ≤ Dy) (hDz : β ≤ Dz)
    (hρz : 0 ≤ ρz) (hρzD : ρz ≤ Dz) (hρ : |ρy - ρz| ≤ d) (hD : |Dy - Dz| ≤ C * d) :
    |ρy / Dy - ρz / Dz| ≤ (1 + C) / β * d := by
  have hDy0 : 0 < Dy := hβ.trans_le hDy
  have hDz0 : 0 < Dz := hβ.trans_le hDz
  have e : ρy / Dy - ρz / Dz = (ρy - ρz) / Dy + (ρz / Dz) * ((Dz - Dy) / Dy) := by
    field_simp; ring
  rw [e]
  have hq : ρz / Dz ≤ 1 := (div_le_one hDz0).2 hρzD
  have hq0 : 0 ≤ ρz / Dz := div_nonneg hρz hDz0.le
  have hd : 0 ≤ d := (abs_nonneg _).trans hρ
  have t1 : |(ρy - ρz) / Dy| ≤ d / β := by
    rw [abs_div, abs_of_pos hDy0]
    calc |ρy - ρz| / Dy ≤ d / Dy := div_le_div_of_nonneg_right hρ hDy0.le
      _ ≤ d / β := div_le_div_of_nonneg_left hd hβ hDy
  have t2 : |(ρz / Dz) * ((Dz - Dy) / Dy)| ≤ C * d / β := by
    rw [abs_mul, abs_of_nonneg hq0, abs_div, abs_of_pos hDy0, abs_sub_comm]
    have : |Dy - Dz| / Dy ≤ C * d / β := by
      calc |Dy - Dz| / Dy ≤ C * d / Dy := div_le_div_of_nonneg_right hD hDy0.le
        _ ≤ C * d / β := div_le_div_of_nonneg_left ((abs_nonneg _).trans hD) hβ hDy
    calc ρz / Dz * (|Dy - Dz| / Dy) ≤ 1 * (C * d / β) :=
          mul_le_mul hq this (div_nonneg (abs_nonneg _) hDy0.le) zero_le_one
      _ = C * d / β := one_mul _
  calc |(ρy - ρz) / Dy + ρz / Dz * ((Dz - Dy) / Dy)|
      ≤ |(ρy - ρz) / Dy| + |ρz / Dz * ((Dz - Dy) / Dy)| := abs_add_le _ _
    _ ≤ d / β + C * d / β := add_le_add t1 t2
    _ = (1 + C) / β * d := by ring

end Estimates

/-! ## Local ascent directions -/

section Local

variable {n N : ℕ}

theorem cos_lt_one_of_pos {a : ℝ} (ha : 0 < a) (haπ : a ≤ π) : cos a < 1 := by
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl haπ ha
  rwa [cos_zero] at this

theorem neg_one_lt_cos_of_lt_pi {b : ℝ} (hb0 : 0 ≤ b) (hb : b < π) : -1 < cos b := by
  have := cos_lt_cos_of_nonneg_of_le_pi hb0 le_rfl hb
  rwa [cos_pi] at this

/-- The band of unit `N`-tuples of diameter in `[a, b]`. -/
def DiamBand (n N : ℕ) (a b : ℝ) : Set (Fin N → Eu (n + 1)) :=
  {x | IsUnit x ∧ cos b ≤ minIn x ∧ minIn x ≤ cos a}

theorem isCompact_diamBand (n N : ℕ) (a b : ℝ) : IsCompact (DiamBand n N a b) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) ?_ ?_
  · exact isClosed_isUnit.inter ((isClosed_le continuous_const continuous_minIn).inter
      (isClosed_le continuous_minIn continuous_const))
  · intro x hx
    rw [mem_closedBall_zero_iff]
    exact norm_le_one_of_isUnit hx.1

theorem diamBand_comp_perm {a b : ℝ} {x : Fin N → Eu (n + 1)} (hx : x ∈ DiamBand n N a b)
    (τ : Equiv.Perm (Fin N)) : (fun i => x (τ i)) ∈ DiamBand n N a b := by
  refine ⟨isUnit_comp_perm hx.1 τ, ?_, ?_⟩ <;> rw [minIn_comp_perm]
  · exact hx.2.1
  · exact hx.2.2

/-- **Local ascent** (from the Gordan alternative). At every unit tuple `x` of diameter in a
non-stationary band `[a, b]`, some fixed variation `v` is, after tangential projection,
uniformly ascending on the `η`-near-tight pairs of all tuples in a ball around `x`. -/
theorem local_ascent {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) (x : Fin N → Eu (n + 1)) :
    ∃ v : Fin N → Eu (n + 1), ∃ η > 0, ∃ σ > 0, ∃ r > 0, x ∈ DiamBand n N a b →
      ∀ y ∈ Metric.ball x r, ∀ i j, NearTight y η i j → σ < pairVar y (tproj y v) i j := by
  classical
  by_cases hK : x ∈ DiamBand n N a b
  swap
  · exact ⟨0, 1, one_pos, 1, one_pos, 1, one_pos, fun h => absurd h hK⟩
  obtain ⟨hx, hb1, ha1⟩ := hK
  set c := minIn x with hc
  have hc1 : c < 1 := ha1.trans_lt (cos_lt_one_of_pos ha (hab.trans hb.le))
  have hcm1 : -1 < c := (neg_one_lt_cos_of_lt_pi (ha.le.trans hab) hb).trans_le hb1
  -- no nonzero stress at inner product `c`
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
    refine hst D haD hDb ⟨ha.trans_le haD, hDb.trans_lt hb, x, hx, ?_, w, ?_, hw0⟩
    · rw [hcosD]
      exact fun i j _ => by rw [neg_neg]; exact minIn_le_inner x i j
    · rw [hcosD]; exact hw
  obtain ⟨v, hvt, hv⟩ := exists_ascent_of_not_stressed hx hns
  -- tight pairs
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

/-! ## Averaging over relabelings -/

section Average

variable {N m : ℕ}

/-- The `S_N`-average of a field: `(avgField V₀ y) i = |S_N|⁻¹ ∑_τ V₀ (y ∘ τ) (τ⁻¹ i)`. -/
def avgField (V₀ : (Fin N → Eu m) → Fin N → Eu m) (y : Fin N → Eu m) : Fin N → Eu m :=
  fun i => ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ •
    ∑ τ : Equiv.Perm (Fin N), V₀ (fun k => y (τ k)) (τ.symm i)

theorem card_perm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin N)) := by
  exact_mod_cast Fintype.card_pos

theorem avg_const (c : ℝ) :
    ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ * ∑ _τ : Equiv.Perm (Fin N), c = c := by
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (card_perm_pos (N := N)).ne', one_mul]

/-- The average commutes with relabeling. -/
theorem avgField_comp_perm (V₀ : (Fin N → Eu m) → Fin N → Eu m) (p : Equiv.Perm (Fin N))
    (y : Fin N → Eu m) : avgField V₀ (fun i => y (p i)) = fun i => avgField V₀ y (p i) := by
  ext1 i
  simp only [avgField]
  congr 1
  have := Equiv.sum_comp (Equiv.mulLeft p)
    (fun τ : Equiv.Perm (Fin N) => V₀ (fun k => y (τ k)) (τ.symm (p i)))
  rw [← this]
  refine sum_congr rfl fun τ _ => ?_
  simp [Equiv.Perm.mul_def]

theorem inner_avgField {V₀ : (Fin N → Eu m) → Fin N → Eu m}
    (hV₀ : ∀ y, IsUnit y → ∀ i, ⟪V₀ y i, y i⟫ = 0) {y : Fin N → Eu m} (hy : IsUnit y)
    (i : Fin N) : ⟪avgField V₀ y i, y i⟫ = 0 := by
  simp only [avgField, real_inner_smul_left, sum_inner]
  rw [sum_eq_zero (fun τ _ => ?_), mul_zero]
  have := hV₀ _ (isUnit_comp_perm hy τ) (τ.symm i)
  simpa using this

theorem norm_avgField_le {V₀ : (Fin N → Eu m) → Fin N → Eu m} {M : ℝ}
    (hb : ∀ y, IsUnit y → ∀ i, ‖V₀ y i‖ ≤ M) {y : Fin N → Eu m} (hy : IsUnit y) (i : Fin N) :
    ‖avgField V₀ y i‖ ≤ M := by
  simp only [avgField]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 card_perm_pos)]
  calc ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
        ‖∑ τ : Equiv.Perm (Fin N), V₀ (fun k => y (τ k)) (τ.symm i)‖
      ≤ ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ * ∑ _τ : Equiv.Perm (Fin N), M :=
        mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun τ _ =>
          hb _ (isUnit_comp_perm hy τ) _)) (inv_nonneg.2 card_perm_pos.le)
    _ = M := avg_const M

theorem norm_avgField_sub_le {V₀ : (Fin N → Eu m) → Fin N → Eu m} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y z, IsUnit y → IsUnit z → ‖V₀ y - V₀ z‖ ≤ L * dist y z) {y z : Fin N → Eu m}
    (hy : IsUnit y) (hz : IsUnit z) : ‖avgField V₀ y - avgField V₀ z‖ ≤ L * dist y z := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [avgField, Pi.sub_apply, ← smul_sub, ← sum_sub_distrib]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 card_perm_pos)]
  calc ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ * ‖∑ τ : Equiv.Perm (Fin N),
        (V₀ (fun k => y (τ k)) (τ.symm i) - V₀ (fun k => z (τ k)) (τ.symm i))‖
      ≤ ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
          ∑ _τ : Equiv.Perm (Fin N), L * dist y z := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun τ _ => ?_))
          (inv_nonneg.2 card_perm_pos.le)
        have h1 := hL _ _ (isUnit_comp_perm hy τ) (isUnit_comp_perm hz τ)
        have h2 : dist (fun k => y (τ k)) (fun k => z (τ k)) = dist y z := by
          rw [dist_eq_norm, dist_eq_norm]
          exact norm_comp_perm (y - z) τ
        rw [h2] at h1
        exact (norm_le_pi_norm (V₀ (fun k => y (τ k)) - V₀ (fun k => z (τ k))) _).trans h1
    _ = L * dist y z := avg_const _

theorem pairVar_avgField (V₀ : (Fin N → Eu m) → Fin N → Eu m) (y : Fin N → Eu m)
    (i j : Fin N) :
    pairVar y (avgField V₀ y) i j = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
      ∑ τ : Equiv.Perm (Fin N),
        pairVar (fun k => y (τ k)) (V₀ fun k => y (τ k)) (τ.symm i) (τ.symm j) := by
  have e : avgField V₀ y = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ •
      ∑ τ : Equiv.Perm (Fin N), (fun i => V₀ (fun k => y (τ k)) (τ.symm i)) := by
    ext1 i; simp [avgField, Finset.sum_apply]
  rw [e, pairVar_smul, pairVar_sum]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  simp [pairVar]

end Average

/-! ## The global field -/

section Field

variable {n N : ℕ}

/-- **Equivariant Lipschitz ascent field**. If `[a, b] ⊂ (0, π)`
contains no `N`-label stationary diameter, there is a field `V` on `N`-tuples in `ℝⁿ⁺¹` which on
unit tuples is tangent, bounded by `M` and `L`-Lipschitz (sup metric), which commutes with
relabelings `τ ∈ S_N`, and which pushes apart at rate at least `σ` every `η`-near-tight pair of
every unit tuple of diameter in `[a, b]` (i.e. `cos b ≤ minIn x ≤ cos a`). -/
theorem exists_ascentField {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π)
    (hst : ∀ D, a ≤ D → D ≤ b → ¬ StationaryN n N D) :
    ∃ (V : (Fin N → Eu (n + 1)) → Fin N → Eu (n + 1)) (σ η M : ℝ) (L : NNReal),
      0 < σ ∧ 0 < η ∧ 0 < M ∧
      (∀ x, IsUnit x → ∀ i, ⟪V x i, x i⟫ = 0) ∧
      (∀ x, IsUnit x → ∀ i, ‖V x i‖ ≤ M) ∧
      LipschitzOnWith L V {x | IsUnit x} ∧
      (∀ (τ : Equiv.Perm (Fin N)) x, V (fun i => x (τ i)) = fun i => V x (τ i)) ∧
      (∀ x, x ∈ DiamBand n N a b → ∀ i j, NearTight x η i j → σ ≤ pairVar x (V x) i j) := by
  classical
  choose v η hη σ hσ r hr hloc using local_ascent ha hab hb hst
  set K := DiamBand n N a b with hKdef
  obtain ⟨t, htK, hcover⟩ := (isCompact_diamBand n N a b).elim_nhds_subcover
    (fun x => Metric.ball x (r x)) (fun x _ => Metric.ball_mem_nhds x (hr x))
  obtain ⟨ηt, hηt, hηtle⟩ := exists_pos_le_of_finset t η (fun k _ => hη k)
  obtain ⟨σt, hσt, hσtle⟩ := exists_pos_le_of_finset t σ (fun k _ => hσ k)
  -- the Lipschitz partition of unity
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
  have hSpos : ∀ y ∈ K, 0 < S y := by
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
  obtain ⟨β, hβ, hβle⟩ := exists_pos_le_on_compact (isCompact_diamBand n N a b) hScont hSpos
  set Dn : (Fin N → Eu (n + 1)) → ℝ := fun y => max (S y) β with hDn
  have hDnβ : ∀ y, β ≤ Dn y := fun y => le_max_right _ _
  have hDnpos : ∀ y, 0 < Dn y := fun y => hβ.trans_le (hDnβ y)
  have hDnlip : ∀ y z, |Dn y - Dn z| ≤ (t.card : ℝ) * dist y z := fun y z =>
    (abs_max_sub_max_le_abs _ _ _).trans (hSlip y z)
  have hDnK : ∀ y ∈ K, Dn y = S y := fun y hy => max_eq_left (hβle y hy)
  set θ : (Fin N → Eu (n + 1)) → (Fin N → Eu (n + 1)) → ℝ := fun k y => ρ k y / Dn y with hθ
  have hθ0 : ∀ k y, 0 ≤ θ k y := fun k y => div_nonneg (hρ0 k y) (hDnpos y).le
  have hθ1 : ∀ k ∈ t, ∀ y, θ k y ≤ 1 := fun k hk y =>
    (div_le_one (hDnpos y)).2 ((hρS k hk y).trans (le_max_left _ _))
  set Lθ : ℝ := (1 + t.card) / β with hLθ
  have hLθ0 : 0 ≤ Lθ := div_nonneg (by positivity) hβ.le
  have hθlip : ∀ k ∈ t, ∀ y z, |θ k y - θ k z| ≤ Lθ * dist y z := fun k hk y z =>
    abs_div_sub_div_le hβ (hDnβ y) (hDnβ z) (hρ0 k z) ((hρS k hk z).trans (le_max_left _ _))
      (hρlip k y z) (hDnlip y z)
  have hθsum : ∀ y ∈ K, ∑ k ∈ t, θ k y = 1 := fun y hy => by
    simp only [hθ, ← sum_div, hDnK y hy]
    exact div_self (hSpos y hy).ne'
  -- the glued field, its projection, and the average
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
  have hV₀asc : ∀ y ∈ K, ∀ i j, NearTight y ηt i j → σt ≤ pairVar y (V₀ y) i j := by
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
  -- the `S_N`-average
  refine ⟨avgField V₀, σt, ηt, 2 * B + 1, Real.toNNReal L₀, hσt, hηt, by positivity,
    fun y hy i => inner_avgField (fun y hy i => inner_tproj_self hy (W y) i) hy i,
    fun y hy i => (norm_avgField_le hV₀b hy i).trans (by linarith), ?_,
    fun p y => avgField_comp_perm V₀ p y, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    rw [Real.coe_toNNReal _ hL₀0, dist_eq_norm (avgField V₀ y)]
    exact norm_avgField_sub_le hL₀0 hV₀lip hy hz
  · intro y hy i j hnt
    rw [pairVar_avgField]
    have hterm : ∀ τ : Equiv.Perm (Fin N), σt ≤
        pairVar (fun k => y (τ k)) (V₀ fun k => y (τ k)) (τ.symm i) (τ.symm j) := by
      intro τ
      refine hV₀asc _ (diamBand_comp_perm hy τ) _ _ ⟨fun h => hnt.1 (τ.symm.injective h), ?_⟩
      rw [minIn_comp_perm]
      simpa using hnt.2
    calc σt = ((Fintype.card (Equiv.Perm (Fin N)) : ℝ))⁻¹ *
          ∑ _τ : Equiv.Perm (Fin N), σt := (avg_const _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun τ _ => hterm τ)
          (inv_nonneg.2 card_perm_pos.le)

end Field

end SphericalRips
