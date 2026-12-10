module

public import AdmissiblePrescribable.Obstruction.Regular
public import AdmissiblePrescribable.If.JoinLift

@[expose] public section

/-!
# A good homotopy from an equivariant map

Given `f` in general position and an `𝔖_{m+1}`-map `g : Π → S(W)`, the straight-line homotopy
`(1 - t) tgt f + t tgtL ∘ g` is sampled at the lattice points of mesh `1/q`, the samples are
symmetrized and perturbed to generic values (`exists_generic`), and the result is interpolated
(`Hint`). For `q` large and a small perturbation:
* at `t = 0`, over cells of dimension `< md`, the interpolation is closer to `tgt f` than `tgt f`
  is to `0` (`tgt f` has no zeros there because `f` is in general position);
* at `t = 1`, it is closer to `tgtL ∘ g` than `tgtL ∘ g` is to `0`, so it has no zeros;
* the genericity gives no zeros over cells of dimension `≤ md - 2` and regular zeros on the top
  cells and their time cylinders (`Regular.lean`).

So the interpolation is a good homotopy (`exists_isGoodH`), and `φ_f` is an equivariant
coboundary (`isEqCoboundary_phi_of_srMap`).
-/

noncomputable section

open Finset Topology Filter

namespace AdmissiblePrescribable

namespace Obstruction

/-! ### A compactness estimate -/

/-- A function continuous on a compact set `X` and without zeros on a compact `C ⊆ X` is bounded
below on `C` by some `η > 0` and varies by less than `η / 2` at small distances in `X`. -/
theorem exists_eta_delta {α E : Type*} [PseudoMetricSpace α] [NormedAddCommGroup E]
    {X C : Set α} (hX : IsCompact X) (hC : IsCompact C) (hCX : C ⊆ X) {φ : α → E}
    (hφ : ContinuousOn φ X) (hne : ∀ y ∈ C, φ y ≠ 0) :
    ∃ η > 0, (∀ y ∈ C, η ≤ ‖φ y‖) ∧
      ∃ δ > 0, ∀ y ∈ X, ∀ y' ∈ X, dist y y' < δ → ‖φ y - φ y'‖ < η / 2 := by
  obtain ⟨η, hη, hηC⟩ : ∃ η > 0, ∀ y ∈ C, η ≤ ‖φ y‖ := by
    rcases C.eq_empty_or_nonempty with hCe | hCe
    · exact ⟨1, one_pos, fun y hy => by simp [hCe] at hy⟩
    obtain ⟨y₀, hy₀, hmin⟩ := hC.exists_isMinOn hCe (hφ.mono hCX).norm
    exact ⟨‖φ y₀‖, norm_pos_iff.2 (hne y₀ hy₀), fun y hy => hmin hy⟩
  refine ⟨η, hη, hηC, ?_⟩
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hX.uniformContinuousOn_of_continuous hφ) (η / 2) (half_pos hη)
  exact ⟨δ, hδ, fun y hy y' hy' hd => by rw [← dist_eq_norm]; exact h y hy y' hy' hd⟩

variable {N m d q : ℕ}

/-! ### The interpolation near its values -/

/-- **The interpolation is close to `φ`** where its values on the carrier are close to values `W`
that are close to `φ`. -/
theorem norm_Hint_sub_lt {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M] {r : ℕ}
    {Y W : (Fin (r * N + 1) → ℤ) → M} {t : ℝ} {y : Fin r → Fin (N + 1) → ℝ} (hd : InDom t y)
    {φ : M} {η : ℝ} (h : ∀ c ∈ carrier q t y, ‖Y c - W c‖ + ‖W c - φ‖ < η) :
    ‖Hint q Y t y - φ‖ < η := by
  have hsum := sum_carrier_Ψ (q := q) hd
  have hne : (carrier q t y).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    rw [h0, sum_empty] at hsum
    exact zero_ne_one hsum
  have e : Hint q Y t y - φ = ∑ c ∈ carrier q t y, Ψ q c t y • (Y c - φ) := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, hsum, one_smul, Hint_eq_sum_carrier]
  rw [e]
  calc ‖∑ c ∈ carrier q t y, Ψ q c t y • (Y c - φ)‖
      ≤ ∑ c ∈ carrier q t y, ‖Ψ q c t y • (Y c - φ)‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ carrier q t y, Ψ q c t y * (‖Y c - W c‖ + ‖W c - φ‖) := by
        refine sum_le_sum fun c _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (Ψ_nonneg q c t y)]
        exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _)
          (Ψ_nonneg q c t y)
    _ < ∑ c ∈ carrier q t y, Ψ q c t y * η :=
        sum_lt_sum_of_nonempty hne fun c hc =>
          mul_lt_mul_of_pos_left (h c hc) (mem_carrier.1 hc).2
    _ = η := by rw [← sum_mul, hsum, one_mul]

/-- The points of the carrier are `2/q`-close. -/
theorem dist_lpt_lt (hq : 0 < q) {r : ℕ} {t : ℝ} {y : Fin r → Fin (N + 1) → ℝ} (hd : InDom t y)
    {c : Fin (r * N + 1) → ℤ} (hc : c ∈ carrier q t y) : dist (lpt q c).2 y < 2 / q := by
  have h2 : (0 : ℝ) < 2 / q := by positivity
  rw [dist_pi_lt_iff h2]
  intro k
  rw [dist_pi_lt_iff h2]
  intro v
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_sub_pt_blk_lt hq hd (mem_carrier.1 hc).2 k v

theorem isPiCell_supp_of_mem_PiK {r : ℕ} {K : Cx N} {dd : Fin r → ℕ}
    {y : Fin r → Fin (N + 1) → ℝ} (hy : y ∈ PiK K dd) : IsPiCell K dd fun i => supp (y i) :=
  ⟨hy.2, hy.1.2.1, hy.1.2.2⟩

/-- The points of the carrier at a point of `Π` lie in `Π`. -/
theorem lpt_mem_PiK (hq : 0 < q) {K : Cx N} {dd : Fin (m + 1) → ℕ} {t : ℝ}
    {y : Fin (m + 1) → Fin (N + 1) → ℝ} (hy : y ∈ PiK K dd) (ht : 0 ≤ t ∧ t ≤ 1)
    {c : Fin ((m + 1) * N + 1) → ℤ} (hc : c ∈ carrier q t y) : (lpt q c).2 ∈ PiK K dd :=
  mem_PiK_of_face (isPiCell_supp_of_mem_PiK hy) (carrier_face hq ⟨ht, fun i => hy.1.1 i⟩ hc)

/-! ### Generic equivariant approximation of a homotopy -/

section Approx

variable {K : Cx N} {dd : Fin (m + 1) → ℕ}
  {Φ : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ}

variable (K dd Φ) in
open scoped Classical in
/-- A homotopy `Φ` sampled at the lattice points of `[0,1] × Π` (zero elsewhere). -/
def sample (q : ℕ) (c : Fin ((m + 1) * N + 1) → ℤ) : Fin (m * d) → ℝ :=
  if lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd then Φ (lpt q c).1 (lpt q c).2 else 0

theorem sample_lact
    (hΦ : ∀ π, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, Φ t (tupAct π y) = actE π (Φ t y))
    (π : Equiv.Perm (Fin (m + 1))) (c : Fin ((m + 1) * N + 1) → ℤ) :
    sample K dd Φ q (lact π c) = actE π (sample K dd Φ q c) := by
  have hiff : tupAct π (lpt q c).2 ∈ PiK K dd ↔ (lpt q c).2 ∈ PiK K dd := by
    refine ⟨fun h => ?_, tupAct_mem_PiK π⟩
    have := tupAct_mem_PiK π⁻¹ h
    rwa [tupAct_tupAct, inv_mul_cancel, show tupAct (1 : Equiv.Perm (Fin (m + 1))) (lpt q c).2 =
      (lpt q c).2 from funext fun i => rfl] at this
  unfold sample
  rw [lpt_lact]
  by_cases h : lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd
  · have h' : ((lpt q c).1, tupAct π (lpt q c).2) ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
      ⟨h.1, hiff.2 h.2⟩
    simp only [h, h', ↓reduceIte]
    exact hΦ π _ h.1 _ h.2
  · have h' : ((lpt q c).1, tupAct π (lpt q c).2) ∉ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
      fun h'' => h ⟨h''.1, hiff.1 h''.2⟩
    simp only [h, h', ↓reduceIte, map_zero]

/-- **The symmetrization fixes the equivariant samples.** -/
theorem symL_sample
    (hΦ : ∀ π, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, Φ t (tupAct π y) = actE π (Φ t y)) :
    symL ((((m + 1).factorial : ℝ)⁻¹) • sample K dd Φ q) = sample K dd Φ q := by
  funext c
  rw [symL_apply]
  have h : ∀ π : Equiv.Perm (Fin (m + 1)),
      actE π ((((m + 1).factorial : ℝ)⁻¹ • sample K dd Φ q) (lact π⁻¹ c)) =
        (((m + 1).factorial : ℝ)⁻¹) • sample K dd Φ q c := by
    intro π
    rw [Pi.smul_apply, map_smul, sample_lact hΦ, ← LinearMap.comp_apply, ← actE_mul,
      mul_inv_cancel, actE_one, LinearMap.id_apply]
  rw [sum_congr rfl fun π _ => h π, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem sample_eq {c : Fin ((m + 1) * N + 1) → ℤ}
    (hc : lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) :
    sample K dd Φ q c = Φ (lpt q c).1 (lpt q c).2 := by
  simp only [sample, hc, ↓reduceIte]

/-- The points of the carrier are `2/q`-close in `ℝ × Δ_N^r`. -/
theorem dist_lpt_lt_prod (hq : 0 < q) {r : ℕ} {t : ℝ} {y : Fin r → Fin (N + 1) → ℝ}
    (hd : InDom t y) {c : Fin (r * N + 1) → ℤ} (hc : c ∈ carrier q t y) :
    dist (lpt q c) (t, y) < 2 / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, dist_lpt_lt hq hd hc⟩
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_time_sub_lt hq (mem_carrier.1 hc).2).trans_le ?_
  exact div_le_div_of_nonneg_right (by norm_num) hq'.le

/-- **Generic equivariant PL approximation of a homotopy.** A homotopy `Φ`, continuous on
`[0,1] × Π` and equivariant there, is uniformly approximated on `[0,1] × Π` by the interpolation of
symmetrized values `symL Z` (equivariant: `symL_lact`) that are independent on every orbit-free
set of lattice points; so the regularity lemmas `isRegZ_G0`, `isRegZ_G1`, `isRegZ_Gt` and
`Hint_ne_zero_low` apply to it. -/
theorem exists_genericApprox
    (hcont : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => Φ p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd))
    (hΦ : ∀ π, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, Φ t (tupAct π y) = actE π (Φ t y))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q > 0, ∃ Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ,
      (∀ S ⊆ PLat (m + 1) N q, OrbitFree S → GenOK (symL Z) S) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ PiK K dd, ‖Hint q (symL Z) t y - Φ t y‖ < ε := by
  classical
  have hX : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) := isCompact_Icc.prod (isCompact_PiK K dd)
  obtain ⟨δ, hδ, hδX⟩ := Metric.uniformContinuousOn_iff.1
    (hX.uniformContinuousOn_of_continuous hcont) (ε / 2) (half_pos hε)
  set q := ⌈2 / δ⌉₊ + 1 with hqdef
  have hq : 0 < q := Nat.succ_pos _
  have h2q : 2 / (q : ℝ) < δ := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : 2 / δ < q := by
      rw [hqdef, Nat.cast_add, Nat.cast_one]
      exact lt_of_le_of_lt (Nat.le_ceil _) (lt_add_one _)
    rw [div_lt_iff₀ hq']
    rw [div_lt_iff₀ hδ] at h1
    linarith
  obtain ⟨Z, hZ, hZgen⟩ := exists_generic (d := d)
    ((PLat (m + 1) N q).powerset.filter OrbitFree) (fun S hS => (mem_filter.1 hS).2)
    ((((m + 1).factorial : ℝ)⁻¹) • sample K dd Φ q) (PLat (m + 1) N q) (half_pos hε)
  rw [symL_sample hΦ] at hZ
  refine ⟨q, hq, Z, fun S hS hof => hZgen S (mem_filter.2 ⟨mem_powerset.2 hS, hof⟩), ?_⟩
  intro t ht y hy
  have hd : InDom t y := ⟨ht, fun i => hy.1.1 i⟩
  refine norm_Hint_sub_lt (W := sample K dd Φ q) hd fun c hc => ?_
  have hcX : lpt q c ∈ Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd :=
    ⟨ltime_mem_Icc hq (mem_carrier.1 hc).1, lpt_mem_PiK hq hy ht hc⟩
  have h1 := hZ c (mem_carrier.1 hc).1
  have h2 := hδX _ hcX (t, y) ⟨ht, hy⟩ ((dist_lpt_lt_prod hq hd hc).trans h2q)
  rw [dist_eq_norm] at h2
  rw [sample_eq hcX] at h1 ⊢
  linarith

end Approx

/-! ### Compactness of the low-dimensional part of `Π` -/

/-- A closed face is compact. -/
theorem isCompact_face_cell (σ : Finset (Fin (N + 1))) : IsCompact (face σ) := by
  have hcl : IsClosed (face σ) := by
    have h : face σ = Simplex N ∩ ⋂ v, ⋂ (_ : v ∉ σ), {x : Fin (N + 1) → ℝ | x v = 0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx, hs⟩
        exact ⟨hx, fun v hv => notMem_supp.1 fun h => hv (hs h)⟩
      · rintro ⟨hx, h0⟩
        exact ⟨hx, fun v hv => Classical.byContradiction fun h => mem_supp.1 hv (h0 v h)⟩
    rw [h]
    exact (isClosed_Simplex N).inter (isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const)
  exact (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun x hx v _ => ⟨hx.1.1 v, Simplex_le_one hx.1 v⟩

/-- The closed cells of `Π` of dimension `< md`. -/
def lowPart (K : Cx N) (dd : Fin (m + 1) → ℕ) (k : ℕ) : Set (Fin (m + 1) → Fin (N + 1) → ℝ) :=
  ⋃ ν : Fin (m + 1) → Finset (Fin (N + 1)),
    ⋃ (_ : IsPiCell K dd ν ∧ prodDim ν + 1 ≤ k), Set.pi Set.univ fun i => face (ν i)

theorem isCompact_lowPart (K : Cx N) (dd : Fin (m + 1) → ℕ) (k : ℕ) :
    IsCompact (lowPart K dd k) :=
  isCompact_iUnion fun ν => isCompact_iUnion fun _ =>
    isCompact_univ_pi fun i => isCompact_face_cell (ν i)

theorem lowPart_subset (K : Cx N) (dd : Fin (m + 1) → ℕ) (k : ℕ) :
    lowPart K dd k ⊆ PiK K dd := by
  intro y hy
  simp only [lowPart, Set.mem_iUnion, Set.mem_univ_pi] at hy
  obtain ⟨ν, ⟨hν, -⟩, hy⟩ := hy
  exact mem_PiK_of_face hν hy

theorem mem_lowPart {K : Cx N} {dd : Fin (m + 1) → ℕ} {k : ℕ}
    {y : Fin (m + 1) → Fin (N + 1) → ℝ} (hy : y ∈ PiK K dd)
    (hdim : prodDim (fun i => supp (y i)) + 1 ≤ k) : y ∈ lowPart K dd k := by
  simp only [lowPart, Set.mem_iUnion, Set.mem_univ_pi]
  exact ⟨fun i => supp (y i), ⟨isPiCell_supp_of_mem_PiK hy, hdim⟩,
    fun i => ⟨hy.1.1 i, subset_refl _⟩⟩

theorem tgt_ne_zero_of_mem_lowPart {K : Cx N} {dd : Fin (m + 1) → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hf : IsGP K dd f) {y : Fin (m + 1) → Fin (N + 1) → ℝ}
    (hy : y ∈ lowPart K dd (m * d)) : tgt f y ≠ 0 := by
  simp only [lowPart, Set.mem_iUnion, Set.mem_univ_pi] at hy
  obtain ⟨ν, ⟨hν, hdim⟩, hy⟩ := hy
  intro h0
  rw [tgt_eq_tgtL, tgtL_eq_zero_iff] at h0
  have hemp := hf.2.2.1 ν hν (by rw [Nat.add_sub_cancel]; omega)
  have hmem : y ∈ interPts f ν := ⟨hy, fun i j => (h0 i).trans (h0 j).symm⟩
  rw [hemp] at hmem
  exact hmem

theorem continuousOn_tgt {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f K.space) : ContinuousOn (tgt (m := m) f) (PiK K dd) := by
  have h : ContinuousOn (fun y : Fin (m + 1) → Fin (N + 1) → ℝ => fun i => f (y i)) (PiK K dd) :=
    continuousOn_pi.2 fun i => hf.comp (continuous_apply i).continuousOn
      fun y hy => ⟨(hy.1.1 i).1, (hy.1.1 i).2, hy.2 i⟩
  exact (LinearMap.continuous_of_finiteDimensional (tgtL m d)).comp_continuousOn h

theorem tgtL_ne_zero_of_mem_SW {w : Fin (m + 1) → Fin d → ℝ} (hw : w ∈ SW (m + 1) d) :
    tgtL m d w ≠ 0 := by
  intro h0
  rw [tgtL_eq_zero_iff] at h0
  have hsum : ∑ i, w i = 0 := hw.1
  rw [sum_congr rfl fun i _ => h0 i, sum_const, card_univ, Fintype.card_fin] at hsum
  have hl : w (Fin.last m) = 0 := (smul_eq_zero.1 hsum).resolve_left (Nat.succ_ne_zero m)
  have hw0 : w = 0 := funext fun i => (h0 i).trans hl
  have h1 := hw.2
  simp [hw0] at h1

/-! ### The straight-line homotopy from `tgt f` to `tgtL ∘ g` -/

section Straight

variable {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
  {g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m + 1) → Fin d → ℝ}

variable (f g) in
/-- The straight-line homotopy from `tgt f` to `tgtL ∘ g`. -/
def Kh (t : ℝ) (y : Fin (m + 1) → Fin (N + 1) → ℝ) : Fin (m * d) → ℝ :=
  (1 - t) • tgt f y + t • tgtL m d (g y)

theorem continuousOn_Kh (hf : ContinuousOn f K.space) (hg : ContinuousOn g (PiK K dd)) :
    ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => Kh f g p.1 p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) := by
  have h1 : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => tgt f p.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) :=
    (continuousOn_tgt (m := m) (dd := dd) hf).comp continuous_snd.continuousOn fun p hp => hp.2
  have h2 : ContinuousOn (fun p : ℝ × (Fin (m + 1) → Fin (N + 1) → ℝ) => tgtL m d (g p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ PiK K dd) :=
    ((LinearMap.continuous_of_finiteDimensional (tgtL m d)).comp_continuousOn hg).comp
      continuous_snd.continuousOn fun p hp => hp.2
  exact ((continuous_const.sub continuous_fst).continuousOn.smul h1).add
    (continuous_fst.continuousOn.smul h2)

theorem Kh_tupAct (hg : ∀ π, ∀ x ∈ PiK K dd, g (tupAct π x) = tupAct π (g x))
    (π : Equiv.Perm (Fin (m + 1))) (t : ℝ) {y : Fin (m + 1) → Fin (N + 1) → ℝ}
    (hy : y ∈ PiK K dd) : Kh f g t (tupAct π y) = actE π (Kh f g t y) := by
  rw [Kh, Kh, tgt_tupAct, hg π y hy, tgtL_tupAct, map_add, map_smul, map_smul]

theorem Kh_zero (y : Fin (m + 1) → Fin (N + 1) → ℝ) : Kh f g 0 y = tgt f y := by
  simp [Kh]

theorem Kh_one (y : Fin (m + 1) → Fin (N + 1) → ℝ) : Kh f g 1 y = tgtL m d (g y) := by
  simp [Kh]

end Straight

/-! ### The good homotopy -/

/-- **A good homotopy exists.** -/
theorem exists_isGoodH {K : Cx N} {dd : Fin (m + 1) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}
    (hf : IsGP K dd f) {g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m + 1) → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW (m + 1) d) g) :
    ∃ H : ℝ → (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m * d) → ℝ, IsGoodH K dd f H := by
  have hX := isCompact_PiK K dd
  -- lower bounds for `‖tgt f‖` on the cells of dimension `< md` and for `‖tgtL ∘ g‖` on `Π`
  obtain ⟨η₀, hη₀, hη₀C, -⟩ := exists_eta_delta hX (isCompact_lowPart K dd (m * d))
    (lowPart_subset K dd (m * d)) (continuousOn_tgt (m := m) hf.2.1)
    fun y hy => tgt_ne_zero_of_mem_lowPart hf hy
  obtain ⟨η₁, hη₁, hη₁C, -⟩ := exists_eta_delta hX hX subset_rfl
    ((LinearMap.continuous_of_finiteDimensional (tgtL m d)).comp_continuousOn hg.1)
    fun y hy => tgtL_ne_zero_of_mem_SW (hg.2.1 hy)
  -- a generic approximation of the straight-line homotopy
  obtain ⟨q, hq, Z, hgen, hclose⟩ := exists_genericApprox (Φ := Kh f g)
    (continuousOn_Kh hf.2.1 hg.1) (fun π t _ y hy => Kh_tupAct hg.2.2 π t hy) (lt_min hη₀ hη₁)
  refine ⟨fun t y => Hint q (symL Z) t y, ?_⟩
  refine
    { cont := continuous_Hint q (symL Z)
      equiv := fun π t y => Hint_tupAct q π (actE π) (fun c => symL_lact Z π c) t y
      one_ne := ?_
      low_ne := fun t ht y hy hdim => Hint_ne_zero_low hq hgen ⟨ht.1, ht.2⟩ hy hdim
      close := ?_
      reg0 := fun μ hμ hE => isRegZ_G0 hq hgen hμ hE
      regt := fun τ hτ hk => isRegZ_Gt hq hgen hτ hk }
  · intro y hy h0
    have h0' : Hint q (symL Z) 1 y = 0 := h0
    have h := hclose 1 ⟨zero_le_one, le_rfl⟩ y hy
    rw [Kh_one, h0', zero_sub, norm_neg] at h
    exact absurd (hη₁C y hy) (not_le.2 (h.trans_le (min_le_right _ _)))
  · intro y hy hdim
    have h := hclose 0 ⟨le_rfl, zero_le_one⟩ y hy
    rw [Kh_zero] at h
    exact h.trans_le ((min_le_left _ _).trans (hη₀C y (mem_lowPart hy hdim)))

/-- **`φ_f` is an equivariant coboundary** if `Π` has an `𝔖_{m+1}`-map to `S(W)`. -/
theorem isEqCoboundary_phi_of_srMap {K : Cx N} {dd : Fin (m + 1) → ℕ}
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} (hmd : 1 ≤ m * d) (hf : IsGP K dd f)
    {g : (Fin (m + 1) → Fin (N + 1) → ℝ) → Fin (m + 1) → Fin d → ℝ}
    (hg : IsSrMap tupAct tupAct (PiK K dd) (SW (m + 1) d) g) :
    IsEqCoboundary K dd d (m * d - 1) (phi K dd f) := by
  obtain ⟨H, hH⟩ := exists_isGoodH hf hg
  exact isEqCoboundary_phi_of_isGoodH hmd hf hH

end Obstruction

end AdmissiblePrescribable

end
