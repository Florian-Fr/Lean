module

public import TopComb.TransformationGroups.InvolutionOrder.OddPairing
public import TopComb.TransformationGroups.InvolutionOrder.OddPush

/-!
# Half spaces of odd functions at infinity

Let `S` be diffeomorphic to `Sⁿ`, `n = 2m + 1`, and let `T` be an involution of `S` that extends to
an involution `J` of `ℝⁿ⁺¹`, on the exterior of a ball `J(r h(s)) = r h(T s)`. Let `F` be a real
function on `ℝⁿ⁺¹`, regular at its zeros, with `F ∘ J = -F` and `F(r h(s)) = f(s)` for large `r`.
Then a linear form of the pairing `Ȟᵐ({f ≥ 0}) × Ȟᵐ({f ≤ 0}) → Ȟⁿ(S)` cannot be positive on all
`(x, T^* x)`, `x ≠ 0`, unless `Ȟᵐ({f ≥ 0}; ℚ) = 0` (`TopComb.subsingleton_half_of_involution`).

For the proof let `x` be a class on `{f ≥ 0}` that extends over the half `{F ≥ 0}` of a large ball.
Then `T^* x` extends over `{F ≤ 0}`, so the product of `x` and `T^* x` is zero and `x = 0`. By
duality all classes on `{f ≤ 0}` extend over `{F ≤ 0}`, and by the symmetry `J` all classes on
`{f ≥ 0}` extend over `{F ≥ 0}`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Module unitInterval TauCeti

open scoped Manifold ContDiff

namespace TopComb

/-- The right half circle `{eⁱᵘ : -π/2 ≤ u ≤ π/2}`. -/
abbrev rightArc : Set Circle := circleArc (-(Real.pi / 2)) (Real.pi / 2)

/-- The left half circle `{eⁱᵘ : π/2 ≤ u ≤ 3π/2}`. -/
abbrev leftArc : Set Circle := circleArc (Real.pi / 2) (-(Real.pi / 2) + 2 * Real.pi)

theorem rightArc_union_leftArc : rightArc ∪ leftArc = univ := circleArc_union _ _

section Halves

variable {X : Type} (f : X → ℝ)

/-- The set `{f ≥ 0}`. -/
abbrev upperHalf : Set X := {x | 0 ≤ f x}

/-- The set `{f ≤ 0}`. -/
abbrev lowerHalf : Set X := {x | f x ≤ 0}

theorem upperHalf_union_lowerHalf : upperHalf f ∪ lowerHalf f = univ :=
  eq_univ_of_forall fun x => le_total 0 (f x)

variable [TopologicalSpace X] {f}

theorem isClosed_upperHalf (hf : Continuous f) : IsClosed (upperHalf f) :=
  isClosed_le continuous_const hf

theorem isClosed_lowerHalf (hf : Continuous f) : IsClosed (lowerHalf f) :=
  isClosed_le hf continuous_const

omit [TopologicalSpace X] in
theorem mapsTo_upperHalf {T : X → X} (hT : ∀ x, f (T x) = -f x) :
    MapsTo T (upperHalf f) (lowerHalf f) := fun x (hx : 0 ≤ f x) => by
  change f (T x) ≤ 0
  rw [hT]
  linarith

omit [TopologicalSpace X] in
theorem mapsTo_lowerHalf {T : X → X} (hT : ∀ x, f (T x) = -f x) :
    MapsTo T (lowerHalf f) (upperHalf f) := fun x (hx : f x ≤ 0) => by
  change 0 ≤ f (T x)
  rw [hT]
  linarith

end Halves

section Sectors

variable {X : Type} [TopologicalSpace X] {P : PhasedSpace X} {γ : X → ℂ}

theorem mem_rightArc_iff (z : Circle) : z ∈ rightArc ↔ 0 ≤ (z : ℂ).re := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc hu
  · intro h
    refine ⟨Complex.arg z, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h), ?_⟩
    exact Circle.exp_arg z

theorem mem_leftArc_iff (z : Circle) : z ∈ leftArc ↔ (z : ℂ).re ≤ 0 := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])
  · intro h
    obtain ⟨u, hu, h1⟩ := (mem_rightArc_iff (-z)).2 (by
      rw [Circle.coe_neg, Complex.neg_re]
      linarith)
    refine ⟨u + Real.pi, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    have h2 : Circle.exp Real.pi = -1 := Subtype.ext (by simp)
    rw [Circle.exp_add, h1, h2, neg_mul_neg, mul_one]

theorem PhasedSpace.IsGivenBy.mem_right_iff (h : P.IsGivenBy γ) (x : X) :
    x ∈ P.sector rightArc ↔ 0 ≤ (γ x).re := by
  rw [PhasedSpace.mem_sector, h.mem_binding_iff, mem_rightArc_iff]
  by_cases h0 : γ x = 0
  · simp [h0]
  · rw [or_iff_right h0, ← h.phase_mul_norm x h0, Complex.re_mul_ofReal,
      mul_nonneg_iff_of_pos_right (norm_pos_iff.2 h0)]

theorem PhasedSpace.IsGivenBy.mem_left_iff (h : P.IsGivenBy γ) (x : X) :
    x ∈ P.sector leftArc ↔ (γ x).re ≤ 0 := by
  rw [PhasedSpace.mem_sector, h.mem_binding_iff, mem_leftArc_iff]
  by_cases h0 : γ x = 0
  · simp [h0]
  · rw [or_iff_right h0, ← h.phase_mul_norm x h0, Complex.re_mul_ofReal]
    exact ⟨fun h1 => mul_nonpos_of_nonpos_of_nonneg h1 (norm_nonneg _),
      fun h1 => nonpos_of_mul_nonpos_left h1 (norm_pos_iff.2 h0)⟩

end Sectors

/-- **Half spaces of odd functions in a collared ball.** Let `Y` be a compact phased space with a
collar with boundary `S`, whose interior is an oriented manifold of dimension `2m + 2`, with
`Ȟᵐ⁺¹(Y) = Ȟ²ᵐ⁺¹(Y) = 0`, and let the values of the phase of `Y` on the left half circle be `-1`.
Let `T` be an involution of `S` that extends to a map `J` of `Y`, and suppose that `T` and `J`
exchange the right and the left half. If a linear form of the pairing is positive on `(x, T^* x)`
for all `x ≠ 0`, then the right half of `S` has no cohomology in degree `m`. -/
theorem PhasedCollar.subsingleton_right_of_involution {S Y : Type} [TopologicalSpace S]
    [TopologicalSpace Y] [T2Space S] [CompactSpace S] [T2Space Y] [CompactSpace Y]
    {P : PhasedSpace S} {Q : PhasedSpace Y} (c : PhasedCollar P Q) {m : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [SecondCountableTopology c.interior] [ChartedSpace E c.interior]
    (o : HomologicalOrientation c.interior E (m + 1 + 1 + m)) (hE : finrank ℝ E = m + 1 + 1 + m)
    (hY : Subsingleton (FieldCohomology ℚ (m + 1) Y))
    (hY' : Subsingleton (FieldCohomology ℚ (m + m + 1) Y)) (htO : {Circle.exp Real.pi} ⊆ leftArc)
    (p : c.Push (Circle.exp Real.pi) leftArc htO)
    (hQ : Q.sector leftArc ⊆ Q.sector {Circle.exp Real.pi}) (T : C(S, S)) (hT : ∀ s, T (T s) = s)
    (J : C(Y, Y)) (hJT : ∀ s, J (c.toMap (s, 0)) = c.toMap (T s, 0))
    (hT₁ : MapsTo T (P.sector rightArc) (P.sector leftArc))
    (hT₂ : MapsTo T (P.sector leftArc) (P.sector rightArc))
    (hJ : MapsTo J (Q.sector rightArc) (Q.sector leftArc))
    (hJ' : MapsTo J (Q.sector leftArc) (Q.sector rightArc))
    (ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ)
    (hev : ∀ x ≠ 0, 0 < ev (P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc x (pullClass ℚ m (mapsToMap T hT₂) x))) :
    Subsingleton (FieldCohomology ℚ m (P.sector rightArc)) := by
  have hTT : ∀ x : FieldCohomology ℚ m (P.sector rightArc),
      pullClass ℚ m (mapsToMap T hT₁) (pullClass ℚ m (mapsToMap T hT₂) x) = x := fun x =>
    (pullClass_pullClass (h := .id _) (fun s => Subtype.ext (hT s)) x).trans
      (pullClass_eq_self (fun _ => rfl) x)
  -- classes that extend over the right half vanish
  have hz : c.extendable ℚ m rightArc = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro _ ⟨X, rfl⟩
    by_contra h0
    refine (hev _ h0).ne' ?_
    have h1 : pullClass ℚ m (mapsToMap T hT₂) (c.toBoundary ℚ m rightArc X) =
        c.toBoundary ℚ m leftArc (pullClass ℚ m (mapsToMap J hJ') X) := by
      let f : C(P.sector leftArc, Q.sector rightArc) :=
        ((c.isPhasedMap 0).sectorMap rightArc).comp (mapsToMap T hT₂)
      refine (pullClass_pullClass (h := f) (fun _ => rfl) X).trans
        (pullClass_pullClass (h := f) (fun s => Subtype.ext (hJT s)) X).symm
    rw [h1, c.pairing_eq_zero_of_mem (isClosed_circleArc _ _) (isClosed_circleArc _ _)
      rightArc_union_leftArc hY' ⟨X, rfl⟩ ⟨_, rfl⟩, map_zero]
  -- all classes extend
  have hall : ∀ x : FieldCohomology ℚ m (P.sector rightArc), x = 0 := fun x => by
    obtain ⟨Z, hZ⟩ := c.restrictSector_mem_extendable o hE (isClosed_circleArc _ _)
      rightArc_union_leftArc (circleExp_notMem_circleArc (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])) htO p hY hz
      (pullClass ℚ m (mapsToMap T hT₂) x)
    have hJ₁ : MapsTo J (Q.sector rightArc) (Q.sector {Circle.exp Real.pi}) :=
      fun y hy => hQ (hJ hy)
    have hT₃ : MapsTo T (P.sector rightArc) (P.sector {Circle.exp Real.pi}) := fun s hs => by
      have h1 := hJ₁ (((c.isPhasedMap 0).mem_sector_iff s).2 hs)
      have h2 : J (c.toMap (s, 0)) ∈ Q.sector {Circle.exp Real.pi} := h1
      rw [hJT] at h2
      exact ((c.isPhasedMap 0).mem_sector_iff (T s)).1 h2
    let f : C(P.sector rightArc, Q.sector {Circle.exp Real.pi}) :=
      ((c.isPhasedMap 0).sectorMap _).comp (mapsToMap T hT₃)
    have h1 : c.toBoundary ℚ m rightArc (pullClass ℚ m (mapsToMap J hJ₁) Z) = x := by
      refine (pullClass_pullClass (h := f) (fun s => Subtype.ext (hJT s)) Z).trans ?_
      refine (pullClass_pullClass (f := mapsToMap T hT₃)
        (g := (c.isPhasedMap 0).sectorMap _) (h := f) (fun _ => rfl) Z).symm.trans ?_
      refine (congrArg (pullClass ℚ m (mapsToMap T hT₃)) hZ).trans ?_
      exact (pullClass_pullClass (h := mapsToMap T hT₁) (fun _ => rfl) _).trans (hTT x)
    exact (Submodule.mem_bot ℚ).1 (hz ▸ ⟨_, h1⟩)
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

/-- Regular points of a smooth real function on a manifold. -/
theorem hasFlatChart_of_mfderiv_real {n : ℕ} {S : Type} [TopologicalSpace S]
    [ChartedSpace (Euc n) S] {f : S → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) {s : S}
    (hs : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) :
    HasFlatChart (fun p : S × ℝ => (f p.1 : ℂ) + p.2 * Complex.I) (s, 0) := by
  let e := chartAt (Euc n) s
  have h1 : ContDiffAt ℝ ∞ (f ∘ e.symm) (e s) := by
    have := (contMDiffAt_iff.1 (hf s)).2
    simpa [e, contDiffWithinAt_univ, Function.comp_def] using this
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s = fderiv ℝ (f ∘ e.symm) (e s) := by
    rw [(hf s).mdifferentiableAt (by simp) |>.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, mfld_simps, fderivWithin_univ]
    ext v
    rfl
  rw [h2] at hs
  exact hasFlatChart_real e (mem_chart_source _ s)
    (h1.hasStrictFDerivAt (h1.differentiableAt (by simp)).hasFDerivAt (by simp)) hs

/-- **Half spaces of odd functions at infinity.** Let `h : S ≅ Sⁿ`, `n = 2m + 1`, be a
diffeomorphism and `f` a smooth real function on `S` that is regular at its zeros. Let `F` be a
smooth real function on `ℝⁿ⁺¹` that is regular at its zeros and `J` an involution of `ℝⁿ⁺¹` with
`F ∘ J = -F`, and for `r ≥ ρ` let `F(r h(s)) = f(s)` and `J(r h(s)) = r h(T s)`. If a linear form of
the pairing `(x, y) ↦ δ(x ∪ y)` of `{f ≥ 0}` and `{f ≤ 0}` is positive on `(x, T^* x)` for all
`x ≠ 0`, then `Ȟᵐ({f ≥ 0}; ℚ) = 0`. -/
theorem subsingleton_half_of_involution {n m : ℕ} (hn : n = 2 * m + 1) {S : Type}
    [TopologicalSpace S] [T2Space S] [CompactSpace S] [ChartedSpace (Euc n) S]
    (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {f : S → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hfr : ∀ s, f s = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f s ≠ 0) {F : Euc (n + 1) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hFr : ∀ z, F z = 0 → fderiv ℝ F z ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hFf : ∀ s, ∀ r ≥ ρ, F (r • (h s : Euc (n + 1))) = f s) {J : Euc (n + 1) → Euc (n + 1)}
    (hJ : Continuous J) (hi : Function.Involutive J) (hFJ : ∀ z, F (J z) = -F z) (T : C(S, S))
    (hJT : ∀ s, ∀ r ≥ ρ, J (r • (h s : Euc (n + 1))) = r • (h (T s) : Euc (n + 1)))
    (hT : ∀ s, f (T s) = -f s) (ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ)
    (hev : ∀ x ≠ 0, 0 < ev (closedPairing ℚ m (isClosed_upperHalf hf.continuous)
      (isClosed_lowerHalf hf.continuous) (upperHalf_union_lowerHalf f) x
        (pullClass ℚ m (mapsToMap T (mapsTo_lowerHalf hT)) x))) :
    Subsingleton (FieldCohomology ℚ m (upperHalf f)) := by
  let g : C(S, ℂ) := ⟨fun s => (f s : ℂ), Complex.continuous_ofReal.comp hf.continuous⟩
  let G : Euc (n + 1) → ℂ := fun z => (F z : ℂ)
  have hGc : Continuous G := Complex.continuous_ofReal.comp hF.continuous
  let P := phasedSpaceOf g
  have hP : P.IsGivenBy g := isGivenBy_phasedSpaceOf g
  let Q : PhasedSpace (CollarBall n ρ) :=
    phasedSpaceOf ⟨fun y => G y, hGc.comp continuous_subtype_val⟩
  have hQ : Q.IsGivenBy fun y => G y := isGivenBy_phasedSpaceOf _
  have hG : ∀ s, ∀ r ≥ ρ, G (r • (h.toHomeomorph s : Euc (n + 1))) = g s := fun s r hr =>
    congrArg Complex.ofReal (hFf s r hr)
  let c := coneCollar h.toHomeomorph hρ hP hQ hG
  have hd : finrank ℝ (Euc (n + 1)) = m + 1 + 1 + m := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨_, ⟨o⟩⟩ := exists_orientation_interior_coneCollar h.toHomeomorph hρ hP hQ hG hd
  have htO : {Circle.exp Real.pi} ⊆ leftArc := singleton_subset_iff.2
    ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩
  have hexp : Circle.exp Real.pi = -1 := Subtype.ext (by simp)
  have him : ((Circle.exp Real.pi : Circle) : ℂ).im = 0 := by simp [hexp]
  -- the push
  obtain ⟨Ps, hPs, hPs'⟩ := exists_isPush_real hf.continuous him isOpen_univ isCompact_univ
    (subset_univ _) fun s _ hs => hasFlatChart_of_mfderiv_real hf (hfr s hs)
  obtain ⟨Pe, hPe, hPe'⟩ := exists_isPush_real hF.continuous him
    (O := ball (0 : Euc (n + 1)) (ρ + 1)) (C := closedBall 0 (ρ + 1 / 2)) isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)) fun z _ hz =>
      hasFlatChart_real (OpenPartialHomeomorph.refl _) (mem_univ z)
        (hF.contDiffAt.hasStrictFDerivAt (hF.differentiable (by simp) z).hasFDerivAt (by simp))
        (hFr z hz)
  obtain ⟨p⟩ := coneCollar_nonempty_push h.toHomeomorph hρ hP hQ hG htO hPs hPs' hPe hPe'
  -- the involution of the ball
  have hball : ∀ y : CollarBall n ρ, J y ∈ closedBall (0 : Euc (n + 1)) (ρ + 1) := fun y => by
    have hpol : ∀ z : Euc (n + 1), ρ ≤ ‖z‖ → ‖J z‖ = ‖z‖ := fun z hz => by
      have hz0 : 0 < ‖z‖ := hρ.trans_le hz
      have h1 : z = ‖z‖ • (h (h.symm ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz0.ne'])⟩) : Euc (n + 1)) := by
        rw [h.apply_symm_apply]
        exact (smul_inv_smul₀ hz0.ne' z).symm
      rw [h1, hJT _ _ hz, norm_smul_usph hz0.le, norm_smul_usph hz0.le]
    rw [mem_closedBall_zero_iff]
    by_contra! h1
    have h2 := hpol (J y) (by linarith)
    rw [hi] at h2
    linarith [mem_closedBall_zero_iff.1 y.2]
  let J' : C(CollarBall n ρ, CollarBall n ρ) :=
    ⟨fun y => ⟨J y, hball y⟩, by fun_prop⟩
  have hY : ContractibleSpace (CollarBall n ρ) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self (by linarith)⟩
  have hTT : ∀ s, T (T s) = s := fun s => by
    have h1 := hi (ρ • (h s : Euc (n + 1)))
    rw [hJT s ρ le_rfl, hJT _ ρ le_rfl] at h1
    exact h.injective (Subtype.ext (smul_right_injective _ hρ.ne' h1))
  -- the halves
  have hSr : ∀ s, s ∈ P.sector rightArc ↔ 0 ≤ f s := hP.mem_right_iff
  have hSl : ∀ s, s ∈ P.sector leftArc ↔ f s ≤ 0 := hP.mem_left_iff
  have hYr : ∀ y, y ∈ Q.sector rightArc ↔ 0 ≤ F y := hQ.mem_right_iff
  have hYl : ∀ y, y ∈ Q.sector leftArc ↔ F y ≤ 0 := hQ.mem_left_iff
  have key : ∀ (A B : Set S) (_ : A = upperHalf f) (_ : B = lowerHalf f) (hA : IsClosed A)
      (hB : IsClosed B) (hAB : A ∪ B = univ) (hBA : MapsTo T B A), (∀ x ≠ 0,
        0 < ev (closedPairing ℚ m hA hB hAB x (pullClass ℚ m (mapsToMap T hBA) x))) ∧
      (Subsingleton (FieldCohomology ℚ m A) →
        Subsingleton (FieldCohomology ℚ m (upperHalf f))) := by
    rintro _ _ rfl rfl hA hB hAB hBA
    exact ⟨hev, id⟩
  have hT₂ : MapsTo T (P.sector leftArc) (P.sector rightArc) := fun s hs => by
    rw [hSr, hT]
    linarith [(hSl s).1 hs]
  obtain ⟨h₁, h₂⟩ := key _ _ (Set.ext hSr) (Set.ext hSl)
    (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
    (PhasedSpace.isClosed_sector (isClosed_circleArc _ _))
    (PhasedSpace.sector_union_eq_univ rightArc_union_leftArc) hT₂
  refine h₂ (c.subsingleton_right_of_involution o hd
    (Cech.subsingleton_cohomology_of_contractibleSpace _ m)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ (m + m)) htO p (fun y hy => ?_) T hTT J'
    (fun s => Subtype.ext ?_) (fun s hs => ?_) hT₂ (fun y hy => ?_) (fun y hy => ?_) ev h₁)
  · refine hQ.mem_page_iff.2 ⟨-F y, by linarith [(hYl y).1 hy], ?_⟩
    simp [G, hexp]
  · exact hJT s _ (by simp)
  · rw [hSl, hT]
    linarith [(hSr s).1 hs]
  · rw [hYl]
    change F (J y) ≤ 0
    rw [hFJ]
    linarith [(hYr y).1 hy]
  · rw [hYr]
    change 0 ≤ F (J y)
    rw [hFJ]
    linarith [(hYl y).1 hy]

end TopComb
