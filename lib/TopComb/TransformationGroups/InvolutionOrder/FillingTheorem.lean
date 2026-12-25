module

public import Mathlib.Geometry.Manifold.HasGroupoid
public import TopComb.CechBorel.FixedPointExercises.CollapsedProducts
public import TopComb.TransformationGroups.InvolutionOrder.ArcsCircle
public import TopComb.TransformationGroups.InvolutionOrder.FillingCollar
public import TopComb.TransformationGroups.InvolutionOrder.FillingDefining
public import TopComb.TransformationGroups.InvolutionOrder.FillingFixedCohomology

@[expose] public section

/-!
# Involutions of `ℝ²ᵐ⁺²` with a conical end and the pages of the fixed set at infinity

Let `S` be diffeomorphic to `S²ᵐ⁺¹`, `m ≥ 1`, with a phase `φ` on the complement of a connected
closed submanifold `K` of codimension two, given by a smooth complex function that is regular at its
zero set `K`. Suppose that there is a smooth involution `J` of `ℝ²ᵐ⁺²` whose fixed set `F` is,
outside of a ball, the cone over `K`.

The phase `φ` extends to the complement of `F` in a ball, and the pages of the ball can be pushed
off `F`. By the theorem of P. A. Smith, `F` has no rational cohomology in positive degrees. So
`TopComb.PhasedCollar.subsingleton_page_of_arcs`, the theorem on the pages of a filling, applies to
the ball: if the monodromy of the pages of `S` is, up to a number of copies, an endomorphism `h` of
finite order of a rational vector space without invariant subspaces, and the pairing of the pages is
the sum of the same nonzero `h`-invariant form on the copies, then the pages of `S` have no rational
cohomology in degree `m` (`TopComb.subsingleton_page_of_involution`).
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval TauCeti

open scoped Manifold ContDiff

namespace TopComb

variable {n : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (Euc n) S]

/-- **Smooth functions are coordinates of a chart near regular points.** -/
theorem hasFlatChart_of_mfderiv {γ : S → ℂ}
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ) {s : S}
    (hs : Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s)) : HasFlatChart γ s := by
  let e := chartAt (Euc n) s
  have h1 : ContDiffAt ℝ ∞ (γ ∘ e.symm) (e s) := by
    have := (contMDiffAt_iff.1 (hγ s)).2
    simpa [e, contDiffWithinAt_univ, Function.comp_def] using this
  have h2 : mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s = fderiv ℝ (γ ∘ e.symm) (e s) := by
    rw [(hγ s).mdifferentiableAt (by simp) |>.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, mfld_simps,
      fderivWithin_univ]
    ext v
    rfl
  refine HasFlatChart.of_comp e (mem_chart_source _ s) ?_
  rw [h2] at hs
  exact hasFlatChart_of_hasStrictFDerivAt
    (h1.hasStrictFDerivAt (h1.differentiableAt (by simp)).hasFDerivAt (by simp)) hs

/-- **The cone of a function**: a smooth function `γ` on `S ≅ Sⁿ` gives the function
`r h(s) ↦ γ(s)` on `ℝⁿ⁺¹ ∖ 0`, which is regular where `γ` is. -/
theorem exists_cone_function (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {γ : S → ℂ}
    (hγ : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ c : Euc (n + 1) → ℂ, (∀ s, ∀ r : ℝ, 0 < r → c (r • (h s : Euc (n + 1))) = γ s) ∧
      (∀ z ≠ 0, ContDiffAt ℝ ∞ c z) ∧
      ∀ s, ∀ r : ℝ, 0 < r → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s) →
        Function.Surjective (fderiv ℝ c (r • (h s : Euc (n + 1)))) := by
  classical
  let U : TopologicalSpace.Opens (Euc (n + 1)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hU : ∀ z : U, ‖(z : Euc (n + 1))‖⁻¹ • (z : Euc (n + 1)) ∈ sphere (0 : Euc (n + 1)) 1 :=
    fun z => by
      have hz : (z : Euc (n + 1)) ≠ 0 := z.2
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  let d : U → USph n := Set.codRestrict _ _ hU
  have hd : ContMDiff 𝓘(ℝ, Euc (n + 1)) (𝓡 n) ∞ d := by
    refine ContMDiff.codRestrict_sphere (fun z => ?_) hU
    have hz : (z : Euc (n + 1)) ≠ 0 := z.2
    refine (contMDiffAt_subtype_iff (f := fun w : Euc (n + 1) => ‖w‖⁻¹ • w)).2 ?_
    exact (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id).contMDiffAt
  let c : Euc (n + 1) → ℂ := fun z => if hz : z ∈ U then γ (h.symm (d ⟨z, hz⟩)) else 0
  have hc : ∀ s, ∀ r : ℝ, 0 < r → c (r • (h s : Euc (n + 1))) = γ s := fun s r hr => by
    have h1 : ‖r • (h s : Euc (n + 1))‖ = r := norm_smul_usph hr.le _
    have hz : r • (h s : Euc (n + 1)) ∈ U := fun h2 => by
      rw [mem_singleton_iff.1 h2, norm_zero] at h1
      exact hr.ne h1
    have h2 : d ⟨r • (h s : Euc (n + 1)), hz⟩ = h s := Subtype.ext (by
      change ‖r • (h s : Euc (n + 1))‖⁻¹ • r • (h s : Euc (n + 1)) = _
      rw [h1, inv_smul_smul₀ hr.ne'])
    exact (dite_eq_left hz).trans (congrArg γ ((congrArg h.symm h2).trans (h.symm_apply_apply s)))
  have hcs : ∀ z ≠ 0, ContDiffAt ℝ ∞ c z := fun z hz => by
    have hz' : z ∈ U := hz
    refine contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz'⟩)).1 ?_)
    refine ((hγ.comp (h.symm.contMDiff.comp hd)) _).congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact dite_eq_left w.2
  refine ⟨c, hc, hcs, fun s r hr hs => ?_⟩
  let ψ : S → Euc (n + 1) := fun x => r • (h x : Euc (n + 1))
  have hψ : ContMDiff (𝓡 n) 𝓘(ℝ, Euc (n + 1)) ∞ ψ :=
    ((contDiff_const_smul r).contMDiff (n := ∞)).comp
      ((contMDiff_coe_sphere (n := n)).comp h.contMDiff)
  have hz : ψ s ≠ 0 := fun h2 => by
    have h1 : ‖ψ s‖ = r := norm_smul_usph hr.le _
    rw [h2, norm_zero] at h1
    exact hr.ne h1
  have h3 : c ∘ ψ = γ := funext fun x => hc x r hr
  have h4 := mfderiv_comp s ((hcs _ hz).contMDiffAt.mdifferentiableAt (by simp))
    ((hψ s).mdifferentiableAt (by simp))
  rw [h3, mfderiv_eq_fderiv] at h4
  rw [h4] at hs
  exact Function.Surjective.of_comp hs

/-! ### The interior and the cohomology of the ball -/

section Collar

variable {S : Type} [TopologicalSpace S] [CompactSpace S] (h : S ≃ₜ USph n) {ρ : ℝ} (hρ : 0 < ρ)
  {P : PhasedSpace S} {γ : S → ℂ} (hP : P.IsGivenBy γ) {Q : PhasedSpace (CollarBall n ρ)}
  {G : Euc (n + 1) → ℂ} (hQ : Q.IsGivenBy fun y => G y)
  (hG : ∀ s, ∀ r ≥ ρ, G (r • (h s : Euc (n + 1))) = γ s)

/-- **The interior of the ball** is an oriented manifold. -/
theorem exists_orientation_interior_coneCollar {d : ℕ} (hd : finrank ℝ (Euc (n + 1)) = d) :
    ∃ _ : ChartedSpace (Euc (n + 1)) (coneCollar h hρ hP hQ hG).interior,
      Nonempty (HomologicalOrientation (coneCollar h hρ hP hQ hG).interior (Euc (n + 1)) d) := by
  let W := (coneCollar h hρ hP hQ hG).interior
  let j : W → Euc (n + 1) := fun y => (y : CollarBall n ρ)
  have hW : ∀ y : CollarBall n ρ, y ∈ W ↔ ‖(y : Euc (n + 1))‖ < ρ + 1 := fun y => by
    refine (not_congr (mem_coneCollar_boundary_iff h hρ hP hQ hG y)).trans ?_
    exact (mem_closedBall_zero_iff.1 y.2).lt_iff_ne.symm
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hr : range j = ball 0 (ρ + 1) := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, rfl⟩
      exact mem_ball_zero_iff.2 ((hW y).1 y.2)
    · exact ⟨⟨⟨z, ball_subset_closedBall hz⟩, (hW _).2 (mem_ball_zero_iff.1 hz)⟩, rfl⟩
  have hjo : IsOpenEmbedding j := ⟨hj, hr ▸ isOpen_ball⟩
  have hc : ContractibleSpace (ball (0 : Euc (n + 1)) (ρ + 1)) :=
    (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self (by linarith)⟩
  have : ContractibleSpace W :=
    (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).contractibleSpace
  have : Nonempty W := inferInstance
  let _ : ChartedSpace (Euc (n + 1)) W := hjo.singletonChartedSpace
  exact ⟨inferInstance, HomologicalOrientation.nonempty_of_simplyConnectedSpace hd⟩

end Collar

/-- **Classes of the zero set in a ball.** Let the zero set of `G` be the fixed set of a smooth
involution of `ℝⁿ⁺¹`, and let `G(r h(s)) = γ(s)` for `r ≥ ρ`. Then the zero set of `G` in the ball
of radius `ρ + 1` has no rational cohomology in positive degrees. -/
theorem subsingleton_cohomology_binding {S : Type} {h : S ≃ USph n} {ρ : ℝ} (hρ : 0 < ρ)
    {γ : S → ℂ} {Q : PhasedSpace (CollarBall n ρ)} {G : Euc (n + 1) → ℂ}
    (hQ : Q.IsGivenBy fun y => G y)
    (hG : ∀ s, ∀ r ≥ ρ, G (r • (h s : Euc (n + 1))) = γ s) {J : Euc (n + 1) → Euc (n + 1)}
    (hJ : ContDiff ℝ ∞ J) (hi : Function.Involutive J) (hGJ : ∀ z, G z = 0 ↔ J z = z) {j : ℕ}
    (hj : 0 < j) : Subsingleton (FieldCohomology ℚ j Q.binding) := by
  have : CompactSpace Q.binding := isCompact_iff_compactSpace.1 Q.isClosed_binding.isCompact
  have hb : ∀ y : CollarBall n ρ, y ∈ Q.binding ↔ J y = y := fun y =>
    (hQ.mem_binding_iff y).trans (hGJ y)
  let a : Euc (n + 1) → ℝ := fun z => (ρ + 1) / max (ρ + 1) ‖z‖
  have hm : ∀ z : Euc (n + 1), 0 < max (ρ + 1) ‖z‖ := fun z => lt_max_of_lt_left (by linarith)
  have ha : Continuous a := continuous_const.div (by fun_prop) fun z => (hm z).ne'
  have ha0 : ∀ z, 0 ≤ a z := fun z => div_nonneg (by linarith) (hm z).le
  have ha1 : ∀ z : Euc (n + 1), ‖z‖ ≤ ρ + 1 → a z = 1 := fun z hz => by
    simp only [a, max_eq_left hz]
    exact div_self (by linarith)
  have hball : ∀ z, a z • z ∈ closedBall (0 : Euc (n + 1)) (ρ + 1) := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (ha0 z), div_mul_eq_mul_div,
      div_le_iff₀ (hm z)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
  have hfix : ∀ z, J z = z → J (a z • z) = a z • z := fun z hz => by
    by_cases h1 : ‖z‖ ≤ ρ + 1
    · rwa [ha1 z h1, one_smul]
    · have h2 : ρ + 1 < ‖z‖ := not_le.1 h1
      have h0 : 0 < ‖z‖ := by linarith
      let x : USph n := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'])⟩
      have h3 : ∀ r : ℝ, r • (h (h.symm x) : Euc (n + 1)) = (r * ‖z‖⁻¹) • z := fun r => by
        rw [h.apply_symm_apply]
        exact smul_smul _ _ _
      have h4 := hG (h.symm x) ‖z‖ (by linarith)
      have h5 := hG (h.symm x) (ρ + 1) (by linarith)
      rw [h3, mul_inv_cancel₀ h0.ne', one_smul, (hGJ z).2 hz] at h4
      rw [h3, ← h4] at h5
      have h6 : a z = (ρ + 1) * ‖z‖⁻¹ := by
        simp only [a, max_eq_right h2.le, div_eq_mul_inv]
      rw [h6]
      exact (hGJ _).1 h5
  refine subsingleton_cohomology_retract_fixed hJ hi ⟨fun y => ⟨y.1, (hb y.1).1 y.2⟩, by fun_prop⟩
    ⟨fun z => ⟨⟨a z • (z : Euc (n + 1)), hball z⟩, (hb _).2 (hfix z z.2)⟩, by fun_prop⟩
    (fun y => ?_) hj
  refine Subtype.ext (Subtype.ext ?_)
  change a y • ((y : CollarBall n ρ) : Euc (n + 1)) = _
  rw [ha1 _ (mem_closedBall_zero_iff.1 y.1.2), one_smul]

/-! ### The main theorem -/

/-- **Pages of the fixed set at infinity of an involution of `ℝ²ᵐ⁺²`.** Let `h : S ≅ S²ᵐ⁺¹` be a
diffeomorphism, `m ≥ 1`, and let `P` be a phased structure on `S` with connected closed set `K` that
is given by a smooth function which is regular at its zeros. Suppose that there is a smooth
involution `J` of `ℝ²ᵐ⁺²` such that for all large `r` the point `r h(s)` is fixed by `J` if and only
if `s ∈ K`.

Suppose that `Ȟᵐ(S_{[b, b']}; ℚ) → Ȟᵐ(S_u; ℚ)` is bijective for `b ≤ u ≤ b' < b + 2π`. Let `θ` be an
endomorphism of finite order of a finite-dimensional rational vector space `V` without invariant
subspaces other than `0` and `V`, and `β ≠ 0` a `θ`-invariant bilinear form. Let
`Θ : Ȟᵐ(S_a; ℚ) ≅ V × ⋯ × V`. If for `x ∈ Ȟᵐ(S_{[a, a + π]}; ℚ)`, `y ∈ Ȟᵐ(S_{[a + π, a + 2π]}; ℚ)`
one has `Θ(y|_a) = (θ × ⋯ × θ) Θ(x|_a)` whenever `x` and `y` agree on the page over `a + π`, and
`ev(δ(x ∪ y)) = ∑ β(Θ(x|_a)ᵢ, Θ(y|_a)ᵢ)` for a linear form `ev` on `Ȟ²ᵐ⁺¹(S; ℚ)`, then
`Ȟᵐ(S_a; ℚ) = 0`. -/
theorem subsingleton_page_of_involution [T2Space S] [CompactSpace S] {m : ℕ}
    (hm : 1 ≤ m) (hn : n = 2 * m + 1) (h : S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ USph n) {P : PhasedSpace S}
    (hP : ∃ γ : S → ℂ, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ γ ∧ P.IsGivenBy γ ∧
      ∀ s, γ s = 0 → Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, ℂ) γ s))
    (hK : IsConnected P.binding) {J : Euc (n + 1) → Euc (n + 1)} (hJ : ContDiff ℝ ∞ J)
    (hi : Function.Involutive J) (hJK : ∃ R : ℝ, ∀ s, ∀ r > R,
      (J (r • (h s : Euc (n + 1))) = r • (h s : Euc (n + 1)) ↔ s ∈ P.binding))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {ι : Type*} [Fintype ι]
    (a : ℝ) (Θ : FieldCohomology ℚ m (P.sector {Circle.exp a}) ≃ₗ[ℚ] (ι → V))
    (hres : ∀ (b b' u : ℝ) (hu : u ∈ Icc b b'), b' < b + 2 * Real.pi →
      Function.Bijective (P.restrictSector ℚ m (singleton_subset_circleArc hu)))
    {θ : V →ₗ[ℚ] V} {N : ℕ} (hN : 0 < N) (hθ : θ ^ N = 1)
    (hirr : ∀ W : Submodule ℚ V, (∀ x ∈ W, θ x ∈ W) → W = ⊥ ∨ W = ⊤) {β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ}
    (hβ : ∀ x y, β (θ x) (θ y) = β x y) (hβ₀ : β ≠ 0)
    (hmon : ∀ (x : FieldCohomology ℚ m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology ℚ m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      P.restrictSector ℚ m (singleton_subset_circleArc
          (right_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x =
        P.restrictSector ℚ m (singleton_subset_circleArc
          (left_mem_Icc.2 (PhasedCollar.pi_lt_add_two_pi a).le)) y →
        ∀ i, Θ (P.restrictSector ℚ m
            (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y) i =
          θ (Θ (P.restrictSector ℚ m (singleton_subset_circleArc
            (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i))
    (ev : FieldCohomology ℚ (m + m + 1) S →ₗ[ℚ] ℚ)
    (hpair : ∀ (x : FieldCohomology ℚ m (P.sector (circleArc a (a + Real.pi))))
      (y : FieldCohomology ℚ m (P.sector (circleArc (a + Real.pi) (a + 2 * Real.pi)))),
      ev (P.pairing ℚ m (isClosed_circleArc _ _) (isClosed_circleArc _ _)
        (circleArc_union a (a + Real.pi)) x y) =
        ∑ i, β (Θ (P.restrictSector ℚ m (singleton_subset_circleArc
            (left_mem_Icc.2 (le_add_of_nonneg_right Real.pi_pos.le))) x) i)
          (Θ (P.restrictSector ℚ m
            (singleton_subset_circleArc_add (PhasedCollar.pi_lt_add_two_pi a).le) y) i)) :
    Subsingleton (FieldCohomology ℚ m (P.sector {Circle.exp a})) := by
  obtain ⟨γ, hγ, hPγ, hreg⟩ := hP
  obtain ⟨R₀, hR₀⟩ := hJK
  obtain ⟨c, hc, hcs, hcr⟩ := exists_cone_function h hγ
  let R := max R₀ 1
  have hR : 0 < R := lt_max_of_lt_right one_pos
  -- polar coordinates
  have hpol : ∀ z : Euc (n + 1), 0 < ‖z‖ → ∃ s, z = ‖z‖ • (h s : Euc (n + 1)) := fun z hz => by
    refine ⟨h.symm ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne'])⟩, ?_⟩
    rw [h.apply_symm_apply]
    exact (smul_inv_smul₀ hz.ne' z).symm
  have hzero : ∀ z, R < ‖z‖ → (J z = z ↔ c z = 0) := fun z hz => by
    have h0 : 0 < ‖z‖ := hR.trans hz
    obtain ⟨s, hs⟩ := hpol z h0
    rw [hs, hR₀ s _ ((le_max_left _ _).trans_lt hz), hc s _ h0, hPγ.mem_binding_iff]
  have hK' : IsConnected ({z | J z = z} ∩ {z | R + 3 ≤ ‖z‖}) := by
    have h1 : {z | J z = z} ∩ {z | R + 3 ≤ ‖z‖} =
        (fun p : S × ℝ => p.2 • (h p.1 : Euc (n + 1))) '' (P.binding ×ˢ Ici (R + 3)) := by
      refine Subset.antisymm ?_ ?_
      · rintro z ⟨hz, hz'⟩
        have hz'' : R + 3 ≤ ‖z‖ := hz'
        have h2 : R < ‖z‖ := by linarith
        obtain ⟨s, hs⟩ := hpol z (hR.trans h2)
        refine ⟨(s, ‖z‖), ⟨(hR₀ s _ ((le_max_left _ _).trans_lt h2)).1 ?_, hz'⟩, hs.symm⟩
        rw [← hs]
        exact hz
      · rintro _ ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩
        have hr' : R + 3 ≤ r := hr
        refine ⟨(hR₀ s r ((le_max_left _ _).trans_lt (show R < r by linarith))).2 hs, ?_⟩
        change R + 3 ≤ ‖r • (h s : Euc (n + 1))‖
        rwa [norm_smul_usph (by linarith)]
    rw [h1]
    exact (hK.prod isConnected_Ici).image _
      (continuous_snd.smul (continuous_subtype_val.comp (h.continuous.comp
        continuous_fst))).continuousOn
  have hcs' : ∀ z, R < ‖z‖ → ContDiffAt ℝ ∞ c z := fun z hz =>
    hcs z (norm_pos_iff.1 (hR.trans hz))
  obtain ⟨G, hGs, hGJ, hGr, hGc⟩ := exists_defining_function (by omega) hJ hi hR hcs' hzero
    (fun z hz h0 => by
      have h1 : 0 < ‖z‖ := hR.trans hz
      obtain ⟨s, hs⟩ := hpol z h1
      rw [hs]
      refine hcr s _ h1 (hreg s ?_)
      rw [← hc s _ h1, ← hs, h0]) hK'
  let ρ := R + 5
  have hρ : 0 < ρ := by positivity
  have hGρ : ∀ s, ∀ r ≥ ρ, G (r • (h.toHomeomorph s : Euc (n + 1))) = γ s := fun s r hr => by
    have h0 : 0 < r := hρ.trans_le hr
    refine (hGc _ ?_).trans (hc s r h0)
    exact (norm_smul_usph h0.le (h s)).ge.trans' hr
  let Q : PhasedSpace (CollarBall n ρ) :=
    phasedSpaceOf ⟨fun y => G y, hGs.continuous.comp continuous_subtype_val⟩
  have hQ : Q.IsGivenBy fun y => G y := isGivenBy_phasedSpaceOf _
  let C := coneCollar h.toHomeomorph hρ hPγ hQ hGρ
  have hd : finrank ℝ (Euc (n + 1)) = m + 1 + 1 + m := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨_, ⟨o⟩⟩ := exists_orientation_interior_coneCollar h.toHomeomorph hρ hPγ hQ hGρ hd
  obtain ⟨p⟩ := coneCollar_exists_push h.toHomeomorph hρ hPγ hQ hGρ hγ.continuous hGs.continuous
    (fun s hs => hasFlatChart_of_mfderiv hγ (hreg s hs))
    (fun z hz => hasFlatChart_of_hasStrictFDerivAt (hGs.contDiffAt.hasStrictFDerivAt
      (hGs.differentiable (by simp) z).hasFDerivAt (by simp)) (hGr z hz))
    (Circle.exp (a + Real.pi)) _ (PhasedCollar.singleton_subset_pushArc a)
  have : ContractibleSpace (CollarBall n ρ) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self (by linarith)⟩
  exact C.subsingleton_page_of_arcs o hd a Θ p
    (subsingleton_cohomology_binding (h := h.toEquiv) hρ hQ hGρ hJ hi hGJ hm)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ m)
    (Cech.subsingleton_cohomology_of_contractibleSpace _ (m + m))
    hres hN hθ hirr hβ hβ₀ hmon ev hpair

end TopComb
