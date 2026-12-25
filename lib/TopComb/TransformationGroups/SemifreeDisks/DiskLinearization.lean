module

public import TopComb.TransformationGroups.SemifreeDisks.InvariantFunction
public import TopComb.TransformationGroups.SemifreeDisks.LinearBallExpansion

/-!
# Linearization of a contractible sublevel set

Let the circle act smoothly, semifreely and not trivially on a connected boundaryless manifold `N`
of dimension at least `7`, and let `q ≤ 1` be a compact contractible sublevel set of an invariant
function with simply connected regular boundary. If the fixed point set in it is a disk
(`FixedDisk`), an equivariant chart of `N` with values in an orthogonal representation carries the
sublevel set to the unit ball (`FixedDisk.exists_linearization`). This is the statement that the
proof of Theorem VI.9.1 of Bredon's *Introduction to Compact Transformation Groups* establishes in
the interior of the disk.
-/

@[expose] public section

noncomputable section

open Set Filter Function Manifold Topology Module Metric
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace TopComb.SemifreeDisks

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
  [MulAction Circle N] [ContMDiffSMul (𝓡 1) J ∞ Circle N]

variable (J) in
include J in
/-- A smooth circle action on a connected manifold with an open set of fixed points is trivial. -/
theorem smul_eq_of_isOpen_fixed [PreconnectedSpace N] {S : Set N} (hS : IsOpen S)
    (hSne : S.Nonempty) (hSf : ∀ x ∈ S, ∀ g : Circle, g • x = x) (g : Circle) (x : N) :
    g • x = x := by
  have hcont : ContinuousSMul Circle N :=
    ⟨(contMDiff_smul (I := 𝓡 1) (I' := J) (n := ∞)).continuous⟩
  let F : Set N := {x | ∀ g : Circle, g • x = x}
  have hF : IsClosed F := by
    have : F = ⋂ g : Circle, {x | g • x = x} := by
      ext x
      simp [F]
    rw [this]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const_smul g) continuous_id
  have hclopen : IsClopen (interior F) := by
    refine ⟨isClosed_iff_clusterPt.2 fun x hx ↦ ?_, isOpen_interior⟩
    have hx' : x ∈ closure (interior F) := mem_closure_iff_clusterPt.2 hx
    have hxF : x ∈ F := hF.closure_subset (closure_mono interior_subset hx')
    obtain ⟨V, _, _, _, _, _, _, -, -, χ, hχ⟩ := exists_orthogonal_chart J hxF
    obtain ⟨y, hy, hyF⟩ := mem_closure_iff.1 hx' χ.source χ.open_source hχ.mem_source
    have h1 : IsOpen (χ '' (χ.source ∩ interior F)) :=
      χ.isOpen_image_source_inter isOpen_interior
    have h2 : χ '' (χ.source ∩ interior F) ⊆ fixedSubspace V := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hχ.fixed_iff hz.1).2 (interior_subset hz.2)
    have h3 : fixedSubspace V = ⊤ := (fixedSubspace V).eq_top_of_nonempty_interior'
      ⟨χ y, interior_mono h2 (h1.interior_eq.symm ▸ ⟨y, ⟨hy, hyF⟩, rfl⟩)⟩
    refine mem_interior.2 ⟨χ.source, fun z hz ↦ (hχ.fixed_iff hz).1 fun g ↦ ?_, χ.open_source,
      hχ.mem_source⟩
    exact (h3 ▸ Submodule.mem_top : χ z ∈ fixedSubspace V) g
  have huniv := hclopen.eq_univ (hSne.mono (interior_maximal hSf hS))
  exact interior_subset (huniv ▸ mem_univ x : x ∈ interior F) g

variable [SigmaCompactSpace N] {q : N → ℝ} {Ω : Set U} {j : U → N}

/-- **Linearization of a contractible sublevel set** whose fixed point set is a disk. The chart `e`
is smooth with smooth inverse and equivariant, and it carries `q ≤ 1` onto the closed unit ball of
an orthogonal representation of the circle. -/
theorem FixedDisk.exists_linearization [PreconnectedSpace N] (h7 : 7 ≤ finrank ℝ E)
    (hsemi : ∀ x : N, (∀ g : Circle, g • x = x) ∨ ∀ g : Circle, g • x = x → g = 1)
    (hne : ∃ (g : Circle) (x : N), g • x ≠ x) (h : FixedDisk J q Ω j)
    (hKc : IsCompact {x | q x ≤ 1}) (hK : ContractibleSpace {x // q x ≤ 1})
    (hL : SimplyConnectedSpace {x // q x = 1}) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (_ : DistribMulAction Circle V) (_ : SMulCommClass Circle ℝ V)
      (_ : ContinuousSMul Circle V), finrank ℝ V = finrank ℝ E ∧
      (∀ (g : Circle) (v : V), ‖g • v‖ = ‖v‖) ∧
      ∃ e : OpenPartialHomeomorph N V, ContMDiffOn J 𝓘(ℝ, V) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, V) J ∞ e.symm e.target ∧ {x | q x ≤ 1} ⊆ e.source ∧
        closedBall 0 1 ⊆ e.target ∧ (∀ x ∈ e.source, ‖e x‖ ≤ 1 ↔ q x ≤ 1) ∧
        ∀ (g : Circle), ∀ x ∈ e.source, g • x ∈ e.source ∧ e (g • x) = g • e x := by
  obtain ⟨V, _, _, _, _, _, _, hdim, hiso, L, χ, ρ, hLr, hρ, hρ1, hχ, hχt, hχj⟩ :=
    h.exists_ball_chart
  obtain ⟨ε, ε₁, ψ, hε, hεε₁, hε₁ρ, hψ, hψG, hψB, hψε, hψ1, hψ1', hreg, hfix⟩ :=
    h.exists_adapted_function hiso hLr hρ hρ1 hχ hχt hχj
  have hε1 : ε < 1 := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  -- The representation is not trivial.
  have hVt : ∃ (g : Circle) (v : V), g • v ≠ v := by
    by_contra hn
    obtain ⟨g, x, hgx⟩ := hne
    refine hgx (smul_eq_of_isOpen_fixed J χ.open_source ⟨j 0, hχ.mem_source⟩ (fun y hy ↦ ?_) g x)
    refine (hχ.fixed_iff hy).1 fun g ↦ ?_
    by_contra h1
    exact hn ⟨g, _, h1⟩
  -- The chart in which the small ball is the unit ball.
  let S : V ≃ₜ V := Homeomorph.smulOfNeZero ε⁻¹ (inv_ne_zero hε.ne')
  let χ' : OpenPartialHomeomorph N V := χ.trans S.toOpenPartialHomeomorph
  have hsrc : χ'.source = χ.source := by simp [χ']
  have hχ' (x : N) : χ' x = ε⁻¹ • χ x := rfl
  have hSs (v : V) : S.symm v = ε • v := by
    change (Units.mk0 ε⁻¹ _)⁻¹ • v = _
    rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]
  have hχs (v : V) : χ'.symm v = χ.symm (ε • v) := by
    rw [← hSs]
    rfl
  have htgt (v : V) : v ∈ χ'.target ↔ ε • v ∈ χ.target := by
    change (v ∈ S.toOpenPartialHomeomorph.target ∧ S.symm v ∈ χ.target) ↔ _
    rw [hSs]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hn (v : V) : ‖ε⁻¹ • v‖ = ‖v‖ / ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_eq_div]
  have hχ'd : ContMDiffOn J 𝓘(ℝ, V) ∞ χ' χ'.source := by
    rw [hsrc]
    exact (contDiff_const_smul (𝕜 := ℝ) ε⁻¹).contMDiff.comp_contMDiffOn hχ.smooth
  have hχ's : ContMDiffOn 𝓘(ℝ, V) J ∞ χ'.symm χ'.target := by
    refine (hχ.smooth_symm.comp (t := χ.target) (contDiff_const_smul (𝕜 := ℝ) (F := V)
      ε).contMDiff.contMDiffOn fun v hv ↦ (htgt v).1 hv).congr fun v _ ↦ hχs v
  let ψ' : N → ℝ := fun x ↦ (ε ^ 2)⁻¹ * ψ x
  have hψ' : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ' := contMDiff_const.mul hψ
  have hball : LinearBall χ' ψ' (ε₁ / ε) :=
    { one_lt := (one_lt_div hε).2 hεε₁
      smul_mem := fun g x hx ↦ by
        rw [hsrc] at hx ⊢
        exact hχ.smul_mem g x hx
      map_smul := fun g x hx ↦ by
        rw [hsrc] at hx
        rw [hχ', hχ', hχ.map_smul g x hx, smul_comm g]
      ball_subset := fun v hv ↦ by
        rw [mem_ball_zero_iff, lt_div_iff₀ hε] at hv
        rw [htgt, hχt, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
        linarith
      value := fun x hx hxr ↦ by
        rw [hsrc] at hx
        rw [hχ', hn, div_lt_div_iff_of_pos_right hε] at hxr
        change (ε ^ 2)⁻¹ * ψ x = _
        rw [hψB x hx hxr, hχ', hn, div_pow, inv_mul_eq_div]
      sublevel := fun x hx ↦ by
        have h1 : ψ x ≤ ε ^ 2 := by
          have h2 := (inv_mul_le_iff₀ hε2).1 hx
          rwa [mul_one] at h2
        obtain ⟨h2, h3⟩ := hψε x h1
        rw [hsrc, hχ', hn]
        exact ⟨h2, (div_le_one hε).2 h3⟩ }
  have hb : 1 < (ε ^ 2)⁻¹ := (one_lt_inv₀ hε2).2 (by nlinarith)
  have hle (x : N) : ψ' x ≤ (ε ^ 2)⁻¹ ↔ q x ≤ 1 := by
    rw [← hψ1]
    change (ε ^ 2)⁻¹ * ψ x ≤ _ ↔ _
    exact mul_le_iff_le_one_right (inv_pos.2 hε2)
  have heq (x : N) : ψ' x = (ε ^ 2)⁻¹ ↔ q x = 1 := by
    rw [← hψ1']
    exact mul_eq_left₀ (inv_pos.2 hε2).ne'
  have hcrit {x : N} (hx : IsCriticalPointAt J ψ' x) : IsCriticalPointAt J ψ x := by
    refine hx.of_eventuallyEq_affine (hψ'.mdifferentiable (by simp) x) (a := 0) (b := ε ^ 2)
      (Eventually.of_forall fun y ↦ ?_)
    change ψ y = 0 + ε ^ 2 * ((ε ^ 2)⁻¹ * ψ y)
    rw [mul_inv_cancel_left₀ hε2.ne', zero_add]
  have hK' : ContractibleSpace {x : N // ψ' x ≤ (ε ^ 2)⁻¹} :=
    (Homeomorph.subtype (q := fun x ↦ q x ≤ 1) (Homeomorph.refl N) hle).contractibleSpace_iff.2 hK
  have hL' : SimplyConnectedSpace {x : N // ψ' x = (ε ^ 2)⁻¹} :=
    (Homeomorph.subtype (q := fun x ↦ q x = 1) (Homeomorph.refl N)
      heq).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨Φ, hΦG, hΦ⟩ := exists_equivariant_diffeomorph_of_linearBall h7 hsemi hiso
    (by omega) hVt hψ' (fun g x ↦ congrArg ((ε ^ 2)⁻¹ * ·) (hψG g x)) hχ's hball hb
    (by simpa only [hle] using hKc)
    hK' hL' (fun x hx hc ↦ hreg x ((hψ1' x).2 ((heq x).1 hx)) (hcrit hc))
    fun x hx hfx hc ↦ hfix x ⟨by
        have h1 := (le_inv_mul_iff₀ hε2).1 hx.1
        rwa [mul_one] at h1, (hψ1 x).2 ((hle x).1 hx.2)⟩ hfx (hcrit hc)
  -- The chart.
  have hΦs (g : Circle) (x : N) : Φ.symm (g • x) = g • Φ.symm x := by
    have h1 := hΦG g (Φ.symm x)
    rw [Φ.apply_symm_apply] at h1
    rw [← h1, Φ.symm_apply_apply]
  let e : OpenPartialHomeomorph N V :=
    Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans χ'
  have hesrc (x : N) : x ∈ e.source ↔ Φ.symm x ∈ χ'.source := by
    change (x ∈ univ ∧ _) ↔ _
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hetgt (v : V) : v ∈ e.target ↔ v ∈ χ'.target :=
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩
  have he (x : N) : e x = χ' (Φ.symm x) := rfl
  have hq (x : N) : q x ≤ 1 ↔ ψ' (Φ.symm x) ≤ 1 := by
    rw [← hle, ← hΦ, Φ.apply_symm_apply]
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdim, hiso, e, ?_, ?_, fun x hx ↦ ?_, fun v hv ↦ ?_, fun x hx ↦ ?_,
    fun g x hx ↦ ?_⟩
  · exact hχ'd.comp Φ.symm.contMDiff.contMDiffOn fun x hx ↦ (hesrc x).1 hx
  · exact Φ.contMDiff.comp_contMDiffOn (hχ's.mono fun v hv ↦ (hetgt v).1 hv)
  · exact (hesrc x).2 (hball.sublevel _ ((hq x).1 hx)).1
  · exact (hetgt v).2 (hball.mem_target ((mem_closedBall_zero_iff.1 hv).trans_lt hball.one_lt))
  · rw [hq, he, hball.le_iff]
    exact ⟨fun h1 ↦ ⟨(hesrc x).1 hx, h1⟩, fun h1 ↦ h1.2⟩
  · have h1 := (hesrc x).1 hx
    rw [hesrc, he, he, hΦs]
    exact ⟨hball.smul_mem g _ h1, hball.map_smul g _ h1⟩

end TopComb.SemifreeDisks
