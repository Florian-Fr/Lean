module

public import TopComb.MiddleDimension.BallFunction
public import DifferentialGeometry.Topology.Cobordism.HCobordism
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# Boundaries of contractible manifolds

Let `X` be a contractible manifold of dimension `m ≥ 6` with a smooth open collar over a simply
connected manifold `S`. Then `S` is diffeomorphic to the sphere of dimension `m - 1`: the part of
`X` between a small ball and the collar is an h-cobordism, and the h-cobordism theorem gives a
diffeomorphism of `X` that carries the boundary of the ball to a copy of `S`.

* `TopComb.MiddleDimension.exists_diffeomorph_of_strip`: the h-cobordism theorem for the strip of a
  function on a manifold modelled on a finite-dimensional space;
* `TopComb.MiddleDimension.contractibleSpace_le_dist`: the part `{f ≥ δ}` of a contractible manifold
  with a collar is contractible;
* `TopComb.MiddleDimension.nonempty_diffeomorph_sphere_of_contractible`: the diffeomorphism from `S`
  to the sphere.
-/

noncomputable section

open Set Function Topology Manifold Module Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open TopComb.SemifreeDisks

open scoped ContDiff Manifold

namespace TopComb.MiddleDimension

section Strip

variable {E H W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]

omit [IsManifold I ∞ W] in
/-- A point is not critical if the function has a nonzero derivative along a curve. -/
theorem not_isCriticalPointAt_of_curve {f : W → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → W}
    {t d : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hd : HasDerivAt (f ∘ γ) d t) (h0 : d ≠ 0) :
    ¬ IsCriticalPointAt I f (γ t) := by
  intro h
  have h1 := mfderiv_comp t (hf.mdifferentiable (by simp) (γ t)) hγ
  rw [show mfderiv I 𝓘(ℝ, ℝ) f (γ t) = 0 from h, mfderiv_eq_fderiv] at h1
  have h2 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h1
  have h3 : fderiv ℝ (f ∘ γ) t 1 = 0 := h2
  rw [hd.hasFDerivAt.fderiv] at h3
  exact h0 (by simpa using h3)

/-- **The h-cobordism theorem for a strip** `f⁻¹[a, b]` in a manifold of dimension at least `6`,
modelled on a finite-dimensional vector space. -/
theorem exists_diffeomorph_of_strip [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space W] [SigmaCompactSpace W] (h6 : 6 ≤ finrank ℝ E) {f : W → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ} (hab : a < b) (hC : IsCompact (f ⁻¹' Icc a b))
    (hreg : ∀ x, f x = a ∨ f x = b → ¬ IsCriticalPointAt I f x)
    (hW : SimplyConnectedSpace (f ⁻¹' Icc a b))
    (hV₀ : SimplyConnectedSpace (f ⁻¹' {a})) (hV₁ : SimplyConnectedSpace (f ⁻¹' {b}))
    (hH : relHomologyVanishes (f ⁻¹' Icc a b) (Subtype.val ⁻¹' (f ⁻¹' {a}))) :
    ∃ Φ : W ≃ₘ^∞⟮I, I⟯ W, ∀ x, f x = a ↔ f (Φ x) = b := by
  let L : E ≃L[ℝ] (Fin (finrank ℝ E) → ℝ) := (finBasis ℝ E).equivFunL
  let I' := I.transContinuousLinearEquiv L
  have : I'.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv I L
  have : IsManifold I' ∞ W := inferInstance
  let D : W ≃ₘ^∞⟮I, I'⟯ W := ContinuousLinearEquiv.toTransContinuousLinearEquiv I W L
  have hcrit (x) (h : IsCriticalPointAt I' f x) : IsCriticalPointAt I f x := by
    have h1 : mfderiv I 𝓘(ℝ, ℝ) (f ∘ D) x =
        (mfderiv I' 𝓘(ℝ, ℝ) f (D x)).comp (mfderiv I I' D x) :=
      mfderiv_comp x ((hf.comp D.symm.contMDiff).mdifferentiable (by simp) _)
        (D.contMDiff.mdifferentiable (by simp) x)
    refine h1.trans ?_
    rw [show mfderiv I' 𝓘(ℝ, ℝ) f (D x) = 0 from h]
    exact ContinuousLinearMap.zero_comp _
  obtain ⟨Φ, -, hΦ⟩ := hcobordism_strip I' h6 f (hf.comp D.symm.contMDiff) hab hC
    (fun x hx h ↦ hreg x hx (hcrit x h)) hW hV₀ hV₁ hH
  refine ⟨(D.trans Φ).trans D.symm, fun x ↦ ?_⟩
  change x ∈ f ⁻¹' {a} ↔ Φ x ∈ f ⁻¹' {b}
  rw [← hΦ]
  exact Φ.injective.mem_set_image.symm

end Strip

variable {X S : Type} [TopologicalSpace X] [TopologicalSpace S]

/-- The part `{f ≥ δ}` of a contractible space with a collar is contractible. -/
theorem contractibleSpace_le_dist [ContractibleSpace X] (c : OpenCollar X S) {δ : ℝ}
    (hδ : δ < c.size) : ContractibleSpace {x | δ ≤ c.dist x} := by
  obtain ⟨g, H, h1, -, h2⟩ := c.exists_push_in hδ
  let K : Set X := {x | δ ≤ c.dist x}
  let r : C(X, K) := ⟨fun x ↦ ⟨g x, h2 x⟩, by fun_prop⟩
  have h3 : (ContinuousMap.id K).Homotopic (r.comp (ContinuousMap.subtypeVal K)) :=
    ⟨{ toFun := fun p ↦ ⟨H (p.1, p.2), le_trans p.2.2 (h1 _ _)⟩
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ Subtype.ext (H.map_zero_left _)
       map_one_left := fun x ↦ Subtype.ext (H.map_one_left _) }⟩
  obtain ⟨p, hp⟩ := (contractible_iff_id_nullhomotopic X).1 inferInstance
  refine (contractible_iff_id_nullhomotopic _).2 ⟨r p, h3.trans ?_⟩
  exact (ContinuousMap.Homotopic.refl r).comp
    (hp.comp (ContinuousMap.Homotopic.refl (ContinuousMap.subtypeVal K)))

/-- The levels of the distance of a collar are copies of `S`. -/
def collarLevelHomeomorph (c : OpenCollar X S) {t : ℝ} (h₀ : 0 < t) (h₁ : t < c.size) :
    S ≃ₜ {x | c.dist x = t} where
  toFun y := ⟨c.param (t, y), c.dist_param t y h₀ h₁⟩
  invFun x := c.proj x
  left_inv y := c.proj_param t y h₀ h₁
  right_inv x := Subtype.ext (by
    have h := c.param_dist x (lt_of_eq_of_lt x.2 h₁)
    rwa [show c.dist x = t from x.2] at h)
  continuous_toFun := (c.continuousOn_param.comp_continuous (by fun_prop)
    fun _ ↦ ⟨h₀, h₁⟩).subtype_mk _
  continuous_invFun := c.continuousOn_proj.comp_continuous continuous_subtype_val
    fun x ↦ lt_of_eq_of_lt x.2 h₁

/-- **Boundaries of contractible manifolds are spheres.** Let `X` be a contractible manifold of
dimension `d + 1 ≥ 6` with a smooth open collar over a simply connected manifold `S`. Then `S` is
diffeomorphic to the sphere of dimension `d`. -/
theorem nonempty_diffeomorph_sphere_of_contractible {F H : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] [ChartedSpace H S] {J : ModelWithCorners ℝ F H} {d : ℕ}
    (hd : 5 ≤ d)
    [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) X] [T2Space X] [SigmaCompactSpace X]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ X] [ContractibleSpace X]
    [SimplyConnectedSpace S] [IsManifold J ∞ S] (c : OpenCollar X S)
    (hc : c.IsSmooth (E := EuclideanSpace ℝ (Fin (d + 1))) J) :
    Nonempty (S ≃ₘ^∞⟮J, 𝓡 d⟯ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let E : Type := EuclideanSpace ℝ (Fin (d + 1))
  have hE : finrank ℝ E = d + 1 := finrank_euclideanSpace_fin
  have hs := c.size_pos
  obtain ⟨s₀⟩ : Nonempty S := inferInstance
  have h34 : c.dist (c.param (3 / 4 * c.size, s₀)) = 3 / 4 * c.size :=
    c.dist_param _ _ (by linarith) (by linarith)
  obtain ⟨χ, hχU, hχ, hχs, hχs'⟩ := exists_ball_chart (E := E)
    (isOpen_lt continuous_const c.continuous_dist : IsOpen {x | c.size / 2 < c.dist x})
    (x := c.param (3 / 4 * c.size, s₀)) (by
      rw [mem_ofPred_eq, h34]
      linarith)
  obtain ⟨ψ, hψ⟩ := exists_isBallFunction c hc.dist hχ hχU hχs
  -- The levels.
  have hsymm {v : E} (hv : ‖v‖ < 6 / 5) : v ∈ χ.target :=
    hψ.ball_subset (mem_ball_zero_iff.2 hv)
  have hψv {v : E} (hv : ‖v‖ < 6 / 5) : ψ (χ.symm v) = ‖v‖ ^ 2 := by
    have h1 := hψ.apply_eq _ (χ.map_target (hsymm hv))
    rw [χ.right_inv (hsymm hv)] at h1
    exact h1 hv
  have hψ₁ {x} (hx : ψ x = 1) : x ∈ χ.source ∧ ‖χ x‖ = 1 := by
    obtain ⟨h1, h2⟩ := hψ.sublevel x hx.le
    refine ⟨h1, ?_⟩
    rw [hψ.apply_eq x h1 (h2.trans_lt (by norm_num))] at hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hx
  have h8 : c.size / 8 < c.size := by linarith
  have h80 : 0 < c.size / 8 := by linarith
  have hreg : ∀ x, ψ x = 1 ∨ ψ x = 9 → ¬ IsCriticalPointAt 𝓘(ℝ, E) ψ x := by
    rintro x (hx | hx)
    · obtain ⟨h1, h2⟩ := hψ₁ hx
      let γ : ℝ → X := fun t ↦ χ.symm (t • χ x)
      have hγ1 : γ 1 = x := by simp only [γ, one_smul, χ.left_inv h1]
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 1 := by
        have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ.symm ((1 : ℝ) • χ x) :=
          hχs'.contMDiffAt (χ.open_target.mem_nhds (by
            rw [one_smul]
            exact χ.map_source h1))
        have h4 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ ↦ t • χ x) 1 :=
          (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
        exact (h3.comp 1 h4).mdifferentiableAt (by simp)
      have h5 : HasDerivAt (ψ ∘ γ) 2 1 := by
        have h6 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 2 1 := by simpa using hasDerivAt_pow 2 (1 : ℝ)
        refine h6.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (a := 0) (b := 6 / 5) (by norm_num)
            (by norm_num)) fun t ht ↦ ?_)
        have h7 : ‖t • χ x‖ = t := by
          rw [norm_smul, h2, mul_one, Real.norm_of_nonneg ht.1.le]
        change ψ (χ.symm (t • χ x)) = _
        rw [hψv (h7.trans_lt ht.2), h7]
      exact hγ1 ▸ not_isCriticalPointAt_of_curve hψ.contMDiff hγ h5 two_ne_zero
    · rw [hψ.eq_iff] at hx
      let γ : ℝ → X := fun t ↦ c.param (t, c.proj x)
      have hγ1 : γ (c.size / 8) = x := by
        change c.param (c.size / 8, _) = x
        rw [← hx]
        exact c.param_dist x (by rw [hx]; exact h8)
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (c.size / 8) := by
        have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, E) ∞ c.param (c.size / 8, c.proj x) :=
          hc.param.contMDiffAt (((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨h80, h8⟩)
        exact (h3.comp (c.size / 8) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
          (by simp)
      have h5 : HasDerivAt (ψ ∘ γ) (-(16 * (1 / c.size))) (c.size / 8) := by
        have h6 : HasDerivAt (fun t : ℝ ↦ 11 - 16 * (t / c.size)) (-(16 * (1 / c.size)))
            (c.size / 8) := (((hasDerivAt_id _).div_const _).const_mul 16).const_sub 11
        refine h6.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioo_mem_nhds (a := 0) (b := c.size / 4) h80
            (by linarith)) fun t ht ↦ ?_)
        have h7 : c.dist (c.param (t, c.proj x)) = t :=
          c.dist_param _ _ ht.1 (ht.2.trans (by linarith))
        change ψ (c.param (t, c.proj x)) = _
        rw [hψ.apply_collar _ (h7.trans_lt ht.2), h7]
      exact hγ1 ▸ not_isCriticalPointAt_of_curve hψ.contMDiff hγ h5 (by
        have : 0 < 1 / c.size := by positivity
        linarith)
  have hle : {x | ψ x ≤ 9} = {x | c.size / 8 ≤ c.dist x} := ext fun x ↦ hψ.le_iff x
  have hK : ContractibleSpace {x : X // ψ x ≤ 9} := by
    have := contractibleSpace_le_dist c h8
    rw [← hle] at this
    exact this
  -- The trivial action of the circle on the ball.
  let a₁ : MulAction Circle X :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let a₂ : DistribMulAction Circle E :=
    { smul := fun _ x ↦ x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun _ ↦ rfl, smul_add := fun _ _ _ ↦ rfl }
  have hB : LinearBall χ ψ (6 / 5) :=
    { one_lt := by norm_num
      smul_mem := fun _ _ h ↦ h
      map_smul := fun _ _ _ ↦ rfl
      ball_subset := hψ.ball_subset
      value := hψ.apply_eq
      sublevel := hψ.sublevel }
  have hrank : 2 < Module.rank ℝ E := by
    rw [← finrank_eq_rank, hE]
    exact_mod_cast (by omega : 2 < d + 1)
  have hcont := hψ.contMDiff.continuous
  have hW : SimplyConnectedSpace (ψ ⁻¹' Icc 1 9) :=
    simplyConnectedSpace_strip hB hcont (by norm_num) hK (fun x ↦ ψ x ∈ Icc 1 9)
      (fun _ ↦ Iff.rfl) hrank
  have hH : relHomologyVanishes (ψ ⁻¹' Icc 1 9) (Subtype.val ⁻¹' (ψ ⁻¹' {1})) :=
    relHomologyVanishes_strip hB hcont (by norm_num) hK (fun x ↦ ψ x ∈ Icc 1 9)
      (fun _ ↦ Iff.rfl)
  have hV₀ : SimplyConnectedSpace (ψ ⁻¹' {1}) := by
    have := TauCeti.simplyConnectedSpace_sphere hrank 0 zero_le_one
    obtain ⟨e, -⟩ := hB.exists_homeomorph (id : X → X) .id (sphere 0 1)
      (fun v hv ↦ by rw [mem_sphere_zero_iff_norm.1 hv]; norm_num) (ψ ⁻¹' {1})
      (fun x hx ↦ ⟨(hψ₁ hx).1, mem_sphere_zero_iff_norm.2 (hψ₁ hx).2⟩)
      fun v hv ↦ ⟨χ.symm v, by
        have h1 := mem_sphere_zero_iff_norm.1 hv
        rw [mem_preimage, hψv (by rw [h1]; norm_num), h1, one_pow]
        rfl, rfl⟩
    exact e.toHomotopyEquiv.simplyConnectedSpace
  have hV₁ : SimplyConnectedSpace (ψ ⁻¹' {9}) := by
    rw [show ψ ⁻¹' {9} = {x | c.dist x = c.size / 8} from ext fun x ↦ hψ.eq_iff x]
    exact (collarLevelHomeomorph c h80 h8).symm.toHomotopyEquiv.simplyConnectedSpace
  have hC : IsCompact (ψ ⁻¹' Icc 1 9) :=
    (c.isCompact _ h80).of_isClosed_subset (isClosed_Icc.preimage hcont)
      fun x hx ↦ (hψ.le_iff x).1 hx.2
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_strip (by rw [hE]; omega) hψ.contMDiff
    (by norm_num : (1 : ℝ) < 9) hC hreg hW hV₀ hV₁ hH
  -- The diffeomorphism.
  have hf₁ (s : S) : ψ (Φ.symm (c.param (c.size / 8, s))) = 1 := by
    rw [hΦ, Φ.apply_symm_apply, hψ.eq_iff]
    exact c.dist_param _ _ h80 h8
  have hg₁ (v : sphere (0 : E) 1) : ‖(v : E)‖ < 6 / 5 := by
    rw [mem_sphere_zero_iff_norm.1 v.2]
    norm_num
  have hg₂ (v : sphere (0 : E) 1) : c.dist (Φ (χ.symm v)) = c.size / 8 := by
    rw [← hψ.eq_iff, ← hΦ, hψv (hg₁ v), mem_sphere_zero_iff_norm.1 v.2, one_pow]
  have : Fact (finrank ℝ E = d + 1) := ⟨hE⟩
  refine ⟨⟨⟨fun s ↦ ⟨χ (Φ.symm (c.param (c.size / 8, s))),
      mem_sphere_zero_iff_norm.2 (hψ₁ (hf₁ s)).2⟩, fun v ↦ c.proj (Φ (χ.symm v)),
      fun s ↦ ?_, fun v ↦ Subtype.ext ?_⟩, ?_, ?_⟩⟩
  · change c.proj (Φ (χ.symm (χ _))) = s
    rw [χ.left_inv (hψ₁ (hf₁ s)).1, Φ.apply_symm_apply, c.proj_param _ _ h80 h8]
  · change χ (Φ.symm (c.param (c.size / 8, c.proj (Φ (χ.symm v))))) = v
    have h1 := c.param_dist (Φ (χ.symm v)) (by rw [hg₂]; exact h8)
    rw [hg₂] at h1
    rw [h1, Φ.symm_apply_apply, χ.right_inv (hsymm (hg₁ v))]
  · refine ContMDiff.codRestrict_sphere (n := d) (f := fun s ↦
      χ (Φ.symm (c.param (c.size / 8, s)))) ?_ _
    refine hχs.comp_contMDiff (Φ.symm.contMDiff.comp (hc.param.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) fun s ↦ ⟨h80, h8⟩)) fun s ↦ (hψ₁ (hf₁ s)).1
  · exact hc.proj.comp_contMDiff (Φ.contMDiff.comp (hχs'.comp_contMDiff
      (contMDiff_coe_sphere (n := d)) fun v ↦ hsymm (hg₁ v)))
      fun v ↦ (hg₂ v).trans_lt h8

end TopComb.MiddleDimension
