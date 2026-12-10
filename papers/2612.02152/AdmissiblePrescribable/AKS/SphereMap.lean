module

public import AdmissiblePrescribable.AKS.PushDegree
public import PaperLib.AlgebraicTopology.Sphere.HopfClassification

@[expose] public section

/-!
# The sphere map `φ = Ψ(2·)/‖Ψ(2·)‖`

* `PushHyp.sphereDegree_phi`: `deg φ = 1 + ∑ᵢ (if tw i then 1 else -1)`;
* `psi_map`, `phi_map`: `Ψ` and `φ` commute with every linear isometry that commutes with `J`
  and permutes the points and flags;
* `PushHyp.nullhomotopic_phi`: if the degree sum is `0`, then `φ` is null-homotopic (Hopf).
-/

noncomputable section

open Finset Metric TauCeti

namespace AdmissiblePrescribable.AKS

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {ι : Type*} [Fintype ι]

/-- `φ(x) = Ψ(2x) / ‖Ψ(2x)‖`. -/
def phi (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V) (tw : ι → Bool) (x : V) : V :=
  ‖psi J δ pt tw ((2 : ℝ) • x)‖⁻¹ • psi J δ pt tw ((2 : ℝ) • x)

/-! ## Equivariance -/

theorem pushTerm_map (J : V →L[ℝ] V) (δ : ℝ) (a : V ≃ₗᵢ[ℝ] V) (hJ : ∀ x, J (a x) = a (J x))
    (y : V) (tw : Bool) (x : V) :
    pushTerm J δ (a y) tw (a x) = a (pushTerm J δ y tw x) := by
  have hn : ‖a x‖ = ‖x‖ := a.norm_map x
  have hd : ‖‖a x‖⁻¹ • a x - a y‖ = ‖‖x‖⁻¹ • x - y‖ := by
    rw [hn, ← map_smul, ← map_sub, a.norm_map]
  have hi : ⟪a x, J (a y)⟫ = ⟪x, J y⟫ := by rw [hJ, a.inner_map_map]
  unfold pushTerm
  rw [hd, hi, hn, hJ, map_add]
  congr 1
  · split_ifs <;> simp
  · rw [map_smul]

theorem psi_map (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V) (tw : ι → Bool) (a : V ≃ₗᵢ[ℝ] V)
    (σ : Equiv.Perm ι) (hJ : ∀ x, J (a x) = a (J x)) (hpt : ∀ i, pt (σ i) = a (pt i))
    (htw : ∀ i, tw (σ i) = tw i) (x : V) :
    psi J δ pt tw (a x) = a (psi J δ pt tw x) := by
  unfold psi
  rw [map_sub, map_sum, ← Equiv.sum_comp σ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpt, htw, pushTerm_map J δ a hJ]

theorem phi_map (J : V →L[ℝ] V) (δ : ℝ) (pt : ι → V) (tw : ι → Bool) (a : V ≃ₗᵢ[ℝ] V)
    (σ : Equiv.Perm ι) (hJ : ∀ x, J (a x) = a (J x)) (hpt : ∀ i, pt (σ i) = a (pt i))
    (htw : ∀ i, tw (σ i) = tw i) (x : V) :
    phi J δ pt tw (a x) = a (phi J δ pt tw x) := by
  unfold phi
  rw [← map_smul, psi_map J δ pt tw a σ hJ hpt htw, a.norm_map, map_smul]

/-! ## The degree -/

namespace PushHyp

variable {J : V →L[ℝ] V} {δ : ℝ} {pt : ι → V} {tw : ι → Bool}

theorem psi_two_smul_ne_zero (h : PushHyp J δ pt) {x : V} (hx : x ∈ sphere (0 : V) 1) :
    psi J δ pt tw ((2 : ℝ) • x) ≠ 0 := by
  refine h.psi_ne_zero_of_norm_eq_two ?_
  rw [mem_sphere_zero_iff_norm] at hx
  rw [norm_smul, hx]; norm_num

theorem phi_mapsTo (h : PushHyp J δ pt) :
    Set.MapsTo (phi J δ pt tw) (sphere (0 : V) 1) (sphere (0 : V) 1) := by
  intro x hx
  rw [mem_sphere_zero_iff_norm, phi, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (h.psi_two_smul_ne_zero hx))]

theorem continuousOn_phi (h : PushHyp J δ pt) :
    ContinuousOn (phi J δ pt tw) (sphere (0 : V) 1) := by
  have hc : Continuous fun x : V => psi J δ pt tw ((2 : ℝ) • x) :=
    (continuous_psi J δ pt tw).comp (continuous_const_smul _)
  exact (hc.norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 (h.psi_two_smul_ne_zero hx)).smul
    hc.continuousOn

/-- The radial extension of `φ` is continuous. -/
theorem continuous_radial_phi (h : PushHyp J δ pt) :
    Continuous fun x : V => ‖x‖ • phi J δ pt tw (‖x‖⁻¹ • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [ContinuousAt, norm_zero, zero_smul, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun z : V => ‖z‖) (fun _ => norm_nonneg _) (fun z => ?_) ?_
    · by_cases hz : z = 0
      · simp [hz]
      · have hm := h.phi_mapsTo (tw := tw) (x := ‖z‖⁻¹ • z) (by
          rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hz)
        rw [mem_sphere_zero_iff_norm] at hm
        rw [norm_smul, hm, norm_norm, mul_one]
    · simpa using (continuous_norm (E := V)).tendsto 0
  · have hn : ContinuousAt (fun z : V => ‖z‖⁻¹ • z) x :=
      (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
    refine continuous_norm.continuousAt.smul ?_
    have hu : ‖x‖⁻¹ • x ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hx
    have hc : Continuous fun x : V => psi J δ pt tw ((2 : ℝ) • x) :=
      (continuous_psi J δ pt tw).comp (continuous_const_smul _)
    have hφ : ContinuousAt (phi J δ pt tw) (‖x‖⁻¹ • x) := by
      unfold phi
      exact (hc.continuousAt.norm.inv₀ (norm_ne_zero_iff.2 (h.psi_two_smul_ne_zero hu))).smul
        hc.continuousAt
    exact ContinuousAt.comp (g := phi J δ pt tw) (f := fun z : V => ‖z‖⁻¹ • z) hφ hn

/-- **The degree of `φ`.** -/
theorem sphereDegree_phi [FiniteDimensional ℝ V] [Nontrivial V] (h : PushHyp J δ pt) :
    (BrouwerDegree.sphereMapOfMapsTo (phi J δ pt tw) h.continuousOn_phi
      h.phi_mapsTo).sphereDegree = 1 + ∑ i, (if tw i then 1 else -1 : ℤ) := by
  rw [← BrouwerDegree.brouwerDegree_radial_eq_sphereDegree _ h.continuousOn_phi h.phi_mapsTo
    (by norm_num : (0 : ℝ) < 2), ← h.brouwerDegree_psi (tw := tw)]
  symm
  refine brouwerDegree_eq_of_segment_ne isOpen_ball isBounded_ball
    (continuous_psi J δ pt tw).continuousOn h.continuous_radial_phi.continuousOn ?_
  intro t ht x hx
  rw [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere_zero_iff_norm] at hx
  have hψ := h.psi_ne_zero_of_norm_eq_two (tw := tw) hx
  have h2 : ∀ y : V, (2 : ℝ) • ((2 : ℝ)⁻¹ • y) = y := fun y => by rw [smul_smul]; norm_num
  simp only [phi, hx, h2]
  rw [smul_smul, smul_smul, ← add_smul]
  refine smul_ne_zero ?_ hψ
  have hpos : 0 < ‖psi J δ pt tw x‖ := norm_pos_iff.2 hψ
  have : 0 < (1 - t) + 2 * ‖psi J δ pt tw x‖⁻¹ * t ∨ False := by
    left
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0; norm_num
    · have : 0 < 2 * ‖psi J δ pt tw x‖⁻¹ * t := by positivity
      linarith [ht.2]
  rcases this with h' | h'
  · have e : 1 - t + t * 2 * ‖psi J δ pt tw x‖⁻¹ = 1 - t + 2 * ‖psi J δ pt tw x‖⁻¹ * t := by
      ring
    rw [e]; exact h'.ne'
  · exact h'.elim

/-- **Hopf**: if the degree sum vanishes, `φ` is null-homotopic. -/
theorem nullhomotopic_phi {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (hV : 2 ≤ Module.finrank ℝ V) {J : V →L[ℝ] V}
    {pt : ι → V} (h : PushHyp J δ pt) (hsum : 1 + ∑ i, (if tw i then 1 else -1 : ℤ) = 0) :
    (BrouwerDegree.sphereMapOfMapsTo (phi J δ pt tw) h.continuousOn_phi
      h.phi_mapsTo).Nullhomotopic := by
  rw [ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero hV, h.sphereDegree_phi, hsum]

end PushHyp

end AdmissiblePrescribable.AKS
