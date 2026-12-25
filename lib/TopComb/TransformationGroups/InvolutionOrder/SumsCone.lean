module

public import TopComb.TransformationGroups.InvolutionOrder.ArcsCircle
public import TopComb.TransformationGroups.InvolutionOrder.FillingCollar

@[expose] public section

/-!
# Sectors of `ℝⁿ` and of its unit sphere

Let `ℓ : ℝⁿ → ℂ` be linear and onto. For an arc `[b, b']` of the circle that is shorter than the
circle, the closed cone of the points `z = 0` and `z/|z| ∈ [b, b']` of `ℂ` is
`TopComb.arcCone b b'`. The sectors of `ℝⁿ`, of its unit ball and of its unit sphere, given by
`ℓ(v) ∈ arcCone b b'`, are contractible (`TopComb.contractibleSpace_sphere_arcCone`).
-/

noncomputable section

open Set Filter Topology Metric Module unitInterval ComplexConjugate

namespace TopComb

/-- **The cone over an arc**: the points `z` with `z = 0` or `z/|z| ∈ {eⁱᵘ : b ≤ u ≤ b'}`, described
by the angle between `z` and the middle of the arc. -/
def arcCone (b b' : ℝ) : Set ℂ :=
  {z | Real.cos ((b' - b) / 2) * ‖z‖ ≤ (z * conj (Circle.exp ((b + b') / 2) : ℂ)).re}

theorem isClosed_arcCone (b b' : ℝ) : IsClosed (arcCone b b') :=
  isClosed_le (by fun_prop) (Complex.continuous_re.comp (by fun_prop))

theorem zero_mem_arcCone (b b' : ℝ) : (0 : ℂ) ∈ arcCone b b' := by
  simp [arcCone]

theorem exp_mul_conj_re (u v : ℝ) :
    ((Circle.exp u : ℂ) * conj (Circle.exp v : ℂ)).re = Real.cos (u - v) := by
  rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add,
    Circle.coe_exp, Complex.exp_ofReal_mul_I_re, sub_eq_add_neg]

/-- The points of the cone outside `0` are those with a direction in the arc. -/
theorem mul_mem_arcCone_iff {b b' : ℝ} (h : b ≤ b') (h' : b' < b + 2 * Real.pi) {q : ℝ}
    (hq : 0 < q) (t : Circle) : (q * t : ℂ) ∈ arcCone b b' ↔ t ∈ circleArc b b' := by
  have h1 : (q * t : ℂ) ∈ arcCone b b' ↔ Real.cos ((b' - b) / 2) ≤
      ((t : ℂ) * conj (Circle.exp ((b + b') / 2) : ℂ)).re := by
    rw [arcCone, mem_ofPred_eq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hq.le, mul_assoc, Complex.re_ofReal_mul, mul_comm]
    exact mul_le_mul_iff_right₀ hq
  rw [h1]
  constructor
  · intro ht
    obtain ⟨u, rfl⟩ := Circle.exp_surjective t
    obtain ⟨v, hv, he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos u
      ((b + b') / 2 - Real.pi)
    rw [he] at ht ⊢
    rw [exp_mul_conj_re] at ht
    have h2 : |v - (b + b') / 2| ≤ (b' - b) / 2 := by
      by_contra h3
      refine absurd ht (not_le.2 ?_)
      rw [← Real.cos_abs (v - (b + b') / 2)]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) ?_ (not_le.1 h3)
      exact abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h3 := abs_le.1 h2
    exact ⟨v, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [exp_mul_conj_re, ← Real.cos_abs (u - (b + b') / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
    exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- **The sector of a phased space given by a function** is the preimage of a cone. -/
theorem PhasedSpace.IsGivenBy.mem_sector_iff {X : Type} [TopologicalSpace X] {P : PhasedSpace X}
    {γ : X → ℂ} (h : P.IsGivenBy γ) {b b' : ℝ} (hb : b ≤ b') (hb' : b' < b + 2 * Real.pi) (x : X) :
    x ∈ P.sector (circleArc b b') ↔ γ x ∈ arcCone b b' := by
  rw [PhasedSpace.mem_sector, h.mem_binding_iff]
  by_cases hx : γ x = 0
  · simp only [hx, zero_mem_arcCone, true_or]
  · rw [← mul_mem_arcCone_iff hb hb' (norm_pos_iff.2 hx), mul_comm, h.phase_mul_norm x hx]
    simp only [hx, false_or]

theorem smul_mem_arcCone {b b' q : ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : z ∈ arcCone b b') :
    q • z ∈ arcCone b b' := by
  have h : Real.cos ((b' - b) / 2) * ‖z‖ ≤ (z * conj (Circle.exp ((b + b') / 2) : ℂ)).re := hz
  rw [arcCone, mem_ofPred_eq, norm_smul, Real.norm_of_nonneg hq, smul_mul_assoc, Complex.smul_re,
    smul_eq_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left h hq

theorem smul_mem_arcCone_iff {b b' q : ℝ} (hq : 0 < q) {z : ℂ} :
    q • z ∈ arcCone b b' ↔ z ∈ arcCone b b' := by
  refine ⟨fun h => ?_, smul_mem_arcCone hq.le⟩
  have := smul_mem_arcCone (inv_nonneg.2 hq.le) h
  rwa [inv_smul_smul₀ hq.ne'] at this

section Contraction

variable {b b' : ℝ} {z : ℂ}

/-- The cone is star-shaped about the middle of the arc. -/
theorem add_mem_arcCone (hz : z ∈ arcCone b b') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • z + t • (Circle.exp ((b + b') / 2) : ℂ) ∈ arcCone b b' := by
  have h : Real.cos ((b' - b) / 2) * ‖z‖ ≤ (z * conj (Circle.exp ((b + b') / 2) : ℂ)).re := hz
  have h0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  set e := (Circle.exp ((b + b') / 2) : ℂ) with he
  have h1 : (((1 - t) • z + t • e) * conj e).re = (1 - t) * (z * conj e).re + t := by
    rw [add_mul, Complex.add_re, smul_mul_assoc, smul_mul_assoc, Complex.smul_re, Complex.smul_re,
      he, exp_mul_conj_re, sub_self, Real.cos_zero, smul_eq_mul, smul_eq_mul, mul_one]
  have hn1 : ‖(1 - t) • z‖ = (1 - t) * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
  have hn2 : ‖t • e‖ = t := by
    rw [norm_smul, Real.norm_of_nonneg ht.1, he, Circle.norm_coe, mul_one]
  have h2 := norm_add_le ((1 - t) • z) (t • e)
  have h3 := norm_sub_norm_le ((1 - t) • z) (-(t • e))
  rw [sub_neg_eq_add, norm_neg] at h3
  rw [hn1, hn2] at h2 h3
  have hc := Real.neg_one_le_cos ((b' - b) / 2)
  have hc' := Real.cos_le_one ((b' - b) / 2)
  have h4 := mul_le_mul_of_nonneg_left h h0
  rw [arcCone, mem_ofPred_eq, h1]
  rcases le_total 0 (Real.cos ((b' - b) / 2)) with hp | hp
  · nlinarith [mul_le_mul_of_nonneg_left h2 hp, ht.1]
  · nlinarith [mul_le_mul_of_nonpos_left h3 hp, ht.1]

/-- The segments to the middle of the arc do not meet `0`. -/
theorem add_ne_zero_of_mem_arcCone (h : b ≤ b') (h' : b' < b + 2 * Real.pi)
    (hz : z ∈ arcCone b b') {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (1 - t) • z + t • (Circle.exp ((b + b') / 2) : ℂ) ≠ 0 := by
  intro h0
  have h1 : (1 - t) • z = (-t) • (Circle.exp ((b + b') / 2) : ℂ) := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  have h2 : (1 - t) • z ∈ arcCone b b' := smul_mem_arcCone (sub_nonneg.2 ht') hz
  rw [h1, arcCone, mem_ofPred_eq, norm_smul, Circle.norm_coe, mul_one, norm_neg,
    Real.norm_of_nonneg ht.le, smul_mul_assoc, Complex.smul_re, exp_mul_conj_re, sub_self,
    Real.cos_zero, smul_eq_mul, mul_one] at h2
  have h3 : -1 < Real.cos ((b' - b) / 2) := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) le_rfl (by linarith)
  nlinarith

end Contraction

section Sectors

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℂ) (b b' : ℝ)

/-- The sector of a star-shaped set is contractible. -/
theorem contractibleSpace_inter_arcCone {A : Set E} (hA : StarConvex ℝ 0 A) (h0 : (0 : E) ∈ A) :
    ContractibleSpace ↥{v | v ∈ A ∧ ℓ v ∈ arcCone b b'} := by
  refine StarConvex.contractibleSpace (x := 0) (fun v hv s t hs ht hst => ?_)
    ⟨0, h0, by rw [map_zero]; exact zero_mem_arcCone b b'⟩
  refine ⟨hA hv.1 hs ht hst, ?_⟩
  rw [smul_zero, zero_add, map_smul]
  exact smul_mem_arcCone ht hv.2

variable {b b'}

/-- **The sector of the unit sphere** over an arc that is shorter than the circle is
contractible. -/
theorem contractibleSpace_sphere_arcCone (hℓ : Function.Surjective ℓ) (h : b ≤ b')
    (h' : b' < b + 2 * Real.pi) :
    ContractibleSpace ↥{v : E | ‖v‖ = 1 ∧ ℓ v ∈ arcCone b b'} := by
  obtain ⟨e, he⟩ := hℓ (Circle.exp ((b + b') / 2) : ℂ)
  let X : Set E := {v : E | ‖v‖ = 1 ∧ ℓ v ∈ arcCone b b'}
  let g : I × X → E := fun p => (1 - (p.1 : ℝ)) • (p.2 : E) + (p.1 : ℝ) • e
  have hg : Continuous g := by fun_prop
  have hℓg : ∀ p, ℓ (g p) =
      (1 - (p.1 : ℝ)) • ℓ p.2 + (p.1 : ℝ) • (Circle.exp ((b + b') / 2) : ℂ) := fun p => by
    simp only [g, map_add, map_smul, he]
  have hne : ∀ p, g p ≠ 0 := fun p h0 => by
    rcases p.1.2.1.eq_or_lt with ht | ht
    · have h1 : (p.2 : E) = 0 := by simpa [g, ← ht] using h0
      have h2 := p.2.2.1
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    · refine add_ne_zero_of_mem_arcCone h h' p.2.2.2 ht p.1.2.2 ?_
      rw [← hℓg, h0, map_zero]
  let G : C(I × X, X) := ⟨fun p => ⟨‖g p‖⁻¹ • g p, by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))], by
      rw [map_smul]
      refine smul_mem_arcCone (inv_nonneg.2 (norm_nonneg _)) ?_
      rw [hℓg]
      exact add_mem_arcCone p.2.2.2 p.1.2⟩,
    Continuous.subtype_mk ((hg.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hg) _⟩
  have he0 : e ≠ 0 := by
    rintro rfl
    exact Circle.coe_ne_zero _ ((map_zero ℓ).symm.trans he).symm
  have hz : ∀ x : X, g (0, x) = x := fun x => by simp [g]
  have ho : ∀ x : X, g (1, x) = e := fun x => by simp [g]
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨‖e‖⁻¹ • e, ?_, ?_⟩,
    ⟨⟨G, fun x => ?_, fun x => ?_⟩⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 he0)]
  · rw [map_smul, he]
    refine smul_mem_arcCone (inv_nonneg.2 (norm_nonneg _)) ?_
    have := add_mem_arcCone (zero_mem_arcCone b b') (right_mem_Icc.2 zero_le_one)
    simpa using this
  · refine Subtype.ext ?_
    change ‖g (0, x)‖⁻¹ • g (0, x) = x
    rw [hz, x.2.1, inv_one, one_smul]
  · refine Subtype.ext ?_
    change ‖g (1, x)‖⁻¹ • g (1, x) = _
    rw [ho]
    rfl

end Sectors

end TopComb
