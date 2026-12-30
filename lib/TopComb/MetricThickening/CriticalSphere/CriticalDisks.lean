module

public import TopComb.MetricThickening.CriticalSphere.CriticalMean
public import TopComb.MetricThickening.FewAtoms

@[expose] public section

/-!
# Regular simplex disks in the critical thickening

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset
open scoped RealInnerProductSpace Classical

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed thickening at the regular simplex scale. -/
abbrev CriticalThickening (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ComplexThickening (vietorisRipsLe (AngSphere E) (regularSimplexAngle E))

/-- The simplex parameter space, represented by its uniform laws. -/
def zeroMeanLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (CriticalThickening E) := {μ | sphereMean μ.1 = 0}

theorem isRegularSphereSimplex_of_mem_zeroMeanLaws (hdim : 0 < Module.finrank ℝ E)
    {μ : CriticalThickening E} (h : μ ∈ zeroMeanLaws E) :
    IsRegularSphereSimplex μ.1.weights.support := by
  by_contra h'
  have hn := inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws hdim h'
  change sphereMean μ.1 = 0 at h
  rw [h, norm_zero] at hn
  exact (not_lt_of_ge hn) (by positivity)

/-- The zero-mean laws form a compact subspace of the critical thickening. -/
theorem isCompact_zeroMeanLaws (hdim : 0 < Module.finrank ℝ E) :
    IsCompact (zeroMeanLaws E) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have := (AngSphere.homeomorph (E := E)).symm.compactSpace
  let e := vietorisRipsLeIsometryEquiv (X := AngSphere E) (r := regularSimplexAngle E)
  have hc : IsClosed (zeroMeanLaws E) :=
    isClosed_eq (continuous_sphereMean.comp continuous_subtype_val) continuous_const
  have himg : IsClosed (e '' zeroMeanLaws E) := e.toHomeomorph.isClosedMap _ hc
  have hK := MetricThickening.isCompact_of_isClosed_of_card_support_le himg
    (Module.finrank ℝ E + 1) (fun μ hμ => by
      obtain ⟨ν, hν, rfl⟩ := hμ
      exact (isRegularSphereSimplex_of_mem_zeroMeanLaws hdim hν).1.le)
  have h := hK.image e.symm.continuous
  simpa only [Set.image_image, EquivLike.coe_coe, Function.comp_def, IsometryEquiv.symm_apply_apply,
    Set.image_id'] using h

omit [FiniteDimensional ℝ E] in
/-- The scalar products with the vertices recover the weights of a law on a regular simplex. -/
theorem weights_of_regular_support (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s)
    (μ : FiniteProbability (AngSphere E)) (hμ : μ.weights.support ⊆ s)
    {x : AngSphere E} (hx : x ∈ s) :
    μ.weights x = (1 + (Module.finrank ℝ E : ℝ) * ⟪(x : E), sphereMean μ⟫) /
      ((Module.finrank ℝ E : ℝ) + 1) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hdim
  have htotal : ∑ y ∈ s, μ.weights y = 1 :=
    (Finsupp.sum_of_support_subset _ hμ (fun _ t => t) (fun _ _ => rfl)).symm.trans μ.total
  have hrow : d * ⟪(x : E), sphereMean μ⟫ + 1 =
      ∑ y ∈ s, μ.weights y * (d * ⟪(x : E), (y : E)⟫ + 1) := by
    rw [inner_sphereMean, FiniteProbability.linearExt, Finsupp.sum_of_support_subset _ hμ
      (fun y t => t * ⟪(x : E), (y : E)⟫) (fun _ _ => zero_mul _), Finset.mul_sum]
    conv_lhs => arg 2; rw [← htotal]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hdiag : d * ⟪(x : E), (x : E)⟫ + 1 = d + 1 := by simp
  have hoff : ∑ y ∈ s.erase x, μ.weights y * (d * ⟪(x : E), (y : E)⟫ + 1) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    rw [hs.2 x hx y (Finset.mem_of_mem_erase hy) (Finset.mem_erase.mp hy).1.symm]
    change μ.weights y * (d * (-1 / d) + 1) = 0
    field_simp; ring
  rw [← Finset.add_sum_erase _ _ hx, hdiag, hoff, add_zero] at hrow
  change μ.weights x = (1 + d * ⟪(x : E), sphereMean μ⟫) / (d + 1)
  exact (eq_div_iff (by positivity : d + 1 ≠ 0)).mpr (by linarith)

omit [FiniteDimensional ℝ E] in
theorem support_affineIndependent_of_regular (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) :
    AffineIndependent ℝ (fun x : ↥s => ((x : AngSphere E) : E)) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hdim
  apply affineIndependent_iff.mpr
  intro t w htw hvec i hi
  let A (j : s) : ℝ := d * ⟪((i : AngSphere E) : E), ((j : AngSphere E) : E)⟫ + 1
  have hrow : ∑ j ∈ t, w j * A j = 0 := by
    calc
      _ = d * ⟪((i : AngSphere E) : E), ∑ j ∈ t, w j • ((j : AngSphere E) : E)⟫ +
          ∑ j ∈ t, w j := by
        simp only [inner_sum, real_inner_smul_right, A, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [htw, hvec]
  have hoff : ∑ j ∈ t.erase i, w j * A j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hne : (i : AngSphere E) ≠ j := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h).symm
    dsimp [A]
    rw [hs.2 i i.2 j j.2 hne]
    change w j * (d * (-1 / d) + 1) = 0
    field_simp; ring
  rw [← Finset.add_sum_erase _ _ hi, hoff, add_zero] at hrow
  have hdiag : A i = d + 1 := by simp [A]
  rw [hdiag] at hrow
  exact (mul_eq_zero.mp hrow).resolve_right (by positivity)

theorem eq_of_inner_eq_regular (hdim : 0 < Module.finrank ℝ E)
    {s : Finset (AngSphere E)} (hs : IsRegularSphereSimplex s) {p q : E}
    (h : ∀ x ∈ s, ⟪(x : E), p⟫ = ⟪(x : E), q⟫) : p = q := by
  have ht := (support_affineIndependent_of_regular hdim hs)
    |>.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simpa using hs.1)
  have hm : p - q ∈ affineSpan ℝ (Set.range (fun x : ↥s => ((x : AngSphere E) : E))) := by
    rw [ht]
    trivial
  obtain ⟨t, b, hb, hv⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hm
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hb] at hv
  have hz : ⟪p - q, p - q⟫ = 0 := by
    conv_lhs => rw (occs := .pos [1]) [hv]
    rw [sum_inner]
    apply Finset.sum_eq_zero
    intro i _
    simp [real_inner_smul_left, inner_sub_right, h _ i.2]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp hz)


/-- The closed unit ball used to parameterize every smaller simplex disk. -/
abbrev CriticalBall (E : Type*) [NormedAddCommGroup E] := Metric.closedBall (0 : E) 1

/-- The radius of the smaller disk, half the inradius. -/
def criticalDiskRadius (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  1 / (2 * (Module.finrank ℝ E : ℝ))

/-- The low-mean closed subset of the critical thickening. -/
def criticalDiskLaws (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (CriticalThickening E) := {μ | ‖sphereMean μ.1‖ ≤ criticalDiskRadius E}

omit [FiniteDimensional ℝ E] in
theorem criticalDiskRadius_pos (hdim : 0 < Module.finrank ℝ E) :
    0 < criticalDiskRadius E := by
  have h : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  unfold criticalDiskRadius
  positivity

omit [FiniteDimensional ℝ E] in
theorem criticalDiskRadius_lt_inradius (hdim : 0 < Module.finrank ℝ E) :
    criticalDiskRadius E < 1 / (Module.finrank ℝ E : ℝ) := by
  have h : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  unfold criticalDiskRadius
  exact div_lt_div_of_pos_left one_pos h (by linarith)

omit [FiniteDimensional ℝ E] in
omit [InnerProductSpace ℝ E] in
theorem norm_criticalBall_le (z : CriticalBall E) : ‖(z : E)‖ ≤ 1 := by
  rw [← dist_zero_right]
  exact Metric.mem_closedBall.mp z.2

/-- Change the uniform law on a simplex to the law with prescribed small mean. -/
def diskWeight (z : CriticalBall E) (x : AngSphere E) : ℝ := 1 + ⟪(z : E), (x : E)⟫ / 2

omit [FiniteDimensional ℝ E] in
theorem diskWeight_bounds (z : CriticalBall E) (x : AngSphere E) :
    1 / 2 ≤ diskWeight z x ∧ diskWeight z x ≤ 3 / 2 := by
  have h := abs_real_inner_le_norm (z : E) (x : E)
  rw [AngSphere.coe_norm, mul_one] at h
  have hh := abs_le.mp (h.trans (norm_criticalBall_le z))
  unfold diskWeight
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
theorem linearExt_diskWeight (z : CriticalBall E) (μ : zeroMeanLaws E) :
    μ.1.1.linearExt (diskWeight z) = 1 := by
  have hm : sphereMean μ.1.1 = 0 := μ.2
  change μ.1.1.linearExt (fun x : AngSphere E => 1 + ⟪(z : E), (x : E)⟫ / 2) = 1
  simp only [FiniteProbability.linearExt_add, FiniteProbability.linearExt_const,
    add_eq_left]
  have h : μ.1.1.linearExt (fun x : AngSphere E => ⟪(z : E), (x : E)⟫ / 2) =
      ⟪(z : E), sphereMean μ.1.1⟫ / 2 := by
    rw [inner_sphereMean, FiniteProbability.linearExt, FiniteProbability.linearExt, Finsupp.sum,
      Finsupp.sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp [h, hm]

variable (E)

/-- The unscaled disk chart, with its image in the ambient critical thickening. -/
def diskChart (z : CriticalBall E) (μ : zeroMeanLaws E) : CriticalThickening E := by
  let P := μ.1.1.reweight (diskWeight z) (fun x => (by linarith [(diskWeight_bounds z x).1]))
    (by rw [linearExt_diskWeight]; exact one_pos)
  exact ⟨P, ((vietorisRipsLe _ _).isRelLowerSet_faces μ.1.2).2
    (FiniteProbability.support_reweight_subset _ _ _ _) P.support_nonempty⟩

variable {E}

omit [FiniteDimensional ℝ E] in
@[simp] theorem diskChart_weights (z : CriticalBall E) (μ : zeroMeanLaws E) (x : AngSphere E) :
    (diskChart E z μ).1.weights x = μ.1.1.weights x * diskWeight z x := by
  unfold diskChart
  simp only [FiniteProbability.weights_reweight, linearExt_diskWeight, div_one]

omit [FiniteDimensional ℝ E] in
@[simp] theorem diskChart_support (z : CriticalBall E) (μ : zeroMeanLaws E) :
    (diskChart E z μ).1.weights.support = μ.1.1.weights.support := by
  ext x
  simp only [Finsupp.mem_support_iff, diskChart_weights, mul_ne_zero_iff]
  exact and_iff_left (ne_of_gt (by linarith [(diskWeight_bounds z x).1]))

theorem sphereMean_diskChart (hdim : 0 < Module.finrank ℝ E) (z : CriticalBall E)
    (μ : zeroMeanLaws E) : sphereMean (diskChart E z μ).1 = criticalDiskRadius E • (z : E) := by
  have hreg := isRegularSphereSimplex_of_mem_zeroMeanLaws hdim μ.2
  have hm : sphereMean μ.1.1 = 0 := μ.2
  have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hdim
  apply eq_of_inner_eq_regular hdim hreg
  intro x hx
  have h₀ := weights_of_regular_support hdim hreg μ.1.1 (by rfl) hx
  have h₁ := weights_of_regular_support hdim hreg (diskChart E z μ).1
    (by rw [diskChart_support]) hx
  rw [hm, inner_zero_right, mul_zero, add_zero] at h₀
  rw [diskChart_weights, h₀, diskWeight, ← real_inner_comm (z : E) (x : E)] at h₁
  rw [real_inner_smul_right, criticalDiskRadius]
  field_simp [hd.ne'] at h₁ ⊢
  linarith

omit [FiniteDimensional ℝ E] in
theorem continuous_diskChart :
    Continuous (fun p : CriticalBall E × zeroMeanLaws E => diskChart E p.1 p.2) := by
  apply Metric.continuous_iff.mpr
  intro p ε hε
  let η := ε / (4 + 4 * π)
  have heta : 0 < η := by dsimp [η]; positivity
  refine ⟨η, heta, fun q hq => ?_⟩
  have h1 : dist (q.1 : E) (p.1 : E) < η := (le_max_left _ _).trans_lt hq
  have h2 : dist q.2.1.1 p.2.1.1 < η := (le_max_right _ _).trans_lt hq
  obtain ⟨γ, hγ⟩ := FiniteProbability.exists_cost_lt (μ := q.2.1.1) (ν := p.2.1.1) h2
  have hw (x y : AngSphere E) :
      |diskWeight q.1 x - diskWeight p.1 y| ≤ dist (q.1 : E) (p.1 : E) / 2 + 1/2 * dist x y := by
    have hxy : ‖(x : E) - y‖ ≤ dist x y := by
      rw [← dist_eq_norm, AngSphere.dist_eq_angle]
      exact AngSphere.chord_le_angle x.toSphere y.toSphere
    have hx := abs_real_inner_le_norm (q.1 : E) ((x : E) - y)
    have hy := abs_real_inner_le_norm ((q.1 : E) - p.1) (y : E)
    rw [AngSphere.coe_norm, mul_one, ← dist_eq_norm] at hy
    have he : diskWeight q.1 x - diskWeight p.1 y =
        (⟪(q.1 : E), (x : E) - y⟫ + ⟪(q.1 : E) - p.1, (y : E)⟫) / 2 := by
      simp only [diskWeight, inner_sub_right, inner_sub_left]
      ring
    rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hq1 := mul_le_of_le_one_left (norm_nonneg ((x : E) - y)) (norm_criticalBall_le q.1)
    linarith [abs_add_le ⟪(q.1 : E), (x : E) - y⟫ ⟪(q.1 : E) - p.1, (y : E)⟫]
  have h := FiniteProbability.dist_reweight_le_of_coupling γ
    (fun x => (by linarith [(diskWeight_bounds q.1 x).1]))
    (fun x => (by linarith [(diskWeight_bounds p.1 x).1]))
    (by rw [linearExt_diskWeight]; exact one_pos) (by rw [linearExt_diskWeight]; exact one_pos)
    AngSphere.dist_le_pi pi_pos.le (fun x => (diskWeight_bounds q.1 x).2) hw
  simp only [linearExt_diskWeight, div_one] at h
  change dist _ _ < ε
  refine h.trans_lt ?_
  have he : (4 + 4 * π) * η = ε := by dsimp [η]; field_simp
  have hb := mul_lt_mul_of_pos_left (add_lt_add h1 hγ) pi_pos
  nlinarith [mul_pos (show 0 < 5/2 + 2*π by positivity) heta]


/-- The uniform law on a full regular simplex. -/
def regularUniformLawOfFace (hdim : 0 < Module.finrank ℝ E) (s : Finset (AngSphere E))
    (hs : s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E))
    (hμ : IsRegularSphereSimplex s) : zeroMeanLaws E := by
  have hs0 : (s.card : ℝ) ≠ 0 := by rw [hμ.1]; positivity
  let f (x : AngSphere E) : ℝ := if x ∈ s then (s.card : ℝ)⁻¹ else 0
  let w := Finsupp.onFinset s f (fun x hx => by
    by_contra hn
    exact hx (ite_eq_right hn))
  have hsupport : w.support = s := by
    ext x
    simp [w, f, Finsupp.mem_support_iff, hs0]
  let P : FiniteProbability (AngSphere E) := ⟨⟨w, fun x => by
    change 0 ≤ f x
    dsimp [f]
    split <;> positivity, by
    change w.sum (fun _ t => t) = 1
    rw [Finsupp.sum, hsupport]
    simp [w, f, Finset.sum_const, nsmul_eq_mul, hs0]⟩⟩
  refine ⟨⟨P, ?_⟩, ?_⟩
  · change w.support ∈ _
    rw [hsupport]
    exact hs
  · change sphereMean P = 0
    change ∑ x ∈ w.support, w x • (x : E) = 0
    rw [hsupport]
    calc
      _ = (s.card : ℝ)⁻¹ • ∑ x ∈ s, (x : E) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x hx => by
          change f x • _ = _
          rw [show f x = _ from ite_eq_left hx]
      _ = 0 := by rw [sum_eq_zero_of_isRegularSphereSimplex hdim hμ, smul_zero]

omit [FiniteDimensional ℝ E] in
@[simp] theorem weights_regularUniformLawOfFace (hdim : 0 < Module.finrank ℝ E)
    (s : Finset (AngSphere E)) (hs : s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E))
    (hμ : IsRegularSphereSimplex s) (x : AngSphere E) :
    (regularUniformLawOfFace hdim s hs hμ).1.1.weights x =
      if x ∈ s then (s.card : ℝ)⁻¹ else 0 := rfl

omit [FiniteDimensional ℝ E] in
@[simp] theorem support_regularUniformLawOfFace (hdim : 0 < Module.finrank ℝ E)
    (s : Finset (AngSphere E)) (hs : s ∈ vietorisRipsLe (AngSphere E) (regularSimplexAngle E))
    (hμ : IsRegularSphereSimplex s) :
    (regularUniformLawOfFace hdim s hs hμ).1.1.weights.support = s := by
  ext x
  rw [Finsupp.mem_support_iff, weights_regularUniformLawOfFace]
  simp [hμ.1, show (Module.finrank ℝ E : ℝ) + 1 ≠ 0 by positivity]

/-- Uniformize a regular simplex law without changing its support. -/
def regularUniformLaw (hdim : 0 < Module.finrank ℝ E) (μ : CriticalThickening E)
    (hμ : IsRegularSphereSimplex μ.1.weights.support) : zeroMeanLaws E :=
  regularUniformLawOfFace hdim _ μ.2 hμ

omit [FiniteDimensional ℝ E] in
@[simp] theorem support_regularUniformLaw (hdim : 0 < Module.finrank ℝ E)
    (μ : CriticalThickening E) (hμ : IsRegularSphereSimplex μ.1.weights.support) :
    (regularUniformLaw hdim μ hμ).1.1.weights.support = μ.1.weights.support :=
  support_regularUniformLawOfFace hdim _ μ.2 hμ

theorem regular_of_mem_criticalDiskLaws (hdim : 0 < Module.finrank ℝ E)
    {μ : CriticalThickening E} (hμ : μ ∈ criticalDiskLaws E) :
    IsRegularSphereSimplex μ.1.weights.support := by
  by_contra h
  exact (not_lt_of_ge ((inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws hdim h).trans hμ))
    (criticalDiskRadius_lt_inradius hdim)

theorem diskChart_mem (hdim : 0 < Module.finrank ℝ E) (z : CriticalBall E) (μ : zeroMeanLaws E) :
    diskChart E z μ ∈ criticalDiskLaws E := by
  change ‖sphereMean (diskChart E z μ).1‖ ≤ _
  rw [sphereMean_diskChart hdim, norm_smul, Real.norm_of_nonneg (criticalDiskRadius_pos hdim).le]
  exact mul_le_of_le_one_right (criticalDiskRadius_pos hdim).le (norm_criticalBall_le z)

theorem diskChart_eq_of_mean_support_eq (hdim : 0 < Module.finrank ℝ E)
    (z : CriticalBall E) (P : zeroMeanLaws E) (μ : CriticalThickening E)
    (hmean : sphereMean μ.1 = criticalDiskRadius E • (z : E))
    (hsupp : μ.1.weights.support = P.1.1.weights.support) : diskChart E z P = μ := by
  have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws hdim P.2
  apply Subtype.ext
  apply FiniteProbability.ext
  ext x
  by_cases h : x ∈ P.1.1.weights.support
  · rw [weights_of_regular_support hdim hr _ (by rw [diskChart_support]) h,
      sphereMean_diskChart hdim, weights_of_regular_support hdim hr _ hsupp.le h, hmean]
  · exact (Finsupp.notMem_support_iff.mp (by rwa [diskChart_support])).trans
      (Finsupp.notMem_support_iff.mp (by rwa [hsupp])).symm

theorem diskChart_injective (hdim : 0 < Module.finrank ℝ E) :
    Function.Injective (fun p : CriticalBall E × zeroMeanLaws E => diskChart E p.1 p.2) := by
  intro p q h
  have hm := congrArg (fun μ : CriticalThickening E => sphereMean μ.1) h
  rw [sphereMean_diskChart hdim, sphereMean_diskChart hdim] at hm
  have he₁ : p.1 = q.1 :=
    Subtype.ext ((smul_right_injective E (criticalDiskRadius_pos hdim).ne') hm)
  have hs := congrArg (fun μ : CriticalThickening E => μ.1.weights.support) h
  simp only [diskChart_support] at hs
  have he₂ : p.2 = q.2 := by
    apply Subtype.ext
    apply Subtype.ext
    apply FiniteProbability.ext
    ext x
    have hr := isRegularSphereSimplex_of_mem_zeroMeanLaws hdim p.2.2
    by_cases hx : x ∈ p.2.1.1.weights.support
    · rw [weights_of_regular_support hdim hr _ (by rfl) hx,
        weights_of_regular_support hdim hr _ hs.symm.le hx]
      have hp : sphereMean p.2.1.1 = 0 := p.2.2
      have hq : sphereMean q.2.1.1 = 0 := q.2.2
      rw [hp, hq]
    · exact (Finsupp.notMem_support_iff.mp hx).trans
        (Finsupp.notMem_support_iff.mp (hs ▸ hx)).symm
  exact Prod.ext he₁ he₂

theorem diskChart_surjective (hdim : 0 < Module.finrank ℝ E) (μ : criticalDiskLaws E) :
    ∃ p : CriticalBall E × zeroMeanLaws E, diskChart E p.1 p.2 = μ.1 := by
  let a := criticalDiskRadius E
  have ha : 0 < a := criticalDiskRadius_pos hdim
  let z : CriticalBall E := ⟨a⁻¹ • sphereMean μ.1.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      ← div_eq_inv_mul, div_le_iff₀ ha, one_mul]
    exact μ.2⟩
  let P := regularUniformLaw hdim μ.1 (regular_of_mem_criticalDiskLaws hdim μ.2)
  refine ⟨(z, P), diskChart_eq_of_mean_support_eq hdim _ _ _ ?_ ?_⟩
  · change sphereMean μ.1.1 = a • a⁻¹ • sphereMean μ.1.1
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  · exact (support_regularUniformLaw hdim μ.1 (regular_of_mem_criticalDiskLaws hdim μ.2)).symm

/-- A product chart for the family of small regular simplex disks. -/
def criticalDiskHomeomorph (hdim : 0 < Module.finrank ℝ E) :
    CriticalBall E × zeroMeanLaws E ≃ₜ criticalDiskLaws E := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  letI := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) 1)
  letI := isCompact_iff_compactSpace.mp (isCompact_zeroMeanLaws hdim)
  let f (p : CriticalBall E × zeroMeanLaws E) : criticalDiskLaws E :=
    ⟨diskChart E p.1 p.2, diskChart_mem hdim p.1 p.2⟩
  have hf : Continuous f := continuous_diskChart.subtype_mk _
  have hb : Function.Bijective f := ⟨fun _ _ h => diskChart_injective hdim (congrArg Subtype.val h),
    fun μ => let ⟨p, hp⟩ := diskChart_surjective hdim μ; ⟨p, Subtype.ext hp⟩⟩
  exact (Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hf.isClosedMap

@[simp] theorem criticalDiskHomeomorph_val (hdim : 0 < Module.finrank ℝ E)
    (p : CriticalBall E × zeroMeanLaws E) :
    (criticalDiskHomeomorph hdim p).1 = diskChart E p.1 p.2 := rfl

end TopComb.CriticalSphere
