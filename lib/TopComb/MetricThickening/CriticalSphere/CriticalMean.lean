module

public import TopComb.MetricThickening.CriticalSphere.SphereCritical
import TopComb.Riemannian.Jung.Euclidean

@[expose] public section

/-!
# Bounds on the mean at the critical diameter

Outside the full regular simplices the mean has norm at least the inradius of a
regular simplex. This separates the small disks about the zero means from the
nonregular supports.

This is part of the proof of Theorem 5.4 of M. Adamaszek, H. Adams, F. Frick, *Metric
reconstruction via optimal transport*, arXiv:1706.04876.
-/

noncomputable section

open TopComb TopComb.Discontinuity Real Set Finset
open scoped Classical RealInnerProductSpace

namespace TopComb.CriticalSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A point of the convex hull of a spherical set at the critical diameter has norm at least
the regular simplex inradius if the hull misses the origin. -/
theorem regular_inradius_le_norm_of_mem_convexHull (hdim : 0 < Module.finrank ℝ E)
    {s : Set E} (hs : IsCompact s) (hunit : ∀ x ∈ s, ‖x‖ = 1)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, -1 / (Module.finrank ℝ E : ℝ) ≤ ⟪x, y⟫)
    (hzero : (0 : E) ∉ convexHull ℝ s) {v : E} (hv : v ∈ convexHull ℝ s) :
    1 / (Module.finrank ℝ E : ℝ) ≤ ‖v‖ := by
  let K := convexHull ℝ s
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast hdim
  have hK := Jung.isCompact_convexHull_of_isCompact hs
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex (show K.Nonempty from ⟨v, hv⟩)
    hK.isClosed.isComplete (convex_convexHull ℝ s) (0 : E)
  have hp0 : p ≠ 0 := fun h => hzero (h ▸ hpK)
  have hpmin (x : E) (hx : x ∈ K) : ‖p‖ ≤ ‖x‖ := by
    simpa using (hp.trans_le (ciInf_le (by
      exact ⟨0, fun _ ⟨y, hy⟩ => hy ▸ norm_nonneg (0 - (y.1 : E))⟩) (⟨x, hx⟩ : K)))
  have hpinner (x : E) (hx : x ∈ s) : ‖p‖ ^ 2 ≤ ⟪p, x⟫ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ s) hpK).mp hp
      x (subset_convexHull ℝ s hx)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hpK
  have hzs (i : ι) : z i ∈ s := hz (mem_range_self i)
  have hplane (i : ι) : ⟪p, z i⟫ = ‖p‖ ^ 2 := by
    let a (j : ι) := w j * (⟪p, z j⟫ - ‖p‖ ^ 2)
    have ha (j : ι) : 0 ≤ a j := mul_nonneg (hw j).le (sub_nonneg.mpr (hpinner _ (hzs j)))
    have haz : ∑ j, a j = 0 := by
      simp [a, mul_sub, Finset.sum_sub_distrib, ← real_inner_smul_right, ← inner_sum,
        hsum, ← Finset.sum_mul, hw1]
    have heq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha j).mp haz i (Finset.mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (hw i).ne')
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E := by
    have hle := hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    by_contra! h
    have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by omega)
    have hzmem : (0 : E) ∈ affineSpan ℝ (Set.range z) := by rw [ht]; trivial
    obtain ⟨t, b, hb, hbz⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ E).mp hzmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hb] at hbz
    have hh := congrArg (fun u => ⟪p, u⟫) hbz
    simp only [inner_zero_right, inner_sum, real_inner_smul_right, hplane, ← Finset.sum_mul,
      hb, one_mul] at hh
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp0)).ne' hh.symm
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hw1
  have hweight : ∃ i, 1 / d ≤ w i := by
    by_contra! h
    have := Finset.sum_lt_sum_of_nonempty hne (fun j _ => h j)
    rw [hw1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    have hc : (Fintype.card ι : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hcard
    have h' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1 / d)
    rw [mul_one_div_cancel hd.ne'] at h'
    linarith
  obtain ⟨i, hiw⟩ := hweight
  have hrow : ∑ j, w j * (d * ⟪z i, z j⟫ + 1) = d * ‖p‖ ^ 2 + 1 := by
    have hinner : ∑ j, w j * ⟪z i, z j⟫ = ‖p‖ ^ 2 := by
      rw [← hplane i, real_inner_comm]
      simp only [← real_inner_smul_right, ← inner_sum, hsum]
    calc
      _ = d * (∑ j, w j * ⟪z i, z j⟫) + ∑ j, w j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [hinner, hw1]
  have hdiag : w i * (d + 1) ≤ d * ‖p‖ ^ 2 + 1 := by
    rw [← hrow]
    have hself : w i * (d + 1) = w i * (d * ⟪z i, z i⟫ + 1) := by
      simp [hunit _ (hzs i)]
    rw [hself]
    apply Finset.single_le_sum (f := fun j => w j * (d * ⟪z i, z j⟫ + 1)) _ (Finset.mem_univ i)
    intro j _
    apply mul_nonneg (hw j).le
    have h := hpair _ (hzs i) _ (hzs j)
    change -1 / d ≤ _ at h
    linarith [(div_le_iff₀ hd).mp h]
  change 1 / d ≤ ‖v‖
  refine le_trans ((sq_le_sq₀ (by positivity) (norm_nonneg p)).mp ?_) (hpmin v hv)
  have hbound := (mul_le_mul_of_nonneg_right hiw (by positivity : 0 ≤ d + 1)).trans hdiag
  have hh : (1 / d) * (d + 1) = 1 + 1 / d := by field_simp
  rw [hh] at hbound
  have hdp : 1 / d ≤ d * ‖p‖ ^ 2 := by linarith
  calc
    (1 / d) ^ 2 = (1 / d) / d := by ring
    _ ≤ ‖p‖ ^ 2 := (div_le_iff₀ hd).mpr (by linarith)


theorem inradius_le_norm_sphereMean_of_not_mem_regularSimplexLaws
    (hdim : 0 < Module.finrank ℝ E)
    {μ : ComplexThickening (vietorisRipsLe (AngSphere E) (regularSimplexAngle E))}
    (hμ : μ ∉ regularSimplexLaws E) :
    1 / (Module.finrank ℝ E : ℝ) ≤ ‖sphereMean μ.1‖ := by
  have h := (critical_face_iff hdim μ.2).mpr hμ
  have hcomp := (μ.1.weights.support.finite_toSet.image (fun x : AngSphere E => (x : E))).isCompact
  refine regular_inradius_le_norm_of_mem_convexHull hdim hcomp ?_ ?_ h.2
    (MetricThickening.barycenter_mem_convexHull
      (⟨μ.1, μ.2.2⟩ : MetricThickening (AngSphere E) (regularSimplexAngle E)))
  · rintro _ ⟨x, _, rfl⟩
    exact x.coe_norm
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hh := cos_le_inner_of_dist_le (arccos_le_pi _) (μ.2.2 y hy x hx)
    have hd : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
    change cos (regularSimplexAngle E) ≤ _ at hh
    rwa [regularSimplexAngle, cos_arccos (by rw [le_div_iff₀ (by linarith)]; linarith)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith) |>.trans zero_le_one)] at hh

omit [FiniteDimensional ℝ E] in
theorem norm_sq_le_inner_sphereMean_hemisphereReweight
    (μ : FiniteProbability (AngSphere E)) (hm : sphereMean μ ≠ 0) :
    ‖sphereMean μ‖ ^ 2 ≤ ⟪sphereMean μ, sphereMean (hemisphereReweight μ hm)⟫ := by
  let w := hemisphereWeight (sphereMean μ)
  let Z := μ.linearExt w
  have hZ : 0 < Z := hemisphere_normalizer_pos μ hm
  have hlo := μ.linearExt_mono (f := fun x : AngSphere E => ⟪sphereMean μ, (x : E)⟫)
    (g := w) fun _ _ => le_max_left _ _
  rw [← inner_sphereMean, real_inner_self_eq_norm_sq] at hlo
  rw [inner_sphereMean, hemisphereReweight, FiniteProbability.linearExt_reweight]
  change ‖sphereMean μ‖ ^ 2 ≤
    μ.linearExt (fun x : AngSphere E => w x * ⟪sphereMean μ, (x : E)⟫) / Z
  have hprod (x : AngSphere E) : w x * ⟪sphereMean μ, (x : E)⟫ = w x ^ 2 := by
    dsimp [w, hemisphereWeight]
    rcases le_total ⟪sphereMean μ, (x : E)⟫ 0 with h | h
    · simp [max_eq_right h]
    · rw [max_eq_left h, sq]
  simp_rw [hprod]
  have hvar : 0 ≤ μ.linearExt (fun x => (w x - Z) ^ 2) :=
    (μ.linearExt_const 0 ▸ μ.linearExt_mono (f := fun _ => 0) (fun x _ => sq_nonneg (w x - Z)))
  have heq : μ.linearExt (fun x => (w x - Z) ^ 2) =
      μ.linearExt (fun x => w x ^ 2) - Z ^ 2 := by
    have ht (x : AngSphere E) : (w x - Z) ^ 2 = w x ^ 2 - w x * (2 * Z) + Z ^ 2 := by ring
    simp_rw [ht, FiniteProbability.linearExt_add, FiniteProbability.linearExt_sub,
      FiniteProbability.linearExt_const]
    have hlt : μ.linearExt (fun x => w x * (2 * Z)) = Z * (2 * Z) := by
      change (μ.weights.sum fun x t => t * (w x * (2 * Z))) =
        (μ.weights.sum fun x t => t * w x) * (2 * Z)
      rw [Finsupp.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlt]
    ring
  rw [heq] at hvar
  refine hlo.trans ((le_div_iff₀ hZ).mpr ?_)
  nlinarith

end TopComb.CriticalSphere
