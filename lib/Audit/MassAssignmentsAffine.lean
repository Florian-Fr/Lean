import TopComb.MassAssignments.AffineSlabs

/-!
# Audit: partitions of mass assignments by caps, spherical wedges and pairs of parallel hyperplanes

P. V. M. Blagojević, M. C. Crabb, *Many partitions of mass assignments*, Doc. Math. 30 (2025),
no. 1, 41–104, arXiv:2303.01085, Section 9.
-/

open TopComb.MassAssignments

#check TopComb.MassAssignments.continuousAt_signIntegral_of_integrable
/-- info: 'TopComb.MassAssignments.continuousAt_signIntegral_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.continuousAt_signIntegral_of_integrable

#check TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_integrable
/-- info: 'TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_integrable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_integrable

#check TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_notMem
/-- info: 'TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_setIntegral_orthant_eq_of_notMem

#check TopComb.MassAssignments.wedgeFun_cos_sin
/-- info: 'TopComb.MassAssignments.wedgeFun_cos_sin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.wedgeFun_cos_sin

#check TopComb.MassAssignments.wedgeFun_pos_iff
/-- info: 'TopComb.MassAssignments.wedgeFun_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.wedgeFun_pos_iff

#check TopComb.MassAssignments.wedgeFun_nonneg_iff
/-- info: 'TopComb.MassAssignments.wedgeFun_nonneg_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.wedgeFun_nonneg_iff

#check TopComb.MassAssignments.toSphere_setOf_wedgeFun_eq_zero
/-- info: 'TopComb.MassAssignments.toSphere_setOf_wedgeFun_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.toSphere_setOf_wedgeFun_eq_zero

#check TopComb.MassAssignments.exists_wedges_of_notMem
/-- info: 'TopComb.MassAssignments.exists_wedges_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedges_of_notMem

#check TopComb.MassAssignments.exists_wedges_of_le_bundleIota
/-- info: 'TopComb.MassAssignments.exists_wedges_of_le_bundleIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedges_of_le_bundleIota

#check TopComb.MassAssignments.exists_caps_of_notMem
/-- info: 'TopComb.MassAssignments.exists_caps_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_caps_of_notMem

#check TopComb.MassAssignments.exists_caps_of_le_bundleIota
/-- info: 'TopComb.MassAssignments.exists_caps_of_le_bundleIota' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_caps_of_le_bundleIota

#check TopComb.MassAssignments.eulerForm_pow_notMem_sumPlane
/-- info: 'TopComb.MassAssignments.eulerForm_pow_notMem_sumPlane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.eulerForm_pow_notMem_sumPlane

#check TopComb.MassAssignments.exists_setIntegral_wedges_eq
/-- info: 'TopComb.MassAssignments.exists_setIntegral_wedges_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_setIntegral_wedges_eq

#check TopComb.MassAssignments.exists_measure_wedges_le
/-- info: 'TopComb.MassAssignments.exists_measure_wedges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_measure_wedges_le

#check TopComb.MassAssignments.exists_wedges
/-- info: 'TopComb.MassAssignments.exists_wedges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedges

#check TopComb.MassAssignments.exists_wedges_of_finrank
/-- info: 'TopComb.MassAssignments.exists_wedges_of_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedges_of_finrank

#check TopComb.MassAssignments.exists_caps
/-- info: 'TopComb.MassAssignments.exists_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_caps

#check TopComb.MassAssignments.exists_wedges_measure_le
/-- info: 'TopComb.MassAssignments.exists_wedges_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedges_measure_le

#check TopComb.MassAssignments.exists_wedge
/-- info: 'TopComb.MassAssignments.exists_wedge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_wedge

#check TopComb.MassAssignments.exists_slab_of_wedgeFun
/-- info: 'TopComb.MassAssignments.exists_slab_of_wedgeFun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slab_of_wedgeFun

#check TopComb.MassAssignments.exists_slabs_setIntegral_eq
/-- info: 'TopComb.MassAssignments.exists_slabs_setIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slabs_setIntegral_eq

#check TopComb.MassAssignments.exists_slabs_two_pow_add
/-- info: 'TopComb.MassAssignments.exists_slabs_two_pow_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slabs_two_pow_add

#check TopComb.MassAssignments.exists_slabs_measure_le
/-- info: 'TopComb.MassAssignments.exists_slabs_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slabs_measure_le

#check TopComb.MassAssignments.exists_slab_setIntegral_eq
/-- info: 'TopComb.MassAssignments.exists_slab_setIntegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slab_setIntegral_eq

#check TopComb.MassAssignments.exists_parallel_hyperplanes
/-- info: 'TopComb.MassAssignments.exists_parallel_hyperplanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_parallel_hyperplanes

#check TopComb.MassAssignments.exists_parallel_hyperplanes_of_continuous
/-- info: 'TopComb.MassAssignments.exists_parallel_hyperplanes_of_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_parallel_hyperplanes_of_continuous

#check TopComb.MassAssignments.exists_slab_measure_le
/-- info: 'TopComb.MassAssignments.exists_slab_measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slab_measure_le

#check TopComb.MassAssignments.exists_slab_measure_eq
/-- info: 'TopComb.MassAssignments.exists_slab_measure_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.MassAssignments.exists_slab_measure_eq

/-! The theorem on two parallel hyperplanes for measures on `ℝ ^ d` with densities. -/

open MeasureTheory Set in
open scoped RealInnerProductSpace in
example {d : ℕ} (hd : 0 < d) (μ : Fin (d + 1) → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, μ i ≪ volume) :
    ∃ (e : EuclideanSpace ℝ (Fin d)) (a b : EReal), ‖e‖ = 1 ∧ a ≤ b ∧
      ∀ i, μ i {x | a ≤ (⟪x, e⟫ : ℝ) ∧ ((⟪x, e⟫ : ℝ) : EReal) ≤ b} = μ i univ / 2 := by
  obtain ⟨e, a, b, he, hab, -, -, h, -⟩ := exists_slab_measure_eq (by simpa using hd) (by simp) μ
    fun i _ he c => hμ i (volume_setOf_inner_left_eq he c)
  exact ⟨e, a, b, he, hab, h⟩
