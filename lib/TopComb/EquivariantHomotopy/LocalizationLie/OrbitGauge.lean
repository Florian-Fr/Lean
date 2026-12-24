module

public import TopComb.EquivariantHomotopy.LocalizationFamilies.LocalPairs

/-!
# An invariant norm on the representations of a compact group

Let `V` be a continuous complex representation of the compact group `G`. The maximum of the norms
`‖g v‖`, `g ∈ G`, is an invariant norm on `V` (`TopComb.ComplexRep.orbitGauge`). It is used for the
unit balls and unit spheres of representations, as is the sum `TopComb.ComplexRep.gauge` of the
numbers `‖g v‖` if `G` is finite.

* `ComplexRep.isFamilyNumerable_nonzero_of_isLieGroup`: for a compact Lie group the space `V ∖ {0}`
  is numerable for the family `𝔉_S` of the isotropy groups on the unit spheres of the
  representations of a class `S` which contains `V` (compare T. tom Dieck, *Transformation Groups*,
  de Gruyter, 1987, III.(3.11), p. 194).
-/

@[expose] public section

noncomputable section

open Set Topology

universe u v

namespace TopComb

namespace ComplexRep

variable {G : Type v} [Group G] [TopologicalSpace G] (V : ComplexRep G) [ContinuousSMul G V]

/-- The map `g ↦ g v` as a continuous map. -/
def orbitMap (v : V) : C(G, V) := ⟨fun g ↦ g • v, by fun_prop⟩

/-- The map `v ↦ (g ↦ g v)` is continuous for the compact-open topology. -/
theorem continuous_orbitMap : Continuous V.orbitMap :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : V × G ↦ p.2 • p.1
    fun_prop)

variable [CompactSpace G]

/-- **The invariant norm `v ↦ max ‖g v‖`** on a continuous representation of a compact group. -/
def orbitGauge (v : V) : ℝ := ‖V.orbitMap v‖

/-- The invariant norm is continuous. -/
theorem continuous_orbitGauge : Continuous V.orbitGauge := V.continuous_orbitMap.norm

/-- The norm of `g v` is at most the invariant norm of `v`. -/
theorem norm_smul_le_orbitGauge (g : G) (v : V) : ‖g • v‖ ≤ V.orbitGauge v :=
  (V.orbitMap v).norm_coe_le_norm g

/-- The invariant norm of `v` is at most `r`, if `‖g v‖ ≤ r` for all `g`. -/
theorem orbitGauge_le {v : V} {r : ℝ} (hr : 0 ≤ r) (h : ∀ g : G, ‖g • v‖ ≤ r) :
    V.orbitGauge v ≤ r :=
  (ContinuousMap.norm_le _ hr).2 h

/-- The invariant norm is not negative. -/
theorem orbitGauge_nonneg (v : V) : 0 ≤ V.orbitGauge v := norm_nonneg _

/-- The norm is at most the invariant norm. -/
theorem norm_le_orbitGauge (v : V) : ‖v‖ ≤ V.orbitGauge v := by
  have h := V.norm_smul_le_orbitGauge 1 v
  rwa [one_smul] at h

/-- The invariant norm is invariant. -/
theorem orbitGauge_smul (g : G) (v : V) : V.orbitGauge (g • v) = V.orbitGauge v := by
  have h1 : ∀ (g : G) (v : V), V.orbitGauge (g • v) ≤ V.orbitGauge v := fun g v ↦
    V.orbitGauge_le (V.orbitGauge_nonneg v) fun g' ↦ by
      rw [← mul_smul]
      exact V.norm_smul_le_orbitGauge _ v
  refine le_antisymm (h1 g v) ?_
  have h2 := h1 g⁻¹ (g • v)
  rwa [inv_smul_smul] at h2

/-- The invariant norm of `0` is `0`. -/
theorem orbitGauge_zero : V.orbitGauge 0 = 0 :=
  le_antisymm (V.orbitGauge_le le_rfl fun g ↦ by rw [smul_zero, norm_zero])
    (V.orbitGauge_nonneg 0)

/-- A vector with invariant norm `0` is `0`. -/
theorem eq_zero_of_orbitGauge {v : V} (h : V.orbitGauge v = 0) : v = 0 :=
  norm_eq_zero.1 (le_antisymm ((V.norm_le_orbitGauge v).trans h.le) (norm_nonneg v))

/-- The invariant norm is homogeneous. -/
theorem orbitGauge_real_smul (t : ℝ) (v : V) : V.orbitGauge (t • v) = |t| * V.orbitGauge v := by
  have h1 : V.orbitMap (t • v) = t • V.orbitMap v :=
    ContinuousMap.ext fun g ↦ smul_comm g t v
  rw [orbitGauge, h1, norm_smul, Real.norm_eq_abs]
  rfl

/-- The triangle inequality for the invariant norm. -/
theorem orbitGauge_add_le (v w : V) : V.orbitGauge (v + w) ≤ V.orbitGauge v + V.orbitGauge w := by
  have h1 : V.orbitMap (v + w) = V.orbitMap v + V.orbitMap w :=
    ContinuousMap.ext fun g ↦ smul_add g v w
  rw [orbitGauge, h1]
  exact norm_add_le _ _

/-- The balls `{orbitGauge ≤ r}` are compact. -/
theorem isCompact_orbitGauge_le (r : ℝ) : IsCompact {v : V | V.orbitGauge v ≤ r} := by
  have : ProperSpace V := FiniteDimensional.proper_rclike ℂ V
  exact (isCompact_closedBall (0 : V) r).of_isClosed_subset
    (isClosed_le V.continuous_orbitGauge continuous_const) fun v hv ↦
      mem_closedBall_zero_iff.2 ((V.norm_le_orbitGauge v).trans hv)

/-- **The space `V ∖ {0}` is numerable** for the family of the isotropy groups on the unit spheres
of the representations of `S`, if `G` is a compact Lie group and `V` belongs to `S`. -/
theorem isFamilyNumerable_nonzero_of_isLieGroup [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {S : AddSubmonoid (ComplexRepClass G)}
    (hV : ComplexRepClass.mk V ∈ S) : IsFamilyNumerable (eulerFamily S) V.nonzero := by
  refine isFamilyNumerable_of_paracompactSpace hG fun v ↦ ⟨V, hV, v, v.2, ?_⟩
  exact Subgroup.ext fun g ↦ (Subtype.ext_iff (a1 := g • v) (a2 := v)).symm

end ComplexRep

end TopComb
