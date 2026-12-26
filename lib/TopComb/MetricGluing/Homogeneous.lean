module

public import TopComb.MetricGluing.Translations
public import TopComb.MetricGluing.IntrinsicSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Homogeneous spaces and flat spaces

A space is *homogeneous* if its isometries act transitively (`IsHomogeneous`). It is *locally
isometric* to a space `Y` if each point has a neighbourhood that is isometric to an open subset of
`Y` (`IsLocallyIsometricTo`), and *flat* if it is locally isometric to a Euclidean space (`IsFlat`).

* Normed groups are homogeneous (`isHomogeneous_of_seminormedAddCommGroup`): Euclidean spaces, flat
  tori, and the other quotients by closed subgroups.
* Round spheres are homogeneous (`isHomogeneous_sphere`), also with the intrinsic metric.
* The quotient of a Euclidean space by a subgroup of translations whose nonzero vectors have length
  at least some `δ > 0` is flat (`isFlat_quotientAddGroup`), for instance the flat torus.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Definitions 3.3.2 and
  3.3.4, Example 3.3.3.
-/

@[expose] public section

open Set Filter TauCeti
open scoped ENNReal Topology

namespace TopComb.MetricGluing

/-! ### Homogeneous spaces -/

/-- A space is **homogeneous** if for any two points `x`, `y` there is an isometry of the space onto
itself that maps `x` to `y` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001,
Definition 3.3.2). -/
def IsHomogeneous (X : Type*) [PseudoEMetricSpace X] : Prop := ∀ x y : X, ∃ I : X ≃ᵢ X, I x = y

/-- A space that is isometric to a homogeneous space is homogeneous. -/
theorem IsHomogeneous.of_isometryEquiv {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (h : IsHomogeneous X) (e : X ≃ᵢ Y) : IsHomogeneous Y := by
  intro x y
  obtain ⟨I, hI⟩ := h (e.symm x) (e.symm y)
  exact ⟨(e.symm.trans I).trans e, by simp [hI]⟩

/-- A homogeneous space is homogeneous also with its intrinsic metric. -/
theorem IsHomogeneous.intrinsicSpace {K : Type*} [EMetricSpace K] (h : IsHomogeneous K) :
    IsHomogeneous (IntrinsicSpace K) := by
  intro x y
  obtain ⟨x, rfl⟩ := toIntrinsicSpace.surjective x
  obtain ⟨y, rfl⟩ := toIntrinsicSpace.surjective y
  obtain ⟨I, hI⟩ := h x y
  exact ⟨intrinsicSpaceCongr I, by rw [intrinsicSpaceCongr_apply, hI]⟩

/-- **Normed groups are homogeneous**: the translations are isometries. This includes the Euclidean
spaces and the flat tori. -/
theorem isHomogeneous_of_seminormedAddCommGroup (E : Type*) [SeminormedAddCommGroup E] :
    IsHomogeneous E :=
  fun x y => ⟨IsometryEquiv.addRight (y - x), by simp⟩

/-- **Round spheres are homogeneous**, with the metric of the ambient space. -/
theorem isHomogeneous_sphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (r : ℝ) :
    IsHomogeneous (Metric.sphere (0 : E) r) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [mem_sphere_zero_iff_norm] at hx hy
  let R : E ≃ₗᵢ[ℝ] E := (Submodule.span ℝ {x - y})ᗮ.reflection
  have hR (z : E) (hz : z ∈ Metric.sphere (0 : E) r) : R z ∈ Metric.sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [R.norm_map, hz]
  have hRR (z : E) : R (R z) = z := Submodule.reflection_reflection _ z
  refine ⟨.mk' (fun z => ⟨R z, hR z z.2⟩) (fun z => ⟨R z, hR z z.2⟩)
    (fun z => Subtype.ext (hRR z)) (fun z w => R.isometry z.1 w.1), Subtype.ext ?_⟩
  exact Submodule.reflection_sub (hx.trans hy.symm)

/-! ### Flat spaces -/

/-- The space `X` is **locally isometric** to `Y` if each point of `X` has a neighbourhood that is
isometric to an open subset of `Y` (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Definition 3.3.4, where `Y` is homogeneous). The neighbourhood and the open set have the
metrics of the ambient spaces. -/
def IsLocallyIsometricTo (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] : Prop :=
  ∀ x : X, ∃ U ∈ 𝓝 x, ∃ V : Set Y, IsOpen V ∧ Nonempty (U ≃ᵢ V)

/-- A space is **flat** if it is locally isometric to a Euclidean space (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Definition 3.3.4). -/
def IsFlat (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∃ n : ℕ, IsLocallyIsometricTo X (EuclideanSpace ℝ (Fin n))

theorem IsLocallyIsometricTo.of_isometryEquiv {X X' Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace X'] [PseudoEMetricSpace Y] (h : IsLocallyIsometricTo X Y) (e : X ≃ᵢ X') :
    IsLocallyIsometricTo X' Y := by
  intro x
  obtain ⟨U, hU, V, hV, ⟨i⟩⟩ := h (e.symm x)
  refine ⟨e.symm ⁻¹' U, e.symm.continuous.continuousAt.preimage_mem_nhds hU, V, hV, ⟨?_⟩⟩
  let j : (e.symm ⁻¹' U : Set X') ≃ᵢ U :=
    ⟨⟨fun z => ⟨e.symm z, z.2⟩, fun z => ⟨e z, by simp⟩, fun z => by simp,
      fun z => by simp⟩, fun z w => e.symm.isometry z.1 w.1⟩
  exact j.trans i

theorem IsFlat.of_isometryEquiv {X X' : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace X']
    (h : IsFlat X) (e : X ≃ᵢ X') : IsFlat X' :=
  h.imp fun _ h => h.of_isometryEquiv e

/-- **Quotients by discrete groups of translations are locally isometric to the group.** If all
nonzero elements of the subgroup `S` have norm at least `δ > 0`, then `E ⧸ S` is locally isometric
to `E`. -/
theorem isLocallyIsometricTo_quotientAddGroup {E : Type*} [NormedAddCommGroup E]
    (S : AddSubgroup E) {δ : ℝ} (hδ : 0 < δ) (hS : ∀ g ∈ S, g ≠ 0 → δ ≤ ‖g‖) :
    IsLocallyIsometricTo (E ⧸ S) E := by
  intro p
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  set ε : ℝ≥0∞ := ENNReal.ofReal (δ / 4)
  have hε : 0 < ε := ENNReal.ofReal_pos.2 (by positivity)
  let f : Metric.eball x ε → E ⧸ S := fun z => (z.1 : E ⧸ S)
  have hf : Isometry f := by
    intro y z
    refine (edist_quotientAddGroup_mk S _ _).trans
      ((gluingEDist_vaddRel_eq_edist (x := x) (ε := ε) (fun g => ?_) ?_ ?_).trans rfl)
    · rcases eq_or_ne g 0 with rfl | hg
      · exact .inl fun w => zero_vadd _ w
      · right
        change 4 * ε ≤ edist x ((g : E) + x)
        rw [edist_dist, add_comm, dist_self_add_right, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp,
          ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ four_ne_zero]
        exact ENNReal.ofReal_le_ofReal (hS g g.2 fun h => hg (Subtype.ext h))
    · exact Metric.mem_eball'.1 y.2
    · exact Metric.mem_eball'.1 z.2
  refine ⟨range f, ?_, Metric.eball x ε, Metric.isOpen_eball, ⟨hf.isometryEquivOnRange.symm⟩⟩
  have h : range f = ((↑) : E → E ⧸ S) '' Metric.eball x ε := by
    rw [image_eq_range]
  rw [h]
  exact (QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_eball).mem_nhds
    ⟨x, Metric.mem_eball_self hε, rfl⟩

/-- **Quotients of Euclidean spaces by discrete groups of translations are flat.** -/
theorem isFlat_quotientAddGroup {n : ℕ} (S : AddSubgroup (EuclideanSpace ℝ (Fin n))) {δ : ℝ}
    (hδ : 0 < δ) (hS : ∀ g ∈ S, g ≠ 0 → δ ≤ ‖g‖) : IsFlat (EuclideanSpace ℝ (Fin n) ⧸ S) :=
  ⟨n, isLocallyIsometricTo_quotientAddGroup S hδ hS⟩

/-- **The flat torus is flat**, also at the points that come from the boundary of the cube. -/
theorem isFlat_flatTorus (n : ℕ) : IsFlat (FlatTorus (Fin n)) :=
  isFlat_quotientAddGroup _ one_pos fun _ hg h0 => one_le_norm_of_mem_integerVectors hg h0

/-- The flat torus is homogeneous. -/
theorem isHomogeneous_flatTorus (n : ℕ) : IsHomogeneous (FlatTorus (Fin n)) :=
  isHomogeneous_of_seminormedAddCommGroup _

end TopComb.MetricGluing
