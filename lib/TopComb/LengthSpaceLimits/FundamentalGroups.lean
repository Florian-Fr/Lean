module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
public import TopComb.LengthSpaceLimits.FundamentalGroupoids
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.HomotopyEquiv
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.On
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.LocallyContractible
import TopComb.LengthSpaceLimits.Limits
import TopComb.LengthStructures.FiniteDistance

/-!
# Fundamental groups of limits of length spaces

Let length spaces `X i` converge to a compact space `Y` that is semilocally simply connected. For
all large `i` the fundamental group of `Y` is a quotient of the fundamental group of `X i`: each
sufficiently good approximation `X i → Y` defines a surjective homomorphism, whether or not it is
continuous, and the homomorphism induced by a continuous approximation is surjective.

In particular a limit of simply connected length spaces is simply connected, if it is compact and
semilocally simply connected. So the circle is not a limit of simply connected length spaces. It is
a limit of simply connected spaces that are not length spaces, namely of arcs with the metric of the
circle.

## Main results

* `exists_forall_surjective_fundamentalGroup`, `exists_forall_surjective_fundamentalGroup_map`: good
  approximations are surjective on fundamental groups.
* `eventually_forall_exists_surjective_fundamentalGroup`,
  `eventually_forall_surjective_fundamentalGroup_map`: the case of a convergent family.
* `simplyConnectedSpace_of_tendsto`: limits of simply connected length spaces.
* `not_tendsto_circle_of_simplyConnectedSpace`: the circle is not such a limit.
* `isSimplyConnected_image_coe_Icc`, `tendsto_image_coe_Icc_addCircle`: arcs with the metric of the
  circle converge to the circle.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercises 7.5.9,
  7.5.10 and 7.5.11.
-/

@[expose] public section

open CategoryTheory Filter Metric Set Topology TauCeti TopComb.MetricConvergence
open scoped ENNReal ContinuousMap

universe u

namespace TopComb.LengthSpaceLimits

section Surjective

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [IsLengthSpace Y]
  [SemilocallySimplyConnectedSpace Y]

variable (Y) in
/-- In a compact length space that is semilocally simply connected, there is a radius such that
paths in a ball of this radius with the same ends are homotopic. -/
theorem exists_forall_isPathHomotopyTrivial_ball :
    ∃ ρ > 0, ∀ y : Y, IsPathHomotopyTrivial (ball y ρ) := by
  have := LengthStructures.locallyPathConnectedSpace_of_isLengthSpace (X := Y)
  choose U hUo hyU _ hU using exists_isOpen_mem_isPathConnected_isPathHomotopyTrivial (X := Y)
  obtain ⟨ρ, hρ, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Y)) hUo
    fun y _ ↦ mem_iUnion.2 ⟨y, hyU y⟩
  refine ⟨ρ, hρ, fun y ↦ isPathHomotopyTrivial_def.2 fun a b p q hp hq ↦ ?_⟩
  obtain ⟨z, hz⟩ := h y (mem_univ y)
  exact isPathHomotopyTrivial_def.1 (hU z) p q (hp.trans hz) (hq.trans hz)

variable (Y) in
/-- **Approximations are surjective on fundamental groups.** Let the compact length space `Y` be
semilocally simply connected. There is a number `ε > 0` such that for each length space `X`, each
`ε`-isometry `f : X → Y`, continuous or not, and each point `x` there is a surjective homomorphism
from the fundamental group of `X` at `x` to the fundamental group of `Y` at `f x`. -/
theorem exists_forall_surjective_fundamentalGroup :
    ∃ ε > 0, ∀ (X : Type u) [MetricSpace X] [IsLengthSpace X] (f : X → Y), IsApproxIsometry ε f →
      ∀ x, ∃ φ : FundamentalGroup X x →* FundamentalGroup Y (f x), Function.Surjective φ := by
  obtain ⟨ρ, hρ, hY⟩ := exists_forall_isPathHomotopyTrivial_ball Y
  have hY' (y : Y) : IsPathHomotopyTrivial (ball y (4 * (ρ / 4))) := by
    rw [mul_div_cancel₀ _ four_ne_zero]
    exact hY y
  refine ⟨ρ / 4 / 32, by positivity, fun X _ _ f hf x ↦ ?_⟩
  refine ⟨(coarseFunctor hY' (show 0 < ρ / 4 / 4 by positivity)
    (hf.dist_lt_of_dist_lt_half (by linarith))).mapEnd (.mk x), fun g ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_coarseFunctor_map_eq hY' (by positivity) hf le_rfl x x g.asHom
  exact ⟨.of k, congrArg End.of hk⟩

variable (Y) in
/-- **Continuous approximations are surjective on fundamental groups.** Let the compact length space
`Y` be semilocally simply connected. There is a number `ε > 0` such that for each length space `X`
and each continuous `ε`-isometry `f : X → Y` the induced homomorphisms of the fundamental groups are
surjective. -/
theorem exists_forall_surjective_fundamentalGroup_map :
    ∃ ε > 0, ∀ (X : Type u) [MetricSpace X] [IsLengthSpace X] (f : C(X, Y)), IsApproxIsometry ε f →
      ∀ x, Function.Surjective (FundamentalGroup.map f x) := by
  obtain ⟨ρ, hρ, hY⟩ := exists_forall_isPathHomotopyTrivial_ball Y
  have hY' (y : Y) : IsPathHomotopyTrivial (ball y (4 * (ρ / 4))) := by
    rw [mul_div_cancel₀ _ four_ne_zero]
    exact hY y
  refine ⟨ρ / 4 / 32, by positivity, fun X _ _ f hf x g ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_coarseFunctor_map_eq hY' (by positivity) hf le_rfl x x g.asHom
  refine ⟨.of k, congrArg End.of ?_⟩
  have h := Functor.congr_hom (coarseFunctor_eq_map hY' (show 0 < ρ / 4 / 4 by positivity)
    (hf.dist_lt_of_dist_lt_half (by linarith)) f.continuous) k
  refine Eq.trans ?_ hk
  exact ((h.trans (Category.id_comp _)).trans (Category.comp_id _)).symm

end Surjective

/-! ### Convergent families -/

section Limits

variable {ι : Type*} {l : Filter ι} {X : ι → Type u} [∀ i, MetricSpace (X i)]
  [∀ i, IsLengthSpace (X i)] {Y : Type*} [MetricSpace Y] [CompactSpace Y]
  [SemilocallySimplyConnectedSpace Y]

/-- **Fundamental groups of limits** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 7.5.11). Let the length spaces `X i` converge to the compact space `Y`,
and let `Y` be semilocally simply connected. For all large `i` there are surjective homomorphisms
from the fundamental group of `X i` to the fundamental group of `Y`, for all base points. -/
theorem eventually_forall_exists_surjective_fundamentalGroup
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ (x : X i) (y : Y), ∃ φ : FundamentalGroup (X i) x →* FundamentalGroup Y y,
      Function.Surjective φ := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have := isLengthSpace_of_tendsto h (Frequently.of_forall fun i ↦ inferInstance)
  obtain ⟨ε, hε, hε'⟩ := exists_forall_surjective_fundamentalGroup.{u} Y
  filter_upwards [tendsto_correspondenceEGHDist_iff.1 h ε hε] with i ⟨f, hf⟩ x y
  have : Nonempty Y := ⟨y⟩
  have := IsLengthSpace.pathConnectedSpace (X := Y)
  obtain ⟨φ, hφ⟩ := hε' (X i) f hf x
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (f x) y
  exact ⟨e.toMonoidHom.comp φ, e.surjective.comp hφ⟩

/-- **Continuous approximations of limits** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Exercise 7.5.11). Let `X i` be length spaces and `Y` a compact space that is
semilocally simply connected, and let `f i : X i → Y` be continuous `ε i`-isometries, `ε i → 0`. For
all large `i` the map `f i` induces surjective homomorphisms of the fundamental groups. -/
theorem eventually_forall_surjective_fundamentalGroup_map {f : ∀ i, C(X i, Y)} {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (hf : ∀ᶠ i in l, IsApproxIsometry (ε i) (f i)) :
    ∀ᶠ i in l, ∀ x, Function.Surjective (FundamentalGroup.map (f i) x) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have := isLengthSpace_of_tendsto (tendsto_correspondenceEGHDist_of_isApproxIsometry hε
    (hf.mono fun i hi ↦ ⟨_, hi⟩)) (Frequently.of_forall fun i ↦ inferInstance)
  obtain ⟨δ, hδ, h⟩ := exists_forall_surjective_fundamentalGroup_map.{u} Y
  filter_upwards [hf, hε.eventually_lt_const hδ] with i hi hi' using h (X i) (f i) (hi.mono hi'.le)

/-- **Limits of simply connected length spaces**: if simply connected length spaces converge to a
compact space that is semilocally simply connected, then the limit is simply connected. -/
theorem simplyConnectedSpace_of_tendsto (hX : ∃ᶠ i in l, SimplyConnectedSpace (X i))
    (h : Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0)) : SimplyConnectedSpace Y := by
  have hl : l.NeBot := ⟨fun hl ↦ by simp [hl] at hX⟩
  have := isLengthSpace_of_tendsto h (Frequently.of_forall fun i ↦ inferInstance)
  obtain ⟨i, hi, h1, f, hf⟩ := (hX.and_eventually
    ((eventually_forall_exists_surjective_fundamentalGroup h).and
      (tendsto_correspondenceEGHDist_iff.1 h 1 one_pos))).exists
  have : Nonempty (X i) := inferInstance
  let x : X i := Classical.arbitrary _
  have : Nonempty Y := ⟨f x⟩
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨IsLengthSpace.pathConnectedSpace, fun y γ ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := h1 x y
  obtain ⟨a, ha⟩ := hφ (.of (Path.Homotopic.Quotient.mk γ))
  have h2 : a = 1 := by
    refine End.ext ?_
    exact Subsingleton.elim (α := Path.Homotopic.Quotient x x) _ _
  rw [h2, map_one] at ha
  exact Path.Homotopic.Quotient.eq.1 (congrArg End.asHom ha).symm

omit [CompactSpace Y] [SemilocallySimplyConnectedSpace Y] in
/-- **The circle is not a limit of simply connected length spaces** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Exercise 7.5.9), for any metric on the circle. -/
theorem not_tendsto_circle_of_simplyConnectedSpace (e : Y ≃ₜ Circle)
    (hX : ∃ᶠ i in l, SimplyConnectedSpace (X i)) :
    ¬Tendsto (fun i ↦ correspondenceEGHDist (X i) Y) l (𝓝 0) := by
  intro h
  have : CompactSpace Y := e.symm.compactSpace
  have : SemilocallySimplyConnectedSpace Circle := inferInstance
  have : SemilocallySimplyConnectedSpace Y :=
    e.toHomotopyEquiv.semilocallySimplyConnectedSpace
  have := simplyConnectedSpace_of_tendsto hX h
  exact Circle.not_simplyConnectedSpace (e.symm.toHomotopyEquiv.simplyConnectedSpace)

end Limits

/-! ### Arcs that converge to the circle -/

section Arcs

variable {p : ℝ}

/-- An arc of the circle of length `p` that is not the whole circle is simply connected. -/
theorem isSimplyConnected_image_coe_Icc [hp : Fact (0 < p)] {L : ℝ} (h0 : 0 ≤ L) (hL : L < p) :
    IsSimplyConnected ((↑) '' Icc 0 L : Set (AddCircle p)) := by
  let g (t : Icc 0 L) : AddCircle p := ((t : ℝ) : AddCircle p)
  have hgc : Continuous g := (AddCircle.continuous_mk' p).comp continuous_subtype_val
  have hgi : Function.Injective g := fun a b hab ↦ Subtype.ext
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) ⟨a.2.1, by linarith [a.2.2]⟩
      ⟨b.2.1, by linarith [b.2.2]⟩).1 hab)
  have hge : IsEmbedding g := (hgc.isClosedEmbedding hgi).isEmbedding
  have : ContractibleSpace (Icc 0 L) := (convex_Icc 0 L).contractibleSpace ⟨0, le_rfl, h0⟩
  have h1 : IsSimplyConnected (range g) :=
    hge.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  rwa [show range g = ((↑) '' Icc 0 L : Set (AddCircle p)) by
    rw [image_eq_range]] at h1

/-- **Arcs with the metric of the circle** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Remark 7.5.10): arcs of the length `L i` of a circle of the length `p` converge to
the circle if `L i → p` and if they have the metric of the circle. By
`isSimplyConnected_image_coe_Icc` they are simply connected for `0 ≤ L i < p`. -/
theorem tendsto_image_coe_Icc_addCircle [hp : Fact (0 < p)] {ι : Type*} {l : Filter ι} {L : ι → ℝ}
    (h0 : ∀ᶠ i in l, 0 ≤ L i) (hL : Tendsto L l (𝓝 p)) :
    Tendsto (fun i ↦ correspondenceEGHDist ((↑) '' Icc 0 (L i) : Set (AddCircle p)) (AddCircle p))
      l (𝓝 0) := by
  refine tendsto_correspondenceEGHDist_of_isApproxIsometry (ε := fun i ↦ |p - L i|)
    (by simpa using (tendsto_const_nhds (x := p)).sub hL |>.abs) ?_
  filter_upwards [h0] with i hi
  refine ⟨_, isApproxIsometry_subtype_val (abs_nonneg _) fun x ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) p, (t : AddCircle p) = x := by
    have := AddCircle.coe_image_Ico_eq p 0
    rw [zero_add] at this
    exact (this ▸ mem_univ x : x ∈ _ '' _)
  rcases le_total t (L i) with h | h
  · exact ⟨_, ⟨t, ⟨ht.1, h⟩, rfl⟩, by rw [dist_self]; positivity⟩
  · refine ⟨_, ⟨L i, ⟨hi, le_rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans ?_
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact (sub_le_sub_right ht.2.le _).trans (le_abs_self _)

end Arcs

end TopComb.LengthSpaceLimits
