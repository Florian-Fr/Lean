module

public import TopComb.Hedetniemi.KU.NullFamily

/-!
# From the divisibility of fixed point degrees to families of nullhomotopies

An odd map `f` from the unit sphere of `ℝⁿ` to the space of nullhomotopies of `b` in sign
dimension `K` extends to an equivariant map of model spheres `S^{1+nσ} → S^{1+Kσ}` that restricts to
`b` on the fixed circles (`familySphereMap`): the point `(v, w)` with `‖v‖ = 1` goes to the value of
the nullhomotopy of the direction of `w` at the time `‖w‖`, and the points with `‖w‖ = 1` go to the
base point. This is the cone over the parameter sphere.

* `LandweberDivisibility.nullFamilyObstruction`: if the fixed point degrees are divisible by `2^ν`
  and `r < ν`, then there are no families of nullhomotopies of the map of degree `2^r`.
* `nullFamilyObstruction_of_landweber`, `nullFamilyObstruction_three_four`: Lemma 11 of
  *Counterexamples to the topological Hedetniemi conjecture* for maps, with the theorem of Landweber
  as a hypothesis. The exponent of that theorem is `landweberExponent`. For `a = 2r ≥ 2` complex
  K-theory gives the same conclusion without this hypothesis; see
  `TopComb.Hedetniemi.KU.CharacterDegree`.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height

namespace TopComb.Hedetniemi.NullFamily

variable {p : FixedCircle} {b : C(FixedCircle, FixedCircle)} {K n : ℕ}

/-- The value of `familySphereMap` at a point of the model sphere. -/
def familySphereFun (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K))
    (x : ModelSphere n) : ModelSphere K := by
  classical
  exact if h : x.val.1 = 0 then inclusion p else ballExtension f x.val.2 (normalized x.val.1 h)

theorem familySphereFun_of_ne_zero (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K))
    {x : ModelSphere n} (h : x.val.1 ≠ 0) :
    familySphereFun f x = ballExtension f x.val.2 (normalized x.val.1 h) := dite_eq_right h

theorem familySphereFun_of_norm_lt (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K))
    {x : ModelSphere n} (hx : ‖x.val.1‖ < 1) : familySphereFun f x = inclusion p := by
  unfold familySphereFun
  split_ifs with h
  · rfl
  · refine ballExtension_of_one_le f ?_ _
    have h1 := norm_eq_of_mem_sphere x
    rw [Prod.norm_def] at h1
    rcases max_choice ‖x.val.1‖ ‖x.val.2‖ with h' | h' <;> rw [h'] at h1
    · linarith
    · exact h1.ge

theorem continuous_familySphereFun
    (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K)) :
    Continuous (familySphereFun f) := by
  have hv : Continuous fun x : ModelSphere n => x.val.1 := continuous_subtype_val.fst
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x.val.1 = 0
  · have hU : IsOpen {x : ModelSphere n | ‖x.val.1‖ < 1} := isOpen_lt hv.norm continuous_const
    refine (continuousAt_const (y := inclusion p)).congr ?_
    filter_upwards [hU.mem_nhds (show ‖x.val.1‖ < 1 by rw [hx, norm_zero]; exact zero_lt_one)]
      with y hy
    exact (familySphereFun_of_norm_lt f hy).symm
  · have hU : IsOpen {x : ModelSphere n | x.val.1 ≠ 0} := isOpen_ne_fun hv continuous_const
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun y : {x : ModelSphere n | x.val.1 ≠ 0} => y.val.val.1 :=
      hv.comp continuous_subtype_val
    have h2 : Continuous fun y : {x : ModelSphere n | x.val.1 ≠ 0} =>
        ballExtension f y.val.val.2 (normalized y.val.val.1 y.2) :=
      (continuous_ballExtension f).comp
        ((continuous_subtype_val.snd.comp continuous_subtype_val).prodMk
          (((h1.norm.inv₀ fun y => norm_ne_zero_iff.mpr y.2).smul h1).subtype_mk _))
    exact h2.congr fun y => (familySphereFun_of_ne_zero f y.2).symm

/-- The equivariant map of model spheres defined by a family of nullhomotopies, the cone over the
parameter sphere. -/
def familySphereMap (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K)) :
    C(ModelSphere n, ModelSphere K) :=
  ⟨familySphereFun f, continuous_familySphereFun f⟩

theorem familySphereMap_reflect (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K))
    (hf : ∀ z, f (-z) = Height.flip (f z)) (x : ModelSphere n) :
    familySphereMap f (reflect x) = reflect (familySphereMap f x) := by
  change familySphereFun f (reflect x) = reflect (familySphereFun f x)
  by_cases h : x.val.1 = 0
  · rw [familySphereFun, familySphereFun, dite_eq_left h, dite_eq_left (by exact h),
      reflect_inclusion]
  · rw [familySphereFun, familySphereFun, dite_eq_right h, dite_eq_right (by exact h)]
    exact ballExtension_neg f hf _ _

theorem familySphereMap_inclusion (f : C(Metric.sphere (0 : Height.W n) 1, NullSpace p b K))
    (x : FixedCircle) : familySphereMap f (inclusion x) = inclusion (b x) := by
  have hx : x.val ≠ 0 := unitSphere_val_ne_zero x
  change familySphereFun f (inclusion x) = _
  rw [familySphereFun, dite_eq_right (by exact hx)]
  change ballExtension f 0 _ = _
  rw [ballExtension_zero]
  refine congrArg _ (congrArg b (Subtype.ext ?_))
  change NormedSpace.normalize x.val = x.val
  rw [NormedSpace.normalize, norm_eq_of_mem_sphere x, inv_one, one_smul]

end TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi
open NullFamily

theorem fixedCircleDegree_iterateCircle_square (r : ℕ) :
    fixedCircleDegree (iterateCircle circleSquare r) = 2 ^ r := by
  let hc := TauCeti.EuclideanSpace.sphereHomeomorphCircle
  have h : (hc : C(FixedCircle, Circle)).comp ((iterateCircle circleSquare r).comp
      (hc.symm : C(Circle, FixedCircle))) =
      ⟨fun z => z ^ ((2 ^ r : ℕ) : ℤ), continuous_zpow _⟩ := by
    ext1 z
    change hc (iterateCircle circleSquare r (hc.symm z)) = z ^ ((2 ^ r : ℕ) : ℤ)
    rw [iterateCircle_square, hc.apply_symm_apply, zpow_natCast]
  unfold fixedCircleDegree
  rw [h, ContinuousMap.circleDegree_zpow]
  push_cast
  rfl

/-- If the fixed point degrees of all equivariant maps `S^{1+(q+a)σ} → S^{1+qσ}` are divisible by
`2 ^ ν` and `r < ν`, then no sphere of dimension `K + a - 1` maps equivariantly to the space of
nullhomotopies of the map of degree `2 ^ r` in sign dimension `K`. -/
theorem LandweberDivisibility.nullFamilyObstruction {a ν r : ℕ} (h : LandweberDivisibility a ν)
    (hr : r < ν) : NullFamilyObstruction r a := by
  rintro K ⟨f, hf⟩
  have hd := h K (familySphereMap f) (familySphereMap_reflect f hf)
    (iterateCircle circleSquare r) (familySphereMap_inclusion f)
  rw [fixedCircleDegree_iterateCircle_square] at hd
  have hd' : (2 : ℕ) ^ ν ∣ 2 ^ r := by exact_mod_cast hd
  exact absurd ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd') (not_le.mpr hr)

/-- The exponent `ν(a)` in the theorem of Landweber: for `a = 8q + i ≥ 1` with `0 ≤ i ≤ 7` it is
`4q + 1` if `i = 0`, `4q + i` if `1 ≤ i ≤ 4`, and `4q + 4` if `5 ≤ i ≤ 7`. -/
def landweberExponent (a : ℕ) : ℕ :=
  4 * (a / 8) + if a % 8 = 0 then 1 else min (a % 8) 4

theorem landweberExponent_eight_mul (q : ℕ) : landweberExponent (8 * q) = 4 * q + 1 := by
  simp [landweberExponent]

theorem landweberExponent_of_le_four {q i : ℕ} (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    landweberExponent (8 * q + i) = 4 * q + i := by
  unfold landweberExponent
  split_ifs <;> omega

theorem landweberExponent_of_five_le {q i : ℕ} (h5 : 5 ≤ i) (h7 : i ≤ 7) :
    landweberExponent (8 * q + i) = 4 * q + 4 := by
  unfold landweberExponent
  split_ifs <;> omega

theorem lt_landweberExponent_two_mul (r : ℕ) : r < landweberExponent (2 * r) := by
  unfold landweberExponent
  split_ifs <;> omega

/-- Lemma 11 of *Counterexamples to the topological Hedetniemi conjecture* for `a = 2r`, for maps:
the theorem of Landweber for `a = 2r` implies that no sphere of dimension `K + 2r - 1` maps
equivariantly to the space of nullhomotopies of the map of degree `2 ^ r` in sign dimension
`K`. -/
theorem nullFamilyObstruction_of_landweber (r : ℕ)
    (h : LandweberDivisibility (2 * r) (landweberExponent (2 * r))) :
    NullFamilyObstruction r (2 * r) :=
  h.nullFamilyObstruction (lt_landweberExponent_two_mul r)

/-- Lemma 11 of *Counterexamples to the topological Hedetniemi conjecture* for `r = 3` and `a = 4`,
for maps, from the theorem of Landweber for `a = 4`. The hypothesis is proved in
`TopComb.Hedetniemi.KU.QuaternionicIndex` (`landweberDivisibility_landweberExponent_four`). -/
theorem nullFamilyObstruction_three_four (h : LandweberDivisibility 4 (landweberExponent 4)) :
    NullFamilyObstruction 3 4 :=
  h.nullFamilyObstruction (by decide)

end TopComb.Hedetniemi
