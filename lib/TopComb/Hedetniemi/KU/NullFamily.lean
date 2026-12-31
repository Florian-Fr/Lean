module

public import TopComb.Hedetniemi.KU.Suspension
public import TopComb.Hedetniemi.Interfaces
public import TauCeti.Analysis.Complex.Euclidean.Space

/-!
# The complex K-theory obstruction for families of nullhomotopies

Let `P_r(K)` be the space `Pj circlePt circleSquare K r` of based nullhomotopies of the map of
degree `2 ^ r` onto the fixed circle of `S^{1+Kσ}`. An odd map from `S^{2(κ+r)+1}` to `P_r(2κ)`
yields, by evaluation of the nullhomotopy over `z` in the complex line spanned by `z`, an odd
homotopy of sphere bundles over the real projective space that complex K-theory excludes for
`κ ≥ 1` (`no_nullFamily_even`). The suspension reduces every sign dimension to this case.

* `nullFamilyObstruction_two_mul_add_two`: there is no odd map `S^{K+2r+1} → P_r(K)`, for all `r`
  and `K`. This is Lemma 14 of *Counterexamples to the topological Hedetniemi conjecture* as a
  statement on maps; for odd `K` the dimension of the sphere is smaller by one than there.
* `NullFamilyObstruction.mono`, `nullFamilyObstruction_of_large`: the obstruction passes to larger
  `a`, and it suffices to know it for arbitrarily large sign dimensions.
-/

@[expose] public section

noncomputable section
open Set hiding inclusion
open Metric Topology
open scoped unitInterval
open TopComb.Hedetniemi.Height
open TopComb.Hedetniemi.KU

namespace TopComb.Hedetniemi.NullFamily

/-- The linear isometry from the plane of the trivial coordinates to `ℂ`. -/
abbrev planeCoord : Height.V ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem planeCoord_radialMap (r : ℕ) (v : Height.V) :
    planeCoord (radialMap (iterateCircle circleSquare r) v) = powRad r (planeCoord v) := by
  by_cases hv : v = 0
  · subst v
    simp [powRad, radial]
  · have hv' : planeCoord v ≠ 0 := fun h => hv (planeCoord.injective (h.trans (map_zero _).symm))
    have hp := congrArg Subtype.val (iterateCircle_square r (normalized v hv))
    rw [TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply, Circle.coe_pow,
      TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply] at hp
    change planeCoord _ = planeCoord (‖v‖⁻¹ • v) ^ 2 ^ r at hp
    rw [radialMap_of_ne_zero _ hv, map_smul, hp]
    change _ = radial (spherePower r) ((), planeCoord v)
    simp only [radial, dite_eq_right hv', LinearIsometryEquiv.norm_map, map_smul]
    change _ = ‖v‖ • (‖planeCoord v‖⁻¹ • planeCoord v) ^ 2 ^ r
    rw [LinearIsometryEquiv.norm_map]

/-- The real linear parametrization `v ↦ v • z` of the complex line spanned by `z`. -/
def lineMap (h : ℕ) (z : RPAbove h) : Height.V →L[ℝ] FrameE h :=
  ((ContinuousLinearMap.toSpanSingleton ℂ (rpE h z)).restrictScalars ℝ).comp
    planeCoord.toContinuousLinearEquiv.toContinuousLinearMap

/-- The coordinate of the orthogonal projection to the complex line spanned by `z`. -/
def lineProjection (h : ℕ) (z : RPAbove h) : FrameE h →L[ℝ] Height.V :=
  planeCoord.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((innerSL ℂ (rpE h z)).restrictScalars ℝ)

theorem lineMap_apply (h : ℕ) (z : RPAbove h) (v : Height.V) :
    lineMap h z v = planeCoord v • rpE h z := rfl

theorem lineProjection_apply (h : ℕ) (z : RPAbove h) (x : FrameE h) :
    lineProjection h z x = planeCoord.symm (coef (rpE h z) x) := rfl

theorem continuous_lineMap (h : ℕ) : Continuous (lineMap h) :=
  continuous_clm_apply.mpr fun v =>
    (continuous_const (y := planeCoord v)).smul (rpE h).continuous

theorem continuous_lineProjection (h : ℕ) : Continuous (lineProjection h) :=
  continuous_clm_apply.mpr fun x => planeCoord.symm.continuous.comp
    ((rpE h).continuous.inner (continuous_const (y := x)))

/-- The complex lines spanned by the points of the sphere `S^{2h+1}`, with the orthogonal
projections to them. -/
def complexLines (h : ℕ) : PlaneFamily (RPAbove h) (FrameE h) where
  ι := ⟨lineMap h, continuous_lineMap h⟩
  π := ⟨lineProjection h, continuous_lineProjection h⟩
  π_ι z v := by
    change lineProjection h z (lineMap h z v) = v
    rw [lineMap_apply, lineProjection_apply, coef_smul, coef_self _ (rpE_unit h z), mul_one,
      LinearIsometryEquiv.symm_apply_apply]
  ι_neg z := by
    refine ContinuousLinearMap.ext fun v => ?_
    change lineMap h (-z) v = -lineMap h z v
    rw [lineMap_apply, lineMap_apply, rpE_odd, smul_neg]
  π_neg z := by
    refine ContinuousLinearMap.ext fun x => ?_
    change lineProjection h (-z) x = -lineProjection h z x
    rw [lineProjection_apply, lineProjection_apply, coef, coef, rpE_odd, inner_neg_left, map_neg]

theorem complexLines_powerVector (h r : ℕ) (z : RPAbove h) (x : FrameE h) :
    x + (complexLines h).ι z (radialMap (iterateCircle circleSquare r) ((complexLines h).π z x) -
      (complexLines h).π z x) = powerVector r (rpE h z) x := by
  change x + lineMap h z (radialMap _ (lineProjection h z x) - lineProjection h z x) = _
  rw [lineMap_apply, lineProjection_apply, map_sub, planeCoord_radialMap,
    LinearIsometryEquiv.apply_symm_apply, powerVector, cut, sub_smul]
  abel

theorem complexLines_circlePt (h : ℕ) (z : RPAbove h) :
    (complexLines h).ι z circlePt.val = rpE h z := by
  change planeCoord circlePt.val • rpE h z = _
  have hp : planeCoord circlePt.val = 1 := by
    rw [← TauCeti.EuclideanSpace.coe_sphereHomeomorphCircle_apply]
    simp [circlePt]
  rw [hp, one_smul]

/-- For `κ ≥ 1` there is no odd map from `S^{2(κ+r)+1}` to the space of nullhomotopies of the map
of degree `2 ^ r` in sign dimension `2κ`. -/
theorem no_nullFamily_even (κ r : ℕ) (hκ : 0 < κ)
    (f : C(RPAbove (κ + r), Pj circlePt circleSquare (2 * κ) r))
    (hf : ∀ z, f (-z) = Height.flip (f z)) : False := by
  let e : Height.W (2 * κ) ≃L[ℝ] (Fin κ → ℂ) :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [complexPi_finrank]; simp)).toContinuousLinearEquiv
  let A : (FrameE (κ + r) × Height.W (2 * κ)) ≃L[ℝ] (FrameE (κ + r) × (Fin κ → ℂ)) :=
    (ContinuousLinearEquiv.refl ℝ _).prodCongr e
  let N := nullHomotopy (complexLines (κ + r)) circlePt (iterateCircle circleSquare r) (2 * κ)
  let H : C(I × (RPAbove (κ + r) × UnitSphere (FrameE (κ + r))),
      UnitSphere (FrameE (κ + r) × (Fin κ → ℂ))) :=
    (sphereTransport A).comp (N.comp
      ⟨fun q => (q.1, (q.2.1, f q.2.1, q.2.2)), by fun_prop⟩)
  have hval : ∀ (y : UnitSphere (FrameE (κ + r) × Height.W (2 * κ))) (v : FrameE (κ + r)),
      ‖v‖ = 1 → y.val = NormedSpace.normalize ((v, 0) : FrameE (κ + r) × Height.W (2 * κ)) →
      (sphereTransport A y).val = (v, 0) := by
    intro y v hv hy
    have hn : ‖((v, 0) : FrameE (κ + r) × Height.W (2 * κ))‖ = 1 := by
      rw [Prod.norm_def, hv, norm_zero, max_eq_left zero_le_one]
    rw [NormedSpace.normalize, hn, inv_one, one_smul] at hy
    change NormedSpace.normalize (A y.val) = _
    have hA : A y.val = (v, 0) := by
      rw [hy]
      exact Prod.ext rfl (map_zero e)
    have hn' : ‖((v, 0) : FrameE (κ + r) × (Fin κ → ℂ))‖ = 1 := by
      rw [Prod.norm_def, hv, norm_zero, max_eq_left zero_le_one]
    rw [hA, NormedSpace.normalize, hn', inv_one, one_smul]
  refine no_rp_sphere_homotopy κ r hκ H (fun t z x => ?_) (fun z x => ?_) (fun z x => ?_)
  · change (sphereTransport A (N (t, (-z, f (-z), -x)))).val =
      -(sphereTransport A (N (t, (z, f z, x)))).val
    rw [hf, nullHomotopy_neg]
    exact congrArg Subtype.val (sphereTransport_neg A (N (t, (z, f z, x))))
  · refine hval _ _ ?_ ?_
    · rw [powerVector_norm _ _ _ (rpE_unit _ z), norm_eq_of_mem_sphere x]
    · rw [← complexLines_powerVector]
      exact nullHomotopy_zero _ z (f z) x
  · refine hval _ _ (rpE_unit _ z) ?_
    rw [← complexLines_circlePt]
    exact nullHomotopy_one _ z (f z) x

/-- The unit sphere of `ℝᵐ` maps to the unit sphere of `ℝⁿ` by an odd map if `m ≤ n`. -/
theorem exists_odd_sphereInclusion {m n : ℕ} (h : m ≤ n) :
    ∃ g : C(Metric.sphere (0 : Height.W m) 1, Metric.sphere (0 : Height.W n) 1),
      ∀ z, g (-z) = -g z := by
  let A : Height.W m → Height.W n := fun x =>
    WithLp.toLp 2 fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else 0
  have hA : Continuous A := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    split_ifs with hi
    · exact PiLp.continuous_apply 2 _ _
    · exact continuous_const
  have h0 : ∀ x, x ≠ 0 → A x ≠ 0 := by
    intro x hx hA0
    refine hx (PiLp.ext fun i => ?_)
    have hi := congrArg (fun y : Height.W n => y (Fin.castLE h i)) hA0
    simpa [A] using hi
  refine ⟨normalizedFamily (fun x : Metric.sphere (0 : Height.W m) 1 => A x.val)
    (hA.comp continuous_subtype_val) (fun x => h0 _ (unitSphere_val_ne_zero x)), fun z => ?_⟩
  apply Subtype.ext
  change NormedSpace.normalize (A (-z.val)) = -NormedSpace.normalize (A z.val)
  rw [← NormedSpace.normalize_neg]
  congr 1
  refine PiLp.ext fun i => ?_
  by_cases hi : i.val < m <;> simp [A, hi]

theorem iterateCircle_square_circlePt (r : ℕ) :
    iterateCircle circleSquare r circlePt = circlePt := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change iterateCircle circleSquare r (circleSquare circlePt) = _
    rw [circleSquare_fixed, ih]

/-- An odd map from the unit sphere of `ℝⁿ` to the nullhomotopies in sign dimension `K` gives an
odd map from the unit sphere of `ℝⁿ⁺ˢ` to the nullhomotopies in sign dimension `K + s`. -/
theorem exists_iterated_suspension {n K r : ℕ} (s : ℕ)
    (h : ∃ f : C(Metric.sphere (0 : Height.W n) 1, Pj circlePt circleSquare K r),
      ∀ z, f (-z) = Height.flip (f z)) :
    ∃ f : C(Metric.sphere (0 : Height.W (n + s)) 1, Pj circlePt circleSquare (K + s) r),
      ∀ z, f (-z) = Height.flip (f z) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨g, hg⟩ := exists_suspension (Height.W (n + s)) (iterateCircle_square_circlePt r) f hf
    let e : Height.W (n + s + 1) ≃L[ℝ] (Height.W (n + s) × ℝ) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Height.W])).toContinuousLinearEquiv
    refine ⟨g.comp (sphereTransport e), fun z => ?_⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ← hg]
    exact congrArg g (sphereTransport_neg e z)

end TopComb.Hedetniemi.NullFamily

namespace TopComb.Hedetniemi

open NullFamily

/-- The obstruction for `a` implies the obstruction for every larger number. -/
theorem NullFamilyObstruction.mono {r a a' : ℕ} (h : NullFamilyObstruction r a) (ha : a ≤ a') :
    NullFamilyObstruction r a' := by
  rintro K ⟨f, hf⟩
  obtain ⟨g, hg⟩ := exists_odd_sphereInclusion (Nat.add_le_add_left ha K)
  exact h K ⟨f.comp g, fun z => by rw [ContinuousMap.comp_apply, hg, hf]; rfl⟩

/-- It suffices to show the obstruction for arbitrarily large sign dimensions. -/
theorem nullFamilyObstruction_of_large {r a : ℕ}
    (h : ∀ K, ∃ s, ¬∃ f : C(Metric.sphere (0 : Height.W (K + s + a)) 1,
      Pj circlePt circleSquare (K + s) r), ∀ z, f (-z) = Height.flip (f z)) :
    NullFamilyObstruction r a := by
  intro K hK
  obtain ⟨s, hs⟩ := h K
  obtain ⟨f, hf⟩ := exists_iterated_suspension s hK
  obtain ⟨g, hg⟩ := exists_odd_sphereInclusion (m := K + s + a) (n := K + a + s) (by omega)
  exact hs ⟨f.comp g, fun z => by rw [ContinuousMap.comp_apply, hg, hf]; rfl⟩

/-- For all `r` and `K` there is no odd map from the sphere of dimension `K + 2r + 1` to the space
of based nullhomotopies of the map of degree `2 ^ r` onto the fixed circle of `S^{1+Kσ}`. This is
the statement of Lemma 14 of *Counterexamples to the topological Hedetniemi conjecture* for maps.
There the number `a` is `2r + 2` for even `K` and `2r + 3` for odd `K`; here it is `2r + 2` in both
cases. -/
theorem nullFamilyObstruction_two_mul_add_two (r : ℕ) : NullFamilyObstruction r (2 * r + 2) := by
  refine nullFamilyObstruction_of_large fun K => ⟨K + 2, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨g, hg⟩ := exists_odd_sphereInclusion (m := 2 * (K + 1 + r) + 1 + 1)
    (n := K + (K + 2) + (2 * r + 2)) (by omega)
  have hK : K + (K + 2) = 2 * (K + 1) := by omega
  have key : ∀ (K' : ℕ), K' = 2 * (K + 1) → ∀ f' : C(RPAbove (K + 1 + r),
      Pj circlePt circleSquare K' r), (∀ z, f' (-z) = Height.flip (f' z)) → False := by
    rintro _ rfl f' hf'
    exact no_nullFamily_even (K + 1) r (Nat.succ_pos K) f' hf'
  exact key _ hK (f.comp g) fun z => by rw [ContinuousMap.comp_apply, hg, hf]; rfl

/-- Lemma 14 of *Counterexamples to the topological Hedetniemi conjecture* for maps, with the
numbers `a = 2r + 2` for even `K` and `a = 2r + 3` for odd `K`: there is no odd map from the sphere
of dimension `K + a - 1` to the space `P_r` of nullhomotopies in sign dimension `K`. -/
theorem no_nullFamily_of_parity (r K a : ℕ)
    (ha : a = if Even K then 2 * r + 2 else 2 * r + 3) :
    ¬∃ f : C(Metric.sphere (0 : Height.W (K + a)) 1, Pj circlePt circleSquare K r),
      ∀ z, f (-z) = Height.flip (f z) :=
  (nullFamilyObstruction_two_mul_add_two r).mono (by rw [ha]; split_ifs <;> omega) K

end TopComb.Hedetniemi
