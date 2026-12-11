module

public import TopComb.Homotopy.Freudenthal.Basic

@[expose] public section

/-!
# Coordinate reflections of spheres and the suspension homomorphism

Let `Rₖ : Sⁿ → Sⁿ` be the reflection of the unit sphere of `ℝⁿ⁺¹` in its `k`-th coordinate
(`TopComb.Freudenthal.sphFlip`). This file proves, for Tau Ceti's model of spheres and of the
suspension homomorphism `E : π_{m+1}(Sⁿ) → π_{m+2}(Sⁿ⁺¹)`:

* `cubeToSphere : Iⁿ → Sⁿ` commutes with the coordinate reflections: reversing the `i`-th
  coordinate of the cube is `R_i` on the sphere (`TopComb.Freudenthal.cubeToSphere_cubeFlip`).
  The map is a composite of an affine map, a radial rescaling of the sup-norm ball onto the
  Euclidean ball (a gauge rescaling, `TopComb.Freudenthal.gaugeRescale_negCoord`) and an explicit
  formula, each of which commutes with negating a coordinate;
* hence `E` commutes with the reflections in the coordinates other than the last two
  (`TopComb.Freudenthal.map_sphFlip_sphereSuspensionHom`), and the reflection in the suspension
  coordinate inverts suspensions (`TopComb.Freudenthal.map_sphFlip_last_sphereSuspensionHom`);
* two coordinate reflections fixing the north pole are homotopic relative to it, through the
  reflections in the unit vectors `cos(πθ/2) eᵢ + sin(πθ/2) eⱼ`
  (`TopComb.Freudenthal.sphFlipHomotopyRel`), so they induce the same maps on homotopy groups
  (`TopComb.Freudenthal.map_sphFlip_eq`).

Together these say that a reflection acts as `−1` on suspension classes; this is the geometric
input of `2·Eη = 0` (`TopComb.Homotopy.Freudenthal.Hopf`).
-/

open Metric TauCeti
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace TopComb.Freudenthal

/-- The gauge of a set is invariant under a linear equivalence preserving it. -/
theorem gauge_apply_of_image_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E ≃ₗ[ℝ] E)
    {s : Set E} (hs : A '' s = s) (x : E) : gauge s (A x) = gauge s x := by
  have hmem : ∀ y, A y ∈ s ↔ y ∈ s := fun y ↦ by
    conv_lhs => rw [← hs]
    exact A.injective.mem_set_image
  simp only [gauge_def', ← map_smul, hmem]

/-- A linear equivalence preserves a set as soon as it preserves membership. -/
theorem image_eq_of_forall_mem_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (A : E ≃ₗ[ℝ] E)
    {s : Set E} (h : ∀ y, A y ∈ s ↔ y ∈ s) : A '' s = s := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨A.symm y, (h _).1 (by simpa using hy), by simp⟩⟩
  rintro ⟨z, hz, rfl⟩
  exact (h z).2 hz

/-- Negation of the `i`-th coordinate of `Fin n → ℝ`, as a linear equivalence. -/
def negCoord {n : ℕ} (i : Fin n) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.piCongrRight fun j ↦ if j = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ

/-- The coordinates of `negCoord i v`. -/
theorem negCoord_apply {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (j : Fin n) :
    negCoord i v j = if j = i then -v j else v j := by
  simp only [negCoord, LinearEquiv.piCongrRight_apply]
  split_ifs <;> simp

/-- `negCoord` preserves absolute values of coordinates. -/
theorem abs_negCoord_apply {n : ℕ} (i : Fin n) (v : Fin n → ℝ) (j : Fin n) :
    |negCoord i v j| = |v j| := by
  rw [negCoord_apply]; split_ifs <;> simp


/-- Negation of the `i`-th coordinate of `EuclideanSpace ℝ (Fin n)`. -/
def negE {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    ((negCoord i).trans (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.symm)

/-- The coordinates of `negE i x`. -/
theorem negE_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    negE i x j = if j = i then -x j else x j := by
  simp [negE, negCoord_apply]

/-- `negE` is an isometry. -/
theorem norm_negE {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ‖negE i x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [negE_apply]; split_ifs <;> simp

/-- `negE` read in `Fin n → ℝ` is `negCoord`. -/
theorem equiv_negE {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.equiv (Fin n) ℝ (negE i x) = negCoord i (EuclideanSpace.equiv (Fin n) ℝ x) := by
  ext j; simp [negE_apply, negCoord_apply]

/-- `negCoord` preserves the closed unit ball of the sup norm. -/
theorem image_negCoord_closedBall {n : ℕ} (i : Fin n) :
    negCoord i '' closedBall (0 : Fin n → ℝ) 1 = closedBall 0 1 :=
  image_eq_of_forall_mem_iff _ fun v ↦ by
    simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs,
      abs_negCoord_apply]

/-- `negCoord` preserves the image of the Euclidean unit ball. -/
theorem image_negCoord_image_closedBall {n : ℕ} (i : Fin n) :
    negCoord i '' (EuclideanSpace.equiv (Fin n) ℝ '' closedBall 0 1) =
      EuclideanSpace.equiv (Fin n) ℝ '' closedBall 0 1 :=
  image_eq_of_forall_mem_iff _ fun v ↦ by
    constructor
    · rintro ⟨x, hx, hxv⟩
      refine ⟨negE i x, ?_, ?_⟩
      · rwa [mem_closedBall_zero_iff, norm_negE, ← mem_closedBall_zero_iff]
      · rw [equiv_negE, hxv]
        ext j; simp only [negCoord_apply]; split_ifs <;> simp
    · rintro ⟨x, hx, rfl⟩
      exact ⟨negE i x, by rwa [mem_closedBall_zero_iff, norm_negE, ← mem_closedBall_zero_iff],
        equiv_negE i x⟩

/-- The radial rescaling between the Euclidean and the sup-norm unit balls commutes with
`negCoord`. -/
theorem gaugeRescale_negCoord {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    gaugeRescale (EuclideanSpace.equiv (Fin n) ℝ '' closedBall 0 1) (closedBall 0 1)
        (negCoord i v) =
      negCoord i (gaugeRescale (EuclideanSpace.equiv (Fin n) ℝ '' closedBall 0 1)
        (closedBall 0 1) v) := by
  rw [gaugeRescale_def, gaugeRescale_def, map_smul,
    gauge_apply_of_image_eq _ (image_negCoord_image_closedBall i),
    gauge_apply_of_image_eq _ (image_negCoord_closedBall i)]


/-- Reversal of the `i`-th coordinate of a point of the cube. -/
def cubeFlip {N : Type*} [DecidableEq N] (i : N) (y : I^N) : I^N :=
  fun j ↦ if j = i then σ (y j) else y j

/-- The radial homeomorphism of the disk onto the cube commutes with the reflections in a
coordinate. -/
theorem diskHomeomorphCube_negE {n : ℕ} (i : Fin n)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :
    diskHomeomorphCube.{0} n (ULift.up ⟨negE i x, by
        rw [mem_closedBall_zero_iff, norm_negE, ← mem_closedBall_zero_iff]; exact x.2⟩) =
      cubeFlip i (diskHomeomorphCube.{0} n (ULift.up x)) := by
  funext j
  apply Subtype.ext
  rw [cubeFlip]
  have key : ∀ z : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ((diskHomeomorphCube.{0} n (ULift.up z) j : I) : ℝ) =
      ((gaugeRescale (EuclideanSpace.equiv (Fin n) ℝ '' closedBall 0 1) (closedBall 0 1)
        (EuclideanSpace.equiv (Fin n) ℝ (z : EuclideanSpace ℝ (Fin n)))) j + 1) / 2 := by
    intro z
    erw [diskHomeomorphCube_apply, coe_cubeHomeomorphClosedBall_symm_apply,
      coe_diskHomeomorphClosedBall_apply, ContinuousLinearEquiv.unitBallHomeomorph_apply]
  split_ifs with hj
  · subst hj
    rw [unitInterval.coe_symm_eq, key, key]
    simp only [equiv_negE, gaugeRescale_negCoord, negCoord_apply, ↓reduceIte]
    ring
  · rw [key, key]
    simp only [equiv_negE, gaugeRescale_negCoord, negCoord_apply, hj, ↓reduceIte]


/-- The reflection of the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` in the `k`-th coordinate hyperplane. -/
def sphFlip {n : ℕ} (k : Fin (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    where
  toFun v := ⟨negE k v, by rw [mem_sphere_zero_iff_norm, norm_negE]; exact norm_eq_of_mem_sphere v⟩
  continuous_toFun :=
    ((negE k).toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _

/-- The coordinates of `sphFlip k v`. -/
theorem coe_sphFlip_apply {n : ℕ} (k : Fin (n + 1)) (v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (j : Fin (n + 1)) : (sphFlip k v : EuclideanSpace ℝ (Fin (n + 1))) j =
      if j = k then -(v : EuclideanSpace ℝ (Fin (n + 1))) j else (v : EuclideanSpace ℝ (Fin (n + 1))) j :=
  negE_apply k _ j

/-- **`cubeToSphere` commutes with the coordinate reflections**: reversing the `i`-th coordinate
of the cube reflects the sphere in its `i`-th coordinate. -/
theorem cubeToSphere_cubeFlip {n : ℕ} (i : Fin n) (y : I^(Fin n)) :
    cubeToSphere n (cubeFlip i y) = sphFlip i.castSucc (cubeToSphere n y) := by
  set z := ((diskHomeomorphCube.{0} n).symm y).down with hz
  have hy : y = diskHomeomorphCube.{0} n (ULift.up z) := by
    rw [hz]; exact ((diskHomeomorphCube.{0} n).apply_symm_apply y).symm
  have hflip : (diskHomeomorphCube.{0} n).symm (cubeFlip i y) = ULift.up ⟨negE i z, by
      rw [mem_closedBall_zero_iff, norm_negE, ← mem_closedBall_zero_iff]; exact z.2⟩ := by
    rw [hy, ← diskHomeomorphCube_negE]
    exact (diskHomeomorphCube.{0} n).symm_apply_apply _
  apply Subtype.ext
  ext j
  rw [cubeToSphere_apply, cubeToSphere_apply, hflip, ← hz, coe_sphFlip_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [ite_eq_right_iff.2 fun h ↦ absurd h (Fin.castSucc_ne_last i).symm, closedBallToSphere_apply_last,
      closedBallToSphere_apply_last]
    simp [norm_negE]
  | cast j =>
    rw [closedBallToSphere_apply_castSucc, closedBallToSphere_apply_castSucc]
    simp only [Fin.castSucc_inj, norm_negE, negE_apply]
    split_ifs <;> ring


/-- Appending a coordinate commutes with reversing an earlier coordinate. -/
theorem snoc_cubeFlip {n : ℕ} (i : Fin n) (y : I^(Fin n)) (t : I) :
    (Fin.snoc (cubeFlip i y) t : I^(Fin (n + 1))) = cubeFlip i.castSucc (Fin.snoc y t) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [cubeFlip, (Fin.castSucc_ne_last i).symm]
  | cast j => simp [cubeFlip, Fin.castSucc_inj]

/-- Reversing the appended coordinate is reversing the last coordinate. -/
theorem snoc_symm {n : ℕ} (y : I^(Fin n)) (t : I) :
    (Fin.snoc y (σ t) : I^(Fin (n + 1))) = cubeFlip (Fin.last n) (Fin.snoc y t) := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [cubeFlip]
  | cast j => simp [cubeFlip, Fin.castSucc_ne_last]

/-- The suspension map commutes with the reflections in the coordinates of `Sⁿ` other than the
last one. -/
theorem sphereSuspensionMap_sphFlip {n : ℕ} [NeZero n] (i : Fin n) (v : Sph n) (t : I) :
    sphereSuspensionMap n (sphFlip i.castSucc v, t) =
      sphFlip i.castSucc.castSucc (sphereSuspensionMap n (v, t)) := by
  obtain ⟨y, rfl⟩ := cubeToSphere_surjective (n := n) v
  rw [← cubeToSphere_cubeFlip, sphereSuspensionMap_cubeToSphere, sphereSuspensionMap_cubeToSphere,
    snoc_cubeFlip, cubeToSphere_cubeFlip]

/-- Reversing the suspension coordinate is the reflection in the last-but-one coordinate. -/
theorem sphereSuspensionMap_symm {n : ℕ} [NeZero n] (v : Sph n) (t : I) :
    sphereSuspensionMap n (v, σ t) = sphFlip (Fin.last n).castSucc (sphereSuspensionMap n (v, t)) := by
  obtain ⟨y, rfl⟩ := cubeToSphere_surjective (n := n) v
  rw [sphereSuspensionMap_cubeToSphere, sphereSuspensionMap_cubeToSphere, snoc_symm,
    cubeToSphere_cubeFlip]


/-- A reflection in a coordinate other than the last fixes the north pole. -/
theorem sphFlip_northPole {n : ℕ} {k : Fin (n + 1)} (hk : k ≠ Fin.last n) :
    sphFlip k (sphereNorthPole n) = sphereNorthPole n := by
  apply Subtype.ext
  ext j
  rw [coe_sphFlip_apply]
  split_ifs with h
  · subst h; simp [coe_sphereNorthPole, hk]
  · rfl

/-- The representative `(y, s) ↦ σ (p y, s)` of the suspension of the class of `p`. -/
def suspLoop {n m : ℕ} [NeZero n] (p : Ω^ (Fin (m + 1)) (Sph n) (sphereNorthPole n)) :
    Ω^ (Fin (m + 2)) (Sph (n + 1)) (sphereNorthPole (n + 1)) :=
  GenLoop.genLoopLoopHomeomorph _ (m + 1)
    (GenLoop.map (sphereMeridian n) (sphereMeridian_northPole n) p)

/-- The value of `suspLoop p`. -/
theorem suspLoop_apply {n m : ℕ} [NeZero n] (p : Ω^ (Fin (m + 1)) (Sph n) (sphereNorthPole n))
    (t : I^(Fin (m + 2))) :
    suspLoop p t = sphereSuspensionMap n (p (Fin.init t), t (Fin.last (m + 1))) := by
  rw [suspLoop, GenLoop.genLoopLoopHomeomorph_apply, GenLoop.map_apply, sphereMeridian_apply]
  rfl

/-- `E [p] = [suspLoop p]`. -/
theorem sphereSuspensionHom_mk_suspLoop {n m : ℕ} [NeZero n]
    (p : Ω^ (Fin (m + 1)) (Sph n) (sphereNorthPole n)) :
    sphereSuspensionHom n m ⟦p⟧ = ⟦suspLoop p⟧ :=
  sphereSuspensionHom_mk p _ (suspLoop_apply p)

/-- **Suspension commutes with the reflections in the coordinates other than the last.** -/
theorem map_sphFlip_sphereSuspensionHom {n : ℕ} [NeZero n] (i : Fin n) (m : ℕ)
    (a : π_ (m + 1) (Sph n) (sphereNorthPole n)) :
    HomotopyGroup.map (sphFlip i.castSucc.castSucc)
        (sphFlip_northPole (Fin.castSucc_ne_last _)) (sphereSuspensionHom n m a) =
      sphereSuspensionHom n m (HomotopyGroup.map (sphFlip i.castSucc)
        (sphFlip_northPole (Fin.castSucc_ne_last _)) a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [sphereSuspensionHom_mk_suspLoop, HomotopyGroup.map_mk, HomotopyGroup.map_mk]
    refine (sphereSuspensionHom_mk _ _ fun t ↦ ?_).symm
    rw [GenLoop.map_apply, GenLoop.map_apply, suspLoop_apply, sphereSuspensionMap_sphFlip]

/-- **The reflection in the suspension coordinate inverts suspensions.** -/
theorem map_sphFlip_last_sphereSuspensionHom {n : ℕ} [NeZero n] (m : ℕ)
    (a : π_ (m + 1) (Sph n) (sphereNorthPole n)) :
    HomotopyGroup.map (sphFlip (Fin.last n).castSucc)
        (sphFlip_northPole (Fin.castSucc_ne_last _)) (sphereSuspensionHom n m a) =
      (sphereSuspensionHom n m a)⁻¹ := by
  induction a using Quotient.inductionOn with
  | h p =>
    rw [sphereSuspensionHom_mk_suspLoop, HomotopyGroup.map_mk,
      HomotopyGroup.inv_spec (i := Fin.last (m + 1))]
    congr 1
    refine GenLoop.ext _ _ fun t ↦ ?_
    rw [GenLoop.map_apply, GenLoop.symmAt, GenLoop.coe_copy, suspLoop_apply, suspLoop_apply,
      ← sphereSuspensionMap_symm]
    have h : (Fin.init fun j ↦ if j = Fin.last (m + 1) then σ (t (Fin.last (m + 1))) else t j) =
        Fin.init t := funext fun j ↦ by simp [Fin.init, Fin.castSucc_ne_last]
    simp only [h, ↓reduceIte]


section Rotation

variable {n : ℕ}

/-- The unit vector `cos(πθ/2) eᵢ + sin(πθ/2) eⱼ`. -/
def rotVec (i j : Fin (n + 1)) (θ : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Real.cos (Real.pi * θ / 2) • EuclideanSpace.single i 1 +
    Real.sin (Real.pi * θ / 2) • EuclideanSpace.single j 1

/-- `rotVec i j θ` is a unit vector for `i ≠ j`. -/
theorem norm_rotVec {i j : Fin (n + 1)} (hij : i ≠ j) (θ : ℝ) : ‖rotVec i j θ‖ = 1 := by
  have h : ‖rotVec i j θ‖ ^ 2 = 1 := by
    rw [rotVec, norm_add_sq_real, norm_smul, norm_smul, PiLp.norm_single,
      PiLp.norm_single, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
    simp only [hij, ↓reduceIte, Real.norm_eq_abs, norm_one, mul_one, mul_zero,
      sq_abs, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ / 2)]
  nlinarith [norm_nonneg (rotVec i j θ)]

/-- The reflection of `x` in the hyperplane orthogonal to the unit vector `u`. -/
def reflVec (u x : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  x - (2 * inner ℝ x u) • u

/-- Reflection in the hyperplane orthogonal to a unit vector is an isometry. -/
theorem norm_reflVec {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : ‖u‖ = 1) (x) :
    ‖reflVec u x‖ = ‖x‖ := by
  have h : ‖reflVec u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [reflVec, norm_sub_sq_real, inner_smul_right, norm_smul, hu, Real.norm_eq_abs]
    rw [mul_one, sq_abs]; ring
  nlinarith [norm_nonneg (reflVec u x), norm_nonneg x, sq_nonneg (‖reflVec u x‖ - ‖x‖),
    sq_nonneg (‖reflVec u x‖ + ‖x‖)]

/-- Reflection in the coordinate hyperplane `xᵢ = 0` is `negE i`. -/
theorem reflVec_single (i : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    reflVec (EuclideanSpace.single i 1) x = negE i x := by
  ext k
  rw [reflVec, negE_apply, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.inner_single_right,
    PiLp.single_apply]
  split_ifs with h
  · subst h; simp; ring
  · simp

/-- `rotVec i j 0 = eᵢ`. -/
theorem rotVec_zero (i j : Fin (n + 1)) : rotVec i j 0 = EuclideanSpace.single i 1 := by
  simp [rotVec]

/-- `rotVec i j 1 = eⱼ`. -/
theorem rotVec_one (i j : Fin (n + 1)) : rotVec i j 1 = EuclideanSpace.single j 1 := by
  simp [rotVec, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `rotVec i j` is continuous. -/
theorem continuous_rotVec (i j : Fin (n + 1)) : Continuous (rotVec i j) := by
  unfold rotVec; fun_prop

/-- **Two coordinate reflections are homotopic through reflections**, relative to the north pole
when neither coordinate is the last one. -/
def sphFlipHomotopyRel {i j : Fin (n + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last n)
    (hj : j ≠ Fin.last n) :
    (sphFlip i).HomotopyRel (sphFlip j) {sphereNorthPole n} where
  toFun p := ⟨reflVec (rotVec i j p.1) p.2, by
    rw [mem_sphere_zero_iff_norm, norm_reflVec (norm_rotVec hij _)]
    exact norm_eq_of_mem_sphere p.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold reflVec
    have hu : Continuous fun p : I × Sph n ↦ rotVec i j (p.1 : ℝ) :=
      (continuous_rotVec i j).comp (continuous_subtype_val.comp continuous_fst)
    have hx : Continuous fun p : I × Sph n ↦ ((p.2 : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) :=
      continuous_subtype_val.comp continuous_snd
    exact hx.sub (((continuous_const (y := (2 : ℝ))).mul (hx.inner (𝕜 := ℝ) hu)).smul hu)
  map_zero_left v := by
    apply Subtype.ext
    simp [rotVec_zero, reflVec_single, sphFlip]
  map_one_left v := by
    apply Subtype.ext
    simp [rotVec_one, reflVec_single, sphFlip]
  prop' t v hv := by
    rw [Set.mem_singleton_iff] at hv
    subst hv
    apply Subtype.ext
    have h0 : inner ℝ ((sphereNorthPole n : Sph n) : EuclideanSpace ℝ (Fin (n + 1)))
        (rotVec i j t) = 0 := by
      rw [rotVec, inner_add_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp [coe_sphereNorthPole, hi, hj]
    show reflVec _ _ = ((sphFlip i (sphereNorthPole n) : Sph n) : EuclideanSpace ℝ (Fin (n + 1)))
    rw [sphFlip_northPole hi, reflVec, h0]
    simp

end Rotation


/-- **Two coordinate reflections induce the same map on homotopy groups** (neither coordinate the
last one): they are homotopic relative to the north pole (`TopComb.Freudenthal.sphFlipHomotopyRel`). -/
theorem map_sphFlip_eq {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) (hi : i ≠ Fin.last n)
    (hj : j ≠ Fin.last n) {N : Type*} (a : HomotopyGroup N (Sph n) (sphereNorthPole n)) :
    HomotopyGroup.map (sphFlip i) (sphFlip_northPole hi) a =
      HomotopyGroup.map (sphFlip j) (sphFlip_northPole hj) a := by
  rw [HomotopyGroup.map_eq_of_homotopicRel _ (Set.mem_singleton _)
    ⟨sphFlipHomotopyRel hij hi hj⟩]

/-- A coordinate reflection is an involution. -/
theorem sphFlip_comp_self {n : ℕ} (k : Fin (n + 1)) :
    (sphFlip k).comp (sphFlip k) = ContinuousMap.id (Sph n) := by
  ext v j
  simp only [ContinuousMap.comp_apply, coe_sphFlip_apply, ContinuousMap.id_apply]
  split_ifs <;> simp

/-- The map `Sⁿ → Sⁿ` of a linear isometry equivalence of `ℝⁿ⁺¹`. -/
def sphIso {n : ℕ} (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    C(Sph n, Sph n) :=
  ⟨L.unitSphereIsometryEquiv, L.unitSphereIsometryEquiv.continuous⟩

/-- The value of `sphIso L v`. -/
theorem coe_sphIso_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) (v : Sph n) :
    (sphIso L v : EuclideanSpace ℝ (Fin (n + 1))) = L v :=
  L.coe_unitSphereIsometryEquiv_apply v

/-- `sphIso L ∘ sphIso L⁻¹ = id`. -/
theorem sphIso_comp_symm {n : ℕ}
    (L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    (sphIso L).comp (sphIso L.symm) = ContinuousMap.id (Sph n) := by
  ext v : 2
  simp [coe_sphIso_apply]

end TopComb.Freudenthal
