module

public import TopComb.TransformationGroups.SecondClassificationTheoremClasses
public import TauCeti.AlgebraicTopology.Sphere.CubeQuotient
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction

/-!
# Homotopy classes of maps `S^k → S²` and the antipodal map

The homotopy theory used in Exercise V.8 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), p. 295: the set `[S^k, S²]/±` of homotopy classes of maps
`S^k → S²` modulo composition with the antipodal map is `π_k(S²)` for `k ≥ 3` and `ℤ₊` for
`k = 2`.

* `TopComb.sphereClass`: the map `π_k(X, x) → [S^k, X]` which forgets base points; it is a
  bijection for simply connected `X` (`TopComb.bijective_sphereClass`).
* `TopComb.antipodalMap f`: the map `-f` for `f : S^k → S^m`.
* `TopComb.antipodalMap_homotopic`: every map `f : S^k → S²`, `k ≥ 3`, is homotopic to `-f`. The
  Hopf map `S³ → S²` induces a surjection on `π_k`, and `-h(z) = h(jz)` for `jz = (-z̄₂, z̄₁)`,
  where `cos t · z + sin t · jz` joins `z` to `jz` in `S³`.
* `TopComb.sphereTwoDegree`: the bijection `[S², S²] ≃ ℤ`, with `deg(-f) = -deg f`
  (`TopComb.sphereTwoDegree_antipodalMap`).
-/

@[expose] public section

noncomputable section

open Set Metric Function unitInterval TauCeti Module
open scoped Topology.Homotopy

namespace TopComb

/-! ### Free and based homotopy classes -/

section Free

variable {k : ℕ} [NeZero k] {X : Type*} [TopologicalSpace X]

/-- **The map `π_k(X, x) → [S^k, X]`** which forgets base points. -/
def sphereClass (x : X) :
    HomotopyGroup (Fin k) X x → MapClasses (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) X :=
  Quotient.lift (fun p => Quotient.mk _ (GenLoop.toSphere p)) fun _ _ h =>
    Quotient.sound (GenLoop.homotopic_iff_toSphere.1 h).homotopic

theorem sphereClass_mk (x : X) (p : Ω^ (Fin k) X x) :
    sphereClass x ⟦p⟧ = Quotient.mk _ (GenLoop.toSphere p) :=
  rfl

/-- The cube `S^k → X` read at the base point `f(e_last)`. -/
def sphereCube (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) :
    Ω^ (Fin k) X (f (TauCeti.sphereNorthPole k)) :=
  ⟨f.comp (cubeToSphere k), fun z hz => by
    rw [ContinuousMap.comp_apply, cubeToSphere_eq_sphereNorthPole_iff.2 hz]⟩

theorem toSphere_sphereCube (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, X)) :
    GenLoop.toSphere (sphereCube f) = f := by
  ext y
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective k y
  rw [GenLoop.toSphere_cubeToSphere]
  rfl

theorem sphereClass_surjective [PathConnectedSpace X] (x : X) :
    Surjective (sphereClass (k := k) x) := by
  intro c
  induction c using Quotient.inductionOn with
  | h f =>
  let γ := PathConnectedSpace.somePath (f (TauCeti.sphereNorthPole k)) x
  refine ⟨⟦TauCeti.GenLoop.transport γ (sphereCube f)⟧, ?_⟩
  rw [sphereClass_mk]
  have h := (TauCeti.GenLoop.collarHomotopyAlong γ (sphereCube f)).homotopic_toSphere
  rw [toSphere_sphereCube] at h
  exact Quotient.sound h.symm

/-- **Free and based homotopy classes agree** for maps `S^k → X`, `k ≥ 1`, into a simply connected
space `X`: `π_k(X, x) → [S^k, X]` is a bijection. -/
theorem bijective_sphereClass [SimplyConnectedSpace X] (x : X) :
    Bijective (sphereClass (k := k) x) := by
  refine ⟨fun a b hab => ?_, sphereClass_surjective x⟩
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  obtain ⟨H⟩ : (GenLoop.toSphere p).Homotopic (GenLoop.toSphere q) := Quotient.exact hab
  let γ : Path x x :=
    { toFun := fun t => H (t, TauCeti.sphereNorthPole k)
      continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by simp
      target' := by simp }
  have hA : TauCeti.GenLoop.HomotopyAlong γ p q :=
    { toFun := fun z => H (z.1, cubeToSphere k z.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk
        ((cubeToSphere k).continuous.comp continuous_snd))
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp
      map_boundary := fun t z hz => by
        change H (t, cubeToSphere k z) = H (t, TauCeti.sphereNorthPole k)
        rw [cubeToSphere_eq_sphereNorthPole_iff.2 hz] }
  obtain ⟨g, hg⟩ := (homotopyGroup_mem_orbit_iff_exists_homotopyAlong rfl rfl).2 ⟨γ, ⟨hA⟩⟩
  exact (fundamentalGroup_smul_eq_self g _).symm.trans hg

end Free

/-! ### The antipodal map -/

section Antipodal

variable {B : Type*} [TopologicalSpace B] {m : ℕ}

/-- **The map `-f`** for `f : B → S^m`. -/
def antipodalMap (f : C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨fun b => -f b, continuous_neg.comp f.continuous⟩

theorem antipodalMap_apply (f : C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (b : B) :
    antipodalMap f b = -f b :=
  rfl

theorem antipodalMap_antipodalMap (f : C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) :
    antipodalMap (antipodalMap f) = f :=
  ContinuousMap.ext fun b => neg_neg (f b)

theorem Homotopic.antipodalMap {f g : C(B, sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)}
    (h : f.Homotopic g) : (antipodalMap f).Homotopic (antipodalMap g) :=
  (ContinuousMap.Homotopic.refl ⟨fun y => -y, continuous_neg⟩).comp h

end Antipodal

/-! ### The Hopf map `S³ → S²` -/

section Hopf

theorem normSq_add_normSq_of_mem_sphere
    (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Complex.normSq (z.1 0) + Complex.normSq (z.1 1) = 1 := by
  have h := norm_eq_of_mem_sphere z
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- The point `(2 z₀ z̄₁, |z₀|² - |z₁|²)` of `ℂ × ℝ = ℝ³`. -/
def hopfVector (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * ((z 0).re * (z 1).re + (z 0).im * (z 1).im),
    2 * ((z 0).im * (z 1).re - (z 0).re * (z 1).im),
    Complex.normSq (z 0) - Complex.normSq (z 1)]

theorem norm_hopfVector (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    ‖hopfVector z.1‖ = 1 := by
  have h := normSq_add_normSq_of_mem_sphere z
  rw [Complex.normSq_apply, Complex.normSq_apply] at h
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [hopfVector, Real.norm_eq_abs, sq_abs, Complex.normSq_apply, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((z.1 0).re * (z.1 0).re + (z.1 0).im * (z.1 0).im +
    ((z.1 1).re * (z.1 1).re + (z.1 1).im * (z.1 1).im) + 1) * h

theorem continuous_hopfVector : Continuous hopfVector := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h0 : Continuous fun z : EuclideanSpace ℂ (Fin 2) => z 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun z : EuclideanSpace ℂ (Fin 2) => z 1 := PiLp.continuous_apply 2 _ 1
  have h0r := Complex.continuous_re.comp h0
  have h0i := Complex.continuous_im.comp h0
  have h1r := Complex.continuous_re.comp h1
  have h1i := Complex.continuous_im.comp h1
  fin_cases i
  · exact continuous_const.mul ((h0r.mul h1r).add (h0i.mul h1i))
  · exact continuous_const.mul ((h0i.mul h1r).sub (h0r.mul h1i))
  · exact (Complex.continuous_normSq.comp h0).sub (Complex.continuous_normSq.comp h1)

/-- **The Hopf map `S³ → S²`**, `z ↦ (2 z₀ z̄₁, |z₀|² - |z₁|²)`. -/
def hopfSphereMap : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨fun z => ⟨hopfVector z.1, mem_sphere_zero_iff_norm.2 (norm_hopfVector z)⟩,
    (continuous_hopfVector.comp continuous_subtype_val).subtype_mk _⟩

/-- `jz = (-z̄₁, z̄₀)`. -/
def hopfJ (z : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[-(starRingEnd ℂ) (z 1), (starRingEnd ℂ) (z 0)]

theorem hopfVector_smul (c : ℂ) (z : EuclideanSpace ℂ (Fin 2)) :
    hopfVector (c • z) = Complex.normSq c • hopfVector z := by
  ext i
  fin_cases i <;> simp [hopfVector, Complex.normSq_apply] <;> ring

theorem hopfVector_hopfJ (z : EuclideanSpace ℂ (Fin 2)) :
    hopfVector (hopfJ z) = -hopfVector z := by
  ext i
  fin_cases i <;> simp [hopfVector, hopfJ, Complex.normSq_apply] <;> ring

/-- The point `cos(πt/2) z + sin(πt/2) jz` of `S³`. -/
def hopfPath : C(I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun q := ⟨((Real.cos (Real.pi / 2 * q.1) : ℝ) : ℂ) • q.2.1 +
      ((Real.sin (Real.pi / 2 * q.1) : ℝ) : ℂ) • hopfJ q.2.1, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    have h := normSq_add_normSq_of_mem_sphere q.2
    have hc := Real.sin_sq_add_cos_sq (Real.pi / 2 * q.1)
    set c := Real.cos (Real.pi / 2 * q.1)
    set s := Real.sin (Real.pi / 2 * q.1)
    rw [Complex.normSq_apply, Complex.normSq_apply] at h
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [hopfJ, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    linear_combination (c ^ 2 + s ^ 2) * h + hc⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.add ?_ ?_) _
    · exact (by fun_prop : Continuous fun q : I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ((Real.cos (Real.pi / 2 * q.1) : ℝ) : ℂ)).smul (by fun_prop)
    · refine (by fun_prop : Continuous fun q : I × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        ((Real.sin (Real.pi / 2 * q.1) : ℝ) : ℂ)).smul ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ 1).comp
          (by fun_prop))).neg
      · exact Complex.continuous_conj.comp ((PiLp.continuous_apply 2 _ 0).comp (by fun_prop))

theorem hopfPath_zero (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : hopfPath (0, z) = z := by
  apply Subtype.ext
  simp [hopfPath]

theorem hopfSphereMap_hopfPath_one (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfSphereMap (hopfPath (1, z)) = -hopfSphereMap z := by
  apply Subtype.ext
  change hopfVector _ = -hopfVector z.1
  rw [← hopfVector_hopfJ]
  simp [hopfPath]

/-- The Hopf map as a map `CP¹ → S²`. -/
def hopfProjectiveMap :
    ComplexProjectiveSpace 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ComplexProjectiveSpace.lift 1 hopfSphereMap fun c z => by
    apply Subtype.ext
    change hopfVector ((c : ℂ) • z.1) = hopfVector z.1
    rw [hopfVector_smul, Complex.normSq_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul]

theorem hopfProjectiveMap_mk (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    hopfProjectiveMap (ComplexProjectiveSpace.mk 1 z) = hopfSphereMap z :=
  ComplexProjectiveSpace.lift_mk 1 _ _ z

theorem continuous_hopfProjectiveMap : Continuous hopfProjectiveMap := by
  rw [(ComplexProjectiveSpace.isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff]
  exact hopfSphereMap.continuous.congr fun z => (hopfProjectiveMap_mk z).symm

theorem hopfVector_apply (z : EuclideanSpace ℂ (Fin 2)) :
    hopfVector z 0 = 2 * ((z 0).re * (z 1).re + (z 0).im * (z 1).im) ∧
      hopfVector z 1 = 2 * ((z 0).im * (z 1).re - (z 0).re * (z 1).im) ∧
        hopfVector z 2 = Complex.normSq (z 0) - Complex.normSq (z 1) :=
  ⟨rfl, rfl, rfl⟩

theorem injective_hopfProjectiveMap : Injective hopfProjectiveMap := by
  intro x y hxy
  induction x using ComplexProjectiveSpace.inductionOn with
  | h z =>
  induction y using ComplexProjectiveSpace.inductionOn with
  | h w =>
  rw [hopfProjectiveMap_mk, hopfProjectiveMap_mk] at hxy
  have hv : hopfVector z.1 = hopfVector w.1 := congrArg Subtype.val hxy
  obtain ⟨hz0, hz1, hz2⟩ := hopfVector_apply z.1
  obtain ⟨hw0, hw1, hw2⟩ := hopfVector_apply w.1
  rw [hv, hw0] at hz0
  rw [hv, hw1] at hz1
  rw [hv, hw2] at hz2
  have h1 := normSq_add_normSq_of_mem_sphere z
  have h2 := normSq_add_normSq_of_mem_sphere w
  have hn0 : Complex.normSq (z.1 0) = Complex.normSq (w.1 0) := by linarith
  have hn1 : Complex.normSq (z.1 1) = Complex.normSq (w.1 1) := by linarith
  have hp : z.1 0 * (starRingEnd ℂ) (z.1 1) = w.1 0 * (starRingEnd ℂ) (w.1 1) := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linarith
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linarith
  rw [ComplexProjectiveSpace.mk_eq_mk_iff]
  by_cases hw : w.1 0 = 0
  · have hz : z.1 0 = 0 := by
      rwa [hw, map_zero, Complex.normSq_eq_zero] at hn0
    rw [hw, map_zero, zero_add] at h2
    have hw1' : w.1 1 ≠ 0 := fun h => by simp [h] at h2
    refine ⟨⟨z.1 1 / w.1 1, ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, map_div₀, hn1, h2]
      norm_num
    · fin_cases i
      · change z.1 1 / w.1 1 * w.1 0 = z.1 0
        rw [hw, hz, mul_zero]
      · exact div_mul_cancel₀ _ hw1'
  · have hz : z.1 0 ≠ 0 := fun h => hw (by
      rw [h, map_zero] at hn0
      exact Complex.normSq_eq_zero.1 hn0.symm)
    have hc : Complex.normSq (z.1 0 / w.1 0) = 1 := by
      rw [map_div₀, hn0, div_self (by simpa using hw)]
    refine ⟨⟨z.1 0 / w.1 0, ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        ← Complex.normSq_eq_norm_sq, hc, one_pow]
    · fin_cases i
      · exact div_mul_cancel₀ _ hw
      · change z.1 0 / w.1 0 * w.1 1 = z.1 1
        have hcc : z.1 0 / w.1 0 * (starRingEnd ℂ) (z.1 0 / w.1 0) = 1 := by
          rw [Complex.mul_conj, hc, Complex.ofReal_one]
        have hp' : z.1 0 / w.1 0 * (starRingEnd ℂ) (z.1 1) = (starRingEnd ℂ) (w.1 1) := by
          rw [div_mul_eq_mul_div, hp, mul_div_cancel_left₀ _ hw]
        have := congrArg (starRingEnd ℂ) hp'
        rw [map_mul, Complex.conj_conj, Complex.conj_conj] at this
        rw [← this, ← mul_assoc, hcc, one_mul]

theorem surjective_hopfSphereMap : Surjective hopfSphereMap := by
  intro y
  have hy := norm_eq_of_mem_sphere y
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hy
  simp only [Real.norm_eq_abs, sq_abs] at hy
  by_cases ht : y.1 2 = -1
  · have h0 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    have h1 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    refine ⟨⟨!₂[0, 1], ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
      simp
    · fin_cases i <;> simp [hopfSphereMap, hopfVector, h0, h1, ht]
  · have hpos : 0 < (1 + y.1 2) / 2 := by
      have : 0 ≤ 1 + y.1 2 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
      rcases this.lt_or_eq with h | h
      · linarith
      · exact absurd (by linarith) ht
    set r := Real.sqrt ((1 + y.1 2) / 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hpos
    have hr2 : r ^ 2 = (1 + y.1 2) / 2 := Real.sq_sqrt hpos.le
    have hn1 : ((y.1 0) ^ 2 + (y.1 1) ^ 2) / (4 * r ^ 2) = (1 - y.1 2) / 2 := by
      rw [div_eq_iff (by positivity), hr2]
      linear_combination hy
    have hn1' : y.1 0 / (2 * r) * (y.1 0 / (2 * r)) + y.1 1 / (2 * r) * (y.1 1 / (2 * r)) =
        (1 - y.1 2) / 2 := by
      rw [← hn1]
      field_simp
      ring
    refine ⟨⟨!₂[(r : ℂ), ⟨y.1 0 / (2 * r), -(y.1 1 / (2 * r))⟩], ?_⟩,
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_re, Complex.ofReal_im, neg_mul_neg]
      linear_combination hr2 + hn1'
    · fin_cases i
      · change 2 * (r * (y.1 0 / (2 * r)) + 0 * -(y.1 1 / (2 * r))) = y.1 0
        field_simp
        ring
      · change 2 * (0 * (y.1 0 / (2 * r)) - r * -(y.1 1 / (2 * r))) = y.1 1
        field_simp
        ring
      · change Complex.normSq (r : ℂ) - Complex.normSq ⟨y.1 0 / (2 * r), -(y.1 1 / (2 * r))⟩ =
          y.1 2
        rw [Complex.normSq_ofReal, Complex.normSq_mk]
        linear_combination hr2 - hn1'

/-- **`CP¹ ≅ S²`** through the Hopf map. -/
def hopfProjectiveHomeomorph :
    ComplexProjectiveSpace 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective hopfProjectiveMap ⟨injective_hopfProjectiveMap, fun y => by
      obtain ⟨z, hz⟩ := surjective_hopfSphereMap y
      exact ⟨ComplexProjectiveSpace.mk 1 z, (hopfProjectiveMap_mk z).trans hz⟩⟩)
    continuous_hopfProjectiveMap

/-- **The Hopf map induces a surjection `π_k(S³) → π_k(S²)`** for `k ≥ 3`. -/
theorem surjective_homotopyGroupMap_hopfSphereMap {k : ℕ} (hk : 3 ≤ k)
    (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Surjective (HomotopyGroup.map (N := Fin k) (x := z) hopfSphereMap rfl) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h1 := (HomotopyGroup.bijective_map_iff_of_equiv _ rfl (finSuccEquiv (m + 2)).symm).1
    (ComplexProjectiveSpace.bijective_homotopyGroupMap_mk (N := Fin (m + 2)) z)
  have h2 := (HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + 3)) hopfProjectiveHomeomorph
    (hopfProjectiveMap_mk z)).surjective
  intro b
  obtain ⟨a, rfl⟩ := h2 b
  obtain ⟨a, rfl⟩ := h1.2 a
  refine ⟨a, ?_⟩
  refine .trans ?_ (HomotopyGroup.map_comp_apply (⟨hopfProjectiveMap,
    continuous_hopfProjectiveMap⟩ : C(_, _)) (hopfProjectiveMap_mk z) _ rfl a).symm
  exact (HomotopyGroup.map_congr (ContinuousMap.ext hopfProjectiveMap_mk) _ _ a).symm

/-- `S^m` is simply connected for `m ≥ 2`. -/
theorem simplyConnectedSpace_euclideanSphere {m : ℕ} (hm : 2 ≤ m) :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  simplyConnectedSpace_sphere (by
    rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hm) 0 zero_le_one

/-- **Every map `f : S^k → S²`, `k ≥ 3`, is homotopic to `-f`.** It is homotopic to `h ∘ g` for the
Hopf map `h : S³ → S²`, and `-h(z) = h(jz)` with `jz` joined to `z` in `S³` by
`cos t · z + sin t · jz`. -/
theorem antipodalMap_homotopic {k : ℕ} (hk : 3 ≤ k)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : (antipodalMap f).Homotopic f := by
  have : NeZero k := ⟨by omega⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_euclideanSphere le_rfl
  obtain ⟨z⟩ : Nonempty (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨a, ha⟩ := sphereClass_surjective (k := k) (hopfSphereMap z) (Quotient.mk _ f)
  obtain ⟨b, rfl⟩ := surjective_homotopyGroupMap_hopfSphereMap hk z a
  induction b using Quotient.inductionOn with
  | h p =>
  have hf : (hopfSphereMap.comp (GenLoop.toSphere p)).Homotopic f := by
    rw [HomotopyGroup.map_mk, sphereClass_mk, GenLoop.toSphere_map] at ha
    exact Quotient.exact ha
  refine (Homotopic.antipodalMap hf.symm).trans (.trans ?_ hf)
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun q => hopfSphereMap (hopfPath (q.1, GenLoop.toSphere p q.2))
    continuous_toFun := hopfSphereMap.continuous.comp (hopfPath.continuous.comp
      (continuous_fst.prodMk ((GenLoop.toSphere p).continuous.comp continuous_snd)))
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩
  · rw [hopfPath_zero]
    rfl
  · rw [hopfSphereMap_hopfPath_one]
    rfl

end Hopf

/-! ### The degree of maps `S² → S²` -/

section Degree

/-- The reflection of `S²` in the plane `y₀ = 0`. -/
def sphereTwoReflection : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ⟨(ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection.toLinearIsometry
      |>.unitSphereMap, LinearIsometry.continuous_unitSphereMap _⟩

theorem coe_sphereTwoReflection_apply (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereTwoReflection y : EuclideanSpace ℝ (Fin 3)) =
      y.1 - (2 * y.1 0) • EuclideanSpace.single 0 1 := by
  refine (LinearIsometry.coe_unitSphereMap_apply _ y).trans ?_
  change (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection y.1 = _
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [mul_smul, two_smul]

theorem sphereTwoReflection_comp_self :
    sphereTwoReflection.comp sphereTwoReflection = ContinuousMap.id _ := by
  ext y i
  rw [ContinuousMap.comp_apply, coe_sphereTwoReflection_apply, coe_sphereTwoReflection_apply]
  fin_cases i <;> simp
  ring

theorem sphereTwoReflection_northPole :
    sphereTwoReflection (TauCeti.sphereNorthPole 2) = TauCeti.sphereNorthPole 2 := by
  apply Subtype.ext
  rw [coe_sphereTwoReflection_apply]
  simp

/-- The reflection of `S²` in the plane `y₀ = 0` is not homotopic to the identity: it acts by `-1`
on `H₂(S²; ℤ) ≅ ℤ`. -/
theorem not_homotopic_sphereTwoReflection_id :
    ¬ sphereTwoReflection.Homotopic (ContinuousMap.id _) := by
  rintro ⟨H⟩
  let R := ModuleCat.of ℤ ℤ
  have h1 := reducedSingularHomologyFunctor_map_reflection_unitSphereMap R (n := 2)
    (E := EuclideanSpace ℝ (Fin 3)) (by simp) (v := EuclideanSpace.single 0 1) (by simp)
  have H' : TopCat.Homotopy (TopCat.ofHom sphereTwoReflection) (TopCat.ofHom (.id _)) := H
  have h2 := reducedSingularHomologyFunctor_map_eq_of_homotopy R H' 2
  have h3 : (reducedSingularHomologyFunctor R 2).map (TopCat.ofHom (.id
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) = CategoryTheory.CategoryStruct.id _ :=
    CategoryTheory.Functor.map_id _ _
  have h4 : -CategoryTheory.CategoryStruct.id ((reducedSingularHomologyFunctor R 2).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) =
      CategoryTheory.CategoryStruct.id _ := h1.symm.trans (h2.trans h3)
  let e := reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin 3) ℝ)
  have h5 : e.hom.hom (e.inv.hom (1 : ℤ)) = (1 : ℤ) := by simp
  have h6 := congrArg (fun φ => e.hom.hom (φ.hom (e.inv.hom (1 : ℤ)))) h4
  change e.hom.hom (-(e.inv.hom (1 : ℤ))) = e.hom.hom (e.inv.hom (1 : ℤ)) at h6
  rw [map_neg, h5] at h6
  exact absurd (h6 : (-1 : ℤ) = 1) (by decide)

/-- The reflection in the plane `y₀ = 0` is homotopic to the antipodal map: rotate the plane of
`y₁` and `y₂` by `πt`. -/
theorem sphereTwoReflection_homotopic_neg :
    sphereTwoReflection.Homotopic (antipodalMap (ContinuousMap.id _)) := by
  refine ⟨{
    toFun := fun q => ⟨!₂[-q.2.1 0,
        Real.cos (Real.pi * q.1) * q.2.1 1 - Real.sin (Real.pi * q.1) * q.2.1 2,
        Real.sin (Real.pi * q.1) * q.2.1 1 + Real.cos (Real.pi * q.1) * q.2.1 2], ?_⟩
    continuous_toFun := ?_
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩
  · have hy := norm_eq_of_mem_sphere q.2
    have hc := Real.sin_sq_add_cos_sq (Real.pi * q.1)
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hy
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hy ⊢
    linear_combination hy + ((q.2.1 1) ^ 2 + (q.2.1 2) ^ 2) * hc
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    have h : ∀ i, Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => q.2.1 i :=
      fun i => (PiLp.continuous_apply 2 _ i).comp (by fun_prop)
    have hc : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Real.cos (Real.pi * q.1) := by fun_prop
    have hs : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      Real.sin (Real.pi * q.1) := by fun_prop
    fin_cases i
    · exact (h 0).neg
    · exact (hc.mul (h 1)).sub (hs.mul (h 2))
    · exact (hs.mul (h 1)).add (hc.mul (h 2))
  · ext i
    rw [coe_sphereTwoReflection_apply]
    fin_cases i <;> simp
    ring
  · ext i
    fin_cases i <;> simp [antipodalMap_apply]

/-- **The bijection `[S², S²] ≃ ℤ`**, through `π₂(S²) ≅ ℤ`. -/
def sphereTwoDegree :
    MapClasses (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ ℤ :=
  have := simplyConnectedSpace_euclideanSphere (m := 2) le_rfl
  (Equiv.ofBijective _ (bijective_sphereClass (k := 2) (TauCeti.sphereNorthPole 2))).symm.trans
    (Additive.ofMul.trans (homotopyGroupSphereAddEquiv (n := 0) (EuclideanSpace.basisFun _ ℝ)
      (TauCeti.sphereNorthPole 2)).toEquiv)

theorem sphereTwoDegree_sphereClass (a : HomotopyGroup (Fin 2)
    (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (TauCeti.sphereNorthPole 2)) :
    sphereTwoDegree (sphereClass _ a) = homotopyGroupSphereAddEquiv (n := 0)
      (EuclideanSpace.basisFun _ ℝ) (TauCeti.sphereNorthPole 2) (Additive.ofMul a) := by
  have := simplyConnectedSpace_euclideanSphere (m := 2) le_rfl
  change homotopyGroupSphereAddEquiv (n := 0) _ _ (Additive.ofMul ((Equiv.ofBijective _
    (bijective_sphereClass (k := 2) (TauCeti.sphereNorthPole 2))).symm (sphereClass _ a))) = _
  congr 2
  exact Equiv.ofBijective_symm_apply_apply _ _ a

/-- **`deg(-f) = -deg f`** for `f : S² → S²`. -/
theorem sphereTwoDegree_antipodalMap (f : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    sphereTwoDegree (Quotient.mk _ (antipodalMap f)) = -sphereTwoDegree (Quotient.mk _ f) := by
  have hN := sphereTwoReflection_northPole
  let E := homotopyGroupSphereAddEquiv (n := 0) (EuclideanSpace.basisFun (Fin 3) ℝ)
    (TauCeti.sphereNorthPole 2)
  let ρ : ℤ →+ ℤ := (E.toAddMonoidHom.comp
    (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin 2) sphereTwoReflection hN))).comp
      E.symm.toAddMonoidHom
  have hρ : ∀ a, ρ (E (Additive.ofMul a)) =
      E (Additive.ofMul (HomotopyGroup.map sphereTwoReflection hN a)) := fun a => by
    change E (Additive.ofMul (HomotopyGroup.map sphereTwoReflection hN
      (E.symm (E (Additive.ofMul a))).toMul)) = _
    rw [E.symm_apply_apply]
    rfl
  have hcl : ∀ a : HomotopyGroup (Fin 2) _ (TauCeti.sphereNorthPole 2), ∀ g,
      sphereClass _ a = Quotient.mk _ g → sphereClass _ (HomotopyGroup.map sphereTwoReflection
        hN a) = Quotient.mk _ (sphereTwoReflection.comp g) := fun a g hg => by
    induction a using Quotient.inductionOn with
    | h p =>
    rw [HomotopyGroup.map_mk, sphereClass_mk, GenLoop.toSphere_map]
    exact Quotient.sound ((ContinuousMap.Homotopic.refl _).comp (Quotient.exact hg))
  have := simplyConnectedSpace_euclideanSphere (m := 2) le_rfl
  have hbij := bijective_sphereClass (k := 2) (TauCeti.sphereNorthPole 2)
  have hρρ : ∀ n, ρ (ρ n) = n := fun n => by
    obtain ⟨a, rfl⟩ := E.surjective n
    obtain ⟨a, rfl⟩ := Additive.ofMul.surjective a
    rw [hρ, hρ, HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ sphereTwoReflection_comp_self]
  have hmul : ∀ n, ρ n = n * ρ 1 := fun n => by
    conv_lhs => rw [show n = n • (1 : ℤ) by simp, map_zsmul, smul_eq_mul]
  have hne : ρ 1 ≠ 1 := fun h => by
    obtain ⟨a, ha⟩ := hbij.2 (Quotient.mk _ (ContinuousMap.id _))
    have h1 : HomotopyGroup.map sphereTwoReflection hN a = a := by
      have := hρ a
      rw [hmul, h, mul_one] at this
      exact Additive.ofMul.injective (E.injective this.symm)
    have h2 := hcl a _ ha
    rw [h1, ha] at h2
    exact not_homotopic_sphereTwoReflection_id (Quotient.exact h2.symm)
  have hneg : ρ 1 = -1 := by
    have h1 := hρρ 1
    rw [hmul] at h1
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h hne
    · exact h
  obtain ⟨a, ha⟩ := hbij.2 (Quotient.mk _ f)
  have h1 : (Quotient.mk _ (antipodalMap f) : MapClasses _ _) =
      Quotient.mk _ (sphereTwoReflection.comp f) :=
    Quotient.sound ((sphereTwoReflection_homotopic_neg.comp (.refl f)).symm)
  rw [h1, ← hcl a f ha, ← ha, sphereTwoDegree_sphereClass, sphereTwoDegree_sphereClass]
  change E _ = -E _
  rw [← hρ, hmul, hneg, mul_neg_one]

end Degree

end TopComb
