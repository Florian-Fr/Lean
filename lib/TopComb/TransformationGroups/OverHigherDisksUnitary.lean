module

public import TopComb.TransformationGroups.OverHigherDisksSpheres
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# `π₃(SU(2)) ≅ ℤ` and maps `(D³, S²) → (SU(2), 1)`

Used for Exercise V.9 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic
Press, 1972), p. 295.

* `TopComb.homotopyGroup_mk_mul`: in a topological group the product of `π_n(G, 1)` is induced by
  the pointwise product.
* `TopComb.sphereSU`: the homeomorphism `S³ ≅ SU(2)`, `(x, t) ↦ t + i x·σ`, with
  `x·σ = x₁σ₁ + x₂σ₂ + x₃σ₃` the hermitian matrix of `x ∈ ℝ³` (`TopComb.pauli`).
* `TopComb.exists_homotopic_sphereSU_zpow`: every map `S³ → SU(2)` is homotopic to a power of
  this homeomorphism.
* `TopComb.exists_homotopy_ballSU_zpow`: every map `u : D³ → SU(2)` with `u = 1` on `S²` is
  homotopic, with `S²` mapped to `1`, to a power of the map `x ↦ -exp(iπ x·σ)`.
-/

@[expose] public section

noncomputable section

open Set Metric Function Matrix Module Topology unitInterval TauCeti
open scoped Topology.Homotopy

namespace TopComb

/-! ### Pointwise products -/

section Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ}

/-- The class in `π_n(G, 1)` of a cube `(I^n, ∂I^n) → (G, 1)`. -/
def cubeClass (p : Ω^ (Fin n) G 1) : HomotopyGroup (Fin n) G 1 :=
  ⟦p⟧

/-- The pointwise product of two cubes `(I^n, ∂I^n) → (G, 1)`. -/
def genLoopMul (p q : Ω^ (Fin n) G 1) : Ω^ (Fin n) G 1 :=
  ⟨p.1 * q.1, fun t ht => by
    rw [ContinuousMap.mul_apply, p.2 t ht, q.2 t ht, one_mul]⟩

theorem genLoopMul_apply (p q : Ω^ (Fin n) G 1) (t : Fin n → I) :
    genLoopMul p q t = p t * q t :=
  rfl

/-- **In a topological group the product of `π_n(G, 1)` is the pointwise product** (`n ≥ 1`). -/
theorem homotopyGroup_mk_mul [Nonempty (Fin n)] (p q : Ω^ (Fin n) G 1) :
    cubeClass p * cubeClass q = cubeClass (genLoopMul p q) := by
  let μ : C(G × G, G) := ⟨fun p => p.1 * p.2, continuous_mul⟩
  have hμ : μ (1, 1) = 1 := one_mul 1
  have h : ∀ p q : Ω^ (Fin n) G 1,
      HomotopyGroup.map μ hμ (HomotopyGroup.prod (cubeClass p) (cubeClass q)) =
        cubeClass (genLoopMul p q) := fun p q => by
    rw [cubeClass, cubeClass, HomotopyGroup.prod_mk, HomotopyGroup.map_mk]
    refine congrArg _ (GenLoop.ext _ _ fun t => ?_)
    rw [GenLoop.map_apply, GenLoop.prod_apply]
    rfl
  have h₁ : ∀ p : Ω^ (Fin n) G 1, genLoopMul p GenLoop.const = p := fun p =>
    GenLoop.ext _ _ fun t => mul_one (p t)
  have h₂ : ∀ p : Ω^ (Fin n) G 1, genLoopMul GenLoop.const p = p := fun p =>
    GenLoop.ext _ _ fun t => one_mul (p t)
  have h1 : (1 : HomotopyGroup (Fin n) G 1) = cubeClass GenLoop.const := HomotopyGroup.one_def
  rw [← h p q, ← mul_one (cubeClass p), ← one_mul (cubeClass q),
    HomotopyGroup.prod_mul, HomotopyGroup.map_mul,
    mul_one, one_mul, h1, h, h, h₁, h₂]

/-- The pointwise integer powers of a cube `(I^n, ∂I^n) → (G, 1)`. -/
def genLoopZpow (p : Ω^ (Fin n) G 1) (d : ℤ) : Ω^ (Fin n) G 1 :=
  ⟨⟨fun t => p t ^ d, (continuous_zpow d).comp p.1.continuous⟩, fun t ht => by
    change p t ^ d = 1
    rw [show p t = 1 from p.2 t ht, _root_.one_zpow]⟩

/-- **Powers in `π_n(G, 1)` are pointwise powers.** -/
theorem homotopyGroup_mk_zpow [Nonempty (Fin n)] (p : Ω^ (Fin n) G 1) (d : ℤ) :
    cubeClass p ^ d = cubeClass (genLoopZpow p d) := by
  have hadd : ∀ a b : ℤ, cubeClass (genLoopZpow p a) * cubeClass (genLoopZpow p b) =
      cubeClass (genLoopZpow p (a + b)) := fun a b => by
    rw [homotopyGroup_mk_mul]
    exact congrArg _ (GenLoop.ext _ _ fun t => (zpow_add (p t) a b).symm)
  let φ : Multiplicative ℤ →* HomotopyGroup (Fin n) G 1 :=
    MonoidHom.mk' (fun a => cubeClass (genLoopZpow p a.toAdd)) fun a b => (hadd _ _).symm
  have h1 : φ (Multiplicative.ofAdd 1) = cubeClass p :=
    congrArg _ (GenLoop.ext _ _ fun t => zpow_one (p t))
  have h2 := map_zpow φ (Multiplicative.ofAdd 1) d
  rw [h1] at h2
  rw [← h2, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  rfl

end Pointwise

/-! ### `S³ ≅ SU(2)` -/

section SU

/-- **The hermitian matrix `x·σ = x₁σ₁ + x₂σ₂ + x₃σ₃`** of `x ∈ ℝ³`. -/
def pauli (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x 2 : ℂ), x 0 - x 1 * Complex.I; x 0 + x 1 * Complex.I, -(x 2 : ℂ)]

theorem continuous_pauli : Continuous pauli := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> fun_prop

theorem conjTranspose_pauli (x : EuclideanSpace ℝ (Fin 3)) : (pauli x)ᴴ = pauli x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, sub_eq_add_neg]

theorem norm_sq_fin_three (x : EuclideanSpace ℝ (Fin 3)) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- `(x·σ)² = |x|²`. -/
theorem pauli_mul_self (x : EuclideanSpace ℝ (Fin 3)) :
    pauli x * pauli x = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [← norm_sq_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq]

theorem pauli_smul (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    pauli (t • x) = (t : ℂ) • pauli x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring

/-- **`t + i x·σ`** for `t ∈ ℝ`, `x ∈ ℝ³`. -/
def spinMatrix (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (t : ℂ) • 1 + Complex.I • pauli x

theorem spinMatrix_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : spinMatrix t x =
    !![(t : ℂ) + x 2 * Complex.I, x 1 + x 0 * Complex.I;
      -(x 1 : ℂ) + x 0 * Complex.I, t - x 2 * Complex.I] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinMatrix, pauli] <;> ring_nf <;>
    simp [Complex.I_sq]
  ring

theorem continuous_spinMatrix {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → EuclideanSpace ℝ (Fin 3)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => spinMatrix (f x) (g x) :=
  ((Complex.continuous_ofReal.comp hf).smul continuous_const).add
    ((continuous_pauli.comp hg).const_smul Complex.I)

theorem spinMatrix_mem {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : t ^ 2 + ‖x‖ ^ 2 = 1) :
    spinMatrix t x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  rw [← norm_sq_fin_three] at h
  have h' : (t : ℂ) ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) = 1 := by exact_mod_cast h
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff, spinMatrix_eq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose] <;> ring_nf <;>
      simp [Complex.I_sq] <;> linear_combination h'
  · rw [Matrix.det_fin_two_of]
    linear_combination h' - (x 0 ^ 2 + x 2 ^ 2) * Complex.I_sq

/-- The matrices of `SU(2)` are `((a, b), (-b̄, ā))`. -/
theorem specialUnitaryGroup_entries (U : specialUnitaryGroup (Fin 2) ℂ) :
    U.1 1 0 = -star (U.1 0 1) ∧ U.1 1 1 = star (U.1 0 0) := by
  have hU := mem_specialUnitaryGroup_iff.1 U.2
  have h1 : star U.1 = U.1.adjugate := by
    have h2 := mem_unitaryGroup_iff'.1 hU.1
    have h3 := Matrix.mul_adjugate U.1
    rw [hU.2, one_smul] at h3
    calc star U.1 = star U.1 * (U.1 * U.1.adjugate) := by rw [h3, Matrix.mul_one]
      _ = U.1.adjugate := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have h01 := congrFun (congrFun h1 1) 0
  have h00 := congrFun (congrFun h1 0) 0
  rw [Matrix.adjugate_fin_two] at h01 h00
  simp only [star_eq_conjTranspose, conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] at h01 h00
  exact ⟨by rw [h01, neg_neg], h00.symm⟩

/-- Every element of `SU(2)` is `t + i x·σ` with `t² + |x|² = 1`. -/
theorem exists_spinMatrix_eq (U : specialUnitaryGroup (Fin 2) ℂ) :
    ∃ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), t ^ 2 + ‖x‖ ^ 2 = 1 ∧ U.1 = spinMatrix t x := by
  obtain ⟨h10, h11⟩ := specialUnitaryGroup_entries U
  let x : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![(U.1 0 1).im, (U.1 0 1).re, (U.1 0 0).im]
  have hx : U.1 = spinMatrix (U.1 0 0).re x := by
    rw [spinMatrix_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · exact (Complex.re_add_im _).symm
    · exact (Complex.re_add_im _).symm
    · refine h10.trans ?_
      apply Complex.ext <;> simp [x]
    · refine h11.trans ?_
      apply Complex.ext <;> simp [x]
  refine ⟨_, x, ?_, hx⟩
  have hd := (mem_specialUnitaryGroup_iff.1 U.2).2
  rw [hx, spinMatrix_eq, Matrix.det_fin_two_of] at hd
  rw [← norm_sq_fin_three]
  have : (((U.1 0 0).re ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination hd + (x 0 ^ 2 + x 2 ^ 2 : ℂ) * Complex.I_sq
  exact_mod_cast this

theorem spinMatrix_injective {t t' : ℝ} {x x' : EuclideanSpace ℝ (Fin 3)}
    (h : spinMatrix t x = spinMatrix t' x') : t = t' ∧ x = x' := by
  rw [spinMatrix_eq, spinMatrix_eq] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val',
    Matrix.cons_val_fin_one] at h00 h01
  have h1 := congrArg Complex.re h00
  have h2 := congrArg Complex.im h00
  have h3 := congrArg Complex.re h01
  have h4 := congrArg Complex.im h01
  simp at h1 h2 h3 h4
  refine ⟨h1, PiLp.ext fun i => ?_⟩
  fin_cases i
  · exact h4
  · exact h3
  · exact h2

/-- The first three coordinates of a point of `ℝ⁴`. -/
def frontVector (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 0, y 1, y 2]

theorem continuous_frontVector : Continuous frontVector := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem sq_add_norm_frontVector (y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    y.1 3 ^ 2 + ‖frontVector y.1‖ ^ 2 = 1 := by
  have h : ‖y.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere, one_pow]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h
  rw [← norm_sq_fin_three]
  change y.1 3 ^ 2 + (y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2) = 1
  linarith

/-- The point `(x, t)` of `S³` for `|x|² + t² = 1`. -/
def spherePoint (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin (3 + 1)) :=
  WithLp.toLp 2 ![x 0, x 1, x 2, t]

theorem spherePoint_mem {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : t ^ 2 + ‖x‖ ^ 2 = 1) :
    spherePoint t x ∈ sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + t ^ 2 = 1
  rw [norm_sq_fin_three]
  linarith

theorem frontVector_spherePoint (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    frontVector (spherePoint t x) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem spherePoint_apply_three (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : spherePoint t x 3 = t :=
  rfl

/-- **The homeomorphism `S³ ≅ SU(2)`, `(x, t) ↦ t + i x·σ`**, as a map. -/
def sphereSU : C(sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨fun y => ⟨spinMatrix (y.1 3) (frontVector y.1), spinMatrix_mem (sq_add_norm_frontVector y)⟩,
    (continuous_spinMatrix (by fun_prop)
      (continuous_frontVector.comp continuous_subtype_val)).subtype_mk _⟩

theorem coe_sphereSU (y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    (sphereSU y).1 = spinMatrix (y.1 3) (frontVector y.1) :=
  rfl

theorem bijective_sphereSU : Bijective sphereSU := by
  refine ⟨fun y y' h => ?_, fun U => ?_⟩
  · obtain ⟨h1, h2⟩ := spinMatrix_injective (congrArg Subtype.val h)
    apply Subtype.ext
    apply PiLp.ext
    intro i
    have h3 : ∀ j : Fin 3, frontVector y.1 j = frontVector y'.1 j := fun j => by rw [h2]
    fin_cases i
    · exact h3 0
    · exact h3 1
    · exact h3 2
    · exact h1
  · obtain ⟨t, x, h, hU⟩ := exists_spinMatrix_eq U
    refine ⟨⟨spherePoint t x, spherePoint_mem h⟩, Subtype.ext ?_⟩
    rw [coe_sphereSU, hU, frontVector_spherePoint, spherePoint_apply_three]

/-- `S³ ≅ SU(2)`. -/
def sphereSUHomeomorph :
    sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 ≃ₜ specialUnitaryGroup (Fin 2) ℂ :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_sphereSU)
    sphereSU.continuous

instance simplyConnectedSpace_specialUnitaryGroup_two :
    SimplyConnectedSpace (specialUnitaryGroup (Fin 2) ℂ) :=
  have := simplyConnectedSpace_euclideanSphere (m := 3) (by norm_num)
  sphereSUHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The pole `(0, 1)` corresponds to `1 ∈ SU(2)`. -/
theorem sphereSU_northPole : sphereSU (TauCeti.sphereNorthPole 3) = 1 := by
  apply Subtype.ext
  rw [coe_sphereSU]
  have h0 := TauCeti.coe_sphereNorthPole 3
  have h : frontVector (TauCeti.sphereNorthPole 3).1 = 0 := by
    rw [h0]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [frontVector, Fin.ext_iff]
  have h3 : (TauCeti.sphereNorthPole 3).1 3 = 1 := by
    rw [h0]
    simp
  rw [h, h3, spinMatrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The generating cube `(I³, ∂I³) → (SU(2), 1)`. -/
def cubeSU : Ω^ (Fin (1 + 2)) (specialUnitaryGroup (Fin 2) ℂ) 1 :=
  ⟨sphereSU.comp (cubeToSphere 3), fun z hz => by
    rw [ContinuousMap.comp_apply, cubeToSphere_eq_sphereNorthPole_iff.2 hz, sphereSU_northPole]⟩

theorem toSphere_genLoopZpow_cubeSU (d : ℤ) (y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    GenLoop.toSphere (genLoopZpow cubeSU d) y = sphereSU y ^ d := by
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective 3 y
  rw [GenLoop.toSphere_cubeToSphere]
  rfl

theorem toSphere_cubeSU (y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :
    GenLoop.toSphere cubeSU y = sphereSU y := by
  obtain ⟨z, rfl⟩ := cubeToSphere_surjective 3 y
  rw [GenLoop.toSphere_cubeToSphere]
  rfl

/-- **The class of `S³ ≅ SU(2)` generates `π₃(SU(2)) ≅ ℤ` freely.** -/
theorem bijective_zmultiplesHom_cubeSU : Bijective
    (zmultiplesHom (Additive (HomotopyGroup (Fin (1 + 2)) (specialUnitaryGroup (Fin 2) ℂ) 1))
      (Additive.ofMul (cubeClass cubeSU))) := by
  refine (HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom (n := 1) (fun j hj => ?_)
    cubeSU).1 (GenLoop.isIso_hurewicz_of_bijective_toSphere (R := ModuleCat.of ℤ ℤ) (n := 2) ?_)
  · have h := subsingleton_homotopyGroup_sphere_of_lt
      (E := EuclideanSpace ℝ (Fin (3 + 1))) (n := 3) (N := Fin j) (by simp)
        (by simpa using hj) (sphereSUHomeomorph.symm 1)
    exact ((HomotopyGroup.homeomorphEquivOfEq (N := Fin j) sphereSUHomeomorph
      (sphereSUHomeomorph.apply_symm_apply 1)).symm.subsingleton :)
  · have h : ⇑(GenLoop.toSphere cubeSU) = sphereSU := funext toSphere_cubeSU
    change Bijective ⇑(GenLoop.toSphere cubeSU)
    rw [h]
    exact bijective_sphereSU

/-- **Every map `S³ → SU(2)` is homotopic to a power `y ↦ (t + i x·σ)^d`** of the homeomorphism
`S³ ≅ SU(2)`. -/
theorem exists_homotopic_sphereSU_zpow
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, specialUnitaryGroup (Fin 2) ℂ)) :
    ∃ d : ℤ, g.Homotopic
      ⟨fun y => sphereSU y ^ d, (continuous_zpow d).comp sphereSU.continuous⟩ := by
  obtain ⟨a, ha⟩ := (bijective_sphereClass (k := 3) (1 : specialUnitaryGroup (Fin 2) ℂ)).2
    (Quotient.mk _ g)
  obtain ⟨d, hd⟩ := bijective_zmultiplesHom_cubeSU.2 (Additive.ofMul a)
  refine ⟨d, ?_⟩
  have h1 : a = cubeClass (genLoopZpow cubeSU d) := by
    rw [← homotopyGroup_mk_zpow (n := 1 + 2)]
    exact (congrArg Additive.toMul hd).symm
  rw [h1, cubeClass, sphereClass_mk] at ha
  have h2 : GenLoop.toSphere (genLoopZpow cubeSU d) =
      ⟨fun y => sphereSU y ^ d, (continuous_zpow d).comp sphereSU.continuous⟩ :=
    ContinuousMap.ext (toSphere_genLoopZpow_cubeSU d)
  rw [h2] at ha
  exact (Quotient.exact ha).symm

end SU

/-! ### Maps `(D³, S²) → (SU(2), 1)` -/

section Ball

/-- **`exp(iθ x·σ) = cos(θ|x|) + i (sin(θ|x|)/|x|) x·σ`.** -/
def expPauli (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinMatrix (Real.cos (θ * ‖x‖)) ((θ * Real.sinc (θ * ‖x‖)) • x)

theorem sinc_mul_self (y : ℝ) : Real.sinc y * y = Real.sin y := by
  by_cases h : y = 0
  · rw [h, mul_zero, Real.sin_zero]
  · rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]

theorem expPauli_eq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    expPauli θ x = (Real.cos (θ * ‖x‖) : ℂ) • 1 +
      (Complex.I * ((θ * Real.sinc (θ * ‖x‖) : ℝ) : ℂ)) • pauli x := by
  rw [expPauli, spinMatrix, pauli_smul, smul_smul]

theorem cos_sq_add_norm_sq (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.cos (θ * ‖x‖) ^ 2 + ‖(θ * Real.sinc (θ * ‖x‖)) • x‖ ^ 2 = 1 := by
  have h : (θ * Real.sinc (θ * ‖x‖) * ‖x‖) ^ 2 = Real.sin (θ * ‖x‖) ^ 2 := by
    rw [← sinc_mul_self]
    ring
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow, h, Real.cos_sq_add_sin_sq]

theorem expPauli_mem (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    expPauli θ x ∈ specialUnitaryGroup (Fin 2) ℂ :=
  spinMatrix_mem (cos_sq_add_norm_sq θ x)

theorem expPauli_zero (x : EuclideanSpace ℝ (Fin 3)) : expPauli 0 x = 1 := by
  rw [expPauli_eq]
  simp

/-- `exp(i(θ + φ) x·σ) = exp(iθ x·σ) exp(iφ x·σ)`. -/
theorem expPauli_add (θ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    expPauli (θ + φ) x = expPauli θ x * expPauli φ x := by
  by_cases hx : ‖x‖ = 0
  · have hx' := norm_eq_zero.1 hx
    have h : ∀ θ, expPauli θ (0 : EuclideanSpace ℝ (Fin 3)) = 1 := fun θ => by
      rw [expPauli, smul_zero, norm_zero, mul_zero, Real.cos_zero, spinMatrix_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hx', h, h, h, Matrix.one_mul]
  · have hs : ∀ θ : ℝ, θ * Real.sinc (θ * ‖x‖) = Real.sin (θ * ‖x‖) / ‖x‖ := fun θ => by
      rw [eq_div_iff hx, ← sinc_mul_self]
      ring
    have hx2 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hx
    rw [expPauli_eq, expPauli_eq, expPauli_eq, hs, hs, hs, add_mul, Real.cos_add, Real.sin_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, pauli_mul_self, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
    simp only [smul_smul]
    rw [add_assoc, ← add_assoc (_ • pauli x), ← add_smul, add_comm (_ • pauli x), ← add_assoc,
      ← add_smul]
    congr 2
    · push_cast
      field_simp
      rw [Complex.I_sq]
      ring
    · push_cast
      field_simp
      ring

theorem continuous_expPauli : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
    expPauli p.1 p.2 :=
  continuous_spinMatrix (by fun_prop)
    ((continuous_fst.mul (Real.continuous_sinc.comp (by fun_prop))).smul continuous_snd)

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **The collapse `D³ → S³ = D³/S²`**, `x ↦ (-(sin(π|x|)/|x|) x, -cos(π|x|))`. -/
def ballPinch : C(𝔻³, sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) :=
  ⟨fun x => ⟨spherePoint (-Real.cos (Real.pi * ‖x.1‖))
      (-((Real.pi * Real.sinc (Real.pi * ‖x.1‖)) • x.1)),
    spherePoint_mem (by rw [neg_sq, norm_neg, cos_sq_add_norm_sq])⟩, by
    have hc : Continuous fun x : 𝔻³ => -((Real.pi * Real.sinc (Real.pi * ‖x.1‖)) • x.1) :=
      ((continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).smul
        continuous_subtype_val).neg
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp hc
    · exact (PiLp.continuous_apply 2 _ 1).comp hc
    · exact (PiLp.continuous_apply 2 _ 2).comp hc
    · change Continuous fun x : 𝔻³ => -Real.cos (Real.pi * ‖x.1‖)
      fun_prop⟩

theorem coe_ballPinch (x : 𝔻³) : (ballPinch x).1 =
    spherePoint (-Real.cos (Real.pi * ‖x.1‖))
      (-((Real.pi * Real.sinc (Real.pi * ‖x.1‖)) • x.1)) :=
  rfl

/-- `S³ ≅ SU(2)` after the collapse is `x ↦ -exp(iπ x·σ)`. -/
theorem sphereSU_ballPinch (x : 𝔻³) :
    (sphereSU (ballPinch x)).1 = -expPauli Real.pi x.1 := by
  rw [coe_sphereSU, coe_ballPinch, frontVector_spherePoint, spherePoint_apply_three, expPauli,
    spinMatrix, spinMatrix, ← neg_one_smul ℝ (_ • x.1), pauli_smul]
  push_cast
  module

theorem ballPinch_of_norm_eq_one {x : 𝔻³} (h : ‖x.1‖ = 1) :
    ballPinch x = TauCeti.sphereNorthPole 3 := by
  apply bijective_sphereSU.1
  rw [sphereSU_northPole]
  apply Subtype.ext
  rw [sphereSU_ballPinch, expPauli_eq, h, mul_one, Real.cos_pi]
  have hs : Real.sinc Real.pi = 0 := by
    rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  rw [hs, mul_zero]
  simp

theorem frontVector_ballPinch (x : 𝔻³) {r : ℝ} (h : ‖x.1‖ = r) :
    frontVector (ballPinch x).1 = -((Real.pi * Real.sinc (Real.pi * r)) • x.1) := by
  rw [coe_ballPinch, frontVector_spherePoint, h]

theorem surjective_ballPinch : Surjective ballPinch := by
  intro y
  set t := y.1 3 with ht
  set v := frontVector y.1 with hv
  have hy : t ^ 2 + ‖v‖ ^ 2 = 1 := sq_add_norm_frontVector y
  have ht1 : -1 ≤ -t := by nlinarith [sq_nonneg ‖v‖]
  have ht2 : -t ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
  set r := Real.arccos (-t) / Real.pi with hr
  have hπ := Real.pi_pos
  have hr0 : 0 ≤ r := div_nonneg (Real.arccos_nonneg _) hπ.le
  have hr1 : r ≤ 1 := (div_le_one hπ).2 (Real.arccos_le_pi _)
  have hπr : Real.pi * r = Real.arccos (-t) := by rw [hr, mul_div_cancel₀ _ hπ.ne']
  have hcos : Real.cos (Real.pi * r) = -t := by rw [hπr, Real.cos_arccos ht1 ht2]
  have hsin : Real.sin (Real.pi * r) = ‖v‖ := by
    rw [hπr, Real.sin_arccos, show 1 - (-t) ^ 2 = ‖v‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg v)]
  have hyp : ∀ y' : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, y'.1 3 = t →
      frontVector y'.1 = v → y' = y := fun y' h1 h2 => by
    apply bijective_sphereSU.1
    apply Subtype.ext
    rw [coe_sphereSU, coe_sphereSU, h1, h2]
  clear_value t v r
  by_cases hv0 : v = 0
  · have ht3 : t = 1 ∨ t = -1 := by
      rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero] at hy
      exact mul_self_eq_one_iff.1 ((pow_two t).symm.trans hy)
    rcases ht3 with h | h
    · obtain ⟨b, hb⟩ : ∃ b : EuclideanSpace ℝ (Fin 3), ‖b‖ = 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      let b' : 𝔻³ := ⟨b, mem_closedBall_zero_iff.2 hb.le⟩
      have hb' : ‖b'.1‖ = 1 := hb
      refine ⟨b', hyp _ ?_ ?_⟩
      · rw [coe_ballPinch, spherePoint_apply_three, hb', mul_one, Real.cos_pi, h, neg_neg]
      · rw [frontVector_ballPinch b' hb', mul_one,
          Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div, mul_zero, zero_smul,
          neg_zero, hv0]
    · refine ⟨⟨0, mem_closedBall_self zero_le_one⟩, hyp _ ?_ ?_⟩
      · rw [coe_ballPinch, spherePoint_apply_three, norm_zero, mul_zero, Real.cos_zero, h]
      · rw [coe_ballPinch, frontVector_spherePoint, smul_zero, neg_zero, hv0]
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have hn : ‖(-(r / ‖v‖)) • v‖ = r := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn]
    let b' : 𝔻³ := ⟨(-(r / ‖v‖)) • v, mem_closedBall_zero_iff.2 (hn.trans_le hr1)⟩
    have hb' : ‖b'.1‖ = r := hn
    refine ⟨b', hyp _ ?_ ?_⟩
    · rw [coe_ballPinch, spherePoint_apply_three, hb', hcos, neg_neg]
    · rw [frontVector_ballPinch b' hb']
      change -(_ • (-(r / ‖v‖)) • v) = v
      rw [smul_smul, ← neg_smul]
      have : -(Real.pi * Real.sinc (Real.pi * r) * -(r / ‖v‖)) = 1 := by
        have h := sinc_mul_self (Real.pi * r)
        rw [hsin] at h
        field_simp
        linarith
      rw [this, one_smul]

theorem ballPinch_eq_iff {x x' : 𝔻³} (h : ballPinch x = ballPinch x') :
    x = x' ∨ ‖x.1‖ = 1 ∧ ‖x'.1‖ = 1 := by
  have h1 : -Real.cos (Real.pi * ‖x.1‖) = -Real.cos (Real.pi * ‖x'.1‖) := by
    have := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 => y.1 3) h
    exact this
  have h2 : -((Real.pi * Real.sinc (Real.pi * ‖x.1‖)) • x.1) =
      -((Real.pi * Real.sinc (Real.pi * ‖x'.1‖)) • x'.1) := by
    have := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 => frontVector y.1) h
    simpa only [coe_ballPinch, frontVector_spherePoint] using this
  have hπ := Real.pi_pos
  have hx := mem_closedBall_zero_iff.1 x.2
  have hx' := mem_closedBall_zero_iff.1 x'.2
  have h3 : ‖x.1‖ = ‖x'.1‖ := by
    have h4 := Real.injOn_cos ⟨by positivity, mul_le_of_le_one_right hπ.le hx⟩
      ⟨by positivity, mul_le_of_le_one_right hπ.le hx'⟩ (neg_injective h1)
    exact mul_left_cancel₀ hπ.ne' h4
  rcases hx.lt_or_eq with h4 | h4
  · left
    rcases (norm_nonneg x.1).eq_or_lt with h5 | h5
    · apply Subtype.ext
      rw [norm_eq_zero.1 h5.symm, norm_eq_zero.1 (h3.symm.trans h5.symm)]
    · have h6 : Real.pi * Real.sinc (Real.pi * ‖x.1‖) ≠ 0 := by
        rw [Real.sinc_of_ne_zero (by positivity)]
        exact mul_ne_zero hπ.ne' (div_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by positivity)
          (mul_lt_of_lt_one_right hπ h4)).ne' (by positivity))
      rw [← h3] at h2
      exact Subtype.ext (smul_right_injective _ h6 (neg_injective h2))
  · exact Or.inr ⟨h4, h3 ▸ h4⟩

/-- **Maps `(D³, S²) → (SU(2), 1)`.** Every map `u : D³ → SU(2)` with `u = 1` on `S²` is homotopic,
through maps with value `1` on `S²`, to `x ↦ (-exp(iπ x·σ))^d` for some integer `d`. -/
theorem exists_homotopy_ballSU_zpow (u : C(𝔻³, specialUnitaryGroup (Fin 2) ℂ))
    (hu : ∀ x : 𝔻³, ‖x.1‖ = 1 → u x = 1) :
    ∃ (d : ℤ) (H : C(I × 𝔻³, specialUnitaryGroup (Fin 2) ℂ)), (∀ x, H (0, x) = u x) ∧
      (∀ x, H (1, x) = sphereSU (ballPinch x) ^ d) ∧ ∀ t x, ‖x.1‖ = 1 → H (t, x) = 1 := by
  have hq : IsQuotientMap ballPinch :=
    ballPinch.continuous.isClosedMap.isQuotientMap ballPinch.continuous
      surjective_ballPinch
  have hf : FactorsThrough u ballPinch := fun x x' h => by
    rcases ballPinch_eq_iff h with h | ⟨h, h'⟩
    · rw [h]
    · rw [hu x h, hu x' h']
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, specialUnitaryGroup (Fin 2) ℂ) :=
    hq.lift u hf
  have hg : ∀ x, g (ballPinch x) = u x := fun x =>
    ContinuousMap.congr_fun (hq.lift_comp u hf) x
  obtain ⟨d, ⟨K⟩⟩ := exists_homotopic_sphereSU_zpow g
  have hN : g (TauCeti.sphereNorthPole 3) = 1 := by
    have hb : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
    rw [← ballPinch_of_norm_eq_one (x := ⟨_, mem_closedBall_zero_iff.2 hb.le⟩) hb, hg]
    exact hu _ hb
  refine ⟨d, ⟨fun p => (K (p.1, TauCeti.sphereNorthPole 3))⁻¹ * K (p.1, ballPinch p.2), ?_⟩,
    fun x => ?_, fun x => ?_, fun t x hx => ?_⟩
  · exact (K.continuous.comp (continuous_fst.prodMk continuous_const)).inv.mul
      (K.continuous.comp (continuous_fst.prodMk (ballPinch.continuous.comp continuous_snd)))
  · change (K (0, _))⁻¹ * K (0, _) = _
    rw [K.apply_zero, K.apply_zero, hN, inv_one, one_mul, hg]
  · change (K (1, _))⁻¹ * K (1, _) = _
    rw [K.apply_one, K.apply_one]
    change (sphereSU _ ^ d)⁻¹ * sphereSU _ ^ d = _
    rw [sphereSU_northPole, _root_.one_zpow, inv_one, one_mul]
  · change (K (t, _))⁻¹ * K (t, _) = 1
    rw [ballPinch_of_norm_eq_one hx, inv_mul_cancel]

/-- `(-exp(iπ x·σ))^d = (-1)^d exp(iπd x·σ)`, written `e^{iπd} exp(iπd x·σ)`. -/
theorem coe_sphereSU_ballPinch_zpow (x : 𝔻³) (d : ℤ) :
    (sphereSU (ballPinch x) ^ d : specialUnitaryGroup (Fin 2) ℂ).1 =
      Complex.exp ((Real.pi * d : ℝ) * Complex.I) • expPauli (Real.pi * d) x.1 := by
  let ψ : Multiplicative ℤ →* specialUnitaryGroup (Fin 2) ℂ := MonoidHom.mk'
    (fun a => ⟨expPauli (Real.pi * a.toAdd) x.1, expPauli_mem _ _⟩) fun a b => by
      apply Subtype.ext
      change expPauli (Real.pi * ((a.toAdd + b.toAdd : ℤ) : ℝ)) x.1 = _ * _
      rw [Int.cast_add, mul_add, expPauli_add]
  have hdet : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    exact ⟨by simp, by rw [Matrix.det_fin_two]; simp⟩
  let ε : specialUnitaryGroup (Fin 2) ℂ := ⟨-1, hdet⟩
  have hε : ∀ d : ℤ, (ε ^ d).1 = Complex.exp ((Real.pi * d : ℝ) * Complex.I) • 1 := fun d => by
    have hε2 : ε * ε = 1 := Subtype.ext (by
      change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * -1 = 1
      simp)
    rcases Int.even_or_odd' d with ⟨c, rfl | rfl⟩
    · rw [_root_.zpow_mul, zpow_ofNat, pow_two, hε2, _root_.one_zpow]
      have : Complex.exp ((Real.pi * ((2 * c : ℤ) : ℝ) : ℝ) * Complex.I) = 1 := by
        rw [Complex.exp_eq_one_iff]
        exact ⟨c, by push_cast; ring⟩
      rw [this, one_smul]
      rfl
    · rw [_root_.zpow_add, _root_.zpow_mul, zpow_ofNat, pow_two, hε2, _root_.one_zpow,
        one_mul, _root_.zpow_one]
      have : Complex.exp ((Real.pi * ((2 * c + 1 : ℤ) : ℝ) : ℝ) * Complex.I) = -1 := by
        rw [← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
        exact ⟨c, by push_cast; ring⟩
      rw [this, neg_one_smul]
  have h1 : sphereSU (ballPinch x) = ε * ψ (Multiplicative.ofAdd 1) := by
    apply Subtype.ext
    rw [sphereSU_ballPinch]
    change _ = -1 * expPauli (Real.pi * ((1 : ℤ) : ℝ)) x.1
    rw [Int.cast_one, mul_one, neg_one_mul]
  have hcomm : Commute ε (ψ (Multiplicative.ofAdd 1)) := Subtype.ext (by
    change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * _ = _ * -1
    simp)
  rw [h1, hcomm.mul_zpow, ← map_zpow]
  change (ε ^ d).1 * expPauli (Real.pi * ((d • (1 : ℤ) : ℤ) : ℝ)) x.1 = _
  rw [hε, smul_eq_mul, mul_one, Matrix.smul_mul, Matrix.one_mul]

end Ball

end TopComb
