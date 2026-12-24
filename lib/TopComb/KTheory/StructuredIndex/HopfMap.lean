module

public import TopComb.EquivariantHomotopy.StableTheory.HomologyTheories
public import TopComb.KTheory.StructuredIndex.HopfSpace

/-!
# The equivariant quaternionic Hopf map

Let `W = ℂ⁴` be the space `TopComb.HopfSpace` with the involution `diag(1, 1, -1, -1)` and the
quaternionic structure `j`. The Hopf map `TopComb.HopfSpace.hopfMap` from the space of the lines in
`W` to the sphere for `ℂ²` is given by the vector
`(|s₀|² + |s₁|² - |s₂|² - |s₃|², 2 (s₀ s̄₂ + s̄₁ s₃), 2 (s₁ s̄₂ - s̄₀ s₃))`.
It is equivariant for the involution `y ↦ -y` of `ℂ²`, and it has the same values on the lines
of `s` and `j(s)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace TopComb

/-! ### The representation `ℂ²` -/

/-- The space `ℂ²` with the involution `y ↦ -y`. -/
def SignSpace : Type := EuclideanSpace ℂ (Fin 2)

namespace SignSpace

instance : NormedAddCommGroup SignSpace :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 2)))

instance : InnerProductSpace ℂ SignSpace :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 2)))

instance : FiniteDimensional ℂ SignSpace :=
  inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)))

instance : FiniteDimensional ℝ SignSpace := FiniteDimensional.complexToReal _

instance : ProperSpace SignSpace := FiniteDimensional.proper ℝ _

/-- The vector with the given coordinates. -/
def ofCoord (a b : ℂ) : SignSpace := WithLp.toLp 2 ![a, b]

/-- The first coordinate. -/
def fst (v : SignSpace) : ℂ := WithLp.ofLp (p := 2) v 0

/-- The second coordinate. -/
def snd (v : SignSpace) : ℂ := WithLp.ofLp (p := 2) v 1

@[simp] theorem fst_ofCoord (a b : ℂ) : (ofCoord a b).fst = a := rfl

@[simp] theorem snd_ofCoord (a b : ℂ) : (ofCoord a b).snd = b := rfl

@[ext]
theorem ext {v w : SignSpace} (h : v.fst = w.fst) (h' : v.snd = w.snd) : v = w :=
  WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i; exacts [h, h'])

theorem continuous_fst : Continuous fst := (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous

theorem continuous_snd : Continuous snd := (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).continuous

theorem norm_sq (v : SignSpace) : ‖v‖ ^ 2 = Complex.normSq v.fst + Complex.normSq v.snd := by
  have h : ‖v‖ ^ 2 = ∑ i, ‖WithLp.ofLp (p := 2) v i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [h, Fin.sum_univ_two, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  rfl

theorem continuous_ofCoord {X : Type*} [TopologicalSpace X] {a b : X → ℂ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x ↦ ofCoord (a x) (b x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  exacts [ha, hb]

theorem fst_neg (v : SignSpace) : (-v).fst = -v.fst := rfl

theorem snd_neg (v : SignSpace) : (-v).snd = -v.snd := rfl

instance : DistribMulAction TwoGroup SignSpace :=
  DistribMulAction.compHom (M := ℤˣ) _ TwoGroup.sign

theorem twoGroup_smul (g : TwoGroup) (v : SignSpace) : g • v = g.sign • v := rfl

theorem one_or_gen_smul (g : TwoGroup) :
    (g = 1 ∧ ∀ v : SignSpace, g.sign • v = v) ∨
      (g = TwoGroup.gen ∧ ∀ v : SignSpace, g.sign • v = -v) := by
  rcases g.eq_one_or with rfl | rfl
  · exact .inl ⟨rfl, fun v ↦ by rw [map_one, one_smul]⟩
  · refine .inr ⟨rfl, fun v ↦ ?_⟩
    rw [TwoGroup.sign_gen, Units.neg_smul, one_smul]

instance : SMulCommClass TwoGroup ℂ SignSpace where
  smul_comm g c v := by
    rw [twoGroup_smul, twoGroup_smul]
    rcases one_or_gen_smul g with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, h]
    · rw [h, h, smul_neg]

/-- The complex representation `ℂ²` with the involution `y ↦ -y`. -/
abbrev rep : ComplexRep TwoGroup := ⟨SignSpace⟩

end SignSpace

namespace HopfSpace

open UnitSphere PoleSphere

/-- The vector of the Hopf map. -/
def hopfVec (w : HopfSpace) : ℝ × SignSpace :=
  (Complex.normSq (w.coord 0) + Complex.normSq (w.coord 1) -
      (Complex.normSq (w.coord 2) + Complex.normSq (w.coord 3)),
    .ofCoord (2 * (w.coord 0 * conj (w.coord 2) + conj (w.coord 1) * w.coord 3))
      (2 * (w.coord 1 * conj (w.coord 2) - conj (w.coord 0) * w.coord 3)))

theorem continuous_hopfVec : Continuous hopfVec := by
  have h (i) := continuous_coord i
  have h' (i) := Complex.continuous_normSq.comp (h i)
  have h'' (i) := Complex.continuous_conj.comp (h i)
  refine Continuous.prodMk (((h' 0).add (h' 1)).sub ((h' 2).add (h' 3)))
    (SignSpace.continuous_ofCoord ?_ ?_)
  · exact continuous_const.mul (((h 0).mul (h'' 2)).add ((h'' 1).mul (h 3)))
  · exact continuous_const.mul (((h 1).mul (h'' 2)).sub ((h'' 0).mul (h 3)))

theorem norm_sq (w : HopfSpace) : ‖w‖ ^ 2 = Complex.normSq (w.coord 0) +
    Complex.normSq (w.coord 1) + (Complex.normSq (w.coord 2) + Complex.normSq (w.coord 3)) := by
  have h : ‖w‖ ^ 2 = ∑ i, ‖w.coord i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
  rw [h, Fin.sum_univ_four]
  simp only [Complex.normSq_eq_norm_sq]
  ring

theorem radius_hopfVec (w : HopfSpace) : radius (hopfVec w) = ‖w‖ ^ 2 := by
  have h : (hopfVec w).1 ^ 2 + ‖(hopfVec w).2‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := by
    rw [SignSpace.norm_sq, norm_sq]
    simp only [hopfVec, SignSpace.fst_ofCoord, SignSpace.snd_ofCoord, Complex.normSq_apply,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [radius, h, Real.sqrt_sq (sq_nonneg _)]

theorem radius_hopfVec_coe (s : UnitSphere HopfSpace) : radius (hopfVec s) = 1 := by
  rw [radius_hopfVec, norm_coe, one_pow]

theorem hopfVec_ne_zero (s : UnitSphere HopfSpace) : hopfVec s ≠ 0 := by
  intro h
  have h1 := radius_hopfVec_coe s
  rw [h] at h1
  simp [radius] at h1

theorem hopfVec_smul {c : ℂ} (hc : ‖c‖ = 1) (w : HopfSpace) : hopfVec (c • w) = hopfVec w := by
  have h1 : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
  have h2 : c * conj c = 1 := by rw [Complex.mul_conj, h1, Complex.ofReal_one]
  refine Prod.ext ?_ (SignSpace.ext ?_ ?_)
  · simp only [hopfVec, coord_smul, map_mul, h1, one_mul]
  · simp only [hopfVec, coord_smul, map_mul, SignSpace.fst_ofCoord]
    linear_combination 2 * (w.coord 0 * conj (w.coord 2) + conj (w.coord 1) * w.coord 3) * h2
  · simp only [hopfVec, coord_smul, map_mul, SignSpace.snd_ofCoord]
    linear_combination 2 * (w.coord 1 * conj (w.coord 2) - conj (w.coord 0) * w.coord 3) * h2

theorem hopfVec_quat (w : HopfSpace) : hopfVec w.quat = hopfVec w := by
  refine Prod.ext ?_ (SignSpace.ext ?_ ?_)
  · simp only [hopfVec, coord_quat, quatFun, Matrix.cons_val, Complex.normSq_neg,
      Complex.normSq_conj]
    ring
  · simp only [hopfVec, coord_quat, quatFun, Matrix.cons_val, SignSpace.fst_ofCoord, map_neg,
      Complex.conj_conj]
    ring
  · simp only [hopfVec, coord_quat, quatFun, Matrix.cons_val, SignSpace.snd_ofCoord, map_neg,
      Complex.conj_conj]
    ring

theorem hopfVec_twoGroup_smul (g : TwoGroup) (w : HopfSpace) :
    hopfVec (g • w) = ((hopfVec w).1, g.sign • (hopfVec w).2) := by
  rcases g.eq_one_or with rfl | rfl
  · rw [one_smul, map_one, one_smul]
  · have h (i : Fin 4) : weight TwoGroup.gen i = if (i : ℕ) < 2 then 1 else -1 := by
      simp [weight, TwoGroup.sign_gen]
    rw [TwoGroup.sign_gen, Units.neg_smul, one_smul]
    refine Prod.ext ?_ (SignSpace.ext ?_ ?_)
    · simp [hopfVec, h]
    · rw [SignSpace.fst_neg]
      simp [hopfVec, h]
      ring
    · rw [SignSpace.snd_neg]
      simp [hopfVec, h]
      ring

/-- The Hopf map on the unit sphere. -/
def hopfPoint (s : UnitSphere HopfSpace) : PoleSphere SignSpace :=
  normalize (hopfVec s) (hopfVec_ne_zero s)

theorem continuous_hopfPoint : Continuous hopfPoint :=
  continuous_normalize (continuous_hopfVec.comp continuous_coe) hopfVec_ne_zero

theorem hopfPoint_quat (s : UnitSphere HopfSpace) :
    hopfPoint (symmetry.toHomeomorph s) = hopfPoint s :=
  normalize_congr (hopfVec_quat s) (hopfVec_ne_zero (symmetry.toHomeomorph s))

theorem hopfPoint_smul (g : TwoGroup) (s : UnitSphere HopfSpace) :
    hopfPoint (g • s) = g • hopfPoint s := by
  have h := hopfVec_twoGroup_smul g s
  refine Eq.trans ?_ (smul_normalize g.sign (hopfVec_ne_zero s) (h ▸ hopfVec_ne_zero (g • s))).symm
  exact normalize_congr h (hopfVec_ne_zero (g • s))

/-- **The equivariant quaternionic Hopf map** from the space of the lines in `W` to the sphere for
`ℂ²`. -/
def hopfMap : ProjSpace HopfSpace →[TwoGroup] PoleSphere SignSpace where
  toFun := Quotient.lift hopfPoint fun s t h ↦ by
    obtain ⟨c, hc, h1⟩ := lineProjection_eq_iff_smul.1 h
    exact normalize_congr ((congrArg hopfVec h1).trans (hopfVec_smul hc _)) _
  map_smul' g y := by
    obtain ⟨s, rfl⟩ := ProjSpace.mk_surjective y
    exact hopfPoint_smul g s

theorem hopfMap_mk (s : UnitSphere HopfSpace) : hopfMap (ProjSpace.mk s) = hopfPoint s := rfl

theorem continuous_hopfMap : Continuous hopfMap := continuous_hopfPoint.quotient_lift _

/-- The Hopf map is invariant under the quaternionic structure. -/
theorem hopfMap_quat (s : UnitSphere HopfSpace) :
    hopfMap (ProjSpace.mk (symmetry.toHomeomorph s)) = hopfMap (ProjSpace.mk s) :=
  hopfPoint_quat s

end HopfSpace

end TopComb
