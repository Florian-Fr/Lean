module

public import TopComb.CechBorel.InvolutionExamples.SkewInvolutions
public import TopComb.EquivariantHomotopy.DegreeCongruences.PointedMaps
public import TopComb.TransformationGroups.BrieskornRoundSphere
public import TopComb.TransformationGroups.ProjectiveActions.ComplexLinear
public import TopComb.TransformationGroups.ProjectiveActions.SphereComplement
public import TopComb.TransformationGroups.TwoOrbitExamples.CechSphereDegree

/-!
# The complement of a free orbit of a linear circle action on `S⁴`

Let `p, q ≥ 1` be relatively prime. The circle acts on `S⁴`, the unit sphere of `ℂ² ⊕ ℝ`, by
`z (w₁, w₂, t) = (zᵖ w₁, z^q w₂, t)`. The orbit `A` of `a = (1/√2, 1/√2, 0)` is a circle on which
the action is free. It does not meet the 2-spheres `F_p = {w₂ = 0}` and `F_q = {w₁ = 0}`, which are
the fixed point sets of the groups `ℤ_p` and `ℤ_q` of roots of unity if `p, q ≥ 2`. So the circle
acts on `X = S⁴ - A`. This is the example of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), Section VII.4 (p. 391), where `S⁴` is `ℂ² ∪ {∞}` and `A` is the
orbit of `(1, 1)`.

The function `h(w₁, w₂, t) = ((√2 w₁)^q - (√2 w₂)ᵖ, t)` on `S⁴` with values in `ℂ ⊕ ℝ = ℝ³` vanishes
exactly on `A`, since `p` and `q` are relatively prime. So `H = h / |h|` is a map `X → S²`. The
restrictions of `H` to `F_p` and `F_q` have the degrees `q` and `p`, so that `H` is an isomorphism
in integral homology and cohomology. Hence `X` has the integral cohomology of `S²`, and the
inclusions of `F_p` and `F_q` are of degree `q` and `p` in `Ȟ²(·; ℤ) = ℤ`.

* `TopComb.WeightedSphere p q`: the 4-sphere with the action of weights `p, q, 0`;
* `TopComb.OrbitComplement p q`: the complement `X` of the orbit of `(1/√2, 1/√2, 0)`;
* `TopComb.nonempty_fixedPoints_orbitComplement`: the fixed point sets of the groups `ℤ_p` and `ℤ_q`
  on `X` are 2-spheres;
* `TopComb.isIntCohomologySphere_orbitComplement`: `X` has the integral cohomology of `S²`;
* `TopComb.exists_degree_orbitComplement`: the inclusions of the two fixed point sets have the
  degrees `q` and `p` in cohomology.
-/

@[expose] public section

noncomputable section

open Set Metric Module CategoryTheory TauCeti

namespace TopComb

/-- The Euclidean space `ℂ ⊕ ℂ ⊕ ℝ` of dimension `5`. -/
abbrev PlanePlaneLine : Type := WithLp 2 (WithLp 2 (ℂ × ℂ) × ℝ)

/-- The Euclidean space `ℂ ⊕ ℝ` of dimension `3`. -/
abbrev PlaneLine : Type := WithLp 2 (ℂ × ℝ)

theorem finrank_planeLine : finrank ℝ PlaneLine = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℝ)).finrank_eq, finrank_prod, Complex.finrank_real_complex,
    finrank_self]

theorem finrank_planePlaneLine : finrank ℝ PlanePlaneLine = 5 := by
  rw [(WithLp.linearEquiv 2 ℝ (WithLp 2 (ℂ × ℂ) × ℝ)).finrank_eq, finrank_prod,
    (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, finrank_prod, Complex.finrank_real_complex,
    finrank_self]

/-- The vector `(w₁, w₂, t)`. -/
def planePoint (w₁ w₂ : ℂ) (t : ℝ) : PlanePlaneLine := WithLp.toLp 2 (WithLp.toLp 2 (w₁, w₂), t)

theorem norm_sq_planePlaneLine (x : PlanePlaneLine) :
    ‖x‖ ^ 2 = ‖x.fst.fst‖ ^ 2 + ‖x.fst.snd‖ ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]

theorem norm_planePoint_eq {w₁ w₂ : ℂ} {t : ℝ} {x : PlanePlaneLine} (h₁ : ‖w₁‖ = ‖x.fst.fst‖)
    (h₂ : ‖w₂‖ = ‖x.fst.snd‖) (h₃ : t = x.snd) : ‖planePoint w₁ w₂ t‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_planePlaneLine, norm_sq_planePlaneLine, ← h₁, ← h₂, ← h₃]
  rfl

/-- **The 4-sphere with the circle action of weights `p, q, 0`**: the unit sphere of `ℂ ⊕ ℂ ⊕ ℝ` on
which `z` acts by `(w₁, w₂, t) ↦ (zᵖ w₁, z^q w₂, t)`. -/
def WeightedSphere (_p _q : ℕ) : Type := sphere (0 : PlanePlaneLine) 1

namespace WeightedSphere

variable {p q : ℕ}

instance : TopologicalSpace (WeightedSphere p q) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : PlanePlaneLine) 1))

instance : CompactSpace (WeightedSphere p q) :=
  inferInstanceAs (CompactSpace (sphere (0 : PlanePlaneLine) 1))

instance : T2Space (WeightedSphere p q) :=
  inferInstanceAs (T2Space (sphere (0 : PlanePlaneLine) 1))

/-- The first complex coordinate. -/
def fst (x : WeightedSphere p q) : ℂ := x.1.fst.fst

/-- The second complex coordinate. -/
def snd (x : WeightedSphere p q) : ℂ := x.1.fst.snd

/-- The real coordinate. -/
def height (x : WeightedSphere p q) : ℝ := x.1.snd

/-- The point `(w₁, w₂, t)` of the sphere. -/
def mk (w₁ w₂ : ℂ) (t : ℝ) (h : ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 + ‖t‖ ^ 2 = 1) : WeightedSphere p q :=
  ⟨planePoint w₁ w₂ t, mem_sphere_zero_iff_norm.2
    ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_sq_planePlaneLine _).trans h))⟩

theorem norm_sq_add (x : WeightedSphere p q) : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 + ‖x.height‖ ^ 2 = 1 := by
  refine (norm_sq_planePlaneLine x.1).symm.trans ?_
  rw [mem_sphere_zero_iff_norm.1 x.2, one_pow]

@[ext]
theorem ext {x y : WeightedSphere p q} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd)
    (h₃ : x.height = y.height) : x = y :=
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)) h₃))

theorem continuous_fst : Continuous (fst : WeightedSphere p q → ℂ) := by
  have h : Continuous (Subtype.val : sphere (0 : PlanePlaneLine) 1 → PlanePlaneLine) :=
    continuous_subtype_val
  exact (by fun_prop : Continuous fun x : PlanePlaneLine => x.fst.fst).comp h

theorem continuous_snd : Continuous (snd : WeightedSphere p q → ℂ) := by
  have h : Continuous (Subtype.val : sphere (0 : PlanePlaneLine) 1 → PlanePlaneLine) :=
    continuous_subtype_val
  exact (by fun_prop : Continuous fun x : PlanePlaneLine => x.fst.snd).comp h

theorem continuous_height : Continuous (height : WeightedSphere p q → ℝ) := by
  have h : Continuous (Subtype.val : sphere (0 : PlanePlaneLine) 1 → PlanePlaneLine) :=
    continuous_subtype_val
  exact (by fun_prop : Continuous fun x : PlanePlaneLine => x.snd).comp h

/-- A map to the sphere is continuous if its coordinates are. -/
theorem continuous_of_coordinates {T : Type*} [TopologicalSpace T] {f : T → WeightedSphere p q}
    (h₁ : Continuous fun t => (f t).fst) (h₂ : Continuous fun t => (f t).snd)
    (h₃ : Continuous fun t => (f t).height) : Continuous f :=
  Continuous.subtype_mk (f := fun t => planePoint (f t).fst (f t).snd (f t).height)
    (by unfold planePoint; fun_prop) fun t => (f t).2

/-- **The action of weights `p, q, 0`**: `z (w₁, w₂, t) = (zᵖ w₁, z^q w₂, t)`. -/
instance : MulAction Circle (WeightedSphere p q) where
  smul z x := mk ((z : ℂ) ^ p * x.fst) ((z : ℂ) ^ q * x.snd) x.height (by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Circle.norm_coe, one_pow, one_pow, one_mul,
      one_mul, norm_sq_add])
  one_smul x := ext ((congrArg (· * x.fst) (by simp)).trans (one_mul _))
    ((congrArg (· * x.snd) (by simp)).trans (one_mul _)) rfl
  mul_smul z z' x := ext (by
      change ((z * z' : Circle) : ℂ) ^ p * x.fst = (z : ℂ) ^ p * ((z' : ℂ) ^ p * x.fst)
      rw [Circle.coe_mul, mul_pow, mul_assoc]) (by
      change ((z * z' : Circle) : ℂ) ^ q * x.snd = (z : ℂ) ^ q * ((z' : ℂ) ^ q * x.snd)
      rw [Circle.coe_mul, mul_pow, mul_assoc]) rfl

@[simp] theorem fst_smul (z : Circle) (x : WeightedSphere p q) :
    (z • x).fst = (z : ℂ) ^ p * x.fst := rfl

@[simp] theorem snd_smul (z : Circle) (x : WeightedSphere p q) :
    (z • x).snd = (z : ℂ) ^ q * x.snd := rfl

@[simp] theorem height_smul (z : Circle) (x : WeightedSphere p q) :
    (z • x).height = x.height := rfl

instance : ContinuousSMul Circle (WeightedSphere p q) where
  continuous_smul := by
    have h : Continuous fun zx : Circle × WeightedSphere p q => (zx.1 : ℂ) :=
      (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp _root_.continuous_fst
    refine continuous_of_coordinates
      ((h.pow p).mul (continuous_fst.comp _root_.continuous_snd))
      ((h.pow q).mul (continuous_snd.comp _root_.continuous_snd))
      ?_
    change Continuous (height ∘ Prod.snd)
    exact continuous_height.comp _root_.continuous_snd

/-- The point `(1/√2, 1/√2, 0)`. -/
def base (p q : ℕ) : WeightedSphere p q :=
  mk (((√2)⁻¹ : ℝ) : ℂ) (((√2)⁻¹ : ℝ) : ℂ) 0 (by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two, norm_zero]
    norm_num)

theorem fst_base : (base p q).fst = (((√2)⁻¹ : ℝ) : ℂ) := rfl

theorem snd_base : (base p q).snd = (((√2)⁻¹ : ℝ) : ℂ) := rfl

theorem height_base : (base p q).height = 0 := rfl

theorem sqrt_two_inv_ne_zero : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (inv_ne_zero (by positivity))

/-- Both complex coordinates of the points of the orbit of `(1/√2, 1/√2, 0)` are nonzero. -/
theorem ne_zero_of_mem_orbit {x : WeightedSphere p q} (h : x ∈ MulAction.orbit Circle (base p q)) :
    x.fst ≠ 0 ∧ x.snd ≠ 0 := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero z)) sqrt_two_inv_ne_zero,
    mul_ne_zero (pow_ne_zero _ (Circle.coe_ne_zero z)) sqrt_two_inv_ne_zero⟩

/-- In a commutative group an element is determined by relatively prime powers. -/
theorem eq_of_pow_eq_pow {G : Type*} [CommGroup G] (h : p.Coprime q) {z z' : G}
    (hp : z ^ p = z' ^ p) (hq : z ^ q = z' ^ q) : z = z' := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have key (y : G) : y = (y ^ p) ^ a * (y ^ q) ^ b := by
    rw [← zpow_natCast y p, ← zpow_natCast y q, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm (p : ℤ), mul_comm (q : ℤ), hab, zpow_one]
  rw [key z, key z', hp, hq]

/-- **The action is free on the orbit** of `(1/√2, 1/√2, 0)`: the map `z ↦ z a` is injective. -/
theorem injective_smul_base (h : p.Coprime q) :
    Function.Injective fun z : Circle => z • base p q := fun z z' hz => by
  have h1 : (z : ℂ) ^ p = (z' : ℂ) ^ p :=
    mul_right_cancel₀ sqrt_two_inv_ne_zero (congrArg fst hz)
  have h2 : (z : ℂ) ^ q = (z' : ℂ) ^ q :=
    mul_right_cancel₀ sqrt_two_inv_ne_zero (congrArg snd hz)
  exact eq_of_pow_eq_pow h (Circle.ext (by simpa using h1)) (Circle.ext (by simpa using h2))

/-- Two nonnegative numbers with `a² + b² = 2` and `a^q = bᵖ` are equal to `1`. -/
theorem eq_one_of_pow_eq_pow (hp : p ≠ 0) (hq : q ≠ 0) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 + b ^ 2 = 2) (h' : a ^ q = b ^ p) : a = 1 ∧ b = 1 := by
  have ha1 : a = 1 := by
    rcases lt_trichotomy a 1 with h1 | h1 | h1
    · have h2 : b < 1 := lt_of_not_ge fun h3 =>
        (pow_lt_one₀ ha h1 hq).not_ge (h' ▸ one_le_pow₀ h3)
      nlinarith
    · exact h1
    · have h2 : 1 < b := lt_of_not_ge fun h3 =>
        (one_lt_pow₀ h1 hq).not_ge (h' ▸ pow_le_one₀ hb h3)
      nlinarith
  refine ⟨ha1, (pow_eq_one_iff_of_nonneg hb hp).1 ?_⟩
  rw [← h', ha1, one_pow]

/-- **The equation of the orbit.** For relatively prime `p, q ≥ 1`, the points `(w₁, w₂, 0)` of `S⁴`
with `(√2 w₁)^q = (√2 w₂)ᵖ` belong to the orbit of `(1/√2, 1/√2, 0)`. -/
theorem mem_orbit_base (hp : p ≠ 0) (hq : q ≠ 0) (h : p.Coprime q) {x : WeightedSphere p q}
    (hx : ((√2 : ℝ) * x.fst : ℂ) ^ q = ((√2 : ℝ) * x.snd : ℂ) ^ p) (ht : x.height = 0) :
    x ∈ MulAction.orbit Circle (base p q) := by
  have hn (w : ℂ) : ‖((√2 : ℝ) * w : ℂ)‖ ^ 2 = 2 * ‖w‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt zero_le_two]
  obtain ⟨h1, h2⟩ := eq_one_of_pow_eq_pow (a := ‖((√2 : ℝ) * x.fst : ℂ)‖)
    (b := ‖((√2 : ℝ) * x.snd : ℂ)‖) hp hq (norm_nonneg _) (norm_nonneg _) (by
      have := x.norm_sq_add
      rw [ht, norm_zero] at this
      rw [hn, hn]
      linarith) (by rw [← norm_pow, ← norm_pow, hx])
  let u₁ : Circle := ⟨_, mem_sphere_zero_iff_norm.2 h1⟩
  let u₂ : Circle := ⟨_, mem_sphere_zero_iff_norm.2 h2⟩
  have hu : u₁ ^ (q : ℤ) = u₂ ^ (p : ℤ) := by
    rw [zpow_natCast, zpow_natCast]
    exact Circle.ext (by simpa using hx)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 h
  have hz₁ : (u₁ ^ a * u₂ ^ b) ^ p = u₁ := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b, zpow_mul u₂, ← hu, ← zpow_mul,
      ← zpow_add, mul_comm (q : ℤ), hab, zpow_one]
  have hz₂ : (u₁ ^ a * u₂ ^ b) ^ q = u₂ := by
    rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul u₁, hu, ← zpow_mul,
      ← zpow_add, mul_comm (p : ℤ), hab, zpow_one]
  have hs (w : ℂ) : ((√2 : ℝ) * w : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = w := by
    rw [mul_right_comm, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one,
      one_mul]
  refine ⟨u₁ ^ a * u₂ ^ b, ext ?_ ?_ ht.symm⟩
  · change ((u₁ ^ a * u₂ ^ b : Circle) : ℂ) ^ p * (((√2)⁻¹ : ℝ) : ℂ) = x.fst
    rw [← Circle.coe_pow, hz₁]
    exact hs _
  · change ((u₁ ^ a * u₂ ^ b : Circle) : ℂ) ^ q * (((√2)⁻¹ : ℝ) : ℂ) = x.snd
    rw [← Circle.coe_pow, hz₂]
    exact hs _

end WeightedSphere

open WeightedSphere

variable {p q : ℕ}

/-- **The complement of a free orbit**: the 4-sphere with the circle action of weights `p, q, 0`
without the orbit of the point `(1/√2, 1/√2, 0)`. -/
abbrev OrbitComplement (p q : ℕ) : Type := ↥(MulAction.orbit Circle (base p q))ᶜ

namespace OrbitComplement

/-- The action of the circle on the complement of the orbit. -/
instance : MulAction Circle (OrbitComplement p q) where
  smul z x := ⟨z • x.1, fun h => x.2
    ((MulAction.orbit_eq_iff.2 h).le (MulAction.mem_orbit_smul z x.1))⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul z z' x := Subtype.ext (mul_smul z z' x.1)

theorem coe_smul (z : Circle) (x : OrbitComplement p q) :
    ((z • x : OrbitComplement p q) : WeightedSphere p q) = z • x.1 := rfl

instance : ContinuousSMul Circle (OrbitComplement p q) where
  continuous_smul := Continuous.subtype_mk
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)) _

/-- The complement of the orbit is open. -/
theorem isOpen_compl_orbit : IsOpen (MulAction.orbit Circle (base p q))ᶜ :=
  (isCompact_range (continuous_id.smul continuous_const)).isClosed.isOpen_compl

theorem norm_sq_planeLine (x : sphere (0 : PlaneLine) 1) :
    ‖x.1.fst‖ ^ 2 + ‖x.1.snd‖ ^ 2 = 1 := by
  rw [← WithLp.prod_norm_sq_eq_of_L2, mem_sphere_zero_iff_norm.1 x.2, one_pow]

/-- The 2-sphere `{w₂ = 0}` in the complement of the orbit. -/
def firstSphere (p q : ℕ) : C(sphere (0 : PlaneLine) 1, OrbitComplement p q) where
  toFun x := ⟨.mk x.1.fst 0 x.1.snd (by
    rw [norm_zero]
    linarith [norm_sq_planeLine x]),
    fun h => (ne_zero_of_mem_orbit h).2 rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_of_coordinates
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => x.1.fst; fun_prop)
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => (0 : ℂ); fun_prop)
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => x.1.snd; fun_prop)) _

/-- The 2-sphere `{w₁ = 0}` in the complement of the orbit. -/
def secondSphere (p q : ℕ) : C(sphere (0 : PlaneLine) 1, OrbitComplement p q) where
  toFun x := ⟨.mk 0 x.1.fst x.1.snd (by
    rw [norm_zero]
    linarith [norm_sq_planeLine x]),
    fun h => (ne_zero_of_mem_orbit h).1 rfl⟩
  continuous_toFun := Continuous.subtype_mk (continuous_of_coordinates
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => (0 : ℂ); fun_prop)
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => x.1.fst; fun_prop)
    (by change Continuous fun x : sphere (0 : PlaneLine) 1 => x.1.snd; fun_prop)) _

theorem injective_firstSphere : Function.Injective (firstSphere p q) := fun _ _ h =>
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (congrArg (fun z : OrbitComplement p q => z.1.fst) h)
    (congrArg (fun z : OrbitComplement p q => z.1.height) h)))

theorem injective_secondSphere : Function.Injective (secondSphere p q) := fun _ _ h =>
  Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext
    (congrArg (fun z : OrbitComplement p q => z.1.snd) h)
    (congrArg (fun z : OrbitComplement p q => z.1.height) h)))

/-- A coordinate on which `ℤ_m` acts by `g ↦ gⁿ`, `n` prime to `m ≥ 2`, vanishes at the fixed
points. -/
theorem eq_zero_of_circleRoots {m n : ℕ} (hm : 2 ≤ m) (h : m.Coprime n) {w : ℂ}
    (hw : ∀ g ∈ Cech.circleRoots m, (g : ℂ) ^ n * w = w) : w = 0 := by
  obtain ⟨g, hg, hgn⟩ := exists_circleRoots_zpow_eq_one_iff m
  by_contra h0
  have h1 : (g : ℂ) ^ n = 1 := mul_right_cancel₀ h0 ((hw g hg).trans (one_mul w).symm)
  have h2 : g ^ (n : ℤ) = 1 := by
    rw [zpow_natCast]
    exact Circle.ext (by simpa using h1)
  have h3 : m ∣ n := Int.natCast_dvd_natCast.1 ((hgn _).1 h2)
  exact absurd (Nat.dvd_gcd dvd_rfl h3) (by rw [h]; exact Nat.not_dvd_of_pos_of_lt one_pos hm)

/-- **The fixed point set of `ℤ_p`** on the complement of the orbit is the sphere `{w₂ = 0}`. -/
theorem range_firstSphere (hp : 2 ≤ p) (h : p.Coprime q) :
    range (firstSphere p q) = MulAction.fixedPoints (Cech.circleRoots p) (OrbitComplement p q) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    have hg : ((g : Circle) : ℂ) ^ p = 1 := by
      simpa using congrArg (fun z : Circle => (z : ℂ)) (Cech.mem_circleRoots.1 g.2)
    refine Subtype.ext (WeightedSphere.ext ?_ (mul_zero _) rfl)
    exact (congrArg (· * _) hg).trans (one_mul _)
  · intro hx
    have h0 : x.1.snd = 0 := eq_zero_of_circleRoots hp h fun g hg =>
      congrArg (fun z : OrbitComplement p q => z.1.snd) (hx ⟨g, hg⟩)
    have h1 := x.1.norm_sq_add
    rw [h0, norm_zero] at h1
    exact ⟨⟨WithLp.toLp 2 (x.1.fst, x.1.height), mem_sphere_zero_iff_norm.2
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
        rw [WithLp.prod_norm_sq_eq_of_L2, ← h1]
        change ‖x.1.fst‖ ^ 2 + ‖x.1.height‖ ^ 2 = _
        ring))⟩, Subtype.ext (WeightedSphere.ext rfl h0.symm rfl)⟩

/-- **The fixed point set of `ℤ_q`** on the complement of the orbit is the sphere `{w₁ = 0}`. -/
theorem range_secondSphere (hq : 2 ≤ q) (h : p.Coprime q) :
    range (secondSphere p q) =
      MulAction.fixedPoints (Cech.circleRoots q) (OrbitComplement p q) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    have hg : ((g : Circle) : ℂ) ^ q = 1 := by
      simpa using congrArg (fun z : Circle => (z : ℂ)) (Cech.mem_circleRoots.1 g.2)
    refine Subtype.ext (WeightedSphere.ext (mul_zero _) ?_ rfl)
    exact (congrArg (· * _) hg).trans (one_mul _)
  · intro hx
    have h0 : x.1.fst = 0 := eq_zero_of_circleRoots hq h.symm fun g hg =>
      congrArg (fun z : OrbitComplement p q => z.1.fst) (hx ⟨g, hg⟩)
    have h1 := x.1.norm_sq_add
    rw [h0, norm_zero] at h1
    exact ⟨⟨WithLp.toLp 2 (x.1.snd, x.1.height), mem_sphere_zero_iff_norm.2
      ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by
        rw [WithLp.prod_norm_sq_eq_of_L2, ← h1]
        change ‖x.1.snd‖ ^ 2 + ‖x.1.height‖ ^ 2 = _
        ring))⟩, Subtype.ext (WeightedSphere.ext h0.symm rfl rfl)⟩

/-! ### The map to the 2-sphere -/

/-- The function `h(w₁, w₂, t) = ((√2 w₁)^q - (√2 w₂)ᵖ, t)`. -/
def orbitEquation (x : OrbitComplement p q) : PlaneLine :=
  WithLp.toLp 2 (((√2 : ℝ) * x.1.fst : ℂ) ^ q - ((√2 : ℝ) * x.1.snd : ℂ) ^ p, x.1.height)

theorem continuous_orbitEquation : Continuous (orbitEquation (p := p) (q := q)) := by
  have h1 := WeightedSphere.continuous_fst.comp
    (continuous_subtype_val : Continuous fun x : OrbitComplement p q => x.1)
  have h2 := WeightedSphere.continuous_snd.comp
    (continuous_subtype_val : Continuous fun x : OrbitComplement p q => x.1)
  have h3 := continuous_height.comp
    (continuous_subtype_val : Continuous fun x : OrbitComplement p q => x.1)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp
    ((((continuous_const.mul h1).pow q).sub ((continuous_const.mul h2).pow p)).prodMk h3)

/-- The function `h` has no zeros outside of the orbit. -/
theorem orbitEquation_ne_zero (hp : p ≠ 0) (hq : q ≠ 0) (h : p.Coprime q)
    (x : OrbitComplement p q) : orbitEquation x ≠ 0 := fun h0 =>
  x.2 (mem_orbit_base hp hq h (sub_eq_zero.1 (congrArg WithLp.fst h0)) (congrArg WithLp.snd h0))

/-- **The map `H = h / |h|` from the complement of the orbit to `S²`.** -/
def toTwoSphere (hp : p ≠ 0) (hq : q ≠ 0) (h : p.Coprime q) :
    C(OrbitComplement p q, sphere (0 : PlaneLine) 1) :=
  normalizeToSphere orbitEquation continuous_orbitEquation (orbitEquation_ne_zero hp hq h)

theorem coe_toTwoSphere (hp : p ≠ 0) (hq : q ≠ 0) (h : p.Coprime q) (x : OrbitComplement p q) :
    (toTwoSphere hp hq h x : PlaneLine) = ‖orbitEquation x‖⁻¹ • orbitEquation x :=
  coe_normalizeToSphere_apply _ _ _ x

instance : Nontrivial PlaneLine :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_planeLine]; norm_num)

/-- **The degree of a map `S² → S²` homotopic to a suspended power map**: if `f(w, t)` is a
nonnegative multiple of `(e((√2 w)ⁿ), t)`, where `n ≥ 1` and `e` is a complex isometry of `ℂ`, then
`f` has degree `n`. -/
theorem sphereDegree_eq_of_powerMap {n : ℕ} (hn : n ≠ 0) (e : ℂ ≃ₗᵢ[ℂ] ℂ)
    (f : C(sphere (0 : PlaneLine) 1, sphere (0 : PlaneLine) 1))
    (hf : ∀ x, ∃ r : ℝ, 0 ≤ r ∧
      (f x).1 = r • WithLp.toLp 2 (e (((√2 : ℝ) * x.1.fst : ℂ) ^ n), x.1.snd)) :
    f.sphereDegree = n := by
  let P : RadialMap ℂ ℂ := (RadialMap.ofIsometry (realIsometry e)).comp (RadialMap.pow n)
  let g : RadialMap PlaneLine PlaneLine := P.prod (RadialMap.id ℝ)
  have hg : g.sphereMap.sphereDegree = n := by
    rw [← RadialMap.degree_eq_sphereDegree,
      RadialMap.degree_prod_id_real Complex.finrank_real_complex.ge, RadialMap.degree_comp,
      RadialMap.degree_ofIsometry_complex, RadialMap.degree_pow, one_mul]
  rw [← hg]
  refine ContinuousMap.Homotopic.sphereDegree_eq
    (ContinuousMap.homotopic_of_forall_ne_neg fun x hx => ?_)
  obtain ⟨r, hr, hfx⟩ := hf x
  have hx' : r • WithLp.toLp 2 (e (((√2 : ℝ) * x.1.fst : ℂ) ^ n), x.1.snd) = -(g x.1) :=
    hfx.symm.trans (congrArg Subtype.val hx)
  have h1 : r • e (((√2 : ℝ) * x.1.fst : ℂ) ^ n) = -(e (RadialMap.pow n x.1.fst)) :=
    congrArg WithLp.fst hx'
  have h2 : r * x.1.snd = -x.1.snd := congrArg WithLp.snd hx'
  have hs : x.1.snd = 0 := by
    have : (r + 1) * x.1.snd = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by positivity)
  -- the power of `√2 w` is a nonnegative multiple of the value of the radial power map
  obtain ⟨c, hc, hw⟩ : ∃ c : ℝ, 0 ≤ c ∧
      ((√2 : ℝ) * x.1.fst : ℂ) ^ n = c • RadialMap.pow n x.1.fst := by
    rcases eq_zero_or_exists_eq_smul_coe_sphere x.1.fst with h0 | ⟨s, hs', u, hu⟩
    · exact ⟨0, le_rfl, by rw [h0, mul_zero, zero_pow hn, zero_smul]⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine ⟨√2 ^ (k + 1) * s ^ k, by positivity, ?_⟩
      have h3 := RadialMap.pow_coe ((k + 1 : ℕ) : ℤ) (⟨u, u.2⟩ : Circle)
      rw [zpow_natCast] at h3
      rw [hu, RadialMap.map_smul _ hs'.le]
      refine Eq.trans ?_ (congrArg (fun z : ℂ => (√2 ^ (k + 1) * s ^ k) • s • z) h3.symm)
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Nat.succ_eq_add_one]
      ring
  have hz : x.1.fst = 0 := by
    have h3 : (r * c + 1) • e (RadialMap.pow n x.1.fst) = 0 := by
      have h4 : e (c • RadialMap.pow n x.1.fst) = c • e (RadialMap.pow n x.1.fst) :=
        (realIsometry e).map_smul _ _
      rw [hw, h4, smul_smul] at h1
      rw [add_smul, one_smul, h1, neg_add_cancel]
    have h5 := (smul_eq_zero.1 h3).resolve_left (by positivity)
    exact (RadialMap.pow_eq_zero_iff _ _).1 (e.map_eq_zero_iff.1 h5)
  have := norm_sq_planeLine x
  rw [hs, hz, norm_zero, norm_zero] at this
  norm_num at this

variable (hp : p ≠ 0) (hq : q ≠ 0) (h : p.Coprime q)

/-- The restriction of `H` to the sphere `{w₂ = 0}` has the degree `q`. -/
theorem sphereDegree_firstSphere :
    ((toTwoSphere hp hq h).comp (firstSphere p q)).sphereDegree = q := by
  refine sphereDegree_eq_of_powerMap hq (LinearIsometryEquiv.refl ℂ ℂ) _ fun x =>
    ⟨‖orbitEquation (firstSphere p q x)‖⁻¹, inv_nonneg.2 (norm_nonneg _), ?_⟩
  refine (coe_toTwoSphere hp hq h _).trans (congrArg (fun v : PlaneLine =>
    ‖orbitEquation (firstSphere p q x)‖⁻¹ • v) (congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)))
  change ((√2 : ℝ) * x.1.fst : ℂ) ^ q - ((√2 : ℝ) * 0 : ℂ) ^ p = _
  rw [mul_zero, zero_pow hp, sub_zero]
  rfl

/-- The restriction of `H` to the sphere `{w₁ = 0}` has the degree `p`. -/
theorem sphereDegree_secondSphere :
    ((toTwoSphere hp hq h).comp (secondSphere p q)).sphereDegree = p := by
  refine sphereDegree_eq_of_powerMap hp (LinearIsometryEquiv.neg ℂ) _ fun x =>
    ⟨‖orbitEquation (secondSphere p q x)‖⁻¹, inv_nonneg.2 (norm_nonneg _), ?_⟩
  refine (coe_toTwoSphere hp hq h _).trans (congrArg (fun v : PlaneLine =>
    ‖orbitEquation (secondSphere p q x)‖⁻¹ • v) (congrArg (WithLp.toLp 2) (Prod.ext ?_ rfl)))
  change ((√2 : ℝ) * 0 : ℂ) ^ q - ((√2 : ℝ) * x.1.fst : ℂ) ^ p = _
  rw [mul_zero, zero_pow hq, zero_sub]
  rfl

include h in
/-- **`H` is an isomorphism in integral homology.** -/
theorem isIso_singularHomology_toTwoSphere (i : ℕ) :
    IsIso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (toTwoSphere hp hq h))) := by
  have hd : IsCoprime ((toTwoSphere hp hq h).comp (firstSphere p q)).sphereDegree
      ((toTwoSphere hp hq h).comp (secondSphere p q)).sphereDegree := by
    rw [sphereDegree_firstSphere, sphereDegree_secondSphere]
    exact (Nat.isCoprime_iff_coprime.2 h).symm
  let k' : Circle → WeightedSphere p q := fun z => z • base p q
  let k : sphere (0 : ℂ) 1 → sphere (0 : PlanePlaneLine) 1 := k'
  have hk' : Continuous k' := continuous_id.smul continuous_const
  have hki' : Function.Injective k' := injective_smul_base h
  exact isIso_singularHomology_of_isCoprime_sphereDegree (E := ℂ) (F := PlanePlaneLine)
    (W := PlaneLine) (h := k) (m := 1)
    (by rw [finrank_planePlaneLine, Complex.finrank_real_complex]) hk' hki' finrank_planeLine
    (toTwoSphere hp hq h) (firstSphere p q) (secondSphere p q) hd i

/-! ### Cohomology -/

open Cech

/-- **`H` is an isomorphism in Čech cohomology** with coefficients in every abelian group. -/
theorem isIso_cohomologyMap_toTwoSphere (M : ModuleCat.{0} ℤ) (i : ℕ) :
    IsIso (Cech.cohomologyMap (G := PUnit.{1}) .rel M i (toTwoSphere hp hq h).continuous
      (fun _ _ => rfl) (empty_subset ((toTwoSphere hp hq h) ⁻¹' ∅))) := by
  have : Fact (finrank ℝ PlanePlaneLine = 4 + 1) := ⟨finrank_planePlaneLine⟩
  have : Fact (finrank ℝ PlaneLine = 2 + 1) := ⟨finrank_planeLine⟩
  let W' : Set (WeightedSphere p q) := (MulAction.orbit Circle (base p q))ᶜ
  let W : Set (sphere (0 : PlanePlaneLine) 1) := W'
  have hW' : IsOpen W' := isOpen_compl_orbit
  have hW : IsOpen W := hW'
  exact isIso_cohomologyMap_of_isIso_singularHomology (toTwoSphere hp hq h) M
    (fun j => isIso_cechToSingular_of_chartedSpace_of_isOpen (R := ℤ) (M := M)
      (E := EuclideanSpace ℝ (Fin 4)) (W := W) hW j)
    (fun j => isIso_cechToSingular_of_chartedSpace (R := ℤ) (M := M)
      (E := EuclideanSpace ℝ (Fin 2)) (X := sphere (0 : PlaneLine) 1) j)
    (isIso_singularHomology_toTwoSphere hp hq h) i

include hp hq h in
/-- **The complement of the orbit has the integral cohomology of `S²`.** -/
theorem _root_.TopComb.isIntCohomologySphere_orbitComplement :
    IsIntCohomologySphere (OrbitComplement p q) 2 := fun i => by
  have := isIso_cohomologyMap_toTwoSphere hp hq h intCoeff.{0} i
  exact ⟨(asIso (Cech.cohomologyMap (G := PUnit.{1}) .rel intCoeff.{0} i
    (toTwoSphere hp hq h).continuous (fun _ _ => rfl)
      (empty_subset ((toTwoSphere hp hq h) ⁻¹' ∅)))).toLinearEquiv.symm.trans
    (isIntCohomologySphere_sphere two_ne_zero finrank_planeLine i).some⟩

theorem bijective_intPull_toTwoSphere (i : ℕ) :
    Function.Bijective (intPull (toTwoSphere hp hq h) i) := by
  have := isIso_cohomologyMap_toTwoSphere hp hq h intCoeff.{0} i
  exact ConcreteCategory.bijective_of_isIso (Cech.cohomologyMap (G := PUnit.{1}) .rel intCoeff.{0} i
    (toTwoSphere hp hq h).continuous (fun _ _ => rfl) (empty_subset ((toTwoSphere hp hq h) ⁻¹' ∅)))

include hp hq h in
/-- **The degrees of the two spheres.** For relatively prime `p, q ≥ 1` there are isomorphisms
`φ : Ȟ²(X; ℤ) ≅ ℤ` and `ψ : Ȟ²(S²; ℤ) ≅ ℤ` for which the inclusions of `S² = {w₂ = 0}` and
`S² = {w₁ = 0}` are the multiplications by `q` and by `p`. -/
theorem exists_degree_spheres :
    ∃ (φ : IntCohomology (OrbitComplement p q) 2 ≃+ ℤ)
      (ψ : IntCohomology (sphere (0 : PlaneLine) 1) 2 ≃+ ℤ),
      (∀ x, ψ (intPull (firstSphere p q) 2 x) = q * φ x) ∧
        ∀ x, ψ (intPull (secondSphere p q) 2 x) = p * φ x := by
  let ψ : IntCohomology (sphere (0 : PlaneLine) 1) 2 ≃+ ℤ :=
    ((isIntCohomologySphere_sphere two_ne_zero finrank_planeLine 2).some.trans
      (LinearEquiv.funUnique (Fin 1) ℤ ℤ)).toAddEquiv
  let H := AddEquiv.ofBijective _ (bijective_intPull_toTwoSphere hp hq h 2)
  have key (f : C(sphere (0 : PlaneLine) 1, OrbitComplement p q)) (n : ℕ)
      (hf : ((toTwoSphere hp hq h).comp f).sphereDegree = n)
      (x : IntCohomology (OrbitComplement p q) 2) : ψ (intPull f 2 x) = n * ψ (H.symm x) := by
    obtain ⟨y, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    change ψ (intPull f 2 (intPull (toTwoSphere hp hq h) 2 y)) = _
    rw [← intPull_comp, intPull_eq_sphereDegree_smul (n := 0) finrank_planeLine, hf, map_zsmul,
      smul_eq_mul]
  exact ⟨H.symm.trans ψ, ψ, key _ q (sphereDegree_firstSphere hp hq h),
    key _ p (sphereDegree_secondSphere hp hq h)⟩

end OrbitComplement

open OrbitComplement Cech

/-- **The fixed point sets of `ℤ_p` and `ℤ_q` on the complement of the orbit are 2-spheres**, for
relatively prime `p, q ≥ 2`. -/
theorem nonempty_fixedPoints_orbitComplement (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p.Coprime q) :
    Nonempty (MulAction.fixedPoints (circleRoots p) (OrbitComplement p q) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      Nonempty (MulAction.fixedPoints (circleRoots q) (OrbitComplement p q) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have e : sphere (0 : PlaneLine) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    sphereHomeomorphOfFinrankEq (by rw [finrank_planeLine, finrank_euclideanSpace_fin])
  exact ⟨⟨(homeomorphRangeEq _ (firstSphere p q).continuous injective_firstSphere
      (range_firstSphere hp h)).symm.trans e⟩,
    ⟨(homeomorphRangeEq _ (secondSphere p q).continuous injective_secondSphere
      (range_secondSphere hq h)).symm.trans e⟩⟩

/-- **The degrees of the inclusions of the fixed point sets.** For relatively prime `p, q ≥ 2` there
are isomorphisms of `Ȟ²(·; ℤ)` of the complement `X` of the orbit, of `F(ℤ_p, X)` and of `F(ℤ_q, X)`
with `ℤ` for which the restrictions `Ȟ²(X; ℤ) → Ȟ²(F(ℤ_p, X); ℤ)` and
`Ȟ²(X; ℤ) → Ȟ²(F(ℤ_q, X); ℤ)` are the multiplications by `q` and by `p`. -/
theorem exists_degree_orbitComplement (hp : 2 ≤ p) (hq : 2 ≤ q) (h : p.Coprime q) :
    ∃ (φ : IntCohomology (OrbitComplement p q) 2 ≃+ ℤ)
      (ψ₁ : IntCohomology (MulAction.fixedPoints (circleRoots p) (OrbitComplement p q)) 2 ≃+ ℤ)
      (ψ₂ : IntCohomology (MulAction.fixedPoints (circleRoots q) (OrbitComplement p q)) 2 ≃+ ℤ),
      (∀ x, ψ₁ (intPull ⟨Subtype.val, continuous_subtype_val⟩ 2 x) = q * φ x) ∧
        ∀ x, ψ₂ (intPull ⟨Subtype.val, continuous_subtype_val⟩ 2 x) = p * φ x := by
  obtain ⟨φ, ψ, h1, h2⟩ := exists_degree_spheres (by omega) (by omega) h
  let e₁ := homeomorphRangeEq _ (firstSphere p q).continuous injective_firstSphere
    (range_firstSphere hp h)
  let e₂ := homeomorphRangeEq _ (secondSphere p q).continuous injective_secondSphere
    (range_secondSphere hq h)
  refine ⟨φ, (intCohomologyEquiv e₁ 2).symm.trans ψ,
    (intCohomologyEquiv e₂ 2).symm.trans ψ, fun x => ?_, fun x => ?_⟩
  · refine (congrArg ψ ((intCohomologyEquiv_symm_apply _ 2 _).trans
      (intPull_comp _ _ 2 x).symm)).trans ?_
    exact h1 x
  · refine (congrArg ψ ((intCohomologyEquiv_symm_apply _ 2 _).trans
      (intPull_comp _ _ 2 x).symm)).trans ?_
    exact h2 x

end TopComb
