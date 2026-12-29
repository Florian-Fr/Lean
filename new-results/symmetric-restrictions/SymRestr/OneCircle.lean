module

public import SymRestr.TorusLower
public import SymRestr.Fields
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthogonal complex structures and circles

An orthogonal complex structure on a Euclidean space `V` is an orthogonal map `J` with `J² = -1`.
The maps `e^{tJ} = cos t + (sin t) J` form a circle of isometries of `V`.

* `SymRestr.IsOrthogonalComplexStructure J`: `J` is an orthogonal complex structure;
* `SymRestr.expCircle_apply`: `e^{tJ} y = (cos t) y + (sin t) J y`;
* `SymRestr.stdComplexStructure r`: the structure `J₀` of `ℂʳ`, the multiplication by `i`;
* `SymRestr.circleGroup r`: the circle `{e^{tJ₀}}` as a group of isometries of `ℂʳ`;
* `SymRestr.exists_adapted_isometry`: for every orthogonal complex structure `J` on a space `V` of
  dimension `2r` there is an isometry `ℂʳ → V` that carries `J₀` to `J`;
* `SymRestr.hasCommonRestriction_circle_iff`: forms on `E` have a common symmetric restriction for
  the circle if and only if there are a `2r`-dimensional subspace `V` and an orthogonal complex
  structure `J` on `V` such that the forms are invariant under `e^{tJ}` on `V`.
-/

@[expose] public section

noncomputable section

open Set Module NormedSpace

namespace SymRestr

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An **orthogonal complex structure** on a Euclidean space `V`: an orthogonal map `J` with
`J² = -1`. -/
structure IsOrthogonalComplexStructure (J : V →L[ℝ] V) : Prop where
  norm_map : ∀ y, ‖J y‖ = ‖y‖
  sq_eq : ∀ y, J (J y) = -y

/-- The map `e^{tJ}`. -/
def expCircle (J : V →L[ℝ] V) (t : ℝ) : V →L[ℝ] V := exp (t • J)

namespace IsOrthogonalComplexStructure

variable {J : V →L[ℝ] V} (hJ : IsOrthogonalComplexStructure J)
include hJ

theorem inner_map_map (x y : V) : inner ℝ (J x) (J y) = inner ℝ x y :=
  (⟨J.toLinearMap, hJ.norm_map⟩ : V →ₗᵢ[ℝ] V).inner_map_map x y

theorem inner_map_left (x y : V) : inner ℝ (J x) y = -inner ℝ x (J y) := by
  rw [← hJ.inner_map_map (J x) y, hJ.sq_eq, inner_neg_left]

theorem inner_map_self (x : V) : inner ℝ (J x) x = 0 := by
  have h := hJ.inner_map_left x x
  rw [real_inner_comm] at h
  rw [real_inner_comm]
  linarith

/-- The circle `e^{tJ}` consists of the maps `cos t + (sin t) J`. -/
theorem expCircle_apply [FiniteDimensional ℝ V] (t : ℝ) (y : V) :
    expCircle J t y = Real.cos t • y + Real.sin t • J y := by
  have hJ2 : J * J = -1 := ContinuousLinearMap.ext hJ.sq_eq
  let φ : ℂ →ₐ[ℝ] V →L[ℝ] V := Complex.lift ⟨J, hJ2⟩
  have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : NormedAlgebra ℚ (V →L[ℝ] V) := .restrictScalars ℚ ℝ _
  have h : φ (exp (t * Complex.I)) = exp (φ (t * Complex.I)) :=
    map_exp φ.toRingHom hφ (t * Complex.I)
  have h1 : φ (t * Complex.I) = t • J := by simp [φ]
  have h2 : φ (Complex.exp (t * Complex.I)) y = Real.cos t • y + Real.sin t • J y := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [φ, Algebra.algebraMap_eq_smul_one, -Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [expCircle, ← h1, ← h, ← Complex.exp_eq_exp_ℂ, h2]

theorem expCircle_pi_div_two [FiniteDimensional ℝ V] (y : V) :
    expCircle J (Real.pi / 2) y = J y := by
  simp [hJ.expCircle_apply]

end IsOrthogonalComplexStructure

/-! ### The standard structure -/

variable {r : ℕ}

/-- The orthogonal complex structure `J₀` of `ℂʳ = ℝ^{2r}`, the multiplication by `i`. -/
def stdComplexStructure (r : ℕ) : CSpace r →L[ℝ] CSpace r :=
  (Complex.I • ContinuousLinearMap.id ℂ (CSpace r)).restrictScalars ℝ

@[simp] theorem stdComplexStructure_apply (z : CSpace r) :
    stdComplexStructure r z = Complex.I • z := rfl

theorem isOrthogonalComplexStructure_std (r : ℕ) :
    IsOrthogonalComplexStructure (stdComplexStructure r) where
  norm_map y := by simp [norm_smul]
  sq_eq y := by simp [smul_smul]

/-- The multiplications of `ℂʳ` by complex numbers of absolute value `1`. -/
def circleRotation (r : ℕ) : Circle →* (CSpace r ≃ₗᵢ[ℝ] CSpace r) :=
  (torusRotation r).comp (Pi.constMonoidHom (Fin r) Circle)

@[simp] theorem circleRotation_apply (c : Circle) (z : CSpace r) (j : Fin r) :
    circleRotation r c z j = c * z j := torusRotation_apply _ _ _

/-- The circle `{e^{tJ₀}}` as a group of linear isometries of `ℂʳ`. -/
def circleGroup (r : ℕ) : Subgroup (CSpace r ≃ₗᵢ[ℝ] CSpace r) := (circleRotation r).range

theorem circleGroup_le (r : ℕ) : circleGroup r ≤ torusGroup r := by
  rintro _ ⟨c, rfl⟩
  exact ⟨fun _ => c, rfl⟩

theorem expCircle_stdComplexStructure (t : ℝ) (z : CSpace r) :
    expCircle (stdComplexStructure r) t z = circleRotation r (Circle.exp t) z := by
  rw [(isOrthogonalComplexStructure_std r).expCircle_apply]
  ext j
  rw [circleRotation_apply, Circle.coe_exp, Complex.exp_mul_I]
  simp
  ring

/-- A form on `ℂʳ` is invariant under the circle group if and only if it is invariant under all
`e^{tJ₀}`. -/
theorem isInvariant_circle_iff {d : ℕ} {Q : Form (CSpace r) d} :
    IsInvariant (circleGroup r) Q ↔ ∀ (t : ℝ) (z : CSpace r),
      Q (expCircle (stdComplexStructure r) t z) = Q z := by
  simp only [expCircle_stdComplexStructure]
  constructor
  · intro h t
    exact h _ ⟨_, rfl⟩
  · rintro h _ ⟨c, rfl⟩ z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective c
    exact h t z

/-! ### Every orthogonal complex structure is isomorphic to the standard one -/

/-- The complex inner product space given by an orthogonal complex structure. -/
theorem IsOrthogonalComplexStructure.exists_isometry [FiniteDimensional ℝ V] {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (hV : finrank ℝ V = 2 * r) :
    ∃ g : CSpace r ≃ₗᵢ[ℝ] V, ∀ z, g (stdComplexStructure r z) = J (g z) := by
  have hJ2 : J * J = -1 := ContinuousLinearMap.ext hJ.sq_eq
  let φ : ℂ →ₐ[ℝ] V →L[ℝ] V := Complex.lift ⟨J, hJ2⟩
  have hφ (c : ℂ) (y : V) : φ c y = c.re • y + c.im • J y := by
    simp [φ, Algebra.algebraMap_eq_smul_one]
  let : Module ℂ V := Module.compHom V φ.toRingHom
  have hsmul (c : ℂ) (y : V) : c • y = c.re • y + c.im • J y := hφ c y
  have : IsScalarTower ℝ ℂ V := ⟨fun a c y => by
    simp [hsmul, smul_smul]⟩
  let : InnerProductSpace ℂ V :=
    { norm_smul_le := fun c y => by
        refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_)
        rw [hsmul, norm_add_sq_real, mul_pow, Complex.sq_norm, Complex.normSq_apply,
          inner_smul_left, inner_smul_right, real_inner_comm, hJ.inner_map_self, norm_smul,
          norm_smul, hJ.norm_map, mul_pow, mul_pow]
        simp
        ring
      inner := fun x y => ⟨inner ℝ x y, inner ℝ (J x) y⟩
      norm_sq_eq_re_inner := fun x => (real_inner_self_eq_norm_sq x).symm
      conj_inner_symm := fun x y => by
        apply Complex.ext
        · exact real_inner_comm x y
        · change -inner ℝ (J y) x = inner ℝ (J x) y
          rw [hJ.inner_map_left, neg_neg, real_inner_comm]
      add_left := fun x y z => by
        apply Complex.ext
        · exact inner_add_left x y z
        · change inner ℝ (J (x + y)) z = inner ℝ (J x) z + inner ℝ (J y) z
          rw [map_add, inner_add_left]
      smul_left := fun x y c => by
        apply Complex.ext
        · change inner ℝ (c • x) y = _
          rw [hsmul, inner_add_left, inner_smul_left, inner_smul_left]
          simp
        · change inner ℝ (J (c • x)) y = _
          rw [hsmul, map_add, map_smul, map_smul, hJ.sq_eq, inner_add_left, inner_smul_left,
            inner_smul_left, inner_neg_left]
          simp }
  have hdim : finrank ℂ V = r := by
    have h := finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, hV] at h
    omega
  have : FiniteDimensional ℂ V := FiniteDimensional.right ℝ ℂ V
  let b := (stdOrthonormalBasis ℂ V).reindex (finCongr hdim)
  let g : CSpace r ≃ₗᵢ[ℂ] V := b.repr.symm
  let g' : CSpace r ≃ₗᵢ[ℝ] V :=
    { toLinearEquiv := g.toLinearEquiv.restrictScalars ℝ
      norm_map' := g.norm_map }
  refine ⟨g', fun z => ?_⟩
  refine (g.map_smul Complex.I z).trans ?_
  rw [hsmul]
  simp
  rfl

/-- An isometry carries `J₀` to an orthogonal complex structure. -/
theorem exists_complexStructure (g : CSpace r ≃ₗᵢ[ℝ] V) : ∃ J : V →L[ℝ] V,
    IsOrthogonalComplexStructure J ∧ ∀ z, g (stdComplexStructure r z) = J (g z) := by
  let G := g.toContinuousLinearEquiv
  refine ⟨G.toContinuousLinearMap ∘L stdComplexStructure r ∘L G.symm.toContinuousLinearMap,
    ⟨fun y => ?_, fun y => ?_⟩, fun z => ?_⟩
  · change ‖g (stdComplexStructure r (g.symm y))‖ = _
    rw [g.norm_map, (isOrthogonalComplexStructure_std r).norm_map, g.symm.norm_map]
  · change g (stdComplexStructure r (g.symm (g (stdComplexStructure r (g.symm y))))) = _
    rw [g.symm_apply_apply, (isOrthogonalComplexStructure_std r).sq_eq, map_neg, g.apply_symm_apply]
  · change _ = g (stdComplexStructure r (g.symm (g z)))
    rw [g.symm_apply_apply]

/-- An isometry that carries `J₀` to `J` carries `e^{tJ₀}` to `e^{tJ}`. -/
theorem map_expCircle_stdComplexStructure [FiniteDimensional ℝ V] {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) {g : CSpace r ≃ₗᵢ[ℝ] V}
    (hg : ∀ z, g (stdComplexStructure r z) = J (g z)) (t : ℝ) (z : CSpace r) :
    g (expCircle (stdComplexStructure r) t z) = expCircle J t (g z) := by
  rw [hJ.expCircle_apply, (isOrthogonalComplexStructure_std r).expCircle_apply, map_add, map_smul,
    map_smul, hg]

/-! ### Restrictions which are invariant under a circle -/

/-- **Isometries `ℂʳ → E` and pairs `(V, J)`.** Forms `P₁, …, Pₘ` on `E` have a common symmetric
restriction for the circle group of `ℂʳ` if and only if there are a subspace `V` of dimension `2r`
and an orthogonal complex structure `J` on `V` with `Pᵢ(e^{tJ} y) = Pᵢ(y)` for all `i`, all `t` and
all `y ∈ V`. -/
theorem hasCommonRestriction_circle_iff [FiniteDimensional ℝ E] {m : ℕ} {d : Fin m → ℕ}
    {P : ∀ i, Form E (d i)} : HasCommonRestriction (circleGroup r) P ↔
      ∃ (V : Submodule ℝ E) (J : V →L[ℝ] V), finrank ℝ V = 2 * r ∧
        IsOrthogonalComplexStructure J ∧
          ∀ i (t : ℝ) (y : V), P i (expCircle J t y : V) = P i y := by
  constructor
  · rintro ⟨X, hX⟩
    let g := X.equivRange
    obtain ⟨J, hJ, hg⟩ := exists_complexStructure g
    refine ⟨_, J, (LinearMap.finrank_range_of_inj X.injective).trans (finrank_cspace r), hJ,
      fun i t y => ?_⟩
    obtain ⟨z, rfl⟩ := g.surjective y
    rw [← map_expCircle_stdComplexStructure hJ hg]
    exact isInvariant_circle_iff.1 (hX i) t z
  · rintro ⟨V, J, hV, hJ, h⟩
    obtain ⟨g, hg⟩ := hJ.exists_isometry hV
    refine ⟨V.subtypeₗᵢ.comp g.toLinearIsometry, fun i => isInvariant_circle_iff.2 fun t z => ?_⟩
    refine Eq.trans ?_ (h i t (g z))
    rw [← map_expCircle_stdComplexStructure hJ hg]
    rfl

/-- A common symmetric restriction of fields of forms for the circle group of `ℂʳ` gives an oriented
subspace `V` of dimension `2r` and an orthogonal complex structure `J` on `V` such that the forms of
the fields on `V` are invariant under all `e^{tJ}`. -/
theorem FormField.HasCommonRestriction.exists_complexStructure [FiniteDimensional ℝ E] {m : ℕ}
    {d : Fin m → ℕ} {o : Orientation ℝ (CSpace r) (Fin (2 * r))}
    {P : ∀ i, FormField E (2 * r) (d i)}
    (h : FormField.HasCommonRestriction (circleGroup r) (finrank_cspace r) o P) :
    ∃ (V : OrientedSubspace E (2 * r)) (J : V.space →L[ℝ] V.space),
      IsOrthogonalComplexStructure J ∧
        ∀ i (t : ℝ) (y : V.space), (P i).form V (expCircle J t y) = (P i).form V y := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨J, hJ, hg⟩ := SymRestr.exists_complexStructure X.equivRange
  refine ⟨.image (finrank_cspace r) o X, J, hJ, fun i t y => ?_⟩
  obtain ⟨z, rfl⟩ := X.equivRange.surjective y
  have h1 := map_expCircle_stdComplexStructure hJ hg t z
  refine (congrArg ((P i).form (.image (finrank_cspace r) o X)) h1.symm).trans ?_
  exact isInvariant_circle_iff.1 (hX i) t z

/-! ### Quadratic forms -/

/-- A quadratic form is given by a symmetric bilinear form. -/
theorem exists_bilin (Q : Form V 2) : ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
    (∀ x y, B x y = B y x) ∧ ∀ y, Q y = B y y := by
  obtain ⟨M, hM⟩ := mem_formSpace_iff.1 Q.2
  have hv (x y : V) : (![x, y] : Fin 2 → V) = Function.update ![x, 0] 1 y := by
    ext i; fin_cases i <;> simp
  have hw (x y : V) : (![x, y] : Fin 2 → V) = Function.update ![0, y] 0 x := by
    ext i; fin_cases i <;> simp
  have hr (x y y' : V) : M ![x, y + y'] = M ![x, y] + M ![x, y'] := by
    rw [hv, hv x y, hv x y', M.map_update_add]
  have hl (x x' y : V) : M ![x + x', y] = M ![x, y] + M ![x', y] := by
    rw [hw, hw x y, hw x' y, M.map_update_add]
  have hr' (c : ℝ) (x y : V) : M ![x, c • y] = c * M ![x, y] := by
    rw [hv, hv x y, M.map_update_smul, smul_eq_mul]
  have hl' (c : ℝ) (x y : V) : M ![c • x, y] = c * M ![x, y] := by
    rw [hw, hw x y, M.map_update_smul, smul_eq_mul]
  refine ⟨LinearMap.mk₂ ℝ (fun x y => (M ![x, y] + M ![y, x]) / 2) ?_ ?_ ?_ ?_, fun x y => ?_,
    fun y => ?_⟩
  · intro x x' y
    rw [hl, hr]
    ring
  · intro c x y
    rw [hl', hr', smul_eq_mul]
    ring
  · intro x y y'
    rw [hr, hl]
    ring
  · intro c x y
    rw [hr', hl', smul_eq_mul]
    ring
  · simp [add_comm]
  · have h : (fun _ => y : Fin 2 → V) = ![y, y] := by
      ext i; fin_cases i <;> rfl
    rw [LinearMap.mk₂_apply, hM, h, add_self_div_two]

/-- A quadratic form `q` satisfies `q(Jy) = q(y)` for all `y` if and only if it is invariant under
the circle `{e^{tJ}}`. -/
theorem quadratic_invariant_iff [FiniteDimensional ℝ V] {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (q : Form V 2) :
    (∀ (t : ℝ) (y : V), q (expCircle J t y) = q y) ↔ ∀ y, q (J y) = q y := by
  constructor
  · intro h y
    rw [← hJ.expCircle_pi_div_two, h]
  · intro h t y
    obtain ⟨B, hB, hq⟩ := exists_bilin q
    have h1 := h (y + J y)
    have h2 := h y
    rw [hJ.expCircle_apply]
    simp only [hq, map_add, hJ.sq_eq, map_neg, map_smul, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [hB (J y) y] at h1 ⊢
    rw [h2] at h1 ⊢
    have h3 : B y (J y) = 0 := by linarith
    rw [h3]
    linear_combination B y y * Real.cos_sq_add_sin_sq t

/-! ### Isotropic subspaces of `ℂⁿ` -/

section Dictionary

open ComplexConjugate

variable {n : ℕ}

local notation "ℝ^[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "ℂ^[" n "]" => EuclideanSpace ℂ (Fin n)

/-- The inclusion `ℝⁿ ⊆ ℂⁿ`. -/
def ofRealVec : ℝ^[n] →ₗ[ℝ] ℂ^[n] where
  toFun y := WithLp.toLp 2 fun k => (y k : ℂ)
  map_add' x y := by ext k; simp
  map_smul' c y := by ext k; simp

@[simp] theorem ofRealVec_apply (y : ℝ^[n]) (k : Fin n) : ofRealVec y k = y k := rfl

/-- The real part of a vector of `ℂⁿ`. -/
def reVec : ℂ^[n] →ₗ[ℝ] ℝ^[n] where
  toFun z := WithLp.toLp 2 fun k => (z k).re
  map_add' x y := by ext k; simp
  map_smul' c y := by ext k; simp

@[simp] theorem reVec_apply (z : ℂ^[n]) (k : Fin n) : reVec z k = (z k).re := rfl

/-- The imaginary part of a vector of `ℂⁿ`. -/
def imVec : ℂ^[n] →ₗ[ℝ] ℝ^[n] where
  toFun z := WithLp.toLp 2 fun k => (z k).im
  map_add' x y := by ext k; simp
  map_smul' c y := by ext k; simp

@[simp] theorem imVec_apply (z : ℂ^[n]) (k : Fin n) : imVec z k = (z k).im := rfl

/-- The complex conjugation of `ℂⁿ`. -/
def conjVec : ℂ^[n] →ₛₗ[starRingEnd ℂ] ℂ^[n] where
  toFun z := WithLp.toLp 2 fun k => conj (z k)
  map_add' x y := by ext k; simp
  map_smul' c y := by ext k; simp

@[simp] theorem conjVec_apply (z : ℂ^[n]) (k : Fin n) : conjVec z k = conj (z k) := rfl

theorem vec_ext {z w : ℂ^[n]} (h1 : reVec z = reVec w) (h2 : imVec z = imVec w) : z = w := by
  ext k
  exact Complex.ext (congrArg (fun y : ℝ^[n] => y k) h1) (congrArg (fun y : ℝ^[n] => y k) h2)

@[simp] theorem reVec_ofRealVec (y : ℝ^[n]) : reVec (ofRealVec y) = y := by ext k; simp

@[simp] theorem imVec_ofRealVec (y : ℝ^[n]) : imVec (ofRealVec y) = 0 := by ext k; simp

@[simp] theorem reVec_conjVec (z : ℂ^[n]) : reVec (conjVec z) = reVec z := by ext k; simp

@[simp] theorem imVec_conjVec (z : ℂ^[n]) : imVec (conjVec z) = -imVec z := by ext k; simp

theorem conjVec_conjVec (z : ℂ^[n]) : conjVec (conjVec z) = z := by ext k; simp

theorem reVec_smul (c : ℂ) (z : ℂ^[n]) : reVec (c • z) = c.re • reVec z - c.im • imVec z := by
  ext k; simp

theorem imVec_smul (c : ℂ) (z : ℂ^[n]) : imVec (c • z) = c.re • imVec z + c.im • reVec z := by
  ext k; simp

/-- The complexification `V ⊗ ℂ = V ⊕ iV ⊆ ℂⁿ` of a real subspace `V ⊆ ℝⁿ`. -/
def complexification (V : Submodule ℝ ℝ^[n]) : Submodule ℂ ℂ^[n] where
  carrier := {z | reVec z ∈ V ∧ imVec z ∈ V}
  add_mem' hz hw := ⟨by rw [map_add]; exact V.add_mem hz.1 hw.1,
    by rw [map_add]; exact V.add_mem hz.2 hw.2⟩
  zero_mem' := by simp
  smul_mem' c z hz := ⟨by
      rw [reVec_smul]; exact V.sub_mem (V.smul_mem _ hz.1) (V.smul_mem _ hz.2), by
      rw [imVec_smul]; exact V.add_mem (V.smul_mem _ hz.2) (V.smul_mem _ hz.1)⟩

theorem mem_complexification {V : Submodule ℝ ℝ^[n]} {z : ℂ^[n]} :
    z ∈ complexification V ↔ reVec z ∈ V ∧ imVec z ∈ V := Iff.rfl

/-- The complexification of `V` is the complex subspace spanned by `V`. -/
theorem complexification_eq_span (V : Submodule ℝ ℝ^[n]) :
    complexification V = Submodule.span ℂ (ofRealVec '' (V : Set ℝ^[n])) := by
  apply le_antisymm
  · rintro z ⟨h1, h2⟩
    have : z = ofRealVec (reVec z) + Complex.I • ofRealVec (imVec z) :=
      vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])
    rw [this]
    exact add_mem (Submodule.subset_span ⟨_, h1, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h2, rfl⟩))
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨by rwa [reVec_ofRealVec], by rw [imVec_ofRealVec]; exact V.zero_mem⟩

theorem complexification_injective :
    Function.Injective (complexification : Submodule ℝ ℝ^[n] → Submodule ℂ ℂ^[n]) := by
  intro V W h
  ext y
  have := congrArg (ofRealVec y ∈ ·) h
  simpa [mem_complexification] using this

/-- The complex linear extension `J(a + ib) = Ja + iJb` of a map `J` of `V`. -/
def complexifyMap {V : Submodule ℝ ℝ^[n]} (J : V →L[ℝ] V) (z : complexification V) : ℂ^[n] :=
  ofRealVec (J ⟨reVec z, z.2.1⟩) + Complex.I • ofRealVec (J ⟨imVec z, z.2.2⟩)

/-- The subspace `Λ` of `ℂⁿ` and the pair `(V, J)` correspond to each other: `Λ + Λ̄` is the
complexification of `V`, and the complex linear extension of `J` is `i` on `Λ` and `-i` on `Λ̄`. -/
structure Corresponds (Λ : Submodule ℂ ℂ^[n]) (V : Submodule ℝ ℝ^[n]) (J : V →L[ℝ] V) : Prop where
  sup_eq : Λ ⊔ Λ.map conjVec = complexification V
  map_eq : ∀ z : complexification V, (z : ℂ^[n]) ∈ Λ → complexifyMap J z = Complex.I • (z : ℂ^[n])
  map_conj_eq : ∀ z : complexification V, (z : ℂ^[n]) ∈ Λ.map conjVec →
    complexifyMap J z = -Complex.I • (z : ℂ^[n])

/-- The quadratic form `q₀(z) = ∑ z_j²` vanishes on `Λ`. -/
def IsIsotropic (Λ : Submodule ℂ ℂ^[n]) : Prop := ∀ z ∈ Λ, ∑ k, z k ^ 2 = 0

theorem sum_sq_eq (z : ℂ^[n]) : ∑ k, z k ^ 2 =
    ((‖reVec z‖ ^ 2 - ‖imVec z‖ ^ 2 : ℝ) : ℂ) + (2 * inner ℝ (reVec z) (imVec z) : ℝ) *
      Complex.I := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  apply Complex.ext
  · simp [sq]
  · simp [sq]
    ring

theorem sum_sq_eq_zero_iff (z : ℂ^[n]) :
    ∑ k, z k ^ 2 = 0 ↔ ‖reVec z‖ = ‖imVec z‖ ∧ inner ℝ (reVec z) (imVec z) = 0 := by
  rw [sum_sq_eq, ← Complex.mk_eq_add_mul_I, Complex.ext_iff]
  simp [sub_eq_zero]

/-- **Lemma 4.1, first part.** If `q₀` vanishes on `Λ`, then `Λ ∩ Λ̄ = 0`. -/
theorem lemma_4_1_disjoint {Λ : Submodule ℂ ℂ^[n]} (hΛ : IsIsotropic Λ) :
    Disjoint Λ (Λ.map conjVec) := by
  rw [Submodule.disjoint_def]
  rintro _ hz ⟨w, hw, rfl⟩
  have h1 := (sum_sq_eq_zero_iff _).1 (hΛ _ (Λ.add_mem hz hw))
  have h2 : imVec (conjVec w + w) = 0 := by simp
  have h3 := (sum_sq_eq_zero_iff _).1 (hΛ _ hw)
  have h4 : reVec w = 0 := by
    have h5 : reVec (conjVec w + w) = (2 : ℝ) • reVec w := by simp [two_smul]
    rw [h2, h5, norm_zero, norm_smul] at h1
    simpa using h1.1
  have h5 : imVec w = 0 := by
    rw [h4, norm_zero] at h3
    exact norm_eq_zero.1 h3.1.symm
  exact vec_ext (by simp [h4]) (by simp [h5])

section Pair

variable {V : Submodule ℝ ℝ^[n]} {J : V →L[ℝ] V}

theorem complexifyMap_eq_smul_iff (hJ : IsOrthogonalComplexStructure J) (z : complexification V) :
    complexifyMap J z = Complex.I • (z : ℂ^[n]) ↔
      (J ⟨reVec z, z.2.1⟩ : ℝ^[n]) = -imVec (z : ℂ^[n]) := by
  constructor
  · intro h
    have := congrArg reVec h
    simpa [complexifyMap, reVec_smul] using this
  · intro h
    have h1 : J ⟨reVec z, z.2.1⟩ = -⟨imVec z, z.2.2⟩ := Subtype.ext h
    have h2 : J ⟨imVec z, z.2.2⟩ = ⟨reVec z, z.2.1⟩ := by
      rw [← neg_neg (⟨imVec z, z.2.2⟩ : V), ← h1, map_neg, hJ.sq_eq, neg_neg]
    rw [complexifyMap, h1, h2]
    exact vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])

/-- The complex subspace `Λ = {y - iJy : y ∈ V}` of `ℂⁿ`. -/
def graphSubspace (hJ : IsOrthogonalComplexStructure J) : Submodule ℂ ℂ^[n] where
  carrier := {z | ∃ y : V, z = ofRealVec y - Complex.I • ofRealVec (J y)}
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    refine ⟨x + y, ?_⟩
    rw [map_add, Submodule.coe_add, Submodule.coe_add, map_add, map_add, smul_add]
    abel
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨y, rfl⟩
    refine ⟨c.re • y + c.im • J y, ?_⟩
    rw [map_add, map_smul, map_smul, hJ.sq_eq]
    refine vec_ext ?_ ?_
    · simp [reVec_smul, imVec_smul]
    · simp [reVec_smul, imVec_smul]
      abel

theorem mem_graphSubspace {hJ : IsOrthogonalComplexStructure J} {z : ℂ^[n]} :
    z ∈ graphSubspace hJ ↔ ∃ y : V, z = ofRealVec y - Complex.I • ofRealVec (J y) := Iff.rfl

theorem isIsotropic_graphSubspace (hJ : IsOrthogonalComplexStructure J) :
    IsIsotropic (graphSubspace hJ) := by
  rintro _ ⟨y, rfl⟩
  rw [sum_sq_eq_zero_iff]
  have h1 := hJ.norm_map y
  have h2 := hJ.inner_map_self y
  rw [real_inner_comm] at h2
  constructor
  · simpa [reVec_smul, imVec_smul] using h1.symm
  · simpa [reVec_smul, imVec_smul] using h2

theorem corresponds_graphSubspace (hJ : IsOrthogonalComplexStructure J) :
    Corresponds (graphSubspace hJ) V J := by
  have hle : graphSubspace hJ ≤ complexification V := by
    rintro _ ⟨y, rfl⟩
    refine ⟨by simp [reVec_smul], ?_⟩
    simp [imVec_smul]
  have hz (y : V) : conjVec (ofRealVec (y : ℝ^[n]) - Complex.I • ofRealVec (J y : ℝ^[n])) =
      ofRealVec (y : ℝ^[n]) + Complex.I • ofRealVec (J y : ℝ^[n]) :=
    vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])
  refine ⟨le_antisymm (sup_le hle ?_) ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := hle hz
    exact ⟨by simpa using this.1, by simpa using this.2⟩
  · intro z hz'
    let a : V := ⟨reVec z, hz'.1⟩
    let b : V := ⟨imVec z, hz'.2⟩
    let u : V := (1 / 2 : ℝ) • (a + J b)
    let v : V := (1 / 2 : ℝ) • (a - J b)
    have hu : ofRealVec u - Complex.I • ofRealVec (J u) ∈ graphSubspace hJ := ⟨u, rfl⟩
    have hv : ofRealVec v - Complex.I • ofRealVec (J v) ∈ graphSubspace hJ := ⟨v, rfl⟩
    have h1 : z = (ofRealVec u - Complex.I • ofRealVec (J u)) +
        conjVec (ofRealVec v - Complex.I • ofRealVec (J v)) := by
      rw [hz]
      refine vec_ext ?_ ?_
      · simp [u, v, a, b, reVec_smul]
        module
      · have h2 : b = -J u + J v := by
          simp only [u, v, map_smul, map_add, map_sub, hJ.sq_eq]
          module
        simpa [imVec_smul] using congrArg Subtype.val h2
    rw [h1]
    exact Submodule.add_mem_sup hu ⟨_, hv, rfl⟩
  · rintro ⟨z, hz'⟩ ⟨y, hy⟩
    simp only at hy
    subst hy
    rw [complexifyMap_eq_smul_iff hJ]
    simp [reVec_smul, imVec_smul]
  · rintro ⟨z, hz'⟩ ⟨_, ⟨y, rfl⟩, hy⟩
    simp only at hy
    subst hy
    rw [complexifyMap]
    refine vec_ext ?_ ?_
    · simp [reVec_smul, imVec_smul]
    · simp [reVec_smul, imVec_smul, hJ.sq_eq]

/-- A subspace `Λ` that corresponds to `(V, J)` is `{y - iJy : y ∈ V}`. -/
theorem Corresponds.eq_graphSubspace {Λ : Submodule ℂ ℂ^[n]} (h : Corresponds Λ V J)
    (hJ : IsOrthogonalComplexStructure J) : Λ = graphSubspace hJ := by
  have h1 : Λ ≤ graphSubspace hJ := by
    intro z hz
    have hz' : z ∈ complexification V := h.sup_eq ▸ Submodule.mem_sup_left hz
    have h2 := (complexifyMap_eq_smul_iff hJ ⟨z, hz'⟩).1 (h.map_eq ⟨z, hz'⟩ hz)
    refine ⟨⟨reVec z, hz'.1⟩, ?_⟩
    rw [h2]
    exact vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])
  refine le_antisymm h1 fun z hz => ?_
  have hz' : z ∈ Λ ⊔ Λ.map conjVec := by
    rw [h.sup_eq, ← (corresponds_graphSubspace hJ).sup_eq]
    exact Submodule.mem_sup_left hz
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz'
  have hw1 : w ∈ graphSubspace hJ := (Submodule.add_mem_iff_right _ (h1 hu)).1 hz
  have hw2 : w ∈ (graphSubspace hJ).map conjVec := Submodule.map_mono h1 hw
  have := Submodule.disjoint_def.1 (lemma_4_1_disjoint (isIsotropic_graphSubspace hJ)) w hw1 hw2
  rwa [this, add_zero]

end Pair

/-- **Lemma 4.1, the pair `(V, J)`.** Let `Λ ⊆ ℂⁿ` be a complex subspace on which `q₀` vanishes.
There are exactly one subspace `V ⊆ ℝⁿ` and one map `J` of `V` such that `Λ + Λ̄` is the
complexification of `V` and `J` is `i` on `Λ` and `-i` on `Λ̄`. The dimension of `V` is twice the
complex dimension of `Λ`, and `J` is an orthogonal complex structure. -/
theorem lemma_4_1 {Λ : Submodule ℂ ℂ^[n]} (hΛ : IsIsotropic Λ) :
    ∃ (V : Submodule ℝ ℝ^[n]) (J : V →L[ℝ] V), Corresponds Λ V J ∧
      finrank ℝ V = 2 * finrank ℂ Λ ∧ IsOrthogonalComplexStructure J ∧
      ∀ (V' : Submodule ℝ ℝ^[n]) (J' : V' →L[ℝ] V'), Corresponds Λ V' J' →
        ∃ h : V' = V, ∀ y : V', (J' y : ℝ^[n]) = J ⟨y, h ▸ y.2⟩ := by
  let ρ : Λ →ₗ[ℝ] ℝ^[n] := reVec ∘ₗ Λ.subtype.restrictScalars ℝ
  have hρ : Function.Injective ρ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h1 := (sum_sq_eq_zero_iff _).1 (hΛ z z.2)
    have h2 : reVec (z : ℂ^[n]) = 0 := hz
    rw [h2, norm_zero] at h1
    exact Subtype.ext (vec_ext (by simpa using h2) (by simpa using norm_eq_zero.1 h1.1.symm))
  let V := LinearMap.range ρ
  let e : Λ ≃ₗ[ℝ] V := LinearEquiv.ofInjective ρ hρ
  let I' : Λ →ₗ[ℝ] Λ := (Complex.I • (LinearMap.id : Λ →ₗ[ℂ] Λ)).restrictScalars ℝ
  let J : V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ I' ∘ₗ e.symm.toLinearMap)
  have he (z : Λ) : (e z : ℝ^[n]) = reVec (z : ℂ^[n]) := rfl
  have hJe (z : Λ) : J (e z) = e (Complex.I • z) := by
    change e (Complex.I • e.symm (e z)) = _
    rw [e.symm_apply_apply]
  have hre (z : Λ) : (e (Complex.I • z) : ℝ^[n]) = -imVec (z : ℂ^[n]) := by
    rw [he, Submodule.coe_smul, reVec_smul]
    simp
  have hJ : IsOrthogonalComplexStructure J := by
    constructor
    · intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [hJe, ← Submodule.norm_coe, ← Submodule.norm_coe, hre, he, norm_neg]
      exact ((sum_sq_eq_zero_iff _).1 (hΛ z z.2)).1.symm
    · intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [hJe, hJe, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  have hΛJ : Λ = graphSubspace hJ := by
    ext z
    constructor
    · intro hz
      refine ⟨e ⟨z, hz⟩, ?_⟩
      rw [hJe, hre, he]
      exact vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      rw [hJe, hre, he]
      convert z.2 using 1
      exact vec_ext (by simp [reVec_smul]) (by simp [imVec_smul])
  have hC : Corresponds Λ V J := hΛJ ▸ corresponds_graphSubspace hJ
  refine ⟨V, J, hC, ?_, hJ, fun V' J' h' => ?_⟩
  · rw [← e.finrank_eq, ← Complex.finrank_real_complex, finrank_mul_finrank]
  · obtain rfl : V' = V := complexification_injective (h'.sup_eq.symm.trans hC.sup_eq)
    refine ⟨rfl, fun y => ?_⟩
    obtain ⟨z, rfl⟩ := e.surjective y
    have hz : (z : ℂ^[n]) ∈ complexification V := hC.sup_eq ▸ Submodule.mem_sup_left z.2
    have h1 := congrArg reVec (h'.map_eq ⟨z, hz⟩ z.2)
    have h2 := congrArg reVec (hC.map_eq ⟨z, hz⟩ z.2)
    simp only [complexifyMap, map_add, reVec_ofRealVec, reVec_smul Complex.I (ofRealVec _),
      imVec_ofRealVec, Complex.I_re, zero_smul, smul_zero, sub_zero, add_zero] at h1 h2
    exact h1.trans h2.symm

/-- **Lemma 4.1, the converse.** Every pair `(V, J)` of a subspace of `ℝⁿ` and an orthogonal complex
structure arises from exactly one complex subspace `Λ ⊆ ℂⁿ` on which `q₀` vanishes, namely
`Λ = {y - iJy : y ∈ V}`. -/
theorem lemma_4_1_unique {V : Submodule ℝ ℝ^[n]} {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (Λ : Submodule ℂ ℂ^[n]) :
    (IsIsotropic Λ ∧ Corresponds Λ V J) ↔
      ∀ z, z ∈ Λ ↔ ∃ y : V, z = ofRealVec y - Complex.I • ofRealVec (J y) := by
  constructor
  · rintro ⟨-, h⟩ z
    rw [h.eq_graphSubspace hJ]
    exact mem_graphSubspace
  · intro h
    obtain rfl : Λ = graphSubspace hJ := Submodule.ext h
    exact ⟨isIsotropic_graphSubspace hJ, corresponds_graphSubspace hJ⟩

/-- The complex quadratic extension `q_ℂ(a + ib) = q(a) - q(b) + i (q(a + b) - q(a) - q(b))` of a
real quadratic form `q` on `ℝⁿ`. -/
def complexQuad (q : Form ℝ^[n] 2) (z : ℂ^[n]) : ℂ :=
  ⟨q (reVec z) - q (imVec z), q (reVec z + imVec z) - q (reVec z) - q (imVec z)⟩

/-- If `q(y) = ∑ a_{jk} y_j y_k`, then `q_ℂ(z) = ∑ a_{jk} z_j z_k`. -/
theorem complexQuad_eq_sum {q : Form ℝ^[n] 2} {a : Fin n → Fin n → ℝ}
    (h : ∀ y, q y = ∑ j, ∑ k, a j k * y j * y k) (z : ℂ^[n]) :
    complexQuad q z = ∑ j, ∑ k, a j k * z j * z k := by
  apply Complex.ext
  · simp only [complexQuad, h, Complex.re_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp
  · simp only [complexQuad, h, Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp
    ring

/-- **Lemma 4.1, quadratic forms.** If `Λ` corresponds to `(V, J)`, then a real quadratic form `q`
satisfies `q(Jy) = q(y)` for all `y ∈ V` if and only if `q_ℂ` vanishes on `Λ`. -/
theorem lemma_4_1_quadratic {Λ : Submodule ℂ ℂ^[n]} {V : Submodule ℝ ℝ^[n]} {J : V →L[ℝ] V}
    (hJ : IsOrthogonalComplexStructure J) (h : Corresponds Λ V J) (q : Form ℝ^[n] 2) :
    (∀ y : V, q (J y) = q y) ↔ ∀ z ∈ Λ, complexQuad q z = 0 := by
  obtain ⟨B, hB, hq⟩ := exists_bilin q
  have key (y : V) : complexQuad q (ofRealVec y - Complex.I • ofRealVec (J y)) =
      ⟨B y y - B (J y) (J y), -(2 * B y (J y))⟩ := by
    have h1 : reVec (ofRealVec (y : ℝ^[n]) - Complex.I • ofRealVec (J y : ℝ^[n])) = y := by
      simp [reVec_smul]
    have h2 : imVec (ofRealVec (y : ℝ^[n]) - Complex.I • ofRealVec (J y : ℝ^[n])) =
        -(J y : ℝ^[n]) := by
      simp [imVec_smul]
    rw [complexQuad, h1, h2]
    simp only [hq, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    rw [hB (J y) y]
    congr 1 <;> ring
  rw [h.eq_graphSubspace hJ]
  constructor
  · rintro hy _ ⟨y, rfl⟩
    have h1 := hy y
    have h2 := hy (y + J y)
    rw [map_add, hJ.sq_eq] at h2
    simp only [hq, Submodule.coe_add, Submodule.coe_neg, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply] at h1 h2
    rw [hB (J y) y] at h2
    rw [key]
    apply Complex.ext
    · change B y y - B (J y) (J y) = 0
      linarith
    · change -(2 * B y (J y)) = 0
      linarith
  · intro hz y
    have h1 := congrArg Complex.re (hz _ ⟨y, rfl⟩)
    rw [key] at h1
    rw [hq, hq]
    exact (sub_eq_zero.1 h1).symm

end Dictionary

end SymRestr
