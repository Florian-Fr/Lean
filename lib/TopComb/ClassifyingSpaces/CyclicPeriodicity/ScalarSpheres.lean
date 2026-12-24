module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TopComb.TransformationGroups.UniversalTwistedEquivalence
public import Mathlib.Analysis.Complex.Circle

/-!
# The spheres `S(ℂⁿ)` with scalar multiplication and their direct limit

The circle acts on the unit sphere `S(ℂⁿ⁺¹)` by scalar multiplication. The direct limit `S^∞` of
the sequence `S(ℂ¹) ⊂ S(ℂ²) ⊂ ⋯` is a contractible space with a free action of the circle that is a
numerable principal circle space: the map `x ↦ (|x_i|², x_i / |x_i|)` to Milnor's join `ES¹` is
continuous and equivariant. So `S^∞` is a universal space for every subgroup of the circle.

* `TopComb.ScalarSphere`, `TopComb.InfiniteScalarSphere`: the spheres;
* `TopComb.InfiniteScalarSphere.continuous_iff`: `S^∞` has the topology of the direct limit;
* `TopComb.InfiniteScalarSphere.contractibleSpace`: `S^∞` is contractible;
* `TopComb.InfiniteScalarSphere.toJoin`: the equivariant map to `ES¹`.

## References

* T. tom Dieck, *Transformation Groups*, III.(2.7), Exercise 2.
-/

@[expose] public section

noncomputable section

open Set Topology Metric unitInterval

namespace TopComb

/-! ### The finite-dimensional spheres -/

/-- The unit sphere `S(ℂⁿ⁺¹)`. -/
def ScalarSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

namespace ScalarSphere

variable {n : ℕ}

/-- The topology of a subspace of `ℂⁿ⁺¹`. -/
instance : TopologicalSpace (ScalarSphere n) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1))

/-- The underlying vector of a point of the sphere. -/
def vec (x : ScalarSphere n) : EuclideanSpace ℂ (Fin (n + 1)) := x.1

/-- The inclusion of the sphere in `ℂⁿ⁺¹` is continuous. -/
theorem continuous_vec : Continuous (vec : ScalarSphere n → _) := continuous_subtype_val

/-- The vectors of the sphere have norm one. -/
@[simp] theorem norm_vec (x : ScalarSphere n) : ‖x.vec‖ = 1 := norm_eq_of_mem_sphere x

/-- The point of the sphere given by a unit vector. -/
def ofVec (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) : ScalarSphere n :=
  ⟨v, mem_sphere_zero_iff_norm.2 hv⟩

/-- The vector of the point given by a unit vector. -/
@[simp] theorem vec_ofVec (v : EuclideanSpace ℂ (Fin (n + 1))) (hv : ‖v‖ = 1) :
    (ofVec v hv).vec = v := rfl

/-- A point of the sphere is determined by its vector. -/
theorem vec_injective : Function.Injective (vec : ScalarSphere n → _) := Subtype.val_injective

/-- The circle acts by scalar multiplication. -/
instance : MulAction Circle (ScalarSphere n) where
  smul g x := ofVec ((g : ℂ) • x.vec) (by rw [norm_smul, Circle.norm_coe, norm_vec, one_mul])
  one_smul x := vec_injective (by change ((1 : Circle) : ℂ) • x.vec = _; simp)
  mul_smul g h x := vec_injective (by
    change ((g * h : Circle) : ℂ) • x.vec = (g : ℂ) • (h : ℂ) • x.vec
    rw [Circle.coe_mul, mul_smul])

/-- The action is scalar multiplication. -/
@[simp] theorem vec_smul (g : Circle) (x : ScalarSphere n) : (g • x).vec = (g : ℂ) • x.vec := rfl

/-- The action is continuous. -/
instance : ContinuousSMul Circle (ScalarSphere n) where
  continuous_smul := ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_vec.comp continuous_snd)).subtype_mk _

/-- The coordinates of a point, extended by zero. -/
def coord (x : ScalarSphere n) (i : ℕ) : ℂ := if h : i < n + 1 then x.vec ⟨i, h⟩ else 0

/-- The coordinates with index at most `n` are those of the vector. -/
theorem coord_of_lt (x : ScalarSphere n) {i : ℕ} (h : i < n + 1) : x.coord i = x.vec ⟨i, h⟩ :=
  dite_eq_left h

/-- The coordinates with index greater than `n` are zero. -/
theorem coord_of_le (x : ScalarSphere n) {i : ℕ} (h : n + 1 ≤ i) : x.coord i = 0 :=
  dite_eq_right h.not_gt

/-- The coordinates of points of the sphere are continuous. -/
theorem continuous_coord (i : ℕ) : Continuous fun x : ScalarSphere n ↦ x.coord i := by
  by_cases h : i < n + 1
  · simp only [coord_of_lt _ h]
    exact (EuclideanSpace.proj (𝕜 := ℂ) (⟨i, h⟩ : Fin (n + 1))).continuous.comp continuous_vec
  · simp only [coord_of_le _ (not_lt.1 h)]
    exact continuous_const

/-- Scalars multiply the coordinates. -/
theorem coord_smul (g : Circle) (x : ScalarSphere n) (i : ℕ) :
    (g • x).coord i = (g : ℂ) * x.coord i := by
  by_cases h : i < n + 1
  · rw [coord_of_lt _ h, coord_of_lt _ h]; rfl
  · rw [coord_of_le _ (not_lt.1 h), coord_of_le _ (not_lt.1 h), mul_zero]

/-- The squares of the absolute values of the coordinates have sum one. -/
theorem hasSum_coord (x : ScalarSphere n) : HasSum (fun i ↦ ‖x.coord i‖ ^ 2) 1 := by
  have h : ∑ i ∈ Finset.range (n + 1), ‖x.coord i‖ ^ 2 = 1 := by
    have h₁ : ‖x.vec‖ ^ 2 = 1 := by rw [norm_vec, one_pow]
    rw [Finset.sum_range, ← h₁, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coord_of_lt _ i.2]
  rw [← h]
  refine hasSum_sum_of_ne_finset_zero fun i hi ↦ ?_
  rw [coord_of_le _ (by simpa using hi)]
  simp

end ScalarSphere

/-! ### The infinite sphere -/

/-- The unit sphere `S^∞` of the space of finite complex sequences. -/
def InfiniteScalarSphere : Type :=
  {x : ℕ → ℂ // (Function.support x).Finite ∧ HasSum (fun i ↦ ‖x i‖ ^ 2) 1}

namespace InfiniteScalarSphere

/-- The coordinates of a point of `S^∞`. -/
def coord (x : InfiniteScalarSphere) (i : ℕ) : ℂ := x.1 i

/-- A point of the infinite sphere is determined by its coordinates. -/
@[ext] theorem ext {x y : InfiniteScalarSphere} (h : ∀ i, x.coord i = y.coord i) : x = y :=
  Subtype.ext (funext h)

/-- The inclusion `S(ℂⁿ⁺¹) → S^∞`. -/
def incl (n : ℕ) (x : ScalarSphere n) : InfiniteScalarSphere :=
  ⟨x.coord, (Set.finite_lt_nat (n + 1)).subset fun _ hi ↦
    not_le.1 fun h ↦ hi (x.coord_of_le h), x.hasSum_coord⟩

/-- The inclusions of the spheres preserve the coordinates. -/
@[simp] theorem coord_incl (n : ℕ) (x : ScalarSphere n) (i : ℕ) :
    (incl n x).coord i = x.coord i := rfl

/-- The topology of the direct limit of the spheres `S(ℂⁿ⁺¹)`. -/
instance : TopologicalSpace InfiniteScalarSphere :=
  ⨆ n, TopologicalSpace.coinduced (incl n) inferInstance

/-- **`S^∞` is the direct limit of the spheres `S(ℂⁿ⁺¹)`**: a map on `S^∞` is continuous if and only
if its restrictions to all finite-dimensional spheres are continuous. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : InfiniteScalarSphere → Z} :
    Continuous f ↔ ∀ n, Continuous (f ∘ incl n) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun n ↦ continuous_coinduced_dom

/-- The inclusions of the spheres in the infinite sphere are continuous. -/
theorem continuous_incl (n : ℕ) : Continuous (incl n) := continuous_iff.1 continuous_id n

/-- The inclusions of the spheres in the infinite sphere are injective. -/
theorem incl_injective (n : ℕ) : Function.Injective (incl n) := fun x y h ↦
  ScalarSphere.vec_injective <| PiLp.ext fun i ↦ by
    have := congrArg (fun z ↦ coord z i) h
    simpa [ScalarSphere.coord_of_lt _ i.2] using this

/-- A point of `S^∞` whose coordinates vanish from the index `n + 1` on lies in `S(ℂⁿ⁺¹)`. -/
theorem exists_incl_eq (x : InfiniteScalarSphere) (n : ℕ) (h : ∀ i, n + 1 ≤ i → x.coord i = 0) :
    ∃ y, incl n y = x := by
  have hn : ‖WithLp.toLp 2 fun i : Fin (n + 1) ↦ x.coord i‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq]
    refine Eq.trans ?_ ((hasSum_sum_of_ne_finset_zero (s := Finset.range (n + 1))
      fun i hi ↦ ?_).unique x.2.2)
    · rw [Finset.sum_range]; rfl
    · have := h i (by simpa using hi)
      change ‖x.coord i‖ ^ 2 = 0
      simp [this]
  refine ⟨ScalarSphere.ofVec _ hn, ext fun i ↦ ?_⟩
  by_cases hi : i < n + 1
  · rw [coord_incl, ScalarSphere.coord_of_lt _ hi]; rfl
  · rw [coord_incl, ScalarSphere.coord_of_le _ (not_lt.1 hi), h i (not_lt.1 hi)]

/-- `S^∞` is the union of the finite-dimensional spheres. -/
theorem exists_incl (x : InfiniteScalarSphere) : ∃ n y, incl n y = x := by
  obtain ⟨n, hn⟩ := x.2.1.bddAbove
  refine ⟨n, x.exists_incl_eq n fun i hi ↦ ?_⟩
  by_contra h
  have : i ≤ n := hn h
  omega

/-- The spheres form an increasing sequence. -/
theorem range_incl_mono {n k : ℕ} (h : n ≤ k) : range (incl n) ⊆ range (incl k) := by
  rintro _ ⟨x, rfl⟩
  exact exists_incl_eq _ k fun i hi ↦ x.coord_of_le (by omega)

/-- A map on `S^∞ × I` is continuous if its restrictions to the products `S(ℂⁿ⁺¹) × I` are. -/
theorem continuous_prod {T Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Z] {f : InfiniteScalarSphere × T → Z}
    (h : ∀ n, Continuous fun p : ScalarSphere n × T ↦ f (incl n p.1, p.2)) : Continuous f := by
  have hx (x : InfiniteScalarSphere) : Continuous fun t ↦ f (x, t) := by
    obtain ⟨n, y, rfl⟩ := x.exists_incl
    exact (h n).comp (by fun_prop : Continuous fun t : T ↦ (y, t))
  let F : InfiniteScalarSphere → C(T, Z) := fun x ↦ ⟨fun t ↦ f (x, t), hx x⟩
  have hF : Continuous F := continuous_iff.2 fun n ↦
    ContinuousMap.continuous_of_continuous_uncurry (F ∘ incl n) (h n)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨F, hF⟩

/-! ### The action of the circle -/

/-- The circle acts by scalar multiplication. -/
instance : MulAction Circle InfiniteScalarSphere where
  smul g x := ⟨fun i ↦ (g : ℂ) * x.coord i, x.2.1.subset fun i hi h ↦ hi (by
      change (g : ℂ) * x.1 i = 0; rw [h, mul_zero]), by
    have := x.2.2
    simpa [coord] using this⟩
  one_smul x := ext fun i ↦ by
    change ((1 : Circle) : ℂ) * x.coord i = _; simp
  mul_smul g h x := ext fun i ↦ by
    change ((g * h : Circle) : ℂ) * x.coord i = (g : ℂ) * ((h : ℂ) * x.coord i)
    rw [Circle.coe_mul, mul_assoc]

/-- Scalars multiply the coordinates of points of the infinite sphere. -/
@[simp] theorem coord_smul (g : Circle) (x : InfiniteScalarSphere) (i : ℕ) :
    (g • x).coord i = (g : ℂ) * x.coord i := rfl

/-- The inclusions are equivariant. -/
theorem incl_smul (n : ℕ) (g : Circle) (x : ScalarSphere n) : incl n (g • x) = g • incl n x :=
  ext fun i ↦ x.coord_smul g i

/-- The action is continuous. -/
instance : ContinuousSMul Circle InfiniteScalarSphere where
  continuous_smul := by
    refine (continuous_prod (f := fun p : InfiniteScalarSphere × Circle ↦ p.2 • p.1)
      fun n ↦ ?_).comp continuous_swap
    simp only [← incl_smul]
    exact (continuous_incl n).comp (continuous_snd.smul continuous_fst)

/-! ### The map to Milnor's join -/

/-- The point `z / |z|` of the circle for a complex number `z ≠ 0`. -/
def scalarPhase (z : ℂ) (hz : 0 < ‖z‖ ^ 2) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    have h : ‖z‖ ≠ 0 := fun h ↦ by simp [h] at hz
    rw [norm_div, Complex.norm_real, norm_norm, div_self h])⟩

/-- The phase of a nonzero complex number is the quotient by its absolute value. -/
theorem coe_scalarPhase (z : ℂ) (hz : 0 < ‖z‖ ^ 2) : (scalarPhase z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

/-- The map `S^∞ → ES¹`, `x ↦ (|x_i|², x_i / |x_i|)`. -/
def toJoinFun (x : InfiniteScalarSphere) : MilnorJoin Circle where
  weight i := ‖x.coord i‖ ^ 2
  nonneg _ := sq_nonneg _
  finite := x.2.1.subset fun i hi h ↦ hi (by
    change ‖x.1 i‖ ^ 2 = 0
    rw [h, norm_zero, zero_pow two_ne_zero])
  sum := x.2.2
  label i h := scalarPhase (x.coord i) h

/-- The map from the infinite sphere to the join of circles is continuous. -/
theorem continuous_toJoinFun : Continuous toJoinFun := by
  refine continuous_iff.2 fun n ↦ MilnorJoin.continuous
    (fun i ↦ (ScalarSphere.continuous_coord i).norm.pow 2) fun i ↦ ?_
  refine Continuous.subtype_mk ?_ _
  have h := (ScalarSphere.continuous_coord (n := n) i).comp
    (continuous_subtype_val (p := fun x ↦ 0 < (toJoinFun (incl n x)).weight i))
  refine h.div (Complex.continuous_ofReal.comp h.norm) fun x hx ↦ ?_
  have h₀ : 0 < ‖x.1.coord i‖ ^ 2 := x.2
  have h₁ : ‖x.1.coord i‖ = 0 := Complex.ofReal_eq_zero.1 hx
  simp [h₁] at h₀

/-- **The equivariant map `S^∞ → ES¹`**, `x ↦ (|x_i|², x_i / |x_i|)`. -/
def toJoin : C(InfiniteScalarSphere, MilnorJoin Circle) := ⟨toJoinFun, continuous_toJoinFun⟩

/-- The map from the infinite sphere to the join of circles is equivariant. -/
theorem toJoin_smul (g : Circle) (x : InfiniteScalarSphere) : toJoin (g • x) = g • toJoin x := by
  refine MilnorJoin.ext (fun i ↦ ?_) fun i hx hy ↦ Circle.ext ?_
  · change ‖(g : ℂ) * x.coord i‖ ^ 2 = ‖x.coord i‖ ^ 2
    rw [norm_mul, Circle.norm_coe, one_mul]
  · change ((g : ℂ) * x.coord i) / (‖(g : ℂ) * x.coord i‖ : ℂ) =
      (g : ℂ) * (x.coord i / (‖x.coord i‖ : ℂ))
    rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]

/-! ### Contractibility -/

/-- The point of `S^∞` given by normalizing a nonzero finite sequence. -/
def ofSeq (v : ℕ → ℂ) (hf : (Function.support v).Finite) (hv : v ≠ 0) : InfiniteScalarSphere :=
  ⟨fun i ↦ v i / (√(∑' j, ‖v j‖ ^ 2) : ℝ), hf.subset fun i hi h ↦ hi (by
      change v i / _ = 0; rw [h, zero_div]), by
    have hs : Summable fun j ↦ ‖v j‖ ^ 2 := summable_of_hasFiniteSupport
      (hf.subset fun i hi h ↦ hi (by change ‖v i‖ ^ 2 = 0; simp [h]))
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hpos : 0 < ∑' j, ‖v j‖ ^ 2 := hs.tsum_pos (fun _ ↦ sq_nonneg _) i
      (pow_pos (norm_pos_iff.2 hi) 2)
    have h := hs.hasSum.div_const (∑' j, ‖v j‖ ^ 2)
    rw [div_self hpos.ne'] at h
    convert h using 2 with j
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hpos.le]⟩

/-- The coordinates of the point given by a nonzero finite sequence. -/
theorem coord_ofSeq (v : ℕ → ℂ) (hf : (Function.support v).Finite) (hv : v ≠ 0) (i : ℕ) :
    (ofSeq v hf hv).coord i = v i / (√(∑' j, ‖v j‖ ^ 2) : ℝ) := rfl

/-- Normalizing a unit vector changes nothing. -/
theorem ofSeq_coord (x : InfiniteScalarSphere) (hv : x.coord ≠ 0) :
    ofSeq x.coord x.2.1 hv = x := ext fun i ↦ by
  have h : ∑' j, ‖x.coord j‖ ^ 2 = 1 := HasSum.tsum_eq x.2.2
  exact (coord_ofSeq _ _ _ i).trans (by simp only [h]; simp)

/-- The coordinates of a point do not all vanish. -/
theorem coord_ne_zero (x : InfiniteScalarSphere) : x.coord ≠ 0 := fun h ↦ by
  have h₁ : HasSum (fun i ↦ ‖x.coord i‖ ^ 2) 1 := x.2.2
  simp only [h, Pi.zero_apply, norm_zero, zero_pow two_ne_zero] at h₁
  exact zero_ne_one (hasSum_zero.unique h₁)

/-- A family of normalized sequences of bounded length depends continuously on the parameters if
the coordinates do. -/
theorem continuous_ofSeq {Z : Type*} [TopologicalSpace Z] {v : Z → ℕ → ℂ}
    (hc : ∀ i, Continuous fun z ↦ v z i) (n : ℕ) (hn : ∀ z i, n + 1 ≤ i → v z i = 0)
    (hf : ∀ z, (Function.support (v z)).Finite) (hv : ∀ z, v z ≠ 0) :
    Continuous fun z ↦ ofSeq (v z) (hf z) (hv z) := by
  let a : Z → EuclideanSpace ℂ (Fin (n + 1)) := fun z ↦ WithLp.toLp 2 fun i ↦ v z i
  have ha : Continuous a := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hc i)
  have hr (z : Z) : ‖a z‖ = √(∑' j, ‖v z j‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq, tsum_eq_sum (s := Finset.range (n + 1)) fun i hi ↦ by
      rw [hn z i (by simpa using hi)]; simp, Finset.sum_range]
  have h₀ (z : Z) : ‖a z‖ ≠ 0 := fun h ↦ hv z <| funext fun i ↦ by
    by_cases hi : i < n + 1
    · exact congrFun (congrArg WithLp.ofLp (norm_eq_zero.1 h)) ⟨i, hi⟩
    · exact hn z i (not_lt.1 hi)
  have hu (z : Z) : ‖((‖a z‖⁻¹ : ℝ) : ℂ) • a z‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (h₀ z)]
  have he : (fun z ↦ ofSeq (v z) (hf z) (hv z)) =
      fun z ↦ incl n (ScalarSphere.ofVec _ (hu z)) := funext fun z ↦ ext fun i ↦ by
    rw [coord_ofSeq, coord_incl]
    by_cases hi : i < n + 1
    · rw [ScalarSphere.coord_of_lt _ hi, ScalarSphere.vec_ofVec, ← hr, PiLp.smul_apply,
        smul_eq_mul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv]
    · rw [ScalarSphere.coord_of_le _ (not_lt.1 hi), hn z i (not_lt.1 hi), zero_div]
  rw [he]
  exact (continuous_incl n).comp (((Complex.continuous_ofReal.comp
    (ha.norm.inv₀ h₀)).smul ha).subtype_mk _)

/-- The shifted sequence `(a, x₀, x₁, …)`. -/
def shiftSeq (a : ℂ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => a
  | i + 1 => x i

/-- The segment `(1 - t) x + t (0, x₀, x₁, …)`. -/
def segShift (x : ℕ → ℂ) (t : I) : ℕ → ℂ :=
  fun i ↦ ((1 - t : ℝ) : ℂ) * x i + ((t : ℝ) : ℂ) * shiftSeq 0 x i

/-- The segment `(t, (1 - t) x₀, (1 - t) x₁, …)`. -/
def segPoint (x : ℕ → ℂ) (t : I) : ℕ → ℂ :=
  shiftSeq ((t : ℝ) : ℂ) fun i ↦ ((1 - t : ℝ) : ℂ) * x i

/-- A sequence that vanishes from some index on has finite support. -/
theorem support_finite_of_bound {v : ℕ → ℂ} {n : ℕ} (h : ∀ i, n + 1 ≤ i → v i = 0) :
    (Function.support v).Finite :=
  (Set.finite_lt_nat (n + 1)).subset fun i hi ↦ not_le.1 fun hle ↦ hi (h i hle)

/-- The segment to the shift lengthens a sequence by at most one entry. -/
theorem segShift_bound {x : ℕ → ℂ} {n : ℕ} (h : ∀ i, n + 1 ≤ i → x i = 0) (t : I) (i : ℕ)
    (hi : n + 1 + 1 ≤ i) : segShift x t i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [segShift, shiftSeq, h (j + 1) (by omega), h j (by omega)]

/-- The segment from the shift lengthens a sequence by at most one entry. -/
theorem segPoint_bound {x : ℕ → ℂ} {n : ℕ} (h : ∀ i, n + 1 ≤ i → x i = 0) (t : I) (i : ℕ)
    (hi : n + 1 + 1 ≤ i) : segPoint x t i = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  simp [segPoint, shiftSeq, h j (by omega)]

/-- The segment from a nonzero sequence to its shift does not meet zero. -/
theorem segShift_ne_zero {x : ℕ → ℂ} (hx : x ≠ 0) (t : I) : segShift x t ≠ 0 := by
  intro h
  refine hx (funext fun i ↦ ?_)
  by_cases ht : (t : ℝ) = 1
  · have := congrFun h (i + 1)
    simpa [segShift, shiftSeq, ht] using this
  · have ht' : ((1 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (Ne.symm ht))
    induction i with
    | zero =>
      have h₁ := congrFun h 0
      simp only [segShift, shiftSeq, Pi.zero_apply, mul_zero, add_zero] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left ht'
    | succ i ih =>
      have h₁ := congrFun h (i + 1)
      simp only [segShift, shiftSeq, ih, Pi.zero_apply, mul_zero, add_zero] at h₁
      exact (mul_eq_zero.1 h₁).resolve_left ht'

/-- The segment from the shift of a nonzero sequence to `(1, 0, 0, …)` does not meet zero. -/
theorem segPoint_ne_zero {x : ℕ → ℂ} (hx : x ≠ 0) (t : I) : segPoint x t ≠ 0 := by
  intro h
  have ht : (t : ℝ) = 0 := by
    simpa [segPoint, shiftSeq] using congrFun h 0
  refine hx (funext fun i ↦ ?_)
  simpa [segPoint, shiftSeq, ht] using congrFun h (i + 1)

/-- The segments to the shift consist of finite sequences. -/
theorem support_segShift (x : InfiniteScalarSphere) (t : I) :
    (Function.support (segShift x.coord t)).Finite := by
  obtain ⟨n, y, rfl⟩ := x.exists_incl
  exact support_finite_of_bound (segShift_bound (fun i hi ↦ y.coord_of_le hi) t)

/-- The segments from the shift consist of finite sequences. -/
theorem support_segPoint (x : InfiniteScalarSphere) (t : I) :
    (Function.support (segPoint x.coord t)).Finite := by
  obtain ⟨n, y, rfl⟩ := x.exists_incl
  exact support_finite_of_bound (segPoint_bound (fun i hi ↦ y.coord_of_le hi) t)

/-- The coordinates of a shifted sequence depend continuously on the parameters. -/
theorem continuous_shiftSeq {Z : Type*} [TopologicalSpace Z] {a : Z → ℂ} {v : Z → ℕ → ℂ}
    (ha : Continuous a) (hv : ∀ i, Continuous fun z ↦ v z i) (i : ℕ) :
    Continuous fun z ↦ shiftSeq (a z) (v z) i := by
  cases i with
  | zero => exact ha
  | succ i => exact hv i

/-- The homotopy from the identity of `S^∞` to the shift. -/
def shiftHomotopy : C(InfiniteScalarSphere × I, InfiniteScalarSphere) where
  toFun p := ofSeq _ (support_segShift p.1 p.2) (segShift_ne_zero p.1.coord_ne_zero p.2)
  continuous_toFun := continuous_prod fun n ↦ by
    refine continuous_ofSeq (v := fun p : ScalarSphere n × I ↦ segShift p.1.coord p.2)
      (fun i ↦ ?_) (n + 1) (fun p ↦ segShift_bound (fun i hi ↦ p.1.coord_of_le hi) p.2) _ _
    have hx (j : ℕ) : Continuous fun p : ScalarSphere n × I ↦ p.1.coord j :=
      (ScalarSphere.continuous_coord j).comp continuous_fst
    have ht : Continuous fun p : ScalarSphere n × I ↦ ((p.2 : ℝ) : ℂ) := by fun_prop
    have ht' : Continuous fun p : ScalarSphere n × I ↦ ((1 - p.2 : ℝ) : ℂ) := by fun_prop
    exact (ht'.mul (hx i)).add (ht.mul (continuous_shiftSeq continuous_const hx i))

/-- The homotopy from the shift to the constant map with the value `(1, 0, 0, …)`. -/
def pointHomotopy : C(InfiniteScalarSphere × I, InfiniteScalarSphere) where
  toFun p := ofSeq _ (support_segPoint p.1 p.2) (segPoint_ne_zero p.1.coord_ne_zero p.2)
  continuous_toFun := continuous_prod fun n ↦ by
    refine continuous_ofSeq (v := fun p : ScalarSphere n × I ↦ segPoint p.1.coord p.2)
      (fun i ↦ ?_) (n + 1) (fun p ↦ segPoint_bound (fun i hi ↦ p.1.coord_of_le hi) p.2) _ _
    have hx (j : ℕ) : Continuous fun p : ScalarSphere n × I ↦ p.1.coord j :=
      (ScalarSphere.continuous_coord j).comp continuous_fst
    have ht : Continuous fun p : ScalarSphere n × I ↦ ((p.2 : ℝ) : ℂ) := by fun_prop
    have ht' : Continuous fun p : ScalarSphere n × I ↦ ((1 - p.2 : ℝ) : ℂ) := by fun_prop
    exact continuous_shiftSeq ht (fun j ↦ ht'.mul (hx j)) i

/-- Equal sequences have equal normalizations. -/
theorem ofSeq_congr {v w : ℕ → ℂ} (h : v = w) (hf : (Function.support v).Finite)
    (hv : v ≠ 0) (hf' : (Function.support w).Finite) (hv' : w ≠ 0) :
    ofSeq v hf hv = ofSeq w hf' hv' := by
  subst h; rfl

/-- The point `(1, 0, 0, …)` of `S^∞`. -/
def basePoint : InfiniteScalarSphere := ofSeq (shiftSeq 1 0)
  (support_finite_of_bound (n := 0) fun i hi ↦ by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rfl)
  fun h ↦ one_ne_zero (congrFun h 0)

/-- The first homotopy starts at the identity. -/
theorem shiftHomotopy_zero (x : InfiniteScalarSphere) : shiftHomotopy (x, 0) = x :=
  (ofSeq_congr (v := segShift x.coord 0) (w := x.coord) (funext fun i ↦ by simp [segShift])
    (support_segShift x 0) (segShift_ne_zero x.coord_ne_zero 0) x.2.1 x.coord_ne_zero).trans
      (x.ofSeq_coord _)

/-- The second homotopy starts where the first one ends. -/
theorem pointHomotopy_zero (x : InfiniteScalarSphere) :
    pointHomotopy (x, 0) = shiftHomotopy (x, 1) :=
  ofSeq_congr (v := segPoint x.coord 0) (w := segShift x.coord 1)
    (funext fun i ↦ by cases i <;> simp [segShift, segPoint, shiftSeq])
    (support_segPoint x 0) (segPoint_ne_zero x.coord_ne_zero 0)
    (support_segShift x 1) (segShift_ne_zero x.coord_ne_zero 1)

/-- The second homotopy ends at the base point. -/
theorem pointHomotopy_one (x : InfiniteScalarSphere) : pointHomotopy (x, 1) = basePoint :=
  ofSeq_congr (v := segPoint x.coord 1) (w := shiftSeq 1 0)
    (funext fun i ↦ by cases i <;> simp [segPoint, shiftSeq])
    (support_segPoint x 1) (segPoint_ne_zero x.coord_ne_zero 1) _ _

/-- **`S^∞` is contractible.** -/
instance contractibleSpace : ContractibleSpace InfiniteScalarSphere := by
  rw [contractible_iff_id_nullhomotopic]
  let F : ContinuousMap.Homotopy (ContinuousMap.id InfiniteScalarSphere)
      ⟨fun x ↦ shiftHomotopy (x, 1), by fun_prop⟩ :=
    { toFun := fun p ↦ shiftHomotopy (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := shiftHomotopy_zero
      map_one_left := fun _ ↦ rfl }
  let F' : ContinuousMap.Homotopy
      (⟨fun x ↦ shiftHomotopy (x, 1), by fun_prop⟩ :
        C(InfiniteScalarSphere, InfiniteScalarSphere)) (ContinuousMap.const _ basePoint) :=
    { toFun := fun p ↦ pointHomotopy (p.2, p.1)
      continuous_toFun := by fun_prop
      map_zero_left := pointHomotopy_zero
      map_one_left := pointHomotopy_one }
  exact ⟨basePoint, ⟨F.trans F'⟩⟩

end InfiniteScalarSphere

/-- The equivariant map `S(ℂⁿ⁺¹) → ES¹`. -/
def ScalarSphere.toJoin (n : ℕ) : C(ScalarSphere n, MilnorJoin Circle) :=
  InfiniteScalarSphere.toJoin.comp ⟨_, InfiniteScalarSphere.continuous_incl n⟩

/-- The map from a sphere to a finite join of circles is equivariant. -/
theorem ScalarSphere.toJoin_smul (n : ℕ) (g : Circle) (x : ScalarSphere n) :
    ScalarSphere.toJoin n (g • x) = g • ScalarSphere.toJoin n x := by
  change InfiniteScalarSphere.toJoin (InfiniteScalarSphere.incl n (g • x)) = _
  rw [InfiniteScalarSphere.incl_smul, InfiniteScalarSphere.toJoin_smul]
  rfl

end TopComb
