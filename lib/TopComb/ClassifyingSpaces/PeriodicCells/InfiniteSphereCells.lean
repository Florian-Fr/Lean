module

public import TopComb.LensSpace.Cells
public import TopComb.GCW.Basic
public import TopComb.Cech.CircleIsotropy
public import TopComb.ClassifyingSpaces.CyclicPeriodicity.ScalarSpheres

/-!
# The equivariant cell structure of the infinite sphere

The group `μ_m` of `m`-th roots of unity acts freely on the infinite sphere `S^∞`. The sphere
`S(ℂʲ)` and the set of points of `S(ℂʲ⁺¹)` whose last coordinate is a nonnegative multiple of a root
of unity are the skeleta of a `μ_m`-complex with one free cell in every dimension
(`TopComb.InfiniteScalarSphere.gcwComplex`). The characteristic maps are those of the
finite-dimensional spheres in `TopComb.LensSpace.Cells`.
-/

@[expose] public section

noncomputable section

open Set Metric Module Topology TopComb.Cech

namespace TopComb

variable (m : ℕ) [NeZero m]

instance finite_circleRoots_of_neZero : Finite (circleRoots m) :=
  finite_circleRoots (NeZero.pos m)

/-- The isomorphism of `ℤ/m` with the group of `m`-th roots of unity, `a ↦ exp(2πia/m)`, as a
homomorphism. -/
def rootOfUnityHom : Multiplicative (ZMod m) →* circleRoots m where
  toFun a := ⟨ZMod.toCircle a.toAdd, mem_circleRoots.2 (by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one])⟩
  map_one' := Subtype.ext (AddChar.map_zero_eq_one _)
  map_mul' a b := Subtype.ext (AddChar.map_add_eq_mul _ _ _)

theorem coe_rootOfUnityHom (a : Multiplicative (ZMod m)) :
    (rootOfUnityHom m a : Circle) = ZMod.toCircle a.toAdd := rfl

theorem rootAngle_pow (t : ℝ) : rootAngle m t ^ m = rootAngle 1 t := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  rw [rootAngle, rootAngle, ← Circle.exp_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  field_simp

theorem surjective_rootOfUnityHom : Function.Surjective (rootOfUnityHom m) := by
  rintro ⟨z, hz⟩
  obtain ⟨b, t, h₀, h₁, rfl⟩ := exists_eq_toCircle_mul_rootAngle m z
  have h₂ := mem_circleRoots.1 hz
  have h₃ : ZMod.toCircle b ^ m = 1 := mem_circleRoots.1 (rootOfUnityHom m (.ofAdd b)).2
  rw [mul_pow, h₃, one_mul, rootAngle_pow] at h₂
  obtain ⟨-, rfl⟩ := eq_zero_of_toCircle_mul_rootAngle 1 (b := 0) h₀ h₁ le_rfl zero_lt_one
    (by rw [h₂, AddChar.map_zero_eq_one, one_mul, rootAngle_zero])
  exact ⟨.ofAdd b, Subtype.ext (by
    change ZMod.toCircle b = ZMod.toCircle b * rootAngle m 0
    rw [rootAngle_zero, mul_one])⟩

theorem natCard_circleRoots : Nat.card (circleRoots m) = m := by
  have h : Function.Bijective (rootOfUnityHom m) := ⟨fun a b h ↦
    Multiplicative.toAdd.injective (ZMod.injective_toCircle (congrArg Subtype.val h)),
    surjective_rootOfUnityHom m⟩
  exact (Nat.card_congr (Equiv.ofBijective _ h)).symm.trans (Nat.card_zmod m)

/-- The root of unity `exp(2πi/m)`. -/
def rootGenerator : circleRoots m := rootOfUnityHom m (.ofAdd 1)

theorem coe_rootGenerator : (rootGenerator m : Circle) = rootAngle m 1 := by
  have h := rootAngle_intCast m 1
  rw [Int.cast_one, Int.cast_one] at h
  exact h.symm

/-- The root of unity `exp(2πi/m)` generates the group of `m`-th roots of unity. -/
theorem mem_zpowers_rootGenerator (x : circleRoots m) :
    x ∈ Subgroup.zpowers (rootGenerator m) := by
  obtain ⟨a, rfl⟩ := surjective_rootOfUnityHom m x
  refine ⟨(a.toAdd.val : ℤ), ?_⟩
  change rootOfUnityHom m (.ofAdd 1) ^ _ = _
  rw [← map_zpow, ← ofAdd_zsmul]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  simp

namespace InfiniteScalarSphere

/-- The coordinates of points of `S^∞` are continuous. -/
theorem continuous_coord (i : ℕ) : Continuous fun x : InfiniteScalarSphere ↦ x.coord i :=
  continuous_iff.2 fun _ ↦ ScalarSphere.continuous_coord i

instance : T2Space InfiniteScalarSphere :=
  T2Space.of_injective_continuous (f := fun x : InfiniteScalarSphere ↦ x.coord)
    (fun _ _ h ↦ ext fun i ↦ congrFun h i) (continuous_pi continuous_coord)

omit [NeZero m] in
theorem coord_roots_smul (g : circleRoots m) (x : InfiniteScalarSphere) (i : ℕ) :
    (g • x).coord i = ((g : Circle) : ℂ) * x.coord i := rfl

/-! ### The finite-dimensional spheres with their cells -/

/-- The inclusion of `S(ℂʲ⁺¹)`, with the action of `ℤ/m` by scalars, in `S^∞`. -/
def lensIncl (j : ℕ) (x : LensSphere m fun _ : Fin (j + 1) ↦ (1 : (ZMod m)ˣ)) :
    InfiniteScalarSphere := incl j (ScalarSphere.ofVec x.coord x.norm_coord)

variable {m} {j : ℕ}

omit [NeZero m] in
theorem coord_lensIncl (x : LensSphere m fun _ : Fin (j + 1) ↦ (1 : (ZMod m)ˣ)) {i : ℕ}
    (h : i < j + 1) : (lensIncl m j x).coord i = x.coord ⟨i, h⟩ := ScalarSphere.coord_of_lt _ h

omit [NeZero m] in
theorem coord_lensIncl_of_le (x : LensSphere m fun _ : Fin (j + 1) ↦ (1 : (ZMod m)ˣ)) {i : ℕ}
    (h : j + 1 ≤ i) : (lensIncl m j x).coord i = 0 := ScalarSphere.coord_of_le _ h

variable (m j) in
omit [NeZero m] in
theorem continuous_lensIncl : Continuous (lensIncl m j) :=
  (continuous_incl j).comp (LensSphere.continuous_coord.subtype_mk _)

omit [NeZero m] in
theorem lensIncl_injective : Function.Injective (lensIncl m j) := fun x y h ↦
  LensSphere.ext_coord fun i ↦ by
    rw [← coord_lensIncl x i.2, h, coord_lensIncl]

theorem lensIncl_smul (a : Multiplicative (ZMod m))
    (x : LensSphere m fun _ : Fin (j + 1) ↦ (1 : (ZMod m)ˣ)) :
    lensIncl m j (a • x) = rootOfUnityHom m a • lensIncl m j x := by
  ext i
  rw [coord_roots_smul]
  by_cases h : i < j + 1
  · rw [coord_lensIncl _ h, coord_lensIncl _ h, LensSphere.coord_smul, Units.val_one, one_mul]
    rfl
  · rw [coord_lensIncl_of_le _ (not_lt.1 h), coord_lensIncl_of_le _ (not_lt.1 h), mul_zero]

/-- The unit sphere of the first `j` coordinates. -/
def oddSkeleton (j : ℕ) : Set InfiniteScalarSphere := {x | ∀ i, j ≤ i → x.coord i = 0}

variable (m) in
/-- The points of `S(ℂʲ⁺¹)` whose last coordinate is a nonnegative multiple of an `m`-th root of
unity. -/
def evenSkeleton (j : ℕ) : Set InfiniteScalarSphere :=
  {x | x ∈ oddSkeleton (j + 1) ∧ ∃ (b : ZMod m) (s : ℝ), 0 ≤ s ∧ x.coord j = s * ZMod.toCircle b}

omit [NeZero m] in
theorem mem_oddSkeleton_succ {x : InfiniteScalarSphere} :
    x ∈ oddSkeleton (j + 1) ↔ ∃ y, lensIncl m j y = x := by
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := x.exists_incl_eq j h
    exact ⟨LensSphere.ofCoord y.vec y.norm_vec, rfl⟩
  · rintro ⟨y, rfl⟩ i hi
    exact coord_lensIncl_of_le y hi

variable {x : LensSphere m fun _ : Fin (j + 1) ↦ (1 : (ZMod m)ˣ)}

omit [NeZero m] in
theorem lensIncl_mem_oddSkeleton :
    lensIncl m j x ∈ oddSkeleton j ↔ x ∈ LensSphere.oddSkeleton _ j := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [← coord_lensIncl x i.2, h _ hi]
  · by_cases h' : i < j + 1
    · rw [coord_lensIncl _ h', h ⟨i, h'⟩ hi]
    · exact coord_lensIncl_of_le _ (not_lt.1 h')

theorem lensIncl_mem_evenSkeleton :
    lensIncl m j x ∈ evenSkeleton m j ↔ x ∈ LensSphere.evenSkeleton _ j := by
  have h₀ := coord_lensIncl x (Nat.lt_succ_self j)
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun i hi ↦ absurd i.2 (not_lt.2 hi), fun i hi ↦ ?_⟩
    obtain rfl : i = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext hi
    rwa [h₀] at h
  · rintro ⟨-, h⟩
    exact ⟨mem_oddSkeleton_succ.2 ⟨x, rfl⟩, h₀ ▸ h _ rfl⟩

omit x

omit [NeZero m] in
theorem smul_mem_oddSkeleton (g : circleRoots m) {x : InfiniteScalarSphere}
    (hx : x ∈ oddSkeleton j) : g • x ∈ oddSkeleton j := fun i hi ↦ by
  rw [coord_roots_smul, hx i hi, mul_zero]

theorem smul_mem_evenSkeleton (g : circleRoots m) {x : InfiniteScalarSphere}
    (hx : x ∈ evenSkeleton m j) : g • x ∈ evenSkeleton m j := by
  obtain ⟨a, rfl⟩ := surjective_rootOfUnityHom m g
  obtain ⟨y, rfl⟩ := (mem_oddSkeleton_succ (m := m)).1 hx.1
  rw [← lensIncl_smul, lensIncl_mem_evenSkeleton]
  exact LensSphere.smul_mem_evenSkeleton a (lensIncl_mem_evenSkeleton.1 hx)

theorem oddSkeleton_subset_evenSkeleton : oddSkeleton j ⊆ evenSkeleton m j :=
  fun x hx ↦ ⟨fun i hi ↦ hx i (by omega), 0, 0, le_rfl, by simp [hx j le_rfl]⟩

theorem coord_ne_zero_of_mem_diff {x : InfiniteScalarSphere} (h : x ∈ oddSkeleton (j + 1))
    (h' : x ∉ oddSkeleton j) : x.coord j ≠ 0 := fun h₀ ↦ h' fun i hi ↦ by
  obtain rfl | hi := hi.eq_or_lt
  exacts [h₀, h i hi]

variable (m j) in
/-- The characteristic map of the `2j`-cell. -/
def evenCell : C(closedBall (0 : EuclideanSpace ℂ (Fin j)) 1, InfiniteScalarSphere) :=
  ⟨fun v ↦ lensIncl m j (LensSphere.evenCell _ (Nat.lt_succ_self j) v),
    (continuous_lensIncl m j).comp (ContinuousMap.continuous _)⟩

variable (m j) in
/-- The characteristic map of the `(2j+1)`-cell. -/
def oddCell : C(closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1, InfiniteScalarSphere) :=
  ⟨fun v ↦ lensIncl m j (LensSphere.oddCell _ (Nat.lt_succ_self j) v),
    (continuous_lensIncl m j).comp (ContinuousMap.continuous _)⟩

theorem evenCell_mem (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) :
    evenCell m j v ∈ evenSkeleton m j :=
  lensIncl_mem_evenSkeleton.2 (LensSphere.evenCell_mem _ v)

omit [NeZero m] in
theorem evenCell_mem_iff (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1) :
    evenCell m j v ∈ oddSkeleton j ↔ ¬ ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1 :=
  lensIncl_mem_oddSkeleton.trans (LensSphere.evenCell_mem_iff _ v)

theorem exists_smul_evenCell {y : InfiniteScalarSphere} (hy : y ∈ evenSkeleton m j)
    (hy' : y ∉ oddSkeleton j) :
    ∃ (g : circleRoots m) (v : closedBall (0 : EuclideanSpace ℂ (Fin j)) 1),
      ‖(v : EuclideanSpace ℂ (Fin j))‖ < 1 ∧ g • evenCell m j v = y := by
  obtain ⟨y, rfl⟩ := (mem_oddSkeleton_succ (m := m)).1 hy.1
  obtain ⟨a, v, hv, rfl⟩ := LensSphere.exists_smul_evenCell (Nat.lt_succ_self j)
    (lensIncl_mem_evenSkeleton.1 hy) fun h ↦ hy' (lensIncl_mem_oddSkeleton.2 h)
  exact ⟨rootOfUnityHom m a, v, hv, (lensIncl_smul _ _).symm⟩

theorem exists_smul_oddCell {y : InfiniteScalarSphere} (hy : y ∈ oddSkeleton (j + 1))
    (hy' : y ∉ evenSkeleton m j) :
    ∃ (g : circleRoots m) (v : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1),
      ‖(v : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1 ∧ g • oddCell m j v = y := by
  obtain ⟨y, rfl⟩ := (mem_oddSkeleton_succ (m := m)).1 hy
  obtain ⟨a, v, hv, rfl⟩ := LensSphere.exists_smul_oddCell (Nat.lt_succ_self j)
    (fun i hi ↦ absurd i.2 (not_lt.2 hi)) fun h ↦ hy' (lensIncl_mem_evenSkeleton.2 h)
  exact ⟨rootOfUnityHom m a, v, hv, (lensIncl_smul _ _).symm⟩

omit [NeZero m] in
theorem oddCell_mem (v : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1) :
    oddCell m j v ∈ oddSkeleton (j + 1) := mem_oddSkeleton_succ.2 ⟨_, rfl⟩

theorem oddCell_notMem {v : closedBall (0 : EuclideanSpace ℂ (Fin j) × ℝ) 1}
    (hv : ‖(v : EuclideanSpace ℂ (Fin j) × ℝ)‖ < 1) : oddCell m j v ∉ evenSkeleton m j :=
  fun h ↦ LensSphere.oddCell_notMem_evenSkeleton _ hv (lensIncl_mem_evenSkeleton.1 h)

variable (m j) in
theorem isGCellAttachment_even :
    IsGCellAttachment (circleRoots m) (oddSkeleton j) (evenSkeleton m j) (2 * j) :=
  isGCellAttachment_of_freeCell (finrank_real_euclideanSpace_complex j)
    oddSkeleton_subset_evenSkeleton (fun g _ h ↦ smul_mem_oddSkeleton g h)
    (fun g _ h ↦ smul_mem_evenSkeleton g h) (evenCell m j) evenCell_mem
    (fun v hv ↦ (evenCell_mem_iff v).2 hv.not_lt) (fun v hv h ↦ (evenCell_mem_iff v).1 h hv)
    (fun g v v' _ hv' h ↦ by
      obtain ⟨a, rfl⟩ := surjective_rootOfUnityHom m g
      have h₁ := lensIncl_injective ((lensIncl_smul _ _).trans h)
      obtain ⟨rfl, h₂, -⟩ := LensSphere.cellPoint_injective (Nat.lt_succ_self j) a hv' le_rfl
        zero_lt_one le_rfl zero_lt_one h₁
      exact ⟨map_one _, h₂⟩)
    fun _ hy hy' ↦ exists_smul_evenCell hy hy'

variable (m j) in
theorem isGCellAttachment_odd :
    IsGCellAttachment (circleRoots m) (evenSkeleton m j) (oddSkeleton (j + 1)) (2 * j + 1) := by
  have hE : finrank ℝ (EuclideanSpace ℂ (Fin j) × ℝ) = 2 * j + 1 := by
    rw [finrank_prod, finrank_real_euclideanSpace_complex, finrank_self]
  exact isGCellAttachment_of_freeCell hE (fun _ h ↦ h.1)
    (fun g _ h ↦ smul_mem_evenSkeleton g h) (fun g _ h ↦ smul_mem_oddSkeleton g h) (oddCell m j)
    oddCell_mem
    (fun _ hv ↦ lensIncl_mem_evenSkeleton.2 (LensSphere.oddCell_mem_evenSkeleton _ hv))
    (fun _ hv ↦ oddCell_notMem hv)
    (fun g _ _ hv hv' h ↦ by
      obtain ⟨a, rfl⟩ := surjective_rootOfUnityHom m g
      obtain ⟨rfl, h₂⟩ := LensSphere.oddCell_injective (Nat.lt_succ_self j) a hv hv'
        (lensIncl_injective ((lensIncl_smul _ _).trans h))
      exact ⟨map_one _, h₂⟩)
    fun _ hy hy' ↦ exists_smul_oddCell hy hy'

variable (m) in
/-- The union of the cells of dimension less than `d`. -/
def skeletonLT (d : ℕ) : Set InfiniteScalarSphere :=
  if Even d then oddSkeleton (d / 2) else evenSkeleton m (d / 2)

theorem skeletonLT_two_mul (j : ℕ) : skeletonLT m (2 * j) = oddSkeleton j := by
  rw [skeletonLT, ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left j two_pos]

theorem skeletonLT_two_mul_add_one (j : ℕ) : skeletonLT m (2 * j + 1) = evenSkeleton m j := by
  rw [skeletonLT, ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))]
  congr 1
  omega

theorem skeletonLT_two_mul_add_two (j : ℕ) : skeletonLT m (2 * j + 1 + 1) = oddSkeleton (j + 1) :=
  skeletonLT_two_mul (j + 1)

theorem range_incl (n : ℕ) : range (incl n) = oddSkeleton (n + 1) := by
  ext x
  refine ⟨?_, x.exists_incl_eq n⟩
  rintro ⟨y, rfl⟩ i hi
  exact y.coord_of_le hi

variable (m) in
/-- **The infinite sphere is a `μ_m`-complex** with one free cell in every dimension. -/
def gcwComplex : GCWComplex (circleRoots m) (univ : Set InfiniteScalarSphere) where
  skeletonLT := skeletonLT m
  skeletonLT_zero := by
    rw [show 0 = 2 * 0 from rfl, skeletonLT_two_mul]
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h₀ : (fun i ↦ ‖x.1 i‖ ^ 2) = fun _ ↦ 0 := funext fun i ↦ by
      change ‖x.coord i‖ ^ 2 = 0
      simp [hx i (Nat.zero_le i)]
    have h := x.2.2
    rw [h₀] at h
    exact one_ne_zero (h.unique hasSum_zero)
  isGCellAttachment d := by
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' d
    · rw [skeletonLT_two_mul, skeletonLT_two_mul_add_one]
      exact isGCellAttachment_even m j
    · rw [skeletonLT_two_mul_add_one, skeletonLT_two_mul_add_two]
      exact isGCellAttachment_odd m j
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := eq_univ_of_forall fun x ↦ by
    obtain ⟨n, y, rfl⟩ := x.exists_incl
    refine mem_iUnion.2 ⟨2 * (n + 1), ?_⟩
    rw [skeletonLT_two_mul, ← range_incl]
    exact mem_range_self y
  isClosed_of_inter S _ h := by
    refine isClosed_iSup_iff.2 fun n ↦ isClosed_coinduced.2 ?_
    have h₁ := (h (2 * (n + 1))).preimage (continuous_incl n)
    rwa [skeletonLT_two_mul, ← range_incl, preimage_inter, preimage_range, inter_univ] at h₁

end InfiniteScalarSphere

end TopComb
