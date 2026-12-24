module

public import TopComb.TransformationGroups.UnitaryOverDiskSingular
public import TopComb.TransformationGroups.SecondClassificationTheoremCircle
public import TauCeti.Topology.Homotopy.Extension.Ball

/-!
# The circle `N(U(n - 1))/U(n - 1)` and hemisphere sections over `S²`

Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (pp. 251–252). For
`K = U(n - 1)`, the stabilizer of `e₁` in `U(n)`, one has `N(K)/K ≅ U(1) = S¹`; the circle acts
through `d(z) = diag(z, 1, …, 1)`, which commutes with `K`. In a `U(n)`-space, two points with
isotropy group `K` in one orbit differ by exactly one `d(z)`.

Over the closed hemispheres of `S²`, parametrized by the closed unit disk of `ℂ`, a `U(n)`-space
with orbit type `U(n)/U(n - 1)` has cross sections with isotropy group `K` (the hemispheres are
contractible). Two sections over a compact space induce an equivariant map.

* `TopComb.circleU`: `z ↦ diag(z, 1, …, 1)`, a continuous homomorphism `S¹ → U(n)`.
* `TopComb.existsUnique_circleU_smul`: two points with isotropy group `U(n - 1)` in one orbit
  differ by exactly one `d(z)`.
* `TopComb.circleCoord`: the continuous function `z` with `d(z(y)) a(y) = b(y)` for two families
  `a`, `b` of such points.
* `TopComb.diskHemisphere`: the two closed hemispheres `D² → S²`.
* `TopComb.exists_equivariantMap_of_sections`: an equivariant map `G a(D) → W'`,
  `g a(z) ↦ g a'(z)`, for sections `a`, `a'` over a compact space.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Topology unitInterval

namespace TopComb

variable {m : ℕ}

/-! ### The circle in `U(n)` -/

/-- The diagonal matrix `diag(z, 1, …, 1)`. -/
def circleMat (z : ℂ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ :=
  diagonal fun i => if i = Sum.inl 0 then z else 1

theorem circleMat_mem (z : Circle) :
    circleMat (m := m) (z : ℂ) ∈ unitaryGroup (Fin 2 ⊕ Fin m) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, circleMat, diagonal_conjTranspose,
    diagonal_mul_diagonal]
  convert diagonal_one with i
  by_cases h : i = Sum.inl 0
  · simp [h, Complex.mul_conj, Circle.normSq_coe]
  · simp [h]

/-- **The circle `N(U(n - 1))/U(n - 1)`**: `z ↦ diag(z, 1, …, 1)`. -/
def circleU : Circle →* unitaryGroup (Fin 2 ⊕ Fin m) ℂ where
  toFun z := ⟨circleMat (z : ℂ), circleMat_mem z⟩
  map_one' := by
    ext i j
    simp only [circleMat, Circle.coe_one, UnitaryGroup.one_val]
    rw [← diagonal_one]
    congr 1
    funext k
    split_ifs <;> rfl
  map_mul' z w := by
    ext i j
    change Matrix.diagonal _ i j = (Matrix.diagonal _ * Matrix.diagonal _ :
      Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) i j
    rw [diagonal_mul_diagonal]
    congr 2
    funext k
    split_ifs <;> simp

theorem circleU_val (z : Circle) : (circleU (m := m) z).val = circleMat (z : ℂ) :=
  rfl

theorem continuous_circleU : Continuous (circleU (m := m)) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
  split_ifs
  · exact continuous_subtype_val
  · exact continuous_const

theorem circleMat_mulVec (z : ℂ) (v : Fin 2 ⊕ Fin m → ℂ) (i : Fin 2 ⊕ Fin m) :
    (circleMat z *ᵥ v) i = (if i = Sum.inl 0 then z else 1) * v i := by
  rw [circleMat, mulVec_diagonal]

/-- **`diag(z, 1, …, 1)` commutes with `U(n - 1)`.** -/
theorem commute_circleU {A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ} (hA : A ∈ unitaryStabOne m)
    (z : Circle) : A * circleU z = circleU z * A := by
  ext i j
  change (A.val * circleMat (z : ℂ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) i j =
    (circleMat (z : ℂ) * A.val : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) i j
  rw [circleMat, mul_diagonal, diagonal_mul]
  have h := apply_eq_of_mem_unitaryVecStab hA
  by_cases hi : i = Sum.inl 0 <;> by_cases hj : j = Sum.inl 0
  · subst hi hj; ring
  · subst hi; simp [hj, (h j).2]
  · subst hj; simp [hi, (h i).1]
  · simp [hi, hj]

theorem circleU_mem_iff (z : Circle) : circleU (m := m) z ∈ unitaryStabOne m ↔ z = 1 := by
  rw [unitaryStabOne, mem_unitaryVecStab, circleU_val]
  constructor
  · intro h
    have := congrFun h (Sum.inl 0)
    rw [circleMat_mulVec] at this
    exact Subtype.ext (by simpa using this)
  · rintro rfl
    funext i
    rw [circleMat_mulVec]
    split_ifs <;> simp

/-- The diagonal unitary matrix with `-1` at `e_k` and `1` elsewhere. -/
def unitaryFlipAt (k : Fin 2 ⊕ Fin m) : unitaryGroup (Fin 2 ⊕ Fin m) ℂ :=
  ⟨diagonal fun i => if i = k then -1 else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one with i
    by_cases h : i = k <;> simp [h]⟩

/-- **Vectors fixed by `U(n - 1)` lie in `ℂ e₁`.** -/
theorem apply_eq_zero_of_le_stabOne {v : Fin 2 ⊕ Fin m → ℂ}
    (hv : unitaryStabOne m ≤ unitaryVecStab v) {k : Fin 2 ⊕ Fin m} (hk : k ≠ Sum.inl 0) :
    v k = 0 := by
  have hmem : unitaryFlipAt k ∈ unitaryStabOne m := by
    rw [unitaryStabOne, mem_unitaryVecStab]
    funext i
    change (Matrix.diagonal _ *ᵥ _) i = _
    rw [mulVec_diagonal]
    by_cases h : i = k
    · subst h; simp [hk]
    · simp [h]
  have := congrFun (mem_unitaryVecStab.1 (hv hmem)) k
  change (Matrix.diagonal _ *ᵥ v) _ = _ at this
  rw [mulVec_diagonal] at this
  simp only [↓reduceIte] at this
  linear_combination -this / 2

/-- **`N(U(n - 1))/U(n - 1) = S¹` acts simply transitively on points with isotropy group
`U(n - 1)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 251). In a `U(n)`-space,
if `y` and `y' ∈ U(n) y` both have isotropy group `U(n - 1)`, there is exactly one `z ∈ S¹` with
`diag(z, 1, …, 1) y = y'`. -/
theorem existsUnique_circleU_smul {Y : Type*} [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) Y]
    {y y' : Y} (hy : stabilizer _ y = unitaryStabOne m) (hy' : stabilizer _ y' = unitaryStabOne m)
    (hyy' : y' ∈ orbit (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) y) :
    ∃! z : Circle, circleU (m := m) z • y = y' := by
  obtain ⟨g, rfl⟩ := hyy'
  beta_reduce at hy' ⊢
  rw [stabilizer_smul_eq_stabilizer_map_conj, hy, unitaryStabOne, unitaryVecStab_map_conj] at hy'
  set v := g.val *ᵥ unitVec (Sum.inl 0) with hv
  have hle : unitaryStabOne m ≤ unitaryVecStab v := hy'.symm.le
  have hzero : ∀ k, k ≠ Sum.inl 0 → v k = 0 := fun k hk => apply_eq_zero_of_le_stabOne hle hk
  have hcol : ∀ i, v i = g.val i (Sum.inl 0) := fun i => by
    rw [hv, mulVec_single_one, col_apply]
  have hnorm : Complex.normSq (v (Sum.inl 0)) = 1 := by
    have h := sum_normSq_col g (Sum.inl 0)
    rw [Finset.sum_eq_single (Sum.inl 0) (fun k _ hk => by rw [← hcol, hzero k hk]; simp)
      (by simp), ← hcol] at h
    exact_mod_cast h
  have hn : ‖v (Sum.inl 0)‖ = 1 := by
    have h := Complex.normSq_eq_norm_sq (v (Sum.inl 0))
    rw [hnorm] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm
  let z : Circle := ⟨v (Sum.inl 0), mem_sphere_zero_iff_norm.2 hn⟩
  have hvz : v = circleMat (z : ℂ) *ᵥ unitVec (Sum.inl 0) := by
    funext i
    rw [circleMat_mulVec]
    by_cases hi : i = Sum.inl 0
    · subst hi; simp [z]
    · simp [hi, hzero i hi]
  have hmem : (circleU z)⁻¹ * g ∈ unitaryStabOne m := by
    rw [unitaryStabOne, mem_unitaryVecStab, UnitaryGroup.mul_val, ← mulVec_mulVec, ← hv,
      inv_mulVec_eq_iff, hvz, circleU_val]
  have hex : circleU (m := m) z • y = g • y := by
    rw [← hy] at hmem
    calc circleU z • y = circleU z • (((circleU z)⁻¹ * g) • y) := by
          rw [mem_stabilizer_iff.1 hmem]
      _ = g • y := by rw [smul_smul, mul_inv_cancel_left]
  refine ⟨z, hex, fun w hw => ?_⟩
  rw [← hex, ← inv_smul_eq_iff, smul_smul, ← mem_stabilizer_iff, hy, ← map_inv, ← map_mul,
    circleU_mem_iff] at hw
  exact (inv_mul_eq_one.1 hw).symm

/-- Conjugating by `diag(z, 1, …, 1)` does not change an isotropy group `U(n - 1)`. -/
theorem stabilizer_circleU_smul {Y : Type*} [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) Y]
    {y : Y} (hy : stabilizer _ y = unitaryStabOne m) (z : Circle) :
    stabilizer _ (circleU (m := m) z • y) = unitaryStabOne m := by
  ext h
  rw [mem_stabilizer_iff, ← inv_smul_eq_iff, smul_smul, smul_smul, ← mem_stabilizer_iff, hy]
  constructor
  · intro hh
    have hc := commute_circleU hh z
    have : h = (circleU z)⁻¹ * h * circleU z := by
      calc h = circleU z * ((circleU z)⁻¹ * h * circleU z) * (circleU z)⁻¹ := by group
        _ = (circleU z)⁻¹ * h * circleU z * circleU z * (circleU z)⁻¹ := by rw [← hc]
        _ = _ := by group
    rw [this]
    exact hh
  · intro hh
    rw [mul_assoc, commute_circleU hh, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hh

/-! ### Circle coordinates -/

section Coord

variable {Y F : Type*} [TopologicalSpace Y] [TopologicalSpace F]
  [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F]
  [ContinuousSMul (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) F] [T2Space F]

/-- Two families of points with isotropy group `U(n - 1)`, pointwise in one orbit. -/
def IsCircleRelated (a b : Y → F) : Prop :=
  ∀ y, stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a y) = unitaryStabOne m ∧
    stabilizer (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (b y) = unitaryStabOne m ∧
      b y ∈ orbit (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (a y)

/-- **The circle coordinate** of `b` relative to `a`: the continuous function `z : Y → S¹` with
`diag(z(y), 1, …, 1) a(y) = b(y)`. -/
def circleCoord (a b : C(Y, F)) (h : IsCircleRelated (m := m) a b) : C(Y, Circle) where
  toFun y := (existsUnique_circleU_smul (h y).1 (h y).2.1 (h y).2.2).exists.choose
  continuous_toFun := by
    refine continuous_of_isClosed_graph ?_
    have : Function.graph (fun y => (existsUnique_circleU_smul (h y).1 (h y).2.1
        (h y).2.2).exists.choose) =
        {q : Y × Circle | circleU (m := m) q.2 • a q.1 = b q.1} := by
      ext ⟨y, z⟩
      change _ = z ↔ _
      have hu := existsUnique_circleU_smul (h y).1 (h y).2.1 (h y).2.2
      exact ⟨fun e => e ▸ hu.exists.choose_spec, fun e => (hu.unique e
        hu.exists.choose_spec).symm⟩
    rw [this]
    exact isClosed_eq ((continuous_circleU.comp continuous_snd).smul
      (a.continuous.comp continuous_fst)) (b.continuous.comp continuous_fst)

theorem circleCoord_smul (a b : C(Y, F)) (h : IsCircleRelated (m := m) a b) (y : Y) :
    circleU (m := m) (circleCoord a b h y) • a y = b y :=
  (existsUnique_circleU_smul (h y).1 (h y).2.1 (h y).2.2).exists.choose_spec

theorem circleCoord_eq_iff (a b : C(Y, F)) (h : IsCircleRelated (m := m) a b) (y : Y)
    (z : Circle) : circleCoord a b h y = z ↔ circleU (m := m) z • a y = b y :=
  ⟨fun e => e ▸ circleCoord_smul a b h y, fun e =>
    ((existsUnique_circleU_smul (h y).1 (h y).2.1 (h y).2.2).unique (circleCoord_smul a b h y)
      e)⟩

end Coord

/-! ### Hemispheres -/

/-- The closed unit disk of `ℂ`. -/
abbrev DiskTwo : Type :=
  closedBall (0 : ℂ) 1

instance : ContractibleSpace DiskTwo :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩

theorem hereditarilyParacompact_diskTwo : HereditarilyParacompact DiskTwo :=
  HereditarilyParacompact.of_metrizableSpace

/-- The inclusion `S¹ → D²`. -/
def circleToDisk : C(Circle, DiskTwo) :=
  ⟨fun z => ⟨z, sphere_subset_closedBall z.2⟩, continuous_subtype_val.subtype_mk _⟩

theorem norm_le_one_diskTwo (z : DiskTwo) : ‖(z : ℂ)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 z.2

/-- The height `√(1 - |z|²)` over a point of the disk. -/
def diskHeight (z : ℂ) : ℝ :=
  Real.sqrt (1 - ‖z‖ ^ 2)

theorem diskHeight_sq {z : ℂ} (hz : ‖z‖ ≤ 1) : diskHeight z ^ 2 = 1 - ‖z‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg z])

/-- The point `(Re z, Im z, ε √(1 - |z|²))` of `ℝ³`. -/
def hemispherePoint (ε : ℝ) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z.re, z.im, ε * diskHeight z]

theorem hemispherePoint_apply_zero (ε : ℝ) (z : ℂ) : hemispherePoint ε z 0 = z.re :=
  rfl

theorem hemispherePoint_apply_one (ε : ℝ) (z : ℂ) : hemispherePoint ε z 1 = z.im :=
  rfl

theorem hemispherePoint_apply_two (ε : ℝ) (z : ℂ) :
    hemispherePoint ε z 2 = ε * diskHeight z :=
  rfl

theorem norm_hemispherePoint {ε : ℝ} (hε : ε ^ 2 = 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖hemispherePoint ε z‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, hemispherePoint_apply_zero, hemispherePoint_apply_one,
    hemispherePoint_apply_two]
  rw [mul_pow, hε, one_mul, diskHeight_sq hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- **The closed hemispheres** `D² → S²`, `z ↦ (Re z, Im z, ε √(1 - |z|²))` for `ε = ±1`. -/
def diskHemisphere {ε : ℝ} (hε : ε ^ 2 = 1) : C(DiskTwo, SphereTwo) :=
  ⟨fun z => ⟨hemispherePoint ε z, mem_sphere_zero_iff_norm.2
    (norm_hemispherePoint hε (norm_le_one_diskTwo z))⟩, by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_norm.comp continuous_subtype_val).pow 2)))⟩

theorem diskHemisphere_apply {ε : ℝ} (hε : ε ^ 2 = 1) (z : DiskTwo) :
    (diskHemisphere hε z : EuclideanSpace ℝ (Fin 3)) = hemispherePoint ε z :=
  rfl

theorem hemisphereSign_one : (1 : ℝ) ^ 2 = 1 := one_pow 2

theorem hemisphereSign_neg_one : (-1 : ℝ) ^ 2 = 1 := by norm_num

theorem diskHemisphere_injective {ε : ℝ} (hε : ε ^ 2 = 1) :
    Function.Injective (diskHemisphere hε) := by
  intro z w h
  have h0 := congrArg (fun x : SphereTwo => (x : EuclideanSpace ℝ (Fin 3)) 0) h
  have h1 := congrArg (fun x : SphereTwo => (x : EuclideanSpace ℝ (Fin 3)) 1) h
  exact Subtype.ext (Complex.ext h0 h1)

theorem isClosedEmbedding_hemisphere {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsClosedEmbedding (diskHemisphere hε) :=
  (diskHemisphere hε).continuous.isClosedEmbedding (diskHemisphere_injective hε)

/-- The two hemispheres agree on the equator. -/
theorem diskHemisphere_circleToDisk (z : Circle) :
    diskHemisphere hemisphereSign_one (circleToDisk z) =
      diskHemisphere hemisphereSign_neg_one (circleToDisk z) := by
  have h : diskHeight ((circleToDisk z : DiskTwo) : ℂ) = 0 := by
    change Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) = 0
    simp
  refine Subtype.ext ?_
  rw [diskHemisphere_apply, diskHemisphere_apply, hemispherePoint, hemispherePoint, h, mul_zero,
    mul_zero]

/-- Points of both hemispheres lie on the equator. -/
theorem exists_circle_of_hemisphere_eq {z w : DiskTwo}
    (h : diskHemisphere hemisphereSign_one z = diskHemisphere hemisphereSign_neg_one w) :
    ∃ u : Circle, circleToDisk u = z ∧ z = w := by
  have h0 := congrArg (fun x : SphereTwo => (x : EuclideanSpace ℝ (Fin 3)) 0) h
  have h1 := congrArg (fun x : SphereTwo => (x : EuclideanSpace ℝ (Fin 3)) 1) h
  have h2 := congrArg (fun x : SphereTwo => (x : EuclideanSpace ℝ (Fin 3)) 2) h
  have hzw : z = w := Subtype.ext (Complex.ext h0 h1)
  subst hzw
  change 1 * diskHeight z = -1 * diskHeight z at h2
  have hh : diskHeight z = 0 := by linarith
  have hsq := diskHeight_sq (norm_le_one_diskTwo z)
  rw [hh] at hsq
  have hn : ‖(z : ℂ)‖ = 1 := by nlinarith [norm_nonneg (z : ℂ)]
  exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hn⟩, Subtype.ext rfl, rfl⟩

/-- **The two hemispheres cover `S²`.** -/
theorem range_hemisphere_union :
    range (diskHemisphere hemisphereSign_one) ∪ range (diskHemisphere hemisphereSign_neg_one) =
      univ := by
  refine eq_univ_of_forall fun x => ?_
  let z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 3)) 0, (x : EuclideanSpace ℝ (Fin 3)) 1⟩
  have hx := SphereTwo.norm_eq x
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at hx
  simp only [Real.norm_eq_abs, sq_abs] at hx
  have hz : ‖z‖ ^ 2 =
      (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hz1 : ‖z‖ ≤ 1 := by
    rw [← abs_norm, ← abs_one, ← sq_le_sq]
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 2)]
  have hheight : diskHeight z = |(x : EuclideanSpace ℝ (Fin 3)) 2| := by
    rw [diskHeight, hz, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  let zd : DiskTwo := ⟨z, mem_closedBall_zero_iff.2 hz1⟩
  have key : ∀ {ε : ℝ} (hε : ε ^ 2 = 1), ε * |(x : EuclideanSpace ℝ (Fin 3)) 2| =
      (x : EuclideanSpace ℝ (Fin 3)) 2 → diskHemisphere hε zd = x := fun hε he => by
    refine Subtype.ext ?_
    rw [diskHemisphere_apply]
    ext i
    fin_cases i
    · rfl
    · rfl
    · change _ * diskHeight z = _
      rw [hheight, he]
      rfl
  rcases le_total 0 ((x : EuclideanSpace ℝ (Fin 3)) 2) with h | h
  · exact Or.inl ⟨zd, key hemisphereSign_one (by rw [abs_of_nonneg h, one_mul])⟩
  · exact Or.inr ⟨zd, key hemisphereSign_neg_one (by rw [abs_of_nonpos h]; ring)⟩

/-! ### Equivariant maps from sections -/

section Sections

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {W W' D : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  [TopologicalSpace W'] [MulAction G W'] [ContinuousSMul G W'] [TopologicalSpace D]
  [CompactSpace D]

/-- **An equivariant map from sections.** Let `a : D → W` and `a' : D → W'` be maps on a compact
space with `g a(z) ↦ g a'(z)` well defined, and let `S ⊆ W` be an invariant set made of the points
`g a(z)`. Then `g a(z) ↦ g a'(z)` is an equivariant map `S → W'`: `G × D → S` is a closed
surjection. -/
theorem exists_equivariantMap_of_sections (S : SubMulAction G W) (a : C(D, W)) (a' : C(D, W'))
    (haS : ∀ z, a z ∈ S) (hS : ∀ w ∈ S, ∃ (g : G) (z : D), w = g • a z)
    (hwd : ∀ (g g' : G) (z z' : D), g • a z = g' • a z' → g • a' z = g' • a' z') :
    ∃ f : EquivariantMap G S W', ∀ (w : S) (g : G) (z : D), (w : W) = g • a z →
      f w = g • a' z := by
  let π : G × D → S := fun p => ⟨p.1 • a p.2, S.smul_mem _ (haS _)⟩
  have hπc : Continuous π :=
    (continuous_fst.smul (a.continuous.comp continuous_snd)).subtype_mk _
  have hπs : Function.Surjective π := fun w => by
    obtain ⟨g, z, h⟩ := hS w w.2
    exact ⟨(g, z), Subtype.ext h.symm⟩
  have hq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  choose gz hgz using fun w : S => hπs w
  let f : S → W' := fun w => (gz w).1 • a' (gz w).2
  have hfπ : ∀ p, f (π p) = p.1 • a' p.2 := fun p =>
    hwd _ _ _ _ (congrArg Subtype.val (hgz (π p)))
  have hfc : Continuous f := by
    rw [hq.continuous_iff]
    have : f ∘ π = fun p => p.1 • a' p.2 := funext hfπ
    rw [this]
    exact continuous_fst.smul (a'.continuous.comp continuous_snd)
  have hf : ∀ (w : S) (g : G) (z : D), (w : W) = g • a z → f w = g • a' z := fun w g z h => by
    have : w = π (g, z) := Subtype.ext h
    rw [this, hfπ]
  refine ⟨⟨⟨f, hfc⟩, fun g w => ?_⟩, hf⟩
  change f (g • w) = g • f w
  obtain ⟨⟨g', z⟩, rfl⟩ := hπs w
  rw [hf (g • π (g', z)) (g * g') z (by change g • g' • a z = _; rw [smul_smul]), hfπ, smul_smul]

end Sections

end TopComb
