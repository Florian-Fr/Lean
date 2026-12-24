module

public import TopComb.TransformationGroups.UnitaryOverDiskGroup
public import TopComb.Dimension.Sphere

/-!
# The groups `Sp(n) ⊇ Sp(n - 1) ⊇ Sp(n - 2)`

The groups of the quaternionic case of Bredon, *Introduction to Compact Transformation Groups*,
Example V.5.2 (p. 252), for `n = m + 2`, with `ℍⁿ = ℍ² × ℍᵐ` indexed by `Fin 2 ⊕ Fin m`.

* `TopComb.QuatUnitary ι`: the group `Sp(n)` of unitary quaternionic matrices, acting on columns.
* `TopComb.isFiniteDimRealLieGroup_quatUnitary`: `Sp(n)` is a compact Lie group.
* `TopComb.exists_quatUnitary_mulVec_eq`: for `u, w ∈ ℍⁿ` with `|u| = |w|` there is a matrix of
  `Sp(n)` that takes `u` to `w` and fixes the vectors orthogonal to `u - w`.
* `TopComb.exists_quatUnitary_pair`: pairs with equal Gram matrices lie in one orbit.
* `TopComb.quatStabOne m`, `TopComb.quatStabTwo m`: the groups `Sp(n - 1)` and `Sp(n - 2)`, the
  isotropy groups of `e₀` and of the pair `e₀, e₁`.
* `TopComb.exists_quatFixedHomeomorph`: `(Sp(n)/Sp(n - 1))^{Sp(n - 2)} = S⁷`.
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric Quaternion

namespace TopComb

/-! ### `Sp(n)` is a compact Lie group -/

section Lie

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- **The group `Sp(n)`** of unitary quaternionic `n × n` matrices. -/
abbrev QuatUnitary : Type _ := unitary (Matrix ι ι ℍ[ℝ])

variable {ι}

theorem QuatUnitary.star_mul (A : QuatUnitary ι) : A.1ᴴ * A.1 = 1 :=
  Unitary.star_mul_self_of_mem A.2

theorem QuatUnitary.mul_star (A : QuatUnitary ι) : A.1 * A.1ᴴ = 1 :=
  Unitary.mul_star_self_of_mem A.2

theorem QuatUnitary.inv_mulVec (A : QuatUnitary ι) (v : ι → ℍ[ℝ]) :
    (A⁻¹).1 *ᵥ A.1 *ᵥ v = v := by
  change A.1ᴴ *ᵥ A.1 *ᵥ v = v
  rw [mulVec_mulVec, A.star_mul, one_mulVec]

theorem QuatUnitary.mulVec_inv (A : QuatUnitary ι) (v : ι → ℍ[ℝ]) :
    A.1 *ᵥ (A⁻¹).1 *ᵥ v = v := by
  change A.1 *ᵥ A.1ᴴ *ᵥ v = v
  rw [mulVec_mulVec, A.mul_star, one_mulVec]

theorem QuatUnitary.mul_mulVec (A B : QuatUnitary ι) (v : ι → ℍ[ℝ]) :
    (A * B).1 *ᵥ v = A.1 *ᵥ B.1 *ᵥ v :=
  (mulVec_mulVec v A.1 B.1).symm

/-- `Sp(n)` preserves the quaternionic products `u* v`. -/
theorem QuatUnitary.star_mulVec_dotProduct (A : QuatUnitary ι) (u v : ι → ℍ[ℝ]) :
    star (A.1 *ᵥ u) ⬝ᵥ (A.1 *ᵥ v) = star u ⬝ᵥ v := by
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, A.star_mul, vecMul_one]

omit [DecidableEq ι] in
/-- `u* u` is the real number `∑ |uᵢ|²`. -/
theorem star_dotProduct_self (u : ι → ℍ[ℝ]) :
    star u ⬝ᵥ u = ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [dotProduct]
  refine Eq.trans ?_ (map_sum (algebraMap ℝ ℍ[ℝ]) _ _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq]
  rfl

omit [DecidableEq ι] in
theorem star_dotProduct_self_eq_iff {u v : ι → ℍ[ℝ]} :
    star u ⬝ᵥ u = star v ⬝ᵥ v ↔ ∑ i, ‖u i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [star_dotProduct_self, star_dotProduct_self, Quaternion.coe_inj]

theorem QuatUnitary.sum_norm_sq (A : QuatUnitary ι) (u : ι → ℍ[ℝ]) :
    ∑ i, ‖(A.1 *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
  star_dotProduct_self_eq_iff.1 (A.star_mulVec_dotProduct u u)

theorem QuatUnitary.norm_apply_le (A : QuatUnitary ι) (i j : ι) : ‖A.1 i j‖ ≤ 1 := by
  have h := A.sum_norm_sq (Pi.single j 1)
  rw [mulVec_single_one, Finset.sum_eq_single (a := j) (f := fun i =>
    ‖(Pi.single j 1 : ι → ℍ[ℝ]) i‖ ^ 2) (fun k _ hk => by simp [hk]) (by simp)] at h
  have h1 := Finset.single_le_sum (f := fun i => ‖A.1.col j i‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [h] at h1
  simp only [Pi.single_eq_same, norm_one, one_pow, col_apply] at h1
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h1

instance : CompactSpace (QuatUnitary ι) := by
  refine isCompact_iff_compactSpace (s := (unitary (Matrix ι ι ℍ[ℝ]) :
    Set (Matrix ι ι ℍ[ℝ]))).1 ?_
  have hs : IsCompact (univ.pi fun _ : ι => univ.pi fun _ : ι => closedBall (0 : ℍ[ℝ]) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hs.of_isClosed_subset ?_ fun A hA i _ j _ => ?_
  · exact isClosed_unitary (R := Matrix ι ι ℍ[ℝ])
  · exact mem_closedBall_zero_iff.2 (QuatUnitary.norm_apply_le ⟨A, hA⟩ i j)

/-- `A ↦ (v ↦ A v)`, a real linear map from quaternionic matrices to endomorphisms of `ℍⁿ`. -/
def quatMulVec : Matrix ι ι ℍ[ℝ] →ₗ[ℝ] (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ]) where
  toFun A := LinearMap.toContinuousLinearMap
    { toFun := fun v => A *ᵥ v
      map_add' := mulVec_add A
      map_smul' := fun r v => mulVec_smul A r v }
  map_add' A B := by ext1 v; exact add_mulVec A B v
  map_smul' r A := by ext1 v; exact smul_mulVec r A v

/-- A compact group with a faithful continuous representation on a finite-dimensional real vector
space is a Lie group, as a closed subgroup of the general linear group. -/
theorem isFiniteDimRealLieGroup_of_faithful {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : G →* (E →L[ℝ] E)) (hρ : Continuous ρ) (hinj : Function.Injective ρ) :
    TopologicalGroup.IsFiniteDimRealLieGroup G := by
  let ψ : G →* (E →L[ℝ] E)ˣ := ρ.toHomUnits
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hψ : Continuous ψ :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr hρ
  have hψi : Function.Injective ψ := fun a b h => hinj (congrArg Units.val h)
  have hcl : IsClosed (SetLike.coe ψ.range) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hψ).isClosed
  let I := modelWithCornersSelf ℝ (E →L[ℝ] E)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hcl
  let _ := d.chartedSpace
  have _ := d.lieGroup
  exact (isFiniteDimRealLieGroup_of_lieGroup
    (modelWithCornersSelf ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) ψ.range).toSubmodule)
      ψ.range).of_continuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩ (hψ.isClosedEmbedding hψi).isEmbedding)

variable (ι) in
/-- **`Sp(n)` is a Lie group**, as a closed subgroup of the general linear group of the real vector
space `ℍⁿ`. -/
theorem isFiniteDimRealLieGroup_quatUnitary :
    TopologicalGroup.IsFiniteDimRealLieGroup (QuatUnitary ι) := by
  refine isFiniteDimRealLieGroup_of_faithful (E := ι → ℍ[ℝ])
    { toFun := fun A => quatMulVec A.1
      map_one' := by ext1 v; exact one_mulVec v
      map_mul' := fun A B => by ext1 v; exact (mulVec_mulVec v A.1 B.1).symm }
    ((LinearMap.continuous_of_finiteDimensional quatMulVec).comp continuous_subtype_val) ?_
  intro a b h
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have h' := congrFun (congrArg (fun f : (ι → ℍ[ℝ]) →L[ℝ] (ι → ℍ[ℝ]) => f (Pi.single j 1)) h) i
  change (a.1 *ᵥ _) i = (b.1 *ᵥ _) i at h'
  rwa [mulVec_single_one, mulVec_single_one] at h'

/-! ### Transitivity -/

/-- The matrix `d c d*` of a vector `d` and a quaternion `c`. -/
def quatOuter (d : ι → ℍ[ℝ]) (c : ℍ[ℝ]) : Matrix ι ι ℍ[ℝ] :=
  Matrix.of fun i j => d i * c * star (d j)

omit [DecidableEq ι] in
theorem quatOuter_mulVec (d : ι → ℍ[ℝ]) (c : ℍ[ℝ]) (v : ι → ℍ[ℝ]) (i : ι) :
    (quatOuter d c *ᵥ v) i = d i * c * (star d ⬝ᵥ v) := by
  rw [mulVec, dotProduct, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

omit [DecidableEq ι] in
theorem quatOuter_mul (d : ι → ℍ[ℝ]) (a b : ℍ[ℝ]) :
    quatOuter d a * quatOuter d b = quatOuter d (a * (star d ⬝ᵥ d) * b) := by
  ext1 i j
  rw [Matrix.mul_apply]
  simp only [quatOuter, of_apply, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem conjTranspose_quatOuter (d : ι → ℍ[ℝ]) (c : ℍ[ℝ]) :
    (quatOuter d c)ᴴ = quatOuter d (star c) := by
  ext1 i j
  simp [quatOuter, conjTranspose_apply, mul_assoc]

theorem quatOuter_combine (d : ι → ℍ[ℝ]) {a b : ℍ[ℝ]} (h : a * (star d ⬝ᵥ d) * b = a + b) :
    (1 - quatOuter d a) * (1 - quatOuter d b) = 1 := by
  have h1 : quatOuter d (a + b) = quatOuter d a + quatOuter d b := by
    ext1 i j
    simp only [quatOuter, of_apply, Matrix.add_apply, mul_add, add_mul]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, quatOuter_mul, h, Matrix.one_mul,
    Matrix.one_mul, Matrix.mul_one, h1]
  abel

/-- **Vectors of equal length lie in one orbit of `Sp(n)`**: if `u* u = w* w`, then some
`A ∈ Sp(n)` satisfies `A u = w`, and `A v = v` for every `v` orthogonal to `u - w`. With
`d = u - w` and `s = d* u`, it is `A = 1 - d s⁻¹ d*`. -/
theorem exists_quatUnitary_mulVec_eq {u w : ι → ℍ[ℝ]} (h : star u ⬝ᵥ u = star w ⬝ᵥ w) :
    ∃ A : QuatUnitary ι, A.1 *ᵥ u = w ∧
      ∀ v : ι → ℍ[ℝ], star (u - w) ⬝ᵥ v = 0 → A.1 *ᵥ v = v := by
  set d := u - w with hd
  set s := star d ⬝ᵥ u with hs
  have hdd : star d ⬝ᵥ d = s + star s := by
    have h1 : star s = star u ⬝ᵥ d := by rw [hs, star_dotProduct, star_star]
    rw [h1, hs, hd, star_sub, sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub, h]
    abel
  by_cases h0 : s = 0
  · have h1 : u = w := by
      rw [h0, star_zero, add_zero, star_dotProduct_self, ← Quaternion.coe_zero,
        Quaternion.coe_inj, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _] at hdd
      funext i
      have h2 := hdd i (Finset.mem_univ i)
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    exact ⟨1, by rw [← h1]; exact one_mulVec u, fun v _ => one_mulVec v⟩
  · have h0' : star s ≠ 0 := star_ne_zero.2 h0
    have e1 : star s⁻¹ * (star d ⬝ᵥ d) * s⁻¹ = star s⁻¹ + s⁻¹ := by
      rw [hdd, star_inv₀, mul_add, add_mul, mul_assoc, mul_inv_cancel₀ h0, mul_one,
        inv_mul_cancel₀ h0', one_mul]
    have e2 : s⁻¹ * (star d ⬝ᵥ d) * star s⁻¹ = s⁻¹ + star s⁻¹ := by
      rw [hdd, star_inv₀, mul_add, add_mul, mul_assoc (s⁻¹) (star s), mul_inv_cancel₀ h0', mul_one,
        inv_mul_cancel₀ h0, one_mul, add_comm]
    have hstar : star (1 - quatOuter d s⁻¹) = 1 - quatOuter d (star s⁻¹) := by
      rw [star_sub, star_one, star_eq_conjTranspose, conjTranspose_quatOuter]
    refine ⟨⟨1 - quatOuter d s⁻¹, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩, ?_, fun v hv => ?_⟩
    · rw [hstar]; exact quatOuter_combine d e1
    · rw [hstar]; exact quatOuter_combine d e2
    · funext i
      change ((1 - quatOuter d s⁻¹) *ᵥ u) i = w i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, quatOuter_mulVec, ← hs, mul_assoc,
        inv_mul_cancel₀ h0, mul_one, hd, Pi.sub_apply, sub_sub_cancel]
    · funext i
      change ((1 - quatOuter d s⁻¹) *ᵥ v) i = v i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, quatOuter_mulVec, hv, mul_zero, sub_zero]

/-- **Pairs with equal Gram matrices lie in one orbit of `Sp(n)`.** -/
theorem exists_quatUnitary_pair {u v u' v' : ι → ℍ[ℝ]} (hu : star u ⬝ᵥ u = star u' ⬝ᵥ u')
    (hv : star v ⬝ᵥ v = star v' ⬝ᵥ v') (huv : star u ⬝ᵥ v = star u' ⬝ᵥ v') :
    ∃ A : QuatUnitary ι, A.1 *ᵥ u = u' ∧ A.1 *ᵥ v = v' := by
  obtain ⟨A, hA, -⟩ := exists_quatUnitary_mulVec_eq hu
  obtain ⟨B, hB, hB'⟩ := exists_quatUnitary_mulVec_eq (u := A.1 *ᵥ v) (w := v')
    ((A.star_mulVec_dotProduct v v).trans hv)
  refine ⟨B * A, ?_, by rw [QuatUnitary.mul_mulVec, hB]⟩
  rw [QuatUnitary.mul_mulVec, hA]
  refine hB' u' ?_
  rw [star_dotProduct, dotProduct_sub, ← huv, ← hA, A.star_mulVec_dotProduct, sub_self, star_zero]

end Lie

/-! ### Isotropy groups of vectors -/

section Stab

variable {m : ℕ}

/-- The basis vector `eᵢ` of `ℍⁿ = ℍ^{Fin 2 ⊕ Fin m}`. -/
abbrev quatVec (i : Fin 2 ⊕ Fin m) : Fin 2 ⊕ Fin m → ℍ[ℝ] :=
  Pi.single i 1

/-- **The isotropy group of a vector** `v ∈ ℍⁿ` in `Sp(n)`. -/
def quatVecStab (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) : Subgroup (QuatUnitary (Fin 2 ⊕ Fin m)) where
  carrier := {A | A.1 *ᵥ v = v}
  mul_mem' {A B} hA hB := by
    change (A * B).1 *ᵥ v = v
    rw [QuatUnitary.mul_mulVec, hB, hA]
  one_mem' := one_mulVec v
  inv_mem' {A} hA := by
    change (A⁻¹).1 *ᵥ v = v
    conv_lhs => rw [← show A.1 *ᵥ v = v from hA]
    rw [A.inv_mulVec]

theorem mem_quatVecStab {v : Fin 2 ⊕ Fin m → ℍ[ℝ]} {A : QuatUnitary (Fin 2 ⊕ Fin m)} :
    A ∈ quatVecStab v ↔ A.1 *ᵥ v = v :=
  Iff.rfl

theorem isClosed_quatVecStab (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) :
    IsClosed (quatVecStab v : Set (QuatUnitary (Fin 2 ⊕ Fin m))) :=
  isClosed_eq (continuous_subtype_val.matrix_mulVec continuous_const) continuous_const

/-- Conjugating the isotropy group of `v` by `c` gives the isotropy group of `c v`. -/
theorem quatVecStab_map_conj (c : QuatUnitary (Fin 2 ⊕ Fin m)) (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) :
    (quatVecStab v).map (MulAut.conj c).toMonoidHom = quatVecStab (c.1 *ᵥ v) := by
  ext g
  rw [mem_map_conj_iff, mem_quatVecStab, mem_quatVecStab, QuatUnitary.mul_mulVec,
    QuatUnitary.mul_mulVec]
  constructor
  · intro h
    have h' := congrArg (c.1 *ᵥ ·) h
    simpa only [QuatUnitary.mulVec_inv] using h'
  · intro h
    rw [h, c.inv_mulVec]

variable (m) in
/-- **The subgroup `Sp(n - 1)`**: the isotropy group of `e₀`. -/
def quatStabOne : Subgroup (QuatUnitary (Fin 2 ⊕ Fin m)) :=
  quatVecStab (quatVec (Sum.inl 0))

variable (m) in
/-- **The subgroup `Sp(n - 2)`**: the isotropy group of `e₀` and `e₁`. -/
def quatStabTwo : Subgroup (QuatUnitary (Fin 2 ⊕ Fin m)) :=
  quatVecStab (quatVec (Sum.inl 0)) ⊓ quatVecStab (quatVec (Sum.inl 1))

theorem quatStabTwo_le_one : quatStabTwo m ≤ quatStabOne m :=
  inf_le_left

theorem isClosed_quatStabOne : IsClosed (quatStabOne m : Set (QuatUnitary (Fin 2 ⊕ Fin m))) :=
  isClosed_quatVecStab _

theorem isClosed_quatStabTwo : IsClosed (quatStabTwo m : Set (QuatUnitary (Fin 2 ⊕ Fin m))) :=
  (isClosed_quatVecStab _).inter (isClosed_quatVecStab _)

theorem apply_of_mem_quatVecStab {A : QuatUnitary (Fin 2 ⊕ Fin m)} {k : Fin 2 ⊕ Fin m}
    (hA : A ∈ quatVecStab (quatVec k)) (i : Fin 2 ⊕ Fin m) :
    A.1 i k = quatVec k i := by
  have := congrFun (mem_quatVecStab.1 hA) i
  rwa [mulVec_single_one] at this

/-- The diagonal matrix with a unit quaternion `q` at `e_k` and `1` elsewhere. -/
def quatDiag (k : Fin 2 ⊕ Fin m) : sphere (0 : ℍ[ℝ]) 1 →* QuatUnitary (Fin 2 ⊕ Fin m) where
  toFun q := ⟨diagonal fun i => if i = k then (q : ℍ[ℝ]) else 1, by
    have hq : Quaternion.normSq (q : ℍ[ℝ]) = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, mem_sphere_zero_iff_norm.1 q.2, one_mul]
    rw [Unitary.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    constructor <;>
    · convert diagonal_one with i
      by_cases h : i = k
      · simp [h, Quaternion.star_mul_self, Quaternion.self_mul_star, hq]
      · simp [h]⟩
  map_one' := by
    refine Subtype.ext ?_
    change Matrix.diagonal _ = 1
    rw [← diagonal_one]
    congr 1
    funext i
    split_ifs <;> rfl
  map_mul' p q := by
    refine Subtype.ext ?_
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split_ifs <;> simp

theorem quatDiag_mulVec (k : Fin 2 ⊕ Fin m) (q : sphere (0 : ℍ[ℝ]) 1)
    (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) (i : Fin 2 ⊕ Fin m) :
    ((quatDiag k q).1 *ᵥ v) i = (if i = k then (q : ℍ[ℝ]) else 1) * v i :=
  mulVec_diagonal _ _ _

theorem continuous_quatDiag (k : Fin 2 ⊕ Fin m) : Continuous (quatDiag (m := m) k) := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
  split_ifs
  · exact continuous_subtype_val
  · exact continuous_const

theorem quatDiag_mem {k j : Fin 2 ⊕ Fin m} (h : j ≠ k) (q : sphere (0 : ℍ[ℝ]) 1) :
    quatDiag k q ∈ quatVecStab (quatVec j) := by
  rw [mem_quatVecStab]
  funext i
  rw [quatDiag_mulVec]
  by_cases hi : i = k
  · subst hi; simp [h.symm]
  · simp [hi]

/-- A coordinate `v_k` vanishes if `v` is fixed by `diag(1, …, -1, …, 1)` with `-1` at `e_k`. -/
theorem apply_eq_zero_of_quatDiag_mem {k : Fin 2 ⊕ Fin m} {v : Fin 2 ⊕ Fin m → ℍ[ℝ]}
    (hv : quatDiag k (-1) ∈ quatVecStab v) : v k = 0 := by
  have h := congrFun (mem_quatVecStab.1 hv) k
  rw [quatDiag_mulVec] at h
  simp only [↓reduceIte] at h
  change (-1 : ℍ[ℝ]) * v k = v k at h
  rw [neg_one_mul] at h
  have h2 : (2 : ℝ) • v k = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **The vectors fixed by `Sp(n - 2)` are the vectors of `ℍ² × 0`.** -/
theorem quatStabTwo_le_iff {v : Fin 2 ⊕ Fin m → ℍ[ℝ]} :
    quatStabTwo m ≤ quatVecStab v ↔ ∀ j, v (Sum.inr j) = 0 := by
  constructor
  · exact fun hv j => apply_eq_zero_of_quatDiag_mem
      (hv ⟨quatDiag_mem (by simp) _, quatDiag_mem (by simp) _⟩)
  · intro hv A hA
    rw [mem_quatVecStab]
    have h (i j) : A.1 i (Sum.inl j) = quatVec (Sum.inl j) i := by
      fin_cases j
      · exact apply_of_mem_quatVecStab hA.1 i
      · exact apply_of_mem_quatVecStab hA.2 i
    funext i
    rw [mulVec, dotProduct, Fintype.sum_sum_type]
    simp only [hv, mul_zero, Finset.sum_const_zero, add_zero, h]
    rcases i with i | i
    · simp [Pi.single_apply]
    · simp [hv]

/-! ### The group `S³ = N(Sp(n - 1))/Sp(n - 1)` -/

/-- **The element `diag(q, 1, …, 1)` of `Sp(n)`** for a unit quaternion `q`. -/
def quatU : sphere (0 : ℍ[ℝ]) 1 →* QuatUnitary (Fin 2 ⊕ Fin m) := quatDiag (Sum.inl 0)

theorem continuous_quatU : Continuous (quatU (m := m)) := continuous_quatDiag _

theorem quatU_mulVec (q : sphere (0 : ℍ[ℝ]) 1) (v : Fin 2 ⊕ Fin m → ℍ[ℝ]) (i : Fin 2 ⊕ Fin m) :
    ((quatU q).1 *ᵥ v) i = (if i = Sum.inl 0 then (q : ℍ[ℝ]) else 1) * v i :=
  quatDiag_mulVec _ _ _ _

/-- `diag(q, 1, …, 1) e₀ = e₀ q`. -/
theorem quatU_mulVec_single (q : sphere (0 : ℍ[ℝ]) 1) :
    (quatU (m := m) q).1 *ᵥ quatVec (Sum.inl 0) = Pi.single (Sum.inl 0) (q : ℍ[ℝ]) := by
  funext i
  rw [quatU_mulVec]
  by_cases hi : i = Sum.inl 0
  · subst hi; simp
  · simp [hi]

/-- `A (e₀ q) = (A e₀) q`. -/
theorem mulVec_single_quat (A : QuatUnitary (Fin 2 ⊕ Fin m)) (q : ℍ[ℝ]) (i j : Fin 2 ⊕ Fin m) :
    (A.1 *ᵥ Pi.single j q) i = A.1 i j * q := by
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

theorem quatU_mem_iff (q : sphere (0 : ℍ[ℝ]) 1) : quatU (m := m) q ∈ quatStabOne m ↔ q = 1 := by
  rw [quatStabOne, mem_quatVecStab, quatU_mulVec_single]
  constructor
  · intro h
    exact Subtype.ext (by simpa using congrFun h (Sum.inl 0))
  · rintro rfl
    rfl

theorem single_quat_apply (q : ℍ[ℝ]) (i : Fin 2 ⊕ Fin m) :
    (Pi.single (Sum.inl 0) q : Fin 2 ⊕ Fin m → ℍ[ℝ]) i = quatVec (Sum.inl 0) i * q := by
  by_cases hi : i = Sum.inl 0
  · subst hi; simp
  · simp [hi]

/-- `Sp(n - 1)` fixes `e₀ q`. -/
theorem quatStabOne_le_single (q : ℍ[ℝ]) :
    quatStabOne m ≤ quatVecStab (Pi.single (Sum.inl 0) q) := fun A hA => by
  rw [mem_quatVecStab]
  funext i
  rw [mulVec_single_quat, apply_of_mem_quatVecStab hA, single_quat_apply]

/-- The isotropy group of `e₀ q` is `Sp(n - 1)` for `q ≠ 0`. -/
theorem quatVecStab_single {q : ℍ[ℝ]} (hq : q ≠ 0) :
    quatVecStab (Pi.single (Sum.inl 0) q) = quatStabOne m := by
  refine le_antisymm (fun A hA => ?_) (quatStabOne_le_single q)
  rw [quatStabOne, mem_quatVecStab]
  funext i
  have h := congrFun (mem_quatVecStab.1 hA) i
  rw [mulVec_single_quat, single_quat_apply] at h
  rw [mulVec_single_quat, mul_one, mul_right_cancel₀ hq h]

/-- `diag(q, 1, …, 1)` does not change an isotropy group `Sp(n - 1)`. -/
theorem stabilizer_quatU_smul {Y : Type*} [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) Y]
    {y : Y} (hy : stabilizer _ y = quatStabOne m) (q : sphere (0 : ℍ[ℝ]) 1) :
    stabilizer _ (quatU (m := m) q • y) = quatStabOne m := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, hy, quatStabOne, quatVecStab_map_conj,
    quatU_mulVec_single, quatVecStab_single (ne_zero_of_mem_unit_sphere q), quatStabOne]

/-- **`N(Sp(n - 1))/Sp(n - 1) = S³` acts simply transitively on the points with isotropy group
`Sp(n - 1)`** (Bredon, *Introduction to Compact Transformation Groups*, p. 252). In an
`Sp(n)`-space, if `y` and `y' ∈ Sp(n) y` both have isotropy group `Sp(n - 1)`, there is exactly one
unit quaternion `q` with `diag(q, 1, …, 1) y = y'`. -/
theorem existsUnique_quatU_smul {Y : Type*} [MulAction (QuatUnitary (Fin 2 ⊕ Fin m)) Y]
    {y y' : Y} (hy : stabilizer _ y = quatStabOne m) (hy' : stabilizer _ y' = quatStabOne m)
    (hyy' : y' ∈ orbit (QuatUnitary (Fin 2 ⊕ Fin m)) y) :
    ∃! q : sphere (0 : ℍ[ℝ]) 1, quatU (m := m) q • y = y' := by
  obtain ⟨g, rfl⟩ := hyy'
  beta_reduce at hy' ⊢
  rw [stabilizer_smul_eq_stabilizer_map_conj, hy, quatStabOne, quatVecStab_map_conj] at hy'
  set v := g.1 *ᵥ quatVec (Sum.inl 0) with hv
  have hzero : ∀ k, k ≠ Sum.inl 0 → v k = 0 := fun k hk =>
    apply_eq_zero_of_quatDiag_mem (hy'.symm.le (quatDiag_mem hk.symm _))
  have hnorm : ‖v (Sum.inl 0)‖ = 1 := by
    have h := g.sum_norm_sq (quatVec (Sum.inl 0))
    rw [← hv, Finset.sum_eq_single (Sum.inl 0) (fun k _ hk => by rw [hzero k hk]; simp) (by simp),
      Finset.sum_eq_single (Sum.inl 0) (fun k _ hk => by simp [hk]) (by simp)] at h
    simp only [Pi.single_eq_same, norm_one, one_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  let q : sphere (0 : ℍ[ℝ]) 1 := ⟨v (Sum.inl 0), mem_sphere_zero_iff_norm.2 hnorm⟩
  have hvq : v = (quatU q).1 *ᵥ quatVec (Sum.inl 0) := by
    rw [quatU_mulVec_single]
    funext i
    by_cases hi : i = Sum.inl 0
    · subst hi; simp [q]
    · simp [hi, hzero i hi]
  have hmem : (quatU q)⁻¹ * g ∈ quatStabOne m := by
    rw [quatStabOne, mem_quatVecStab, QuatUnitary.mul_mulVec, ← hv, hvq, QuatUnitary.inv_mulVec]
  have hex : quatU (m := m) q • y = g • y := by
    rw [← hy] at hmem
    calc quatU q • y = quatU q • (((quatU q)⁻¹ * g) • y) := by rw [mem_stabilizer_iff.1 hmem]
      _ = g • y := by rw [smul_smul, mul_inv_cancel_left]
  refine ⟨q, hex, fun w hw => ?_⟩
  rw [← hex, ← inv_smul_eq_iff, smul_smul, ← mem_stabilizer_iff, hy, ← map_inv, ← map_mul,
    quatU_mem_iff] at hw
  exact (inv_mul_eq_one.1 hw).symm

/-! ### `(Sp(n)/Sp(n - 1))^{Sp(n - 2)} = S⁷` -/

/-- **The sphere `S⁷`**, the unit sphere of `ℍ²`. -/
abbrev SphereSeven : Type :=
  sphere (0 : PiLp 2 fun _ : Fin 2 => ℍ[ℝ]) 1

theorem finrank_quat_pair : Module.finrank ℝ (PiLp 2 fun _ : Fin 2 => ℍ[ℝ]) = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → ℍ[ℝ])).finrank_eq, Module.finrank_pi_fintype]
  simp [Quaternion.finrank_eq_four]

/-- The map `Sp(n)/Sp(n - 1) → ℍⁿ`, `[A] ↦ A e₀`. -/
def quatCosetVec : QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m → Fin 2 ⊕ Fin m → ℍ[ℝ] :=
  Quotient.lift (fun A : QuatUnitary (Fin 2 ⊕ Fin m) => A.1 *ᵥ quatVec (Sum.inl 0)) fun A B h => by
    have h1 : A⁻¹ * B ∈ quatStabOne m := QuotientGroup.leftRel_apply.1 h
    rw [quatStabOne, mem_quatVecStab, QuatUnitary.mul_mulVec] at h1
    calc A.1 *ᵥ quatVec (Sum.inl 0) = A.1 *ᵥ (A⁻¹).1 *ᵥ B.1 *ᵥ quatVec (Sum.inl 0) := by rw [h1]
      _ = _ := A.mulVec_inv _

theorem quatCosetVec_mk (A : QuatUnitary (Fin 2 ⊕ Fin m)) :
    quatCosetVec (A : _ ⧸ quatStabOne m) = A.1 *ᵥ quatVec (Sum.inl 0) :=
  rfl

theorem continuous_quatCosetVec : Continuous (quatCosetVec (m := m)) :=
  (continuous_subtype_val.matrix_mulVec continuous_const).quotient_lift _

theorem quatCosetVec_injective : Function.Injective (quatCosetVec (m := m)) := by
  intro a b
  induction a using QuotientGroup.induction_on with
  | H A =>
  induction b using QuotientGroup.induction_on with
  | H B =>
  intro h
  rw [quatCosetVec_mk, quatCosetVec_mk] at h
  refine QuotientGroup.eq.2 ?_
  rw [quatStabOne, mem_quatVecStab, QuatUnitary.mul_mulVec, ← h, A.inv_mulVec]

/-- **`(Sp(n)/Sp(n - 1))^{Sp(n - 2)} = S⁷`** (Bredon, *Introduction to Compact Transformation
Groups*, p. 252): the coset of `A` corresponds to the vector `A e₀`, which lies in `ℍ² × 0`. -/
theorem exists_quatFixedHomeomorph :
    Nonempty (SphereSeven ≃ₜ
      fixedSubMulAction (quatStabTwo m) (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) := by
  have hfix (A : QuatUnitary (Fin 2 ⊕ Fin m)) :
      (A : _ ⧸ quatStabOne m) ∈ fixedSubMulAction (quatStabTwo m)
        (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m) ↔
      ∀ j, (A.1 *ᵥ quatVec (Sum.inl 0)) (Sum.inr j) = 0 := by
    rw [← quatStabTwo_le_iff]
    refine forall₂_congr fun B hB => ?_
    rw [← quatCosetVec_injective.eq_iff, MulAction.Quotient.smul_coe, quatCosetVec_mk,
      quatCosetVec_mk, smul_eq_mul, QuatUnitary.mul_mulVec, mem_quatVecStab]
  let f : fixedSubMulAction (quatStabTwo m) (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m) →
      SphereSeven := fun a => ⟨WithLp.toLp 2 fun j => quatCosetVec a.1 (Sum.inl j), by
    obtain ⟨a, ha⟩ := a
    induction a using QuotientGroup.induction_on with
    | H A =>
    have h := A.sum_norm_sq (quatVec (Sum.inl 0))
    rw [Fintype.sum_sum_type, Finset.sum_eq_single (Sum.inl 0) (fun k _ hk => by simp [hk])
      (by simp)] at h
    simp only [(hfix A).1 ha, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, add_zero, Pi.single_eq_same, norm_one, one_pow] at h
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2, Real.sqrt_eq_one]
    exact h⟩
  have hf : Continuous f := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)).subtype_mk _
    exact (continuous_apply _).comp (continuous_quatCosetVec.comp continuous_subtype_val)
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      refine Subtype.ext (quatCosetVec_injective (funext fun i => ?_))
      rcases i with j | j
      · exact congrFun (congrArg (fun x : SphereSeven => x.1.ofLp) h) j
      · induction a using QuotientGroup.induction_on with
        | H A =>
        induction b using QuotientGroup.induction_on with
        | H B => exact ((hfix A).1 ha j).trans ((hfix B).1 hb j).symm
    · intro x
      obtain ⟨A, hA, -⟩ := exists_quatUnitary_mulVec_eq (u := quatVec (Sum.inl 0))
        (w := (Sum.elim x.1.ofLp 0 : Fin 2 ⊕ Fin m → ℍ[ℝ])) (by
          have h := x.2
          rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2, Real.sqrt_eq_one] at h
          rw [star_dotProduct_self_eq_iff, Finset.sum_eq_single (Sum.inl 0)
            (fun k _ hk => by simp [hk]) (by simp), Fintype.sum_sum_type]
          simpa using h.symm)
      refine ⟨⟨(A : _ ⧸ quatStabOne m), (hfix A).2 fun j => by rw [hA]; rfl⟩, Subtype.ext ?_⟩
      ext1 j
      change (A.1 *ᵥ quatVec (Sum.inl 0)) (Sum.inl j) = _
      rw [hA]
      rfl
  have hc : IsClosed (fixedSubMulAction (quatStabTwo m)
      (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m) :
        Set (QuatUnitary (Fin 2 ⊕ Fin m) ⧸ quatStabOne m)) := by
    have : IsClosed (quatStabOne m : Set (QuatUnitary (Fin 2 ⊕ Fin m))) := isClosed_quatStabOne
    exact isClosed_fixedSubMulAction
  have := isCompact_iff_compactSpace.1 hc.isCompact
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf).symm⟩

end Stab

end TopComb
