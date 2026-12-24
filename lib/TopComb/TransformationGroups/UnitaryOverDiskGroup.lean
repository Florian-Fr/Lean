module

public import TopComb.TransformationGroups.UnitaryOverDiskTrivial
public import TopComb.CompactLie.LieBridge

/-!
# The groups `U(n) ⊇ U(n - 1) ⊇ U(n - 2)`

The groups of Bredon, *Introduction to Compact Transformation Groups*, Example V.5.2 (p. 251),
for `n = m + 2`, with `ℂⁿ = ℂ² × ℂᵐ` indexed by `Fin 2 ⊕ Fin m`.

* `TopComb.isFiniteDimRealLieGroup_unitaryGroup`: `U(n)` is a Lie group, as a closed subgroup of
  the general linear group of `ℂⁿ` regarded as a real vector space.
* `TopComb.unitaryVecStab v`: the isotropy group of `v ∈ ℂⁿ`; `TopComb.unitaryStabOne m` is
  `U(n - 1)`, the isotropy group of `e₀`, and `TopComb.unitaryStabTwo m` is `U(n - 2)`, the
  isotropy group of `e₀` and `e₁`.
* `TopComb.blockU p`: for a unit vector `p = (p₀, p₁) ∈ S³ ⊆ ℂ²`, the matrix of `SU(2) × 1`
  with first column `p`. It commutes with `U(n - 2)`.
* `TopComb.existsUnique_blockU_smul`: in a `U(n)`-space, for points `y`, `y'` of one orbit of
  type `U(n)/U(n - 1)`, both fixed by `U(n - 2)`, there is exactly one `p ∈ S³` with
  `blockU p • y = y'`: `SU(2)` acts simply transitively on `(U(n)/U(n - 1))^{U(n - 2)} = S³`
  (Bredon, p. 252).
-/

@[expose] public section

noncomputable section

open Set MulAction Matrix Metric
open scoped Manifold ContDiff ComplexConjugate

namespace TopComb

/-! ### `U(n)` is a Lie group -/

section Lie

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- `U(n)` in the group of units of the real endomorphisms of `ℂⁿ`. -/
def unitaryToUnits : unitaryGroup ι ℂ →* (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)ˣ :=
  Units.map
    { toFun := fun A => (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).restrictScalars ℝ
      map_one' := by ext1 v; simp
      map_mul' := fun A B => by ext1 v; simp } |>.comp Unitary.toUnits

/-- **`U(n)` is a Lie group**: the unitary group `U(ι)` is `IsFiniteDimRealLieGroup`, as a closed
subgroup of the general linear group of `ℂ^ι` over `ℝ` (by TauCeti's closed-subgroup theorem). -/
theorem isFiniteDimRealLieGroup_unitaryGroup :
    TopologicalGroup.IsFiniteDimRealLieGroup (unitaryGroup ι ℂ) := by
  let ψ := unitaryToUnits ι
  have hL : Continuous fun A : Matrix ι ι ℂ =>
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).restrictScalars ℝ :=
    LinearMap.continuous_of_finiteDimensional
      ((ContinuousLinearMap.restrictScalarsₗ ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) ℝ
        ℂ).restrictScalars ℝ ∘ₗ
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.restrictScalars ℝ)
  have hψ : Continuous ψ :=
    Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr (hL.comp continuous_subtype_val)
  have hinj : Function.Injective ψ := fun a b h => by
    have h' : ((ψ a : (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)ˣ) :
        EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) = ψ b := by rw [h]
    refine Subtype.ext ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective ?_)
    ext1 v
    exact congrArg (fun f : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι => f v) h'
  have hcl : IsClosed (SetLike.coe ψ.range) := by
    rw [MonoidHom.coe_range]; exact (isCompact_range hψ).isClosed
  let I := 𝓘(ℝ, EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι)
  obtain ⟨d⟩ :=
    TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed (I := I) hcl
  let _ := d.chartedSpace
  have _ := d.lieGroup
  exact (isFiniteDimRealLieGroup_of_lieGroup
    𝓘(ℝ, (TauCeti.Lie.lieSubalgebraOfSubgroup (I := I) ψ.range).toSubmodule)
      ψ.range).of_continuousMulEquiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨ψ, hψ⟩ (hψ.isClosedEmbedding hinj).isEmbedding)

end Lie

/-! ### Isotropy groups of vectors -/

section Stab

variable {m : ℕ}

/-- The basis vector `eᵢ` of `ℂⁿ = ℂ^{Fin 2 ⊕ Fin m}`. -/
abbrev unitVec (i : Fin 2 ⊕ Fin m) : Fin 2 ⊕ Fin m → ℂ :=
  Pi.single i 1

/-- **The isotropy group of a vector** `v ∈ ℂⁿ` in `U(n)`. -/
def unitaryVecStab (v : Fin 2 ⊕ Fin m → ℂ) : Subgroup (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) where
  carrier := {A | A.val *ᵥ v = v}
  mul_mem' {A B} hA hB := by
    change (A * B).val *ᵥ v = v
    rw [UnitaryGroup.mul_val, ← mulVec_mulVec, hB, hA]
  one_mem' := one_mulVec v
  inv_mem' {A} hA := by
    change (A⁻¹).val *ᵥ v = v
    conv_lhs => rw [← show A.val *ᵥ v = v from hA]
    rw [mulVec_mulVec, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
      one_mulVec]

theorem mem_unitaryVecStab {v : Fin 2 ⊕ Fin m → ℂ} {A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ} :
    A ∈ unitaryVecStab v ↔ A.val *ᵥ v = v :=
  Iff.rfl

theorem isClosed_unitaryVecStab (v : Fin 2 ⊕ Fin m → ℂ) :
    IsClosed (unitaryVecStab v : Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)) :=
  isClosed_eq (continuous_subtype_val.matrix_mulVec continuous_const) continuous_const

/-- Conjugating the isotropy group of `v` by `c` gives the isotropy group of `c v`. -/
theorem unitaryVecStab_map_conj (c : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (v : Fin 2 ⊕ Fin m → ℂ) :
    (unitaryVecStab v).map (MulAut.conj c).toMonoidHom =
      unitaryVecStab (c.val *ᵥ v) := by
  ext g
  rw [mem_map_conj_iff, mem_unitaryVecStab, mem_unitaryVecStab, UnitaryGroup.mul_val,
    UnitaryGroup.mul_val, ← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have h' := congrArg (c.val *ᵥ ·) h
    simp only [mulVec_mulVec, ← UnitaryGroup.mul_val, mul_inv_cancel_left] at h'
    rwa [UnitaryGroup.mul_val, ← mulVec_mulVec] at h'
  · intro h
    rw [h, mulVec_mulVec, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
      one_mulVec]

variable (m) in
/-- **The subgroup `U(n - 1)`**: the isotropy group of `e₀`. -/
def unitaryStabOne : Subgroup (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) :=
  unitaryVecStab (unitVec (Sum.inl 0))

variable (m) in
/-- **The subgroup `U(n - 2)`**: the isotropy group of `e₀` and `e₁`. -/
def unitaryStabTwo : Subgroup (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) :=
  unitaryVecStab (unitVec (Sum.inl 0)) ⊓ unitaryVecStab (unitVec (Sum.inl 1))

theorem unitaryStabTwo_le_one : unitaryStabTwo m ≤ unitaryStabOne m :=
  inf_le_left

theorem isClosed_unitaryStabOne :
    IsClosed (unitaryStabOne m : Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)) :=
  isClosed_unitaryVecStab _

theorem isClosed_unitaryStabTwo :
    IsClosed (unitaryStabTwo m : Set (unitaryGroup (Fin 2 ⊕ Fin m) ℂ)) :=
  (isClosed_unitaryVecStab _).inter (isClosed_unitaryVecStab _)

/-- A unitary matrix fixing `e_k` has `e_k` as `k`-th column and `e_kᵀ` as `k`-th row. -/
theorem apply_eq_of_mem_unitaryVecStab {A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ}
    {k : Fin 2 ⊕ Fin m} (hA : A ∈ unitaryVecStab (unitVec k)) (i : Fin 2 ⊕ Fin m) :
    A.val i k = unitVec k i ∧ A.val k i = unitVec k i := by
  have hcol : ∀ j, A.val j k = unitVec k j := fun j => by
    have := congrFun hA j
    rwa [mulVec_single_one] at this
  refine ⟨hcol i, ?_⟩
  have hs : (star A.val) *ᵥ unitVec k = unitVec k := by
    conv_lhs => rw [← show A.val *ᵥ unitVec k = unitVec k from hA]
    rw [mulVec_mulVec, UnitaryGroup.star_mul_self, one_mulVec]
  have := congrFun hs i
  rw [mulVec_single_one, col_apply, star_apply] at this
  have h2 := congrArg star this
  rw [star_star] at h2
  rw [h2]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik]

/-- The diagonal unitary matrix with `-1` at `e_{2 + j}` and `1` elsewhere, an element of
`U(n - 2)`. -/
def unitaryFlip (j : Fin m) : unitaryGroup (Fin 2 ⊕ Fin m) ℂ :=
  ⟨diagonal fun i => if i = Sum.inr j then -1 else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    convert diagonal_one with i
    by_cases h : i = Sum.inr j <;> simp [h]⟩

theorem unitaryFlip_mem (j : Fin m) : unitaryFlip j ∈ unitaryStabTwo m := by
  refine Subgroup.mem_inf.2 ⟨?_, ?_⟩ <;>
  · rw [mem_unitaryVecStab]
    funext i
    change (diagonal _ *ᵥ _) i = _
    rw [mulVec_diagonal]
    by_cases h : i = Sum.inr j
    · subst h; simp
    · simp [h]

/-- **Vectors fixed by `U(n - 2)` lie in `ℂ² × 0`.** -/
theorem apply_inr_eq_zero_of_le {v : Fin 2 ⊕ Fin m → ℂ}
    (hv : unitaryStabTwo m ≤ unitaryVecStab v) (j : Fin m) : v (Sum.inr j) = 0 := by
  have := congrFun (mem_unitaryVecStab.1 (hv (unitaryFlip_mem j))) (Sum.inr j)
  change (diagonal _ *ᵥ v) _ = _ at this
  rw [mulVec_diagonal] at this
  simp only [↓reduceIte] at this
  linear_combination -this / 2

/-- The columns of a unitary matrix are unit vectors. -/
theorem sum_normSq_col (A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (k : Fin 2 ⊕ Fin m) :
    ∑ i, ((Complex.normSq (A.val i k) : ℝ) : ℂ) = 1 := by
  have h := congrFun (congrFun (UnitaryGroup.star_mul_self A) k) k
  rw [Matrix.mul_apply, one_apply_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_apply, ← Complex.mul_conj, mul_comm]
  rfl

end Stab

/-! ### `SU(2) × 1` -/

section SU2

variable {m : ℕ}

/-- The matrix `(p₀, -p̄₁; p₁, p̄₀)` of `SU(2)` with first column `p`. -/
def suTwoMat (p : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![p 0, -conj (p 1); p 1, conj (p 0)]

/-- The block matrix `diag(M_p, 1)` of `SU(2) × 1 ⊆ U(n)`. -/
def blockMat (p : Fin 2 → ℂ) : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ :=
  fromBlocks (suTwoMat p) 0 0 1

/-- The unit sphere `S³ ⊆ ℂ²`. -/
abbrev SphereThree : Type :=
  sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

theorem SphereThree.normSq_add (p : SphereThree) :
    ((Complex.normSq ((p : EuclideanSpace ℂ (Fin 2)) 0) : ℝ) : ℂ) +
      Complex.normSq ((p : EuclideanSpace ℂ (Fin 2)) 1) = 1 := by
  have h := p.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  exact_mod_cast h

theorem suTwoMat_mul_star_aux (a b : ℂ) (h : a * conj a + b * conj b = 1) :
    !![a, -conj b; b, conj a] * star !![a, -conj b; b, conj a] = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [star_apply] <;>
    first | linear_combination h | linear_combination -h | ring

theorem suTwoMat_mul_star {p : Fin 2 → ℂ}
    (hp : ((Complex.normSq (p 0) : ℝ) : ℂ) + Complex.normSq (p 1) = 1) :
    suTwoMat p * star (suTwoMat p) = 1 := by
  rw [← Complex.mul_conj, ← Complex.mul_conj] at hp
  exact suTwoMat_mul_star_aux (p 0) (p 1) hp

theorem blockMat_mem {p : Fin 2 → ℂ}
    (hp : ((Complex.normSq (p 0) : ℝ) : ℂ) + Complex.normSq (p 1) = 1) :
    (blockMat p : Matrix (Fin 2 ⊕ Fin m) (Fin 2 ⊕ Fin m) ℂ) ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff, blockMat, star_eq_conjTranspose, fromBlocks_conjTranspose,
    fromBlocks_multiply, ← star_eq_conjTranspose, suTwoMat_mul_star hp]
  simp

/-- **The element `diag(M_p, 1)` of `U(n)`** for `p ∈ S³`. -/
def blockU (p : SphereThree) : unitaryGroup (Fin 2 ⊕ Fin m) ℂ :=
  ⟨blockMat (p : EuclideanSpace ℂ (Fin 2)).ofLp, blockMat_mem p.normSq_add⟩

theorem continuous_blockU : Continuous (blockU (m := m)) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun p : SphereThree => blockMat (m := m) (p : EuclideanSpace ℂ (Fin 2)).ofLp
  have h : ∀ i : Fin 2, Continuous fun p : SphereThree => (p : EuclideanSpace ℂ (Fin 2)) i :=
    fun i => ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [blockMat, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂]
  · fin_cases i <;> fin_cases j <;> simp only [suTwoMat] <;> simp <;> fun_prop
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- The north pole `e₀ = (1, 0)` of `S³`. -/
def SphereThree.north : SphereThree :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

theorem blockU_north : blockU (m := m) SphereThree.north = 1 := by
  refine Subtype.ext ?_
  change blockMat _ = 1
  rw [blockMat, ← fromBlocks_one]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suTwoMat, SphereThree.north]

/-- **`SU(2) × 1` commutes with `U(n - 2)`.** -/
theorem commute_blockU {A : unitaryGroup (Fin 2 ⊕ Fin m) ℂ} (hA : A ∈ unitaryStabTwo m)
    (p : SphereThree) : A * blockU p = blockU p * A := by
  have h0 := apply_eq_of_mem_unitaryVecStab hA.1
  have h1 := apply_eq_of_mem_unitaryVecStab hA.2
  have hA' : A.val = fromBlocks 1 0 0 A.val.toBlocks₂₂ := by
    rw [← fromBlocks_toBlocks A.val]
    congr 1
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [toBlocks₁₁, (h0 _).1, (h1 _).1]
    · ext i j
      fin_cases i
      · simp [toBlocks₁₂, (h0 _).2]
      · simp [toBlocks₁₂, (h1 _).2]
    · ext i j
      fin_cases j
      · simp [toBlocks₂₁, (h0 _).1]
      · simp [toBlocks₂₁, (h1 _).1]
  refine Subtype.ext ?_
  rw [UnitaryGroup.mul_val, UnitaryGroup.mul_val, hA']
  change fromBlocks _ _ _ _ * blockMat _ = blockMat _ * fromBlocks _ _ _ _
  simp [blockMat, fromBlocks_multiply]

/-- The two first coordinates of `diag(M_p, 1) u`. -/
theorem blockMat_mulVec_inl_zero (p : Fin 2 → ℂ) (u : Fin 2 ⊕ Fin m → ℂ) :
    (blockMat p *ᵥ u) (Sum.inl 0) = p 0 * u (Sum.inl 0) - conj (p 1) * u (Sum.inl 1) := by
  simp [blockMat, suTwoMat, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem blockMat_mulVec_inl_one (p : Fin 2 → ℂ) (u : Fin 2 ⊕ Fin m → ℂ) :
    (blockMat p *ᵥ u) (Sum.inl 1) = p 1 * u (Sum.inl 0) + conj (p 0) * u (Sum.inl 1) := by
  simp [blockMat, suTwoMat, mulVec, dotProduct, Fin.sum_univ_two]

theorem blockMat_mulVec_inr (p : Fin 2 → ℂ) (u : Fin 2 ⊕ Fin m → ℂ) (j : Fin m) :
    (blockMat p *ᵥ u) (Sum.inr j) = u (Sum.inr j) := by
  simp [blockMat, fromBlocks_mulVec]

/-- The `p` with `diag(M_p, 1) u = w`. -/
def suTwoRecover (u w : Fin 2 ⊕ Fin m → ℂ) : Fin 2 → ℂ :=
  ![w (Sum.inl 0) * conj (u (Sum.inl 0)) + conj (w (Sum.inl 1)) * u (Sum.inl 1),
    w (Sum.inl 1) * conj (u (Sum.inl 0)) - conj (w (Sum.inl 0)) * u (Sum.inl 1)]

/-- A unit vector of `ℂ² × 0`. -/
def IsUnitTwo (u : Fin 2 ⊕ Fin m → ℂ) : Prop :=
  u (Sum.inl 0) * conj (u (Sum.inl 0)) + u (Sum.inl 1) * conj (u (Sum.inl 1)) = 1 ∧
    ∀ j, u (Sum.inr j) = 0

theorem suTwoRecover_blockMat {u : Fin 2 ⊕ Fin m → ℂ} (hu : IsUnitTwo u) (p : Fin 2 → ℂ) :
    suTwoRecover u (blockMat p *ᵥ u) = p := by
  funext i
  fin_cases i
  · simp [suTwoRecover, blockMat_mulVec_inl_zero, blockMat_mulVec_inl_one]
    linear_combination p 0 * hu.1
  · simp [suTwoRecover, blockMat_mulVec_inl_zero, blockMat_mulVec_inl_one]
    linear_combination p 1 * hu.1

theorem blockMat_suTwoRecover {u w : Fin 2 ⊕ Fin m → ℂ} (hu : IsUnitTwo u) (hw : IsUnitTwo w) :
    blockMat (suTwoRecover u w) *ᵥ u = w := by
  funext i
  rcases i with i | j
  · fin_cases i
    · simp [blockMat_mulVec_inl_zero, suTwoRecover]
      linear_combination w (Sum.inl 0) * hu.1
    · simp [blockMat_mulVec_inl_one, suTwoRecover]
      linear_combination w (Sum.inl 1) * hu.1
  · rw [blockMat_mulVec_inr, hu.2, hw.2]

theorem suTwoRecover_normSq {u w : Fin 2 ⊕ Fin m → ℂ} (hu : IsUnitTwo u) (hw : IsUnitTwo w) :
    ((Complex.normSq (suTwoRecover u w 0) : ℝ) : ℂ) + Complex.normSq (suTwoRecover u w 1) = 1 := by
  rw [← Complex.mul_conj, ← Complex.mul_conj]
  simp [suTwoRecover]
  linear_combination (w (Sum.inl 0) * conj (w (Sum.inl 0)) +
    w (Sum.inl 1) * conj (w (Sum.inl 1))) * hu.1 + hw.1

/-- The point of `S³` with coordinates `p`, for `|p₀|² + |p₁|² = 1`. -/
def SphereThree.mk (p : Fin 2 → ℂ)
    (hp : ((Complex.normSq (p 0) : ℝ) : ℂ) + Complex.normSq (p 1) = 1) : SphereThree :=
  ⟨WithLp.toLp 2 p, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hp
    exact_mod_cast hp⟩

/-- **`SU(2)` acts simply transitively on the unit sphere of `ℂ² × 0`.** -/
theorem existsUnique_blockU_mulVec {u w : Fin 2 ⊕ Fin m → ℂ} (hu : IsUnitTwo u)
    (hw : IsUnitTwo w) : ∃! p : SphereThree, (blockU p).val *ᵥ u = w := by
  refine ⟨SphereThree.mk _ (suTwoRecover_normSq hu hw), blockMat_suTwoRecover hu hw,
    fun p hp => Subtype.ext ?_⟩
  change (p : EuclideanSpace ℂ (Fin 2)) = WithLp.toLp 2 (suTwoRecover u w)
  rw [← hp]
  change _ = WithLp.toLp 2 (suTwoRecover u (blockMat (p : EuclideanSpace ℂ (Fin 2)).ofLp *ᵥ u))
  rw [suTwoRecover_blockMat hu]

/-- The column `c e₀` of a unitary matrix `c`, if fixed by `U(n - 2)`, is a unit vector of
`ℂ² × 0`. -/
theorem isUnitTwo_col {c : unitaryGroup (Fin 2 ⊕ Fin m) ℂ}
    (hc : unitaryStabTwo m ≤ unitaryVecStab (c.val *ᵥ unitVec (Sum.inl 0))) :
    IsUnitTwo (c.val *ᵥ unitVec (Sum.inl 0)) := by
  have hz := apply_inr_eq_zero_of_le hc
  refine ⟨?_, hz⟩
  have h := sum_normSq_col c (Sum.inl 0)
  rw [Fintype.sum_sum_type, Fin.sum_univ_two] at h
  simp only [mulVec_single_one, col_apply] at hz ⊢
  rw [Complex.mul_conj, Complex.mul_conj, ← h]
  simp [hz]

theorem inv_mulVec_eq_iff (U : unitaryGroup (Fin 2 ⊕ Fin m) ℂ) (x y : Fin 2 ⊕ Fin m → ℂ) :
    (U⁻¹).val *ᵥ x = y ↔ x = U.val *ᵥ y := by
  constructor
  · intro h
    rw [← h, mulVec_mulVec, ← UnitaryGroup.mul_val, mul_inv_cancel, UnitaryGroup.one_val,
      one_mulVec]
  · intro h
    rw [h, mulVec_mulVec, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
      one_mulVec]

/-- **`SU(2)` acts simply transitively on `(U(n)/U(n - 1))^{U(n - 2)}`** (Bredon, *Introduction to
Compact Transformation Groups*, p. 252, where this fixed set is `S³`). In a `U(n)`-space, let `y`
have orbit type `U(n)/U(n - 1)` and let `y' ∈ U(n) y`, with `y`, `y'` fixed by `U(n - 2)`. Then
there is exactly one `p ∈ S³` with `diag(M_p, 1) y = y'`. -/
theorem existsUnique_blockU_smul {Y : Type*} [MulAction (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) Y]
    {y y' : Y} (hy : orbitTypeOf (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) y =
      OrbitType.mk (unitaryStabOne m)) (hyy' : y' ∈ orbit (unitaryGroup (Fin 2 ⊕ Fin m) ℂ) y)
    (hH : unitaryStabTwo m ≤ stabilizer _ y) (hH' : unitaryStabTwo m ≤ stabilizer _ y') :
    ∃! p : SphereThree, blockU (m := m) p • y = y' := by
  obtain ⟨x, hx, g, hg⟩ := orbitTypeOf_eq_mk_iff_isOrbitOfType.1 hy
  obtain ⟨a, rfl⟩ : y ∈ orbit _ x := hx ▸ mem_orbit_self y
  obtain ⟨h, rfl⟩ := hyy'
  beta_reduce at hH hH' ⊢
  have hstab : ∀ b : unitaryGroup (Fin 2 ⊕ Fin m) ℂ, stabilizer _ (b • x) =
      unitaryVecStab ((b * g).val *ᵥ unitVec (Sum.inl 0)) :=
    fun b => by
      rw [stabilizer_smul_eq_stabilizer_map_conj, hg, unitaryStabOne, unitaryVecStab_map_conj,
        unitaryVecStab_map_conj, mulVec_mulVec, UnitaryGroup.mul_val]
  rw [smul_smul] at hH' ⊢
  rw [hstab] at hH hH'
  obtain ⟨p, hp, hpu⟩ := existsUnique_blockU_mulVec (isUnitTwo_col hH) (isUnitTwo_col hH')
  have key : ∀ q : SphereThree, blockU (m := m) q • a • x = (h * a) • x ↔
      (blockU q).val *ᵥ ((a * g).val *ᵥ unitVec (Sum.inl 0)) =
        (h * a * g).val *ᵥ unitVec (Sum.inl 0) := fun q => by
    rw [smul_smul, ← inv_smul_eq_iff, smul_smul, ← mem_stabilizer_iff, hg, unitaryStabOne,
      unitaryVecStab_map_conj, mem_unitaryVecStab, UnitaryGroup.mul_val, ← mulVec_mulVec,
      inv_mulVec_eq_iff]
    simp only [UnitaryGroup.mul_val, ← mulVec_mulVec]
  exact ⟨p, (key p).2 hp, fun q hq => hpu q ((key q).1 hq)⟩

end SU2

end TopComb
