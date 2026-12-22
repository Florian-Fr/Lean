module

public import TopComb.TransformationGroups.OrthogonalAction
public import TopComb.TransformationGroups.Homogeneous
public import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The sphere as a homogeneous space of the orthogonal group

T. tom Dieck, *Transformation Groups*, I(2.13): the orthogonal group `O(n + 1)` acts transitively
on the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`, the isotropy group of a unit vector is `O(n)`, and so
`Sⁿ ≅ O(n + 1)/O(n)` as `O(n + 1)`-spaces.

* `O(m)` acts on `ℝᵐ = EuclideanSpace ℝ (Fin m)` by matrices (Mathlib's action of the submonoid
  `Matrix.orthogonalGroup`); the action is continuous
  (`TopComb.continuousSMul_orthogonalGroup_euclideanSpace`) and isometric.
* `TopComb.orbit_single_zero_eq_sphere`: the orbit of the first unit vector `e₀` is the unit
  sphere (the columns of an orthogonal matrix are an orthonormal basis, and every unit vector is
  the first vector of an orthonormal basis).
* `TopComb.sphereHomeomorphQuotient`: `O(n + 1)/O(n + 1)_{e₀} ≅ Sⁿ`, `A O(n + 1)_{e₀} ↦ A e₀`,
  equivariant (`TopComb.coe_sphereHomeomorphQuotient_smul`).
* `TopComb.stabilizerSphereMulEquiv`: the isotropy group `O(n + 1)_{e₀}` is isomorphic to `O(n)`,
  a matrix fixing `e₀` being `1 ⊕ B` with `B ∈ O(n)`.
-/

@[expose] public section

noncomputable section

open Set Metric MulAction Matrix

namespace TopComb

theorem ofLp_orthogonalGroup_smul {m : ℕ} (A : orthogonalGroup (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    (A • v).ofLp = (A : Matrix (Fin m) (Fin m) ℝ) *ᵥ v.ofLp :=
  rfl

/-- The action of `O(m)` on `ℝᵐ` is continuous. -/
theorem continuousSMul_orthogonalGroup_euclideanSpace (m : ℕ) :
    ContinuousSMul (orthogonalGroup (Fin m) ℝ) (EuclideanSpace ℝ (Fin m)) := by
  refine ⟨(PiLp.continuous_toLp 2 _).comp ?_⟩
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd)

/-- The action of `O(m)` on `ℝᵐ` preserves the norm. -/
theorem norm_orthogonalGroup_smul {m : ℕ} (A : orthogonalGroup (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : ‖A • v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (orthogonalOp_mem_unitary (MonoidHom.id _) A) v

/-- The first unit vector `e₀` of `ℝⁿ⁺¹`. -/
abbrev sphereBasePoint (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1

/-- **`O(n + 1)` acts transitively on `Sⁿ`**: the orbit of `e₀` is the unit sphere. -/
theorem orbit_single_zero_eq_sphere (n : ℕ) :
    orbit (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) = sphere 0 1 := by
  ext v
  constructor
  · rintro ⟨A, rfl⟩
    rw [mem_sphere_zero_iff_norm, norm_orthogonalGroup_smul]
    simp
  · intro hv
    rw [mem_sphere_zero_iff_norm] at hv
    classical
    let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦ if i = 0 then v else 0
    let s : Set (Fin (n + 1)) := {0}
    have hw : Orthonormal ℝ (s.domRestrict w) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ absurd (Subtype.ext ((i.2 : i.1 = 0).trans
        (j.2 : j.1 = 0).symm)) hij⟩
      have hi : i.1 = 0 := i.2
      simp only [domRestrict_apply, w, hi, ↓reduceIte]
      exact hv
    obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_extension_of_card_eq
      (by rw [finrank_euclideanSpace]) (s := s)
    refine ⟨⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix b,
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
    have hb0 : b 0 = v := by
      rw [hb 0 (mem_singleton 0)]
      simp [w]
    refine (WithLp.ofLp_injective 2) (funext fun k ↦ ?_)
    rw [ofLp_orthogonalGroup_smul]
    change ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix b *ᵥ
      Pi.single 0 1) k = v.ofLp k
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Module.Basis.toMatrix_apply, hb0]
    simp

/-- **tom Dieck I(2.13), spheres.** The map `A ↦ A e₀` induces a homeomorphism from
`O(n + 1)/O(n + 1)_{e₀}` onto the unit sphere `Sⁿ`. -/
def sphereHomeomorphQuotient (n : ℕ) :
    orthogonalGroup (Fin (n + 1)) ℝ ⧸ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ)
      (sphereBasePoint n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  haveI := continuousSMul_orthogonalGroup_euclideanSpace (n + 1)
  (quotientStabilizerHomeomorphOrbit (sphereBasePoint n)).trans
    (Homeomorph.setCongr (orbit_single_zero_eq_sphere n))

theorem coe_sphereHomeomorphQuotient_mk (n : ℕ) (A : orthogonalGroup (Fin (n + 1)) ℝ) :
    (sphereHomeomorphQuotient n (A : orthogonalGroup (Fin (n + 1)) ℝ ⧸
      stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) :
      EuclideanSpace ℝ (Fin (n + 1))) = A • sphereBasePoint n := by
  have := continuousSMul_orthogonalGroup_euclideanSpace (n + 1)
  exact quotientStabilizerHomeomorphOrbit_mk (sphereBasePoint n) A

/-- The homeomorphism `O(n + 1)/O(n + 1)_{e₀} ≅ Sⁿ` is `O(n + 1)`-equivariant. -/
theorem coe_sphereHomeomorphQuotient_smul (n : ℕ) (A : orthogonalGroup (Fin (n + 1)) ℝ)
    (q : orthogonalGroup (Fin (n + 1)) ℝ ⧸ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ)
        (sphereBasePoint n)) :
    (sphereHomeomorphQuotient n (A • q) : EuclideanSpace ℝ (Fin (n + 1))) =
      A • (sphereHomeomorphQuotient n q : EuclideanSpace ℝ (Fin (n + 1))) := by
  induction q using QuotientGroup.induction_on with
  | H B =>
    rw [show A • (B : orthogonalGroup (Fin (n + 1)) ℝ ⧸ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ)
      (sphereBasePoint n)) = ((A * B : orthogonalGroup (Fin (n + 1)) ℝ) :
        orthogonalGroup (Fin (n + 1)) ℝ ⧸ _) from rfl, coe_sphereHomeomorphQuotient_mk,
      coe_sphereHomeomorphQuotient_mk, mul_smul]

/-! ### The isotropy group of `e₀` is `O(n)` -/

/-- The lower right `n × n` block of an `(n + 1) × (n + 1)` matrix. -/
def lowerBlock {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A i.succ j.succ

/-- The matrix `1 ⊕ B`. -/
def blockExtend {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
    (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

theorem mem_stabilizer_sphereBasePoint_iff {n : ℕ} (A : orthogonalGroup (Fin (n + 1)) ℝ) :
    A ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) ↔
      ∀ k, (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) k 0 =
        (Pi.single 0 1 : Fin (n + 1) → ℝ) k := by
  rw [mem_stabilizer_iff]
  constructor
  · intro h k
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v.ofLp k) h
    simp only [ofLp_orthogonalGroup_smul] at this
    change ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (Pi.single 0 1 : Fin (n + 1) → ℝ)) k =
      (Pi.single 0 1 : Fin (n + 1) → ℝ) k at this
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this
  · intro h
    refine (WithLp.ofLp_injective 2) (funext fun k ↦ ?_)
    rw [ofLp_orthogonalGroup_smul]
    change ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (Pi.single 0 1 : Fin (n + 1) → ℝ)) k =
      (Pi.single 0 1 : Fin (n + 1) → ℝ) k
    rw [Matrix.mulVec_single_one, Matrix.col_apply, h]

variable {n : ℕ}

theorem stabilizer_col_zero {A : orthogonalGroup (Fin (n + 1)) ℝ}
    (hA : A ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) (i : Fin n) :
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ 0 = 0 := by
  rw [(mem_stabilizer_sphereBasePoint_iff A).1 hA]
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero i) 1

theorem stabilizer_col_zero_zero {A : orthogonalGroup (Fin (n + 1)) ℝ}
    (hA : A ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) :
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0 = 1 := by
  rw [(mem_stabilizer_sphereBasePoint_iff A).1 hA]
  exact Pi.single_eq_same 0 1

/-- An orthogonal matrix fixing `e₀` also has `e₀ᵀ` as its first row. -/
theorem stabilizer_row_zero {A : orthogonalGroup (Fin (n + 1)) ℝ}
    (hA : A ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) (j : Fin n) :
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 j.succ = 0 := by
  set M := (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  have hcol : M *ᵥ (Pi.single 0 1 : Fin (n + 1) → ℝ) = Pi.single 0 1 := by
    funext k
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    exact (mem_stabilizer_sphereBasePoint_iff A).1 hA k
  have hT : Mᵀ *ᵥ (Pi.single 0 1 : Fin (n + 1) → ℝ) = Pi.single 0 1 := by
    rw [← hcol, Matrix.mulVec_mulVec, (mem_orthogonalGroup_iff' (A := M)).1 A.2, hcol,
      Matrix.one_mulVec]
  have := congrFun hT j.succ
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.transpose_apply] at this
  rw [this]
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1

theorem lowerBlock_mem_orthogonalGroup {A : orthogonalGroup (Fin (n + 1)) ℝ}
    (hA : A ∈ stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) :
    lowerBlock (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have h := (mem_orthogonalGroup_iff' (A := (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))).1 A.2
  ext i j
  have hij := congrFun (congrFun h i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, stabilizer_row_zero hA,
    zero_mul, zero_add] at hij
  simp only [Matrix.one_apply, Fin.succ_inj] at hij
  rw [Matrix.mul_apply, Matrix.one_apply, ← hij]
  rfl

theorem lowerBlock_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : ∀ i : Fin n, A i.succ 0 = 0) : lowerBlock (A * B) = lowerBlock A * lowerBlock B := by
  ext i j
  simp only [lowerBlock, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_succ, hA, zero_mul,
    zero_add]

theorem lowerBlock_one : lowerBlock (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
  ext i j
  simp only [lowerBlock, Matrix.of_apply, Matrix.one_apply, Fin.succ_inj]

/-- The isotropy group of `e₀` maps to `O(n)` by taking the lower right block. -/
def stabilizerSphereHom :
    stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) →*
      orthogonalGroup (Fin n) ℝ where
  toFun A := ⟨lowerBlock ((A : orthogonalGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ),
    lowerBlock_mem_orthogonalGroup A.2⟩
  map_one' := Subtype.ext lowerBlock_one
  map_mul' A _ := Subtype.ext (lowerBlock_mul (stabilizer_col_zero A.2))

theorem blockExtend_mem_orthogonalGroup (B : orthogonalGroup (Fin n) ℝ) :
    blockExtend (B : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [mem_orthogonalGroup_iff']
  have h := (mem_orthogonalGroup_iff' (A := (B : Matrix (Fin n) (Fin n) ℝ))).1 B.2
  ext i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, blockExtend,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, mul_one, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, ↓reduceIte]
  have := congrFun (congrFun h i) j
  rwa [Matrix.mul_apply, Matrix.one_apply] at this

theorem blockExtend_mem_stabilizer (B : orthogonalGroup (Fin n) ℝ) :
    (⟨blockExtend (B : Matrix (Fin n) (Fin n) ℝ), blockExtend_mem_orthogonalGroup B⟩ :
      orthogonalGroup (Fin (n + 1)) ℝ) ∈
        stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) := by
  rw [mem_stabilizer_sphereBasePoint_iff]
  intro k
  refine Fin.cases ?_ (fun k ↦ ?_) k
  · simp [blockExtend]
  · simp [blockExtend]

/-- **tom Dieck I(2.13), the isotropy group.** The isotropy group of the unit vector `e₀` in
`O(n + 1)` is isomorphic to `O(n)`: a matrix fixing `e₀` is `1 ⊕ B` with `B ∈ O(n)`. -/
def stabilizerSphereMulEquiv :
    stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n) ≃*
      orthogonalGroup (Fin n) ℝ :=
  MulEquiv.ofBijective stabilizerSphereHom ⟨fun A B hAB ↦ by
    have hl : lowerBlock A.1.1 = lowerBlock B.1.1 :=
      congrArg Subtype.val hAB
    refine Subtype.ext (Subtype.ext (Matrix.ext fun i j ↦ ?_))
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · rw [stabilizer_col_zero_zero A.2, stabilizer_col_zero_zero B.2]
    · rw [stabilizer_row_zero A.2, stabilizer_row_zero B.2]
    · rw [stabilizer_col_zero A.2, stabilizer_col_zero B.2]
    · exact congrFun (congrFun hl i) j, fun B ↦ ⟨⟨_, blockExtend_mem_stabilizer B⟩,
      Subtype.ext (Matrix.ext fun i j ↦ by simp [stabilizerSphereHom, lowerBlock, blockExtend])⟩⟩

theorem coe_stabilizerSphereMulEquiv_apply
    (A : stabilizer (orthogonalGroup (Fin (n + 1)) ℝ) (sphereBasePoint n)) (i j : Fin n) :
    (stabilizerSphereMulEquiv A : Matrix (Fin n) (Fin n) ℝ) i j =
      ((A : orthogonalGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) i.succ j.succ :=
  rfl

end TopComb
