module

public import TopComb.KTheory.Clutching.Lifting
public import TopComb.KTheory.Clutching.Sphere

@[expose] public section

/-!
# The clutching construction over `X × S²`

Atiyah, *K-Theory*, §1.4 and §2.2; Atiyah–Bott, *On the periodicity theorem for complex vector
bundles* (1964). A bundle over `X × S²` is obtained from bundles over the two hemispheres, both
identified with bundles over `X`, glued along `X × S¹` by a clutching function. In terms of
idempotent families: a *clutching path* is a continuous family `V(x, t, z)` of invertible matrices
on the cylinder `X × [0, 1] × S¹` with `V(x, 0, z) = 1` and `V(x, 1, z) Q₀(x) = Q₁(x) V(x, 1, z)`
for idempotent families `Q₀`, `Q₁` on `X`; then `V Q₀ V⁻¹` descends to an idempotent family on
`X × S²` (`ClutchPath.idem`), equal to `Q₀` at the south pole and to `Q₁` at the north pole. Its
clutching function is `F(x, z) = V(x, 1, z) : range Q₀(x) → range Q₁(x)`.

* `TopComb.KTheory.ClutchPath`, `ClutchPath.idem`;
* `ClutchPath.equivalent_of_intertwine`: the class depends only on the clutching function, up to
  isomorphisms of `Q₀` and `Q₁` over `X` (independent of `z`);
* `ClutchPath.exists_idem_eq`: every idempotent family on `X × S²` arises from a clutching path
  (lifting the path of idempotents along the meridians);
* `TopComb.KTheory.clutch G`: the standard clutching of the trivial bundle `ℂ^α` by an invertible
  family `G : X × S¹ → GL_α(ℂ)`, along the rotation path from `1` to `diag(G, G⁻¹)`;
* `TopComb.KTheory.clutch_homotopic`: homotopic clutching functions give homotopic families;
* `ClutchPath.equivalent_clutch_reduce`: every clutching path, completed by the trivial
  complement of its base, is equivalent to the standard clutching of a trivial bundle.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Normalized algebraic equivalence of two idempotent matrices: `a b = e'`, `b a = e`,
`a = e' a e`, `b = e b e'`. -/
def IsEquivPair (e : Matrix α α ℂ) (e' : Matrix β β ℂ) (a : Matrix β α ℂ) (b : Matrix α β ℂ) :
    Prop :=
  a * b = e' ∧ b * a = e ∧ e' * a = a ∧ a * e = a ∧ e * b = b ∧ b * e' = b

/-- A clutching path over `X`: an invertible family on the cylinder `X × [0, 1] × S¹`, equal to
`1` at `t = 0` and intertwining the idempotent families `base₀`, `base₁` at `t = 1`. -/
structure ClutchPath (X : Type*) [TopologicalSpace X] (α : Type) [Fintype α] [DecidableEq α]
    where
  /-- The bundle over the southern hemisphere. -/
  base₀ : IdemFamily X α
  /-- The bundle over the northern hemisphere. -/
  base₁ : IdemFamily X α
  /-- The path of invertible matrices. -/
  path : C(X × unitInterval × Circle, Matrix α α ℂ)
  det_ne_zero : ∀ p, (path p).det ≠ 0
  path_zero : ∀ x z, path (x, 0, z) = 1
  path_one : ∀ x z, path (x, 1, z) * base₀ x = base₁ x * path (x, 1, z)

namespace ClutchPath

/-- The idempotent family `V Q₀ V⁻¹` on the cylinder. -/
def cyl (c : ClutchPath X α) : C(X × unitInterval × Circle, Matrix α α ℂ) :=
  ⟨fun p => c.path p * c.base₀ p.1 * (c.path p)⁻¹,
    ((c.path.continuous.matrix_mul (c.base₀.continuous.comp continuous_fst)).matrix_mul
      (invFamily c.path c.det_ne_zero).continuous)⟩

theorem cyl_apply (c : ClutchPath X α) (p : X × unitInterval × Circle) :
    c.cyl p = c.path p * c.base₀ p.1 * (c.path p)⁻¹ := rfl

theorem cyl_zero (c : ClutchPath X α) (x : X) (z : Circle) : c.cyl (x, 0, z) = c.base₀ x := by
  simp [cyl_apply, c.path_zero]

theorem cyl_one (c : ClutchPath X α) (x : X) (z : Circle) : c.cyl (x, 1, z) = c.base₁ x := by
  rw [cyl_apply, c.path_one, Matrix.mul_assoc, mul_inv_of_det_ne_zero (c.det_ne_zero _),
    Matrix.mul_one]

theorem cyl_mul_self (c : ClutchPath X α) (p : X × unitInterval × Circle) :
    c.cyl p * c.cyl p = c.cyl p := by
  simp only [cyl_apply]
  calc c.path p * c.base₀ p.1 * (c.path p)⁻¹ * (c.path p * c.base₀ p.1 * (c.path p)⁻¹)
      = c.path p * c.base₀ p.1 * ((c.path p)⁻¹ * c.path p) * c.base₀ p.1 * (c.path p)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = c.path p * c.base₀ p.1 * (c.path p)⁻¹ := by
        rw [inv_mul_of_det_ne_zero (c.det_ne_zero _), Matrix.mul_one, Matrix.mul_assoc
          (c.path p), c.base₀.mul_self]

variable [CompactSpace X] [T2Space X]

/-- The clutched idempotent family on `X × S²`. -/
def idem (c : ClutchPath X α) : IdemFamily (X × Sphere2) α :=
  ⟨descendS2 c.cyl (fun x z => by rw [cyl_zero, cyl_zero]) (fun x z => by rw [cyl_one, cyl_one]),
    fun q => by
      obtain ⟨p, rfl⟩ := suspMap_surjective q
      rw [descendS2_apply, cyl_mul_self]⟩

@[simp]
theorem idem_suspMap (c : ClutchPath X α) (p : X × unitInterval × Circle) :
    c.idem (suspMap X p) = c.cyl p :=
  descendS2_apply c.cyl (fun x z => by rw [cyl_zero, cyl_zero])
    (fun x z => by rw [cyl_one, cyl_one]) p

/-- **Uniqueness of clutching.** Two clutching paths whose clutching functions agree up to
isomorphisms of the bases (independent of the circle coordinate) give algebraically equivalent
families. -/
theorem equivalent_of_intertwine (c : ClutchPath X α) (c' : ClutchPath X β)
    (a₀ a₁ : C(X, Matrix β α ℂ)) (b₀ b₁ : C(X, Matrix α β ℂ))
    (h₀ : ∀ x, IsEquivPair (c.base₀ x) (c'.base₀ x) (a₀ x) (b₀ x))
    (h₁ : ∀ x, IsEquivPair (c.base₁ x) (c'.base₁ x) (a₁ x) (b₁ x))
    (hF : ∀ x z, c'.path (x, 1, z) * a₀ x = a₁ x * c.path (x, 1, z)) :
    c.idem.Equivalent c'.idem := by
  -- `F b₀ = b₁ F'` at `t = 1`
  have hF' : ∀ x z, c.path (x, 1, z) * b₀ x = b₁ x * c'.path (x, 1, z) := by
    intro x z
    obtain ⟨h01, h02, h03, h04, h05, h06⟩ := h₀ x
    obtain ⟨h11, h12, h13, h14, h15, h16⟩ := h₁ x
    calc c.path (x, 1, z) * b₀ x = c.path (x, 1, z) * c.base₀ x * b₀ x := by
          rw [Matrix.mul_assoc, h05]
      _ = c.base₁ x * c.path (x, 1, z) * b₀ x := by rw [c.path_one]
      _ = b₁ x * (c'.path (x, 1, z) * a₀ x) * b₀ x := by
          rw [hF, ← h12]; simp only [Matrix.mul_assoc]
      _ = b₁ x * c'.base₁ x * c'.path (x, 1, z) := by
          rw [Matrix.mul_assoc (b₁ x), Matrix.mul_assoc (c'.path _), h01, c'.path_one,
            ← Matrix.mul_assoc]
      _ = b₁ x * c'.path (x, 1, z) := by rw [h16]
  let A : C(X × unitInterval × Circle, Matrix β α ℂ) :=
    ⟨fun p => c'.path p * a₀ p.1 * (c.path p)⁻¹,
      (c'.path.continuous.matrix_mul (a₀.continuous.comp continuous_fst)).matrix_mul
        (invFamily c.path c.det_ne_zero).continuous⟩
  let B : C(X × unitInterval × Circle, Matrix α β ℂ) :=
    ⟨fun p => c.path p * b₀ p.1 * (c'.path p)⁻¹,
      (c.path.continuous.matrix_mul (b₀.continuous.comp continuous_fst)).matrix_mul
        (invFamily c'.path c'.det_ne_zero).continuous⟩
  have hA1 : ∀ x z, A (x, 1, z) = a₁ x := fun x z => by
    change c'.path (x, 1, z) * a₀ x * (c.path (x, 1, z))⁻¹ = a₁ x
    rw [hF, Matrix.mul_assoc, mul_inv_of_det_ne_zero (c.det_ne_zero _), Matrix.mul_one]
  have hB1 : ∀ x z, B (x, 1, z) = b₁ x := fun x z => by
    change c.path (x, 1, z) * b₀ x * (c'.path (x, 1, z))⁻¹ = b₁ x
    rw [hF', Matrix.mul_assoc, mul_inv_of_det_ne_zero (c'.det_ne_zero _), Matrix.mul_one]
  have hA0 : ∀ x z, A (x, 0, z) = a₀ x := fun x z => by
    change c'.path (x, 0, z) * a₀ x * (c.path (x, 0, z))⁻¹ = a₀ x
    simp [c.path_zero, c'.path_zero]
  have hB0 : ∀ x z, B (x, 0, z) = b₀ x := fun x z => by
    change c.path (x, 0, z) * b₀ x * (c'.path (x, 0, z))⁻¹ = b₀ x
    simp [c.path_zero, c'.path_zero]
  refine ⟨descendS2 A (fun x z => by rw [hA0, hA0]) (fun x z => by rw [hA1, hA1]),
    descendS2 B (fun x z => by rw [hB0, hB0]) (fun x z => by rw [hB1, hB1]), fun q => ?_⟩
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  obtain ⟨h01, h02, h03, h04, h05, h06⟩ := h₀ p.1
  simp only [descendS2_apply, idem_suspMap, cyl_apply]
  change c'.path p * a₀ p.1 * (c.path p)⁻¹ * (c.path p * b₀ p.1 * (c'.path p)⁻¹) = _ ∧
    c.path p * b₀ p.1 * (c'.path p)⁻¹ * (c'.path p * a₀ p.1 * (c.path p)⁻¹) = _
  constructor
  · calc c'.path p * a₀ p.1 * (c.path p)⁻¹ * (c.path p * b₀ p.1 * (c'.path p)⁻¹)
        = c'.path p * a₀ p.1 * ((c.path p)⁻¹ * c.path p) * b₀ p.1 * (c'.path p)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = c'.path p * c'.base₀ p.1 * (c'.path p)⁻¹ := by
          rw [inv_mul_of_det_ne_zero (c.det_ne_zero _), Matrix.mul_one, Matrix.mul_assoc
            (c'.path p), h01]
  · calc c.path p * b₀ p.1 * (c'.path p)⁻¹ * (c'.path p * a₀ p.1 * (c.path p)⁻¹)
        = c.path p * b₀ p.1 * ((c'.path p)⁻¹ * c'.path p) * a₀ p.1 * (c.path p)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = c.path p * c.base₀ p.1 * (c.path p)⁻¹ := by
          rw [inv_mul_of_det_ne_zero (c'.det_ne_zero _), Matrix.mul_one, Matrix.mul_assoc
            (c.path p), h02]

/-- **Every idempotent family on `X × S²` is clutched**: lifting the meridians
`t ↦ e(x, suspPt(t, z))` to paths of invertible matrices gives a clutching path. -/
theorem exists_idem_eq (e : IdemFamily (X × Sphere2) α) :
    ∃ c : ClutchPath X α, c.idem = e := by
  -- the family on `(X × S¹) × [0, 1]`
  let E : C((X × Circle) × unitInterval, Matrix α α ℂ) :=
    ⟨fun p => e (p.1.1, suspPt (p.2, p.1.2)), by
      refine e.continuous.comp ?_
      fun_prop⟩
  obtain ⟨V, hdet, hV0, hV⟩ := exists_lift_idem E fun p => e.mul_self _
  let Q₀ : IdemFamily X α := e.comp ⟨fun x => (x, suspPt (0, 1)), by fun_prop⟩
  let Q₁ : IdemFamily X α := e.comp ⟨fun x => (x, suspPt (1, 1)), by fun_prop⟩
  have hE0 : ∀ x z, E ((x, z), 0) = Q₀ x := fun x z => by
    change e (x, suspPt (0, z)) = e (x, suspPt (0, 1)); rw [suspPt_zero]
  have hE1 : ∀ x z, E ((x, z), 1) = Q₁ x := fun x z => by
    change e (x, suspPt (1, z)) = e (x, suspPt (1, 1)); rw [suspPt_one]
  let c : ClutchPath X α :=
    { base₀ := Q₀
      base₁ := Q₁
      path := ⟨fun p => V ((p.1, p.2.2), p.2.1), by fun_prop⟩
      det_ne_zero := fun p => hdet _
      path_zero := fun x z => hV0 _
      path_one := fun x z => by
        have := hV (x, z) 1
        rw [hE0, hE1] at this
        exact this }
  refine ⟨c, IdemFamily.ext fun q => ?_⟩
  obtain ⟨⟨x, t, z⟩, rfl⟩ := suspMap_surjective q
  rw [idem_suspMap, cyl_apply]
  change V ((x, z), t) * Q₀ x * (V ((x, z), t))⁻¹ = e (x, suspPt (t, z))
  have h := hV (x, z) t
  rw [hE0] at h
  rw [h, Matrix.mul_assoc, mul_inv_of_det_ne_zero (hdet _), Matrix.mul_one]
  rfl

/-- The constant clutching path of an idempotent family on `X`: its family is the pullback
along `X × S² → X`. -/
def const (P : IdemFamily X α) : ClutchPath X α where
  base₀ := P
  base₁ := P
  path := ContinuousMap.const _ 1
  det_ne_zero := fun _ => by simp
  path_zero := fun _ _ => rfl
  path_one := fun _ _ => by simp

theorem const_idem (P : IdemFamily X α) :
    (const P).idem = P.comp ⟨Prod.fst, continuous_fst⟩ := by
  ext1 q
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  rw [idem_suspMap, cyl_apply]
  simp [const]

/-- Block sum of clutching paths. -/
def blockDiag (c : ClutchPath X α) (c' : ClutchPath X β) : ClutchPath X (α ⊕ β) where
  base₀ := c.base₀.blockDiag c'.base₀
  base₁ := c.base₁.blockDiag c'.base₁
  path := ⟨fun p => fromBlocks (c.path p) 0 0 (c'.path p),
    Continuous.matrix_fromBlocks c.path.continuous continuous_const continuous_const
      c'.path.continuous⟩
  det_ne_zero := fun p => by
    simp only [ContinuousMap.coe_mk, det_fromBlocks_zero₁₂]
    exact mul_ne_zero (c.det_ne_zero p) (c'.det_ne_zero p)
  path_zero := fun x z => by simp [c.path_zero, c'.path_zero]
  path_one := fun x z => by
    simp [fromBlocks_multiply, c.path_one, c'.path_one]

theorem inv_fromBlocks_diag {A : Matrix α α ℂ} {D : Matrix β β ℂ} (hA : A.det ≠ 0)
    (hD : D.det ≠ 0) : (fromBlocks A 0 0 D)⁻¹ = fromBlocks A⁻¹ 0 0 D⁻¹ :=
  Matrix.inv_eq_left_inv (by
    simp [fromBlocks_multiply, inv_mul_of_det_ne_zero hA, inv_mul_of_det_ne_zero hD])

theorem blockDiag_idem (c : ClutchPath X α) (c' : ClutchPath X β) :
    (c.blockDiag c').idem = c.idem.blockDiag c'.idem := by
  ext1 q
  obtain ⟨p, rfl⟩ := suspMap_surjective q
  simp only [idem_suspMap, IdemFamily.blockDiag_apply, cyl_apply]
  change fromBlocks (c.path p) 0 0 (c'.path p) * fromBlocks (c.base₀ p.1) 0 0 (c'.base₀ p.1) *
    (fromBlocks (c.path p) 0 0 (c'.path p))⁻¹ = _
  rw [inv_fromBlocks_diag (c.det_ne_zero p) (c'.det_ne_zero p)]
  simp [fromBlocks_multiply]

/-- Pullback of a clutching path along a continuous map. -/
def comp (c : ClutchPath X α) (g : C(Y, X)) : ClutchPath Y α where
  base₀ := c.base₀.comp g
  base₁ := c.base₁.comp g
  path := c.path.comp ⟨fun p => (g p.1, p.2), by fun_prop⟩
  det_ne_zero := fun p => c.det_ne_zero _
  path_zero := fun y z => c.path_zero (g y) z
  path_one := fun y z => c.path_one (g y) z

theorem comp_idem [CompactSpace Y] [T2Space Y] (c : ClutchPath X α) (g : C(Y, X)) :
    (c.comp g).idem = c.idem.comp ⟨fun q => (g q.1, q.2), by fun_prop⟩ := by
  ext1 q
  obtain ⟨⟨y, t, z⟩, rfl⟩ := suspMap_surjective q
  rw [idem_suspMap]
  change _ = c.idem (suspMap X (g y, t, z))
  rw [idem_suspMap]
  rfl

end ClutchPath

/-! ### The standard clutching of a trivial bundle -/

/-- Rotation by the angle `θ` between the two copies of `ℂ^α`. -/
def rotMat (α : Type) [Fintype α] [DecidableEq α] (θ : ℝ) : Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  fromBlocks (Real.cos θ • 1) (-(Real.sin θ • 1)) (Real.sin θ • 1) (Real.cos θ • 1)

theorem continuous_rotMat : Continuous (rotMat α) := by
  unfold rotMat
  refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_ <;> fun_prop

theorem rotMat_mul_rotMat_neg (θ : ℝ) : rotMat α θ * rotMat α (-θ) = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  simp only [rotMat, fromBlocks_multiply, Real.cos_neg, Real.sin_neg, neg_smul, neg_neg,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.neg_mul, Matrix.mul_neg,
    smul_neg]
  rw [← fromBlocks_one]
  congr 1
  · rw [← add_smul, ← sq, ← sq, h, one_smul]
  · rw [mul_comm, add_neg_cancel]
  · rw [mul_comm, add_neg_cancel]
  · rw [← add_smul, ← sq, ← sq, add_comm, h, one_smul]

theorem rotMat_neg_mul_rotMat (θ : ℝ) : rotMat α (-θ) * rotMat α θ = 1 := by
  simpa using rotMat_mul_rotMat_neg (α := α) (-θ)

theorem rotMat_zero : rotMat α 0 = 1 := by simp [rotMat]

theorem rotMat_pi_div_two :
    rotMat α (Real.pi / 2) = fromBlocks 0 (-1) 1 0 := by simp [rotMat]

theorem rotMat_neg_pi_div_two :
    rotMat α (-(Real.pi / 2)) = fromBlocks 0 1 (-1) 0 := by simp [rotMat]

/-- The rotation path `diag(A, 1) R(θ) diag(A⁻¹, 1) R(-θ)`, from `1` (`θ = 0`) to
`diag(A, A⁻¹)` (`θ = π/2`). -/
def rotPath (A Ainv : Matrix α α ℂ) (θ : ℝ) : Matrix (α ⊕ α) (α ⊕ α) ℂ :=
  fromBlocks A 0 0 1 * rotMat α θ * fromBlocks Ainv 0 0 1 * rotMat α (-θ)

theorem rotPath_mul_inv {A Ainv : Matrix α α ℂ} (h : A * Ainv = 1) (h' : Ainv * A = 1)
    (θ : ℝ) :
    rotPath A Ainv θ * (rotMat α θ * fromBlocks A 0 0 1 * rotMat α (-θ) *
      fromBlocks Ainv 0 0 1) = 1 := by
  have hD : fromBlocks Ainv 0 0 1 * fromBlocks A 0 0 (1 : Matrix α α ℂ) = 1 := by
    simp [fromBlocks_multiply, h']
  have hD' : fromBlocks A 0 0 1 * fromBlocks Ainv 0 0 (1 : Matrix α α ℂ) = 1 := by
    simp [fromBlocks_multiply, h]
  unfold rotPath
  calc fromBlocks A 0 0 1 * rotMat α θ * fromBlocks Ainv 0 0 1 * rotMat α (-θ) *
        (rotMat α θ * fromBlocks A 0 0 1 * rotMat α (-θ) * fromBlocks Ainv 0 0 1)
      = fromBlocks A 0 0 1 * rotMat α θ * fromBlocks Ainv 0 0 1 *
          (rotMat α (-θ) * rotMat α θ) * fromBlocks A 0 0 1 * rotMat α (-θ) *
          fromBlocks Ainv 0 0 1 := by simp only [Matrix.mul_assoc]
    _ = fromBlocks A 0 0 1 * rotMat α θ * (fromBlocks Ainv 0 0 1 * fromBlocks A 0 0 1) *
          rotMat α (-θ) * fromBlocks Ainv 0 0 1 := by
        rw [rotMat_neg_mul_rotMat, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = fromBlocks A 0 0 1 * (rotMat α θ * rotMat α (-θ)) * fromBlocks Ainv 0 0 1 := by
        rw [hD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rotMat_mul_rotMat_neg, Matrix.mul_one, hD']

theorem rotPath_zero {A Ainv : Matrix α α ℂ} (h : A * Ainv = 1) : rotPath A Ainv 0 = 1 := by
  simp [rotPath, rotMat_zero, fromBlocks_multiply, h]

theorem rotPath_pi_div_two (A Ainv : Matrix α α ℂ) :
    rotPath A Ainv (Real.pi / 2) = fromBlocks A 0 0 Ainv := by
  simp [rotPath, rotMat_pi_div_two, rotMat_neg_pi_div_two, fromBlocks_multiply]

variable [CompactSpace X] [T2Space X]

/-- The base `diag(1, 0)` of the standard clutching. -/
def trivBase (X : Type*) [TopologicalSpace X] (α : Type) [Fintype α] [DecidableEq α] :
    IdemFamily X (α ⊕ α) :=
  (IdemFamily.one X α).blockDiag (IdemFamily.zero X α)

/-- **The standard clutching** of the trivial bundle `ℂ^α` over `X × S²` by an invertible family
`G : X × S¹ → GL_α(ℂ)`: the clutching path `diag(G, 1) R(π t/2) diag(G⁻¹, 1) R(-π t/2)` on
`ℂ^α ⊕ ℂ^α`, with base `diag(1, 0)` and clutching function `diag(G, G⁻¹)`. -/
def clutch (G : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0) :
    ClutchPath X (α ⊕ α) where
  base₀ := trivBase X α
  base₁ := trivBase X α
  path := ⟨fun p => rotPath (G (p.1, p.2.2)) (invFamily G hG (p.1, p.2.2)) (Real.pi * p.2.1 / 2),
    by
      unfold rotPath
      have hG' := (invFamily G hG).continuous
      have hθ : Continuous fun p : X × unitInterval × Circle => Real.pi * (p.2.1 : ℝ) / 2 := by
        fun_prop
      refine (((Continuous.matrix_fromBlocks (G.continuous.comp (by fun_prop)) continuous_const
        continuous_const continuous_const).matrix_mul (continuous_rotMat.comp hθ)).matrix_mul
        (Continuous.matrix_fromBlocks (hG'.comp (by fun_prop)) continuous_const
          continuous_const continuous_const)).matrix_mul (continuous_rotMat.comp hθ.neg)⟩
  det_ne_zero := fun p => det_ne_zero_of_mul_eq_one
    (rotPath_mul_inv (mul_inv_of_det_ne_zero (hG _)) (inv_mul_of_det_ne_zero (hG _)) _)
  path_zero := fun x z => by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero, zero_div]
    exact rotPath_zero (mul_inv_of_det_ne_zero (hG _))
  path_one := fun x z => by
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one]
    rw [rotPath_pi_div_two]
    simp [trivBase, fromBlocks_multiply]

omit [CompactSpace X] [T2Space X] in
theorem clutch_path_one (G : C(X × Circle, Matrix α α ℂ)) (hG : ∀ p, (G p).det ≠ 0)
    (x : X) (z : Circle) :
    (clutch G hG).path (x, 1, z) = fromBlocks (G (x, z)) 0 0 (G (x, z))⁻¹ := by
  change rotPath _ _ (Real.pi * ((1 : unitInterval) : ℝ) / 2) = _
  rw [Set.Icc.coe_one, mul_one, rotPath_pi_div_two]
  rfl

/-- **Homotopy invariance of clutching**: a homotopy of invertible clutching functions gives a
homotopy of the clutched families. -/
theorem clutch_homotopic (H : C(unitInterval × X × Circle, Matrix α α ℂ))
    (hH : ∀ p, (H p).det ≠ 0) :
    let G₀ : C(X × Circle, Matrix α α ℂ) := H.comp ⟨fun p => (0, p), by fun_prop⟩
    let G₁ : C(X × Circle, Matrix α α ℂ) := H.comp ⟨fun p => (1, p), by fun_prop⟩
    ∀ (h₀ : ∀ p, (G₀ p).det ≠ 0) (h₁ : ∀ p, (G₁ p).det ≠ 0),
      (clutch G₀ h₀).idem.Homotopic (clutch G₁ h₁).idem := by
  intro G₀ G₁ h₀ h₁
  let G' : C((unitInterval × X) × Circle, Matrix α α ℂ) :=
    H.comp ⟨fun p => (p.1.1, p.1.2, p.2), by fun_prop⟩
  have hG' : ∀ p, (G' p).det ≠ 0 := fun p => hH _
  let c := clutch G' hG'
  refine ⟨c.idem.comp ⟨fun p => ((p.1, p.2.1), p.2.2), by fun_prop⟩, fun q => ?_, fun q => ?_⟩
  · obtain ⟨⟨x, t, z⟩, rfl⟩ := suspMap_surjective q
    change c.idem (suspMap _ ((0, x), t, z)) = _
    rw [ClutchPath.idem_suspMap, ClutchPath.idem_suspMap]
    rfl
  · obtain ⟨⟨x, t, z⟩, rfl⟩ := suspMap_surjective q
    change c.idem (suspMap _ ((1, x), t, z)) = _
    rw [ClutchPath.idem_suspMap, ClutchPath.idem_suspMap]
    rfl


/-! ### Reduction to trivial bundles -/

/-- The complementary idempotent family `1 - e`. -/
def IdemFamily.compl (e : IdemFamily Y α) : IdemFamily Y α :=
  ⟨⟨fun y => 1 - e y, by fun_prop⟩, fun y => by
    simp [Matrix.sub_mul, Matrix.mul_sub, e.mul_self]⟩

@[simp]
theorem IdemFamily.compl_apply (e : IdemFamily Y α) (y : Y) : e.compl y = 1 - e y := rfl

section ReduceAlgebra

variable {Q₀ Q₁ F U : Matrix α α ℂ}

theorem mul_one_sub_self {Q : Matrix α α ℂ} (h : Q * Q = Q) : Q * (1 - Q) = 0 := by
  rw [Matrix.mul_sub, h, Matrix.mul_one, sub_self]

theorem one_sub_self_mul {Q : Matrix α α ℂ} (h : Q * Q = Q) : (1 - Q) * Q = 0 := by
  rw [Matrix.sub_mul, h, Matrix.one_mul, sub_self]

theorem one_sub_mul_one_sub_of_idem {Q : Matrix α α ℂ} (h : Q * Q = Q) :
    (1 - Q) * (1 - Q) = 1 - Q := by
  rw [Matrix.sub_mul, mul_one_sub_self h, Matrix.one_mul, sub_zero]

/-- The clutching function `U⁻¹ F Q₀ + (1 - Q₀)` of the reduction. -/
def reduceFun (Q₀ F U : Matrix α α ℂ) : Matrix α α ℂ := U⁻¹ * F * Q₀ + (1 - Q₀)

theorem inv_mul_eq_of_mul_eq {A Q Q' : Matrix α α ℂ} (hA : A.det ≠ 0) (h : A * Q = Q' * A) :
    Q * A⁻¹ = A⁻¹ * Q' := by
  calc Q * A⁻¹ = A⁻¹ * (A * Q) * A⁻¹ := by
        rw [← Matrix.mul_assoc, inv_mul_of_det_ne_zero hA, Matrix.one_mul]
    _ = A⁻¹ * Q' := by
        rw [h, Matrix.mul_assoc, Matrix.mul_assoc, mul_inv_of_det_ne_zero hA, Matrix.mul_one]

theorem reduceFun_mul (hQ₀ : Q₀ * Q₀ = Q₀) (hF : F.det ≠ 0) (hU : U.det ≠ 0)
    (hFQ : F * Q₀ = Q₁ * F) (hUQ : U * Q₀ = Q₁ * U) :
    reduceFun Q₀ F U * (F⁻¹ * U * Q₀ + (1 - Q₀)) = 1 := by
  have h1 : Q₀ * F⁻¹ = F⁻¹ * Q₁ := inv_mul_eq_of_mul_eq hF hFQ
  have h2 : Q₀ * U⁻¹ = U⁻¹ * Q₁ := inv_mul_eq_of_mul_eq hU hUQ
  -- the four products
  have e1 : U⁻¹ * F * Q₀ * (F⁻¹ * U * Q₀) = Q₀ := by
    calc U⁻¹ * F * Q₀ * (F⁻¹ * U * Q₀) = U⁻¹ * F * (Q₀ * F⁻¹) * U * Q₀ := by
          simp only [Matrix.mul_assoc]
      _ = U⁻¹ * (F * F⁻¹) * (Q₁ * U) * Q₀ := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = Q₀ := by
          rw [mul_inv_of_det_ne_zero hF, Matrix.mul_one, ← hUQ, ← Matrix.mul_assoc,
            inv_mul_of_det_ne_zero hU, Matrix.one_mul, hQ₀]
  have e2 : U⁻¹ * F * Q₀ * (1 - Q₀) = 0 := by
    rw [Matrix.mul_assoc, mul_one_sub_self hQ₀, Matrix.mul_zero]
  have e3 : (1 - Q₀) * (F⁻¹ * U * Q₀) = 0 := by
    calc (1 - Q₀) * (F⁻¹ * U * Q₀) = (1 - Q₀) * (F⁻¹ * (U * Q₀)) := by
          simp only [Matrix.mul_assoc]
      _ = (1 - Q₀) * Q₀ * F⁻¹ * U := by
          rw [hUQ, ← Matrix.mul_assoc F⁻¹, ← h1]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [one_sub_self_mul hQ₀]; simp
  unfold reduceFun
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, e3, one_sub_mul_one_sub_of_idem hQ₀]
  abel

theorem reduce_isEquivPair₀ (hQ₀ : Q₀ * Q₀ = Q₀) :
    IsEquivPair (fromBlocks Q₀ 0 0 (1 - Q₀))
      (fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix α α ℂ))
      (fromBlocks Q₀ (1 - Q₀) 0 0) (fromBlocks Q₀ 0 (1 - Q₀) 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, hQ₀, mul_one_sub_self hQ₀, one_sub_self_mul hQ₀,
      one_sub_mul_one_sub_of_idem hQ₀]

theorem reduce_isEquivPair₁ (hQ₀ : Q₀ * Q₀ = Q₀) (hQ₁ : Q₁ * Q₁ = Q₁) (hU : U.det ≠ 0)
    (hUQ : U * Q₀ = Q₁ * U) :
    IsEquivPair (fromBlocks Q₁ 0 0 (1 - Q₀))
      (fromBlocks (1 : Matrix α α ℂ) 0 0 (0 : Matrix α α ℂ))
      (fromBlocks (U⁻¹ * Q₁) (1 - Q₀) 0 0) (fromBlocks (U * Q₀) 0 (1 - Q₀) 0) := by
  have h2 : Q₀ * U⁻¹ = U⁻¹ * Q₁ := inv_mul_eq_of_mul_eq hU hUQ
  have hm1 : U⁻¹ * Q₁ * (U * Q₀) = Q₀ := by
    rw [← h2, Matrix.mul_assoc, ← Matrix.mul_assoc U⁻¹, inv_mul_of_det_ne_zero hU,
      Matrix.one_mul, hQ₀]
  have hm2 : U * Q₀ * (U⁻¹ * Q₁) = Q₁ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q₀, h2, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      mul_inv_of_det_ne_zero hU, Matrix.one_mul, hQ₁]
  have hm3 : U * Q₀ * (1 - Q₀) = 0 := by rw [Matrix.mul_assoc, mul_one_sub_self hQ₀]; simp
  have hm4 : (1 - Q₀) * (U⁻¹ * Q₁) = 0 := by
    rw [← h2, ← Matrix.mul_assoc, one_sub_self_mul hQ₀]; simp
  have hm5 : U⁻¹ * Q₁ * Q₁ = U⁻¹ * Q₁ := by rw [Matrix.mul_assoc, hQ₁]
  have hm6 : Q₁ * (U * Q₀) = U * Q₀ := by rw [← Matrix.mul_assoc, ← hUQ, Matrix.mul_assoc, hQ₀]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [fromBlocks_multiply, hm1, hm2, hm3, hm4, hm5, hm6, one_sub_mul_one_sub_of_idem hQ₀]

theorem reduce_intertwine (hQ₀ : Q₀ * Q₀ = Q₀) (hFQ : F * Q₀ = Q₁ * F) :
    fromBlocks (reduceFun Q₀ F U) 0 0 (reduceFun Q₀ F U)⁻¹ * fromBlocks Q₀ (1 - Q₀) 0 0 =
      fromBlocks (U⁻¹ * Q₁) (1 - Q₀) 0 0 * fromBlocks F 0 0 1 := by
  have g1 : reduceFun Q₀ F U * Q₀ = U⁻¹ * Q₁ * F := by
    rw [reduceFun, Matrix.add_mul, Matrix.mul_assoc, hQ₀, one_sub_self_mul hQ₀, add_zero,
      Matrix.mul_assoc, Matrix.mul_assoc, hFQ]
  have g2 : reduceFun Q₀ F U * (1 - Q₀) = 1 - Q₀ := by
    rw [reduceFun, Matrix.add_mul, Matrix.mul_assoc, mul_one_sub_self hQ₀, Matrix.mul_zero,
      zero_add, one_sub_mul_one_sub_of_idem hQ₀]
  simp [fromBlocks_multiply, g1, g2]

end ReduceAlgebra

namespace ClutchPath

/-- The clutching function at `z = 1`, an isomorphism from `base₀` to `base₁`. -/
def endPt (c : ClutchPath X α) : C(X, Matrix α α ℂ) :=
  c.path.comp ⟨fun x => (x, 1, 1), by fun_prop⟩

/-- The clutching function of the reduction to a trivial bundle,
`U⁻¹ F Q₀ + (1 - Q₀)` with `F = V(·, 1, ·)`, `U = F(·, 1)`. -/
def reduceClutchFun (c : ClutchPath X α) : C(X × Circle, Matrix α α ℂ) :=
  ⟨fun p => reduceFun (c.base₀ p.1) (c.path (p.1, 1, p.2)) (c.endPt p.1), by
    unfold reduceFun
    have hU := (invFamily c.endPt fun x => c.det_ne_zero _).continuous
    refine Continuous.add (Continuous.matrix_mul (Continuous.matrix_mul (hU.comp continuous_fst)
      (c.path.continuous.comp (by fun_prop))) (c.base₀.continuous.comp continuous_fst)) ?_
    exact continuous_const.sub (c.base₀.continuous.comp continuous_fst)⟩

omit [CompactSpace X] [T2Space X] in
theorem reduceClutchFun_det_ne_zero (c : ClutchPath X α) (p : X × Circle) :
    (c.reduceClutchFun p).det ≠ 0 :=
  det_ne_zero_of_mul_eq_one (reduceFun_mul (c.base₀.mul_self p.1) (c.det_ne_zero _)
    (c.det_ne_zero _) (c.path_one _ _) (c.path_one _ _))

/-- **Reduction to trivial bundles.** A clutched family plus the complement of its southern base
is equivalent to the standard clutching of a trivial bundle. -/
theorem equivalent_clutch_reduce (c : ClutchPath X α) :
    (c.blockDiag (const c.base₀.compl)).idem.Equivalent
      (clutch c.reduceClutchFun c.reduceClutchFun_det_ne_zero).idem := by
  refine equivalent_of_intertwine _ _
    ⟨fun x => fromBlocks (c.base₀ x) (1 - c.base₀ x) 0 0, by
      refine Continuous.matrix_fromBlocks c.base₀.continuous ?_ continuous_const
        continuous_const; fun_prop⟩
    ⟨fun x => fromBlocks ((c.endPt x)⁻¹ * c.base₁ x) (1 - c.base₀ x) 0 0, by
      refine Continuous.matrix_fromBlocks ?_ ?_ continuous_const continuous_const
      · exact (invFamily c.endPt fun x => c.det_ne_zero _).continuous.matrix_mul
          c.base₁.continuous
      · fun_prop⟩
    ⟨fun x => fromBlocks (c.base₀ x) 0 (1 - c.base₀ x) 0, by
      refine Continuous.matrix_fromBlocks c.base₀.continuous continuous_const ?_
        continuous_const; fun_prop⟩
    ⟨fun x => fromBlocks (c.endPt x * c.base₀ x) 0 (1 - c.base₀ x) 0, by
      refine Continuous.matrix_fromBlocks ?_ continuous_const ?_ continuous_const
      · exact c.endPt.continuous.matrix_mul c.base₀.continuous
      · fun_prop⟩ (fun x => ?_) (fun x => ?_) (fun x z => ?_)
  · exact reduce_isEquivPair₀ (c.base₀.mul_self x)
  · exact reduce_isEquivPair₁ (c.base₀.mul_self x) (c.base₁.mul_self x) (c.det_ne_zero _)
      (c.path_one _ _)
  · simp only [ContinuousMap.coe_mk]
    rw [clutch_path_one]
    exact reduce_intertwine (c.base₀.mul_self x) (c.path_one x z)

end ClutchPath

end TopComb.KTheory
