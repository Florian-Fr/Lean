module

public import TopComb.KTheory.Clutching.TwistedRiesz

@[expose] public section

/-!
# The Riesz invariant of linear clutching functions

Atiyah–Bott, *On the periodicity theorem for complex vector bundles* (1964), §2–3; Atiyah,
*K-Theory*, §2.2 and §2.7. Let `V` be a line bundle over a compact Hausdorff space `X` and `W` an
injective clutching function over the sphere bundle `S(V)` that is *linear* in the fibre
coordinate: `W(x, c v) = W⁺(x, v) + c W⁻(x, v)` for `|c| = 1`. On the fibre through `(x, v)` the
matrices `W(x, v)ᴴ W(x, z v)` form a pencil `z a + b` that is invertible on the unit circle; its
Riesz projection does not depend on `v` and descends to an idempotent family `Q` on `X`. Its class
`ν(W) = [Q] ∈ K(X)` is the inverse of the Thom isomorphism on linear clutching functions.

* `TopComb.KTheory.SMap.IsLin`: linearity in the fibre coordinate, with `SMap.wPlus`,
  `SMap.wMinus` the two components;
* `TopComb.KTheory.SMap.nuLin`: the Riesz invariant `ν`;
* `TopComb.KTheory.SMap.nuLin_congr`: `ν` depends only on the clutching function;
* `TopComb.KTheory.SMap.nuLin_pull`: `ν` is natural under pullback;
* `TopComb.KTheory.SMap.nuLin_eq_of_homotopy`: `ν` is invariant under homotopies of linear
  clutching functions (clutching data over `[0, 1] × X`);
* `TopComb.KTheory.SMap.nuLin_blockSum`: `ν` is additive on block sums;
* `TopComb.KTheory.SMap.nuLin_eq_zero_of_const`: `ν` vanishes on clutching functions constant on
  the fibres;
* `TopComb.KTheory.SMap.nuLin_mul_left`: `ν` is unchanged by a fibrewise constant isomorphism on
  the left;
* `TopComb.KTheory.SMap.nuLin_thetaSIso`: `ν((v ⊗ R) ⊕ (1 - R)) = [R]`;
* `TopComb.KTheory.SMap.nuLin_thetaExt`: `ν` of the clutching function
  `(0 ⊕ -W) + ((v ⊗ q) ⊕ (1 - q))` is `ν(W) + [q]`.
-/

noncomputable section

namespace TopComb.KTheory

open Matrix Complex
open scoped Kronecker

variable {X : Type} [TopologicalSpace X] {N : ℕ}

namespace Proj

variable {P : Proj X N}

@[simp]
theorem sphRot_one (s : P.sphereBundle) : P.sphRot 1 s = s := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change ((1 : Circle) : ℂ) • s.1.2 = s.1.2
  rw [Circle.coe_one, one_smul]

theorem sphRot_sphRot (c c' : Circle) (s : P.sphereBundle) :
    P.sphRot c (P.sphRot c' s) = P.sphRot (c * c') s := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change (c : ℂ) • (c' : ℂ) • s.1.2 = ((c * c' : Circle) : ℂ) • s.1.2
  rw [Circle.coe_mul, smul_smul]

theorem continuous_sphRot_const (c : Circle) : Continuous (P.sphRot c) :=
  continuous_sphRot.comp (continuous_const.prodMk continuous_id)

theorem sphereMap_sphRot {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (c : Circle)
    (r : (P.comp f).sphereBundle) :
    P.sphereMap f ((P.comp f).sphRot c r) = P.sphRot c (P.sphereMap f r) := rfl

end Proj

/-- A square matrix with trivial kernel has nonzero determinant. -/
theorem det_ne_zero_of_mulVec_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h : ∀ w, M *ᵥ w = 0 → w = 0) : M.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hw (h w hMw)

/-- The pencil `z q + (1 - q)` of an idempotent is invertible for `z ≠ 0`. -/
theorem det_pencil_idem_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] {q : Matrix ι ι ℂ}
    (hq : q * q = q) {z : ℂ} (hz : z ≠ 0) : (z • q + (1 - q)).det ≠ 0 := by
  refine det_ne_zero_of_mul_eq_one (B := z⁻¹ • q + (1 - q)) ?_
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hq,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sub_self, add_zero,
    inv_mul_cancel₀ hz, one_smul]
  abel

/-- `rieszPt` is invariant under rotating the pencil and multiplying it by an invertible matrix
on the left. -/
theorem rieszPt_rotate {ι : Type} [Fintype ι] [DecidableEq ι] {a b g : Matrix ι ι ℂ}
    (hg : g.det ≠ 0) {c : ℂ} (hc : ‖c‖ = 1) (hP : ∀ z : ℂ, ‖z‖ = 1 → (z • a + b).det ≠ 0) :
    rieszPt (c • (g * a)) (g * b) = rieszPt a b := by
  rw [rieszPt, rieszPt, map_smul, map_mul, map_mul,
    rieszProj_rotate (isUnit_matToEnd hg) hc (isUnit_matToEnd_pencil hP)]

theorem vcol_smul {ι : Type} [DecidableEq ι] (c : ℂ) (v : Fin N → ℂ) :
    vcol ι (c • v) = c • vcol ι v := by
  ext p j
  simp only [vcol, of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The product formula for the clutching functions `(0 ⊕ -X) + (J ⊕ K)`. -/
theorem fromCols_fromRows_conj_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (X X' : Matrix κ ι ℂ) (J J' : Matrix μ κ ℂ) (K K' : Matrix κ κ ℂ) :
    (fromCols (fromRows 0 (-X)) (fromRows J K))ᴴ * fromCols (fromRows 0 (-X')) (fromRows J' K') =
      fromBlocks (Xᴴ * X') (-(Xᴴ * K')) (-(Kᴴ * X')) (Jᴴ * J' + Kᴴ * K') := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols,
    conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    fromCols_mul_fromRows, fromCols_mul_fromRows, fromCols_mul_fromRows]
  simp

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### Linear algebra over a point of the sphere bundle -/

theorem U_mul_U_conjTranspose (A : SMap P ι κ) (s : P.sphereBundle) :
    A.toSIso.U s * (A.toSIso.U s)ᴴ = A.q s.1.1 :=
  A.toSIso.U_right s

theorem det_U_conjTranspose_mul_ne_zero (A : SMap P ι κ) (s : P.sphereBundle)
    {M : Matrix κ ι ℂ} (hM : A.q s.1.1 * M = M) (hMu : IsUnit (Mᴴ * M)) :
    ((A.toSIso.U s)ᴴ * M).det ≠ 0 := by
  refine det_ne_zero_of_mulVec_eq_zero fun w hw => isUnit_gram_iff.1 hMu w ?_
  have e : M *ᵥ w = A.toSIso.U s *ᵥ (((A.toSIso.U s)ᴴ * M) *ᵥ w) := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc, A.U_mul_U_conjTranspose, hM]
  rw [e, hw, mulVec_zero]

/-- Two injective maps into the range of `q` give an invertible `M₁ᴴ M₂`. -/
theorem det_conjTranspose_mul_ne_zero (A : SMap P ι κ) (s : P.sphereBundle)
    {M₁ M₂ : Matrix κ ι ℂ} (h₁ : A.q s.1.1 * M₁ = M₁) (hu₁ : IsUnit (M₁ᴴ * M₁))
    (h₂ : A.q s.1.1 * M₂ = M₂) (hu₂ : IsUnit (M₂ᴴ * M₂)) : (M₁ᴴ * M₂).det ≠ 0 := by
  set U := A.toSIso.U s
  have e : M₁ᴴ * M₂ = (Uᴴ * M₁)ᴴ * (Uᴴ * M₂) := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, A.U_mul_U_conjTranspose, h₂]
  rw [e, det_mul, det_conjTranspose]
  exact mul_ne_zero (star_ne_zero.2 (A.det_U_conjTranspose_mul_ne_zero s h₁ hu₁))
    (A.det_U_conjTranspose_mul_ne_zero s h₂ hu₂)

/-- On the range of `q`, `Mᴴ` is `g Wᴴ` for an invertible `g`, for any injective `M` into the
range of `q`. -/
theorem exists_conjTranspose_mul_eq (A : SMap P ι κ) (s : P.sphereBundle) {M : Matrix κ ι ℂ}
    (hM : A.q s.1.1 * M = M) (hMu : IsUnit (Mᴴ * M)) :
    ∃ g : Matrix ι ι ℂ, g.det ≠ 0 ∧
      ∀ y : Matrix κ ι ℂ, A.q s.1.1 * y = y → Mᴴ * y = g * ((A.W s)ᴴ * y) := by
  set U := A.toSIso.U s
  have ha := A.det_U_conjTranspose_mul_ne_zero s hM hMu
  have hb := A.det_U_conjTranspose_mul_ne_zero s (A.q_mul_W s) (A.isUnit s)
  refine ⟨(Uᴴ * M)ᴴ * ((Uᴴ * A.W s)ᴴ)⁻¹, ?_, fun y hy => ?_⟩
  · rw [det_mul, det_nonsing_inv, det_conjTranspose, det_conjTranspose]
    refine mul_ne_zero (star_ne_zero.2 ha) ?_
    rw [Ring.inverse_eq_inv']
    exact inv_ne_zero (star_ne_zero.2 hb)
  · have hbu : ((Uᴴ * A.W s)ᴴ).det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.2 hb
    have ey : y = U * (Uᴴ * y) := by rw [← Matrix.mul_assoc, A.U_mul_U_conjTranspose, hy]
    have e1 : Mᴴ * y = (Uᴴ * M)ᴴ * (Uᴴ * y) := by
      conv_lhs => rw [ey]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    have e2 : (A.W s)ᴴ * y = (Uᴴ * A.W s)ᴴ * (Uᴴ * y) := by
      conv_lhs => rw [ey]
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, e2, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (Uᴴ * y),
      inv_mul_of_det_ne_zero hbu, Matrix.one_mul]

/-! ### Linearity in the fibre coordinate -/

/-- The even part `(W(x, v) + W(x, -v)) / 2`. -/
def wPlus (A : SMap P ι κ) : C(P.sphereBundle, Matrix κ ι ℂ) :=
  ⟨fun s => (2 : ℂ)⁻¹ • (A.W s + A.W (P.sphRot (-1) s)), by
    have h := A.W.continuous.comp (Proj.continuous_sphRot_const (P := P) (-1))
    exact (A.W.continuous.add h).const_smul (2 : ℂ)⁻¹⟩

/-- The odd part `(W(x, v) - W(x, -v)) / 2`. -/
def wMinus (A : SMap P ι κ) : C(P.sphereBundle, Matrix κ ι ℂ) :=
  ⟨fun s => (2 : ℂ)⁻¹ • (A.W s - A.W (P.sphRot (-1) s)), by
    have h := A.W.continuous.comp (Proj.continuous_sphRot_const (P := P) (-1))
    exact (A.W.continuous.sub h).const_smul (2 : ℂ)⁻¹⟩

/-- The clutching function is linear in the fibre coordinate: `W(x, c v) = W⁺ + c W⁻`. -/
def IsLin (A : SMap P ι κ) : Prop :=
  ∀ (c : Circle) (s : P.sphereBundle), A.W (P.sphRot c s) = A.wPlus s + (c : ℂ) • A.wMinus s

theorem isLin_of (A : SMap P ι κ) (F₀ F₁ : P.sphereBundle → Matrix κ ι ℂ)
    (h : ∀ (c : Circle) s, A.W (P.sphRot c s) = F₀ s + (c : ℂ) • F₁ s) :
    A.IsLin ∧ (∀ s, A.wPlus s = F₀ s) ∧ ∀ s, A.wMinus s = F₁ s := by
  have h1 : ∀ s, A.W s = F₀ s + F₁ s := fun s => by
    have := h 1 s
    rwa [Proj.sphRot_one, Circle.coe_one, one_smul] at this
  have h2 : ∀ s, A.W (P.sphRot (-1) s) = F₀ s - F₁ s := fun s => by
    rw [h, Circle.coe_neg, Circle.coe_one, neg_one_smul, sub_eq_add_neg]
  have hp : ∀ s, A.wPlus s = F₀ s := fun s => by
    change (2 : ℂ)⁻¹ • (A.W s + A.W (P.sphRot (-1) s)) = F₀ s
    rw [h1, h2, add_add_sub_cancel, ← two_smul ℂ (F₀ s), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hm : ∀ s, A.wMinus s = F₁ s := fun s => by
    change (2 : ℂ)⁻¹ • (A.W s - A.W (P.sphRot (-1) s)) = F₁ s
    rw [h1, h2, add_sub_sub_cancel, ← two_smul ℂ (F₁ s), smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  exact ⟨fun c s => by rw [h, hp, hm], hp, hm⟩

theorem q_mul_wPlus (A : SMap P ι κ) (s : P.sphereBundle) : A.q s.1.1 * A.wPlus s = A.wPlus s := by
  change A.q s.1.1 * ((2 : ℂ)⁻¹ • (A.W s + A.W (P.sphRot (-1) s))) = _
  rw [Matrix.mul_smul, Matrix.mul_add, A.q_mul_W,
    show A.q s.1.1 = A.q (P.sphRot (-1) s).1.1 from rfl, A.q_mul_W]
  rfl

theorem q_mul_wMinus (A : SMap P ι κ) (s : P.sphereBundle) :
    A.q s.1.1 * A.wMinus s = A.wMinus s := by
  change A.q s.1.1 * ((2 : ℂ)⁻¹ • (A.W s - A.W (P.sphRot (-1) s))) = _
  rw [Matrix.mul_smul, Matrix.mul_sub, A.q_mul_W,
    show A.q s.1.1 = A.q (P.sphRot (-1) s).1.1 from rfl, A.q_mul_W]
  rfl

theorem wPlus_sphRot (A : SMap P ι κ) (hA : A.IsLin) (c : Circle) (s : P.sphereBundle) :
    A.wPlus (P.sphRot c s) = A.wPlus s := by
  change (2 : ℂ)⁻¹ • (A.W (P.sphRot c s) + A.W (P.sphRot (-1) (P.sphRot c s))) = A.wPlus s
  rw [Proj.sphRot_sphRot, hA, hA, Circle.coe_mul, Circle.coe_neg, Circle.coe_one, neg_one_mul,
    neg_smul, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ (A.wPlus s), smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem wMinus_sphRot (A : SMap P ι κ) (hA : A.IsLin) (c : Circle) (s : P.sphereBundle) :
    A.wMinus (P.sphRot c s) = (c : ℂ) • A.wMinus s := by
  change (2 : ℂ)⁻¹ • (A.W (P.sphRot c s) - A.W (P.sphRot (-1) (P.sphRot c s))) = _
  rw [Proj.sphRot_sphRot, hA, hA, Circle.coe_mul, Circle.coe_neg, Circle.coe_one, neg_one_mul,
    neg_smul, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℂ ((c : ℂ) • A.wMinus s),
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### The pencil and its Riesz projection -/

/-- The leading coefficient `W(x, v)ᴴ W⁻(x, v)` of the pencil. -/
def penA (A : SMap P ι κ) : C(P.sphereBundle, Matrix ι ι ℂ) :=
  ⟨fun s => (A.W s)ᴴ * A.wMinus s, A.W.continuous.matrix_conjTranspose.matrix_mul
    A.wMinus.continuous⟩

/-- The constant coefficient `W(x, v)ᴴ W⁺(x, v)` of the pencil. -/
def penB (A : SMap P ι κ) : C(P.sphereBundle, Matrix ι ι ℂ) :=
  ⟨fun s => (A.W s)ᴴ * A.wPlus s, A.W.continuous.matrix_conjTranspose.matrix_mul
    A.wPlus.continuous⟩

theorem penA_apply (A : SMap P ι κ) (s : P.sphereBundle) :
    A.penA s = (A.W s)ᴴ * A.wMinus s := rfl

theorem penB_apply (A : SMap P ι κ) (s : P.sphereBundle) :
    A.penB s = (A.W s)ᴴ * A.wPlus s := rfl

theorem pencil_eq (A : SMap P ι κ) (hA : A.IsLin) (s : P.sphereBundle) (c : Circle) :
    (c : ℂ) • A.penA s + A.penB s = (A.W s)ᴴ * A.W (P.sphRot c s) := by
  rw [penA_apply, penB_apply, hA, Matrix.mul_add, Matrix.mul_smul, add_comm]

theorem det_pencil_ne_zero (A : SMap P ι κ) (hA : A.IsLin) (s : P.sphereBundle) (c : Circle) :
    ((c : ℂ) • A.penA s + A.penB s).det ≠ 0 := by
  rw [A.pencil_eq hA]
  exact A.det_conjTranspose_mul_ne_zero s (A.q_mul_W s) (A.isUnit s)
    (A.q_mul_W (P.sphRot c s)) (A.isUnit _)

theorem det_pencil_ne_zero' (A : SMap P ι κ) (hA : A.IsLin) (s : P.sphereBundle) (z : ℂ)
    (hz : ‖z‖ = 1) : (z • A.penA s + A.penB s).det ≠ 0 :=
  A.det_pencil_ne_zero hA s ⟨z, by simpa [Submonoid.unitSphere] using hz⟩

/-- The Riesz projection may be computed with `Mᴴ` in place of `W(x, v)ᴴ`, for any injective
`M` into the range of `q`. -/
theorem rieszPt_pen_eq (A : SMap P ι κ) (hA : A.IsLin) (s : P.sphereBundle) {M : Matrix κ ι ℂ}
    (hM : A.q s.1.1 * M = M) (hMu : IsUnit (Mᴴ * M)) :
    rieszPt (Mᴴ * A.wMinus s) (Mᴴ * A.wPlus s) = rieszPt (A.penA s) (A.penB s) := by
  obtain ⟨g, hg, hgM⟩ := A.exists_conjTranspose_mul_eq s hM hMu
  rw [hgM _ (A.q_mul_wMinus s), hgM _ (A.q_mul_wPlus s)]
  exact rieszPt_mul_left hg (A.det_pencil_ne_zero' hA s)

theorem rieszPt_sphRot (A : SMap P ι κ) (hA : A.IsLin) (c : Circle) (s : P.sphereBundle) :
    rieszPt (A.penA (P.sphRot c s)) (A.penB (P.sphRot c s)) = rieszPt (A.penA s) (A.penB s) := by
  obtain ⟨g, hg, hgM⟩ := A.exists_conjTranspose_mul_eq s (A.q_mul_W (P.sphRot c s))
    (A.isUnit (P.sphRot c s))
  rw [penA_apply, penB_apply, A.wMinus_sphRot hA, A.wPlus_sphRot hA, Matrix.mul_smul,
    hgM _ (A.q_mul_wMinus s), hgM _ (A.q_mul_wPlus s)]
  exact rieszPt_rotate hg (Circle.norm_coe c) (A.det_pencil_ne_zero' hA s)

variable [CompactSpace X] [T2Space X]

/-- The Riesz projection descends to the base. -/
theorem exists_rieszBase (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) :
    ∃ Q : C(X, Matrix ι ι ℂ), ∀ s, Q s.1.1 = rieszPt (A.penA s) (A.penB s) := by
  have hc : Continuous fun s => rieszPt (A.penA s) (A.penB s) :=
    continuous_rieszMat A.penA A.penB (A.det_pencil_ne_zero hA)
  obtain ⟨Q, hQ⟩ := Proj.exists_sphere_descend hP ⟨_, hc⟩ fun s s' h => by
    obtain ⟨c, rfl⟩ := Proj.exists_sphRot hP h
    exact (A.rieszPt_sphRot hA c s).symm
  exact ⟨Q, hQ⟩

/-- The descended Riesz projection. -/
def rieszBase (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) : C(X, Matrix ι ι ℂ) :=
  Classical.choose (exists_rieszBase hP A hA)

theorem rieszBase_spec (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) (s : P.sphereBundle) :
    A.rieszBase hP hA s.1.1 = rieszPt (A.penA s) (A.penB s) :=
  Classical.choose_spec (exists_rieszBase hP A hA) s

/-- The descended Riesz projection as an idempotent family. -/
def rieszFam (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) : IdemFamily X ι :=
  ⟨A.rieszBase hP hA, fun x => by
    obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
    rw [rieszBase_spec]
    exact rieszPt_mul_self (A.det_pencil_ne_zero' hA s)⟩

theorem rieszFam_apply (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) (x : X) :
    A.rieszFam hP hA x = A.rieszBase hP hA x := rfl

open Classical in
/-- **The Riesz invariant** `ν(W) ∈ K(X)` of a linear clutching function (zero for clutching
functions that are not linear). -/
def nuLin (hP : P.IsLine) (A : SMap P ι κ) : K X :=
  if hA : A.IsLin then (A.rieszFam hP hA).toK else 0

/-- `ν` is the class of any idempotent family that agrees with the Riesz projections. -/
theorem nuLin_eq (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) (e : IdemFamily X ι)
    (he : ∀ s, e s.1.1 = rieszPt (A.penA s) (A.penB s)) : A.nuLin hP = e.toK := by
  simp only [nuLin, hA, ↓reduceDIte]
  congr 1
  refine IdemFamily.ext fun x => ?_
  obtain ⟨s, rfl⟩ := Proj.exists_sphere_mk hP x
  change A.rieszBase hP hA s.1.1 = e s.1.1
  rw [rieszBase_spec, he]

theorem nuLin_of_not (hP : P.IsLine) (A : SMap P ι κ) (hA : ¬ A.IsLin) : A.nuLin hP = 0 := by
  simp only [nuLin, hA, ↓reduceDIte]

omit [CompactSpace X] [T2Space X] in
theorem wPlus_congr {A B : SMap P ι κ} (h : ∀ s, A.W s = B.W s) (s : P.sphereBundle) :
    A.wPlus s = B.wPlus s := by
  change (2 : ℂ)⁻¹ • (A.W s + A.W (P.sphRot (-1) s)) = (2 : ℂ)⁻¹ • (B.W s + B.W (P.sphRot (-1) s))
  rw [h, h]

omit [CompactSpace X] [T2Space X] in
theorem wMinus_congr {A B : SMap P ι κ} (h : ∀ s, A.W s = B.W s) (s : P.sphereBundle) :
    A.wMinus s = B.wMinus s := by
  change (2 : ℂ)⁻¹ • (A.W s - A.W (P.sphRot (-1) s)) = (2 : ℂ)⁻¹ • (B.W s - B.W (P.sphRot (-1) s))
  rw [h, h]

omit [CompactSpace X] [T2Space X] in
theorem isLin_congr {A B : SMap P ι κ} (h : ∀ s, A.W s = B.W s) (hA : A.IsLin) : B.IsLin :=
  fun c s => by rw [← h, hA, wPlus_congr h, wMinus_congr h]

/-- `ν` depends only on the clutching function. -/
theorem nuLin_congr (hP : P.IsLine) {A B : SMap P ι κ} (h : ∀ s, A.W s = B.W s) :
    A.nuLin hP = B.nuLin hP := by
  by_cases hA : A.IsLin
  · have hB := isLin_congr h hA
    rw [nuLin_eq hP B hB (A.rieszFam hP hA) fun s => ?_]
    · simp only [nuLin, hA, ↓reduceDIte]
    · rw [rieszFam_apply, rieszBase_spec, penA_apply, penA_apply, penB_apply,
        penB_apply, h, wPlus_congr h, wMinus_congr h]
  · have hB : ¬ B.IsLin := fun hB => hA (isLin_congr (fun s => (h s).symm) hB)
    rw [nuLin_of_not hP A hA, nuLin_of_not hP B hB]

omit [CompactSpace X] [T2Space X] in
theorem isLin_pull {Y : Type} [TopologicalSpace Y] (A : SMap P ι κ) (hA : A.IsLin)
    (f : C(Y, X)) : (A.pull f).IsLin :=
  fun c r => hA c (P.sphereMap f r)

/-- **Naturality** of `ν` under pullback. -/
theorem nuLin_pull {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) (f : C(Y, X)) :
    (A.pull f).nuLin (hP.comp f) = TopComb.KTheory.pull f (A.nuLin hP) := by
  rw [nuLin_eq (hP.comp f) (A.pull f) (A.isLin_pull hA f) ((A.rieszFam hP hA).comp f) fun r => ?_,
    IdemFamily.toK_comp]
  · simp only [nuLin, hA, ↓reduceDIte]
  · rw [IdemFamily.comp_apply]
    exact A.rieszBase_spec hP hA (P.sphereMap f r)

end SMap

/-- The inclusion `x ↦ (t, x)` of `X` into `[0, 1] × X`. -/
def unitIncl (X : Type) [TopologicalSpace X] (t : unitInterval) : C(X, unitInterval × X) :=
  ⟨fun x => (t, x), by fun_prop⟩

theorem unitIncl_homotopic (X : Type) [TopologicalSpace X] :
    (unitIncl X 0).Homotopic (unitIncl X 1) :=
  ⟨{ toFun := fun p => (p.1, p.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

namespace SMap

variable {P : Proj X N} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable [CompactSpace X] [T2Space X]

/-- **Homotopy invariance** of `ν`: linear injective clutching data over `[0, 1] × X` (for the
pulled-back bundle) has the same invariant at both ends. -/
theorem nuLin_eq_of_homotopy (hP : P.IsLine)
    (H : SMap (P.comp (ContinuousMap.snd : C(unitInterval × X, X))) ι κ) (hH : H.IsLin)
    (A B : SMap P ι κ) (hA : ∀ s, (H.pull (unitIncl X 0)).W s = A.W s)
    (hB : ∀ s, (H.pull (unitIncl X 1)).W s = B.W s) : A.nuLin hP = B.nuLin hP := by
  have hPH : (P.comp (ContinuousMap.snd : C(unitInterval × X, X))).IsLine := hP.comp _
  have e0 := H.nuLin_pull hPH hH (unitIncl X 0)
  have e1 := H.nuLin_pull hPH hH (unitIncl X 1)
  rw [pull_eq_of_homotopic (unitIncl_homotopic X)] at e0
  rw [← nuLin_congr hP hA, ← nuLin_congr hP hB]
  exact e0.trans e1.symm

/-! ### Computations -/

section Block

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ'] [DecidableEq ι']

omit [CompactSpace X] [T2Space X] in
theorem isUnit_fromBlocks {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {a : Matrix α α ℂ} {d : Matrix β β ℂ} (ha : IsUnit a) (hd : IsUnit d) :
    IsUnit (fromBlocks a 0 0 d) := by
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det a).1 ha).mul ((isUnit_iff_isUnit_det d).1 hd)

/-- The block sum of injective clutching data. -/
def blockSum (A : SMap P ι κ) (B : SMap P ι' κ') : SMap P (ι ⊕ ι') (κ ⊕ κ') where
  q := ⟨fun x => fromBlocks (A.q x) 0 0 (B.q x), Continuous.matrix_fromBlocks A.q.continuous
    continuous_const continuous_const B.q.continuous⟩
  W := ⟨fun s => fromBlocks (A.W s) 0 0 (B.W s), Continuous.matrix_fromBlocks A.W.continuous
    continuous_const continuous_const B.W.continuous⟩
  q_mul_self x := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, A.q_mul_self, B.q_mul_self]; simp
  q_conjTranspose x := by
    change (fromBlocks _ _ _ _)ᴴ = fromBlocks _ _ _ _
    rw [fromBlocks_conjTranspose, A.q_conjTranspose, B.q_conjTranspose]; simp
  q_mul_W s := by
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = fromBlocks _ _ _ _
    rw [fromBlocks_multiply, A.q_mul_W, B.q_mul_W]; simp
  isUnit s := by
    change IsUnit ((fromBlocks _ _ _ _)ᴴ * fromBlocks _ _ _ _)
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simpa using isUnit_fromBlocks (A.isUnit s) (B.isUnit s)
  trace_q x := by
    change (fromBlocks _ _ _ _).trace = _
    rw [trace_fromBlocks_zero, A.trace_q, B.trace_q, Fintype.card_sum, Nat.cast_add]

omit [CompactSpace X] [T2Space X] in
theorem blockSum_W (A : SMap P ι κ) (B : SMap P ι' κ') (s : P.sphereBundle) :
    (A.blockSum B).W s = fromBlocks (A.W s) 0 0 (B.W s) := rfl

/-- `ν` is additive on block sums. -/
theorem nuLin_blockSum (hP : P.IsLine) (A : SMap P ι κ) (B : SMap P ι' κ') (hA : A.IsLin)
    (hB : B.IsLin) : (A.blockSum B).nuLin hP = A.nuLin hP + B.nuLin hP := by
  obtain ⟨hAB, hp, hm⟩ := (A.blockSum B).isLin_of (fun s => fromBlocks (A.wPlus s) 0 0 (B.wPlus s))
    (fun s => fromBlocks (A.wMinus s) 0 0 (B.wMinus s)) fun c s => by
      rw [blockSum_W, hA, hB, fromBlocks_smul, fromBlocks_add]; simp
  rw [nuLin_eq hP _ hAB ((A.rieszFam hP hA).blockDiag (B.rieszFam hP hB)) fun s => ?_,
    IdemFamily.toK_blockDiag]
  · simp only [nuLin, hA, hB, ↓reduceDIte]
  · rw [IdemFamily.blockDiag_apply, rieszFam_apply, rieszFam_apply, rieszBase_spec,
      rieszBase_spec, (A.blockSum B).penA_apply, (A.blockSum B).penB_apply, hp, hm,
      blockSum_W, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact (rieszPt_fromBlocks (A.det_pencil_ne_zero' hA s) (B.det_pencil_ne_zero' hB s)).symm

end Block

/-- `ν` vanishes on clutching functions that are constant on the fibres. -/
theorem nuLin_eq_zero_of_const (hP : P.IsLine) (A : SMap P ι κ) (C : C(X, Matrix κ ι ℂ))
    (hC : ∀ s, A.W s = C s.1.1) : A.nuLin hP = 0 := by
  obtain ⟨hA, hp, hm⟩ := A.isLin_of (fun s => C s.1.1) (fun _ => 0) fun c s => by
    rw [hC, smul_zero, add_zero]; rfl
  rw [nuLin_eq hP A hA (IdemFamily.zero X ι) fun s => ?_, IdemFamily.toK_zero]
  rw [IdemFamily.zero_apply, penA_apply, hm, Matrix.mul_zero, rieszPt_zero_left]

/-- `ν` is unchanged by a fibrewise constant isomorphism on the left. -/
theorem nuLin_mul_left (hP : P.IsLine) {κ' : Type} [Fintype κ'] (A : SMap P ι κ)
    (B : SMap P ι κ') (C : C(X, Matrix κ' κ ℂ)) (hA : A.IsLin)
    (hB : ∀ s, B.W s = C s.1.1 * A.W s) : B.nuLin hP = A.nuLin hP := by
  obtain ⟨hBl, hp, hm⟩ := B.isLin_of (fun s => C s.1.1 * A.wPlus s)
    (fun s => C s.1.1 * A.wMinus s) fun c s => by
      rw [hB, hA, Matrix.mul_add, Matrix.mul_smul]; rfl
  rw [nuLin_eq hP B hBl (A.rieszFam hP hA) fun s => ?_]
  · simp only [nuLin, hA, ↓reduceDIte]
  set M := A.q s.1.1 * ((C s.1.1)ᴴ * C s.1.1 * A.W s) with hM
  have hqM : A.q s.1.1 * M = M := by rw [hM, ← Matrix.mul_assoc, A.q_mul_self]
  have hMy : ∀ y : Matrix κ ι ℂ, A.q s.1.1 * y = y →
      Mᴴ * y = (B.W s)ᴴ * (C s.1.1 * y) := fun y hy => by
    rw [hM, conjTranspose_mul, A.q_conjTranspose, Matrix.mul_assoc, hy, hB]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hWq : (A.W s)ᴴ * A.q s.1.1 = (A.W s)ᴴ := by
    conv_lhs => rw [← A.q_conjTranspose s.1.1]
    rw [← conjTranspose_mul, A.q_mul_W]
  have hWM : (A.W s)ᴴ * M = (B.W s)ᴴ * B.W s := by
    rw [hM, ← Matrix.mul_assoc, hWq, hB]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hMu : IsUnit (Mᴴ * M) := by
    rw [isUnit_gram_iff]
    intro w hw
    have hBu := (B.isUnit s)
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hBu
    refine Matrix.eq_zero_of_mulVec_eq_zero hBu ?_
    rw [← hWM, ← mulVec_mulVec, hw, mulVec_zero]
  rw [rieszFam_apply, rieszBase_spec, ← A.rieszPt_pen_eq hA s hqM hMu,
    hMy _ (A.q_mul_wMinus s), hMy _ (A.q_mul_wPlus s), penA_apply, penB_apply, hp, hm]

/-- The trivial clutching data `(1, 1)`. -/
def one (P : Proj X N) (μ : Type) [Fintype μ] [DecidableEq μ] : SMap P μ μ where
  q := 1
  W := 1
  q_mul_self _ := Matrix.mul_one 1
  q_conjTranspose _ := conjTranspose_one
  q_mul_W _ := Matrix.mul_one 1
  isUnit _ := by
    change IsUnit ((1 : Matrix μ μ ℂ)ᴴ * 1)
    simp
  trace_q _ := by
    change (1 : Matrix μ μ ℂ).trace = _
    rw [trace_one]

theorem nuLin_addOne (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) (μ : Type) [Fintype μ]
    [DecidableEq μ] : (A.addOne μ).nuLin hP = A.nuLin hP := by
  have h1 : (SMap.one P μ).IsLin :=
    ((SMap.one P μ).isLin_of (fun _ => 1) (fun _ => 0) fun _ _ => by simp; rfl).1
  rw [nuLin_congr hP (A := A.addOne μ) (B := A.blockSum (SMap.one P μ)) fun _ => rfl,
    nuLin_blockSum hP _ _ hA h1,
    nuLin_eq_zero_of_const hP (SMap.one P μ) 1 fun _ => rfl, add_zero]

/-- `ν((v ⊗ R) ⊕ (1 - R)) = [R]`. -/
theorem nuLin_thetaSIso (hP : P.IsLine) (R : C(X, Matrix ι ι ℂ)) (hR : ∀ x, R x * R x = R x)
    (hRsa : ∀ x, (R x)ᴴ = R x) :
    (ofSIso hP (thetaSIso hP R hR hRsa) fun _ => rfl).nuLin hP =
      (Proj.ofReindex (Fintype.equivFin ι) R R.continuous hR hRsa).toK := by
  set A := ofSIso hP (thetaSIso hP R hR hRsa) fun _ => rfl
  have hW : ∀ s, A.W s = fromRows (vcol ι (Proj.sphVec s) * R s.1.1) (1 - R s.1.1) :=
    fun _ => rfl
  obtain ⟨hA, hp, hm⟩ := A.isLin_of (fun s => fromRows 0 (1 - R s.1.1))
    (fun s => fromRows (vcol ι (Proj.sphVec s) * R s.1.1) 0) fun c s => by
      rw [hW, Proj.sphVec_sphRot, vcol_smul, Proj.sphRot_fst]
      ext (i | i) j <;> simp
  rw [nuLin_eq hP A hA ⟨R, hR⟩ fun s => ?_]
  · exact IdemFamily.toK_eq_of_selfAdjoint _ hRsa _ (Proj.mvnEquiv_ofReindex _ _ _ _ _)
  · change R s.1.1 = _
    rw [penA_apply, penB_apply, hp, hm, hW, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, fromCols_mul_fromRows]
    simp only [Matrix.mul_zero, add_zero, zero_add]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (vcol ι _)ᴴ,
      vcol_conjTranspose_mul (Proj.sphVec_dotProduct s), Matrix.one_mul, hRsa, hR,
      conjTranspose_sub, conjTranspose_one, hRsa, one_sub_mul_one_sub_of_idem (hR _),
      rieszPt_idem (hR _)]

section ThetaExt

variable [DecidableEq κ]

omit [CompactSpace X] [T2Space X] in
theorem vcol_mul_q_conj_mul (hP : P.IsLine) (A : SMap P ι κ) (s : P.sphereBundle) :
    (vcol κ (Proj.sphVec s) * A.q s.1.1)ᴴ * (vcol κ (Proj.sphVec s) * A.q s.1.1) = A.q s.1.1 :=
  (projThomSIso hP A.q A.q_mul_self A.q_conjTranspose).U_left s

omit [CompactSpace X] [T2Space X] in
theorem one_sub_q_mul_W (A : SMap P ι κ) (s : P.sphereBundle) :
    (1 - A.q s.1.1) * A.W s = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, A.q_mul_W, sub_self]

omit [CompactSpace X] [T2Space X] in
theorem W_conj_mul_one_sub_q (A : SMap P ι κ) (s : P.sphereBundle) :
    (A.W s)ᴴ * (1 - A.q s.1.1) = 0 := by
  rw [← conjTranspose_conjTranspose (1 - A.q s.1.1), ← conjTranspose_mul, conjTranspose_sub,
    conjTranspose_one, A.q_conjTranspose, one_sub_q_mul_W, conjTranspose_zero]

omit [CompactSpace X] [T2Space X] in
theorem one_sub_q_conjTranspose (A : SMap P ι κ) (x : X) : (1 - A.q x)ᴴ = 1 - A.q x := by
  rw [conjTranspose_sub, conjTranspose_one, A.q_conjTranspose]

omit [CompactSpace X] [T2Space X] in
theorem one_sub_q_mul_wPlus (A : SMap P ι κ) (s : P.sphereBundle) :
    (1 - A.q s.1.1) * A.wPlus s = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, A.q_mul_wPlus, sub_self]

omit [CompactSpace X] [T2Space X] in
theorem one_sub_q_mul_wMinus (A : SMap P ι κ) (s : P.sphereBundle) :
    (1 - A.q s.1.1) * A.wMinus s = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, A.q_mul_wMinus, sub_self]

/-- The clutching function `(0 ⊕ -W) + ((v ⊗ q) ⊕ (1 - q))` on `ℂ^ι ⊕ ℂ^κ`, with target
`(V ⊗ q) ⊕ 1`. -/
def thetaExt (hP : P.IsLine) (A : SMap P ι κ) : SMap P (ι ⊕ κ) ((Fin N × κ) ⊕ κ) where
  q := ((A.vmul hP).addOne κ).q
  W := ⟨fun s => fromCols (fromRows 0 (-A.W s))
      (fromRows (vcol κ (Proj.sphVec s) * A.q s.1.1) (1 - A.q s.1.1)),
    continuous_fromCols (continuous_fromRows
      (continuous_const (y := (0 : Matrix (Fin N × κ) ι ℂ))) A.W.continuous.neg)
      (continuous_fromRows ((continuous_vcol Proj.continuous_sphVec).matrix_mul
        (A.q.continuous.comp P.sphereProj.continuous))
        ((continuous_const (y := (1 : Matrix κ κ ℂ))).sub
          (A.q.continuous.comp P.sphereProj.continuous)))⟩
  q_mul_self := ((A.vmul hP).addOne κ).q_mul_self
  q_conjTranspose := ((A.vmul hP).addOne κ).q_conjTranspose
  q_mul_W s := by
    have h := (projThomSIso hP A.q A.q_mul_self A.q_conjTranspose).q_mul_U s
    change fromBlocks (P s.1.1 ⊗ₖ A.q s.1.1) 0 0 1 * fromCols _ _ = fromCols _ _
    change (P s.1.1 ⊗ₖ A.q s.1.1) * (vcol κ (Proj.sphVec s) * A.q s.1.1) =
      vcol κ (Proj.sphVec s) * A.q s.1.1 at h
    rw [mul_fromCols, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows, h]
    simp
  isUnit s := by
    change IsUnit ((fromCols _ _)ᴴ * fromCols _ _)
    rw [fromCols_fromRows_conj_mul, vcol_mul_q_conj_mul hP, W_conj_mul_one_sub_q,
      conjTranspose_sub, conjTranspose_one, A.q_conjTranspose, one_sub_q_mul_W,
      one_sub_mul_one_sub_of_idem (A.q_mul_self _), add_sub_cancel]
    simpa using isUnit_fromBlocks (A.isUnit s) (isUnit_one (M := Matrix κ κ ℂ))
  trace_q := ((A.vmul hP).addOne κ).trace_q

omit [CompactSpace X] [T2Space X] in
theorem thetaExt_W (hP : P.IsLine) (A : SMap P ι κ) (s : P.sphereBundle) :
    (A.thetaExt hP).W s = fromCols (fromRows 0 (-A.W s))
      (fromRows (vcol κ (Proj.sphVec s) * A.q s.1.1) (1 - A.q s.1.1)) := rfl

/-- `ν((0 ⊕ -W) + ((v ⊗ q) ⊕ (1 - q))) = ν(W) + [q]`. -/
theorem nuLin_thetaExt (hP : P.IsLine) (A : SMap P ι κ) (hA : A.IsLin) :
    (A.thetaExt hP).nuLin hP = A.nuLin hP + (⟨A.q, A.q_mul_self⟩ : IdemFamily X κ).toK := by
  obtain ⟨hT, hp, hm⟩ := (A.thetaExt hP).isLin_of
    (fun s => fromCols (fromRows 0 (-A.wPlus s)) (fromRows 0 (1 - A.q s.1.1)))
    (fun s => fromCols (fromRows 0 (-A.wMinus s))
      (fromRows (vcol κ (Proj.sphVec s) * A.q s.1.1) 0)) fun c s => by
      rw [thetaExt_W, hA, Proj.sphVec_sphRot, vcol_smul, Proj.sphRot_fst]
      ext (i | i) (j | j) <;> simp [Matrix.smul_mul]; ring
  rw [nuLin_eq hP _ hT ((A.rieszFam hP hA).blockDiag ⟨A.q, A.q_mul_self⟩) fun s => ?_,
    IdemFamily.toK_blockDiag]
  · simp only [nuLin, hA, ↓reduceDIte]
  · rw [IdemFamily.blockDiag_apply, rieszFam_apply, rieszBase_spec,
      (A.thetaExt hP).penA_apply, (A.thetaExt hP).penB_apply, hp, hm, thetaExt_W,
      fromCols_fromRows_conj_mul, fromCols_fromRows_conj_mul, one_sub_q_conjTranspose]
    simp only [Matrix.mul_zero, neg_zero, add_zero, zero_add, one_sub_q_mul_wMinus,
      one_sub_q_mul_wPlus, W_conj_mul_one_sub_q, vcol_mul_q_conj_mul hP,
      one_sub_mul_one_sub_of_idem (A.q_mul_self _)]
    change fromBlocks (rieszPt (A.penA s) (A.penB s)) 0 0 (A.q s.1.1) = _
    rw [← A.penA_apply, ← A.penB_apply, rieszPt_fromBlocks (A.det_pencil_ne_zero' hA s)
      (fun z hz => det_pencil_idem_ne_zero (A.q_mul_self _) (by rintro rfl; simp at hz)),
      rieszPt_idem (A.q_mul_self _)]

end ThetaExt

end SMap

end TopComb.KTheory
