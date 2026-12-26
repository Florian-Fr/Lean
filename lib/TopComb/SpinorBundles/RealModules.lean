module

public import TopComb.SpinorBundles.CliffordModules
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The real graded Clifford modules of `ℝ^{8q}`

For every `q` there is a graded irreducible Clifford module of `ℝ^{8q}` in the real matrices of size
`16^q` (`TopComb.exists_real_cliffordRep`).

* For `q = 1` the matrices are signed permutation matrices of the group `(ℤ/2)⁴`, written as the
  numbers from 0 to 15 with the bitwise sum: `TopComb.SignedPerm.mat (x, z)` maps the basis vector
  `e_a` to `± e_{a + x}` with the sign `(-1)^{z · a}`. Eight of these matrices generate all of them
  up to signs, and only the scalars commute with all signed permutations.
* `TopComb.CliffordRep.prod`: the module `M ⊗ M'` of `E ⊕ E'` with the multiplication
  `γ(v) ⊗ 1 + Γ ⊗ γ'(w)` and the grading `Γ ⊗ Γ'`.

Compare M. F. Atiyah, R. Bott, A. Shapiro, *Clifford modules*, Topology 3 (1964), Supplement 1.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Kronecker

namespace TopComb

open ZMod2

namespace CliffordRep

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
  [InnerProductSpace ℝ E']

/-! ### Constructions -/

/-- The transport of a Clifford module along an isometry. -/
def congrLeft {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] (M : CliffordRep E A)
    (e : E' ≃ₗᵢ[ℝ] E) : CliffordRep E' A where
  gam := M.gam ∘ₗ e.toLinearEquiv.toLinearMap
  gr := M.gr
  star_gam v := M.star_gam _
  gam_mul_self v := (M.gam_mul_self (e v)).trans (by rw [e.norm_map])
  star_gr := M.star_gr
  gr_mul_gr := M.gr_mul_gr
  gr_mul_gam v := M.gr_mul_gam _
  scalar B h := M.scalar B fun v ↦ by
    obtain ⟨w, rfl⟩ := e.surjective v
    exact h w

/-- **Clifford modules from anticommuting elements** `G_1, …, G_n` with the squares `1`. -/
def ofElements {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] {n : ℕ}
    (G : Fin n → A) (Γ : A) (hG : ∀ i, star (G i) = G i)
    (hGG : ∀ i j, G i * G j + G j * G i = if i = j then (2 : ℝ) • (1 : A) else 0) (hΓ : star Γ = Γ)
    (hΓΓ : Γ * Γ = 1) (hΓG : ∀ i, Γ * G i = -(G i * Γ))
    (hs : ∀ B : A, (∀ i, B * G i = G i * B) → ∃ a : ℝ, B = a • (1 : A)) :
    CliffordRep (EuclideanSpace ℝ (Fin n)) A where
  gam :=
    { toFun := fun v ↦ ∑ i, v i • G i
      map_add' := fun v w ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_smul _ _ _
      map_smul' := fun a v ↦ by
        rw [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _ }
  gr := Γ
  star_gam v := by
    change star (∑ i, v i • G i) = ∑ i, v i • G i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [star_smul, hG, star_trivial]
  gam_mul_self v := by
    change (∑ i, v i • G i) * (∑ i, v i • G i) = _
    have h1 : (∑ i, v i • G i) * (∑ i, v i • G i) = ∑ i, ∑ j, (v i * v j) • (G i * G j) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_mul_smul_comm _ _ _ _
    have h2 : (∑ i, v i • G i) * (∑ i, v i • G i) + (∑ i, v i • G i) * (∑ i, v i • G i) =
        (2 * ‖v‖ ^ 2) • (1 : A) := by
      refine (congrArg₂ (· + ·) (h1.trans Finset.sum_comm) h1).trans ?_
      rw [← Finset.sum_add_distrib]
      have h3 (i) : (∑ j, (v j * v i) • (G j * G i)) + ∑ j, (v i * v j) • (G i * G j) =
          (2 * v i ^ 2) • (1 : A) := by
        rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
        · rw [← smul_add, hGG, ite_eq_left rfl, smul_smul]
          ring_nf
        · intro j _ hj
          rw [mul_comm (v j), ← smul_add, hGG, ite_eq_right hj, smul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i) h
      simp only [h3]
      rw [← Finset.sum_smul, ← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
    rw [← two_smul ℝ, mul_smul] at h2
    exact smul_right_injective A (two_ne_zero (α := ℝ)) h2
  star_gr := hΓ
  gr_mul_gr := hΓΓ
  gr_mul_gam v := by
    change Γ * (∑ i, v i • G i) = -((∑ i, v i • G i) * Γ)
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, hΓG, smul_mul_assoc, smul_neg]
  scalar B h := hs B fun i ↦ by
    have h1 := h (EuclideanSpace.single i 1)
    change B * (∑ j, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j • G j) =
      (∑ j, (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin n)) j • G j) * B at h1
    simpa [PiLp.single_apply] using h1

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- A matrix that commutes with all `C ⊗ 1`, for a family `C` that commutes only with scalars, is of
the form `1 ⊗ B`. -/
theorem exists_eq_one_kronecker {ι : Type*} {C : ι → Matrix κ κ ℝ}
    (hC : ∀ B : Matrix κ κ ℝ, (∀ v, B * C v = C v * B) → ∃ a : ℝ, B = a • (1 : Matrix κ κ ℝ))
    {B : Matrix (κ × κ') (κ × κ') ℝ} (h : ∀ v, B * (C v ⊗ₖ (1 : Matrix κ' κ' ℝ)) =
      (C v ⊗ₖ (1 : Matrix κ' κ' ℝ)) * B) : ∃ D : Matrix κ' κ' ℝ, B = (1 : Matrix κ κ ℝ) ⊗ₖ D := by
  have h1 (j j') : ∃ a : ℝ, (Matrix.of fun i i' ↦ B (i, j) (i', j')) = a • (1 : Matrix κ κ ℝ) := by
    refine hC _ fun v ↦ Matrix.ext fun i i' ↦ ?_
    have h2 := congrFun (congrFun (h v) (i, j)) (i', j')
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
    simpa [Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply] using h2
  choose D hD using h1
  refine ⟨.of D, Matrix.ext fun p q ↦ ?_⟩
  have h2 := congrFun (congrFun (hD p.2 q.2) p.1) q.1
  rw [of_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] at h2
  exact h2

/-- **The product of two Clifford modules**: `γ(v) ⊗ 1 + Γ ⊗ γ'(w)` on `M ⊗ M'`. -/
def prod [Nonempty κ] (M : CliffordRep E (Matrix κ κ ℝ)) (M' : CliffordRep E' (Matrix κ' κ' ℝ)) :
    CliffordRep (WithLp 2 (E × E')) (Matrix (κ × κ') (κ × κ') ℝ) where
  gam :=
    { toFun := fun v ↦ M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd
      map_add' := fun v w ↦ by
        rw [WithLp.add_fst, WithLp.add_snd, map_add, map_add, add_kronecker, kronecker_add]
        abel
      map_smul' := fun a v ↦ by
        rw [WithLp.smul_fst, WithLp.smul_snd, map_smul, map_smul, smul_kronecker, kronecker_smul,
          smul_add, RingHom.id_apply] }
  gr := M.gr ⊗ₖ M'.gr
  star_gam v := by
    have h1 := M.star_gam v.fst
    have h2 := M'.star_gam v.snd
    have h3 := M.star_gr
    rw [star_eq_conjTranspose] at h1 h2 h3
    change star (M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd) = _
    rw [star_add, star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_kronecker, conjTranspose_one, h1, h2, h3]
    rfl
  gam_mul_self v := by
    change (M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd) *
      (M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd) = _
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, M.gam_mul_self, M'.gam_mul_self, M.gr_mul_gr,
      M.gr_mul_gam, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, smul_kronecker,
      kronecker_smul, one_kronecker_one, WithLp.prod_norm_sq_eq_of_L2, add_smul]
    rw [show (-(M.gam v.fst * M.gr)) ⊗ₖ M'.gam v.snd = -((M.gam v.fst * M.gr) ⊗ₖ M'.gam v.snd) by
      rw [← neg_one_smul ℝ, smul_kronecker, neg_one_smul]]
    abel
  star_gr := by
    have h2 := M'.star_gr
    have h3 := M.star_gr
    rw [star_eq_conjTranspose] at h2 h3 ⊢
    rw [conjTranspose_kronecker, h2, h3]
  gr_mul_gr := by rw [← mul_kronecker_mul, M.gr_mul_gr, M'.gr_mul_gr, one_kronecker_one]
  gr_mul_gam v := by
    change M.gr ⊗ₖ M'.gr * (M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd) =
      -((M.gam v.fst ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam v.snd) * M.gr ⊗ₖ M'.gr)
    rw [Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, M.gr_mul_gam, M'.gr_mul_gam, Matrix.one_mul,
      Matrix.mul_one, neg_add, ← neg_one_smul ℝ (M.gam v.fst * M.gr),
      ← neg_one_smul ℝ (M'.gam v.snd * M'.gr), smul_kronecker, kronecker_smul, neg_one_smul,
      neg_one_smul]
  scalar B h := by
    obtain ⟨D, rfl⟩ := exists_eq_one_kronecker (κ' := κ') M.scalar (B := B) fun v ↦ by
      have h1 := h (WithLp.toLp 2 (v, 0))
      change B * (M.gam v ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam 0) =
        (M.gam v ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam 0) * B at h1
      rwa [map_zero, kronecker_zero, add_zero] at h1
    obtain ⟨a, rfl⟩ := M'.scalar D fun w ↦ by
      have h1 := h (WithLp.toLp 2 (0, w))
      change (1 : Matrix κ κ ℝ) ⊗ₖ D * (M.gam 0 ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam w) =
        (M.gam 0 ⊗ₖ (1 : Matrix κ' κ' ℝ) + M.gr ⊗ₖ M'.gam w) * (1 : Matrix κ κ ℝ) ⊗ₖ D at h1
      rw [map_zero, zero_kronecker, zero_add, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one] at h1
      have h2 := congrArg (fun C ↦ M.gr ⊗ₖ (1 : Matrix κ' κ' ℝ) * C) h1
      simp only [← mul_kronecker_mul, M.gr_mul_gr, Matrix.one_mul] at h2
      obtain ⟨i⟩ := ‹Nonempty κ›
      refine Matrix.ext fun j j' ↦ ?_
      have h3 := congrFun (congrFun h2 (i, j)) (i, j')
      rwa [kronecker_apply, kronecker_apply, Matrix.one_apply_eq, one_mul, one_mul] at h3
    exact ⟨a, by rw [kronecker_smul, one_kronecker_one]⟩

end CliffordRep

/-! ### Signed permutations -/

namespace SignedPerm

/-- The scalar product of `(ℤ/2)⁴`, for the binary digits of numbers below 16. -/
def dot (z a : Fin 16) : ZMod 2 :=
  ∑ k : Fin 4, if (z.val.testBit k && a.val.testBit k) = true then 1 else 0

theorem xor_assoc : ∀ a b c : Fin 16, a ^^^ b ^^^ c = a ^^^ (b ^^^ c) := by decide +kernel

theorem xor_comm : ∀ a b : Fin 16, a ^^^ b = b ^^^ a := by decide +kernel

theorem xor_self : ∀ a : Fin 16, a ^^^ a = 0 := by decide +kernel

theorem xor_zero : ∀ a : Fin 16, a ^^^ 0 = a := by decide +kernel

theorem dot_comm : ∀ a b : Fin 16, dot a b = dot b a := by decide +kernel

theorem dot_xor : ∀ z a b : Fin 16, dot z (a ^^^ b) = dot z a + dot z b := by decide +kernel

theorem xor_dot (z z' a : Fin 16) : dot (z ^^^ z') a = dot z a + dot z' a := by
  rw [dot_comm, dot_xor, dot_comm a, dot_comm a]

theorem dot_zero (z : Fin 16) : dot z 0 = 0 := by revert z; decide +kernel

/-- The signed permutation matrix that maps the basis vector `e_a` to `(-1)^{z · a} e_{a + x}`. -/
def mat (w : Fin 16 × Fin 16) : Matrix (Fin 16) (Fin 16) ℝ :=
  .of fun b a ↦ if b = a ^^^ w.1 then sgn (dot w.2 a) else 0

/-- The sum of two indices. -/
def add (w w' : Fin 16 × Fin 16) : Fin 16 × Fin 16 := (w.1 ^^^ w'.1, w.2 ^^^ w'.2)

theorem mat_mul (w w' : Fin 16 × Fin 16) :
    mat w * mat w' = sgn (dot w.2 w'.1) • mat (add w w') := by
  ext b a
  rw [Matrix.mul_apply, Finset.sum_eq_single (a ^^^ w'.1)]
  · have h1 : mat (add w w') b a =
        if b = a ^^^ (w.1 ^^^ w'.1) then sgn (dot (w.2 ^^^ w'.2) a) else 0 := rfl
    rw [Matrix.smul_apply, h1]
    simp only [mat, of_apply, smul_eq_mul, ite_eq_left]
    rw [xor_assoc, xor_comm w'.1 w.1, dot_xor, xor_dot, sgn_add, sgn_add, ite_mul, zero_mul]
    by_cases h : b = a ^^^ (w.1 ^^^ w'.1)
    · rw [ite_eq_left h, ite_eq_left h]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · intro c _ hc
    simp only [mat, of_apply]
    rw [ite_eq_right hc, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem mat_zero : mat (0, 0) = 1 := by
  ext b a
  simp only [mat, of_apply]
  rw [xor_zero, dot_comm, dot_zero, sgn_zero, Matrix.one_apply]

theorem add_self (w : Fin 16 × Fin 16) : add w w = (0, 0) := by rw [add, xor_self, xor_self]

theorem add_comm (w w' : Fin 16 × Fin 16) : add w w' = add w' w := by
  rw [add, add, xor_comm w.1, xor_comm w.2]

theorem star_mat {w : Fin 16 × Fin 16} (h : dot w.2 w.1 = 0) : star (mat w) = mat w := by
  ext b a
  rw [star_eq_conjTranspose, conjTranspose_apply, star_trivial]
  simp only [mat, of_apply]
  by_cases h1 : b = a ^^^ w.1
  · have h2 : a = b ^^^ w.1 := by rw [h1, xor_assoc, xor_self, xor_zero]
    rw [ite_eq_left h1, ite_eq_left h2, h1, dot_xor, h, _root_.add_zero]
  · have h2 : a ≠ b ^^^ w.1 := fun h2 ↦ h1 (by rw [h2, xor_assoc, xor_self, xor_zero])
    rw [ite_eq_right h1, ite_eq_right h2]

theorem mat_mul_self {w : Fin 16 × Fin 16} (h : dot w.2 w.1 = 0) : mat w * mat w = 1 := by
  rw [mat_mul, h, sgn_zero, one_smul, add_self, mat_zero]

theorem mat_anticomm {w w' : Fin 16 × Fin 16} (h : dot w.2 w'.1 + dot w'.2 w.1 = 1) :
    mat w * mat w' = -(mat w' * mat w) := by
  have h1 : dot w.2 w'.1 = 1 + dot w'.2 w.1 := by
    rw [← h, _root_.add_assoc, CharTwo.add_self_eq_zero, _root_.add_zero]
  rw [mat_mul, mat_mul, add_comm w' w, h1, sgn_add, sgn_one, neg_one_mul, neg_smul]

/-- The indices of the eight generators. -/
def gen : Fin 8 → Fin 16 × Fin 16 :=
  ![(0, 1), (1, 0), (3, 3), (5, 7), (7, 13), (9, 15), (11, 9), (13, 11)]

theorem dot_gen : ∀ i, dot (gen i).2 (gen i).1 = 0 := by decide +kernel

theorem dot_gen_add : ∀ i j, i ≠ j → dot (gen i).2 (gen j).1 + dot (gen j).2 (gen i).1 = 1 := by
  decide +kernel

/-- The matrices that commute with the generators commute with their products. -/
theorem comm_foldr {B : Matrix (Fin 16) (Fin 16) ℝ} (h : ∀ i, B * mat (gen i) = mat (gen i) * B) :
    ∀ l : List (Fin 8), B * mat (l.foldr (fun i w ↦ add (gen i) w) (0, 0)) =
      mat (l.foldr (fun i w ↦ add (gen i) w) (0, 0)) * B
  | [] => by rw [List.foldr_nil, mat_zero, Matrix.mul_one, Matrix.one_mul]
  | i :: l => by
    have h1 := mat_mul (gen i) (l.foldr (fun i w ↦ add (gen i) w) (0, 0))
    have h2 : mat (add (gen i) (l.foldr (fun i w ↦ add (gen i) w) (0, 0))) =
        sgn (dot (gen i).2 (l.foldr (fun i w ↦ add (gen i) w) (0, 0)).1) •
          (mat (gen i) * mat (l.foldr (fun i w ↦ add (gen i) w) (0, 0))) := by
      rw [h1, smul_smul, sgn_mul_self, one_smul]
    rw [List.foldr_cons, h2, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h,
      Matrix.mul_assoc, comm_foldr h l, Matrix.mul_assoc]

/-- The products of the generators that are diagonal, one for each binary digit. -/
def diagList : Fin 4 → List (Fin 8) :=
  ![[0], [0, 1, 3, 5, 7], [0, 1, 2, 5, 6], [0, 1, 2, 3, 4]]

/-- The products of the generators that are permutations without signs, one for each binary
digit. -/
def permList : Fin 4 → List (Fin 8) := ![[1], [2, 3, 5, 7], [0, 1, 2, 6, 7], [4, 5, 6, 7]]

/-- The number `2ᵏ`. -/
def pow : Fin 4 → Fin 16 := ![1, 2, 4, 8]

theorem foldr_diagList : ∀ k, (diagList k).foldr (fun i w ↦ add (gen i) w) (0, 0) = (0, pow k) := by
  decide +kernel

theorem foldr_permList : ∀ k, (permList k).foldr (fun i w ↦ add (gen i) w) (0, 0) = (pow k, 0) := by
  decide +kernel

theorem exists_dot_ne : ∀ a b : Fin 16, a ≠ b → ∃ k, dot (pow k) a ≠ dot (pow k) b := by
  decide +kernel

theorem and_pow : ∀ (a : Fin 16) (k : Fin 4), a &&& pow k = 0 ∨ a &&& pow k = pow k := by
  decide +kernel

theorem eq_xor_and : ∀ a : Fin 16, a = (a &&& pow 0) ^^^ (a &&& pow 1) ^^^ (a &&& pow 2) ^^^
    (a &&& pow 3) := by decide +kernel

/-- **Only the scalars commute with the generators.** -/
theorem exists_eq_smul_one {B : Matrix (Fin 16) (Fin 16) ℝ}
    (h : ∀ i, B * mat (gen i) = mat (gen i) * B) :
    ∃ a : ℝ, B = a • (1 : Matrix (Fin 16) (Fin 16) ℝ) := by
  have happ (x z b a : Fin 16) (hB : B * mat (x, z) = mat (x, z) * B) :
      B (b ^^^ x) (a ^^^ x) * sgn (dot z a) = sgn (dot z b) * B b a := by
    have h1 := congrFun (congrFun hB (b ^^^ x)) a
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (a ^^^ x),
      Finset.sum_eq_single b] at h1
    · simpa only [mat, of_apply, ite_eq_left] using h1
    · intro c _ hc
      simp only [mat, of_apply]
      rw [ite_eq_right, zero_mul]
      intro h2
      apply hc
      have h3 := congrArg (· ^^^ x) h2
      simpa only [xor_assoc, xor_self, xor_zero] using h3.symm
    · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro c _ hc
      simp only [mat, of_apply]
      rw [ite_eq_right hc, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hoff (b a : Fin 16) (hab : b ≠ a) : B b a = 0 := by
    obtain ⟨k, hk⟩ := exists_dot_ne b a hab
    have h1 := comm_foldr h (diagList k)
    rw [foldr_diagList] at h1
    have h2 := happ 0 (pow k) b a h1
    rw [xor_zero, xor_zero] at h2
    generalize dot (pow k) b = s at *
    generalize dot (pow k) a = t at *
    rcases eq_zero_or_eq_one s with rfl | rfl <;> rcases eq_zero_or_eq_one t with rfl | rfl
    · exact absurd rfl hk
    · rw [sgn_one, sgn_zero] at h2; linarith
    · rw [sgn_one, sgn_zero] at h2; linarith
    · exact absurd rfl hk
  have hdiag (k : Fin 4) (a : Fin 16) : B (a ^^^ pow k) (a ^^^ pow k) = B a a := by
    have h1 := comm_foldr h (permList k)
    rw [foldr_permList] at h1
    have h2 := happ (pow k) 0 a a h1
    rwa [dot_comm, dot_zero, sgn_zero, mul_one, one_mul] at h2
  have hdiag' (k : Fin 4) (a b : Fin 16) :
      B (b ^^^ (a &&& pow k)) (b ^^^ (a &&& pow k)) = B b b := by
    rcases and_pow a k with h1 | h1
    · rw [h1, xor_zero]
    · rw [h1, hdiag]
  have hconst (a : Fin 16) : B a a = B 0 0 := by
    rw [eq_xor_and a, hdiag', hdiag', hdiag']
    have h1 := hdiag' 0 a 0
    rwa [xor_comm, xor_zero] at h1
  refine ⟨B 0 0, Matrix.ext fun b a ↦ ?_⟩
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : b = a
  · rw [ite_eq_left hab, hab, mul_one, hconst]
  · rw [ite_eq_right hab, mul_zero, hoff b a hab]

/-- **The Clifford module of `ℝ⁸`** in the real matrices of size 16. -/
def octonionic : CliffordRep (EuclideanSpace ℝ (Fin 8)) (Matrix (Fin 16) (Fin 16) ℝ) :=
  .ofElements (fun i ↦ mat (gen i)) (mat (15, 5)) (fun i ↦ star_mat (dot_gen i))
    (fun i j ↦ by
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, mat_mul_self (dot_gen i), two_smul]
      · rw [ite_eq_right h, mat_anticomm (dot_gen_add i j h), neg_add_cancel])
    (star_mat (by decide +kernel)) (mat_mul_self (by decide +kernel))
    (fun i ↦ mat_anticomm (by revert i; decide +kernel))
    fun _ h ↦ exists_eq_smul_one h

end SignedPerm

/-- The Clifford module of the space `0`. -/
def zeroRep : CliffordRep (EuclideanSpace ℝ (Fin 0)) (Matrix Unit Unit ℝ) :=
  .ofElements Fin.elim0 1 (fun i ↦ i.elim0) (fun i ↦ i.elim0) (star_one _) (one_mul 1)
    (fun i ↦ i.elim0) fun B _ ↦ ⟨B () (), Matrix.ext fun i j ↦ by
      rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]⟩

/-- **Real Clifford modules of `ℝ^{8q}`.** For every `q` there is a graded irreducible Clifford
module of `ℝ^{8q}` in the real matrices of size `16^q`. -/
theorem exists_real_cliffordRep (q : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (_ : Nonempty κ), Fintype.card κ = 16 ^ q ∧
      Nonempty (CliffordRep (EuclideanSpace ℝ (Fin (8 * q))) (Matrix κ κ ℝ)) := by
  induction q with
  | zero => exact ⟨Unit, inferInstance, inferInstance, inferInstance, rfl, ⟨zeroRep⟩⟩
  | succ q ih =>
    obtain ⟨κ, _, _, _, hκ, ⟨M⟩⟩ := ih
    refine ⟨Fin 16 × κ, inferInstance, inferInstance, inferInstance, ?_, ⟨?_⟩⟩
    · rw [Fintype.card_prod, hκ, Fintype.card_fin, pow_succ, mul_comm]
    · have h : finrank ℝ (WithLp 2 (EuclideanSpace ℝ (Fin 8) × EuclideanSpace ℝ (Fin (8 * q)))) =
          8 * (q + 1) := by
        rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
          finrank_euclideanSpace_fin]
        ring
      exact (SignedPerm.octonionic.prod M).congrLeft
        ((stdOrthonormalBasis ℝ _).reindex (finCongr h)).repr.symm

end TopComb
