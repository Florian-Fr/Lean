module

public import TopComb.KTheory.IsolatedFixedPoints.MatrixFamilies

/-!
# Sums of families of idempotent matrices with disjoint supports

* The class of a constant family of idempotents is the class of a representation, and the character
  of this representation is a trace (`TopComb.IdemRep.exists_toK_const`).
* Let `e`, `f` and `h` be families of idempotents and let `f₀` be a constant family. If `X` is
  covered by two parts, separated by a function `θ`, with `h = e`, `f = f₀` on the first and
  `h = f`, `e = f₀` on the second, then `[h] + [f₀] = [e] + [f]`
  (`TopComb.IdemRep.toK_add_const`). This is used to compute the class of a family which differs
  from a constant one on a disjoint union of disks.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Topology Matrix
open scoped MonoidalCategory Kronecker Classical

namespace TopComb.IdemRep

open BurnsideRing BurnsideRing.ContinuousBundle

universe u v w

variable {G : Type u} [Group G] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {D : G →* Matrix ι ι ℂ} {D' : G →* Matrix κ κ ℂ}
  {X : Type v} [TopologicalSpace X] [MulAction G X]

/-! ### Constant families -/

variable (X) in
/-- A constant family of idempotents. -/
def const (P : Matrix ι ι ℂ) (hP : P * P = P) (hD : ∀ g, D g * P = P * D g) : IdemRep D X where
  toFun _ := P
  continuous_toFun := continuous_const
  mul_self _ := hP
  equivariant g _ := hD g

/-- **The class of a constant family** `P` is the class of a representation of `G`, on the image of
`P`, with the character `g ↦ tr (D(g) P)`. -/
theorem exists_toK_const (P : Matrix ι ι ℂ) (hP : P * P = P) (hD : ∀ g, D g * P = P * D g) :
    ∃ r : repRing ℂ G, (∀ g, repRingCharacter ℂ G r g = (D g * P).trace) ∧
      (const X P hP hD).toK = productBundleK G X r := by
  let b := matrixRepBasis D
  have hb (g : G) : homMatrix b b (actionHom (matrixRep D) g) = D g :=
    DFunLike.congr_fun (basisRep_matrixRep D) g
  let q : matrixRep D ⟶ matrixRep D := ⟨ofMatrix b b P, fun g ↦ homMatrix_injective b b (by
    refine (homMatrix_comp b b b _ _).trans (Eq.trans ?_ (homMatrix_comp b b b _ _).symm)
    refine (congrArg₂ (· * ·) (homMatrix_ofMatrix b b P) (hb g)).trans ?_
    exact (hD g).symm.trans (congrArg₂ (· * ·) (hb g) (homMatrix_ofMatrix b b P)).symm)⟩
  have hq : homMatrix b b q.hom = P := homMatrix_ofMatrix b b P
  have hqq : q ≫ q = q := Action.Hom.ext (homMatrix_injective b b (by
    refine (homMatrix_comp b b b _ _).trans ?_
    rw [hq, hP]))
  obtain ⟨Q, i, p, h1, h2⟩ := IsIdempotentComplete.idempotents_split (matrixRep D) q hqq
  let c := Module.finBasis ℂ Q.V
  have h3 : homMatrix b c p.hom * homMatrix c b i.hom = 1 := by
    rw [← homMatrix_comp c b c, ← homMatrix_id c]
    exact congrArg (homMatrix c c) (congrArg Action.Hom.hom h1)
  have h4 : homMatrix c b i.hom * homMatrix b c p.hom = P := by
    rw [← homMatrix_comp b c b, ← hq]
    exact congrArg (homMatrix b b) (congrArg Action.Hom.hom h2)
  have h5 (g : G) : basisRep Q c g * homMatrix b c p.hom = homMatrix b c p.hom * D g := by
    rw [basisRep_apply, ← hb, ← homMatrix_comp b c c, ← homMatrix_comp b b c]
    exact congrArg _ (p.comm g).symm
  have h6 (g : G) : D g * homMatrix c b i.hom = homMatrix c b i.hom * basisRep Q c g := by
    rw [basisRep_apply, ← hb, ← homMatrix_comp c b b, ← homMatrix_comp c c b]
    exact congrArg _ (i.comm g).symm
  refine ⟨SplitK0.of Q, fun g ↦ ?_, ?_⟩
  · rw [repRingCharacter_of]
    have h7 : Q.character g = (basisRep Q c g).trace := LinearMap.trace_eq_matrix_trace ℂ c _
    rw [h7, ← h4, ← Matrix.mul_assoc, h6, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, h3, Matrix.mul_one]
  · rw [productBundleK_of]
    exact toK_eq_of (E := (trivial G X).obj Q) c ⟨fun _ ↦ homMatrix b c p.hom,
      fun _ ↦ homMatrix c b i.hom, continuous_const, continuous_const, fun g _ ↦ h5 g,
      fun g _ ↦ h6 g, fun _ ↦ h4, fun x ↦ h3.trans (bundleIdem_trivial Q c x).symm⟩

/-! ### The first summand of a double -/

/-- The projection of `ℂ²` on the first or on the second coordinate. -/
def corner (a : Fin 2) : IdemRep (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) X :=
  const X (Matrix.single a a 1) (by rw [Matrix.single_mul_single_same, mul_one])
    fun _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm

theorem corner_apply (a : Fin 2) (x : X) : corner (G := G) a x = Matrix.single a a 1 := rfl

theorem toK_corner (a : Fin 2) : (corner (G := G) (X := X) a).toK = 1 := by
  rw [← toK_one_unit]
  refine toK_eq_of_equiv ⟨fun _ ↦ Matrix.single 0 a 1, fun _ ↦ Matrix.single a 0 1,
    continuous_const, continuous_const, fun _ _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm,
    fun _ _ ↦ (Matrix.one_mul _).trans (Matrix.mul_one _).symm, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [Matrix.single_mul_single_same, mul_one, corner_apply]
  · rw [Matrix.single_mul_single_same, mul_one]
    ext i j
    fin_cases i; fin_cases j
    rfl

/-- The class of the family `e` on the first or on the second summand of a double. -/
theorem toK_kron_corner (e : IdemRep D X) (a : Fin 2) :
    (e.kron (corner (G := G) a)).toK = e.toK := by rw [toK_kron, toK_corner, mul_one]

/-! ### Families with disjoint supports -/

theorem single_zero_eq : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem single_one_eq : (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem corner_mul_corner (a b : Fin 2) (h : a ≠ b) :
    (Matrix.single a a 1 * Matrix.single b b 1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 :=
  Matrix.single_mul_single_of_ne 1 a a b h 1

/-- The rotation matrix `(c, -s; s, c)`. -/
def rot (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), -s; s, c]

/-- The block sum of two families, on the double of the ambient space. -/
def blockSum (e f : IdemRep D X) : IdemRep (kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ)) X where
  toFun x := e x ⊗ₖ Matrix.single 0 0 1 + f x ⊗ₖ Matrix.single 1 1 1
  continuous_toFun := (continuous_kronecker e.continuous_toFun continuous_const).add
    (continuous_kronecker f.continuous_toFun continuous_const)
  mul_self x := by
    have h := corner_mul_corner
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, e.mul_self, f.mul_self,
      Matrix.single_mul_single_same, Matrix.single_mul_single_same, h 0 1 (by decide),
      h 1 0 (by decide), kronecker_zero, kronecker_zero, add_zero, zero_add, mul_one]
  equivariant g x := by
    change (D g ⊗ₖ 1) * _ = _ * (D g ⊗ₖ 1)
    rw [Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, e.equivariant, f.equivariant, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]

/-- The class of a block sum. -/
theorem toK_blockSum (e f : IdemRep D X) : (blockSum e f).toK = e.toK + f.toK := by
  have h := corner_mul_corner
  rw [← toK_kron_corner e 0, ← toK_kron_corner f 1]
  refine toK_eq_add (fun x ↦ rfl) (fun x ↦ ?_) fun x ↦ ?_
  · rw [kron_apply, kron_apply, ← mul_kronecker_mul, corner_apply, corner_apply, h 0 1 (by decide),
      kronecker_zero]
  · rw [kron_apply, kron_apply, ← mul_kronecker_mul, corner_apply, corner_apply, h 1 0 (by decide),
      kronecker_zero]

/-- **Families which differ from a constant family on disjoint sets.** Let `θ : X → ℝ` be continuous
and invariant. Suppose that at each point one of the following holds: `h = e` and `f = f₀` and
`θ = 0`, or `h = f` and `e = f₀` and `θ = π / 2`, or `h = e = f = f₀`.
Then `[h] + [f₀] = [e] + [f]`. -/
theorem toK_add_const {e f h f₀ : IdemRep D X} {θ : X → ℝ} (hθ : Continuous θ)
    (hG : ∀ (g : G) x, θ (g • x) = θ x)
    (H : ∀ x, (h x = e x ∧ f x = f₀ x ∧ θ x = 0) ∨ (h x = f x ∧ e x = f₀ x ∧ θ x = Real.pi / 2) ∨
      (h x = f₀ x ∧ e x = f₀ x ∧ f x = f₀ x)) :
    h.toK + f₀.toK = e.toK + f.toK := by
  rw [← toK_blockSum, ← toK_blockSum]
  let R (x : X) : Matrix (Fin 2) (Fin 2) ℂ := rot (Real.cos (θ x)) (Real.sin (θ x))
  have hR : Continuous R := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [R, rot] <;> simp <;> fun_prop
  have hRT (x : X) : (R x)ᵀ * R x = 1 := by
    have h1 := Complex.cos_sq_add_sin_sq (θ x)
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [R, rot, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp <;> first | linear_combination h1 | ring
  have hRT' (x : X) : R x * (R x)ᵀ = 1 := mul_eq_one_comm.1 (hRT x)
  have hmid (x : X) : (1 ⊗ₖ (R x)ᵀ) * (1 ⊗ₖ R x) = (1 : Matrix (ι × Fin 2) (ι × Fin 2) ℂ) := by
    rw [← mul_kronecker_mul, hRT, Matrix.one_mul, one_kronecker_one]
  have hconj (x : X) (M : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix ι ι ℂ) :
      (1 ⊗ₖ R x) * (A ⊗ₖ M) * (1 ⊗ₖ (R x)ᵀ) = A ⊗ₖ (R x * M * (R x)ᵀ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hs : IdemRep.Equivalent (blockSum e f) (blockSum h f₀) := by
    refine ⟨fun x ↦ (1 ⊗ₖ R x) * (blockSum e f).toFun x,
      fun x ↦ (blockSum e f).toFun x * (1 ⊗ₖ (R x)ᵀ),
      (continuous_kronecker continuous_const hR).matrix_mul (blockSum e f).continuous_toFun,
      (blockSum e f).continuous_toFun.matrix_mul
        (continuous_kronecker continuous_const hR.matrix_transpose),
      fun g x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 : R (g • x) = R x := by simp only [R, hG]
      have h2 := (blockSum e f).equivariant g x
      have h3 : kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g * (1 ⊗ₖ R x) =
          (1 ⊗ₖ R x) * kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
        change (D g ⊗ₖ 1) * _ = _ * (D g ⊗ₖ 1)
        rw [← mul_kronecker_mul, ← mul_kronecker_mul]
        simp only [Matrix.one_mul, Matrix.mul_one]
      change _ * ((1 ⊗ₖ R x) * _) = (1 ⊗ₖ R (g • x)) * _ * _
      rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, h2, h1, Matrix.mul_assoc]
    · have h1 : R (g • x) = R x := by simp only [R, hG]
      have h2 := (blockSum e f).equivariant g x
      have h3 : kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g * (1 ⊗ₖ (R x)ᵀ) =
          (1 ⊗ₖ (R x)ᵀ) * kronRep D (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) g := by
        change (D g ⊗ₖ 1) * _ = _ * (D g ⊗ₖ 1)
        rw [← mul_kronecker_mul, ← mul_kronecker_mul]
        simp only [Matrix.one_mul, Matrix.mul_one]
      change _ * (_ * (1 ⊗ₖ (R x)ᵀ)) = _ * (1 ⊗ₖ (R (g • x))ᵀ) * _
      rw [← Matrix.mul_assoc, h2, h1, Matrix.mul_assoc, h3, Matrix.mul_assoc]
    · change _ * (1 ⊗ₖ (R x)ᵀ) * ((1 ⊗ₖ R x) * _) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 ⊗ₖ (R x)ᵀ), hmid, Matrix.one_mul,
        (blockSum e f).mul_self]
    · change (1 ⊗ₖ R x) * _ * (_ * (1 ⊗ₖ (R x)ᵀ)) = _
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (1 ⊗ₖ (R x)ᵀ), (blockSum e f).mul_self,
        ← Matrix.mul_assoc]
      change (1 ⊗ₖ R x) * (e.toFun x ⊗ₖ Matrix.single 0 0 1 + f.toFun x ⊗ₖ Matrix.single 1 1 1) *
        (1 ⊗ₖ (R x)ᵀ) = h.toFun x ⊗ₖ Matrix.single 0 0 1 + f₀.toFun x ⊗ₖ Matrix.single 1 1 1
      rw [Matrix.mul_add, Matrix.add_mul, hconj, hconj]
      rcases H x with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have h4 : R x = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [R, rot, h3]
        rw [h1, h2, h4, transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_one]
      · have h4 : R x = !![0, -1; 1, 0] := by
          simp only [R, h3, Real.cos_pi_div_two, Real.sin_pi_div_two, rot, Complex.ofReal_zero,
            Complex.ofReal_one]
        have h5 : R x * Matrix.single 0 0 1 * (R x)ᵀ = Matrix.single 1 1 1 := by
          rw [h4, single_zero_eq, single_one_eq]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        have h6 : R x * Matrix.single 1 1 1 * (R x)ᵀ = Matrix.single 0 0 1 := by
          rw [h4, single_zero_eq, single_one_eq]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        rw [h1, h2, h5, h6, add_comm]
      · have h4 : (Matrix.single 0 0 1 + Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
          rw [single_zero_eq, single_one_eq]
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        rw [h1, h2, h3, ← kronecker_add, ← kronecker_add, ← Matrix.add_mul, ← Matrix.mul_add, h4,
          Matrix.mul_one, hRT']
  exact (toK_eq_of_equiv hs).symm

/-- **Several families which differ from a constant family on disjoint sets.** Let `θᵢ : X → ℝ` be
continuous and invariant with `θᵢ = π / 2` where `eᵢ ≠ f₀` and `θᵢ = 0` where `e_j ≠ f₀` for some
`j ≠ i`. If `h - f₀ = ∑ᵢ (eᵢ - f₀)`, then `[h] - [f₀] = ∑ᵢ ([eᵢ] - [f₀])`. -/
theorem toK_sub_const_eq_sum {F : Type*} [DecidableEq F] {f₀ : IdemRep D X} {e : F → IdemRep D X}
    {θ : F → X → ℝ} (hθ : ∀ i, Continuous (θ i)) (hG : ∀ i (g : G) x, θ i (g • x) = θ i x)
    (H1 : ∀ i x, e i x ≠ f₀ x → θ i x = Real.pi / 2)
    (H2 : ∀ i j x, i ≠ j → e j x ≠ f₀ x → θ i x = 0) (s : Finset F) :
    ∀ h : IdemRep D X, (∀ x, h x = f₀ x + ∑ i ∈ s, (e i x - f₀ x)) →
      h.toK - f₀.toK = ∑ i ∈ s, ((e i).toK - f₀.toK) := by
  have H3 (i j x) (hij : i ≠ j) (hj : e j x ≠ f₀ x) : e i x = f₀ x := by
    by_contra hi
    have h1 := (H1 i x hi).symm.trans (H2 i j x hij hj)
    linarith [Real.pi_pos]
  induction s using Finset.induction_on with
  | empty =>
    intro h hh
    rw [Finset.sum_empty, sub_eq_zero]
    exact congrArg toK (ext fun x ↦ (hh x).trans (by rw [Finset.sum_empty, add_zero]))
  | insert i s hi ih =>
    intro h hh
    have h4 (x) : (∀ j ∈ s, e j x = f₀ x) ∧ f₀ x + ∑ i ∈ s, (e i x - f₀ x) = f₀ x ∨
        ∃ j ∈ s, e j x ≠ f₀ x ∧ f₀ x + ∑ i ∈ s, (e i x - f₀ x) = e j x := by
      by_cases h5 : ∀ j ∈ s, e j x = f₀ x
      · exact Or.inl ⟨h5, by
          rw [Finset.sum_eq_zero fun j hj ↦ sub_eq_zero.2 (h5 j hj), add_zero]⟩
      · push Not at h5
        obtain ⟨j, hj, hj'⟩ := h5
        exact Or.inr ⟨j, hj, hj', by
          rw [Finset.sum_eq_single_of_mem j hj fun k _ hk ↦ sub_eq_zero.2 (H3 k j x hk hj'),
            add_sub_cancel]⟩
    let h' : IdemRep D X :=
      { toFun := fun x ↦ f₀ x + ∑ i ∈ s, (e i x - f₀ x)
        continuous_toFun := f₀.continuous_toFun.add
          (continuous_finsetSum _ fun j _ ↦ (e j).continuous_toFun.sub f₀.continuous_toFun)
        mul_self := fun x ↦ by
          rcases h4 x with ⟨-, h5⟩ | ⟨j, -, -, h5⟩
          · rw [h5, f₀.mul_self]
          · rw [h5, (e j).mul_self]
        equivariant := fun g x ↦ by
          rw [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul, f₀.equivariant]
          refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [Matrix.mul_sub, Matrix.sub_mul, f₀.equivariant, (e j).equivariant] }
    have h5 : h.toK + f₀.toK = h'.toK + (e i).toK := by
      refine toK_add_const (hθ i) (hG i) fun x ↦ ?_
      have h6 : h x = h' x + (e i x - f₀ x) := by
        rw [hh, Finset.sum_insert hi, add_comm (e i x - f₀ x), ← add_assoc]
      by_cases h7 : e i x = f₀ x
      · rw [h7, sub_self, add_zero] at h6
        rcases h4 x with ⟨-, h8⟩ | ⟨j, hj, hj', h8⟩
        · exact Or.inr (Or.inr ⟨h6.trans h8, h8, h7⟩)
        · exact Or.inl ⟨h6, h7, H2 i j x (fun h ↦ hi (h ▸ hj)) hj'⟩
      · have h8 : h' x = f₀ x := by
          rcases h4 x with ⟨-, h8⟩ | ⟨j, hj, hj', h8⟩
          · exact h8
          · exact absurd (H3 i j x (fun h ↦ hi (h ▸ hj)) hj') h7
        exact Or.inr (Or.inl ⟨by rw [h6, h8, add_sub_cancel], h8, H1 i x h7⟩)
    rw [Finset.sum_insert hi, ← ih h' fun _ ↦ rfl, eq_sub_of_add_eq h5]
    abel

/-- Families with the same values, for representations with the same values, have the same
class. -/
theorem toK_congr {D' : G →* Matrix ι ι ℂ} {e : IdemRep D X} {f : IdemRep D' X}
    (hD : ∀ g, D g = D' g) (h : ∀ x, e x = f x) : e.toK = f.toK := by
  obtain rfl : D = D' := MonoidHom.ext hD
  rw [ext h]

/-- The complementary family `1 - e`. -/
def compl (e : IdemRep D X) : IdemRep D X where
  toFun x := 1 - e x
  continuous_toFun := continuous_const.sub e.continuous_toFun
  mul_self x := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, e.mul_self, sub_self,
      sub_zero]
  equivariant g x := by
    rw [Matrix.mul_sub, Matrix.sub_mul, e.equivariant, Matrix.mul_one, Matrix.one_mul]

theorem compl_apply (e : IdemRep D X) (x : X) : e.compl x = 1 - e x := rfl

theorem toK_one_eq_add (e : IdemRep D X) : (one D X).toK = e.toK + e.compl.toK := by
  refine toK_eq_add (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_
  · rw [compl_apply, add_sub_cancel]
    rfl
  · rw [compl_apply, Matrix.mul_sub, e.mul_self, Matrix.mul_one, sub_self]
  · rw [compl_apply, Matrix.sub_mul, e.mul_self, Matrix.one_mul, sub_self]

/-- The class of the trivial bundle with fibre `ℂ²`. -/
theorem toK_one_two : (one (1 : G →* Matrix (Fin 2) (Fin 2) ℂ) X).toK = 1 + 1 := by
  refine (toK_eq_add (e := corner 0) (f := corner 1) (fun x ↦ ?_) (fun x ↦ ?_) fun x ↦ ?_).trans
    (congrArg₂ (· + ·) (toK_corner 0) (toK_corner 1))
  · rw [corner_apply, corner_apply, single_zero_eq, single_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [one]
  · exact corner_mul_corner 0 1 (by decide)
  · exact corner_mul_corner 1 0 (by decide)

/-- The sum of two orthogonal families of idempotents. -/
def orthSum (e f : IdemRep D X) (h : ∀ x, e x * f x = 0) (h' : ∀ x, f x * e x = 0) :
    IdemRep D X where
  toFun x := e x + f x
  continuous_toFun := e.continuous_toFun.add f.continuous_toFun
  mul_self x := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, h, h', e.mul_self, f.mul_self, add_zero,
      zero_add]
  equivariant g x := by rw [Matrix.mul_add, Matrix.add_mul, e.equivariant, f.equivariant]

theorem toK_orthSum (e f : IdemRep D X) (h : ∀ x, e x * f x = 0) (h' : ∀ x, f x * e x = 0) :
    (orthSum e f h h').toK = e.toK + f.toK := toK_eq_add (fun _ ↦ rfl) h h'

/-- The image of a family of idempotents under an equivariant isometric inclusion `S`. -/
def incl (e : IdemRep D X) (S : Matrix κ ι ℂ) (hS : Sᵀ * S = 1) (h : ∀ g, D' g * S = S * D g)
    (h' : ∀ g, D g * Sᵀ = Sᵀ * D' g) : IdemRep D' X where
  toFun x := S * e x * Sᵀ
  continuous_toFun := (continuous_const.matrix_mul e.continuous_toFun).matrix_mul continuous_const
  mul_self x := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sᵀ, hS, Matrix.one_mul, ← Matrix.mul_assoc (e.toFun x), e.mul_self]
  equivariant g x := by
    simp only [← Matrix.mul_assoc]
    rw [h, Matrix.mul_assoc S, e.equivariant]
    simp only [Matrix.mul_assoc]
    rw [h']

theorem toK_incl (e : IdemRep D X) (S : Matrix κ ι ℂ) (hS : Sᵀ * S = 1)
    (h : ∀ g, D' g * S = S * D g) (h' : ∀ g, D g * Sᵀ = Sᵀ * D' g) :
    (e.incl S hS h h').toK = e.toK := by
  refine (toK_eq_of_equiv ⟨fun x ↦ S * e x, fun x ↦ e x * Sᵀ,
    continuous_const.matrix_mul e.continuous_toFun, e.continuous_toFun.matrix_mul continuous_const,
    fun g x ↦ ?_, fun g x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩).symm
  · rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, e.equivariant, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, e.equivariant, Matrix.mul_assoc, h', Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, hS, Matrix.one_mul, e.mul_self]
  · change _ = S * e x * Sᵀ
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (e.toFun x), e.mul_self, Matrix.mul_assoc]

end TopComb.IdemRep
