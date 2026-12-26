module

public import TopComb.CliffordClasses.CreationOperators
public import TopComb.CliffordClasses.Symbols

/-!
# Splitting off a complex line

Let `L` be a complex line bundle in the complex vector bundle `E`, let `E'` be the orthogonal
complement of `L` in `E`, and let `H` be a Clifford bundle for the real bundle that underlies `E`.
The operators `a(l)`, `l ∈ L`, have a common kernel `H₁ ⊆ H`, a Clifford bundle for `E'`, and
`(h, 1) ↦ h`, `(h, l) ↦ a^*(l) h` is an isomorphism `H₁ ⊗̂ Λ(L) ≅ H`.

* `CliffordBundle.vacuum`: the projection onto the common kernel of the operators `a(l)`;
* `CliffordBundle.splitOff`: **the Clifford bundle** `H₁`;
* `CliffordBundle.splitIso`: **the isomorphism** `H₁ ⊗̂ Λ(L) ≅ H`;
* `CliffordBundle.trace_splitOff`: the rank of `H` is twice the rank of `H₁`.
-/

@[expose] public section

noncomputable section

open Matrix Module
open scoped ComplexOrder Kronecker

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb

/-! ### Rows of matrices -/

section BlockRow

variable {ι μ : Type} [Fintype ι] [Fintype μ]

/-- The matrix `ℂ^ι ⊗ ℂ^μ → ℂ^ι`, `h ⊗ e_s ↦ F_s h`. -/
def blockRow (F : μ → Matrix ι ι ℂ) : Matrix ι (ι × μ) ℂ := .of fun i p ↦ F p.2 i p.1

omit [Fintype μ] in
theorem mul_blockRow (A : Matrix ι ι ℂ) (F : μ → Matrix ι ι ℂ) :
    A * blockRow F = blockRow fun t ↦ A * F t := rfl

theorem blockRow_mul_kronecker (F : μ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (D : Matrix μ μ ℂ) :
    blockRow F * (A ⊗ₖ D) = blockRow fun t ↦ ∑ s, D s t • (F s * A) := by
  ext i ⟨j, t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  change _ = (∑ s, D s t • (F s * A)) i j
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change F s i k * (A k j * D s t) = D s t * (F s i k * A k j)
  ring

omit [Fintype μ] in
theorem conjTranspose_blockRow_mul {F : μ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {D : Matrix μ μ ℂ}
    (h : ∀ s t, (F s)ᴴ * F t = D s t • A) : (blockRow F)ᴴ * blockRow F = A ⊗ₖ D := by
  ext ⟨i, s⟩ ⟨j, t⟩
  refine (congrFun (congrFun (h s t) i) j).trans ?_
  exact mul_comm _ _

theorem blockRow_mul_conjTranspose (F : μ → Matrix ι ι ℂ) :
    blockRow F * (blockRow F)ᴴ = ∑ s, F s * (F s)ᴴ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.sum_apply]
  rfl

omit [Fintype ι] [Fintype μ] in
theorem blockRow_add (F G : μ → Matrix ι ι ℂ) :
    blockRow F + blockRow G = blockRow fun t ↦ F t + G t := rfl

omit [Fintype ι] in
theorem sum_unit_sum (f : Unit ⊕ μ → Matrix ι ι ℂ) :
    ∑ s, f s = f (.inl ()) + ∑ k, f (.inr k) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique]

end BlockRow

namespace CliffordBundle

variable {B V ι κ : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] [Fintype κ] (b : OrthonormalBasis κ ℂ V) {E L : ComplexProjectionBundle B V}
  (H : CliffordBundle ℂ E.realify ι)

theorem pr_mul_cre (x : B) (v : V) : H.pr x * H.cre x v = H.cre x v := by
  rw [cre_apply, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, H.pr_mul_cl, H.pr_mul_cl]

theorem cre_mul_pr (x : B) (v : V) : H.cre x v * H.pr x = H.cre x v := by
  rw [cre_apply, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, H.cl_mul_pr, H.cl_mul_pr]

theorem gr_mul_cre (x : B) (v : V) : H.gr x * H.cre x v = -(H.cre x v * H.gr x) := by
  rw [cre_apply, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_smul, H.gr_mul_cl, H.gr_mul_cl]
  module

/-- The number operator `∑ a^*(L e_k) a(L e_k)` of the line bundle `L`. -/
def number (L : ComplexProjectionBundle B V) (x : B) : Matrix ι ι ℂ :=
  ∑ k, H.cre x (L.pr x (b k)) * (H.cre x (L.pr x (b k)))ᴴ

/-- **The projection onto the common kernel** of the operators `a(l)`, `l ∈ L`. -/
def vacuum (L : ComplexProjectionBundle B V) (x : B) : Matrix ι ι ℂ := H.pr x - H.number b L x

/-- The operators of a unit vector `e` that spans the fibre of `L`. -/
theorem exists_operators (hL : L.HasRank 1) (h₀ : ∀ x, L.fiber x ≤ E.fiber x) (x : B) :
    ∃ e : V, L.pr x e = e ∧ (∀ v, L.pr x v = inner ℂ e v • e) ∧ H.cre x e * H.cre x e = 0 ∧
      H.number b L x = H.cre x e * (H.cre x e)ᴴ ∧ H.vacuum b L x = (H.cre x e)ᴴ * H.cre x e := by
  obtain ⟨e, he, h⟩ := hL.exists_unit x
  have h₁ : L.pr x e = e := by rw [h, inner_self_eq_norm_sq_to_K, he]; simp
  have h₂ : E.pr x e = e := E.mem_fiber.1 (h₀ x (L.mem_fiber.2 h₁))
  have h₃ : H.number b L x = H.cre x e * (H.cre x e)ᴴ := by
    have h₄ (k) : H.cre x (L.pr x (b k)) * (H.cre x (L.pr x (b k)))ᴴ =
        (inner ℂ e (b k) * inner ℂ (b k) e) • (H.cre x e * (H.cre x e)ᴴ) := by
      rw [h, map_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      exact congrArg (· • _) (congrArg _ (inner_conj_symm _ _))
    rw [number, Finset.sum_congr rfl fun k _ ↦ h₄ k, ← Finset.sum_smul, b.sum_inner_mul_inner,
      inner_self_eq_norm_sq_to_K, he]
    simp
  refine ⟨e, h₁, h, ?_, h₃, ?_⟩
  · have h₅ := H.cre_mul_cre_add x e e
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h₅
  · have h₅ := H.ann_mul_cre_add x e e
    rw [h₂, inner_self_eq_norm_sq_to_K, he] at h₅
    rw [vacuum, h₃, sub_eq_iff_eq_add, h₅]
    simp

variable {H b}

section Relations

variable (hL : L.HasRank 1) (h₀ : ∀ x, L.fiber x ≤ E.fiber x) {x : B} {l m : V}

theorem cre_mul_cre_of_mem (hL : L.HasRank 1) (hl : L.pr x l = l) (hm : L.pr x m = m) :
    H.cre x l * H.cre x m = 0 := by
  obtain ⟨e, he, h⟩ := hL.exists_unit x
  have h₅ := H.cre_mul_cre_add x e e
  rw [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h₅
  rw [← hl, ← hm, h, h, map_smul, map_smul, Matrix.smul_mul, Matrix.mul_smul, h₅, smul_zero,
    smul_zero]

include hL h₀

theorem ann_mul_cre_of_mem (hl : L.pr x l = l) (hm : L.pr x m = m) :
    (H.cre x l)ᴴ * H.cre x m = inner ℂ l m • H.vacuum b L x := by
  obtain ⟨e, -, h, -, -, h₃⟩ := H.exists_operators b hL h₀ x
  have h₄ : inner ℂ l m = star (inner ℂ e l) * inner ℂ e m := by
    conv_lhs => rw [← hm, h, inner_smul_right, ← inner_conj_symm l e]
    exact mul_comm _ _
  rw [h₄, h₃, ← hl, ← hm, h l, h m, map_smul, map_smul, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← h l, ← h m, hl, hm]

theorem ann_mul_vacuum (hl : L.pr x l = l) : (H.cre x l)ᴴ * H.vacuum b L x = 0 := by
  obtain ⟨e, -, h, h₁, -, h₃⟩ := H.exists_operators b hL h₀ x
  rw [h₃, ← hl, h, map_smul, conjTranspose_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
    ← conjTranspose_mul, h₁, conjTranspose_zero, Matrix.zero_mul, smul_zero]

theorem vacuum_conjTranspose (x : B) : (H.vacuum b L x)ᴴ = H.vacuum b L x := by
  obtain ⟨e, -, h, h₁, -, h₃⟩ := H.exists_operators b hL h₀ x
  rw [h₃, conjTranspose_mul, conjTranspose_conjTranspose]

theorem vacuum_mul_cre (hl : L.pr x l = l) : H.vacuum b L x * H.cre x l = 0 := by
  have h := congrArg conjTranspose (ann_mul_vacuum (b := b) (H := H) hL h₀ hl)
  rwa [conjTranspose_mul, conjTranspose_conjTranspose, vacuum_conjTranspose hL h₀,
    conjTranspose_zero] at h

theorem cre_mul_vacuum (hl : L.pr x l = l) : H.cre x l * H.vacuum b L x = H.cre x l := by
  obtain ⟨e, -, h, h₁, h₂, -⟩ := H.exists_operators b hL h₀ x
  rw [vacuum, Matrix.mul_sub, H.cre_mul_pr, h₂, sub_eq_self, ← hl, h, map_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, h₁, Matrix.zero_mul, smul_zero]

omit hL h₀ in
theorem pr_mul_vacuum (x : B) : H.pr x * H.vacuum b L x = H.vacuum b L x := by
  rw [vacuum, Matrix.mul_sub, H.pr_mul_pr, number, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [← Matrix.mul_assoc, H.pr_mul_cre])

theorem vacuum_mul_vacuum (x : B) : H.vacuum b L x * H.vacuum b L x = H.vacuum b L x := by
  obtain ⟨e, h, -, -, -, h₃⟩ := H.exists_operators b hL h₀ x
  have h₁ := congrArg conjTranspose (cre_mul_vacuum (b := b) (H := H) hL h₀ h)
  rw [conjTranspose_mul, vacuum_conjTranspose hL h₀] at h₁
  nth_rw 2 [h₃]
  rw [← Matrix.mul_assoc, h₁, h₃]

omit hL h₀ in
theorem gr_mul_vacuum (x : B) : H.gr x * H.vacuum b L x = H.vacuum b L x * H.gr x := by
  have h (v : V) : H.gr x * (H.cre x v)ᴴ = -((H.cre x v)ᴴ * H.gr x) := by
    have h' := congrArg conjTranspose (H.gr_mul_cre x v)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, H.gr_conjTranspose] at h'
    rw [h', neg_neg]
  rw [vacuum, Matrix.mul_sub, Matrix.sub_mul, H.gr_mul_pr, H.pr_mul_gr, number, Finset.mul_sum,
    Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Matrix.mul_assoc, H.gr_mul_cre, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_neg,
    neg_neg, Matrix.mul_assoc]

omit hL in
/-- The multiplication by a vector orthogonal to `L` anticommutes with the operators of `L`. -/
theorem cl_mul_cre (hl : L.pr x l = l) (v : V) :
    H.cl x ((E.diff L h₀).pr x v) * H.cre x l = -(H.cre x l * H.cl x ((E.diff L h₀).pr x v)) := by
  have h₁ : inner ℂ (E.pr x ((E.diff L h₀).pr x v)) (E.pr x l) = 0 := by
    have h₂ : E.pr x l = l := E.mem_fiber.1 (h₀ x (L.mem_fiber.2 hl))
    have h₃ : (E.diff L h₀).pr x l = 0 := by
      rw [ComplexProjectionBundle.diff_pr, h₂, hl, sub_self]
    rw [h₂, E.symm, h₂, (E.diff L h₀).symm, h₃, inner_zero_right]
  rw [← H.ann_add_cre, Matrix.add_mul, Matrix.mul_add]
  have h₄ := H.ann_mul_cre_add x ((E.diff L h₀).pr x v) l
  rw [h₁, zero_smul] at h₄
  rw [eq_neg_of_add_eq_zero_left h₄, eq_neg_of_add_eq_zero_left (H.cre_mul_cre_add x _ l)]
  abel

omit hL in
theorem cl_mul_vacuum (x : B) (v : V) : H.cl x ((E.diff L h₀).pr x v) * H.vacuum b L x =
    H.vacuum b L x * H.cl x ((E.diff L h₀).pr x v) := by
  have h (k : κ) := cl_mul_cre (H := H) h₀ (L.idem x (b k)) v
  have h' (k : κ) : H.cl x ((E.diff L h₀).pr x v) * (H.cre x (L.pr x (b k)))ᴴ =
      -((H.cre x (L.pr x (b k)))ᴴ * H.cl x ((E.diff L h₀).pr x v)) := by
    have h₁ := congrArg conjTranspose (h k)
    rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_mul, H.cl_conjTranspose] at h₁
    rw [h₁, neg_neg]
  rw [vacuum, Matrix.mul_sub, Matrix.sub_mul, H.cl_mul_pr, H.pr_mul_cl, number, Finset.mul_sum,
    Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.mul_assoc, h', Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

end Relations

theorem continuous_cre : Continuous fun z : B × V ↦ H.cre z.1 z.2 := by
  have h : Continuous fun z : B × V ↦ H.cl z.1 (Complex.I • z.2) :=
    H.continuous_cl.comp (continuous_fst.prodMk (continuous_snd.const_smul Complex.I))
  exact (H.continuous_cl.sub (h.const_smul Complex.I)).const_smul (2⁻¹ : ℂ)

theorem continuous_cre_pr (L : ComplexProjectionBundle B V) (v : V) :
    Continuous fun x ↦ H.cre x (L.pr x v) :=
  H.continuous_cre.comp (continuous_id.prodMk (L.pr.continuous.clm_apply continuous_const))

theorem continuous_vacuum : Continuous (H.vacuum b L) :=
  H.continuous_pr.sub (continuous_finsetSum _ fun k _ ↦
    (H.continuous_cre_pr L (b k)).matrix_mul (H.continuous_cre_pr L (b k)).matrix_conjTranspose)

variable (H b) in
/-- The multiplication by the vectors of the complement of `L`, on the common kernel. -/
def splitCl (h₀ : ∀ x, L.fiber x ≤ E.fiber x) (x : B) : V →ₗ[ℝ] Matrix ι ι ℂ where
  toFun v := H.cl x ((E.diff L h₀).pr x v) * H.vacuum b L x
  map_add' v w := by rw [map_add, map_add, Matrix.add_mul]
  map_smul' a v := by
    rw [← Matrix.smul_mul]
    refine congrArg (· * _) ?_
    exact (congrArg _ (((E.diff L h₀).realify.pr x).map_smul a v)).trans ((H.cl x).map_smul a _)

theorem splitCl_apply (h₀ : ∀ x, L.fiber x ≤ E.fiber x) (x : B) (v : V) :
    H.splitCl b h₀ x v = H.cl x ((E.diff L h₀).pr x v) * H.vacuum b L x := rfl

variable (H b) in
/-- **The Clifford bundle `H₁`** for the orthogonal complement of a line bundle `L` in `E`, on the
common kernel of the operators `a(l)`, `l ∈ L`. -/
def splitOff (hL : L.HasRank 1) (h₀ : ∀ x, L.fiber x ≤ E.fiber x) :
    CliffordBundle ℂ (E.diff L h₀).realify ι where
  pr := H.vacuum b L
  gr x := H.gr x * H.vacuum b L x
  cl := H.splitCl b h₀
  continuous_pr := continuous_vacuum
  continuous_gr := H.continuous_gr.matrix_mul continuous_vacuum
  continuous_cl := by
    have h : Continuous fun z : B × V ↦ H.cl z.1 ((E.diff L h₀).pr z.1 z.2) :=
      H.continuous_cl.comp (continuous_fst.prodMk
        (((E.diff L h₀).pr.continuous.comp continuous_fst).clm_apply continuous_snd))
    exact h.matrix_mul (continuous_vacuum.comp continuous_fst)
  pr_conjTranspose := vacuum_conjTranspose hL h₀
  gr_conjTranspose x := by
    rw [conjTranspose_mul, vacuum_conjTranspose hL h₀, H.gr_conjTranspose, gr_mul_vacuum]
  cl_conjTranspose x v := by
    rw [splitCl_apply, conjTranspose_mul, vacuum_conjTranspose hL h₀, H.cl_conjTranspose,
      cl_mul_vacuum]
  pr_mul_pr := vacuum_mul_vacuum hL h₀
  gr_mul_gr x := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (H.gr x), ← gr_mul_vacuum, Matrix.mul_assoc,
      vacuum_mul_vacuum hL h₀, ← Matrix.mul_assoc, H.gr_mul_gr, pr_mul_vacuum]
  pr_mul_gr x := by
    rw [← Matrix.mul_assoc, ← gr_mul_vacuum, Matrix.mul_assoc, vacuum_mul_vacuum hL h₀]
  pr_mul_cl x v := by
    rw [splitCl_apply, ← Matrix.mul_assoc, ← cl_mul_vacuum, Matrix.mul_assoc,
      vacuum_mul_vacuum hL h₀]
  gr_mul_cl x v := by
    rw [splitCl_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (H.vacuum b L x), ← cl_mul_vacuum,
      Matrix.mul_assoc,
      vacuum_mul_vacuum hL h₀, Matrix.mul_assoc, ← Matrix.mul_assoc (H.vacuum b L x),
      ← gr_mul_vacuum, Matrix.mul_assoc, vacuum_mul_vacuum hL h₀, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, H.gr_mul_cl, Matrix.neg_mul]
  cl_mul_self x v := by
    have h : E.realify.pr x ((E.diff L h₀).pr x v) = (E.diff L h₀).pr x v :=
      E.mem_fiber.1 (by
        rw [ComplexProjectionBundle.diff_pr]
        exact sub_mem (E.pr_mem x v) (h₀ x (L.pr_mem x v)))
    rw [splitCl_apply, Matrix.mul_assoc, ← Matrix.mul_assoc (H.vacuum b L x), ← cl_mul_vacuum,
      Matrix.mul_assoc, vacuum_mul_vacuum hL h₀, ← Matrix.mul_assoc, H.cl_mul_self, h,
      Matrix.smul_mul,
      pr_mul_vacuum]
    rfl

section Iso

variable [DecidableEq κ] (hL : L.HasRank 1) (h₀ : ∀ x, L.fiber x ≤ E.fiber x)

omit [DecidableEq κ] in
theorem splitOff_cl (x : B) (v : V) : (H.splitOff b hL h₀).cl x v =
    H.cl x ((E.diff L h₀).pr x v) * H.vacuum b L x := rfl

variable (H b L) in
/-- The operators `1`, `a^*(L e_k)`. -/
def splitOp (x : B) : Unit ⊕ κ → Matrix ι ι ℂ :=
  Sum.elim (fun _ ↦ H.vacuum b L x) fun k ↦ H.cre x (L.pr x (b k))

omit [DecidableEq κ] in
theorem sum_smul_cre (x : B) (v : V) :
    ∑ k, (inner ℂ (b k) v) • H.cre x (L.pr x (b k)) = H.cre x (L.pr x v) := by
  conv_rhs => rw [← b.sum_repr v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, b.repr_apply_apply]

omit [DecidableEq κ] in
theorem continuous_splitOp (s : Unit ⊕ κ) : Continuous fun x ↦ H.splitOp b L x s := by
  rcases s with _ | k
  · exact continuous_vacuum
  · exact H.continuous_cre_pr L (b k)

omit [Fintype κ] [DecidableEq κ] [Fintype ι] in
/-- A bundle is the orthogonal sum of a line bundle and its complement. -/
theorem isSum_diff (h₀ : ∀ x, L.fiber x ≤ E.fiber x) :
    IsSum (E.diff L h₀).realify L.realify E.realify (.id ℝ V) (.id ℝ V) where
  mem x v w hv hw := by
    have h₁ : E.pr x v = v := by
      rw [← show (E.diff L h₀).pr x v = v from hv]
      exact E.mem_fiber.1 (sub_mem (E.pr_mem x v) (h₀ x (L.pr_mem x v)))
    have h₂ : E.pr x w = w := E.mem_fiber.1 (h₀ x (L.mem_fiber.2 hw))
    change E.pr x (v + w) = v + w
    rw [map_add, h₁, h₂]
  norm_sq x v w hv hw := by
    have hw' : L.pr x w = w := hw
    have h₂ : E.pr x w = w := E.mem_fiber.1 (h₀ x (L.mem_fiber.2 hw))
    have h₃ : inner ℂ v w = 0 := by
      rw [← show (E.diff L h₀).pr x v = v from hv, (E.diff L h₀).symm,
        ComplexProjectionBundle.diff_pr, h₂, hw', sub_self, inner_zero_right]
    change ‖v + w‖ ^ 2 = _
    rw [norm_add_sq (𝕜 := ℂ), h₃]
    simp

/-- **The isomorphism** `H₁ ⊗̂ Λ(L) ≅ H`, `h ⊗ 1 ↦ h`, `h ⊗ l ↦ a^*(l) h`. -/
def splitIso : TensorIso H (H.splitOff b hL h₀) (lineModule b L hL) (.id ℝ V) (.id ℝ V) where
  isSum := isSum_diff h₀
  hom := ⟨fun x ↦ blockRow (H.splitOp b L x),
    continuous_matrix fun i p ↦ (continuous_splitOp p.2).matrix_elem i p.1⟩
  inv := ⟨fun x ↦ (blockRow (H.splitOp b L x))ᴴ, Continuous.matrix_conjTranspose
    (continuous_matrix fun i p ↦ (continuous_splitOp p.2).matrix_elem i p.1)⟩
  inv_mul_hom x := conjTranspose_blockRow_mul fun s t ↦ by
    change _ = fromBlocks 1 0 0 (prMat b L x) s t • H.vacuum b L x
    rcases s with s | s <;> rcases t with t | t
    · change (H.vacuum b L x)ᴴ * H.vacuum b L x = (1 : Matrix Unit Unit ℂ) s t • _
      rw [vacuum_conjTranspose hL h₀, vacuum_mul_vacuum hL h₀, Subsingleton.elim s t, one_apply_eq,
        one_smul]
    · change (H.vacuum b L x)ᴴ * H.cre x (L.pr x (b t)) = (0 : ℂ) • _
      rw [vacuum_conjTranspose hL h₀, vacuum_mul_cre hL h₀ (L.idem x _), zero_smul]
    · change (H.cre x (L.pr x (b s)))ᴴ * H.vacuum b L x = (0 : ℂ) • _
      rw [ann_mul_vacuum hL h₀ (L.idem x _), zero_smul]
    · change (H.cre x (L.pr x (b s)))ᴴ * H.cre x (L.pr x (b t)) =
        inner ℂ (b s) (L.pr x (b t)) • _
      rw [ann_mul_cre_of_mem (b := b) hL h₀ (L.idem x _) (L.idem x _), L.symm, L.idem]
  hom_mul_inv x := by
    change blockRow _ * (blockRow _)ᴴ = _
    rw [blockRow_mul_conjTranspose, sum_unit_sum]
    change H.vacuum b L x * (H.vacuum b L x)ᴴ + H.number b L x = _
    rw [vacuum_conjTranspose hL h₀, vacuum_mul_vacuum hL h₀]
    exact sub_add_cancel _ _
  hom_mul_gr x := by
    change blockRow _ * _ = _ * blockRow _
    rw [blockRow_mul_kronecker, mul_blockRow]
    refine congrArg blockRow (funext fun t ↦ ?_)
    rw [sum_unit_sum]
    rcases t with t | t
    · change (1 : Matrix Unit Unit ℂ) () t • (H.vacuum b L x * (H.gr x * H.vacuum b L x)) +
        ∑ k, (0 : ℂ) • (H.cre x (L.pr x (b k)) * (H.gr x * H.vacuum b L x)) =
          H.gr x * H.vacuum b L x
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      rw [Subsingleton.elim () t, one_apply_eq, one_smul, gr_mul_vacuum, ← Matrix.mul_assoc,
        vacuum_mul_vacuum hL h₀]
    · change (0 : ℂ) • (H.vacuum b L x * (H.gr x * H.vacuum b L x)) +
        ∑ k, (-inner ℂ (b k) (L.pr x (b t))) • (H.cre x (L.pr x (b k)) *
          (H.gr x * H.vacuum b L x)) = H.gr x * H.cre x (L.pr x (b t))
      rw [zero_smul, zero_add]
      have h := H.sum_smul_cre (b := b) (L := L) x (L.pr x (b t))
      rw [L.idem] at h
      simp only [neg_smul, ← Matrix.smul_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      rw [h, gr_mul_vacuum, ← Matrix.mul_assoc,
        cre_mul_vacuum hL h₀ (L.idem x _), H.gr_mul_cre]
  hom_mul_cl x v w hv hw := by
    change (E.diff L h₀).pr x v = v at hv
    change L.pr x w = w at hw
    change blockRow _ * _ = _ * blockRow _
    rw [Matrix.mul_add, blockRow_mul_kronecker, blockRow_mul_kronecker, mul_blockRow, blockRow_add]
    refine congrArg blockRow (funext fun t ↦ ?_)
    rw [sum_unit_sum, sum_unit_sum, splitOff_cl, hv]
    have hc : H.cl x v * H.vacuum b L x = H.vacuum b L x * H.cl x v := by
      have := cl_mul_vacuum (H := H) (b := b) h₀ x v
      rwa [hv] at this
    change _ = H.cl x (v + w) * _
    rcases t with t | t
    · change (1 : Matrix Unit Unit ℂ) () t • (H.vacuum b L x * (H.cl x v * H.vacuum b L x)) +
        ∑ k, (0 : ℂ) • (H.cre x (L.pr x (b k)) * (H.cl x v * H.vacuum b L x)) +
        ((0 : ℂ) • (H.vacuum b L x * H.vacuum b L x) + ∑ k, (inner ℂ (b k) (L.pr x w)) •
          (H.cre x (L.pr x (b k)) * H.vacuum b L x)) = H.cl x (v + w) * H.vacuum b L x
      simp only [zero_smul, Finset.sum_const_zero, add_zero, zero_add]
      simp only [← Matrix.smul_mul, ← Finset.sum_mul]
      rw [Subsingleton.elim () t, one_apply_eq, one_smul, H.sum_smul_cre, L.idem, hw, hc,
        ← Matrix.mul_assoc, vacuum_mul_vacuum hL h₀, ← hc, map_add, Matrix.add_mul,
        ← H.ann_add_cre x w, Matrix.add_mul, ann_mul_vacuum hL h₀ hw, zero_add]
    · change (0 : ℂ) • (H.vacuum b L x * (H.cl x v * H.vacuum b L x)) +
        ∑ k, (-inner ℂ (b k) (L.pr x (b t))) • (H.cre x (L.pr x (b k)) *
        (H.cl x v * H.vacuum b L x)) + (star (inner ℂ (b t) (L.pr x w)) •
          (H.vacuum b L x * H.vacuum b L x) +
            ∑ k, (0 : ℂ) • (H.cre x (L.pr x (b k)) * H.vacuum b L x)) =
            H.cl x (v + w) * H.cre x (L.pr x (b t))
      have h := H.sum_smul_cre (b := b) (L := L) x (L.pr x (b t))
      rw [L.idem] at h
      simp only [zero_smul, Finset.sum_const_zero, add_zero, zero_add]
      simp only [neg_smul, ← Matrix.smul_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hv' := cl_mul_cre (H := H) h₀ (L.idem x (b t)) v
      rw [hv] at hv'
      rw [h, hc, ← Matrix.mul_assoc, cre_mul_vacuum hL h₀ (L.idem x _), Matrix.smul_mul,
        vacuum_mul_vacuum hL h₀, map_add, Matrix.add_mul, hv', ← H.ann_add_cre x w,
        Matrix.add_mul, cre_mul_cre_of_mem hL hw (L.idem x _), add_zero,
        ann_mul_cre_of_mem (b := b) hL h₀ hw (L.idem x _), ← L.symm x w, hw]
      exact congrArg (_ + · • _) (inner_conj_symm _ _)

omit [DecidableEq κ] in
/-- The rank of `H` is twice the rank of `H₁`. -/
theorem trace_splitOff (x : B) : (H.pr x).trace = 2 * ((H.splitOff b hL h₀).pr x).trace := by
  obtain ⟨e, -, -, -, h₂, h₃⟩ := H.exists_operators b hL h₀ x
  change _ = 2 * (H.vacuum b L x).trace
  have h₄ : H.pr x = H.vacuum b L x + H.number b L x := (sub_add_cancel _ _).symm
  rw [h₄, trace_add, h₂, h₃, Matrix.trace_mul_comm (H.cre x e), two_mul]

end Iso

end CliffordBundle

end TopComb
