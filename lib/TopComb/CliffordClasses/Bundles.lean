module

public import TopComb.StiefelWhitney.Family
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# Clifford bundles

Let `ν` be a real vector bundle over `B`, given as a family of orthogonal projections of the inner
product space `V`, and let `𝕜` be `ℝ` or `ℂ`. A Clifford bundle for `ν` is a vector bundle `H` over
`B` with a metric, a grading `Γ` and a multiplication by the vectors of `ν`: self-adjoint operators
`c(v)` of `H`, linear in `v`, that anticommute with `Γ` and satisfy `c(v)² = |v|²`. The bundle `H`
is given by a continuous family of projection matrices `P`, and `Γ`, `c(v)` by matrices that vanish
on the orthogonal complement of the fibres.

* `TopComb.CliffordBundle 𝕜 ν ι`: the Clifford bundles for `ν` in the trivial bundle with fibre
  `𝕜^ι`; the family `c` is defined on all vectors `v` of the surrounding space `V`, with
  `c_x(v)² = |ν_x v|² P_x`;
* `CliffordBundle.cl_pr`, `CliffordBundle.cl_mul_add_cl_mul`: `c_x(v)` depends on the component of
  `v` in the fibre only, and `c(v) c(w) + c(w) c(v) = 2⟨v, w⟩`;
* `CliffordBundle.HasRank`, `CliffordBundle.pullback`, `CliffordBundle.complexify`: the rank,
  pullbacks, and the complexification of a real Clifford bundle.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped RealInnerProductSpace ComplexOrder

namespace TopComb

/-- **Clifford bundles.** A Clifford bundle over `𝕜 = ℝ` or `ℂ` for the real vector bundle `ν`: a
continuous family `pr` of orthogonal projections of `𝕜^ι`, a grading `gr` and a multiplication `cl`
by vectors, given by self-adjoint matrices that vanish on the complements of the fibres. -/
structure CliffordBundle (𝕜 : Type*) [RCLike 𝕜] {B V : Type*} [TopologicalSpace B]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ν : ProjectionBundle B V) (ι : Type*)
    [Fintype ι] where
  /-- The projection onto the fibre over a point. -/
  pr : B → Matrix ι ι 𝕜
  /-- The grading. -/
  gr : B → Matrix ι ι 𝕜
  /-- The multiplication by a vector, linear in the vector. -/
  cl : B → V →ₗ[ℝ] Matrix ι ι 𝕜
  continuous_pr : Continuous pr
  continuous_gr : Continuous gr
  continuous_cl : Continuous fun z : B × V ↦ cl z.1 z.2
  pr_conjTranspose : ∀ x, (pr x)ᴴ = pr x
  gr_conjTranspose : ∀ x, (gr x)ᴴ = gr x
  cl_conjTranspose : ∀ x v, (cl x v)ᴴ = cl x v
  pr_mul_pr : ∀ x, pr x * pr x = pr x
  /-- The grading is an involution of the fibres. -/
  gr_mul_gr : ∀ x, gr x * gr x = pr x
  pr_mul_gr : ∀ x, pr x * gr x = gr x
  pr_mul_cl : ∀ x v, pr x * cl x v = cl x v
  /-- The multiplication by a vector is odd. -/
  gr_mul_cl : ∀ x v, gr x * cl x v = -(cl x v * gr x)
  /-- The Clifford relation `c(v)² = |v|²`. -/
  cl_mul_self : ∀ x v, cl x v * cl x v = (‖ν.pr x v‖ ^ 2 : ℝ) • pr x

namespace CliffordBundle

variable {𝕜 : Type*} [RCLike 𝕜] {B B' V : Type*} [TopologicalSpace B] [TopologicalSpace B']
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ν : ProjectionBundle B V} {ι : Type*} [Fintype ι]
  (H : CliffordBundle 𝕜 ν ι)

theorem gr_mul_pr (x : B) : H.gr x * H.pr x = H.gr x := by
  rw [← H.gr_conjTranspose, ← H.pr_conjTranspose, ← conjTranspose_mul, H.pr_mul_gr]

theorem cl_mul_pr (x : B) (v : V) : H.cl x v * H.pr x = H.cl x v := by
  rw [← H.cl_conjTranspose, ← H.pr_conjTranspose, ← conjTranspose_mul, H.pr_mul_cl]

/-- The multiplication by a vector vanishes on the orthogonal complement of the bundle `ν`. -/
theorem cl_eq_zero {x : B} {v : V} (h : ν.pr x v = 0) : H.cl x v = 0 := by
  have h' := H.cl_mul_self x v
  rw [h, norm_zero, zero_pow two_ne_zero, zero_smul] at h'
  refine conjTranspose_mul_self_eq_zero.1 ?_
  rw [H.cl_conjTranspose, h']

/-- The multiplication by a vector depends only on its component in the fibre of `ν`. -/
theorem cl_pr (x : B) (v : V) : H.cl x (ν.pr x v) = H.cl x v := by
  rw [← sub_eq_zero, ← map_sub]
  exact H.cl_eq_zero (by rw [map_sub, ν.idem, sub_self])

/-- On the vectors of the fibre, `c(v)² = |v|²`. -/
theorem cl_mul_self_of_mem {x : B} {v : V} (hv : v ∈ ν.fiber x) :
    H.cl x v * H.cl x v = (‖v‖ ^ 2 : ℝ) • H.pr x := by
  rw [H.cl_mul_self, ν.mem_fiber.1 hv]

/-- **The Clifford relation** `c(v) c(w) + c(w) c(v) = 2 ⟨v, w⟩`. -/
theorem cl_mul_add_cl_mul (x : B) (v w : V) : H.cl x v * H.cl x w + H.cl x w * H.cl x v =
    (2 * ⟪ν.pr x v, ν.pr x w⟫) • H.pr x := by
  have h := H.cl_mul_self x (v + w)
  rw [map_add, map_add, norm_add_sq_real, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    H.cl_mul_self, H.cl_mul_self, add_smul, add_smul] at h
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

/-- All fibres have dimension `r`. -/
def HasRank (r : ℕ) : Prop := ∀ x, (H.pr x).rank = r

/-- The pullback of a Clifford bundle. -/
def pullback (g : C(B', B)) : CliffordBundle 𝕜 (ν.pullback g) ι where
  pr x := H.pr (g x)
  gr x := H.gr (g x)
  cl x := H.cl (g x)
  continuous_pr := H.continuous_pr.comp g.continuous
  continuous_gr := H.continuous_gr.comp g.continuous
  continuous_cl := H.continuous_cl.comp (g.continuous.prodMap continuous_id)
  pr_conjTranspose _ := H.pr_conjTranspose _
  gr_conjTranspose _ := H.gr_conjTranspose _
  cl_conjTranspose _ := H.cl_conjTranspose _
  pr_mul_pr _ := H.pr_mul_pr _
  gr_mul_gr _ := H.gr_mul_gr _
  pr_mul_gr _ := H.pr_mul_gr _
  pr_mul_cl _ := H.pr_mul_cl _
  gr_mul_cl _ := H.gr_mul_cl _
  cl_mul_self _ := H.cl_mul_self _

variable {H} in
theorem HasRank.pullback {r : ℕ} (h : H.HasRank r) (g : C(B', B)) : (H.pullback g).HasRank r :=
  fun x ↦ h (g x)

/-! ### Complexification -/

section Complexify

omit [Fintype ι] in
theorem conjTranspose_map_ofReal (A : Matrix ι ι ℝ) :
    (A.map ((↑) : ℝ → ℂ))ᴴ = Aᴴ.map ((↑) : ℝ → ℂ) :=
  Matrix.ext fun _ _ ↦ Complex.conj_ofReal _

theorem map_ofReal_mul (A B : Matrix ι ι ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map ((↑) : ℝ → ℂ) * B.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype ι] in
theorem map_ofReal_smul (a : ℝ) (A : Matrix ι ι ℝ) :
    (a • A).map ((↑) : ℝ → ℂ) = a • A.map ((↑) : ℝ → ℂ) :=
  Matrix.ext fun _ _ ↦ (Complex.ofReal_mul _ _).trans (Complex.real_smul).symm

/-- **The complexification** of a real Clifford bundle. -/
def complexify (H : CliffordBundle ℝ ν ι) : CliffordBundle ℂ ν ι where
  pr x := (H.pr x).map ((↑) : ℝ → ℂ)
  gr x := (H.gr x).map ((↑) : ℝ → ℂ)
  cl x :=
    { toFun := fun v ↦ (H.cl x v).map ((↑) : ℝ → ℂ)
      map_add' := fun v w ↦ by
        rw [map_add]
        exact Matrix.ext fun _ _ ↦ Complex.ofReal_add _ _
      map_smul' := fun a v ↦ by rw [map_smul, map_ofReal_smul, RingHom.id_apply] }
  continuous_pr := H.continuous_pr.matrix_map Complex.continuous_ofReal
  continuous_gr := H.continuous_gr.matrix_map Complex.continuous_ofReal
  continuous_cl := H.continuous_cl.matrix_map Complex.continuous_ofReal
  pr_conjTranspose x := by rw [conjTranspose_map_ofReal, H.pr_conjTranspose]
  gr_conjTranspose x := by rw [conjTranspose_map_ofReal, H.gr_conjTranspose]
  cl_conjTranspose x v := (conjTranspose_map_ofReal _).trans
    (congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) (H.cl_conjTranspose x v))
  pr_mul_pr x := by rw [← map_ofReal_mul, H.pr_mul_pr]
  gr_mul_gr x := by rw [← map_ofReal_mul, H.gr_mul_gr]
  pr_mul_gr x := by rw [← map_ofReal_mul, H.pr_mul_gr]
  pr_mul_cl x v := (map_ofReal_mul _ _).symm.trans
    (congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) (H.pr_mul_cl x v))
  gr_mul_cl x v := (map_ofReal_mul _ _).symm.trans
    ((congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) (H.gr_mul_cl x v)).trans
      ((Matrix.ext fun _ _ ↦ Complex.ofReal_neg _).trans (congrArg Neg.neg (map_ofReal_mul _ _))))
  cl_mul_self x v := (map_ofReal_mul _ _).symm.trans
    ((congrArg (fun A : Matrix ι ι ℝ ↦ A.map ((↑) : ℝ → ℂ)) (H.cl_mul_self x v)).trans
      (map_ofReal_smul _ _))

theorem complexify_pr (H : CliffordBundle ℝ ν ι) (x : B) :
    H.complexify.pr x = (H.pr x).map ((↑) : ℝ → ℂ) := rfl

theorem complexify_gr (H : CliffordBundle ℝ ν ι) (x : B) :
    H.complexify.gr x = (H.gr x).map ((↑) : ℝ → ℂ) := rfl

theorem complexify_cl (H : CliffordBundle ℝ ν ι) (x : B) (v : V) :
    H.complexify.cl x v = (H.cl x v).map ((↑) : ℝ → ℂ) := rfl

end Complexify

end CliffordBundle

end TopComb
