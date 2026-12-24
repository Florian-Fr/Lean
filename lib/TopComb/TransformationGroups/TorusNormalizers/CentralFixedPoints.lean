module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Automorphisms of compact Lie algebras whose fixed vectors are central

Let `L` be a finite-dimensional real Lie algebra with an invariant inner product `B`, and let `θ`
be an automorphism of `L` that preserves `B`. If all the vectors fixed by `θ` are central in `L`,
then `L` is abelian (`lie_eq_zero_of_fixed_central`). This is the algebraic part of the theorem of
A. Borel and J.-P. Serre on subgroups of normalizers of maximal tori (T. tom Dieck, *Transformation
Groups*, IV.(6.13)).

For the proof, `θ` is diagonalized over `ℂ`, with eigenvalues `e^{iβ}`, `0 ≤ β < 2π`. If `L` is not
abelian, let `α` be the smallest `β` with an eigenvector `A + iB` that is not central. Then `α > 0`,
and `N = ad(A) + i ad(B)` maps the eigenspace of `e^{iβ}` into the eigenspace of `e^{i(β + α)}`,
which is central as soon as `β + α` has passed `2π`. So `N` is nilpotent. The vector `[A, B]` is
fixed by `θ`, so `ad(A)` and `ad(B)` commute and `ad(A)² + ad(B)² = N N̄` is nilpotent; being
symmetric and negative semidefinite, it is `0`, and `ad(A) = ad(B) = 0`.
-/

public section

noncomputable section

open Module Module.End LinearMap Set Function

open scoped TensorProduct

namespace TopComb

section Semisimple

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

/-- Let `B` be an inner product on the finite-dimensional real vector space `V`. An endomorphism for
which the orthogonal complement of every invariant subspace is invariant is semisimple. -/
theorem isSemisimple_of_invariant_orthogonal (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    (f : End ℝ V) (h : ∀ p : Submodule ℝ V, p ≤ p.comap f →
      ∀ x, (∀ y ∈ p, B y x = 0) → ∀ y ∈ p, B y (f x) = 0) : f.IsSemisimple := by
  refine isSemisimple_iff.2 fun p hp ↦ ⟨B.orthogonal p, ?_, ?_⟩
  · intro x hx
    exact h p hp x hx
  · refine (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hB.isRefl).2 (disjoint_iff.2 ?_)
    refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
    by_contra hne
    exact (hpos x hne).ne' (hx.2 x hx.1)

/-- An endomorphism that preserves an inner product is semisimple. -/
theorem isSemisimple_of_isometry (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x) (f : End ℝ V)
    (hf : ∀ x y, B (f x) (f y) = B x y) : f.IsSemisimple := by
  have hinj : Injective f := (injective_iff_map_eq_zero f).2 fun x hx ↦ by
    by_contra hne
    have h1 := hf x x
    rw [hx, map_zero] at h1
    exact (hpos x hne).ne h1
  refine isSemisimple_of_invariant_orthogonal hB hpos f fun p hp x hx y hy ↦ ?_
  -- `f` maps `p` onto `p`.
  have hmap : p.map f = p := Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 hp)
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hinj p)).symm
  rw [← hmap] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [hf]
  exact hx z hz

/-- A nilpotent endomorphism that is symmetric for an inner product is `0`. -/
theorem eq_zero_of_isNilpotent_of_symmetric (hB : B.IsSymm) (hpos : ∀ x, x ≠ 0 → 0 < B x x)
    {f : End ℝ V} (hf : ∀ x y, B (f x) y = B x (f y)) (hn : IsNilpotent f) : f = 0 := by
  refine eq_zero_of_isNilpotent_isSemisimple hn
    (isSemisimple_of_invariant_orthogonal hB hpos f fun p hp x hx y hy ↦ ?_)
  rw [← hf]
  exact hx _ (hp hy)

/-- The complexification of a semisimple endomorphism of a finite-dimensional real vector space is
semisimple. -/
theorem isSemisimple_baseChange_complex {f : End ℝ V} (hf : f.IsSemisimple) :
    IsSemisimple (LinearMap.baseChange ℂ f) := by
  have h1 : ((minpoly ℝ f).map (algebraMap ℝ ℂ)).Separable :=
    (PerfectField.separable_iff_squarefree.2 hf.minpoly_squarefree).map
  refine isSemisimple_of_squarefree_aeval_eq_zero h1.squarefree ?_
  rw [Polynomial.aeval_map_algebraMap]
  have h2 := Polynomial.aeval_algHom_apply (Module.End.baseChangeHom ℝ ℂ V) f (minpoly ℝ f)
  rw [minpoly.aeval, map_zero] at h2
  exact h2

end Semisimple

/-! ### Real and imaginary parts -/

section Parts

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The vector `x + i y` of the complexification `ℂ ⊗ V`. -/
def complexVector (x y : V) : ℂ ⊗[ℝ] V := (1 : ℂ) ⊗ₜ x + Complex.I ⊗ₜ y

/-- Every vector of `ℂ ⊗ V` has the form `x + i y`. -/
theorem exists_complexVector (z : ℂ ⊗[ℝ] V) : ∃ x y : V, z = complexVector x y := by
  induction z with
  | tmul c v =>
    refine ⟨c.re • v, c.im • v, ?_⟩
    rw [complexVector, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add z w hz hw =>
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨x', y', rfl⟩ := hw
    refine ⟨x + x', y + y', ?_⟩
    simp only [complexVector, TensorProduct.tmul_add]
    abel

/-- The real and the imaginary part of a vector of `ℂ ⊗ V` are determined by it. -/
theorem complexVector_inj {x y x' y' : V} (h : complexVector x y = complexVector x' y') :
    x = x' ∧ y = y' := by
  have h1 := congrArg (TensorProduct.equivFinsuppOfBasisLeft Complex.basisOneI) h
  have h2 := DFunLike.congr_fun h1 0
  have h3 := DFunLike.congr_fun h1 1
  simp only [complexVector, map_add, Finsupp.add_apply,
    TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, Complex.coe_basisOneI_repr] at h2 h3
  simpa using And.intro h2 h3

/-- The product of a complex number with `x + i y`. -/
theorem smul_complexVector (c : ℂ) (x y : V) :
    c • complexVector x y = complexVector (c.re • x - c.im • y) (c.im • x + c.re • y) := by
  have h (a : ℂ) (v : V) : a ⊗ₜ[ℝ] v = complexVector (a.re • v) (a.im • v) := by
    rw [complexVector, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  rw [complexVector, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul', h, h]
  simp only [complexVector, smul_eq_mul, mul_one, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_sub, add_zero, TensorProduct.tmul_sub,
    TensorProduct.tmul_add, neg_smul, TensorProduct.tmul_neg]
  abel

/-- The complexification of a linear map, on `x + i y`. -/
theorem baseChange_complexVector (f : End ℝ V) (x y : V) :
    f.baseChange ℂ (complexVector x y) = complexVector (f x) (f y) := by
  simp [complexVector]

end Parts

/-! ### The theorem -/

section Lie

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The numbers `e^{iβ}`, `0 ≤ β < 2π`, are distinct. -/
private theorem injOn_exp_mul_I :
    InjOn (fun β : ℝ ↦ Complex.exp (β * Complex.I)) (Ico 0 (2 * Real.pi)) := by
  intro β hβ γ hγ h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : β = γ + n * (2 * Real.pi) := by
    have h2 := congrArg Complex.im hn
    simpa using h2
  have hpi := Real.pi_pos
  have h3 : (n : ℝ) < 1 := by
    by_contra hc
    nlinarith [hβ.2, hγ.1]
  have h4 : (-1 : ℝ) < n := by
    by_contra hc
    nlinarith [hβ.1, hγ.2]
  have h5 : n = 0 := by
    have h6 : n < 1 := by exact_mod_cast h3
    have h7 : -1 < n := by exact_mod_cast h4
    omega
  rw [h1, h5]
  simp

/-- A complex number of absolute value `1` is `e^{iβ}` with `0 ≤ β < 2π`. -/
private theorem exists_exp_mul_I {μ : ℂ} (hμ : ‖μ‖ = 1) :
    ∃ β ∈ Ico 0 (2 * Real.pi), μ = Complex.exp (β * Complex.I) := by
  have h1 := Complex.norm_mul_exp_arg_mul_I μ
  rw [hμ, Complex.ofReal_one, one_mul] at h1
  have hpi := Real.pi_pos
  by_cases h : 0 ≤ μ.arg
  · exact ⟨μ.arg, ⟨h, by linarith [Complex.arg_le_pi μ]⟩, h1.symm⟩
  · refine ⟨μ.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg μ], by linarith⟩, ?_⟩
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, h1]

omit [FiniteDimensional ℝ L] in
/-- The eigenvalues of an isometry have absolute value `1`. -/
private theorem norm_eigenvalue_eq_one {B : LinearMap.BilinForm ℝ L} (hB : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) {θ : End ℝ L} (hθB : ∀ x y, B (θ x) (θ y) = B x y) {μ : ℂ}
    {z : ℂ ⊗[ℝ] L} (hz : z ≠ 0) (h : θ.baseChange ℂ z = μ • z) : ‖μ‖ = 1 := by
  obtain ⟨u, v, rfl⟩ := exists_complexVector z
  rw [baseChange_complexVector, smul_complexVector] at h
  obtain ⟨hu, hv⟩ := complexVector_inj h
  have h1 := hθB u u
  have h2 := hθB v v
  have hs : B v u = B u v := hB.eq v u
  rw [hu] at h1
  rw [hv] at h2
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hs] at h1 h2
  have hnn (x : L) : 0 ≤ B x x := by
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact (hpos x hx).le
  have h3 : 0 < B u u + B v v := by
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := fun hv0 ↦ hz (by simp [hu0, hv0, complexVector])
      linarith [hnn u, hpos v hv0]
    · linarith [hnn v, hpos u hu0]
  have h4 : (μ.re * μ.re + μ.im * μ.im) * (B u u + B v v) = 1 * (B u u + B v v) := by linarith
  have h5 := mul_right_cancel₀ h3.ne' h4
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq] at h5
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg μ) two_ne_zero).1 h5

/-- The product of `a + i b` and `a - i b` for commuting elements `a` and `b` of a complex
algebra. -/
private theorem mul_I_smul_sub {R : Type*} [Ring R] [Algebra ℂ R] {a b : R} (h : a * b = b * a) :
    (a + Complex.I • b) * (a - Complex.I • b) = a * a + b * b ∧
      (a - Complex.I • b) * (a + Complex.I • b) = a * a + b * b := by
  constructor
  · rw [add_mul, mul_sub, mul_sub, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I, h, neg_smul, one_smul]
    abel
  · rw [sub_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, Complex.I_mul_I, h, neg_smul, one_smul]
    abel

/-- **Automorphisms with central fixed vectors.** Let `L` be a finite-dimensional real Lie algebra
with an invariant inner product `B`, and let `θ` be an endomorphism of the Lie algebra `L` that
preserves `B`. If every vector fixed by `θ` is central, then `L` is abelian. -/
theorem lie_eq_zero_of_fixed_central {B : LinearMap.BilinForm ℝ L} (hB : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) (hinv : ∀ x y z : L, B ⁅x, y⁆ z = -B y ⁅x, z⁆)
    (θ : End ℝ L) (hθ : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆) (hθB : ∀ x y, B (θ x) (θ y) = B x y)
    (hfix : ∀ x, θ x = x → ∀ y : L, ⁅x, y⁆ = 0) (x y : L) : ⁅x, y⁆ = 0 := by
  let ad : L → End ℝ L := fun a ↦ LieAlgebra.ad ℝ L a
  have had (a u : L) : ad a u = ⁅a, u⁆ := rfl
  let T : End ℂ (ℂ ⊗[ℝ] L) := θ.baseChange ℂ
  -- The vectors of `ℂ ⊗ L` that are killed by all `ad a`.
  let K : ℂ ⊗[ℝ] L → Prop := fun z ↦ ∀ a : L, (ad a).baseChange ℂ z = 0
  have hK (u v : L) : K (complexVector u v) ↔ (∀ a : L, ⁅a, u⁆ = 0) ∧ ∀ a : L, ⁅a, v⁆ = 0 := by
    have h0 (a : L) : (ad a).baseChange ℂ (complexVector u v) = 0 ↔ ⁅a, u⁆ = 0 ∧ ⁅a, v⁆ = 0 := by
      rw [baseChange_complexVector]
      constructor
      · intro h
        exact complexVector_inj (h.trans (by simp [complexVector] : _ = complexVector (0 : L) 0))
      · rintro ⟨h1, h2⟩
        rw [had, had, h1, h2]
        simp [complexVector]
    exact ⟨fun h ↦ ⟨fun a ↦ ((h0 a).1 (h a)).1, fun a ↦ ((h0 a).1 (h a)).2⟩,
      fun h a ↦ (h0 a).2 ⟨h.1 a, h.2 a⟩⟩
  have htop : ⨆ μ : ℂ, T.eigenspace μ = ⊤ := by
    have h1 : T.IsSemisimple :=
      isSemisimple_baseChange_complex (isSemisimple_of_isometry hB hpos θ hθB)
    exact h1.isFinitelySemisimple.iSup_maxGenEigenspace_eq_top_iff.1
      (iSup_maxGenEigenspace_eq_top T)
  by_contra hne
  let S : Set ℝ := {β | β ∈ Ico 0 (2 * Real.pi) ∧
    ∃ z, T z = Complex.exp (β * Complex.I) • z ∧ ¬ K z}
  have hSne : S.Nonempty := by
    by_contra hS
    have h1 : ⨆ μ : ℂ, T.eigenspace μ ≤ LinearMap.ker ((ad x).baseChange ℂ) := by
      refine iSup_le fun μ z hz ↦ ?_
      by_cases hz0 : z = 0
      · rw [hz0]
        exact Submodule.zero_mem _
      have hz1 := mem_eigenspace_iff.1 hz
      obtain ⟨β, hβ, rfl⟩ := exists_exp_mul_I (norm_eigenvalue_eq_one hB hpos hθB hz0 hz1)
      by_contra hc
      exact hS ⟨β, hβ, z, hz1, fun h ↦ hc (h x)⟩
    rw [htop] at h1
    have h2 : (ad x).baseChange ℂ (complexVector y 0) = 0 := h1 (Submodule.mem_top)
    rw [baseChange_complexVector] at h2
    exact hne (complexVector_inj
      (h2.trans (by simp [complexVector] : _ = complexVector (0 : L) 0))).1
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun β : ℝ ↦ Complex.exp (β * Complex.I)) ?_
      (injOn_exp_mul_I.mono fun β hβ ↦ hβ.1)
    refine (finite_hasEigenvalue T).subset ?_
    rintro _ ⟨β, ⟨-, z, hz, hKz⟩, rfl⟩
    exact hasEigenvalue_of_hasEigenvector (x := z) ⟨mem_eigenspace_iff.2 hz, fun h ↦
      hKz fun a ↦ by rw [h, map_zero]⟩
  -- The smallest exponent `α` with an eigenvector `a + i b` that is not central.
  obtain ⟨α, ⟨hα, z, hz, hKz⟩, hmin⟩ := Set.exists_min_image S id hSfin hSne
  have hcent (β : ℝ) (h0 : 0 ≤ β) (hβ : β < α) (w : ℂ ⊗[ℝ] L)
      (hw : T w = Complex.exp (β * Complex.I) • w) : K w := by
    by_contra hc
    exact absurd (hmin β ⟨⟨h0, hβ.trans hα.2⟩, w, hw, hc⟩) (not_le.2 hβ)
  obtain ⟨a, b, rfl⟩ := exists_complexVector z
  have hz' := hz
  rw [baseChange_complexVector, smul_complexVector, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at hz'
  obtain ⟨hθa, hθb⟩ := complexVector_inj hz'
  -- `[a, b]` is fixed by `θ`, so `ad a` and `ad b` commute.
  have hab : θ ⁅a, b⁆ = ⁅a, b⁆ := by
    rw [hθ, hθa, hθb]
    simp only [sub_lie, lie_add, smul_lie, lie_smul, lie_self, smul_zero]
    rw [← lie_skew a b]
    simp only [zero_sub, sub_zero, smul_neg, smul_smul]
    rw [← neg_add, ← add_smul, ← sq, ← sq, Real.sin_sq_add_cos_sq, one_smul]
  have hcomm : ad a * ad b = ad b * ad a := by
    refine LinearMap.ext fun u ↦ ?_
    change ⁅a, ⁅b, u⁆⁆ = ⁅b, ⁅a, u⁆⁆
    have h1 := leibniz_lie a b u
    rwa [hfix _ hab u, zero_add] at h1
  let N : End ℂ (ℂ ⊗[ℝ] L) := (ad a).baseChange ℂ + Complex.I • (ad b).baseChange ℂ
  let N' : End ℂ (ℂ ⊗[ℝ] L) := (ad a).baseChange ℂ - Complex.I • (ad b).baseChange ℂ
  have hN (u v : L) : N (complexVector u v) =
      complexVector (⁅a, u⁆ - ⁅b, v⁆) (⁅a, v⁆ + ⁅b, u⁆) := by
    simp only [N, LinearMap.add_apply, LinearMap.smul_apply]
    rw [baseChange_complexVector, baseChange_complexVector, smul_complexVector]
    simp only [Complex.I_re, Complex.I_im, zero_smul, one_smul, zero_sub, add_zero, had,
      complexVector, TensorProduct.tmul_add, TensorProduct.tmul_sub, TensorProduct.tmul_neg]
    abel
  -- `N` maps the eigenspace of `μ` into the eigenspace of `e^{iα} μ`.
  have hTN (w : ℂ ⊗[ℝ] L) (β : ℝ) (hw : T w = Complex.exp (β * Complex.I) • w) :
      T (N w) = Complex.exp ((β + α : ℝ) * Complex.I) • N w := by
    have h1 : T (N w) = Complex.exp (α * Complex.I) • N (T w) := by
      obtain ⟨u, v, rfl⟩ := exists_complexVector w
      rw [hN, baseChange_complexVector, baseChange_complexVector, hN, smul_complexVector,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp only [map_sub, map_add, hθ, hθa, hθb, sub_lie, add_lie, smul_lie, smul_sub, smul_add]
      congr 1 <;> abel
    rw [h1, hw, map_smul, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hKN (w : ℂ ⊗[ℝ] L) (hw : K w) : N w = 0 := by
    simp only [N, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hw a, hw b, smul_zero, add_zero]
  have hpow (n : ℕ) : ∀ β ∈ Ico 0 (2 * Real.pi), 2 * Real.pi ≤ β + n * α →
      ∀ w, T w = Complex.exp (β * Complex.I) • w → (N ^ (n + 1)) w = 0 := by
    induction n with
    | zero =>
      intro β hβ h
      simp only [Nat.cast_zero, zero_mul, add_zero] at h
      exact absurd hβ.2 (not_lt.2 h)
    | succ n ih =>
      intro β hβ h w hw
      have h1 := hTN w β hw
      rw [pow_succ, mul_apply_eq_comp]
      by_cases hc : β + α < 2 * Real.pi
      · refine ih (β + α) ⟨add_nonneg hβ.1 hα.1, hc⟩ ?_ _ h1
        push_cast at h
        linarith
      · have h2 : K (N w) := by
          refine hcent (β + α - 2 * Real.pi) (by linarith) (by linarith [hβ.2]) _ (h1.trans ?_)
          congr 1
          push_cast
          rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
        rw [pow_succ, mul_apply_eq_comp, hKN _ h2, map_zero]
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne hα.1 fun h0 ↦ hKz ((hK a b).2 ⟨fun u ↦ ?_, fun u ↦ ?_⟩)
    · rw [← lie_skew, hfix a (by rw [hθa, ← h0]; simp), neg_zero]
    · rw [← lie_skew, hfix b (by rw [hθb, ← h0]; simp), neg_zero]
  obtain ⟨n, hn⟩ := exists_nat_ge (2 * Real.pi / α)
  rw [div_le_iff₀ hα0] at hn
  have hNnil : N ^ (n + 1) = 0 := by
    have h1 : ⨆ μ : ℂ, T.eigenspace μ ≤ LinearMap.ker (N ^ (n + 1)) := by
      refine iSup_le fun μ w hw ↦ ?_
      by_cases hw0 : w = 0
      · rw [hw0]
        exact Submodule.zero_mem _
      have hw1 := mem_eigenspace_iff.1 hw
      obtain ⟨β, hβ, rfl⟩ := exists_exp_mul_I (norm_eigenvalue_eq_one hB hpos hθB hw0 hw1)
      exact hpow n β hβ (by linarith [hβ.1]) w hw1
    rw [htop] at h1
    exact LinearMap.ker_eq_top.1 (top_le_iff.1 h1)
  -- `(ad a)² + (ad b)²` is nilpotent and symmetric.
  let Q : End ℝ L := ad a * ad a + ad b * ad b
  have hbc : (ad a).baseChange ℂ * (ad b).baseChange ℂ =
      (ad b).baseChange ℂ * (ad a).baseChange ℂ := by
    rw [← LinearMap.baseChange_mul, hcomm, LinearMap.baseChange_mul]
  have hNN' : N * N' = Q.baseChange ℂ := by
    simp only [Q, LinearMap.baseChange_add, LinearMap.baseChange_mul]
    exact (mul_I_smul_sub hbc).1
  have hN'N : N' * N = Q.baseChange ℂ := by
    simp only [Q, LinearMap.baseChange_add, LinearMap.baseChange_mul]
    exact (mul_I_smul_sub hbc).2
  have hQnil : Q ^ (n + 1) = 0 := by
    have hc : Commute N N' := hNN'.trans hN'N.symm
    have h1 : (Q ^ (n + 1)).baseChange ℂ = 0 := by
      rw [LinearMap.baseChange_pow, ← hNN', hc.mul_pow, hNnil, zero_mul]
    refine LinearMap.ext fun u ↦ ?_
    have h2 : (Q ^ (n + 1)).baseChange ℂ (complexVector u 0) = 0 := by
      rw [h1, LinearMap.zero_apply]
    rw [baseChange_complexVector] at h2
    exact (complexVector_inj
      (h2.trans (by simp [complexVector] : _ = complexVector (0 : L) 0))).1
  have hQsymm (u v : L) : B (Q u) v = B u (Q v) := by
    change B (⁅a, ⁅a, u⁆⁆ + ⁅b, ⁅b, u⁆⁆) v = B u (⁅a, ⁅a, v⁆⁆ + ⁅b, ⁅b, v⁆⁆)
    rw [map_add, map_add, LinearMap.add_apply, hinv, hinv, hinv, hinv, neg_neg, neg_neg]
  have hQ0 : Q = 0 := eq_zero_of_isNilpotent_of_symmetric hB hpos hQsymm ⟨n + 1, hQnil⟩
  have hnn (u : L) : 0 ≤ B u u := by
    by_cases hu : u = 0
    · rw [hu, map_zero]
    · exact (hpos u hu).le
  have hzero (u : L) : ⁅a, u⁆ = 0 ∧ ⁅b, u⁆ = 0 := by
    have h1 : B (Q u) u = -(B ⁅a, u⁆ ⁅a, u⁆ + B ⁅b, u⁆ ⁅b, u⁆) := by
      change B (⁅a, ⁅a, u⁆⁆ + ⁅b, ⁅b, u⁆⁆) u = _
      rw [map_add, LinearMap.add_apply, hinv a ⁅a, u⁆ u, hinv b ⁅b, u⁆ u]
      ring
    rw [hQ0, LinearMap.zero_apply, map_zero, LinearMap.zero_apply] at h1
    constructor
    · by_contra hc
      linarith [hpos _ hc, hnn ⁅b, u⁆]
    · by_contra hc
      linarith [hpos _ hc, hnn ⁅a, u⁆]
  refine hKz ((hK a b).2 ⟨fun u ↦ ?_, fun u ↦ ?_⟩)
  · rw [← lie_skew, (hzero u).1, neg_zero]
  · rw [← lie_skew, (hzero u).2, neg_zero]

end Lie

end TopComb
