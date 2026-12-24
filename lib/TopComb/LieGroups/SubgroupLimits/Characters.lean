module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Groups without characters and their centres

Let `K` be a compact group for which every continuous homomorphism to the circle is trivial, and let
`ρ` be a continuous representation of `K` by complex `n × n` matrices. For a central element `w` of
`K` and an eigenvalue `μ` of `ρ w`, the group `K` acts on the eigenspace, and the determinant of
this action is a homomorphism to the circle. Its value at `w` is a power of `μ` with a positive
exponent at most `n`. Hence `μ ^ n! = 1` (`pow_factorial_eq_one_of_mem_spectrum`).

If `ρ` is an orthogonal representation, then `ρ (w ^ n!)` is an orthogonal matrix whose eigenvalues
are all `1`, so it is the identity (`map_pow_factorial_eq_one_of_mem_center`): the elements `w ^ n!`
of the centre act trivially.
-/

@[expose] public section

open Module Matrix

namespace TopComb

/-- A continuous homomorphism from a compact group to the multiplicative monoid of the complex
numbers has values of absolute value `1`. -/
private theorem norm_map_eq_one_of_continuous {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] (φ : K →* ℂ) (hφ : Continuous φ) (k : K) : ‖φ k‖ = 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range hφ.norm).bddAbove
  have hle : ∀ k, ‖φ k‖ ≤ 1 := fun k => by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    have : ‖φ (k ^ n)‖ ≤ C := hC ⟨k ^ n, rfl⟩
    rw [map_pow, norm_pow] at this
    exact absurd hn (not_lt.2 this)
  refine le_antisymm (hle k) ?_
  have h1 : ‖φ k‖ * ‖φ k⁻¹‖ = 1 := by
    rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
  nlinarith [hle k⁻¹, norm_nonneg (φ k), norm_nonneg (φ k⁻¹)]

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]

/-- Let `K` be a compact group without nontrivial continuous homomorphisms to the circle, `ρ` a
continuous representation of `K` by complex `n × n` matrices and `w` a central element of `K`. Then
every eigenvalue `μ` of `ρ w` satisfies `μ ^ n! = 1`. -/
theorem pow_factorial_eq_one_of_mem_spectrum (hK : ∀ φ : K →* Circle, Continuous φ → φ = 1)
    {n : ℕ} (ρ : K →* Matrix (Fin n) (Fin n) ℂ) (hρ : Continuous ρ) {w : K}
    (hw : w ∈ Subgroup.center K) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (ρ w)) :
    μ ^ n.factorial = 1 := by
  let σ : K →* End ℂ (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin n) : _ →* End ℂ (Fin n → ℂ)).comp ρ
  have hσ : ∀ k v, σ k v = ρ k *ᵥ v := fun k v => Matrix.toLin'_apply _ _
  let V : Submodule ℂ (Fin n → ℂ) := End.eigenspace (σ w) μ
  have hV : ∀ k, ∀ v ∈ V, σ k v ∈ V := fun k v hv => by
    rw [End.mem_eigenspace_iff] at hv ⊢
    have h1 : σ w * σ k = σ k * σ w := by
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hw k)]
    calc σ w (σ k v) = (σ w * σ k) v := rfl
      _ = σ k (σ w v) := by rw [h1]; rfl
      _ = μ • σ k v := by rw [hv, map_smul]
  let τ : K →* End ℂ V :=
    { toFun := fun k => (σ k).restrict (hV k)
      map_one' := by ext v : 2; simp
      map_mul' := fun a b => by ext v : 2; simp }
  let b := finBasis ℂ V
  have hcont : Continuous fun k => LinearMap.det (τ k) := by
    simp_rw [← LinearMap.det_toMatrix b]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [LinearMap.toMatrix_apply]
    refine (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp ?_
    refine Continuous.subtype_mk ?_ _
    change Continuous fun k => σ k (b j)
    simp only [hσ]
    exact hρ.matrix_mulVec continuous_const
  let φ : K →* ℂ := (LinearMap.det : End ℂ V →* ℂ).comp τ
  have hφ : Continuous φ := hcont
  let χ : K →* Circle :=
    { toFun := fun k => ⟨φ k, mem_sphere_zero_iff_norm.2
        (norm_map_eq_one_of_continuous φ hφ k)⟩
      map_one' := Circle.ext (map_one φ)
      map_mul' := fun a b => Circle.ext (map_mul φ a b) }
  have hχ : χ = 1 := hK χ (hφ.subtype_mk _)
  have h1 : LinearMap.det (τ w) = 1 :=
    congrArg (fun z : Circle => (z : ℂ)) (DFunLike.congr_fun hχ w)
  have h2 : τ w = μ • LinearMap.id := by
    ext v : 2
    exact End.mem_eigenspace_iff.1 v.2
  rw [h2, LinearMap.det_smul, LinearMap.det_id, mul_one] at h1
  have hne : V ≠ ⊥ := by
    have : spectrum ℂ (σ w) = spectrum ℂ (ρ w) := Matrix.spectrum_toLin' (ρ w)
    exact End.hasEigenvalue_iff.1 (End.hasEigenvalue_iff_mem_spectrum.2 (this ▸ hμ))
  have hpos : 0 < finrank ℂ V := by
    have := (Submodule.nontrivial_iff_ne_bot (p := V)).2 hne
    exact finrank_pos
  have hle : finrank ℂ V ≤ n := by simpa using V.finrank_le
  obtain ⟨m, hm⟩ := Nat.dvd_factorial hpos hle
  rw [hm, pow_mul, h1, one_pow]

/-- Let `K` be a compact group without nontrivial continuous homomorphisms to the circle and `ψ` a
continuous representation of `K` by orthogonal `n × n` matrices. Then `ψ (w ^ n!) = 1` for every
central element `w` of `K`. -/
theorem map_pow_factorial_eq_one_of_mem_center (hK : ∀ φ : K →* Circle, Continuous φ → φ = 1)
    {n : ℕ} (ψ : K →* Matrix.orthogonalGroup (Fin n) ℝ) (hψ : Continuous ψ) {w : K}
    (hw : w ∈ Subgroup.center K) : ψ (w ^ n.factorial) = 1 := by
  let ρ : K →* Matrix (Fin n) (Fin n) ℂ :=
    ((algebraMap ℝ ℂ).mapMatrix (m := Fin n)).toMonoidHom.comp
      ((Matrix.orthogonalGroup (Fin n) ℝ).subtype.comp ψ)
  have hρ : Continuous ρ :=
    (continuous_subtype_val.comp hψ).matrix_map Complex.continuous_ofReal
  set M : Matrix (Fin n) (Fin n) ℝ := (ψ (w ^ n.factorial) : Matrix (Fin n) (Fin n) ℝ) with hM
  have hMρ : ρ (w ^ n.factorial) = M.map (algebraMap ℝ ℂ) := rfl
  -- all eigenvalues of `ρ (w ^ n!)` are `1`
  have hroots : ∀ μ ∈ (ρ (w ^ n.factorial)).charpoly.roots, μ = 1 := fun μ hμ => by
    have h1 : μ ∈ spectrum ℂ (ρ (w ^ n.factorial)) :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hμ)
    rw [map_pow, spectrum.map_pow_of_pos _ (Nat.factorial_pos n)] at h1
    obtain ⟨ν, hν, rfl⟩ := h1
    exact pow_factorial_eq_one_of_mem_spectrum hK ρ hρ hw hν
  have htr : M.trace = n := by
    have h1 := Matrix.trace_eq_sum_roots_charpoly (ρ (w ^ n.factorial))
    rw [Multiset.eq_replicate_of_mem hroots, Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      hMρ] at h1
    have h2 : ((M.trace : ℝ) : ℂ) = n := by
      rw [← h1]
      simp [Matrix.trace]
    exact_mod_cast h2
  have horth : Mᵀ * M = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (ψ (w ^ n.factorial)).2
    simpa only [Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have h3 : ((M - 1)ᴴ * (M - 1)).trace = 0 := by
    have h4 : (M - 1)ᴴ * (M - 1) = 1 + 1 - Mᵀ - M := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
        sub_mul, mul_sub, mul_sub, horth]
      simp only [mul_one, one_mul]
      abel
    rw [h4]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Matrix.trace_transpose, htr,
      Fintype.card_fin]
    ring
  have h5 : M - 1 = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h3
  exact Subtype.ext (sub_eq_zero.1 h5)

end TopComb
