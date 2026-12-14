module

public import TopComb.Adams.Hopf
public import TopComb.Adams.Arithmetic

@[expose] public section

/-!
# Odd families of invertible matrices from bilinear maps and odd frames

Constructions of odd continuous families `S^{q-1} → GL_q` (`TopComb.Adams.OddGL`) used to deduce
the real division algebra theorem (Hopf; Bott–Milnor; Kervaire) and the statement on odd tangent
frames of spheres from the theorem on odd families (Adams, *Vector fields on spheres*; Atiyah,
*K-Theory*, §2.7):

* `TopComb.Adams.OddGL.cast`: transport along equalities of the dimensions;
* `TopComb.Adams.OddGL.complexify`: a real odd family is a complex odd family;
* `TopComb.Adams.OddGL.toComplexOdd`: for even `q > 0`, an odd family `S^{q-1} → GL_q(ℝ)` gives
  an odd family `S^{2k+1} → GL_q(ℂ)`, `k = q/2 - 1`;
* `TopComb.Adams.OddGL.ofBilinear`: a bilinear map `ℝ^q × ℝ^q → ℝ^q` without zero divisors gives
  the odd family `u ↦ μ(u, ·)`;
* `TopComb.Adams.OddGL.ofFrame`: `n` odd and pointwise independent tangent vector fields on
  `Sⁿ` give the odd family `u ↦ [v₁(u) ⋯ vₙ(u) | u]` on `Sⁿ`.
-/

noncomputable section

namespace TopComb.Adams

open Examples Matrix

namespace OddGL

/-- Transport an odd family along equalities of the sphere dimension and the matrix size. -/
def cast {𝕜 : Type*} [Field 𝕜] [TopologicalSpace 𝕜] {k k' a a' : ℕ} (hk : k = k')
    (ha : a = a') (M : OddGL 𝕜 k a) : OddGL 𝕜 k' a' :=
  hk ▸ ha ▸ M

/-- The complexification of a real odd family of invertible matrices. -/
def complexify {k a : ℕ} (M : OddGL ℝ k a) : OddGL ℂ k a where
  toFun := ⟨fun u => (M.toFun u).map fun r : ℝ => (r : ℂ),
    M.toFun.continuous.matrix_map Complex.continuous_ofReal⟩
  det_ne_zero u := by
    change (Complex.ofRealHom.mapMatrix (M.toFun u)).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero Complex.ofRealHom).2 (M.det_ne_zero u)
  map_neg u := by
    change (M.toFun (-u)).map _ = -(M.toFun u).map _
    rw [M.map_neg, Matrix.map_neg _ Complex.ofReal_neg]

@[simp]
theorem complexify_toFun_apply {k a : ℕ} (M : OddGL ℝ k a) (u : Sphere k) :
    M.complexify.toFun u = (M.toFun u).map fun r : ℝ => (r : ℂ) := rfl

/-- For even `q > 0`, an odd family `S^{q-1} → GL_q(ℝ)` gives an odd family
`S^{2k+1} → GL_q(ℂ)` with `k = q/2 - 1`. -/
def toComplexOdd {q : ℕ} (hq : 0 < q) (he : Even q) (M : OddGL ℝ (q - 1) q) :
    OddGL ℂ (2 * (q / 2 - 1) + 1) q :=
  M.complexify.cast (sub_one_eq_two_mul_add_one hq he) rfl

/-- A bilinear map `μ : ℝ^q × ℝ^q → ℝ^q` without zero divisors gives the odd family
`u ↦ μ(u, ·)` on `S^{q-1}`. -/
def ofBilinear {q : ℕ} (hq : 0 < q) (μ : (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hμ : ∀ x y, μ x y = 0 → x = 0 ∨ y = 0) : OddGL ℝ (q - 1) q where
  toFun := ⟨fun u => LinearMap.toMatrix' (μ (sphereVec hq u)),
    (LinearMap.continuous_of_finiteDimensional
      ((LinearMap.toMatrix' : _ ≃ₗ[ℝ] Matrix (Fin q) (Fin q) ℝ).toLinearMap ∘ₗ μ)).comp
      (continuous_sphereVec hq)⟩
  det_ne_zero u h := by
    obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h
    change LinearMap.toMatrix' _ *ᵥ v = 0 at hMv
    rw [LinearMap.toMatrix'_mulVec] at hMv
    rcases hμ _ _ hMv with h' | h'
    exacts [sphereVec_ne_zero hq u h', hv h']
  map_neg u := by
    change LinearMap.toMatrix' (μ (sphereVec hq (-u))) = -LinearMap.toMatrix' (μ (sphereVec hq u))
    rw [sphereVec_neg, _root_.map_neg, _root_.map_neg]

section Frame

variable {n : ℕ} (v : Fin n → C(Sphere n, EuclideanSpace ℝ (Fin (n + 1))))

/-- The columns `v₁(u), …, vₙ(u), u` of the frame matrix. -/
def frameCol (u : Sphere n) : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin (n + 1))) (fun i => v i u) u.1

@[simp]
theorem frameCol_castSucc (u : Sphere n) (i : Fin n) : frameCol v u i.castSucc = v i u := by
  simp [frameCol]

@[simp]
theorem frameCol_last (u : Sphere n) : frameCol v u (Fin.last n) = u.1 := by
  simp [frameCol]

theorem continuous_frameCol (c : Fin (n + 1)) : Continuous fun u => frameCol v u c := by
  induction c using Fin.lastCases with
  | last => simpa using continuous_subtype_val
  | cast i => simpa using (v i).continuous

/-- The matrix `[v₁(u) ⋯ vₙ(u) | u]` with the given columns. -/
def frameMatrix (u : Sphere n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.of fun c => WithLp.ofLp (frameCol v u c))ᵀ

@[simp]
theorem frameMatrix_apply (u : Sphere n) (r c : Fin (n + 1)) :
    frameMatrix v u r c = WithLp.ofLp (frameCol v u c) r := rfl

theorem frameMatrix_mulVec (u : Sphere n) (x : Fin (n + 1) → ℝ) :
    frameMatrix v u *ᵥ x = WithLp.ofLp (∑ c, x c • frameCol v u c) := by
  rw [frameMatrix, mulVec_transpose, vecMul_eq_sum, ← WithLp.coe_linearEquiv 2 ℝ, map_sum]
  simp only [map_smul]
  rfl

variable {v}

/-- `n` odd and pointwise linearly independent tangent vector fields on `Sⁿ` give the odd family
`u ↦ [v₁(u) ⋯ vₙ(u) | u]`. -/
def ofFrame (htan : ∀ i u, inner ℝ (v i u) u.1 = 0) (hodd : ∀ i u, v i (-u) = -v i u)
    (hind : ∀ u, LinearIndependent ℝ fun i => v i u) : OddGL ℝ n (n + 1) where
  toFun := ⟨frameMatrix v, continuous_matrix fun r c =>
    (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_frameCol v c))⟩
  det_ne_zero u h := by
    obtain ⟨x, hx, hMx⟩ := exists_mulVec_eq_zero_iff.2 h
    change frameMatrix v u *ᵥ x = 0 at hMx
    rw [frameMatrix_mulVec] at hMx
    have hw : ∑ c, x c • frameCol v u c = 0 := by
      simpa using congrArg (WithLp.toLp 2) hMx
    rw [Fin.sum_univ_castSucc] at hw
    simp only [frameCol_castSucc, frameCol_last] at hw
    have hlast : x (Fin.last n) = 0 := by
      have h0 := congrArg (fun w => inner ℝ w u.1) hw
      simp only [inner_add_left, sum_inner, inner_smul_left, htan, mul_zero,
        Finset.sum_const_zero, zero_add, inner_zero_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, one_pow, mul_one] at h0
      simpa using h0
    rw [hlast, zero_smul, add_zero] at hw
    have hcast := Fintype.linearIndependent_iff.1 (hind u) _ hw
    apply hx
    funext c
    induction c using Fin.lastCases with
    | last => exact hlast
    | cast i => exact hcast i
  map_neg u := by
    ext r c
    change frameMatrix v (-u) r c = -frameMatrix v u r c
    induction c using Fin.lastCases with
    | last => simp
    | cast i => simp [hodd]

theorem ofFrame_apply (htan : ∀ i u, inner ℝ (v i u) u.1 = 0) (hodd : ∀ i u, v i (-u) = -v i u)
    (hind : ∀ u, LinearIndependent ℝ fun i => v i u) (u : Sphere n) :
    (ofFrame htan hodd hind).toFun u = frameMatrix v u := rfl

end Frame

end OddGL

end TopComb.Adams
