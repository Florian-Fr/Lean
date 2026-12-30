module

public import TopComb.Laplacian.Cochains

/-!
# Weighted simplicial chains in orthonormal coordinates

The chain group indexed by `n` vertices is the ordinary chain group in degree `n - 1`.
For `n = 0` it is the zero space. The coordinate vectors are the normalized simplices
of Definition 2.7 of arXiv:2511.10749. On the original oriented simplices the boundary
is the alternating sum from `TopComb.SetChain.bdFace`, with the empty face excluded.
-/

@[expose] public section

noncomputable section

open Module TopComb.Laplacian

namespace TopComb.SimplicialResistance

variable {V : Type*} {K : Set (Finset V)}

open Classical in
/-- Extend weights on nonempty simplices to `FaceWeight` by assigning the empty face
weight one when it belongs to the complex. -/
def extendWeight (hK : IsLowerSet K) (w : Finset V → ℝ)
    (hw : ∀ s ∈ K, s.Nonempty → 0 < w s) : FaceWeight K where
  toFun s := if s ∈ K then if s.Nonempty then w s else 1 else 0
  isLowerSet' := hK
  pos' s hs := by
    rw [ite_eq_left hs]
    split
    · exact hw s hs ‹_›
    · exact one_pos
  zero' s hs := ite_eq_right hs

theorem extendWeight_apply (hK : IsLowerSet K) (w : Finset V → ℝ)
    (hw : ∀ s ∈ K, s.Nonempty → 0 < w s) {s : Finset V} (hs : s ∈ K) (hn : s.Nonempty) :
    extendWeight hK w hw s = w s := by
  simp [extendWeight, hs, hn]

variable [Fintype V]

open Classical in
/-- The nonempty faces of `K` with `n` vertices. -/
def faces (K : Set (Finset V)) (n : ℕ) : Finset (Finset V) :=
  Finset.univ.filter fun s => s ∈ K ∧ s.card = n ∧ s.Nonempty

theorem mem_faces {s : Finset V} {n : ℕ} :
    s ∈ faces K n ↔ s ∈ K ∧ s.card = n ∧ s.Nonempty := by
  classical
  simp [faces]

@[simp] theorem faces_zero (K : Set (Finset V)) : faces K 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨_, h, hn⟩ := mem_faces.mp hs
  exact (Finset.card_pos.mpr hn).ne' h

/-- Real chains in degree `n - 1` in the orthonormal coordinates of Definition 2.7
of arXiv:2511.10749. The argument `n` counts vertices. -/
abbrev Chains (K : Set (Finset V)) (n : ℕ) := EuclideanSpace ℝ (faces K n)

theorem finrank_chains (K : Set (Finset V)) (n : ℕ) :
    finrank ℝ (Chains K n) = (faces K n).card := by
  rw [finrank_euclideanSpace, Fintype.card_coe]

theorem finrank_chains_zero (K : Set (Finset V)) : finrank ℝ (Chains K 0) = 0 := by
  rw [finrank_chains, faces_zero, Finset.card_empty]

variable (W : FaceWeight K) {n : ℕ}

theorem weight_pos (s : faces K n) : 0 < W s.val := W.pos (mem_faces.mp s.property).1

/-- The original simplex in orthonormal coordinates. -/
def simplex (s : faces K n) : Chains K n :=
  (Real.sqrt (W s.val))⁻¹ • EuclideanSpace.basisFun (faces K n) ℝ s

/-- Definition 2.7 of arXiv:2511.10749. Multiplying each simplex by the square root of
its weight gives the orthonormal coordinate basis. -/
theorem normalize_simplex (s : faces K n) :
    Real.sqrt (W s.val) • simplex W s = EuclideanSpace.basisFun (faces K n) ℝ s := by
  rw [simplex, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (weight_pos W s)), one_smul]

variable [LinearOrder V]

/-- The chain inner product of §2.2 of arXiv:2511.10749 on the standard simplices. -/
theorem inner_simplex (s t : faces K n) :
    inner ℝ (simplex W s) (simplex W t) = if s = t then (W s.val)⁻¹ else 0 := by
  rw [simplex, simplex, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  split
  · subst t
    rw [mul_one, ← sq, inv_pow, Real.sq_sqrt (weight_pos W s).le]
  · rw [mul_zero, mul_zero]

/-- The matrix `W_{p-1}^{-1/2} B_p W_p^{1/2}` in §2.4 of arXiv:2511.10749. -/
def normalizedBoundary (p : ℕ) : Matrix (faces K p) (faces K (p + 1)) ℝ :=
  Matrix.of fun t s => (Real.sqrt (W t.val))⁻¹ * SetChain.bdFace ℝ s.val t.val *
    Real.sqrt (W s.val)

/-- The ordinary boundary in degree `p`, acting in orthonormal coordinates. -/
def boundary (p : ℕ) : Chains K (p + 1) →ₗ[ℝ] Chains K p :=
  Matrix.toEuclideanLin (normalizedBoundary W p)

/-- The degree-zero boundary has zero target, as in §9 of arXiv:2511.10749. -/
theorem boundary_zero : boundary W 0 = 0 := by
  ext x t
  obtain ⟨_, h, hn⟩ := mem_faces.mp t.property
  exact ((Finset.card_pos.mpr hn).ne' h).elim

theorem boundary_basis (p : ℕ) (s : faces K (p + 1)) (t : faces K p) :
    boundary W p (EuclideanSpace.basisFun _ ℝ s) t = normalizedBoundary W p t s := by
  rw [boundary, EuclideanSpace.basisFun_apply]
  change ((normalizedBoundary W p).mulVec (Pi.single s 1)) t = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- In the basis of oriented simplices the boundary has the usual incidence coefficients.
The vertex order supplies the orientation as in §2.2 of arXiv:2511.10749. -/
theorem boundary_simplex (p : ℕ) (s : faces K (p + 1)) :
    boundary W p (simplex W s) = ∑ t : faces K p, SetChain.bdFace ℝ s.val t.val • simplex W t := by
  rw [← (EuclideanSpace.basisFun (faces K p) ℝ).sum_repr (boundary W p (simplex W s))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [EuclideanSpace.basisFun_repr, simplex, map_smul, PiLp.smul_apply, smul_eq_mul,
    boundary_basis, normalizedBoundary, Matrix.of_apply, simplex, smul_smul]
  rw [mul_comm _ (Real.sqrt (W s.val)), ← mul_assoc,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (weight_pos W s)), one_mul, mul_comm]

end TopComb.SimplicialResistance
