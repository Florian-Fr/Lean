module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TopComb.Manifold.RegularLevel
public import StiefelBU.Restricted

@[expose] public section

/-!
# The restricted frame space is a submanifold of codimension `k.choose 2`

Before Corollary 3.5 of arXiv:1902.00935 the paper asserts that the restricted frame space
`M ⊆ S^(n-k) × ⋯ × S^(n-1)` of pairwise orthogonal unit vectors is a `(ℤ/2)^k`-invariant
submanifold of the Stiefel manifold `V_{n,k}` of codimension `k.choose 2`.

Both spaces are regular level sets in the space `(ℝⁿ)ᵏ` of `k`-tuples of vectors:
`V_{n,k}` of the Gram map `x ↦ (⟪x_i, x_j⟫)_{i ≤ j}` (`isRegularLevel_gramMap`), and `M` of the
Gram map together with the coordinates `t ≥ n - k + j + 1` of vector `j`, which is the map `h` in
the proof of Corollary 3.5 (`isRegularLevel_restrictedMap`). At an orthonormal frame a preimage of
a Gram direction `w` is the triangular combination `v_j = ∑_{i<j} w_{ij} x_i + w_{jj}/2 x_j`; its
vector `j` lies in the span of the vectors `i ≤ j`, so it has no component in the vanishing
coordinates when the frame lies in `M`. The level sets have dimensions
`k * n - (k + 1).choose 2` and `k * (n - k)`, which differ by `k.choose 2`
(`finrank_sub_gramIndex`, `finrank_sub_restrictedIndex`, `restricted_dim_add_choose`), and the
inclusion of `M` in `V_{n,k}` is a topological embedding and a `C^∞` immersion
(`isEmbedding_restrictedInclusion`, `contMDiff_restrictedInclusion`,
`injective_mfderiv_restrictedInclusion`). The `(ℤ/2)^k`-invariance of `M` is
`restrictedFrameSet_negAt`. The level sets are homeomorphic to the Stiefel manifold
and to the restricted frame space of `Restricted.lean` (`stiefelHomeomorph`,
`restrictedHomeomorph`).
-/

noncomputable section

open Set Function Module TopComb TopComb.Manifold
open scoped ContDiff Manifold InnerProductSpace RealInnerProductSpace

namespace StiefelBU

/-- `k`-tuples of vectors of `ℝⁿ`, with the inner product of `(ℝⁿ)ᵏ`. -/
abbrev FrameSpace (k n : ℕ) := PiLp 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin n))

/-- Index pairs `i ≤ j` of the Gram matrix. -/
abbrev GramIndex (k : ℕ) := {p : Fin k × Fin k // p.1 ≤ p.2}

/-- The coordinates `t ≥ n - k + j + 1` of vector `j`, which vanish on the restricted frame
space. -/
abbrev VanishIndex (k n : ℕ) := {q : Fin k × Fin n // n - k + q.1.val + 1 ≤ q.2.val}

/-- The Gram map `x ↦ (⟪x_i, x_j⟫)_{i ≤ j}`. -/
def gramMap (k n : ℕ) (x : FrameSpace k n) : EuclideanSpace ℝ (GramIndex k) :=
  WithLp.toLp 2 fun p => ⟪x p.1.1, x p.1.2⟫

/-- The Gram matrix of an orthonormal frame. -/
def gramTarget (k : ℕ) : EuclideanSpace ℝ (GramIndex k) :=
  WithLp.toLp 2 fun p => if p.1.1 = p.1.2 then 1 else 0

/-- The Gram map together with the coordinates that vanish on the restricted frame space (the map
`h` in the proof of Corollary 3.5). -/
def restrictedMap (k n : ℕ) (x : FrameSpace k n) :
    EuclideanSpace ℝ (GramIndex k ⊕ VanishIndex k n) :=
  WithLp.toLp 2 (Sum.elim (fun p => ⟪x p.1.1, x p.1.2⟫) fun q => x q.1.1 q.1.2)

/-- The value of `restrictedMap` on the restricted frame space. -/
def restrictedTarget (k n : ℕ) : EuclideanSpace ℝ (GramIndex k ⊕ VanishIndex k n) :=
  WithLp.toLp 2 (Sum.elim (fun p => if p.1.1 = p.1.2 then 1 else 0) fun _ => 0)

theorem gramMap_apply (k n : ℕ) (x : FrameSpace k n) (p : GramIndex k) :
    gramMap k n x p = ⟪x p.1.1, x p.1.2⟫ := rfl

theorem restrictedMap_inl (k n : ℕ) (x : FrameSpace k n) (p : GramIndex k) :
    restrictedMap k n x (Sum.inl p) = ⟪x p.1.1, x p.1.2⟫ := rfl

theorem restrictedMap_inr (k n : ℕ) (x : FrameSpace k n) (q : VanishIndex k n) :
    restrictedMap k n x (Sum.inr q) = x q.1.1 q.1.2 := rfl

/-- Vector `j` of a `k`-tuple, as a continuous linear map. -/
def vecL (k n : ℕ) (j : Fin k) : FrameSpace k n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  PiLp.proj 2 (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) j

/-- Coordinate `t` of vector `j`, as a continuous linear functional. -/
def coordL (k n : ℕ) (j : Fin k) (t : Fin n) : FrameSpace k n →L[ℝ] ℝ :=
  (EuclideanSpace.proj t).comp (vecL k n j)

@[simp] theorem vecL_apply (k n : ℕ) (j : Fin k) (x : FrameSpace k n) : vecL k n j x = x j := rfl

@[simp] theorem coordL_apply (k n : ℕ) (j : Fin k) (t : Fin n) (x : FrameSpace k n) :
    coordL k n j t x = x j t := rfl

theorem contDiff_gramMap (k n : ℕ) : ContDiff ℝ ∞ (gramMap k n) :=
  (contDiff_piLp 2).2 fun p => (vecL k n p.1.1).contDiff.inner ℝ (vecL k n p.1.2).contDiff

theorem contDiff_restrictedMap (k n : ℕ) : ContDiff ℝ ∞ (restrictedMap k n) := by
  refine (contDiff_piLp 2).2 fun i => ?_
  rcases i with p | q
  · exact (vecL k n p.1.1).contDiff.inner ℝ (vecL k n p.1.2).contDiff
  · exact (coordL k n q.1.1 q.1.2).contDiff

variable {k n : ℕ}

/-- The derivative of the Gram map at `x` in direction `v`. -/
theorem fderiv_gramMap_apply (x v : FrameSpace k n) (p : GramIndex k) :
    fderiv ℝ (gramMap k n) x v p = ⟪x p.1.1, v p.1.2⟫ + ⟪v p.1.1, x p.1.2⟫ := by
  have hd : DifferentiableAt ℝ (gramMap k n) x :=
    (contDiff_gramMap k n).differentiable (by simp) x
  have h := hd.hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at h
  have h1 := hasFDerivWithinAt_univ.1 (h p)
  have h2 := h1.unique ((vecL k n p.1.1).hasFDerivAt.inner ℝ (vecL k n p.1.2).hasFDerivAt)
  have := congrArg (fun L => L v) h2
  simpa [fderivInnerCLM_apply] using this

/-- The derivative of `restrictedMap` at `x` in direction `v`, Gram coordinates. -/
theorem fderiv_restrictedMap_inl (x v : FrameSpace k n) (p : GramIndex k) :
    fderiv ℝ (restrictedMap k n) x v (Sum.inl p) = ⟪x p.1.1, v p.1.2⟫ + ⟪v p.1.1, x p.1.2⟫ := by
  have hd : DifferentiableAt ℝ (restrictedMap k n) x :=
    (contDiff_restrictedMap k n).differentiable (by simp) x
  have h := hd.hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at h
  have h1 := hasFDerivWithinAt_univ.1 (h (Sum.inl p))
  have h2 := h1.unique ((vecL k n p.1.1).hasFDerivAt.inner ℝ (vecL k n p.1.2).hasFDerivAt)
  have := congrArg (fun L => L v) h2
  simpa [fderivInnerCLM_apply] using this

/-- The derivative of `restrictedMap` at `x` in direction `v`, vanishing coordinates. -/
theorem fderiv_restrictedMap_inr (x v : FrameSpace k n) (q : VanishIndex k n) :
    fderiv ℝ (restrictedMap k n) x v (Sum.inr q) = v q.1.1 q.1.2 := by
  have hd : DifferentiableAt ℝ (restrictedMap k n) x :=
    (contDiff_restrictedMap k n).differentiable (by simp) x
  have h := hd.hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp] at h
  have h1 := hasFDerivWithinAt_univ.1 (h (Sum.inr q))
  have h2 := h1.unique (coordL k n q.1.1 q.1.2).hasFDerivAt
  have := congrArg (fun L => L v) h2
  simpa using this

/-- On the level set of the Gram map the vectors are orthonormal. -/
theorem inner_eq_of_gramMap_eq {x : FrameSpace k n} (hx : gramMap k n x = gramTarget k)
    (i j : Fin k) : ⟪x i, x j⟫ = if i = j then 1 else 0 := by
  rcases le_total i j with h | h
  · simpa [gramMap, gramTarget] using congrArg (fun y => y ⟨(i, j), h⟩) hx
  · have := congrArg (fun y => y ⟨(j, i), h⟩) hx
    simp only [gramMap, gramTarget, PiLp.toLp_apply] at this
    rw [real_inner_comm, this]
    simp [eq_comm]

/-- Coefficients of the triangular solution of `DΦ(x) v = w`. -/
def triCoeff (w : EuclideanSpace ℝ (GramIndex k)) (i j : Fin k) : ℝ :=
  if h : i < j then w ⟨(i, j), h.le⟩ else if h' : i = j then w ⟨(i, j), h'.le⟩ / 2 else 0

/-- The triangular solution: vector `j` is a combination of the vectors `i ≤ j` of `x`. -/
def triSolution (x : FrameSpace k n) (w : EuclideanSpace ℝ (GramIndex k)) : FrameSpace k n :=
  WithLp.toLp 2 fun j => ∑ i, triCoeff w i j • x i

theorem inner_triSolution {x : FrameSpace k n} (hx : gramMap k n x = gramTarget k)
    (w : EuclideanSpace ℝ (GramIndex k)) (a b : Fin k) :
    ⟪x a, triSolution x w b⟫ = triCoeff w a b := by
  simp [triSolution, inner_sum, inner_smul_right, inner_eq_of_gramMap_eq hx]

theorem triSolution_inner {x : FrameSpace k n} (hx : gramMap k n x = gramTarget k)
    (w : EuclideanSpace ℝ (GramIndex k)) (a b : Fin k) :
    ⟪triSolution x w a, x b⟫ = triCoeff w b a := by
  rw [real_inner_comm, inner_triSolution hx]

theorem gram_triSolution {x : FrameSpace k n} (hx : gramMap k n x = gramTarget k)
    (w : EuclideanSpace ℝ (GramIndex k)) (p : GramIndex k) :
    ⟪x p.1.1, triSolution x w p.1.2⟫ + ⟪triSolution x w p.1.1, x p.1.2⟫ = w p := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  dsimp only at hab ⊢
  rw [inner_triSolution hx, triSolution_inner hx]
  rcases hab.lt_or_eq with h | rfl
  · simp [triCoeff, h, not_lt.2 h.le, h.ne']
  · simp [triCoeff]

/-- **The Stiefel manifold is a regular level set** of the Gram map. -/
theorem isRegularLevel_gramMap (k n : ℕ) : IsRegularLevel (gramMap k n) (gramTarget k) := by
  refine ⟨contDiff_gramMap k n, fun x hx w => ⟨triSolution x w, ?_⟩⟩
  ext p
  rw [fderiv_gramMap_apply, gram_triSolution hx]

/-- The level set of `restrictedMap` consists of the orthonormal frames whose coordinates in
`VanishIndex` vanish. -/
theorem restrictedMap_eq_iff (x : FrameSpace k n) :
    restrictedMap k n x = restrictedTarget k n ↔
      gramMap k n x = gramTarget k ∧ ∀ q : VanishIndex k n, x q.1.1 q.1.2 = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun q => ?_⟩
    · ext p
      simpa [restrictedMap, restrictedTarget, gramMap, gramTarget] using
        congrArg (fun y => y (Sum.inl p)) h
    · simpa [restrictedMap, restrictedTarget] using congrArg (fun y => y (Sum.inr q)) h
  · rintro ⟨h1, h2⟩
    ext (p | q)
    · simpa [restrictedMap, restrictedTarget, gramMap, gramTarget] using congrArg (fun y => y p) h1
    · simpa [restrictedMap, restrictedTarget] using h2 q

/-- The part of a solution supported on the vanishing coordinates. -/
def vanishPart (w : EuclideanSpace ℝ (VanishIndex k n)) : FrameSpace k n :=
  WithLp.toLp 2 fun j => WithLp.toLp 2 fun t =>
    if h : n - k + j.val + 1 ≤ t.val then w ⟨(j, t), h⟩ else 0

/-- The Gram coordinates of the derivative. -/
def gramDeriv (x v : FrameSpace k n) : EuclideanSpace ℝ (GramIndex k) :=
  WithLp.toLp 2 fun p => ⟪x p.1.1, v p.1.2⟫ + ⟪v p.1.1, x p.1.2⟫

/-- **The restricted frame space is a regular level set** of the Gram map together with the
coordinates that vanish on it. -/
theorem isRegularLevel_restrictedMap (k n : ℕ) :
    IsRegularLevel (restrictedMap k n) (restrictedTarget k n) := by
  refine ⟨contDiff_restrictedMap k n, fun x hx w => ?_⟩
  obtain ⟨hg, hv⟩ := (restrictedMap_eq_iff x).1 hx
  let w₁ : EuclideanSpace ℝ (GramIndex k) := WithLp.toLp 2 fun p => w (Sum.inl p)
  let w₂ : EuclideanSpace ℝ (VanishIndex k n) := WithLp.toLp 2 fun q => w (Sum.inr q)
  let u := vanishPart w₂
  set W := w₁ - gramDeriv x u with hW
  refine ⟨u + triSolution x W, ?_⟩
  ext (p | q)
  · rw [fderiv_restrictedMap_inl]
    have h := gram_triSolution hg W p
    have hp : W p = w (Sum.inl p) - (⟪x p.1.1, u p.1.2⟫ + ⟪u p.1.1, x p.1.2⟫) := rfl
    simp only [PiLp.add_apply, inner_add_right, inner_add_left]
    linarith
  · rw [fderiv_restrictedMap_inr]
    obtain ⟨⟨j, t⟩, hjt⟩ := q
    have hsum : (triSolution x W j) t = 0 := by
      simp only [triSolution, PiLp.toLp_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i ≤ j
      · have hi : n - k + i.val + 1 ≤ t.val := le_trans (by simp only at hjt ⊢; omega) hjt
        rw [hv ⟨(i, t), hi⟩, mul_zero]
      · have : triCoeff (w₁ - gramDeriv x u) i j = 0 := by
          simp only [triCoeff]
          rw [dite_eq_right (fun h => hij h.le), dite_eq_right (fun h => hij h.le)]
        rw [this, zero_mul]
    simp only [PiLp.add_apply, hsum, add_zero]
    have hjt' : n - k + j.val < t.val := by simp only at hjt; omega
    simp [u, vanishPart, w₂, hjt']

/-! ### Dimensions -/

/-- Strictly increasing index pairs. -/
def vanishEquiv (hk : k ≤ n) : VanishIndex k n ≃ {p : Fin k × Fin k // p.1 < p.2} where
  toFun q := ⟨(q.1.1, ⟨q.1.2.val - (n - k), by have := q.1.2.isLt; omega⟩), by
    have := q.2
    simp only [Fin.lt_def] at this ⊢
    omega⟩
  invFun p := ⟨(p.1.1, ⟨n - k + p.1.2.val, by have := p.1.2.isLt; omega⟩), by
    have := p.2
    simp only [Fin.lt_def] at this ⊢
    omega⟩
  left_inv q := by
    obtain ⟨⟨j, t⟩, h⟩ := q
    simp only at h
    ext
    · simp
    · simp
      omega
  right_inv p := by
    obtain ⟨⟨i, j⟩, h⟩ := p
    ext <;> simp

theorem succ_choose_two (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]

theorem card_gramIndex (k : ℕ) : Fintype.card (GramIndex k) = k + k.choose 2 := by
  rw [← Fintype.card_congr Sym2.sortEquiv, Sym2.card, Fintype.card_fin, succ_choose_two]

theorem card_vanishIndex (hk : k ≤ n) : Fintype.card (VanishIndex k n) = k.choose 2 := by
  rw [Fintype.card_congr (vanishEquiv hk), Fintype.card_subtype,
    Fintype.card_product_filter_lt, Fintype.card_fin]

theorem two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_choose_two]
    nlinarith [ih]

theorem finrank_frameSpace (k n : ℕ) : finrank ℝ (FrameSpace k n) = k * n := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin k → EuclideanSpace ℝ (Fin n))).finrank_eq,
    Module.finrank_pi_fintype]
  simp

/-- The dimension of the Stiefel manifold as a regular level set:
`dim V_{n,k} = k * n - (k + 1).choose 2`. -/
theorem finrank_sub_gramIndex (k n : ℕ) :
    finrank ℝ (FrameSpace k n) - finrank ℝ (EuclideanSpace ℝ (GramIndex k)) =
      k * n - (k + 1).choose 2 := by
  rw [finrank_frameSpace, finrank_euclideanSpace, card_gramIndex, succ_choose_two]

/-- The dimension of the restricted frame space as a regular level set: `dim M = k * (n - k)`, the
dimension of the target of Corollary 3.5. -/
theorem finrank_sub_restrictedIndex (hk : k ≤ n) :
    finrank ℝ (FrameSpace k n) - finrank ℝ (EuclideanSpace ℝ (GramIndex k ⊕ VanishIndex k n)) =
      k * (n - k) := by
  rw [finrank_frameSpace, finrank_euclideanSpace, Fintype.card_sum, card_gramIndex,
    card_vanishIndex hk, Nat.mul_sub]
  have := two_mul_choose_two_add k
  omega

/-- **Codimension `k.choose 2`.** The dimension of the restricted frame space plus `k.choose 2`
is the dimension of the Stiefel manifold. -/
theorem restricted_dim_add_choose (hk : k ≤ n) :
    k * (n - k) + k.choose 2 = k * n - (k + 1).choose 2 := by
  have h1 := two_mul_choose_two_add k
  have h2 : k * k ≤ k * n := Nat.mul_le_mul_left k hk
  rw [succ_choose_two, Nat.mul_sub]
  omega

/-! ### The inclusion of the restricted frame space -/

theorem gramMap_eq_of_restrictedMap_eq {x : FrameSpace k n}
    (hx : restrictedMap k n x = restrictedTarget k n) : gramMap k n x = gramTarget k :=
  ((restrictedMap_eq_iff x).1 hx).1

/-- The inclusion of the restricted frame space in the Stiefel manifold, as level sets. -/
def restrictedInclusion (k n : ℕ) :
    {x | restrictedMap k n x = restrictedTarget k n} → {x | gramMap k n x = gramTarget k} :=
  fun z => ⟨z.1, gramMap_eq_of_restrictedMap_eq z.2⟩

/-- The inclusion of the restricted frame space in the Stiefel manifold is `C^∞`. -/
theorem contMDiff_restrictedInclusion (k n : ℕ) {dV dM : ℕ}
    (hdV : finrank ℝ (FrameSpace k n) - finrank ℝ (EuclideanSpace ℝ (GramIndex k)) = dV)
    (hdM : finrank ℝ (FrameSpace k n) -
      finrank ℝ (EuclideanSpace ℝ (GramIndex k ⊕ VanishIndex k n)) = dM) :
    letI := (isRegularLevel_gramMap k n).chartedSpace dV hdV
    letI := (isRegularLevel_restrictedMap k n).chartedSpace dM hdM
    ContMDiff 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, Fin dV → ℝ) ∞ (restrictedInclusion k n) := by
  let _ := (isRegularLevel_restrictedMap k n).chartedSpace dM hdM
  exact (isRegularLevel_gramMap k n).contMDiff_codRestrict dV hdV
    ((isRegularLevel_restrictedMap k n).contMDiff_coe dM hdM)
    (fun z => gramMap_eq_of_restrictedMap_eq z.2)

/-- **The inclusion of the restricted frame space in the Stiefel manifold is an immersion.** -/
theorem injective_mfderiv_restrictedInclusion (k n : ℕ) {dV dM : ℕ}
    (hdV : finrank ℝ (FrameSpace k n) - finrank ℝ (EuclideanSpace ℝ (GramIndex k)) = dV)
    (hdM : finrank ℝ (FrameSpace k n) -
      finrank ℝ (EuclideanSpace ℝ (GramIndex k ⊕ VanishIndex k n)) = dM)
    (z : {x | restrictedMap k n x = restrictedTarget k n}) :
    letI := (isRegularLevel_gramMap k n).chartedSpace dV hdV
    letI := (isRegularLevel_restrictedMap k n).chartedSpace dM hdM
    Injective (mfderiv 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, Fin dV → ℝ) (restrictedInclusion k n) z) := by
  let _ := (isRegularLevel_gramMap k n).chartedSpace dV hdV
  let _ := (isRegularLevel_restrictedMap k n).chartedSpace dM hdM
  have hinc := contMDiff_restrictedInclusion k n hdV hdM
  have hcoe := (isRegularLevel_gramMap k n).contMDiff_coe dV hdV
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin dM → ℝ)) (I' := 𝓘(ℝ, Fin dV → ℝ))
    (I'' := 𝓘(ℝ, FrameSpace k n)) z (hcoe.mdifferentiableAt (by simp))
    (hinc.mdifferentiableAt (by simp))
  have hM := ((isRegularLevel_restrictedMap k n).injective_tangentMap_and_range dM hdM z).1
  have hval : (Subtype.val : {x | gramMap k n x = gramTarget k} → FrameSpace k n) ∘
      restrictedInclusion k n = Subtype.val := rfl
  rw [hval] at hcomp
  change Injective (mfderiv 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, FrameSpace k n) Subtype.val z) at hM
  rw [hcomp] at hM
  exact Injective.of_comp hM

/-- The inclusion of the restricted frame space in the Stiefel manifold is a topological
embedding. -/
theorem isEmbedding_restrictedInclusion (k n : ℕ) :
    Topology.IsEmbedding (restrictedInclusion k n) :=
  (Topology.IsEmbedding.of_comp_iff Topology.IsEmbedding.subtypeVal).1
    Topology.IsEmbedding.subtypeVal

/-! ### Comparison with the Stiefel manifold and the restricted frame space -/

/-- `k`-tuples of coordinate vectors as elements of `(ℝⁿ)ᵏ`. -/
def frameEquiv (k n : ℕ) : (Fin k → Fin n → ℝ) ≃L[ℝ] FrameSpace k n :=
  ((LinearEquiv.piCongrRight fun _ : Fin k => (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).trans
    (WithLp.linearEquiv 2 ℝ (Fin k → EuclideanSpace ℝ (Fin n))).symm).toContinuousLinearEquiv

theorem frameEquiv_apply (f : Fin k → Fin n → ℝ) (j : Fin k) (t : Fin n) :
    frameEquiv k n f j t = f j t := rfl

theorem orthonormal_iff_gramMap_eq (f : Fin k → Fin n → ℝ) :
    Orthonormal ℝ (fun i => (WithLp.toLp 2 (f i) : EuclideanSpace ℝ (Fin n))) ↔
      gramMap k n (frameEquiv k n f) = gramTarget k := by
  classical
  rw [orthonormal_iff_ite]
  constructor
  · intro h
    ext p
    exact h p.1.1 p.1.2
  · intro h i j
    exact inner_eq_of_gramMap_eq h i j

/-- The Stiefel manifold `V_{n,k}` is homeomorphic to the level set of the Gram map. -/
def stiefelHomeomorph (k n : ℕ) : Z2.Stiefel k n ≃ₜ {x | gramMap k n x = gramTarget k} :=
  (frameEquiv k n).toHomeomorph.subtype fun f => orthonormal_iff_gramMap_eq f

theorem stiefelHomeomorph_apply (f : Z2.Stiefel k n) (j : Fin k) (t : Fin n) :
    (stiefelHomeomorph k n f).1 j t = f.vec j t := rfl

/-- A frame lies in the restricted frame space exactly when its image lies in the level set of
`restrictedMap`. -/
theorem mem_restrictedFrameSet_iff (f : Z2.Stiefel k n) :
    f ∈ restrictedFrameSet k n ↔
      restrictedMap k n (stiefelHomeomorph k n f).1 = restrictedTarget k n := by
  rw [restrictedMap_eq_iff]
  refine ⟨fun hf => ⟨(stiefelHomeomorph k n f).2, fun q => hf q.1.1 q.1.2 q.2⟩, ?_⟩
  rintro ⟨-, h⟩ j t ht
  exact h ⟨(j, t), ht⟩

/-- The restricted frame space `M` of Corollary 3.5 is homeomorphic to the level set of
`restrictedMap`. -/
def restrictedHomeomorph (k n : ℕ) :
    RestrictedFrame k n ≃ₜ {x | restrictedMap k n x = restrictedTarget k n} where
  toFun f := ⟨(stiefelHomeomorph k n f.1).1, (mem_restrictedFrameSet_iff f.1).1 f.2⟩
  invFun y := ⟨(stiefelHomeomorph k n).symm ⟨y.1, gramMap_eq_of_restrictedMap_eq y.2⟩, by
    rw [mem_restrictedFrameSet_iff, Homeomorph.apply_symm_apply]
    exact y.2⟩
  left_inv f := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  continuous_toFun := ((continuous_subtype_val.comp
    ((stiefelHomeomorph k n).continuous.comp continuous_subtype_val)).subtype_mk _)
  continuous_invFun := (((stiefelHomeomorph k n).symm.continuous.comp
    ((continuous_subtype_val).subtype_mk _)).subtype_mk _)

/-- Under the two homeomorphisms, the inclusion of `M` in `V_{n,k}` is the inclusion of level
sets. -/
theorem restrictedInclusion_restrictedHomeomorph (f : RestrictedFrame k n) :
    restrictedInclusion k n (restrictedHomeomorph k n f) = stiefelHomeomorph k n f.1 := rfl

/-- **The assertion before Corollary 3.5 of arXiv:1902.00935.** For `k ≤ n`, the restricted frame
space `M` (a regular level set of dimension `k * (n - k)`) is a submanifold of the Stiefel
manifold `V_{n,k}` (a regular level set of dimension `k * n - (k + 1).choose 2`) of codimension
`k.choose 2`: the dimensions differ by `k.choose 2`, and the inclusion is a topological embedding
and a `C^∞` immersion. -/
theorem restricted_submanifold_codimension (hk : k ≤ n) :
    k * (n - k) + k.choose 2 = k * n - (k + 1).choose 2 ∧
    Topology.IsEmbedding (restrictedInclusion k n) ∧
    letI := (isRegularLevel_gramMap k n).chartedSpace _ (finrank_sub_gramIndex k n)
    letI := (isRegularLevel_restrictedMap k n).chartedSpace _ (finrank_sub_restrictedIndex hk)
    ContMDiff 𝓘(ℝ, Fin (k * (n - k)) → ℝ) 𝓘(ℝ, Fin (k * n - (k + 1).choose 2) → ℝ) ∞
        (restrictedInclusion k n) ∧
      ∀ z, Injective (mfderiv 𝓘(ℝ, Fin (k * (n - k)) → ℝ)
        𝓘(ℝ, Fin (k * n - (k + 1).choose 2) → ℝ) (restrictedInclusion k n) z) :=
  ⟨restricted_dim_add_choose hk, isEmbedding_restrictedInclusion k n,
    contMDiff_restrictedInclusion k n (finrank_sub_gramIndex k n) (finrank_sub_restrictedIndex hk),
    injective_mfderiv_restrictedInclusion k n (finrank_sub_gramIndex k n)
      (finrank_sub_restrictedIndex hk)⟩

end StiefelBU
