module

public import TopComb.Laplacian.DirectSumSpectrum
public import TopComb.Laplacian.FaceLinks

/-!
# Garland's method for all eigenvalues

Let `W` be a positive weight on the faces of a finite complex `S`, let `L_k(S; W)` be the weighted
Laplacian in degree `k`, and let `0 ≤ ℓ < k`. For a face `η` of dimension `ℓ` the link of `η` has
the weight `W.link η`, `τ ↦ W (τ ∪ η)`. The `i`-th eigenvalues of `L_k(S; W)` and of the direct sum
of the Laplacians of the links in degree `k - ℓ - 1` satisfy, in increasing order,

`(k - ℓ) λ_i(L_k(S; W)) ≥ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η; W.link η)) - (ℓ + 1) Δ_k(S; W)`

for all `i`, where `Δ_k(S; W)` is the maximum over the faces `σ` of dimension `k` of
`∑_v W (σ ∪ v) / W σ`. This is Theorem 4.1 of A. Lew, *An eigenvalue interlacing approach to
Garland's method* (arXiv:2508.17279). The bound for the smallest eigenvalue is due to H. Garland,
*p-adic curvature and the cohomology of discrete subgroups of p-adic groups*, Ann. of Math. 97
(1973).

* `finrank_cochain`: the dimension of the space of cochains is the number of faces;
* `localizeIsometry`: the family of the localizations of a cochain at the faces with `l` vertices,
  divided by `√C(k + 1, l)`, is a linear isometry into the orthogonal sum of the cochain spaces of
  the links;
* `inner_directSum_laplacian_localizeIsometry`: the quadratic form of the direct sum of the
  Laplacians of the links along this isometry;
* `maxUpDegree`, `minUpDegree`: the numbers `Δ_k(S; W)` and `δ_k(S; W)`;
* `sub_le_mul_increasingEigenvalues_laplacian`: **Garland's method for all eigenvalues**;
* `mul_eigenvalues_up_le`, `mul_eigenvalues_laplacian_le`: upper bounds for the up Laplacian
  (Proposition 4.7 there) and for the Laplacian;
* `finrank_redHom_le_sum_eigenvalueCount`: the bound for the Betti number by the number of small
  eigenvalues in the links (Corollary 4.2 there);
* `hasSpectralBound_of_links`, `hZero_of_links`: the bound for the smallest eigenvalue and the
  vanishing theorem.

Faces are counted by their number of vertices: the faces of dimension `k` have `k + 1` vertices,
and `Cochain W (k + 1)` is the space of cochains of degree `k`. The sums over all faces `η` of
dimension `ℓ` contain the faces whose link has dimension less than `k - ℓ - 1`; for these the
cochain space of the link is zero and there are no eigenvalues.

The proof follows the paper. The Laplacian of `S` is up to a diagonal operator the compression of
the direct sum of the Laplacians of the links along `localizeIsometry`, so the eigenvalues
interlace.
-/

@[expose] public section

noncomputable section

open Module Finset

namespace TopComb.Laplacian

open SetChain

variable {α : Type*} [LinearOrder α] [Fintype α] {S : Set (Finset α)}

/-! ### The number of faces -/

omit [LinearOrder α] in
/-- The dimension of the space of cochains on the faces with `n` vertices is the number of these
faces. -/
theorem finrank_cochain (W : FaceWeight S) (n : ℕ) :
    finrank ℝ (Cochain W n) = #(facesFin S n) := by
  classical
  let e : Cochain W n ≃ₗ[ℝ] (facesFin S n → ℝ) :=
    { toFun := fun φ s => φ s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => Cochain.mk (fun s => if h : s ∈ facesFin S n then f ⟨s, h⟩ else 0)
        fun s hs => dite_eq_right fun h => hs (mem_facesFin.1 h)
      left_inv := fun φ => Cochain.ext fun s h1 h2 =>
        dite_eq_left (mem_facesFin.2 ⟨h1, h2⟩)
      right_inv := fun f => funext fun s => dite_eq_left s.2 }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_coe]

/-! ### The isometry given by the localizations -/

variable (W : FaceWeight S) {k l m : ℕ}

/-- The orthogonal sum of the spaces of cochains on the faces with `m` vertices of the links of the
faces with `l` vertices. -/
abbrev LinkCochain (l m : ℕ) : Type _ :=
  PiLp 2 fun η : facesFin S l => Cochain (W.link η) m

omit [LinearOrder α] in
theorem card_of_facesFin (η : facesFin S l) : #(η : Finset α) = l := (mem_facesFin.1 η.2).2

/-- The family of the localizations at the faces with `l` vertices, divided by `√C(k + 1, l)`. -/
def localizeSum (hk : m + l = k + 1) : Cochain W (k + 1) →ₗ[ℝ] LinkCochain W l m :=
  (√((k + 1).choose l))⁻¹ • ((WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ
    LinearMap.pi fun η : facesFin S l => faceLocalize W hk (card_of_facesFin η))

variable {W}

theorem localizeSum_apply (hk : m + l = k + 1) (φ : Cochain W (k + 1)) (η : facesFin S l) :
    localizeSum W hk φ η =
      (√((k + 1).choose l))⁻¹ • faceLocalize W hk (card_of_facesFin η) φ := rfl

private theorem choose_pos_real (hk : m + l = k + 1) : (0 : ℝ) < (k + 1).choose l :=
  Nat.cast_pos.2 (Nat.choose_pos (by omega))

/-- Quadratic forms along `localizeSum`. -/
theorem inner_directSum_localizeSum (hk : m + l = k + 1)
    (T : ∀ η : facesFin S l, Cochain (W.link η) m →ₗ[ℝ] Cochain (W.link η) m)
    (φ : Cochain W (k + 1)) :
    ((k + 1).choose l : ℝ) *
      inner ℝ (directSum T (localizeSum W hk φ)) (localizeSum W hk φ) =
        ∑ η : facesFin S l, inner ℝ (T η (faceLocalize W hk (card_of_facesFin η) φ))
          (faceLocalize W hk (card_of_facesFin η) φ) := by
  have h0 := choose_pos_real hk
  rw [inner_directSum, mul_sum]
  refine sum_congr rfl fun η _ => ?_
  rw [localizeSum_apply, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← mul_assoc, mul_assoc _ _ (√_)⁻¹, ← mul_inv, Real.mul_self_sqrt h0.le,
    mul_inv_cancel₀ h0.ne', one_mul]

theorem norm_localizeSum (hk : m + l = k + 1) (φ : Cochain W (k + 1)) :
    ‖localizeSum W hk φ‖ = ‖φ‖ := by
  have h0 := choose_pos_real hk
  have h1 := inner_directSum_localizeSum hk (fun _ => LinearMap.id) φ
  rw [show directSum (fun η : facesFin S l => (LinearMap.id : Cochain (W.link η) m →ₗ[ℝ] _)) =
    LinearMap.id from rfl, LinearMap.id_apply, real_inner_self_eq_norm_sq] at h1
  simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq, Cochain.norm_sq_eq,
    coe_faceLocalize] at h1
  rw [sum_coe_sort (facesFin S l) (fun η => (W.link η).sqNorm (shuffleLocalize η φ)),
    sum_sqNorm_faceLocalize, ← Cochain.norm_sq_eq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mul_left_cancel₀ h0.ne' h1)

variable (W) in
/-- **The isometry given by the localizations**: a cochain `φ` of degree `k` is sent to the family
of the localizations `C(k + 1, l) ^ (-1/2) φ_η` at the faces `η` with `l` vertices. -/
def localizeIsometry (hk : m + l = k + 1) : Cochain W (k + 1) →ₗᵢ[ℝ] LinkCochain W l m where
  toLinearMap := localizeSum W hk
  norm_map' := norm_localizeSum hk

theorem localizeIsometry_apply (hk : m + l = k + 1) (φ : Cochain W (k + 1)) :
    localizeIsometry W hk φ = localizeSum W hk φ := rfl

/-- The number of faces with `k + 1` vertices is at most the sum of the numbers of faces with `m`
vertices in the links. -/
theorem finrank_cochain_le (W : FaceWeight S) (hk : m + l = k + 1) :
    finrank ℝ (Cochain W (k + 1)) ≤ finrank ℝ (LinkCochain W l m) :=
  finrank_le_of_isometry (localizeIsometry W hk)

/-! ### The quadratic forms of the Laplacians -/

private theorem mul_choose_eq (hk : m + l = k + 1) :
    ((k : ℝ) + 1) * k.choose l = m * (k + 1).choose l := by
  have h1 := Nat.choose_mul_succ_eq k l
  rw [show k + 1 - l = m by omega] at h1
  have h2 := congrArg (Nat.cast (R := ℝ)) h1
  push_cast at h2
  linarith

private theorem cast_degree_eq (hk : m + l = k + 1) : (m : ℝ) + l = k + 1 := by exact_mod_cast hk

/-- `(k + 1) ⟨(⨁_η δ* δ) φ', φ'⟩ = m ⟨δ* δ φ, φ⟩ + l ∑_σ deg(σ) φ(σ)²` for the image `φ'` of `φ`
under `localizeIsometry`. In terms of matrices this is Proposition 4.3 of arXiv:2508.17279. -/
theorem inner_directSum_up_localizeIsometry (hk : m + l = k + 1) (φ : Cochain W (k + 1)) :
    ((k : ℝ) + 1) * inner ℝ (directSum (fun η : facesFin S l => up (W.link η) m)
      (localizeIsometry W hk φ)) (localizeIsometry W hk φ) =
        m * inner ℝ (up W (k + 1) φ) φ + l * ∑ s, upDegree W s * φ s ^ 2 := by
  have h0 := choose_pos_real hk
  have h1 := inner_directSum_localizeSum hk (fun η : facesFin S l => up (W.link η) m) φ
  simp only [inner_up_self, coe_faceLocalize] at h1 ⊢
  rw [sum_coe_sort (facesFin S l) (fun η => (W.link η).sqNorm (cobd (shuffleLocalize η φ))),
    sum_sqNorm_cobd_faceLocalize] at h1
  refine mul_left_cancel₀ h0.ne' ?_
  rw [localizeIsometry_apply, mul_left_comm, h1]
  linear_combination (W.sqNorm (cobd φ) - ∑ s, upDegree W s * φ s ^ 2) * mul_choose_eq hk -
    ((k + 1).choose l : ℝ) * (∑ s, upDegree W s * φ s ^ 2) * cast_degree_eq hk

/-- `(k + 1) ⟨(⨁_η δ δ*) φ', φ'⟩ = m ⟨δ δ* φ, φ⟩` for the image `φ'` of `φ` under
`localizeIsometry`. In terms of matrices this is Proposition 4.4 of arXiv:2508.17279. -/
theorem inner_directSum_down_localizeIsometry (hk : m + l = k + 1) (φ : Cochain W (k + 1)) :
    ((k : ℝ) + 1) * inner ℝ (directSum (fun η : facesFin S l => down (W.link η) m)
      (localizeIsometry W hk φ)) (localizeIsometry W hk φ) =
        m * inner ℝ (down W (k + 1) φ) φ := by
  have h0 := choose_pos_real hk
  have h1 := inner_directSum_localizeSum hk (fun η : facesFin S l => down (W.link η) m) φ
  simp only [inner_down_self, coe_faceLocalize] at h1 ⊢
  rw [sum_coe_sort (facesFin S l)
    (fun η => (W.link η).sqNorm ((W.link η).adj (shuffleLocalize η φ))),
    sum_sqNorm_adj_faceLocalize] at h1
  refine mul_left_cancel₀ h0.ne' ?_
  rw [localizeIsometry_apply, mul_left_comm, h1]
  linear_combination W.sqNorm (W.adj φ) * mul_choose_eq hk

/-- `(k + 1) ⟨(⨁_η L_η) φ', φ'⟩ = m ⟨L φ, φ⟩ + l ∑_σ deg(σ) φ(σ)²` for the Laplacians `L_η` of the
links, the Laplacian `L` of the complex and the image `φ'` of `φ` under `localizeIsometry`. -/
theorem inner_directSum_laplacian_localizeIsometry (hk : m + l = k + 1) (φ : Cochain W (k + 1)) :
    ((k : ℝ) + 1) * inner ℝ (directSum (fun η : facesFin S l => laplacian (W.link η) m)
      (localizeIsometry W hk φ)) (localizeIsometry W hk φ) =
        m * inner ℝ (laplacian W (k + 1) φ) φ + l * ∑ s, upDegree W s * φ s ^ 2 := by
  have h1 : directSum (fun η : facesFin S l => laplacian (W.link η) m) =
      directSum (fun η : facesFin S l => down (W.link η) m) +
        directSum (fun η : facesFin S l => up (W.link η) m) := rfl
  rw [h1, laplacian, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_left,
    mul_add, inner_directSum_up_localizeIsometry, inner_directSum_down_localizeIsometry]
  ring

/-! ### Degrees -/

variable (W) in
/-- The maximum `Δ(S; W)` of `∑_v W (σ ∪ v) / W σ` over the faces `σ` with `n` vertices. It is `0`
if there is no such face. -/
def maxUpDegree (n : ℕ) : ℝ := ⨆ s : facesFin S n, upDegree W s / W s

variable (W) in
/-- The minimum `δ(S; W)` of `∑_v W (σ ∪ v) / W σ` over the faces `σ` with `n` vertices. It is `0`
if there is no such face. -/
def minUpDegree (n : ℕ) : ℝ := ⨅ s : facesFin S n, upDegree W s / W s

variable {n : ℕ}

theorem upDegree_le_maxUpDegree_mul {s : Finset α} (hs : s ∈ S) (hn : #s = n) :
    upDegree W s ≤ maxUpDegree W n * W s :=
  (div_le_iff₀ (W.pos hs)).1 (le_ciSup (f := fun s : facesFin S n => upDegree W s / W s)
    (Set.finite_range _).bddAbove ⟨s, mem_facesFin.2 ⟨hs, hn⟩⟩)

theorem minUpDegree_mul_le_upDegree {s : Finset α} (hs : s ∈ S) (hn : #s = n) :
    minUpDegree W n * W s ≤ upDegree W s :=
  (le_div_iff₀ (W.pos hs)).1 (ciInf_le (f := fun s : facesFin S n => upDegree W s / W s)
    (Set.finite_range _).bddBelow ⟨s, mem_facesFin.2 ⟨hs, hn⟩⟩)

private theorem sum_upDegree_mul_le {D : ℝ} (hD : ∀ s ∈ S, #s = n → upDegree W s ≤ D * W s)
    (φ : Cochain W n) : ∑ s, upDegree W s * φ s ^ 2 ≤ D * ‖φ‖ ^ 2 := by
  rw [Cochain.norm_sq_eq, FaceWeight.sqNorm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ S ∧ #s = n
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hD s hs.1 hs.2) (sq_nonneg _)
  · rw [φ.mem s hs]; simp

private theorem le_sum_upDegree_mul {D : ℝ} (hD : ∀ s ∈ S, #s = n → D * W s ≤ upDegree W s)
    (φ : Cochain W n) : D * ‖φ‖ ^ 2 ≤ ∑ s, upDegree W s * φ s ^ 2 := by
  rw [Cochain.norm_sq_eq, FaceWeight.sqNorm, mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases hs : s ∈ S ∧ #s = n
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hD s hs.1 hs.2) (sq_nonneg _)
  · rw [φ.mem s hs]; simp

/-! ### The inequalities for the eigenvalues -/

/-- The direct sum of the Laplacians of the links of the faces with `l` vertices, on the faces with
`m` vertices of the links. -/
def linkLaplacian (W : FaceWeight S) (l m : ℕ) : LinkCochain W l m →ₗ[ℝ] LinkCochain W l m :=
  directSum fun η : facesFin S l => laplacian (W.link η) m

/-- The direct sum of the up Laplacians of the links of the faces with `l` vertices, on the faces
with `m` vertices of the links. -/
def linkUp (W : FaceWeight S) (l m : ℕ) : LinkCochain W l m →ₗ[ℝ] LinkCochain W l m :=
  directSum fun η : facesFin S l => up (W.link η) m

theorem isSymmetric_linkLaplacian (W : FaceWeight S) (l m : ℕ) :
    (linkLaplacian W l m).IsSymmetric := isSymmetric_directSum fun _ => isSymmetric_laplacian _ _

theorem isSymmetric_linkUp (W : FaceWeight S) (l m : ℕ) : (linkUp W l m).IsSymmetric :=
  isSymmetric_directSum fun _ => isSymmetric_up _ _

/-- The inequality of `sub_le_mul_increasingEigenvalues_laplacian` for any upper bound `D` of the
degrees, and with the numbers `m = k - ℓ` and `l = ℓ + 1` of vertices. -/
theorem sub_le_mul_increasingEigenvalues_laplacian_of_le (hk : m + l = k + 1) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → upDegree W s ≤ D * W s) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    ((k : ℝ) + 1) * increasingEigenvalues (isSymmetric_linkLaplacian W l m)
      (Fin.castLE (finrank_cochain_le W hk) i) - l * D ≤
        m * increasingEigenvalues (isSymmetric_laplacian W (k + 1)) i := by
  have h := add_mul_increasingEigenvalues_le (isSymmetric_linkLaplacian W l m)
    (isSymmetric_laplacian W (k + 1)) (localizeIsometry W hk) (a := (k : ℝ) + 1) (b := m)
    (c := -(l * D)) (by positivity) (Nat.cast_nonneg m) (fun φ => by
      have h1 := mul_le_mul_of_nonneg_left (sum_upDegree_mul_le hD φ) (Nat.cast_nonneg (α := ℝ) l)
      rw [RCLike.re_to_real, RCLike.re_to_real, linkLaplacian,
        inner_directSum_laplacian_localizeIsometry]
      linarith) i
  linarith

/-- The inequality of `mul_eigenvalues_laplacian_le` for any lower bound `D` of the degrees, and
with the numbers `m = k - ℓ` and `l = ℓ + 1` of vertices. -/
theorem mul_eigenvalues_laplacian_le_of_le (hk : m + l = k + 1) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → D * W s ≤ upDegree W s) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    m * (isSymmetric_laplacian W (k + 1)).eigenvalues rfl i ≤
      ((k : ℝ) + 1) * (isSymmetric_linkLaplacian W l m).eigenvalues rfl
        (Fin.castLE (finrank_cochain_le W hk) i) - l * D := by
  have h := mul_eigenvalues_le_add_mul (isSymmetric_linkLaplacian W l m)
    (isSymmetric_laplacian W (k + 1)) (localizeIsometry W hk) (a := (k : ℝ) + 1) (b := m)
    (c := -(l * D)) (by positivity) (Nat.cast_nonneg m) (fun φ => by
      have h1 := mul_le_mul_of_nonneg_left (le_sum_upDegree_mul hD φ) (Nat.cast_nonneg (α := ℝ) l)
      rw [RCLike.re_to_real, RCLike.re_to_real, linkLaplacian,
        inner_directSum_laplacian_localizeIsometry]
      linarith) i
  linarith

/-- The inequality of `mul_eigenvalues_up_le` for any lower bound `D` of the degrees, and with the
numbers `m = k - ℓ` and `l = ℓ + 1` of vertices. -/
theorem mul_eigenvalues_up_le_of_le (hk : m + l = k + 1) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → D * W s ≤ upDegree W s) (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    m * (isSymmetric_up W (k + 1)).eigenvalues rfl i ≤
      ((k : ℝ) + 1) * (isSymmetric_linkUp W l m).eigenvalues rfl
        (Fin.castLE (finrank_cochain_le W hk) i) - l * D := by
  have h := mul_eigenvalues_le_add_mul (isSymmetric_linkUp W l m)
    (isSymmetric_up W (k + 1)) (localizeIsometry W hk) (a := (k : ℝ) + 1) (b := m)
    (c := -(l * D)) (by positivity) (Nat.cast_nonneg m) (fun φ => by
      have h1 := mul_le_mul_of_nonneg_left (le_sum_upDegree_mul hD φ) (Nat.cast_nonneg (α := ℝ) l)
      rw [RCLike.re_to_real, RCLike.re_to_real, linkUp, inner_directSum_up_localizeIsometry]
      linarith) i
  linarith

variable {ℓ : ℕ}

theorem sub_add_succ_eq (h : ℓ < k) : (k - ℓ) + (ℓ + 1) = k + 1 := by omega

/-- **Garland's method for all eigenvalues** (Theorem 4.1 of arXiv:2508.17279): let `W` be a
positive weight on the faces of a finite complex `S` and let `0 ≤ ℓ < k`. The eigenvalues in
increasing order satisfy
`(k - ℓ) λ_i(L_k(S; W)) ≥ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η; W.link η)) - (ℓ + 1) Δ_k(S; W)`
for all `i`, where `η` ranges over the faces of dimension `ℓ`. -/
theorem sub_le_mul_increasingEigenvalues_laplacian (W : FaceWeight S) (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    ((k : ℝ) + 1) * increasingEigenvalues (isSymmetric_linkLaplacian W (ℓ + 1) (k - ℓ))
      (Fin.castLE (finrank_cochain_le W (sub_add_succ_eq h)) i) -
        (ℓ + 1) * maxUpDegree W (k + 1) ≤
          (k - ℓ) * increasingEigenvalues (isSymmetric_laplacian W (k + 1)) i := by
  have h1 := sub_le_mul_increasingEigenvalues_laplacian_of_le (sub_add_succ_eq h)
    (fun s hs hc => upDegree_le_maxUpDegree_mul (W := W) hs hc) i
  rwa [Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at h1

/-- **The upper bound for the up Laplacian** (Proposition 4.7 of arXiv:2508.17279): for `0 ≤ ℓ < k`
the eigenvalues in decreasing order satisfy
`(k - ℓ) λ_i(L⁺_k(S; W)) ≤ (k + 1) λ_i(⨁_η L⁺_{k-ℓ-1}(lk η; W.link η)) - (ℓ + 1) δ_k(S; W)`. -/
theorem mul_eigenvalues_up_le (W : FaceWeight S) (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    (k - ℓ) * (isSymmetric_up W (k + 1)).eigenvalues rfl i ≤
      ((k : ℝ) + 1) * (isSymmetric_linkUp W (ℓ + 1) (k - ℓ)).eigenvalues rfl
        (Fin.castLE (finrank_cochain_le W (sub_add_succ_eq h)) i) -
          (ℓ + 1) * minUpDegree W (k + 1) := by
  have h1 := mul_eigenvalues_up_le_of_le (sub_add_succ_eq h)
    (fun s hs hc => minUpDegree_mul_le_upDegree (W := W) hs hc) i
  rwa [Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at h1

/-- The upper bound for the Laplacian: for `0 ≤ ℓ < k` the eigenvalues in decreasing order satisfy
`(k - ℓ) λ_i(L_k(S; W)) ≤ (k + 1) λ_i(⨁_η L_{k-ℓ-1}(lk η; W.link η)) - (ℓ + 1) δ_k(S; W)`. This is
the analogue of Proposition 4.7 of arXiv:2508.17279 for the total Laplacian. -/
theorem mul_eigenvalues_laplacian_le (W : FaceWeight S) (h : ℓ < k)
    (i : Fin (finrank ℝ (Cochain W (k + 1)))) :
    (k - ℓ) * (isSymmetric_laplacian W (k + 1)).eigenvalues rfl i ≤
      ((k : ℝ) + 1) * (isSymmetric_linkLaplacian W (ℓ + 1) (k - ℓ)).eigenvalues rfl
        (Fin.castLE (finrank_cochain_le W (sub_add_succ_eq h)) i) -
          (ℓ + 1) * minUpDegree W (k + 1) := by
  have h1 := mul_eigenvalues_laplacian_le_of_le (sub_add_succ_eq h)
    (fun s hs hc => minUpDegree_mul_le_upDegree (W := W) hs hc) i
  rwa [Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at h1

/-! ### Betti numbers -/

/-- The bound of `finrank_redHom_le_sum_eigenvalueCount` for any upper bound `D` of the degrees. -/
theorem finrank_redHom_le_sum_eigenvalueCount_of_le (h : ℓ < k) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → upDegree W s ≤ D * W s) :
    finrank ℝ (RedHom ℝ S k) ≤ ∑ η ∈ facesFin S (ℓ + 1),
      eigenvalueCount (laplacian (W.link η) (k - ℓ)) ((ℓ + 1) / (k + 1) * D) := by
  have hle := finrank_cochain_le W (sub_add_succ_eq h)
  rw [← sum_coe_sort, ← eigenvalueCount_directSum]
  change _ ≤ eigenvalueCount (linkLaplacian W (ℓ + 1) (k - ℓ)) _
  rw [← finrank_ker_laplacian W,
    finrank_ker_eq_card (isSymmetric_laplacian W (k + 1)),
    eigenvalueCount_eq_card (isSymmetric_linkLaplacian W (ℓ + 1) (k - ℓ)),
    ← card_map (Fin.castLEEmb hle)]
  refine card_le_card fun j hj => ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hj
  have h1 := sub_le_mul_increasingEigenvalues_laplacian_of_le (sub_add_succ_eq h) hD i
  rw [(mem_filter.1 hi).2, mul_zero] at h1
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have h2 : (0 : ℝ) < k + 1 := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  push_cast at h1
  exact (mul_comm _ _).trans_le (by linarith!)

/-- **The bound for the Betti numbers** (Corollary 4.2 of arXiv:2508.17279): for `0 ≤ ℓ < k` the
dimension of `H̃_k(S; ℝ)` is at most the sum over the faces `η` of dimension `ℓ` of the numbers of
eigenvalues `λ ≤ (ℓ + 1) / (k + 1) * Δ_k(S; W)` of the Laplacian of the link of `η` in degree
`k - ℓ - 1`. -/
theorem finrank_redHom_le_sum_eigenvalueCount (W : FaceWeight S) (h : ℓ < k) :
    finrank ℝ (RedHom ℝ S k) ≤ ∑ η ∈ facesFin S (ℓ + 1),
      eigenvalueCount (laplacian (W.link η) (k - ℓ))
        ((ℓ + 1) / (k + 1) * maxUpDegree W (k + 1)) :=
  finrank_redHom_le_sum_eigenvalueCount_of_le h fun _ => upDegree_le_maxUpDegree_mul

/-! ### The smallest eigenvalue -/

/-- The smallest eigenvalue: if all eigenvalues of the Laplacians in degree `k - ℓ - 1` of the links
of the faces of dimension `ℓ` are at least `μ`, and if `D` is an upper bound of the degrees, then
the eigenvalues `ν` of the Laplacian in degree `k` satisfy `(k + 1) μ - (ℓ + 1) D ≤ (k - ℓ) ν`. -/
theorem hasSpectralBound_of_links (h : ℓ < k) {D μ : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → upDegree W s ≤ D * W s)
    (hμ : ∀ η ∈ S, #η = ℓ + 1 → HasSpectralBound (W.link η) (k - ℓ) μ) :
    HasSpectralBound W (k + 1) (((k + 1) * μ - (ℓ + 1) * D) / (k - ℓ)) := by
  have h0 : (0 : ℝ) < k - ℓ := sub_pos.2 (Nat.cast_lt.2 h)
  have hk := sub_add_succ_eq h
  refine (forall_le_eigenvalue_iff (isSymmetric_laplacian W (k + 1))).2 fun φ => ?_
  have h1 := inner_directSum_laplacian_localizeIsometry hk φ
  have h2 : μ * ‖localizeIsometry W hk φ‖ ^ 2 ≤
      inner ℝ (directSum (fun η : facesFin S (ℓ + 1) => laplacian (W.link η) (k - ℓ))
        (localizeIsometry W hk φ)) (localizeIsometry W hk φ) := by
    rw [inner_directSum, PiLp.norm_sq_eq_of_L2, mul_sum]
    exact sum_le_sum fun η _ => (forall_le_eigenvalue_iff (isSymmetric_laplacian _ _)).1
      (hμ η (mem_facesFin.1 η.2).1 (mem_facesFin.1 η.2).2) _
  rw [LinearIsometry.norm_map] at h2
  have h3 := sum_upDegree_mul_le hD φ
  have h4 : (0 : ℝ) < k + 1 := by positivity
  have h5 : (0 : ℝ) < ℓ + 1 := by positivity
  have h6 := mul_le_mul_of_nonneg_left h2 h4.le
  have h7 := mul_le_mul_of_nonneg_left h3 h5.le
  rw [Nat.cast_sub h.le] at h1
  push_cast at h1
  rw [div_mul_eq_mul_div, div_le_iff₀ h0]
  linarith

/-- **The vanishing theorem** for any positive weight: let `D` be an upper bound of the degrees. If
all eigenvalues of the Laplacians in degree `k - ℓ - 1` of the links of the faces of dimension `ℓ`
are greater than `(ℓ + 1) / (k + 1) * D`, then `H̃_k(S; ℝ) = 0`. -/
theorem hZero_of_links (h : ℓ < k) {D : ℝ}
    (hD : ∀ s ∈ S, #s = k + 1 → upDegree W s ≤ D * W s)
    (hμ : ∀ η ∈ S, #η = ℓ + 1 → ∀ ν, End.HasEigenvalue (laplacian (W.link η) (k - ℓ)) ν →
      (ℓ + 1) / (k + 1) * D < ν) : HZero ℝ S k := by
  have h1 := finrank_redHom_le_sum_eigenvalueCount_of_le h hD
  rw [sum_eq_zero fun η hη => (eigenvalueCount_eq_zero_iff _ _).2
    (hμ η (mem_facesFin.1 hη).1 (mem_facesFin.1 hη).2), nonpos_iff_eq_zero,
    ← finrank_ker_laplacian W, Submodule.finrank_eq_zero] at h1
  exact (hZero_iff_ker_laplacian W k).2 h1

end TopComb.Laplacian
