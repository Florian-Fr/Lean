module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

/-!
# Phase retrieval by subspaces and hyperplanes

Let `W i`, `i ∈ ι`, be subspaces of a finite-dimensional real inner product space `E` with
orthogonal projections `P i`. The family does phase retrieval (`SubspacesDoPR`) if the norms
`‖P i x‖` determine `x` up to sign, and norm retrieval (`SubspacesDoNR`) if they determine `‖x‖`.
Vectors `φ i` do phase retrieval if the lines `ℝ ∙ φ i` do, and `(ℝ ∙ φ i)ᗮ` are the hyperplanes of
the family. The results are those of S. Botelho-Andrade, P. G. Casazza, D. Cheng, J. Haas and
T. T. Tran, *Phase retrieval by hyperplanes*, arXiv:1703.02678, and the facts used there.

* `subspacesDoPR_iff_nonsingular`, `subspacesDoPR_iff_span`: the criterion of Edidin.
* `linesDoPR_iff_complement`: vectors do phase retrieval if and only if for every partition of the
  family into two parts one of the parts spans (Balan–Casazza–Edidin).
* `subspacesDoPR_orthogonal_iff`: if the `W i` do phase retrieval, then the `(W i)ᗮ` do phase
  retrieval if and only if they do norm retrieval.
* `subspacesDoPR_iff_orthogonal_of_tight`: if `∑ i, a i ^ 2 • P i = A • 1` with `A > 0` and the
  `W i` are proper, the `W i` do phase retrieval if and only if the `(W i)ᗮ` do.
* `linesDoPR_iff_hyperplanes_of_scalable`: a scalable frame does phase retrieval if and only if its
  hyperplanes do.
* `le_card_of_hyperplanesDoPR`, `linearIndependent_of_hyperplanesDoPR`: at least `2 d - 2`
  hyperplanes are needed for phase retrieval in dimension `d`; if `2 d - 2` hyperplanes do phase
  retrieval, any `d` of the normal vectors are linearly independent.
-/

noncomputable section

namespace TopComb.PhaseRetrieval

open Module Submodule Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*}

/-- The subspaces `W i` do phase retrieval: the norms of the projections determine a vector up to
sign. -/
def SubspacesDoPR (W : ι → Submodule ℝ E) : Prop :=
  ∀ x y : E, (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) → x = y ∨ x = -y

/-- The subspaces `W i` do norm retrieval: the norms of the projections determine the norm of a
vector. -/
def SubspacesDoNR (W : ι → Submodule ℝ E) : Prop :=
  ∀ x y : E, (∀ i, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) → ‖x‖ = ‖y‖

theorem inner_starProjection_self (K : Submodule ℝ E) (x : E) :
    ⟪K.starProjection x, x⟫ = ‖K.starProjection x‖ ^ 2 := by
  have h : K.starProjection (K.starProjection x) = K.starProjection x :=
    starProjection_eq_self_iff.2 (starProjection_apply_mem K x)
  rw [← real_inner_self_eq_norm_sq, ← inner_starProjection_left_eq_right, h]

/-- Polarization for a projection. -/
theorem norm_starProjection_eq_iff (K : Submodule ℝ E) (x y : E) :
    ‖K.starProjection x‖ = ‖K.starProjection y‖ ↔ ⟪K.starProjection (x + y), x - y⟫ = 0 := by
  have h1 : ⟪K.starProjection (x + y), x - y⟫ =
      ‖K.starProjection x‖ ^ 2 - ‖K.starProjection y‖ ^ 2 := by
    have h2 : ⟪K.starProjection y, x⟫ = ⟪K.starProjection x, y⟫ := by
      rw [inner_starProjection_left_eq_right, real_inner_comm]
    rw [map_add, inner_add_left, inner_sub_right, inner_sub_right, inner_starProjection_self,
      inner_starProjection_self, h2]
    ring
  rw [h1, sub_eq_zero]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).symm

/-- Subspaces do phase retrieval if and only if the bilinear forms `⟪P i u, v⟫` have no common
nontrivial zero. -/
theorem subspacesDoPR_iff_nonsingular {W : ι → Submodule ℝ E} :
    SubspacesDoPR W ↔ ∀ u v : E, (∀ i, ⟪(W i).starProjection u, v⟫ = 0) → u = 0 ∨ v = 0 := by
  constructor
  · intro h u v huv
    have h2 : ∀ i, ‖(W i).starProjection (u + v)‖ = ‖(W i).starProjection (u - v)‖ := by
      intro i
      rw [norm_starProjection_eq_iff, show u + v + (u - v) = (2 : ℝ) • u by rw [two_smul]; abel,
        show u + v - (u - v) = (2 : ℝ) • v by rw [two_smul]; abel, map_smul, inner_smul_left,
        inner_smul_right, huv i, mul_zero, mul_zero]
    rcases h _ _ h2 with h3 | h3
    · refine Or.inr ?_
      have h4 : (2 : ℝ) • v = 0 := by
        rw [show (2 : ℝ) • v = u + v - (u - v) by rw [two_smul]; abel, h3, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    · refine Or.inl ?_
      have h4 : (2 : ℝ) • u = 0 := by
        rw [show (2 : ℝ) • u = u + v + (u - v) by rw [two_smul]; abel, h3, neg_add_cancel]
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
  · intro h x y hxy
    rcases h (x + y) (x - y) fun i => (norm_starProjection_eq_iff _ x y).1 (hxy i) with h1 | h1
    · exact Or.inr (eq_neg_of_add_eq_zero_left h1)
    · exact Or.inl (sub_eq_zero.1 h1)

theorem exists_ne_zero_of_span_ne_top {S : Set E} (h : span ℝ S ≠ ⊤) :
    ∃ v : E, v ≠ 0 ∧ ∀ s ∈ S, ⟪s, v⟫ = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 fun h' => h ((orthogonal_eq_bot_iff).1 h')
  exact ⟨v, hv0, fun s hs => (mem_orthogonal _ v).1 hv s (subset_span hs)⟩

/-- **The criterion of Edidin**: subspaces do phase retrieval if and only if for every `x ≠ 0` the
projections `P i x` span the space (Theorem 3.1 of arXiv:1703.02678). -/
theorem subspacesDoPR_iff_span {W : ι → Submodule ℝ E} :
    SubspacesDoPR W ↔
      ∀ x : E, x ≠ 0 → span ℝ (Set.range fun i => (W i).starProjection x) = ⊤ := by
  rw [subspacesDoPR_iff_nonsingular]
  constructor
  · intro h x hx
    by_contra hne
    obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_span_ne_top hne
    rcases h x v fun i => hv' _ ⟨i, rfl⟩ with h1 | h1
    · exact hx h1
    · exact hv h1
  · intro h u v huv
    by_contra hne
    push Not at hne
    have h1 : span ℝ (Set.range fun i => (W i).starProjection u) ≤ (ℝ ∙ v)ᗮ := by
      rw [span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_left]
      exact huv i
    rw [h u hne.1, top_le_iff] at h1
    have h2 : v ∈ (ℝ ∙ v)ᗮ := h1 ▸ mem_top
    rw [mem_orthogonal_singleton_iff_inner_right] at h2
    exact hne.2 (inner_self_eq_zero.1 h2)

section Complements

theorem SubspacesDoPR.doNR {W : ι → Submodule ℝ E} (h : SubspacesDoPR W) : SubspacesDoNR W := by
  intro x y hxy
  rcases h x y hxy with rfl | rfl
  · rfl
  · rw [norm_neg]

/-- If the subspaces `W i` do phase retrieval, then their orthogonal complements do phase retrieval
if and only if they do norm retrieval (Proposition 2.10 of arXiv:1703.02678). -/
theorem subspacesDoPR_orthogonal_iff {W : ι → Submodule ℝ E} (h : SubspacesDoPR W) :
    SubspacesDoPR (fun i => (W i)ᗮ) ↔ SubspacesDoNR fun i => (W i)ᗮ := by
  refine ⟨SubspacesDoPR.doNR, fun hn x y hxy => h x y fun i => ?_⟩
  have h1 := norm_sq_eq_add_norm_sq_starProjection x (W i)
  have h2 := norm_sq_eq_add_norm_sq_starProjection y (W i)
  rw [hn x y hxy, h2, hxy i] at h1
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)).symm

variable [Fintype ι]

/-- For subspaces with orthonormal bases `b i` and scalars `a i`, the vectors `a i • b i j` form an
`A`-tight frame if and only if `∑ i, a i ^ 2 • P i = A • 1` (Proposition 3.2 of
arXiv:1703.02678). -/
theorem tight_iff_sum_starProjection {W : ι → Submodule ℝ E} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (b : ∀ i, OrthonormalBasis (κ i) ℝ (W i)) (a : ι → ℝ) (A : ℝ) :
    (∀ x : E, ∑ i, ∑ j, ⟪a i • (b i j : E), x⟫ ^ 2 = A * ‖x‖ ^ 2) ↔
      ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x := by
  have h1 : ∀ x : E, ∑ i, ∑ j, ⟪a i • (b i j : E), x⟫ ^ 2 =
      ⟪∑ i, a i ^ 2 • (W i).starProjection x, x⟫ := by
    intro x
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_starProjection_self]
    simp only [real_inner_smul_left, mul_pow, ← Finset.mul_sum]
    congr 1
    have h2 := (b i).sum_sq_norm_inner_right ((W i).orthogonalProjectionOnto x)
    simp only [Real.norm_eq_abs, sq_abs] at h2
    have h3 : ‖(W i).starProjection x‖ = ‖(W i).orthogonalProjectionOnto x‖ := rfl
    rw [h3, ← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coe_inner]
    change _ = ⟪(b i j : E), (W i).starProjection x⟫ ^ 2
    rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 (b i j).2]
  constructor
  · intro h
    let T : E →ₗ[ℝ] E := ∑ i, a i ^ 2 • ((W i).starProjection : E →ₗ[ℝ] E) - A • LinearMap.id
    have hT : ∀ x, T x = ∑ i, a i ^ 2 • (W i).starProjection x - A • x := by
      intro x
      simp [T, LinearMap.sum_apply]
    have hs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := by
      intro x y
      rw [hT, hT, inner_sub_left, inner_sub_right, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, real_inner_smul_right, inner_starProjection_left_eq_right]
    have h0 : ∀ x, ⟪T x, x⟫ = 0 := by
      intro x
      rw [hT, inner_sub_left, ← h1, h, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_self]
    intro x
    rw [← sub_eq_zero, ← hT]
    refine ext_inner_right ℝ fun y => ?_
    have h2 := h0 (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h0, h0, hs y x,
      real_inner_comm (T x) y] at h2
    rw [inner_zero_left]
    linarith
  · intro h x
    rw [h1, h, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- The complements of a family with `∑ i, a i ^ 2 • P i = A • 1` satisfy the same equation with
constant `∑ i, a i ^ 2 - A` (Proposition 3.2 of arXiv:1703.02678). -/
theorem sum_starProjection_orthogonal {W : ι → Submodule ℝ E} {a : ι → ℝ} {A : ℝ}
    (h : ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x) (x : E) :
    ∑ i, a i ^ 2 • ((W i)ᗮ).starProjection x = (∑ i, a i ^ 2 - A) • x := by
  have h1 : ∀ i, ((W i)ᗮ).starProjection x = x - (W i).starProjection x := fun i =>
    starProjection_orthogonal_val x
  simp only [h1, smul_sub, Finset.sum_sub_distrib, h, sub_smul, Finset.sum_smul]

theorem doNR_of_sum_starProjection {W : ι → Submodule ℝ E} {a : ι → ℝ} {A : ℝ} (hA : A ≠ 0)
    (h : ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x) : SubspacesDoNR W := by
  have h1 : ∀ x : E, A * ‖x‖ ^ 2 = ∑ i, a i ^ 2 * ‖(W i).starProjection x‖ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← h, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_starProjection_self]
  intro x y hxy
  have h2 : A * ‖x‖ ^ 2 = A * ‖y‖ ^ 2 := by
    rw [h1, h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hxy i]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (mul_left_cancel₀ hA h2)

/-- For proper subspaces with `∑ i, a i ^ 2 • P i = A • 1`, `A > 0`, the constant
`∑ i, a i ^ 2 - A` of the complements is not zero. -/
theorem sum_sq_sub_ne_zero {W : ι → Submodule ℝ E} (hW : ∀ i, W i ≠ ⊤) {a : ι → ℝ} {A : ℝ}
    (hA : 0 < A) (h : ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x) (hE : Nontrivial E) :
    ∑ i, a i ^ 2 - A ≠ 0 := by
  intro h0
  have h1 := sum_starProjection_orthogonal h
  simp only [h0, zero_smul] at h1
  -- every coefficient vanishes
  have h2 : ∀ i, a i = 0 := by
    intro i
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 fun h' => hW i (orthogonal_eq_bot_iff.1 h')
    have h3 := congrArg (fun y => ⟪y, x⟫) (h1 x)
    simp only [sum_inner, real_inner_smul_left, inner_starProjection_self, inner_zero_left] at h3
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h3 i
      (Finset.mem_univ i)
    rw [starProjection_eq_self_iff.2 hx] at h4
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hx0)))
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have h3 := h x
  simp only [h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
    Finset.sum_const_zero] at h3
  exact hx ((smul_eq_zero.1 h3.symm).resolve_left hA.ne')

/-- If proper subspaces satisfy `∑ i, a i ^ 2 • P i = A • 1` with `A > 0`, both the subspaces and
their complements do norm retrieval (Proposition 3.3 of arXiv:1703.02678). -/
theorem doNR_and_orthogonal_doNR {W : ι → Submodule ℝ E} (hW : ∀ i, W i ≠ ⊤) {a : ι → ℝ} {A : ℝ}
    (hA : 0 < A) (h : ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x) :
    SubspacesDoNR W ∧ SubspacesDoNR fun i => (W i)ᗮ := by
  refine ⟨doNR_of_sum_starProjection hA.ne' h, ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact fun x y _ => by rw [Subsingleton.elim x y]
  · exact doNR_of_sum_starProjection (sum_sq_sub_ne_zero hW hA h hE)
      (sum_starProjection_orthogonal h)

/-- If proper subspaces satisfy `∑ i, a i ^ 2 • P i = A • 1` with `A > 0`, they do phase retrieval
if and only if their orthogonal complements do (Corollary 3.4 of arXiv:1703.02678). -/
theorem subspacesDoPR_iff_orthogonal_of_tight {W : ι → Submodule ℝ E} (hW : ∀ i, W i ≠ ⊤)
    {a : ι → ℝ} {A : ℝ} (hA : 0 < A)
    (h : ∀ x : E, ∑ i, a i ^ 2 • (W i).starProjection x = A • x) :
    SubspacesDoPR W ↔ SubspacesDoPR fun i => (W i)ᗮ := by
  have h1 := doNR_and_orthogonal_doNR hW hA h
  refine ⟨fun hp => (subspacesDoPR_orthogonal_iff hp).2 h1.2, fun hp => ?_⟩
  have h2 := (subspacesDoPR_orthogonal_iff hp).2
  simp only [orthogonal_orthogonal] at h2
  exact h2 h1.1

end Complements

section Vectors

omit [FiniteDimensional ℝ E] in
theorem inner_starProjection_line (φ u v : E) :
    ⟪(ℝ ∙ φ).starProjection u, v⟫ = ⟪φ, u⟫ * ⟪φ, v⟫ / ‖φ‖ ^ 2 := by
  rw [starProjection_singleton, real_inner_smul_left]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  ring

omit [FiniteDimensional ℝ E] in
theorem inner_starProjection_hyperplane (φ u v : E) :
    ⟪((ℝ ∙ φ)ᗮ).starProjection u, v⟫ = ⟪u, v⟫ - ⟪φ, u⟫ * ⟪φ, v⟫ / ‖φ‖ ^ 2 := by
  rw [show ((ℝ ∙ φ)ᗮ).starProjection u = u - (ℝ ∙ φ).starProjection u from
    starProjection_orthogonal_val u, inner_sub_left, inner_starProjection_line]

/-- Vectors do phase retrieval if and only if the products `⟪φ i, u⟫ * ⟪φ i, v⟫` have no common
nontrivial zero. -/
theorem linesDoPR_iff_nonsingular {φ : ι → E} :
    SubspacesDoPR (fun i => ℝ ∙ φ i) ↔
      ∀ u v : E, (∀ i, ⟪φ i, u⟫ * ⟪φ i, v⟫ = 0) → u = 0 ∨ v = 0 := by
  rw [subspacesDoPR_iff_nonsingular]
  refine forall₂_congr fun u v => imp_congr_left (forall_congr' fun i => ?_)
  rw [inner_starProjection_line]
  by_cases h : φ i = 0
  · simp [h]
  · rw [div_eq_zero_iff]
    simp [h]

/-- The hyperplanes orthogonal to vectors `φ i ≠ 0` do phase retrieval if and only if the equations
`⟪φ i, u⟫ * ⟪φ i, v⟫ = ‖φ i‖ ^ 2 * ⟪u, v⟫` have no common solution with `u, v ≠ 0`. -/
theorem hyperplanesDoPR_iff_nonsingular {φ : ι → E} (hφ : ∀ i, φ i ≠ 0) :
    SubspacesDoPR (fun i => (ℝ ∙ φ i)ᗮ) ↔
      ∀ u v : E, (∀ i, ⟪φ i, u⟫ * ⟪φ i, v⟫ = ‖φ i‖ ^ 2 * ⟪u, v⟫) → u = 0 ∨ v = 0 := by
  rw [subspacesDoPR_iff_nonsingular]
  refine forall₂_congr fun u v => imp_congr_left (forall_congr' fun i => ?_)
  have h : ‖φ i‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hφ i))
  rw [inner_starProjection_hyperplane, sub_eq_zero, eq_div_iff h, mul_comm ⟪u, v⟫]
  exact eq_comm

/-- **The complement property** (Balan–Casazza–Edidin): vectors do phase retrieval if and only if
for every subset `I` of the index set the vectors with index in `I` or those with index outside `I`
span the space (Theorem 2.7 of arXiv:1703.02678). -/
theorem linesDoPR_iff_complement {φ : ι → E} :
    SubspacesDoPR (fun i => ℝ ∙ φ i) ↔
      ∀ I : Set ι, span ℝ (φ '' I) = ⊤ ∨ span ℝ (φ '' Iᶜ) = ⊤ := by
  rw [linesDoPR_iff_nonsingular]
  constructor
  · intro h I
    by_contra hne
    push Not at hne
    obtain ⟨u, hu, hu'⟩ := exists_ne_zero_of_span_ne_top hne.1
    obtain ⟨v, hv, hv'⟩ := exists_ne_zero_of_span_ne_top hne.2
    rcases h u v fun i => by
      by_cases hi : i ∈ I
      · rw [hu' _ ⟨i, hi, rfl⟩, zero_mul]
      · rw [hv' _ ⟨i, hi, rfl⟩, mul_zero] with h1 | h1
    · exact hu h1
    · exact hv h1
  · intro h u v huv
    have key : ∀ (S : Set ι) (w : E), span ℝ (φ '' S) = ⊤ → (∀ i ∈ S, ⟪φ i, w⟫ = 0) → w = 0 := by
      intro S w hS hw
      have h1 : span ℝ (φ '' S) ≤ (ℝ ∙ w)ᗮ := by
        rw [span_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, mem_orthogonal_singleton_iff_inner_left]
        exact hw i hi
      rw [hS, top_le_iff] at h1
      have h2 : w ∈ (ℝ ∙ w)ᗮ := h1 ▸ mem_top
      rw [mem_orthogonal_singleton_iff_inner_right] at h2
      exact inner_self_eq_zero.1 h2
    rcases h {i | ⟪φ i, u⟫ = 0} with h1 | h1
    · exact Or.inl (key _ u h1 fun i hi => hi)
    · exact Or.inr (key _ v h1 fun i hi => (mul_eq_zero.1 (huv i)).resolve_left hi)

variable [Fintype ι]

/-- At least `2 d - 1` vectors are needed for phase retrieval in dimension `d` (Theorem 2.5 of
arXiv:1703.02678). -/
theorem le_card_of_linesDoPR {φ : ι → E} (h : SubspacesDoPR fun i => ℝ ∙ φ i) :
    2 * finrank ℝ E ≤ Fintype.card ι + 1 := by
  classical
  by_contra hlt
  push Not at hlt
  have hsmall : ∀ I : Finset ι, I.card < finrank ℝ E → span ℝ (φ '' (I : Set ι)) ≠ ⊤ := by
    intro I hI h1
    have h2 := finrank_span_finset_le_card (R := ℝ) (I.image φ)
    rw [Finset.coe_image, Set.finrank, h1, finrank_top] at h2
    exact absurd (h2.trans Finset.card_image_le) (not_le.2 hI)
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq
    (show min (finrank ℝ E - 1) (Fintype.card ι) ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; exact min_le_right _ _)
  have hI2 : Iᶜ.card = Fintype.card ι - I.card := Finset.card_compl I
  rcases linesDoPR_iff_complement.1 h I with h1 | h1
  · exact hsmall I (by rw [hI]; grind) h1
  · rw [← Finset.coe_compl] at h1
    exact hsmall Iᶜ (by rw [hI2, hI]; grind) h1

/-- If hyperplanes do phase retrieval in dimension `d` and `J` of them contain a common nonzero
vector, then at least `d - 1` further hyperplanes belong to the family. -/
theorem card_add_finrank_le_of_mem {W : ι → Submodule ℝ E} (h : SubspacesDoPR W) {J : Finset ι}
    {x : E} (hx : x ≠ 0) (hJ : ∀ i ∈ J, x ∈ W i) :
    J.card + finrank ℝ E ≤ Fintype.card ι + 1 := by
  classical
  have h1 := subspacesDoPR_iff_span.1 h x hx
  let S : Finset E := insert x (Jᶜ.image fun i => (W i).starProjection x)
  have h2 : span ℝ (S : Set E) = ⊤ := by
    rw [← top_le_iff, ← h1]
    refine span_mono ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ J
    · refine Finset.mem_coe.2 (Finset.mem_insert.2 (Or.inl ?_))
      exact starProjection_eq_self_iff.2 (hJ i hi)
    · exact Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_compl.2 hi)))
  have h3 := finrank_span_finset_le_card (R := ℝ) S
  rw [Set.finrank, h2, finrank_top] at h3
  have h4 := h3.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))
  rw [Finset.card_compl] at h4
  have h5 := Finset.card_le_univ J
  omega

/-- **At least `2 d - 2` hyperplanes are needed for phase retrieval in dimension `d`** (Theorem 4.1
of arXiv:1703.02678). The hyperplanes are given by normal vectors `φ i`. -/
theorem le_card_of_hyperplanesDoPR {φ : ι → E} (h : SubspacesDoPR fun i => (ℝ ∙ φ i)ᗮ) :
    2 * finrank ℝ E ≤ Fintype.card ι + 2 := by
  classical
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq
    (show min (finrank ℝ E - 1) (Fintype.card ι) ≤ (Finset.univ : Finset ι).card by
      rw [Finset.card_univ]; exact min_le_right _ _)
  rcases Nat.eq_zero_or_pos (finrank ℝ E) with h0 | h0
  · omega
  have h1 : span ℝ (φ '' (J : Set ι)) ≠ ⊤ := by
    intro h1
    have h2 := finrank_span_finset_le_card (R := ℝ) (J.image φ)
    rw [Finset.coe_image, Set.finrank, h1, finrank_top] at h2
    have h3 := h2.trans Finset.card_image_le
    grind
  obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_span_ne_top h1
  have h2 := card_add_finrank_le_of_mem h hx (J := J) fun i hi =>
    mem_orthogonal_singleton_iff_inner_right.2 (hx' _ ⟨i, hi, rfl⟩)
  grind

/-- If `2 d - 2` hyperplanes do phase retrieval in dimension `d`, any `d` of their normal vectors
are linearly independent (Theorem 4.1 of arXiv:1703.02678). -/
theorem linearIndependent_of_hyperplanesDoPR {φ : ι → E}
    (h : SubspacesDoPR fun i => (ℝ ∙ φ i)ᗮ) (hcard : Fintype.card ι + 2 = 2 * finrank ℝ E)
    (I : Finset ι) (hI : I.card = finrank ℝ E) : LinearIndependent ℝ fun i : I => φ i := by
  classical
  have h1 : span ℝ (φ '' (I : Set ι)) = ⊤ := by
    by_contra h1
    obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_span_ne_top h1
    have h2 := card_add_finrank_le_of_mem h hx (J := I) fun i hi =>
      mem_orthogonal_singleton_iff_inner_right.2 (hx' _ ⟨i, hi, rfl⟩)
    omega
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by rw [Fintype.card_coe, hI])
  rw [← h1]
  refine span_mono ?_
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨⟨i, hi⟩, rfl⟩

/-- **Scalable frames**: if the vectors `s i • φ i` form an `A`-tight frame of a space of dimension
at least two, `A > 0`, then the vectors `φ i` do phase retrieval if and only if the hyperplanes
orthogonal to them do (Corollary 3.5 of arXiv:1703.02678). -/
theorem linesDoPR_iff_hyperplanes_of_scalable (hd : 2 ≤ finrank ℝ E) {φ : ι → E} {s : ι → ℝ}
    {A : ℝ} (hA : 0 < A) (h : ∀ x : E, ∑ i, ⟪s i • φ i, x⟫ ^ 2 = A * ‖x‖ ^ 2) :
    SubspacesDoPR (fun i => ℝ ∙ φ i) ↔ SubspacesDoPR fun i => (ℝ ∙ φ i)ᗮ := by
  classical
  refine subspacesDoPR_iff_orthogonal_of_tight (a := fun i => s i * ‖φ i‖) (fun i hi => ?_) hA ?_
  · have h1 := finrank_span_finset_le_card (R := ℝ) ({φ i} : Finset E)
    rw [Finset.coe_singleton, Set.finrank, hi, finrank_top, Finset.card_singleton] at h1
    omega
  · -- the criterion for tightness, applied to orthonormal bases of the lines
    refine (tight_iff_sum_starProjection (fun i => stdOrthonormalBasis ℝ (ℝ ∙ φ i)) _ A).1 ?_
    intro x
    rw [← h x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := (stdOrthonormalBasis ℝ (ℝ ∙ φ i)).sum_sq_norm_inner_right
      ((ℝ ∙ φ i).orthogonalProjectionOnto x)
    simp only [Real.norm_eq_abs, sq_abs] at h2
    have h3 : ∀ j, ⟪((stdOrthonormalBasis ℝ (ℝ ∙ φ i) j : ℝ ∙ φ i) : E), x⟫ =
        ⟪stdOrthonormalBasis ℝ (ℝ ∙ φ i) j, (ℝ ∙ φ i).orthogonalProjectionOnto x⟫ := by
      intro j
      rw [coe_inner]
      change _ = ⟪_, (ℝ ∙ φ i).starProjection x⟫
      rw [← inner_starProjection_left_eq_right,
        starProjection_eq_self_iff.2 (stdOrthonormalBasis ℝ (ℝ ∙ φ i) j).2]
    simp only [real_inner_smul_left, mul_pow, h3, ← Finset.mul_sum, h2]
    have h4 : ‖(ℝ ∙ φ i).orthogonalProjectionOnto x‖ ^ 2 = ⟪φ i, x⟫ * ⟪φ i, x⟫ / ‖φ i‖ ^ 2 := by
      rw [← inner_starProjection_line, inner_starProjection_self]
      rfl
    rw [h4]
    by_cases h0 : φ i = 0
    · simp [h0]
    · have : ‖φ i‖ ≠ 0 := norm_ne_zero_iff.2 h0
      field_simp

end Vectors

end TopComb.PhaseRetrieval
