module

public import TopComb.PhaseRetrieval.GenericTopology
public import TopComb.PhaseRetrieval.General
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-!
# Phase retrieval and the complement property for real and complex frames

A family `f : ι → H` of vectors of an inner product space over `𝕜 = ℝ` or `ℂ` *retrieves phase* if
the absolute values `|⟪fₖ, x⟫|` of the frame coefficients determine every vector `x` up to a factor
of absolute value one (`RetrievesPhase`). Main results:

* `RetrievesPhase.complement_property`: for every set `S` of indices, the vectors with index in `S`
  or those with index outside `S` span `H`; for `𝕜 = ℝ` this is also sufficient
  (`retrievesPhase_real_iff_complement_property`);
* `RetrievesPhase.two_mul_finrank_sub_one_le_card`: phase retrieval in dimension `N` needs at least
  `2N - 1` vectors;
* `RetrievesPhase.two_mul_finrank_le_card_complex`: it needs at least `2N` vectors in `ℂᴺ`, `N ≥ 2`;
* `retrievesPhase_iff_doesPR`: for `ℝᴺ` the notion agrees with `DoesPR` for the rank-one forms;
* `exists_retrievesPhase_not_linearIndependent`: with `M ≥ 2N` vectors, phase retrieval does not
  imply that every `N` of them are independent;
* `exists_open_dense_generic_reconstruction`: for `M > N` and generic real frames, the vectors
  that are determined up to sign contain an open dense set.

Reference: R. Balan, P. Casazza and D. Edidin, *On signal reconstruction without phase*, Appl.
Comput. Harmon. Anal. 20 (2006), 345–356, arXiv:math/0412411.
-/

open Module Matrix
open scoped InnerProductSpace

namespace TopComb.PhaseRetrieval

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The absolute values of the coefficients `⟪f k, x⟫` determine `x` up to a scalar of absolute
value one. -/
def RetrievesPhase (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (f : ι → H) : Prop :=
  ∀ x y : H, (∀ k, ‖⟪f k, x⟫_𝕜‖ = ‖⟪f k, y⟫_𝕜‖) → ∃ c : 𝕜, ‖c‖ = 1 ∧ y = c • x

/-- A vector orthogonal to all vectors of a phase retrieving family is zero. -/
theorem RetrievesPhase.eq_zero {f : ι → H} (h : RetrievesPhase 𝕜 f) {x : H}
    (hx : ∀ k, ⟪f k, x⟫_𝕜 = 0) : x = 0 := by
  obtain ⟨c, -, hc⟩ := h 0 x fun k => by simp [hx k]
  simpa using hc

/-- Two vectors whose coefficients have disjoint supports are not both nonzero. -/
theorem RetrievesPhase.eq_zero_or_eq_zero {f : ι → H} (h : RetrievesPhase 𝕜 f) {x y : H}
    (hxy : ∀ k, ⟪f k, x⟫_𝕜 = 0 ∨ ⟪f k, y⟫_𝕜 = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨c, -, hc⟩ := h (x + y) (x - y) fun k => by
    rcases hxy k with h0 | h0 <;> simp [inner_add_right, inner_sub_right, h0]
  by_contra! hne
  have h1 : (1 - c) • x = (1 + c) • y := by
    rw [smul_add, ← sub_eq_zero] at hc
    rw [← sub_eq_zero, ← hc]
    module
  have hzero : ∀ k, ⟪f k, x⟫_𝕜 = 0 := by
    intro k
    rcases hxy k with h0 | h0
    · exact h0
    · have h2 : (1 - c) * ⟪f k, x⟫_𝕜 = 0 := by
        rw [← inner_smul_right, h1, inner_smul_right, h0, mul_zero]
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have hc1 : c = 1 := (sub_eq_zero.1 h3).symm
        rw [hc1, sub_self, zero_smul] at h1
        have : (1 + 1 : 𝕜) ≠ 0 := by norm_num
        exact absurd ((smul_eq_zero.1 h1.symm).resolve_left this) hne.2
      · exact h3
  exact hne.1 (h.eq_zero hzero)

/-- **The complement property** (Theorem 2.8, (1) ⇒ (2), and Proposition 3.5 of R. Balan, P. Casazza
and D. Edidin, arXiv:math/0412411): if `f` retrieves phase, then for every set `S` of indices the
vectors with index in `S` or the vectors with index outside `S` span the space. -/
theorem RetrievesPhase.complement_property [FiniteDimensional 𝕜 H] {f : ι → H}
    (h : RetrievesPhase 𝕜 f) (S : Set ι) :
    Submodule.span 𝕜 (f '' S) = ⊤ ∨ Submodule.span 𝕜 (f '' Sᶜ) = ⊤ := by
  have key : ∀ T : Set ι, Submodule.span 𝕜 (f '' T) ≠ ⊤ →
      ∃ x : H, x ≠ 0 ∧ ∀ k ∈ T, ⟪f k, x⟫_𝕜 = 0 := by
    intro T hT
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
      (mt (Submodule.orthogonal_eq_bot_iff (K := Submodule.span 𝕜 (f '' T))).1 hT)
    exact ⟨x, hx0, fun k hk => (Submodule.mem_orthogonal _ _).1 hx _
      (Submodule.subset_span ⟨k, hk, rfl⟩)⟩
  by_contra! hne
  obtain ⟨x, hx0, hx⟩ := key S hne.1
  obtain ⟨y, hy0, hy⟩ := key Sᶜ hne.2
  rcases h.eq_zero_or_eq_zero (x := x) (y := y) fun k => by
    by_cases hk : k ∈ S
    · exact Or.inl (hx k hk)
    · exact Or.inr (hy k hk) with h0 | h0
  · exact hx0 h0
  · exact hy0 h0

/-- The complement property is sufficient over the real numbers. -/
theorem retrievesPhase_real_of_complement_property {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : ι → H}
    (h : ∀ S : Set ι, Submodule.span ℝ (f '' S) = ⊤ ∨ Submodule.span ℝ (f '' Sᶜ) = ⊤) :
    RetrievesPhase ℝ f := by
  have key : ∀ (T : Set ι) (z : H), Submodule.span ℝ (f '' T) = ⊤ →
      (∀ k ∈ T, ⟪f k, z⟫_ℝ = 0) → z = 0 := by
    intro T z hT hz
    have h1 : Submodule.span ℝ (f '' T) ≤ (ℝ ∙ z)ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hz k hk)
    rw [hT, top_le_iff] at h1
    exact inner_self_eq_zero.1
      (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1 ▸ Submodule.mem_top (x := z)))
  intro x y hxy
  rcases h {k | ⟪f k, x⟫_ℝ = ⟪f k, y⟫_ℝ} with h1 | h1
  · refine ⟨1, by simp, ?_⟩
    have := key _ (y - x) h1 fun k hk => by
      rw [inner_sub_right, sub_eq_zero]
      exact hk.symm
    rw [one_smul]
    exact sub_eq_zero.1 this
  · refine ⟨-1, by simp, ?_⟩
    have := key _ (y + x) h1 fun k hk => by
      rw [inner_add_right]
      rcases abs_eq_abs.1 (hxy k) with h2 | h2
      · exact absurd h2 hk
      · rw [h2]
        ring
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_left this

/-- **Theorem 2.8** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: a family of real
vectors retrieves phase if and only if it has the complement property. -/
theorem retrievesPhase_real_iff_complement_property {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {f : ι → H} :
    RetrievesPhase ℝ f ↔
      ∀ S : Set ι, Submodule.span ℝ (f '' S) = ⊤ ∨ Submodule.span ℝ (f '' Sᶜ) = ⊤ :=
  ⟨fun h => h.complement_property, retrievesPhase_real_of_complement_property⟩

/-- A subfamily with fewer than `dim H` vectors does not span. -/
theorem span_image_ne_top (f : ι → H) (S : Finset ι)
    (hS : S.card < finrank 𝕜 H) : Submodule.span 𝕜 (f '' (S : Set ι)) ≠ ⊤ := by
  classical
  intro h
  have h1 := finrank_span_finset_le_card (R := 𝕜) (S.image f)
  rw [Finset.coe_image, Set.finrank, h, finrank_top] at h1
  exact absurd (h1.trans Finset.card_image_le) (not_le.2 hS)

/-- **Proposition 2.5** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411, for real and
complex spaces: a phase retrieving family in dimension `N` has at least `2N - 1` members. -/
theorem RetrievesPhase.two_mul_finrank_sub_one_le_card [FiniteDimensional 𝕜 H] [Fintype ι]
    {f : ι → H} (h : RetrievesPhase 𝕜 f) : 2 * finrank 𝕜 H - 1 ≤ Fintype.card ι := by
  classical
  by_contra! hlt
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := min (Fintype.card ι) (finrank 𝕜 H - 1)) (by simp)
  have hc := Finset.card_compl S
  rcases h.complement_property (S : Set ι) with h1 | h1
  · exact span_image_ne_top f S (by omega) h1
  · rw [← Finset.coe_compl] at h1
    exact span_image_ne_top f Sᶜ (by omega) h1

/-- **Proposition 3.6** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: a phase
retrieving family in a complex space of dimension `N ≥ 2` has at least `2N` members. (In dimension
`N = 1` one nonzero vector suffices.) -/
theorem RetrievesPhase.two_mul_finrank_le_card_complex {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] {f : ι → H}
    (h : RetrievesPhase ℂ f) (hN : 2 ≤ finrank ℂ H) : 2 * finrank ℂ H ≤ Fintype.card ι := by
  classical
  have h0 := h.two_mul_finrank_sub_one_le_card
  by_contra! hlt
  have hcard : Fintype.card ι = 2 * finrank ℂ H - 1 := by omega
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p⟩ := hne
  -- the other indices are divided into two classes of `N - 1` elements
  obtain ⟨S, hSp, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ.erase p : Finset ι))
    (n := finrank ℂ H - 1) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]
      omega)
  have hpS : p ∉ S := fun hp => by simpa using hSp hp
  let T : Finset ι := (insert p S)ᶜ
  have hT : T.card = finrank ℂ H - 1 := by
    rw [Finset.card_compl, Finset.card_insert_of_notMem hpS]
    omega
  have key : ∀ T : Finset ι, T.card = finrank ℂ H - 1 →
      ∃ x : H, x ≠ 0 ∧ ∀ k ∈ T, ⟪f k, x⟫_ℂ = 0 := by
    intro T hT
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
      (mt (Submodule.orthogonal_eq_bot_iff (K := Submodule.span ℂ (f '' (T : Set ι)))).1
        (span_image_ne_top f T (by omega)))
    exact ⟨x, hx0, fun k hk => (Submodule.mem_orthogonal _ _).1 hx _
      (Submodule.subset_span ⟨k, hk, rfl⟩)⟩
  obtain ⟨x, hx0, hx⟩ := key S hS
  obtain ⟨y, hy0, hy⟩ := key T hT
  have hcover : ∀ k, k ∈ S ∨ k = p ∨ k ∈ T := by
    intro k
    by_cases h1 : k ∈ S
    · exact Or.inl h1
    · by_cases h2 : k = p
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by simp [T, h1, h2]))
  -- both vectors have a nonzero coefficient at `p`
  have hxp : ⟪f p, x⟫_ℂ ≠ 0 := by
    intro h1
    rcases h.eq_zero_or_eq_zero (x := x) (y := y) fun k => by
      rcases hcover k with h2 | rfl | h2
      · exact Or.inl (hx k h2)
      · exact Or.inl h1
      · exact Or.inr (hy k h2) with h3 | h3
    exacts [hx0 h3, hy0 h3]
  have hyp : ⟪f p, y⟫_ℂ ≠ 0 := by
    intro h1
    rcases h.eq_zero_or_eq_zero (x := x) (y := y) fun k => by
      rcases hcover k with h2 | rfl | h2
      · exact Or.inl (hx k h2)
      · exact Or.inr h1
      · exact Or.inr (hy k h2) with h3 | h3
    exacts [hx0 h3, hy0 h3]
  -- normalize the coefficients at `p` to `1` and `i`
  let z : H := (⟪f p, x⟫_ℂ)⁻¹ • x
  let w : H := (Complex.I * (⟪f p, y⟫_ℂ)⁻¹) • y
  have hzp : ⟪f p, z⟫_ℂ = 1 := by
    simp only [z, inner_smul_right]
    exact inv_mul_cancel₀ hxp
  have hwp : ⟪f p, w⟫_ℂ = Complex.I := by
    simp only [w, inner_smul_right, mul_assoc]
    rw [inv_mul_cancel₀ hyp, mul_one]
  have hz : ∀ k ∈ S, ⟪f k, z⟫_ℂ = 0 := fun k hk => by simp [z, inner_smul_right, hx k hk]
  have hw : ∀ k ∈ T, ⟪f k, w⟫_ℂ = 0 := fun k hk => by simp [w, inner_smul_right, hy k hk]
  obtain ⟨c, hc1, hc⟩ := h (z + w) (z - w) fun k => by
    rcases hcover k with h2 | rfl | h2
    · simp [inner_add_right, inner_sub_right, hz k h2]
    · rw [inner_add_right, inner_sub_right, hzp, hwp]
      simp [Complex.norm_def, Complex.normSq_apply]
    · simp [inner_add_right, inner_sub_right, hw k h2]
  -- `z` or `w` has a coefficient other than the one at `p`
  have hpar : ∀ k, (1 - c) * ⟪f k, z⟫_ℂ = (1 + c) * ⟪f k, w⟫_ℂ := by
    intro k
    have := congrArg (fun v => ⟪f k, v⟫_ℂ) hc
    simp only [inner_sub_right, inner_smul_right, inner_add_right] at this
    linear_combination this
  have h1c : 1 - c ≠ 0 := by
    intro h1
    have h2 := hpar p
    rw [hzp, hwp, h1, zero_mul, ← sub_eq_zero.1 h1] at h2
    norm_num at h2
  have hzT : ∀ k ∈ T, ⟪f k, z⟫_ℂ = 0 := fun k hk => by
    have := hpar k
    rw [hw k hk, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left h1c
  -- so `z` has only the coefficient at `p`, and there is a nonzero vector orthogonal to `f p`
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
    (mt (Submodule.orthogonal_eq_bot_iff
      (K := Submodule.span ℂ (f '' (({p} : Finset ι) : Set ι)))).1
      (span_image_ne_top f {p} (by rw [Finset.card_singleton]; omega)))
  rcases h.eq_zero_or_eq_zero (x := z) (y := v) fun k => by
    rcases hcover k with h2 | rfl | h2
    · exact Or.inl (hz k h2)
    · exact Or.inr ((Submodule.mem_orthogonal _ _).1 hv _
        (Submodule.subset_span ⟨k, by simp, rfl⟩))
    · exact Or.inl (hzT k h2) with h3 | h3
  · rw [h3, inner_zero_right] at hzp
    exact zero_ne_one hzp
  · exact hv0 h3

/-- Over the real numbers, phase retrieval of the vectors `w k` in `ℝᴺ` is the property `DoesPR` of
the rank-one forms `x ↦ (w k ⬝ᵥ x) ^ 2`. -/
theorem retrievesPhase_iff_doesPR {N : ℕ} (w : ι → Fin N → ℝ) :
    RetrievesPhase ℝ (fun k => WithLp.toLp 2 (w k)) ↔
      DoesPR fun k => vecMulVec (w k) (w k) := by
  have hin : ∀ (k : ι) (x : EuclideanSpace ℝ (Fin N)),
      ⟪WithLp.toLp 2 (w k), x⟫_ℝ = w k ⬝ᵥ x.ofLp := fun k x => by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hq : ∀ (k : ι) (x : Fin N → ℝ), x ⬝ᵥ (vecMulVec (w k) (w k) *ᵥ x) = (w k ⬝ᵥ x) ^ 2 :=
    fun k x => by rw [dotProduct_vecMulVec_self_mulVec, dotProduct_comm x, sq]
  constructor
  · intro h x y hxy
    obtain ⟨c, hc, hy⟩ := h (WithLp.toLp 2 x) (WithLp.toLp 2 y) fun k => by
      rw [hin, hin, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_eq_sq_iff_abs_eq_abs, ← hq, ← hq]
      exact hxy k
    have hy' : y = c • x := congrArg WithLp.ofLp hy
    rcases (abs_eq zero_le_one).1 hc with rfl | rfl
    · exact Or.inl (by simpa using hy')
    · exact Or.inr (by simpa using hy')
  · intro h x y hxy
    rcases h x.ofLp y.ofLp fun k => by
      rw [hq, hq, sq_eq_sq_iff_abs_eq_abs, ← hin, ← hin]
      exact hxy k with h1 | h1
    · exact ⟨1, by simp, by rw [one_smul]; exact congrArg (WithLp.toLp 2) h1⟩
    · exact ⟨-1, by simp, by rw [neg_one_smul]; exact congrArg (WithLp.toLp 2) h1⟩

/-- **Corollary 2.7 (2)** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: for `M ≥ 2N`,
`N ≥ 2`, there are `M` vectors of `ℝᴺ` that retrieve phase and among which some `N` vectors are
linearly dependent. -/
theorem exists_retrievesPhase_not_linearIndependent {N M : ℕ} (hN : 2 ≤ N) (hM : 2 * N ≤ M) :
    ∃ f : Fin M → EuclideanSpace ℝ (Fin N), RetrievesPhase ℝ f ∧
      ∃ e : Fin N ↪ Fin M, ¬ LinearIndependent ℝ (f ∘ e) := by
  -- vectors of the moment curve, the last one repeated
  let σ : Fin M → Fin (2 * N - 1) := fun k => ⟨min k (2 * N - 2), by omega⟩
  have hσ : Function.Surjective σ := fun i => ⟨⟨i, by omega⟩, Fin.ext (by simp [σ]; omega)⟩
  let w : Fin (2 * N - 1) → Fin N → ℝ := fun i => momentVector N (i : ℝ)
  have hw : DoesPR fun i => vecMulVec (w i) (w i) :=
    (nonsingular_momentVector N).doesPR fun _ =>
      Matrix.isHermitian_iff_isSymm.mp (vecMulVec_self_posSemidef _).isHermitian
  refine ⟨fun k => WithLp.toLp 2 (w (σ k)), (retrievesPhase_iff_doesPR fun k => w (σ k)).2
    (hw.comp_surjective hσ), ⟨fun j => ⟨M - 1 - j, by omega⟩, ?_⟩, ?_⟩
  · intro i j hij
    have := congrArg Fin.val hij
    simp only at this
    exact Fin.ext (by omega)
  · intro hli
    have h1 : σ ⟨M - 1 - 0, by omega⟩ = σ ⟨M - 1 - 1, by omega⟩ :=
      Fin.ext (by simp only [σ]; omega)
    have h01 := hli.injective (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
      (congrArg (fun i => WithLp.toLp 2 (w i)) h1)
    simpa using congrArg Fin.val h01

/-- **Theorem 2.9** of R. Balan, P. Casazza and D. Edidin, arXiv:math/0412411: for `M > N` there is
an open dense set of families of `M` vectors of `ℝᴺ` for which the vectors `x` that are determined
up to sign by the absolute values `|w k ⬝ x|` contain an open dense set. -/
theorem exists_open_dense_generic_reconstruction {M N : ℕ} (hMN : N < M) :
    ∃ U : Set (Fin M → Fin N → ℝ), IsOpen U ∧ Dense U ∧ ∀ w ∈ U,
      ∃ V : Set (Fin N → ℝ), IsOpen V ∧ Dense V ∧ ∀ x ∈ V, ∀ y : Fin N → ℝ,
        (∀ k, |w k ⬝ᵥ x| = |w k ⬝ᵥ y|) → y = x ∨ y = -x := by
  classical
  refine ⟨_, isOpen_fullSpark M N, dense_fullSpark M N, fun w hw => ?_⟩
  let e : Fin N ↪ Fin M := Fin.castLEEmb hMN.le
  let p : Fin M := ⟨N, hMN⟩
  have hep : ∀ i, e i ≠ p := fun i h => by
    have : (i : ℕ) = N := congrArg Fin.val h
    omega
  let L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) := Matrix.mulVecLin fun i j => w (e i) j
  have hL : ∀ x i, L x i = w (e i) ⬝ᵥ x := fun _ _ => rfl
  have hLi : Function.Injective L := hw.mulVec_injective e
  have hLs : Function.Surjective L := LinearMap.injective_iff_surjective.1 hLi
  -- the dual basis of the first `N` vectors
  choose u hu using fun i => hLs (Pi.single i 1)
  have huij : ∀ i j, w (e j) ⬝ᵥ u i = (Pi.single i 1 : Fin N → ℝ) j := fun i j => by
    rw [← hL, hu]
  let c : Fin N → ℝ := fun i => w p ⬝ᵥ u i
  have hexp : ∀ x, w p ⬝ᵥ x = ∑ i, c i * (w (e i) ⬝ᵥ x) := by
    intro x
    have hx : x = ∑ i, (w (e i) ⬝ᵥ x) • u i := by
      apply hLi
      rw [map_sum]
      ext j
      simp [hu, hL, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [dotProduct_sum, dotProduct_smul, c, mul_comm]
  have hc : ∀ i, c i ≠ 0 := by
    intro i hi
    have h0 : u i = 0 := by
      refine hw.eq_zero_of_card_le (insert p ((Finset.univ.erase i).map e)) ?_ ?_
      · rw [Finset.card_insert_of_notMem (by simp [hep]), Finset.card_map,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      · intro k hk
        rcases Finset.mem_insert.1 hk with rfl | hk
        · exact hi
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hk
          rw [huij, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
    have := huij i i
    rw [h0, dotProduct_zero, Pi.single_eq_same] at this
    exact zero_ne_one this
  -- the open dense set of vectors for which no partial sum vanishes
  let ℓ : Finset (Fin N) → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun S =>
    ∑ i ∈ S, c i • (LinearMap.proj i ∘ₗ L)
  have hℓ : ∀ S x, ℓ S x = ∑ i ∈ S, c i * (w (e i) ⬝ᵥ x) := fun S x => by simp [ℓ, hL]
  have hker : ∀ S : Finset (Fin N), S.Nonempty → LinearMap.ker (ℓ S) ≠ ⊤ := by
    rintro S ⟨i, hi⟩ h
    have h1 : ℓ S (u i) = 0 := by
      rw [← LinearMap.mem_ker, h]
      trivial
    rw [hℓ, Finset.sum_eq_single_of_mem i hi fun j _ hj => by
      rw [huij, Pi.single_eq_of_ne hj, mul_zero], huij, Pi.single_eq_same, mul_one] at h1
    exact hc i h1
  let I := {S : Finset (Fin N) // S.Nonempty}
  refine ⟨⋂ S : I, (LinearMap.ker (ℓ S.1) : Set (Fin N → ℝ))ᶜ,
    isOpen_iInter_of_finite fun S => (Submodule.isClosed_of_finiteDimensional _).isOpen_compl,
    dense_iInter_of_isOpen (fun S => (Submodule.isClosed_of_finiteDimensional _).isOpen_compl)
      fun S => ?_, fun x hx y hxy => ?_⟩
  · rw [← interior_eq_empty_iff_dense_compl]
    by_contra h
    exact hker S.1 S.2 (Submodule.eq_top_of_nonempty_interior' _ (Set.nonempty_iff_ne_empty.2 h))
  · have hx' : ∀ S : Finset (Fin N), S.Nonempty → ∑ i ∈ S, c i * (w (e i) ⬝ᵥ x) ≠ 0 := by
      intro S hS h
      rw [← hℓ] at h
      exact Set.mem_iInter.1 hx ⟨S, hS⟩ h
    let S : Finset (Fin N) := {i | w (e i) ⬝ᵥ y ≠ w (e i) ⬝ᵥ x}
    let S' : Finset (Fin N) := {i | w (e i) ⬝ᵥ y ≠ -(w (e i) ⬝ᵥ x)}
    have hy : ∀ i, w (e i) ⬝ᵥ y = w (e i) ⬝ᵥ x ∨ w (e i) ⬝ᵥ y = -(w (e i) ⬝ᵥ x) := fun i =>
      abs_eq_abs.1 (hxy (e i)).symm
    rcases abs_eq_abs.1 (hxy p).symm with h | h
    · left
      apply hLi
      ext i
      by_contra hi
      refine hx' S ⟨i, by simpa [S, hL] using hi⟩ ?_
      have h1 : ∑ i, c i * (w (e i) ⬝ᵥ x - w (e i) ⬝ᵥ y) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [← hexp, ← hexp, h, sub_self]
      have h2 : ∑ i, c i * (w (e i) ⬝ᵥ x - w (e i) ⬝ᵥ y) =
          2 * ∑ i ∈ S, c i * (w (e i) ⬝ᵥ x) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h3
        · rw [(hy i).resolve_left h3]
          ring
        · rw [not_not.1 h3, sub_self, mul_zero]
      linarith
    · right
      apply hLi
      ext i
      by_contra hi
      rw [map_neg, Pi.neg_apply] at hi
      refine hx' S' ⟨i, by simpa [S', hL] using hi⟩ ?_
      have h1 : ∑ i, c i * (w (e i) ⬝ᵥ x + w (e i) ⬝ᵥ y) = 0 := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← hexp, ← hexp, h, add_neg_cancel]
      have h2 : ∑ i, c i * (w (e i) ⬝ᵥ x + w (e i) ⬝ᵥ y) =
          2 * ∑ i ∈ S', c i * (w (e i) ⬝ᵥ x) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h3
        · rw [(hy i).resolve_right h3]
          ring
        · rw [not_not.1 h3, add_neg_cancel, mul_zero]
      linarith

end TopComb.PhaseRetrieval
