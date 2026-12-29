module

public import SymRestr.Section
public import SymRestr.Weights
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Forms without symmetric restrictions for the torus

* `SymRestr.isOpen_dense_of_commute`: Lemma 2.1(ii) for a linear space of skew operators that
  commute with `G`;
* `SymRestr.torusRank d s`: the rank `rk E_d` of the bundle for the torus `Tˢ`; it is the dimension
  of the forms of degree `d` modulo the invariant ones (`SymRestr.finrank_quotient_torus`);
* `SymRestr.theorem_A_lower`: if `∑ᵢ rk E_{dᵢ} > 2s(n - s - 1)`, then the tuples of forms on `ℝⁿ`
  without a common `Tˢ`-symmetric restriction form an open dense set.
-/

@[expose] public section

noncomputable section

open Set Topology Module NormedSpace

namespace SymRestr

local notation "𝔬(" V ")" => skewAdjoint.submodule ℝ (V →L[ℝ] V)

section Commute

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Lemma 2.1(ii) for a linear space `𝔥` of skew operators that commute with the elements of `G`,
for example the Lie algebra of the centralizer of `G`. -/
theorem isOpen_dense_of_commute {m : ℕ} {d : Fin m → ℕ} (G : Subgroup (U ≃ₗᵢ[ℝ] U))
    {𝔥 : Submodule ℝ (U →L[ℝ] U)} (h𝔥 : 𝔥 ≤ 𝔬(U)) (hcomm : ∀ A ∈ 𝔥, ∀ g ∈ G, ∀ y, A (g y) = g (A y))
    (hdim : finrank ℝ U * finrank ℝ E < ∑ i, finrank ℝ (Form U (d i) ⧸ invariantForms G (d i)) +
      finrank ℝ 𝔥 + finrank ℝ U * (finrank ℝ U + 1) / 2) :
    IsOpen {P : ∀ i, Form E (d i) | ¬HasCommonRestriction G P} ∧
      Dense {P : ∀ i, Form E (d i) | ¬HasCommonRestriction G P} := by
  refine lemma_2_1_ii G h𝔥 (fun A hA => ?_) hdim
  let e : U →ₗᵢ[ℝ] U := ⟨(exp A).toLinearMap, norm_exp_apply (h𝔥 hA)⟩
  let h : U ≃ₗᵢ[ℝ] U := LinearIsometryEquiv.ofSurjective e
    fun y => ⟨exp (-A) y, exp_apply_exp_neg A y⟩
  refine ⟨h, Subgroup.mem_normalizer_iff.2 fun g => ?_, fun y => rfl⟩
  have hc (g : U ≃ₗᵢ[ℝ] U) (hg : g ∈ G) : h * g = g * h := by
    ext y
    have h1 : Commute A (g.toLinearIsometry.toContinuousLinearMap : U →L[ℝ] U) :=
      ContinuousLinearMap.ext fun y => hcomm A hA g hg y
    have : NormedAlgebra ℚ (U →L[ℝ] U) := .restrictScalars ℚ ℝ _
    exact congrArg (fun B : U →L[ℝ] U => B y) h1.exp_left.eq
  refine ⟨fun hg => by rwa [hc g hg, mul_inv_cancel_right], fun hg => ?_⟩
  have h2 := hc _ hg
  have h3 : h * g * h⁻¹ = g := by
    refine mul_left_cancel (a := h) ?_
    rw [h2, inv_mul_cancel_right]
  rwa [h3] at hg

end Commute

/-! ### The rank -/

variable {s d : ℕ}

/-- The rank `rk E_d = C(2s + d - 1, d) - ε_d C(s + d/2 - 1, d/2)`, where `ε_d` is `1` for even `d`
and `0` for odd `d`. -/
def torusRank (d s : ℕ) : ℕ :=
  (2 * s + d - 1).choose d - if Even d then (s + d / 2 - 1).choose (d / 2) else 0

theorem ncard_degree_eq {ι : Type*} [Fintype ι] (d : ℕ) :
    {m : ι →₀ ℕ | m.degree = d}.ncard = (Fintype.card ι + d - 1).choose d := by
  classical
  rw [← Finset.card_univ, ← Finset.card_finsuppAntidiag_nat_eq_choose, ← ncard_coe_finset]
  congr 1
  ext m
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem ncard_weight_eq_zero (s d : ℕ) : {m : ExpPair s | m.degree = d ∧ weight m = 0}.ncard =
    if Even d then (s + d / 2 - 1).choose (d / 2) else 0 := by
  have hw {m : ExpPair s} (h : weight m = 0) (j : Fin s) : m (.inr j) = m (.inl j) := by
    have := congrFun h j
    simp only [weight, Pi.zero_apply] at this
    omega
  split_ifs with hd
  · obtain ⟨r, rfl⟩ := hd
    rw [show (r + r) / 2 = r by omega]
    have h := ncard_degree_eq (ι := Fin s) r
    rw [Fintype.card_fin] at h
    rw [← h]
    let F : (Fin s →₀ ℕ) → ExpPair s := fun a =>
      Finsupp.equivFunOnFinite.symm (Sum.elim a a)
    have hF : Function.Injective F := fun a b h => Finsupp.ext fun j => by
      simpa [F] using DFunLike.congr_fun h (Sum.inl j)
    rw [← ncard_image_of_injective _ hF]
    congr 1
    ext m
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Finsupp.equivFunOnFinite.symm fun j => m (.inl j), ?_, ?_⟩
      · rw [degree_eq_sum] at h1
        simp only [hw h2] at h1
        change Finsupp.degree _ = r
        rw [Finsupp.degree_eq_sum]
        change ∑ j, m (.inl j) = r
        omega
      · ext i
        rcases i with j | j
        · rfl
        · exact (hw h2 j).symm
    · rintro ⟨a, ha, rfl⟩
      refine ⟨?_, funext fun j => sub_self _⟩
      have ha : a.degree = r := ha
      rw [Finsupp.degree_eq_sum] at ha
      rw [degree_eq_sum]
      change ∑ j, a j + ∑ j, a j = r + r
      rw [ha]
  · refine (congrArg ncard (eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro m ⟨h1, h2⟩
    refine hd ⟨∑ j, m (.inl j), ?_⟩
    rw [degree_eq_sum] at h1
    simp only [hw h2] at h1
    exact h1.symm

/-- The rank is twice the number of positive weights. -/
theorem two_mul_card_weightIndex (s d : ℕ) :
    2 * Fintype.card (WeightIndex s d) = torusRank d s := by
  set B : Set (ExpPair s) := {m | m.degree = d ∧ IsPos (weight m)}
  set Z : Set (ExpPair s) := {m | m.degree = d ∧ weight m = 0}
  have hfin := finite_degree_eq s d
  have hB : B.Finite := hfin.subset fun m h => h.1
  have hZ : Z.Finite := hfin.subset fun m h => h.1
  have h1 : {m : ExpPair s | m.degree = d} = (B ∪ swapPair '' B) ∪ Z := by
    ext m
    constructor
    · intro hd
      by_cases h0 : weight m = 0
      · exact .inr ⟨hd, h0⟩
      · rcases isPos_or_neg h0 with h | h
        · exact .inl (.inl ⟨hd, h⟩)
        · exact .inl (.inr ⟨swapPair m, ⟨(degree_swapPair m).trans hd, by rwa [weight_swapPair]⟩,
            swapPair_swapPair m⟩)
    · rintro ((h | ⟨m, h, rfl⟩) | h)
      · exact h.1
      · exact (degree_swapPair m).trans h.1
      · exact h.1
  have h2 : Disjoint B (swapPair '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨-, h⟩ ⟨m, ⟨-, h'⟩, rfl⟩
    rw [weight_swapPair] at h
    exact h'.not_neg h
  have h3 : Disjoint (B ∪ swapPair '' B) Z := by
    rw [Set.disjoint_left]
    rintro _ (⟨-, h⟩ | ⟨m, ⟨-, h⟩, rfl⟩) ⟨-, h0⟩
    · exact h.ne_zero h0
    · rw [weight_swapPair, neg_eq_zero] at h0
      exact h.ne_zero h0
  have h4 := congrArg ncard h1
  rw [ncard_union_eq h3 (hB.union (hB.image _)) hZ, ncard_union_eq h2 hB (hB.image _),
    ncard_image_of_injective _ swapPair_injective, ncard_degree_eq, ncard_weight_eq_zero,
    Fintype.card_sum, Fintype.card_fin, ← two_mul s] at h4
  have h5 : B.ncard = Fintype.card (WeightIndex s d) := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [torusRank, h4, h5]
  omega

/-- The space of the forms of degree `d` on `ℂˢ` modulo the `Tˢ`-invariant ones has dimension
`rk E_d`. -/
theorem finrank_quotient_torus (s d : ℕ) :
    finrank ℝ (Form (CSpace s) d ⧸ invariantForms (torusGroup s) d) = torusRank d s := by
  have h1 : invariantForms (torusGroup s) d = LinearMap.ker (weightMap s d) := by
    ext Q
    exact weightMap_eq_zero_iff.symm
  rw [h1, ((weightMap s d).quotKerEquivOfSurjective weightMap_surjective).finrank_eq,
    ← two_mul_card_weightIndex, finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-! ### The Lie algebra of the torus -/

/-- The operators `z ↦ (iθ₁z₁, …, iθₛzₛ)`, the Lie algebra of the torus. -/
def torusLie (s : ℕ) : (Fin s → ℝ) →ₗ[ℝ] CSpace s →L[ℝ] CSpace s where
  toFun θ := LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun j => θ j * Complex.I * z j
      map_add' := fun z w => by ext j; simp [mul_add]
      map_smul' := fun c z => by ext j; simp [mul_left_comm] }
  map_add' θ η := by ext z j; simp [add_mul]
  map_smul' c θ := by ext z j; simp [mul_assoc]

theorem torusLie_apply (θ : Fin s → ℝ) (z : CSpace s) (j : Fin s) :
    torusLie s θ z j = θ j * Complex.I * z j := rfl

theorem torusLie_injective : Function.Injective (torusLie s) := fun θ η h => funext fun j => by
  have := congrArg (fun A : CSpace s →L[ℝ] CSpace s => A (coordVec j 1) j) h
  simpa [torusLie_apply] using this

theorem torusLie_mem_skew (θ : Fin s → ℝ) : torusLie s θ ∈ 𝔬(CSpace s) := by
  change star _ = -_
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z w => ?_).symm
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change inner ℝ (-(torusLie s θ z j)) (w j) = inner ℝ (z j) (torusLie s θ w j)
  simp only [torusLie_apply, Complex.inner]
  simp
  ring

/-! ### Theorem A, lower bound -/

/-- **Theorem A, lower bound.** If `∑ᵢ rk E_{dᵢ} > 2s(n - s - 1)`, then the tuples of forms of
degrees `d₁, …, dₘ` on `ℝⁿ` without a common `Tˢ`-symmetric restriction form an open dense set. -/
theorem theorem_A_lower {n m : ℕ} {d : Fin m → ℕ}
    (h : 2 * s * n < ∑ i, torusRank (d i) s + 2 * s * (s + 1)) :
    IsOpen {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬HasCommonRestriction (torusGroup s) P} ∧
      Dense {P : ∀ i, Form (EuclideanSpace ℝ (Fin n)) (d i) |
        ¬HasCommonRestriction (torusGroup s) P} := by
  refine isOpen_dense_of_commute (torusGroup s) (𝔥 := LinearMap.range (torusLie s)) ?_ ?_ ?_
  · rintro _ ⟨θ, rfl⟩
    exact torusLie_mem_skew θ
  · rintro _ ⟨θ, rfl⟩ _ ⟨t, rfl⟩ z
    ext j
    rw [torusLie_apply, torusRotation_apply, torusRotation_apply, torusLie_apply]
    ring
  · simp only [finrank_quotient_torus]
    rw [LinearMap.finrank_range_of_inj torusLie_injective, finrank_cspace,
      finrank_euclideanSpace_fin, finrank_fin_fun, show 2 * s * (2 * s + 1) / 2 = s * (2 * s + 1) by
        rw [mul_assoc]; exact Nat.mul_div_cancel_left _ two_pos]
    nlinarith

/-- **Theorem A, lower bound for `n_{Tˢ}`.** -/
theorem not_alwaysRestricts_torus {n m : ℕ} {d : Fin m → ℕ}
    (h : 2 * s * n < ∑ i, torusRank (d i) s + 2 * s * (s + 1)) :
    ¬AlwaysRestricts (torusGroup s) d n := fun h' =>
  let ⟨P, hP⟩ := (theorem_A_lower h).2.nonempty
  hP (h' P)

end SymRestr
