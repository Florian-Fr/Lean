module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

/-!
# The index of a real quadratic form

The index of a quadratic form `Q` on a real vector space of finite dimension is the number of
positive minus the number of negative squares in a diagonal form of `Q`.

* `TopComb.FramedManifolds.quadIndex_neg`, `TopComb.FramedManifolds.quadIndex_smul_of_pos`;
* `TopComb.FramedManifolds.quadIndex_prod` and `TopComb.FramedManifolds.quadIndex_pi`: the index is
  additive for orthogonal sums;
* `TopComb.FramedManifolds.quadIndex_eq_zero_of_isotropic`: a nondegenerate form that vanishes on a
  subspace of at least half the dimension has index `0`.
-/

noncomputable section

open Module QuadraticForm QuadraticMap

namespace TopComb.FramedManifolds

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- **The index** (signature) of a real quadratic form: the largest dimension of a subspace on which
the form is positive definite minus the largest dimension of a subspace on which it is negative
definite. -/
def quadIndex (Q : QuadraticForm ℝ V) : ℤ := (sigPos Q : ℤ) - sigNeg Q

theorem quadIndex_eq_of_equivalent {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ W}
    (h : Q.Equivalent Q') : quadIndex Q = quadIndex Q' := by
  rw [quadIndex, quadIndex, h.sigPos_eq, h.sigNeg_eq]

/-- The index is invariant under linear equivalences that carry one form to the other. -/
theorem quadIndex_eq_of_linearEquiv {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (h : ∀ x, Q' (e x) = Q x) : quadIndex Q = quadIndex Q' :=
  quadIndex_eq_of_equivalent ⟨⟨e, h⟩⟩

@[simp]
theorem quadIndex_neg (Q : QuadraticForm ℝ V) : quadIndex (-Q) = -quadIndex Q := by
  rw [quadIndex, quadIndex, sigPos_neg, sigNeg_neg, neg_sub]

@[simp]
theorem quadIndex_zero : quadIndex (0 : QuadraticForm ℝ V) = 0 := by
  have h := quadIndex_neg (0 : QuadraticForm ℝ V)
  rw [neg_zero] at h
  omega

/-- A positive factor does not change the index. -/
theorem quadIndex_smul_of_pos (Q : QuadraticForm ℝ V) {c : ℝ} (hc : 0 < c) :
    quadIndex (c • Q) = quadIndex Q := by
  refine quadIndex_eq_of_linearEquiv
    (LinearEquiv.smulOfNeZero ℝ V (√c) (Real.sqrt_pos.2 hc).ne') fun x => ?_
  change Q (√c • x) = c • Q x
  rw [QuadraticMap.map_smul, Real.mul_self_sqrt hc.le]

/-- The index of a multiple of a form of index `0` is `0`. -/
theorem quadIndex_smul_eq_zero {Q : QuadraticForm ℝ V} (h : quadIndex Q = 0) (c : ℝ) :
    quadIndex (c • Q) = 0 := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [show c • Q = -((-c) • Q) from
        QuadraticMap.ext fun x => by simp, quadIndex_neg,
      quadIndex_smul_of_pos Q (neg_pos.2 hc), h, neg_zero]
  · rw [zero_smul, quadIndex_zero]
  · rw [quadIndex_smul_of_pos Q hc, h]

/-- The index of a weighted sum of squares. -/
theorem quadIndex_weightedSumSquares {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    quadIndex (weightedSumSquares ℝ w) = ∑ i, (SignType.sign (w i) : ℤ) := by
  classical
  rw [quadIndex, sigPos_weightedSumSquares, sigNeg_weightedSumSquares,
    Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Set.toFinset_ofPred,
    Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (w i) 0 with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- **Orthogonal sums of a finite family**: the index is additive. -/
theorem quadIndex_pi {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)] (Q : ∀ i, QuadraticForm ℝ (V i)) :
    quadIndex (QuadraticMap.pi Q) = ∑ i, quadIndex (Q i) := by
  classical
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hw (i) : ∃ w : Fin (finrank ℝ (V i)) → ℝ, (Q i).Equivalent (weightedSumSquares ℝ w) :=
    (Q i).equivalent_weightedSumSquares
  choose w hw using hw
  have e : (QuadraticMap.pi Q).Equivalent
      (weightedSumSquares ℝ fun z : Σ i, Fin (finrank ℝ (V i)) => w z.1 z.2) := by
    let e (i) := (hw i).some
    refine ⟨⟨(LinearEquiv.piCongrRight fun i => (e i).toLinearEquiv).trans
      (LinearEquiv.piCurry ℝ fun _ _ => ℝ).symm, fun x => ?_⟩⟩
    have hx (i) : ∑ j, w i j • (e i (x i) j * e i (x i) j) = Q i (x i) := by
      rw [← (e i).map_app (x i), weightedSumSquares_apply]
    change weightedSumSquares ℝ (fun z : Σ i, Fin (finrank ℝ (V i)) => w z.1 z.2)
      (fun z => e z.1 (x z.1) z.2) = QuadraticMap.pi Q x
    rw [weightedSumSquares_apply, Fintype.sum_sigma, pi_apply]
    exact Finset.sum_congr rfl fun i _ => hx i
  rw [quadIndex_eq_of_equivalent e, quadIndex_weightedSumSquares, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => by
    rw [quadIndex_eq_of_equivalent (hw i), quadIndex_weightedSumSquares]

/-- **Orthogonal sums**: the index is additive. -/
theorem quadIndex_prod [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (Q : QuadraticForm ℝ V)
    (Q' : QuadraticForm ℝ W) : quadIndex (Q.prod Q') = quadIndex Q + quadIndex Q' := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  obtain ⟨w', ⟨e'⟩⟩ := Q'.equivalent_weightedSumSquares
  have h : (Q.prod Q').Equivalent (weightedSumSquares ℝ (Sum.elim w w')) := by
    refine ⟨⟨(e.toLinearEquiv.prodCongr e'.toLinearEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm, fun x => ?_⟩⟩
    change weightedSumSquares ℝ (Sum.elim w w') (Sum.elim (e x.1) (e' x.2)) = Q.prod Q' x
    rw [weightedSumSquares_apply, Fintype.sum_sum_type, QuadraticMap.prod_apply, ← e.map_app,
      ← e'.map_app,
      weightedSumSquares_apply, weightedSumSquares_apply]
    rfl
  rw [quadIndex_eq_of_equivalent h, quadIndex_eq_of_equivalent ⟨e⟩,
    quadIndex_eq_of_equivalent ⟨e'⟩, quadIndex_weightedSumSquares, quadIndex_weightedSumSquares,
    quadIndex_weightedSumSquares, Fintype.sum_sum_type]
  rfl

/-- **Large isotropic subspaces**: a form that vanishes on a subspace `L` with
`2 dim L ≥ dim V + dim rad` has index `0`. -/
theorem quadIndex_eq_zero_of_isotropic' [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
    {L : Submodule ℝ V} (hL : ∀ x ∈ L, Q x = 0)
    (hd : finrank ℝ V + finrank ℝ Q.radical ≤ 2 * finrank ℝ L) : quadIndex Q = 0 := by
  have h₁ := sigPos_add_finrank_le_of_nonpos (Q := Q) (V := L) fun x hx => (hL x hx).le
  have h₂ := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := L) fun x hx => by
    rw [neg_apply, hL x hx, neg_zero]
  have h₃ := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [sigPos_neg] at h₂
  rw [quadIndex]
  omega

/-- **Large isotropic subspaces**: a form with trivial radical that vanishes on a subspace `L` with
`2 dim L ≥ dim V` has index `0`. -/
theorem quadIndex_eq_zero_of_isotropic [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
    (hQ : Q.radical = ⊥) {L : Submodule ℝ V} (hL : ∀ x ∈ L, Q x = 0)
    (hd : finrank ℝ V ≤ 2 * finrank ℝ L) : quadIndex Q = 0 :=
  quadIndex_eq_zero_of_isotropic' hL (by rwa [hQ, finrank_bot, add_zero])

/-- **Subspaces that contain their orthogonal complement**: let the form `Q` vanish on `L`, and let
`β` be a bilinear form such that `L` contains all `a` with `β(a, L) = 0` and such that
`β(b, ·) = β(·, b) = 0` for `b` in the radical of `Q`. Then `Q` has index `0`. -/
theorem quadIndex_eq_zero_of_orthogonal [FiniteDimensional ℝ V] {Q : QuadraticForm ℝ V}
    {L : Submodule ℝ V} (hL : ∀ x ∈ L, Q x = 0) (β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hβ : ∀ a, (∀ b ∈ L, β a b = 0) → a ∈ L)
    (hr : ∀ b ∈ Q.radical, ∀ a, β a b = 0 ∧ β b a = 0) : quadIndex Q = 0 := by
  refine quadIndex_eq_zero_of_isotropic' hL ?_
  have hrL : Q.radical ≤ L := fun b hb => hβ b fun a _ => (hr b hb a).2
  let R : Submodule ℝ L := Q.radical.comap L.subtype
  have hR : finrank ℝ R = finrank ℝ Q.radical :=
    (Submodule.comapSubtypeEquivOfLe hrL).finrank_eq
  let ψ : V →ₗ[ℝ] Dual ℝ L := (Dual.transpose (R := ℝ) L.subtype) ∘ₗ β
  have h₁ : finrank ℝ (LinearMap.ker ψ) ≤ finrank ℝ L :=
    Submodule.finrank_mono fun a ha => hβ a fun b hb => LinearMap.congr_fun ha ⟨b, hb⟩
  have h₂ : finrank ℝ (LinearMap.range ψ) ≤ finrank ℝ R.dualAnnihilator := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨a, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun b hb => (hr b hb a).1
  have h₃ := LinearMap.finrank_range_add_finrank_ker ψ
  have h₄ := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  omega

end TopComb.FramedManifolds
