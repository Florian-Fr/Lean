module

public import TopComb.Cyclic.Slots
public import TopComb.Index.GIndex
import TopComb.Spaces.Basic
import TopComb.LensSpace.RepresentationZeros

@[expose] public section

/-!
# Zeros of `ℤ/r`-maps on the deleted join `J_n = [r]^{*(n+1)}`

The generator of `ℤ/r` acts on `J_n` by `tupAct (finRotate r)`. Let `ℓ₁, …, ℓ_{k+1} ∈ ℤ/r` be
weights with `ℓ₁ ⋯ ℓ_{k+1} ≠ 0` in `ℤ/r`. If `n ≥ 2k + 2`, every continuous map `J_n → ℂ^{k+1}` that
is equivariant for the action of `ℤ/r` on `ℂ^{k+1}` with these weights has a zero
(`Cyclic.exists_mem_J_eq_zero`). If the product is zero, there may be such maps without zeros; see
`TopComb/Cyclic/Map.lean` and `TopComb/Cyclic/LowDimensions.lean`.

The proof applies `WeightSphere.exists_eq_zero` to the `(n-1)`-connected space
`E_n = |G^{*(n+1)}|`, `G = ℤ/r`, which has an equivariant map to `J_n` (`Cyclic.eToJ`).
-/

noncomputable section

open Finset

namespace TopComb.Cyclic

variable {r n : ℕ} [NeZero r]

/-- The label in the group `ℤ/r` of `i ∈ [r]`. -/
def lab (i : Fin r) : Multiplicative (ZMod r) := Multiplicative.ofAdd (ι i)

theorem lab_bijective : Function.Bijective (lab (r := r)) :=
  Multiplicative.ofAdd.bijective.comp ι_bijective

/-- The map `|G^{*(n+1)}| → J_n`, `G = ℤ/r`, in coordinates. -/
def eToJ (x : GIndex.EG (Multiplicative (ZMod r)) n) : Fin r → Fin (n + 1) → ℝ :=
  fun i v => x.1 ⟨v, lab i⟩

omit [NeZero r] in
theorem continuous_eToJ : Continuous (eToJ (r := r) (n := n)) :=
  continuous_pi fun i => continuous_pi fun v =>
    (continuous_apply (⟨v, lab i⟩ : Σ _ : Fin (n + 1), Multiplicative (ZMod r))).comp
      (AbstractSimplicialComplex.continuous_realization_coe _)

theorem eToJ_mem_J (x : GIndex.EG (Multiplicative (ZMod r)) n) : eToJ x ∈ J r n := by
  refine ⟨fun i v => AbstractSimplicialComplex.Realization.nonneg _ x _, ?_, fun i j hij => ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm, ← h]
    exact Finset.sum_congr rfl fun v _ => lab_bijective.sum_comp fun g => x.1 ⟨v, g⟩
  · rw [disjoint_supp_iff]
    intro v
    rcases TauCeti.realization_apply_eq_zero_of_fst_eq (x := x)
        (v := ⟨v, lab i⟩) (w := ⟨v, lab j⟩) rfl
        (fun h => hij (lab_bijective.1 (eq_of_heq (Sigma.mk.inj h).2))) with h | h
    · simp [eToJ, h]
    · simp [eToJ, h]

/-- The generator of `ℤ/r` acts on `J_n` by the rotation of the labels. -/
theorem eToJ_smul (x : GIndex.EG (Multiplicative (ZMod r)) n) :
    eToJ (Multiplicative.ofAdd (1 : ZMod r) • x) = tupAct (finRotate r) (eToJ x) := by
  funext i v
  have hv : (⟨v, lab i⟩ : Σ _ : Fin (n + 1), Multiplicative (ZMod r)) =
      Multiplicative.ofAdd (1 : ZMod r) • ⟨v, lab ((finRotate r).symm i)⟩ := by
    rw [Sigma.smul_mk, smul_eq_mul, lab, lab, ← ofAdd_add, ι_finRotate_symm, add_sub_cancel]
  rw [eToJ, GIndex.smul_val, hv,
    Finsupp.mapDomain_apply_of_injective (MulAction.injective _)]
  rfl

/-- **Zeros of `ℤ/r`-maps on the deleted join.** Let `ℓ₁, …, ℓ_{k+1} ∈ ℤ/r` with
`ℓ₁ ⋯ ℓ_{k+1} ≠ 0`, and let `n ≥ 2k + 2`. Then every continuous map `φ : J_n → ℂ^{k+1}` whose `i`-th
coordinate is multiplied by `exp(2πi ℓᵢ/r)` under the generator of `ℤ/r` has a zero. -/
theorem exists_mem_J_eq_zero {k : ℕ} (hn : 2 * k + 2 ≤ n) {ℓ : Fin (k + 1) → ZMod r}
    (hℓ : ∏ i, ℓ i ≠ 0) {φ : (Fin r → Fin (n + 1) → ℝ) → Fin (k + 1) → ℂ}
    (hc : ContinuousOn φ (J r n))
    (he : ∀ z ∈ J r n, ∀ i, φ (tupAct (finRotate r) z) i = ψ r (ℓ i) * φ z i) :
    ∃ z ∈ J r n, φ z = 0 := by
  let Φ : GIndex.EG (Multiplicative (ZMod r)) n → EuclideanSpace ℂ (Fin (k + 1)) :=
    fun x => WithLp.toLp 2 (φ (eToJ x))
  have hΦ : Continuous Φ := (PiLp.continuous_toLp 2 _).comp
    (hc.comp_continuous continuous_eToJ eToJ_mem_J)
  have h1 (x : GIndex.EG (Multiplicative (ZMod r)) n) (i : Fin (k + 1)) :
      Φ (Multiplicative.ofAdd (1 : ZMod r) • x) i = ψ r (ℓ i) * Φ x i := by
    change φ (eToJ _) i = _ * φ (eToJ x) i
    rw [eToJ_smul, he _ (eToJ_mem_J x)]
  have h2 (j : ℕ) (x : GIndex.EG (Multiplicative (ZMod r)) n) (i : Fin (k + 1)) :
      Φ (Multiplicative.ofAdd (j : ZMod r) • x) i = ψ r (ℓ i * j) * Φ x i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_comm (j : ZMod r) 1, ofAdd_add, mul_smul, h1, ih, ← mul_assoc,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
  obtain ⟨x, hx⟩ := WeightSphere.exists_eq_zero (φ := Φ) (ℓ := ℓ)
    ((GIndex.isConnBelow_E (G := Multiplicative (ZMod r)) n).mono hn) hℓ hΦ fun a x i => by
      have h := h2 a.toAdd.val x i
      rw [ZMod.natCast_zmod_val] at h
      exact h
  exact ⟨eToJ x, eToJ_mem_J x, by simpa [Φ] using congrArg WithLp.ofLp hx⟩

end TopComb.Cyclic
