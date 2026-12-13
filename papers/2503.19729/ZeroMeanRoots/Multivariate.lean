module

public import ZeroMeanRoots.Theorem52
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Theorem 1.2: zeros of multivariate trigonometric polynomials

For a finite spectrum `S ⊆ ℕ^n`, the map `γ = (g_α)_{α ∈ S} : (S¹)^n → ℂ^S`,
`g_α(t) = e^{2πi⟨α, t⟩}` (`trigMap S`), linearizes the multivariate trigonometric polynomials with
spectrum contained in `S`: each of them is `ℓ ∘ γ` for a real-linear functional `ℓ`
(`exists_linearMap_eq_trigMap`). Translation of the torus by `v` acts on `γ` by the block rotation
`z_α ↦ e^{2πi⟨α, v⟩} z_α` (`trigRot S v`, `trigMap_add`); on the subgroup `(ℤ/p)^n` this is a
linear representation (`trigRep S p`) without nonzero fixed vectors when every `α ∈ S` has a
coordinate not divisible by `p` (`trigRep_fix`).

Theorem 1.2 (`theorem_1_2`) follows from Theorem 5.2 for `ℂ^S ≅ ℝ^{2|S|}`, `2|S| ≤ p^n − 2`:
some closed ball `B` of radius `r` carries a zero of every `ℓ ∘ γ`; for another center, the
translate of `f` by the difference of the centers is again of the form `ℓ' ∘ γ` (the torus form
of Remark 3.2), so `f` has a zero on every closed ball of radius `r`.
-/

noncomputable section

namespace ZeroMeanRoots

open Metric Module Real

variable {n : ℕ}

/-- The pairing `⟨α, t⟩ = Σ_i α_i t_i ∈ S¹` of `α ∈ ℕ^n` with `t ∈ (S¹)^n`. -/
def pairing (α : Fin n → ℕ) : Torus n →+ S1 where
  toFun t := ∑ i, α i • t i
  map_zero' := by simp
  map_add' s t := by simp [Finset.sum_add_distrib]

theorem pairing_apply (α : Fin n → ℕ) (t : Torus n) : pairing α t = ∑ i, α i • t i := rfl

theorem continuous_pairing (α : Fin n → ℕ) : Continuous (pairing α) := by
  change Continuous fun t : Torus n => ∑ i, α i • t i
  exact continuous_finsetSum _ fun i _ =>
    (continuous_nsmul (α i)).comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

theorem pairing_toTorus (α : Fin n → ℕ) (u : Fin n → ℝ) :
    pairing α (toTorus u) = ((∑ i, (α i : ℝ) * u i : ℝ) : S1) := by
  have h := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun i => (α i : ℝ) * u i) Finset.univ
  rw [pairing_apply]
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toTorus, PiLp.toLp_apply, ← nsmul_eq_mul]
  rfl

/-- The pairing of `α` with the grid point `(k₁/p, …, kₙ/p)` is `(Σ_i α_i k_i)/p`. -/
theorem pairing_gridPt (α : Fin n → ℕ) {p : ℕ} [NeZero p] (k : Fin n → ZMod p) :
    pairing α (gridPt n p k) = ZMod.toAddCircle (∑ i, α i • k i) := by
  rw [pairing_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, gridPt_apply]

/-- The map `γ = (e^{2πi⟨α, t⟩})_{α ∈ S} : (S¹)^n → ℂ^S`. -/
def trigMap (S : Finset (Fin n → ℕ)) (t : Torus n) : S → ℂ :=
  fun α => (AddCircle.toCircle (pairing α.1 t) : ℂ)

theorem continuous_trigMap (S : Finset (Fin n → ℕ)) : Continuous (trigMap S) :=
  continuous_pi fun α => continuous_subtype_val.comp
    (AddCircle.continuous_toCircle.comp (continuous_pairing α.1))

/-- The block rotation `z_α ↦ e^{2πi⟨α, v⟩} z_α` of `ℂ^S` by which the translation by `v` acts. -/
def trigRot (S : Finset (Fin n → ℕ)) (v : Torus n) : (S → ℂ) →ₗ[ℝ] (S → ℂ) where
  toFun z α := (AddCircle.toCircle (pairing α.1 v) : ℂ) * z α
  map_add' z w := by
    funext α
    simp [mul_add]
  map_smul' c z := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul]
    ring

theorem trigRot_apply (S : Finset (Fin n → ℕ)) (v : Torus n) (z : S → ℂ) (α : S) :
    trigRot S v z α = (AddCircle.toCircle (pairing α.1 v) : ℂ) * z α := rfl

/-- Translations of the torus act linearly on `γ`. -/
theorem trigMap_add (S : Finset (Fin n → ℕ)) (t v : Torus n) :
    trigMap S (t + v) = trigRot S v (trigMap S t) := by
  funext α
  simp [trigMap, trigRot_apply, map_add, AddCircle.toCircle_add, mul_comm]

/-- The representation of `(ℤ/p)^n` on `ℂ^S` by block rotations. -/
def trigRep (S : Finset (Fin n → ℕ)) (p : ℕ) [NeZero p] :
    Representation ℝ (GridGroup n p) (S → ℂ) where
  toFun g := trigRot S (gridPt n p g.toAdd)
  map_one' := LinearMap.ext fun z => funext fun α => by
    simp [trigRot_apply]
  map_mul' g h := LinearMap.ext fun z => funext fun α => by
    simp [trigRot_apply, map_add, AddCircle.toCircle_add, mul_assoc]

theorem trigRep_apply (S : Finset (Fin n → ℕ)) {p : ℕ} [NeZero p] (g : GridGroup n p) :
    trigRep S p g = trigRot S (gridPt n p g.toAdd) := rfl

/-- If every `α ∈ S` has a coordinate not divisible by `p`, the block rotations have no nonzero
fixed vector. -/
theorem trigRep_fix (S : Finset (Fin n → ℕ)) {p : ℕ} [NeZero p]
    (hdiv : ∀ α ∈ S, ∃ i, ¬ p ∣ α i) (z : S → ℂ) (hz : ∀ g, trigRep S p g z = z) : z = 0 := by
  funext α
  obtain ⟨i, hi⟩ := hdiv α.1 α.2
  by_contra hne
  have h := congrFun (hz (.ofAdd (Pi.single i 1))) α
  rw [trigRep_apply, toAdd_ofAdd, trigRot_apply] at h
  have h1 : (AddCircle.toCircle (pairing α.1 (gridPt n p (Pi.single i 1))) : ℂ) = 1 :=
    mul_right_cancel₀ hne (by rw [h, one_mul])
  have h2 : pairing α.1 (gridPt n p (Pi.single i 1)) = 0 := by
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Subtype.ext h1
  rw [pairing_gridPt, ZMod.toAddCircle_eq_zero] at h2
  have h3 : ∑ j, α.1 j • (Pi.single i 1 : Fin n → ZMod p) j = (α.1 i : ZMod p) := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  rw [h3, ZMod.natCast_eq_zero_iff] at h2
  exact hi h2

/-- `ℂ^S` has real dimension `2|S|`. -/
theorem finrank_trig (S : Finset (Fin n → ℕ)) : finrank ℝ (S → ℂ) = 2 * S.card := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

/-- Every multivariate trigonometric polynomial with spectrum contained in `S` is `ℓ ∘ γ` for a
real-linear functional `ℓ` on `ℂ^S`. -/
theorem exists_linearMap_eq_trigMap {S : Finset (Fin n → ℕ)} {f : Torus n → ℝ}
    (hf : IsMultiTrigPoly S f) : ∃ ℓ : (S → ℂ) →ₗ[ℝ] ℝ, ∀ t, f t = ℓ (trigMap S t) := by
  obtain ⟨a, b, hab⟩ := hf
  let ℓ : (S → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ α : S, (a α.1 * (z α).re + b α.1 * (z α).im)
      map_add' := fun z w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
        ring
      map_smul' := fun c z => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        simp only [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring }
  refine ⟨ℓ, fun t => ?_⟩
  choose u hu using fun i => QuotientAddGroup.mk_surjective (t i)
  have ht : t = toTorus u := by
    ext i
    simp [toTorus, hu i]
  subst ht
  rw [hab, ← Finset.sum_coe_sort S]
  change _ = ∑ α : S, (a α.1 * (trigMap S (toTorus u) α).re + b α.1 * (trigMap S (toTorus u) α).im)
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [trigMap, pairing_toTorus, AddCircle.toCircle_apply_mk, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ring_nf

/-- Theorem 1.2 of arXiv:2503.19729 for every prime `p`, also `p = 2`, and without the hypothesis
`0 ∉ S`, which follows from the divisibility hypothesis. -/
theorem theorem_1_2_of_prime {n p : ℕ} [Fact p.Prime] (S : Finset (Fin n → ℕ))
    (hcard : (S.card : ℝ) ≤ p ^ n / 2 - 1) (hdiv : ∀ α ∈ S, ∃ i, ¬ p ∣ α i)
    {f : Torus n → ℝ} (hf : IsMultiTrigPoly S f) (c : Torus n) :
    ∃ t ∈ closedBall c (radius n p), f t = 0 := by
  have hW : finrank ℝ (S → ℂ) ≤ p ^ n - 2 := by
    rw [finrank_trig]
    have : (2 * S.card + 2 : ℝ) ≤ (p ^ n : ℕ) := by push_cast; linarith
    have : 2 * S.card + 2 ≤ p ^ n := by exact_mod_cast this
    omega
  obtain ⟨c₀, hc₀⟩ := exists_closedBall_forall_eq_zero hW (trigRep S p) (trigRep_fix S hdiv)
    (continuous_trigMap S) fun g t => by rw [translate, trigMap_add, trigRep_apply, toAdd_ofAdd]
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_eq_trigMap hf
  obtain ⟨t, ht, ht0⟩ := hc₀ (ℓ ∘ₗ trigRot S (c - c₀))
  refine ⟨t + (c - c₀), ?_, ?_⟩
  · have h := dist_add_right t c₀ (c - c₀)
    rw [add_sub_cancel] at h
    rw [mem_closedBall, h]
    exact ht
  · rw [hℓ, trigMap_add]
    exact ht0

/-- **Theorem 1.2** of arXiv:2503.19729. Let `p ≥ 3` be a prime, `S ⊆ ℕ^n ∖ {0}` with
`|S| ≤ p^n/2 − 1`, such that every `α ∈ S` has a coordinate not divisible by `p`, and let
`r = √((n − 1)/4 + ((p − 2)/(2p))²)`. Then every multivariate trigonometric polynomial with spectrum
`S` has a zero on every closed ball of radius `r` in `(S¹)^n`. -/
theorem theorem_1_2 {n p : ℕ} [Fact p.Prime] (_hp : 3 ≤ p) (S : Finset (Fin n → ℕ))
    (_hS0 : 0 ∉ S) (hcard : (S.card : ℝ) ≤ p ^ n / 2 - 1) (hdiv : ∀ α ∈ S, ∃ i, ¬ p ∣ α i)
    {f : Torus n → ℝ} (hf : IsMultiTrigPoly S f) (c : Torus n) :
    ∃ t ∈ closedBall c (radius n p), f t = 0 :=
  theorem_1_2_of_prime S hcard hdiv hf c

end ZeroMeanRoots
