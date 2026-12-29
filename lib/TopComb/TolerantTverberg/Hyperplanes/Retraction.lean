module

public import TopComb.TolerantTverberg.Hyperplanes.Defs
public import Mathlib.Topology.Order.Lattice

/-!
# A retraction onto the regression hull

Hyperplanes are given by `a i ⬝ᵥ x = b i`, `i ∈ Y`.

* `mem_regressionHull_iff`: a point `p` is outside of the hull `D(Y)` exactly if there is a vector
  `v ≠ 0` such that `a i ⬝ᵥ v` and `a i ⬝ᵥ p - b i` have the same nonzero sign for all `i ∈ Y`.
* `regressionHull_mono`, `mem_regressionHull_of_dotProduct_eq`, `regressionHull_empty`.
* `exists_continuous_retraction_regressionHull`: for `Y ≠ ∅` the hull `D(Y)` is a retract of `ℝ^d`.

The complement of `D(Y)` is a disjoint union of finitely many open cells, one for each sign vector
`σ` of the form `i ↦ sign (a i ⬝ᵥ v)` without zeros. In the cell of `σ` a point is moved in the
fixed direction `-v_σ` until it meets the first hyperplane. The length of this way is a continuous
function on `ℝ^d` that vanishes outside of the cell, so the retraction is the identity minus a
finite sum of continuous functions.

Source: M. Kim, A. Lopez, J. Seo, P. Soberón, *Topological Tverberg theorems with tolerance*,
arXiv:2612.30206, proof of Corollary 1.4. There the hull is contractible by a lemma of P. Schnider
and P. Soberón; the retraction replaces this lemma.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

variable {d : ℕ} {ι : Type*} {a : ι → Fin d → ℝ} {b : ι → ℝ} {Y Z : Set ι} {p : Fin d → ℝ}

/-- The hull grows with the family of hyperplanes. -/
theorem regressionHull_mono (h : Y ⊆ Z) : regressionHull a b Y ⊆ regressionHull a b Z :=
  fun _ hp v hv => (hp v hv).imp fun _ hi => ⟨h hi.1, hi.2⟩

/-- The hull contains the hyperplanes of the family. -/
theorem mem_regressionHull_of_dotProduct_eq {i : ι} (hi : i ∈ Y) (hp : a i ⬝ᵥ p = b i) :
    p ∈ regressionHull a b Y :=
  fun _ _ => ⟨i, hi, Or.inr ⟨0, le_rfl, by simpa using hp⟩⟩

/-- For `d ≥ 1` the hull of the empty family is empty. -/
theorem regressionHull_empty (hd : 1 ≤ d) : regressionHull a b ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨i, hi, -⟩ := hp (Pi.single ⟨0, hd⟩ 1) (by simp)
  exact hi

/-- The ray from `p` in direction `v` meets or is parallel to the hyperplane `i` unless
`a i ⬝ᵥ p - b i` and `a i ⬝ᵥ v` have the same nonzero sign. By convention `x / 0 = 0`. -/
private theorem ray_iff (i : ι) (p v : Fin d → ℝ) :
    (a i ⬝ᵥ v = 0 ∨ ∃ s : ℝ, 0 ≤ s ∧ a i ⬝ᵥ (p + s • v) = b i) ↔
      (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ v) ≤ 0 := by
  by_cases hv : a i ⬝ᵥ v = 0
  · simp [hv]
  simp only [hv, false_or, dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor
  · rintro ⟨s, hs, h⟩
    have : a i ⬝ᵥ p - b i = -s * (a i ⬝ᵥ v) := by linarith
    rw [this, mul_div_cancel_right₀ _ hv]
    linarith
  · intro h
    refine ⟨-((a i ⬝ᵥ p - b i) / (a i ⬝ᵥ v)), by linarith, ?_⟩
    field_simp
    ring

/-- The hull in terms of the quotients of `a i ⬝ᵥ p - b i` and `a i ⬝ᵥ v`, with the convention
`x / 0 = 0`: a quotient is positive exactly if both numbers have the same nonzero sign. -/
theorem mem_regressionHull_iff : p ∈ regressionHull a b Y ↔
    ∀ v : Fin d → ℝ, v ≠ 0 → ∃ i ∈ Y, (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ v) ≤ 0 := by
  simp only [regressionHull, Set.mem_ofPred_eq, ray_iff]

/-- **The regression hull of a nonempty finite family of hyperplanes is a retract of `ℝ^d`.**
Vectors `a i = 0` are allowed. -/
theorem exists_continuous_retraction_regressionHull [Finite ι] (a : ι → Fin d → ℝ) (b : ι → ℝ)
    (hY : Y.Nonempty) : ∃ ρ : (Fin d → ℝ) → Fin d → ℝ, Continuous ρ ∧
      (∀ p, ρ p ∈ regressionHull a b Y) ∧ ∀ p ∈ regressionHull a b Y, ρ p = p := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hne : (univ : Finset Y).Nonempty := by
    have := hY.to_subtype
    exact univ_nonempty
  -- the direction of a sign vector, and `0` if the sign vector does not occur
  let w : (Y → SignType) → Fin d → ℝ := fun σ =>
    if h : ∃ v : Fin d → ℝ, ∀ i : Y, SignType.sign (a i ⬝ᵥ v) = σ i then h.choose else 0
  have hw : ∀ (v : Fin d → ℝ) (i : Y),
      SignType.sign (a i ⬝ᵥ w fun j => SignType.sign (a j ⬝ᵥ v)) = SignType.sign (a i ⬝ᵥ v) := by
    intro v
    have h : ∃ v' : Fin d → ℝ, ∀ i : Y,
      SignType.sign (a i ⬝ᵥ v') = SignType.sign (a i ⬝ᵥ v) := ⟨v, fun _ => rfl⟩
    simp only [w, dite_eq_left h]
    exact h.choose_spec
  have hw0 : ∀ σ (i : Y), a i ⬝ᵥ w σ ≠ 0 → SignType.sign (a i ⬝ᵥ w σ) = σ i := by
    intro σ i hi
    by_cases h : ∃ v : Fin d → ℝ, ∀ i : Y, SignType.sign (a i ⬝ᵥ v) = σ i
    · simp only [w, dite_eq_left h]
      exact h.choose_spec i
    · have h0 : w σ = 0 := dite_eq_right h
      simp [h0] at hi
  -- the length of the way from `p` to the first hyperplane
  let m : (Y → SignType) → (Fin d → ℝ) → ℝ := fun σ p =>
    univ.inf' hne fun i : Y => (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ w σ)
  let s : (Y → SignType) → (Fin d → ℝ) → ℝ := fun σ p => max 0 (m σ p)
  have hs : ∀ σ, Continuous (s σ) := by
    intro σ
    refine continuous_const.max (Continuous.finset_inf'_apply hne fun i _ => ?_)
    exact (((continuous_const.dotProduct continuous_id).sub continuous_const).div_const _)
  have hpos : ∀ σ p, s σ p ≠ 0 → ∀ i : Y, 0 < (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ w σ) := by
    intro σ p h i
    have h1 : 0 < m σ p := by
      by_contra h'
      exact h (max_eq_left (not_lt.1 h'))
    exact h1.trans_le (inf'_le _ (mem_univ i))
  have hsign : ∀ {x y : ℝ}, 0 < x / y → SignType.sign x = SignType.sign y := by
    intro x y h
    rcases div_pos_iff.1 h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [sign_pos hx, sign_pos hy]
    · rw [sign_neg hx, sign_neg hy]
  have hσ : ∀ σ p, s σ p ≠ 0 → σ = fun i : Y => SignType.sign (a i ⬝ᵥ p - b i) := by
    intro σ p h
    funext i
    have h1 := hpos σ p h i
    rw [hsign h1, hw0 σ i]
    rintro h0
    simp [h0] at h1
  have hs0 : ∀ p ∈ regressionHull a b Y, ∀ σ, s σ p = 0 := by
    intro p hp σ
    by_contra h
    have h0 : w σ ≠ 0 := by
      intro h0
      have := hpos σ p h hne.choose
      simp [h0] at this
    obtain ⟨i, hi, hi'⟩ := mem_regressionHull_iff.1 hp _ h0
    exact (hpos σ p h ⟨i, hi⟩).not_ge hi'
  refine ⟨fun p => p - ∑ σ, s σ p • w σ, ?_, fun p => ?_, fun p hp => ?_⟩
  · exact continuous_id.sub (continuous_finsetSum _ fun σ _ => (hs σ).smul continuous_const)
  · by_cases hp : p ∈ regressionHull a b Y
    · simpa [hs0 p hp] using hp
    · simp only [mem_regressionHull_iff, not_forall, not_exists, not_and, not_le] at hp
      obtain ⟨v, -, hv⟩ := hp
      let σ : Y → SignType := fun i => SignType.sign (a i ⬝ᵥ v)
      have hσp : σ = fun i : Y => SignType.sign (a i ⬝ᵥ p - b i) :=
        funext fun i => (hsign (hv i i.2)).symm
      have hq : ∀ i : Y, 0 < (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ w σ) := by
        intro i
        have h1 : SignType.sign (a i ⬝ᵥ p - b i) = SignType.sign (a i ⬝ᵥ w σ) :=
          (hsign (hv i i.2)).trans (hw v i).symm
        have h2 : a i ⬝ᵥ p - b i ≠ 0 := by
          intro h0
          have := hv i i.2
          simp [h0] at this
        rcases lt_or_gt_of_ne h2 with h2 | h2
        · rw [sign_neg h2, eq_comm, sign_eq_neg_one_iff] at h1
          exact div_pos_of_neg_of_neg h2 h1
        · rw [sign_pos h2, eq_comm, sign_eq_one_iff] at h1
          exact div_pos h2 h1
      obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' hne fun i : Y => (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ w σ)
      have hsσ : s σ p = (a i ⬝ᵥ p - b i) / (a i ⬝ᵥ w σ) := by
        simp only [s, m, hi]
        exact max_eq_right (hq i).le
      have hsum : ∑ τ, s τ p • w τ = s σ p • w σ := by
        refine sum_eq_single σ (fun τ _ hτ => ?_) (by simp)
        have : s τ p = 0 := by
          by_contra h
          exact hτ ((hσ τ p h).trans hσp.symm)
        rw [this, zero_smul]
      have h0 : a i ⬝ᵥ w σ ≠ 0 := by
        intro h0
        have := hq i
        simp [h0] at this
      refine mem_regressionHull_of_dotProduct_eq i.2 ?_
      simp only [hsum]
      rw [hsσ, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ h0]
      ring
  · simp [hs0 p hp]

end TopComb.TolerantTverberg
