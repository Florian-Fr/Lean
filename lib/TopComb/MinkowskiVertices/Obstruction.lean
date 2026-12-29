module

public import TopComb.MinkowskiVertices.Median
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Simultaneous strict maxima

A family of at least three choices in every row, with at least as many rows as
dimensions, admits a selection that no common linear functional strictly maximizes.
A basis test gives a related obstruction for projections of simple polytopes.
-/

noncomputable section

namespace TopComb.MinkowskiVertices

open Finset Module

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- In the binary case with strictly more rows than dimensions, a kernel vector
with zero row sums automatically has at most one positive coefficient per row. -/
lemma rows_kernel {r k : ℕ} (hr : 0 < r) (hd : finrank ℝ F ≤ r)
    (hk : 2 ≤ k) (hb : k = 2 → finrank ℝ F < r)
    (π : (Fin r × Fin k → ℝ) →ₗ[ℝ] F × (Fin r → ℝ))
    (row : ∀ u i, (π u).2 i = ∑ j, u (i, j)) :
    ∃ u, u ≠ 0 ∧ π u = 0 ∧ ∃ p : Fin r → Fin k, ∀ i j, j ≠ p i → u (i, j) ≤ 0 := by
  rcases hk.eq_or_lt with e | h
  · subst k
    have lt : finrank ℝ (F × (Fin r → ℝ)) < finrank ℝ (Fin r × Fin 2 → ℝ) := by
      simp [finrank_prod]
      have := hb rfl
      omega
    obtain ⟨u, hu, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := π) lt)
    have z := LinearMap.mem_ker.mp hu
    refine ⟨u, ne, z, fun i => if u (i, 0) ≤ 0 then 1 else 0, ?_⟩
    intro i j hj
    have s := row u i
    rw [z, Fin.sum_univ_two] at s
    change 0 = _ at s
    by_cases hh : u (i, 0) ≤ 0
    · have e : j ≠ 1 := by simpa [hh] using hj
      have je : j = 0 := by omega
      exact je.symm ▸ hh
    · have e : j ≠ 0 := by simpa [hh] using hj
      have je : j = 1 := by omega
      rw [je]
      linarith
  · let A : Fin r → Fin k → (Fin r × Fin k → ℝ) →ₗ[ℝ] ℝ := fun i j => LinearMap.proj (i, j)
    have hj : Fintype.card (Fin k) = (k - 3) + 3 := by simp; omega
    apply sparse_kernel hr hj A π
    simp [finrank_prod]
    nlinarith [show r * k = r * (k - 3) + r * 3 by
      rw [← Nat.mul_add, show k - 3 + 3 = k by omega]]

/-- No arrangement of the row vectors realizes every possible list of strict row maxima. -/
theorem missed_choice {r k : ℕ} (hr : 0 < r)
    (hd : finrank ℝ F ≤ r) (hk : 2 ≤ k) (hb : k = 2 → finrank ℝ F < r)
    (v : Fin r → Fin k → F) :
    ∃ p : Fin r → Fin k, ¬ ∃ ℓ : F →ₗ[ℝ] ℝ, ∀ i j, j ≠ p i → ℓ (v i j) < ℓ (v i (p i)) := by
  classical
  let E := Fin r × Fin k → ℝ
  let π : E →ₗ[ℝ] F × (Fin r → ℝ) :=
    { toFun := fun x => (∑ i, ∑ j, x (i, j) • v i j, fun i => ∑ j, x (i, j))
      map_add' := by intro x y; simp [E, add_smul, sum_add_distrib, Prod.mk_add_mk, funext_iff]
      map_smul' := by intro c x; simp [E, smul_sum, mul_sum, mul_smul, Prod.smul_mk, funext_iff] }
  obtain ⟨u, nu, hu, p, hp⟩ := rows_kernel hr hd hk hb π (fun _ _ => rfl)
  refine ⟨p, ?_⟩
  rintro ⟨ℓ, hℓ⟩
  have vec : ∑ i, ∑ j, u (i, j) • v i j = 0 := congrArg Prod.fst hu
  have row (i) : ∑ j, u (i, j) = 0 := congrFun (congrArg Prod.snd hu) i
  let f (i : Fin r) (j : Fin k) := u (i, j) * (ℓ (v i j) - ℓ (v i (p i)))
  have pos (i j) : 0 ≤ f i j := by
    by_cases e : j = p i
    · simp [f, e]
    exact mul_nonneg_of_nonpos_of_nonpos (hp i j e) (sub_nonpos.mpr (hℓ i j e).le)
  have zero : ∑ i, ∑ j, f i j = 0 := by
    have h := congrArg ℓ vec
    simpa [f, mul_sub, sum_sub_distrib, ← sum_mul, row] using h
  have z (i j) : f i j = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun k _ => pos i k)).mp
      ((sum_eq_zero_iff_of_nonneg (fun t _ => sum_nonneg fun k _ => pos t k)).mp zero
        i (mem_univ _)) j (mem_univ _)
  have off (i j) (e : j ≠ p i) : u (i, j) = 0 :=
    (mul_eq_zero.mp (z i j)).resolve_right (sub_ne_zero.mpr (hℓ i j e).ne)
  apply nu
  funext ⟨i, j⟩
  by_cases e : j = p i
  · subst j
    exact (Fintype.sum_eq_single _ (off i)).symm.trans (row i)
  · exact off i j e

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a basis of edge directions with diagonal evaluations by the active constraints,
a nonzero vector directed into the feasible cone cannot annihilate a functional that
decreases strictly on every edge. -/
lemma edge_test {I : Type*} [Fintype I] (hd : Fintype.card I = finrank ℝ E)
    (v : I → E) (A : I → E →ₗ[ℝ] ℝ) (diag : ∀ i, A i (v i) < 0)
    (off : ∀ i j, j ≠ i → A i (v j) = 0) (ℓ : E →ₗ[ℝ] ℝ) (dec : ∀ i, ℓ (v i) < 0)
    (u : E) (nu : u ≠ 0) (feas : ∀ i, A i u ≤ 0) : ℓ u ≠ 0 := by
  classical
  have eval (g : I → ℝ) (i : I) :
      A i (∑ j, g j • v j) = g i * A i (v i) := by
    rw [map_sum, Fintype.sum_eq_single i]
    · simp
    · intro j he
      simp [off i j he]
  have ind : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g h i
    have := eval g i
    rw [h, map_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (diag i).ne
  let B := basisOfLinearIndependentOfCardEqFinrank' v ind hd
  let g : I → ℝ := B.repr u
  have hu : ∑ i, g i • v i = u := by
    have h := B.sum_repr u
    rw [show ⇑B = v from coe_basisOfLinearIndependentOfCardEqFinrank' v ind hd] at h
    exact h
  have pos (i : I) : 0 ≤ g i := by
    by_contra! n
    have h := mul_pos_of_neg_of_neg n (diag i)
    rw [← eval, hu] at h
    exact h.not_ge (feas i)
  intro he
  have hz : ∑ i, g i * ℓ (v i) = 0 := by
    simpa using (congrArg ℓ hu).trans he
  have zero := (sum_eq_zero_iff_of_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (pos i) (dec i).le).mp hz
  apply nu
  rw [← hu]
  exact sum_eq_zero fun i hi => by
    rw [(mul_eq_zero.mp (zero i hi)).resolve_right (dec i).ne, zero_smul]

end TopComb.MinkowskiVertices
