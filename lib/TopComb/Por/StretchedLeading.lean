module

public import TopComb.Por.Tverberg

@[expose] public section

/-!
# The leading term of the Cramer determinants on the stretched moment curve

For a strictly increasing `e : Pt r d → ℕ`, the lifted points of the subsequence `e` of the
stretched moment curve are `su d e i t = 2^(t·K^(e i))`, `K = d + 2` (`lift_stretchedPts`). In the
linear system `tvMat` of `Por/Tverberg.lean` every admissible bijection `F` (all entries of
`ent c (su d e) l` along `F` nonzero) contributes the Leibniz term `2^(wt e l F)`, where
`wt e l F = ∑_{i ≠ l} λ_F(i) K^(e i)` and `λ_F(i) ≤ d` is the level of the row of the column
`inl i` (`term_eq_pow`). The levels are the base-`K` digits of `wt e l F`, so different admissible
bijections have different weights (`wt_injective`). Hence the term of largest weight exceeds the
sum of all others, `∑_{k < N} 2^k < 2^N`, and fixes the sign of the Cramer coordinate
(`sign_cramer`); no bound on the number of terms is needed.

`cramer_eq_det_mul`: a solution of the Tverberg relations, normalized to total weight `1` on each
class, gives the coordinates of the Cramer solution: `cramer A b (inl l) = det A · y l`. So two
Cramer coordinates of opposite signs rule out a nonnegative relation.

This is Pór's sign argument (arXiv:1805.07197, §§4, 8) for the explicit stretched sequence.
-/

noncomputable section

open Finset Function Equiv Equiv.Perm

namespace TopComb

/-! ### Base-`K` digits -/

theorem geom_pred_mul (K n : ℕ) (hK : 1 ≤ K) :
    (K - 1) * ∑ k ∈ range n, K ^ k + 1 = K ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, add_right_comm, ih, pow_succ]
    obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring

/-- A sum of digits `< K` at distinct places below `n` is less than `K ^ n`. -/
theorem sum_mul_pow_lt {ι : Type*} {s : Finset ι} {f a : ι → ℕ} {K n : ℕ} (hK : 1 ≤ K)
    (hf : Set.InjOn f s) (hfn : ∀ x ∈ s, f x < n) (ha : ∀ x ∈ s, a x < K) :
    ∑ x ∈ s, a x * K ^ f x < K ^ n := by
  have h1 : ∑ x ∈ s, a x * K ^ f x ≤ (K - 1) * ∑ k ∈ s.image f, K ^ k := by
    rw [sum_image hf, mul_sum]
    exact sum_le_sum fun x hx => Nat.mul_le_mul_right _ (by have := ha x hx; omega)
  have h2 : ∑ k ∈ s.image f, K ^ k ≤ ∑ k ∈ range n, K ^ k :=
    sum_le_sum_of_subset fun k hk => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (hfn x hx)
  have := geom_pred_mul K n hK
  have := Nat.mul_le_mul_left (K - 1) h2
  omega

/-- Digits `< K` at distinct places are determined by the number they represent. -/
theorem eq_of_sum_mul_pow_eq {ι : Type*} [DecidableEq ι] {f : ι → ℕ} {K : ℕ} (hK : 1 ≤ K) :
    ∀ (s : Finset ι), Set.InjOn f s → ∀ a b : ι → ℕ, (∀ x ∈ s, a x < K) → (∀ x ∈ s, b x < K) →
      ∑ x ∈ s, a x * K ^ f x = ∑ x ∈ s, b x * K ^ f x → ∀ x ∈ s, a x = b x := by
  intro s
  induction s using Finset.induction_on_max_value f with
  | empty => simp
  | insert p s hp hmax ih =>
    intro hinj a b ha hb h
    have hinj' : Set.InjOn f s := hinj.mono (by simp)
    have hlt : ∀ x ∈ s, f x < f p := fun x hx => lt_of_le_of_ne (hmax x hx) fun h =>
      hp (hinj (by simp [hx]) (by simp) h ▸ hx)
    have hA := sum_mul_pow_lt hK hinj' hlt fun x hx => ha x (mem_insert_of_mem hx)
    have hB := sum_mul_pow_lt hK hinj' hlt fun x hx => hb x (mem_insert_of_mem hx)
    rw [sum_insert hp, sum_insert hp] at h
    have hd : ∀ (u R : ℕ), R < K ^ f p → (u * K ^ f p + R) / K ^ f p = u ∧
        (u * K ^ f p + R) % K ^ f p = R := fun u R hR => by
      have hpos : 0 < K ^ f p := Nat.pos_of_ne_zero (by positivity)
      refine ⟨?_, ?_⟩
      · rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hR, zero_add]
      · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hR]
    have h1 := hd (a p) _ hA
    have h2 := hd (b p) _ hB
    rw [h] at h1
    have hap : a p = b p := h1.1.symm.trans h2.1
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hap
    · exact ih hinj' a b (fun y hy => ha y (mem_insert_of_mem hy))
        (fun y hy => hb y (mem_insert_of_mem hy)) (h1.2.symm.trans h2.2) x hx

namespace StretchedTverberg

open OrdQTverberg

variable {r d : ℕ}

/-- The lifted points `(1, x)` of the subsequence `e` of the stretched moment curve:
coordinate `t` of point `i` is `2^(t·(d+2)^(e i))`. -/
def su (d : ℕ) {n : ℕ} (e : Fin n → ℕ) (i : Fin n) (t : ℕ) : ℝ := (2 : ℝ) ^ (t * (d + 2) ^ e i)

/-- The weight of a bijection from columns to rows: the levels of the point columns, as base
`d + 2` digits at the places `e i`. -/
def wt (e : Pt r d → ℕ) (l : Pt r d) (F : Cl r d → Rw r d) : ℕ :=
  ∑ i ∈ univ.erase l, ((F (.inl i)).2 : ℕ) * (d + 2) ^ e i

variable {c : Pt r d → Fin r} {e : Pt r d → ℕ} {l : Pt r d} {F : Cl r d → Rw r d}

theorem su_pos (i : Pt r d) (t : ℕ) : 0 < su d e i t := by
  unfold su
  positivity

theorem ent_nonneg (ρ : Rw r d) (x : Cl r d) : 0 ≤ ent c (su d e) l ρ x := by
  unfold ent
  split_ifs
  · unfold bvec
    split_ifs <;> norm_num
  · rcases x with i | s <;> simp only [tvMat] <;> split_ifs <;>
      first | exact le_rfl | exact zero_le_one | exact (su_pos _ _).le

/-- The term of an admissible bijection is `2^(wt e l F)`. -/
theorem prod_eq_pow (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0) :
    ∏ x, ent c (su d e) l (F x) x = (2 : ℝ) ^ wt e l F := by
  rw [adm_prod hA, wt, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => ?_
  simp only [su]

/-- Admissible bijections with the same weight are equal. -/
theorem eq_of_wt_eq (he : Injective e) {G : Cl r d → Rw r d} (hF : Bijective F)
    (hG : Bijective G) (hAF : ∀ x, ent c (su d e) l (F x) x ≠ 0)
    (hAG : ∀ x, ent c (su d e) l (G x) x ≠ 0) (h : wt e l F = wt e l G) : F = G := by
  refine eq_of_lvl hF hG.1 hAF hAG fun i hi => ?_
  exact eq_of_sum_mul_pow_eq (K := d + 2) (f := e) (by omega) (univ.erase l)
    (he.injOn) (fun i => ((F (.inl i)).2 : ℕ)) (fun i => ((G (.inl i)).2 : ℕ))
    (fun i _ => by have := (F (.inl i)).2.2; omega)
    (fun i _ => by have := (G (.inl i)).2.2; omega) h i (mem_erase.2 ⟨hi, mem_univ _⟩)

/-- **The leading term decides the sign.** If `F` is an admissible bijection of strictly larger
weight than every other admissible bijection, the `l`-th point coordinate of the Cramer solution
has the sign of `F`. -/
theorem sign_cramer (he : Injective e) (eqv : Cl r d ≃ Rw r d) (l : Pt r d)
    (hF : Bijective F) (hA : ∀ x, ent c (su d e) l (F x) x ≠ 0)
    (hmax : ∀ G : Cl r d → Rw r d, Bijective G → (∀ x, ent c (su d e) l (G x) x ≠ 0) → G ≠ F →
      wt e l G < wt e l F) :
    0 < ((sign (sigS eqv hF) : ℤ) : ℝ) * (tvA c (su d e) eqv).cramer bvec (eqv (.inl l)) := by
  set σ0 := sigS eqv hF with hσ0def
  have hσ0 : term c (su d e) l eqv σ0 = (2 : ℝ) ^ wt e l F := by
    rw [← prod_eq_pow hA]
    simp only [term, hσ0def, sigS_apply]
  refine key_of_dominant eqv l σ0 ?_
  set G : Perm (Rw r d) → Cl r d → Rw r d := fun σ x => σ (eqv x) with hGdef
  have hGbij : ∀ σ : Perm (Rw r d), Bijective (G σ) := fun σ => σ.bijective.comp eqv.bijective
  have hterm : ∀ σ, term c (su d e) l eqv σ = ∏ x, ent c (su d e) l (G σ x) x := fun σ => rfl
  set S := (univ.erase σ0).filter fun σ => ∀ x, ent c (su d e) l (G σ x) x ≠ 0 with hS
  have h1 : ∑ σ ∈ univ.erase σ0, |term c (su d e) l eqv σ| =
      ∑ σ ∈ S, (2 : ℝ) ^ wt e l (G σ) := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [hterm, prod_eq_pow h, abs_of_pos (by positivity)]
    · push Not at h
      obtain ⟨x, hx⟩ := h
      rw [abs_eq_zero, hterm]
      exact prod_eq_zero (mem_univ x) hx
  have hne : ∀ σ ∈ S, G σ ≠ F := by
    intro σ hσ h
    rw [hS, mem_filter, mem_erase] at hσ
    apply hσ.1.1
    refine Equiv.ext fun κ => ?_
    have := congrFun h (eqv.symm κ)
    simp only [hGdef, Equiv.apply_symm_apply] at this
    rw [this, ← sigS_apply eqv hF (eqv.symm κ), Equiv.apply_symm_apply]
  have hinj : Set.InjOn (fun σ => wt e l (G σ)) S := by
    intro σ hσ τ hτ h
    rw [hS, coe_filter] at hσ hτ
    have := eq_of_wt_eq he (hGbij σ) (hGbij τ) hσ.2 hτ.2 h
    refine Equiv.ext fun κ => ?_
    have := congrFun this (eqv.symm κ)
    simpa [hGdef] using this
  rw [h1, hσ0, ← sum_image (f := fun k => (2 : ℝ) ^ k) hinj]
  have hlt : ∀ k ∈ S.image fun σ => wt e l (G σ), k < wt e l F := by
    intro k hk
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hk
    exact hmax _ (hGbij σ) (mem_filter.1 hσ).2 (hne σ hσ)
  have := Nat.geomSum_lt (m := 2) le_rfl hlt
  exact_mod_cast this

/-- The tuple `(y, -W)` of a Tverberg relation `∑_{c i = m} y i u i t = W t` (with `W 0 = 1`)
solves the system, so Cramer's rule gives `cramer A b (inl l) = det A · y l`. -/
theorem cramer_eq_det_mul {u : Pt r d → ℕ → ℝ} (eqv : Cl r d ≃ Rw r d) (y : Pt r d → ℝ)
    (W : ℕ → ℝ) (hW0 : W 0 = 1)
    (hrel : ∀ m : Fin r, ∀ t ≤ d, ∑ i with c i = m, y i * u i t = W t) (l : Pt r d) :
    (tvA c u eqv).cramer bvec (eqv (.inl l)) = (tvA c u eqv).det * y l := by
  set x : Rw r d → ℝ := fun κ => match eqv.symm κ with
    | .inl i => y i
    | .inr s => -W ((s : ℕ) + 1) with hx
  have hAx : Matrix.mulVec (tvA c u eqv) x = bvec := by
    funext ρ
    simp only [Matrix.mulVec, dotProduct]
    rw [← eqv.sum_comp]
    simp only [tvA_apply, Equiv.symm_apply_apply, hx, Fintype.sum_sum_type, tvMat]
    have h1 : ∑ i, (if c i = ρ.1 then u i ρ.2 else 0) * y i = W ρ.2 := by
      rw [← hrel ρ.1 ρ.2 (by have := ρ.2.2; omega), sum_filter]
      exact sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [h1]
    unfold bvec
    rcases Nat.eq_zero_or_pos (ρ.2 : ℕ) with h0 | h0
    · rw [ite_eq_left h0, h0, hW0]
      simp only [show ∀ s : Fin d, (0 : ℕ) ≠ (s : ℕ) + 1 from fun s => by omega, ite_false,
        zero_mul, sum_const_zero, add_zero]
    · rw [ite_eq_right (by omega : ¬ ((ρ.2 : ℕ) = 0))]
      have hs : ((ρ.2 : ℕ) - 1) < d := by have := ρ.2.2; omega
      have hsum : ∑ s : Fin d, (if (ρ.2 : ℕ) = (s : ℕ) + 1 then (1 : ℝ) else 0) *
          -W ((s : ℕ) + 1) = -W ρ.2 := by
        rw [Fintype.sum_eq_single ⟨(ρ.2 : ℕ) - 1, hs⟩]
        · rw [ite_eq_left (by simp only; omega), one_mul]
          congr 2
          simp only
          omega
        · intro s hs'
          rw [ite_eq_right ?_, zero_mul]
          intro h
          exact hs' (Fin.ext (by simp only; omega))
      rw [hsum]
      ring
  have : (tvA c u eqv).cramer bvec = (tvA c u eqv).det • x := by
    rw [← hAx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [this, Pi.smul_apply, smul_eq_mul, hx]
  simp

/-- Two bijections that differ by an odd permutation of the columns have opposite signs. -/
theorem sign_sigS_comp_neg (eqv : Cl r d ≃ Rw r d) {F G : Cl r d → Rw r d} (hF : Bijective F)
    (hG : Bijective G) (π : Perm (Cl r d)) (hπ : sign π = -1) (h : ∀ x, G x = F (π x)) :
    sign (sigS eqv hG) = -sign (sigS eqv hF) := by
  have : sigS eqv hG = ((eqv.symm.trans π).trans eqv).trans (sigS eqv hF) := by
    refine Equiv.ext fun κ => ?_
    simp [sigS, h]
  rw [this, sign_trans, sign_symm_trans_trans, hπ, mul_neg_one]

end StretchedTverberg

end TopComb
