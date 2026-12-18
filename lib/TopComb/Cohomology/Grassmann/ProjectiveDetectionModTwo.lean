module

public import TopComb.Cohomology.Grassmann.ModTwoAlternant
public import TopComb.ProjectiveConf.Flag
public import TopComb.Index.FadellHusseini.Ideal

public section

/-!
# Polynomial detection on a product of real projective spaces

A polynomial outside the truncation ideal acts nontrivially on the total cohomology of
`(ℝPⁿ)^k` when evaluated at the pullbacks of the antipodal class. To detect an arbitrary
polynomial, choose a pointwise minimal exponent in its support below the truncation.
A complementary monomial takes this term to the top monomial and kills every other term.
-/

noncomputable section

namespace TopComb.Geometry

open MvPolynomial ModTwoAlternant Height
open Examples (RP)
open Postnikov (pull)
open FadellHusseini (evalAt)

private theorem eval_ne_zero_of_top {k n : ℕ} {A : Type*} [CommRing A]
    (φ : Roots k →+* A) (hzero : ∀ i, φ (MvPolynomial.X i ^ (n + 1)) = 0)
    (htop : φ (∏ i, MvPolynomial.X i ^ n) ≠ 0) (p : Roots k) (hp : p ∉ truncation k (n + 1)) :
    φ p ≠ 0 := by
  classical
  have hle : truncation k (n + 1) ≤ RingHom.ker φ :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hzero i)
  let N : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)
  have hne : (p.support.filter fun d => d ≤ N).Nonempty := by
    rw [mem_truncation] at hp
    push Not at hp
    obtain ⟨d, hd, h⟩ := hp
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, fun i => Nat.le_of_lt_succ (h i)⟩⟩
  obtain ⟨a, ha⟩ := Finset.exists_minimal hne
  obtain ⟨has, hale⟩ := Finset.mem_filter.mp ha.prop
  have hcoeff := (bit (p.coeff a)).resolve_left (mem_support_iff.mp has)
  intro h
  have hm : φ (p * monomial (N - a) 1) = 0 := by rw [map_mul, h, zero_mul]
  rw [← support_sum_monomial_coeff p, Finset.sum_mul, map_sum, Finset.sum_eq_single a] at hm
  · rw [monomial_mul_monomial, add_tsub_cancel_of_le hale, mul_one, hcoeff] at hm
    rw [TopComb.prod_X_pow_eq_monomial (fun _ : Fin k => n)] at htop
    exact htop hm
  · intro b hb hba
    have hble : ¬ b ≤ a := fun h =>
      hba (ha.eq_of_le (Finset.mem_filter.mpr ⟨hb, h.trans hale⟩) h)
    rw [Finsupp.le_def] at hble
    push Not at hble
    obtain ⟨i, hi⟩ := hble
    rw [monomial_mul_monomial]
    apply hle
    refine mem_truncation.mpr fun d hd => ?_
    obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hd)
    refine ⟨i, ?_⟩
    rw [Finsupp.add_apply, Finsupp.tsub_apply]
    change n + 1 ≤ b i + (n - a i)
    omega
  · exact fun h => (h has).elim

/-- Evaluation at the degree-one classes of the factors detects all nonzero polynomials
modulo the relations `Xᵢ^(n+1) = 0` on `(ℝPⁿ)^k`. -/
theorem projective_eval_ne_zero {k n : ℕ} (p : Roots k) (hp : p ∉ truncation k (n + 1)) :
    evalAt (Fin k → RP n) (fun i : Fin k =>
      pull (ContinuousMap.eval i) R 1 (ProjectiveConf.rpClass n)) p ≠ 0 := by
  let u (i : Fin k) := pull (ContinuousMap.eval i : C((Fin k → RP n), RP n))
    R 1 (ProjectiveConf.rpClass n)
  apply eval_ne_zero_of_top (evalAt (Fin k → RP n) u) _ _ p hp
  · intro i
    have hv : mono (ProjectiveConf.rpClass n) (n + 1) = 0 :=
      (Z2.heightLE_iff_of_cover (ProjectiveConf.isQuotientCoveringMap_projection n)).mp
        (Z2.ht_le_iff.mp (Z2.ht_sphere n).le)
    apply Subtype.ext
    rw [map_pow, evalAt, eval₂Hom_X', SubmonoidClass.coe_pow]
    change cupAction (u i) ^ (n + 1) = 0
    unfold u
    rw [← cupAction_mono, ← pull_mono, hv, map_zero, cupAction_zero]
  · intro h
    rw [map_prod, ← List.prod_ofFn] at h
    have hh := congrArg (degOneRing (Fin k → RP n)).subtype h
    rw [map_list_prod, List.map_ofFn, map_zero] at hh
    simp only [map_pow, evalAt, eval₂Hom_X'] at hh
    have ht := topMonomial_ne_zero (B := fun _ : Fin k => RP n)
      (fun _ => ProjectiveConf.rpClass n) (fun _ => n)
      (fun _ => ProjectiveConf.mono_rpClass_ne_zero le_rfl)
    apply ht
    change (List.ofFn fun i : Fin k => cupAction (u i) ^ n).prod = 0 at hh
    exact DFunLike.congr_fun hh (oneTotal _)

end TopComb.Geometry
