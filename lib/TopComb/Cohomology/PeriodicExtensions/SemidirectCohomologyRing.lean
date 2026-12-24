module

public import TopComb.Cohomology.PeriodicExtensions.ExteriorPolynomial
public import TopComb.Cohomology.PeriodicExtensions.SemidirectCoefficients

/-!
# The cohomology ring of the classifying space of a semidirect product with cyclic normal factor

Let `N` be cyclic of odd prime order `p`, let the finite group `Q` of order `n` act on `N` through
an injective homomorphism `φ : Q → Aut(N)`, and let `G = N ⋊ Q`. The restriction
`H^*(BG; 𝔽_p) → H^*(BN; 𝔽_p) = 𝔽_p[t] ⊗ Λ(s)` is injective, and its image consists of the classes
invariant under `Q`. There are classes `u` of degree `2n` with restriction `tⁿ` and `v` of degree
`2n - 1` with restriction `tⁿ⁻¹ s`, and

`H^*(BG; 𝔽_p) = 𝔽_p[u] ⊗ Λ(v)`

(`isExteriorPolynomial_semidirect`). So the even part of `H^*(BG; 𝔽_p)` is the polynomial ring
`𝔽_p[u]` (`mem_range_aeval_iff`), and so is the quotient by the ideal of nilpotent elements
(`IsExteriorPolynomial.isNilpotent_iff`, `IsExteriorPolynomial.surjective_toPolynomial`).

The homomorphism `H^*(BG; 𝔽_p) → 𝔽_p`, `u ↦ 1`, `v ↦ 0`, vanishes in the degrees which are not
divisible by `2n` (`evalOne_eq_zero`).

This is used for T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise III.(4.45).3.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti SemidirectProduct Polynomial

namespace TopComb.PeriodicExtensions

open Volovikov.Periodicity (Cg Fp)
open CyclicCohomologyRing (Coh cup tPow one)
open BorelCyclicDegrees (H eta)

/-! ### A criterion -/

section Criterion

variable {K : Type} [Field K] {Y : TopCat.{0}} {d e : ℕ}

/-- A homogeneous class is a multiple of a power `Uᵏ` or of a product `Uᵏ V`, for classes `U` of
degree `d` and `V` of degree `e`. -/
def IsMonomialClass (d e : ℕ) (U V : CohomologyRing K Y) (m : ℕ) (x : CohomologyGroup K Y m) :
    Prop :=
  x = 0 ∨ (∃ (k : ℕ) (c : K), m = d * k ∧ cohomologyOf m x = c • U ^ k) ∨
    ∃ (k : ℕ) (c : K), m = d * k + e ∧ cohomologyOf m x = c • (U ^ k * V)

theorem exists_cohomologyOf_pow (u : CohomologyGroup K Y d) : ∀ k,
    ∃ x : CohomologyGroup K Y (d * k), cohomologyOf (d * k) x = cohomologyOf d u ^ k
  | 0 => ⟨cohomologyOne, (pow_zero _).symm⟩
  | k + 1 => by
    obtain ⟨x, hx⟩ := exists_cohomologyOf_pow u k
    exact ⟨cohomologyCup (show d * k + d = d * (k + 1) by ring) x u, by
      rw [← cohomologyOf_mul, hx, pow_succ]⟩

theorem component_of_monomials (L : K[X] →ₗ[K] CohomologyRing K Y) (δ : ℕ → ℕ)
    (x : ∀ k, CohomologyGroup K Y (δ k))
    (hL : ∀ n a, L (monomial n a) = a • cohomologyOf (δ n) (x n)) (f : K[X]) (m : ℕ) :
    ((∀ k, m ≠ δ k) → L f m = 0) ∧
      (Function.Injective δ → ∀ k, L f (δ k) = f.coeff k • x k) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    refine ⟨fun h => ?_, fun h k => ?_⟩
    · rw [map_add, DirectSum.add_apply, hf.1 h, hg.1 h, add_zero]
    · rw [map_add, DirectSum.add_apply, hf.2 h, hg.2 h, coeff_add, add_smul]
  | monomial n a =>
    rw [hL, ← map_smul]
    refine ⟨fun h => DirectSum.of_eq_of_ne _ _ _ (h n), fun h k => ?_⟩
    by_cases hk : n = k
    · subst hk
      rw [coeff_monomial_same]
      exact DirectSum.of_eq_same _ _
    · rw [coeff_monomial_of_ne _ (Ne.symm hk), zero_smul]
      exact DirectSum.of_eq_of_ne _ _ _ fun h' => hk (h h').symm

variable (u : CohomologyGroup K Y d) (v : CohomologyGroup K Y e)

theorem component_aeval (f : K[X]) :
    (∀ m, ¬ d ∣ m → aeval (cohomologyOf d u) f m = 0) ∧ (0 < d → ∀ k,
      cohomologyOf (d * k) (aeval (cohomologyOf d u) f (d * k)) =
        f.coeff k • cohomologyOf d u ^ k) := by
  choose x hx using exists_cohomologyOf_pow u
  have H := component_of_monomials (aeval (cohomologyOf d u)).toLinearMap (d * ·) x
    (fun n a => by
      change aeval _ _ = _
      rw [aeval_monomial, ← Algebra.smul_def, hx]) f
  refine ⟨fun m hm => (H m).1 fun k hk => hm ⟨k, hk⟩, fun hd k => ?_⟩
  refine (congrArg _ ((H 0).2 (fun a b h => Nat.eq_of_mul_eq_mul_left hd h) k)).trans ?_
  rw [map_smul, hx]

theorem component_aeval_mul (f : K[X]) :
    (∀ m, (∀ k, m ≠ d * k + e) → (aeval (cohomologyOf d u) f * cohomologyOf e v) m = 0) ∧
      (0 < d → ∀ k, cohomologyOf (d * k + e)
        ((aeval (cohomologyOf d u) f * cohomologyOf e v) (d * k + e)) =
          f.coeff k • (cohomologyOf d u ^ k * cohomologyOf e v)) := by
  choose x hx using exists_cohomologyOf_pow u
  have H := component_of_monomials
    (LinearMap.mulRight K (cohomologyOf e v) ∘ₗ (aeval (cohomologyOf d u)).toLinearMap)
    (d * · + e) (fun k => cohomologyCup rfl (x k) v)
    (fun n a => by
      change aeval (cohomologyOf d u) (monomial n a) * _ = _
      rw [aeval_monomial, ← Algebra.smul_def, ← cohomologyOf_mul, hx, smul_mul_assoc]) f
  refine ⟨fun m hm => (H m).1 hm, fun hd k => ?_⟩
  refine (congrArg _ ((H 0).2 (fun a b h =>
    Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)) k)).trans ?_
  rw [map_smul, ← cohomologyOf_mul, hx]

theorem not_dvd_mul_add (he : e + 1 = d) (h1 : 1 ≤ e) (k : ℕ) : ¬ d ∣ d * k + e := by
  rw [Nat.dvd_add_right (dvd_mul_right d k)]
  exact Nat.not_dvd_of_pos_of_lt h1 (by omega)

/-- **A criterion for `H^*(Y; K) = K[U] ⊗ Λ(V)`.** -/
theorem isExteriorPolynomial_of_classes (he : e + 1 = d) (h1 : 1 ≤ e) (hd : Even d)
    (hU : ∀ k, cohomologyOf d u ^ k ≠ 0) (hV : ∀ k, cohomologyOf d u ^ k * cohomologyOf e v ≠ 0)
    (hs : cohomologyOf e v * cohomologyOf e v = 0)
    (h : ∀ m x, IsMonomialClass d e (cohomologyOf d u) (cohomologyOf e v) m x) :
    IsExteriorPolynomial K (cohomologyOf d u) (cohomologyOf e v) where
  comm := (commute_of_even hd u _).symm
  mul_self := hs
  bijective := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun y => ?_⟩
    · rw [exteriorMap_apply] at hx
      have hd0 : 0 < d := by omega
      refine Prod.ext (AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_))
        (AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_))
      · have h2 := congrArg (fun z => cohomologyOf (d * k) (z (d * k))) hx
        simp only [DirectSum.add_apply, DirectSum.zero_apply, map_add, map_zero] at h2
        rw [(component_aeval u x.1).2 hd0, (component_aeval_mul u v x.2).1 _
          (fun j hj => not_dvd_mul_add he h1 j (hj ▸ dvd_mul_right d k)), map_zero, add_zero] at h2
        exact (smul_eq_zero.mp h2).resolve_right (hU k)
      · have h2 := congrArg (fun z => cohomologyOf (d * k + e) (z (d * k + e))) hx
        simp only [DirectSum.add_apply, DirectSum.zero_apply, map_add, map_zero] at h2
        rw [(component_aeval u x.1).1 _ (not_dvd_mul_add he h1 k),
          (component_aeval_mul u v x.2).2 hd0, map_zero, zero_add] at h2
        exact (smul_eq_zero.mp h2).resolve_right (hV k)
    · change y ∈ LinearMap.range (exteriorMap (K := K) (cohomologyOf d u) (cohomologyOf e v))
      induction y using DirectSum.induction_on with
      | zero => exact zero_mem _
      | add x y hx hy => exact add_mem hx hy
      | of m x =>
        change cohomologyOf m x ∈ _
        rcases h m x with rfl | ⟨k, c, -, hc⟩ | ⟨k, c, -, hc⟩
        · rw [map_zero]
          exact zero_mem _
        · refine ⟨(monomial k c, 0), ?_⟩
          rw [hc, exteriorMap_apply, map_zero, zero_mul, add_zero, aeval_monomial,
            Algebra.smul_def]
        · refine ⟨(0, monomial k c), ?_⟩
          rw [hc, exteriorMap_apply, map_zero, zero_add, aeval_monomial, Algebra.smul_def,
            mul_assoc]

variable {u v}

/-- **The even part is the polynomial ring `K[U]`**: a class has only components of even degree if
and only if it is a polynomial in `U`. -/
theorem mem_range_aeval_iff (H : IsExteriorPolynomial K (cohomologyOf d u) (cohomologyOf e v))
    (he : e + 1 = d) (h1 : 1 ≤ e) (hd : Even d)
    (hV : ∀ k, cohomologyOf d u ^ k * cohomologyOf e v ≠ 0) (y : CohomologyRing K Y) :
    y ∈ (aeval (R := K) (cohomologyOf d u)).range ↔ ∀ m, Odd m → y m = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ m hm
    exact (component_aeval u f).1 m fun h => (Nat.not_even_iff_odd.mpr hm) (hd.trans_dvd h)
  · intro hy
    obtain ⟨x, rfl⟩ := H.bijective.2 y
    have h2 : x.2 = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun k => by
      have hm : Odd (d * k + e) := (hd.mul_right k).add_odd (by
        rcases hd with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩)
      have h3 := congrArg (cohomologyOf (d * k + e)) (hy _ hm)
      rw [exteriorMap_apply, DirectSum.add_apply,
        (component_aeval u x.1).1 _ (not_dvd_mul_add he h1 k), zero_add,
        (component_aeval_mul u v x.2).2 (by omega), map_zero] at h3
      exact (smul_eq_zero.mp h3).resolve_right (hV k))
    exact ⟨x.1, by
      rw [exteriorMap_apply, h2, map_zero, zero_mul, add_zero]
      rfl⟩

/-- The evaluation `U ↦ 1`, `V ↦ 0` vanishes on the classes of degree not divisible by `d`. -/
theorem evalOne_eq_zero (H : IsExteriorPolynomial K (cohomologyOf d u) (cohomologyOf e v))
    {m : ℕ} {x : CohomologyGroup K Y m}
    (h : IsMonomialClass d e (cohomologyOf d u) (cohomologyOf e v) m x) (hm : ¬ d ∣ m) :
    H.evalOne (cohomologyOf m x) = 0 := by
  rcases h with rfl | ⟨k, c, rfl, -⟩ | ⟨k, c, -, hc⟩
  · rw [map_zero, map_zero]
  · exact absurd (dvd_mul_right d k) hm
  · rw [hc, map_smul, map_mul, H.evalOne_V, mul_zero, smul_zero]

end Criterion

/-! ### The normal factor -/

section Cyclic

variable (p : ℕ) [Fact p.Prime] (t : Coh p 2) (s : Coh p 1)

/-- A class of `BN` as an element of the cohomology ring. -/
abbrev baseOf (i : ℕ) (x : Coh p i) :
    CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p))) := cohomologyOf i x

theorem baseOf_tPow : ∀ i, baseOf p (2 * i) (tPow p t i) = baseOf p 2 t ^ i
  | 0 => by
    rw [pow_zero, ← cohomologyOf_one]
    exact congrArg (cohomologyOf 0) (BorelCyclicDegrees.zeroOne_eq_one p).symm
  | i + 1 => by
    rw [pow_succ', ← baseOf_tPow i]
    exact (cohomologyOf_mul (by ring) _ _).symm

theorem baseOf_tPow_cup (i : ℕ) :
    baseOf p (2 * i + 1) (cup p (2 * i) 1 (2 * i + 1) rfl (tPow p t i) s) =
      baseOf p 2 t ^ i * baseOf p 1 s := by
  rw [← baseOf_tPow]
  exact (cohomologyOf_mul rfl _ _).symm

theorem baseOf_ne_zero {i : ℕ} {x : Coh p i} (hx : x ≠ 0) : baseOf p i x ≠ 0 := fun h =>
  hx (DirectSum.of_injective (β := Coh p) i (h.trans (map_zero _).symm))

variable {p t s} (ht : t ≠ 0) (hs : s ≠ 0)
include ht

theorem pow_ne_zero_cyclic (k : ℕ) : baseOf p 2 t ^ k ≠ 0 := by
  rw [← baseOf_tPow]
  exact baseOf_ne_zero p (CyclicCohomologyRing.tPow_ne_zero p ht k)

include hs

theorem pow_mul_ne_zero_cyclic (k : ℕ) : baseOf p 2 t ^ k * baseOf p 1 s ≠ 0 := by
  rw [← baseOf_tPow_cup]
  exact baseOf_ne_zero p (CyclicCohomologyRing.tPow_cup_ne_zero p ht hs k)

theorem isMonomialClass_cyclic (m : ℕ) (x : Coh p m) :
    IsMonomialClass 2 1 (baseOf p 2 t) (baseOf p 1 s) m x := by
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_tPow p ht i x
    exact Or.inr (Or.inl ⟨i, c, rfl, by rw [map_smul, ← baseOf_tPow]⟩)
  · obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_tPow_cup p ht hs i x
    exact Or.inr (Or.inr ⟨i, c, rfl, by rw [map_smul, ← baseOf_tPow_cup]⟩)

/-- `H^*(Bℤ/p; 𝔽_p) = 𝔽_p[t] ⊗ Λ(s)` for odd `p`. -/
theorem isExteriorPolynomial_cyclic (hp : p ≠ 2) :
    IsExteriorPolynomial (ZMod p) (baseOf p 2 t) (baseOf p 1 s) :=
  isExteriorPolynomial_of_classes t s rfl le_rfl even_two (pow_ne_zero_cyclic ht)
    (pow_mul_ne_zero_cyclic ht hs)
    (by
      rw [cohomologyOf_mul rfl]
      exact (congrArg (cohomologyOf 2) (CyclicCohomologyRing.cup_self_eq_zero_of_odd p hp s)).trans
        (map_zero _))
    (isMonomialClass_cyclic ht hs)

/-- The evaluation `t ↦ 1`, `s ↦ 0` is the homomorphism `η`. -/
theorem evalOne_cyclic (hp : p ≠ 2) (i : ℕ) (x : Coh p i) :
    (isExteriorPolynomial_cyclic ht hs hp).evalOne (baseOf p i x) = eta p ht hs i x := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · obtain ⟨c, rfl⟩ := CyclicCohomologyRing.exists_smul_tPow p ht k x
    have h1 : ∀ k, eta p ht hs (2 * k) (tPow p t k) = 1 := fun k => by
      induction k with
      | zero => exact BorelCyclicDegrees.eta_one p ht hs
      | succ k ih => exact (BorelCyclicDegrees.eta_cup_t p ht hs _ _).trans ih
    have h2 : baseOf p (2 * k) (c • tPow p t k) = c • baseOf p (2 * k) (tPow p t k) :=
      map_smul _ _ _
    rw [h2, map_smul, map_smul, baseOf_tPow, map_pow, IsExteriorPolynomial.evalOne_U,
      one_pow, h1]
  · rw [BorelCyclicDegrees.eta_odd p ht hs hp]
    exact evalOne_eq_zero _ (isMonomialClass_cyclic ht hs _ x) (by omega)

end Cyclic

/-! ### The semidirect product -/

section Semidirect

variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [Fintype Q] (φ : Q →* MulAut (Cg p))
  (t : Coh p 2) (s : Coh p 1) [Invertible (Fintype.card Q : ZMod p)]

/-- The class `u ∈ H²ⁿ(BG; 𝔽_p)` with restriction `tⁿ`, where `n` is the order of `Q`. -/
def evenClass : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q)))
    (2 * Fintype.card Q) :=
  (baseModel p φ).average _ (tPow p t (Fintype.card Q))

/-- The class `v ∈ H²ⁿ⁻¹(BG; 𝔽_p)` with restriction `tⁿ⁻¹ s`, where `n` is the order of `Q`. -/
def oddClass : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q)))
    (2 * (Fintype.card Q - 1) + 1) :=
  (baseModel p φ).average _ (cup p _ 1 _ rfl (tPow p t (Fintype.card Q - 1)) s)

theorem res_evenClass :
    (baseModel p φ).res _ (evenClass φ t) = tPow p t (Fintype.card Q) :=
  (baseModel p φ).res_average_of_invariant _ _ fun h => by
    rw [act_tPow, scalar_pow_card, one_smul]

theorem res_oddClass : (baseModel p φ).res _ (oddClass φ t s) =
    cup p _ 1 _ rfl (tPow p t (Fintype.card Q - 1)) s :=
  (baseModel p φ).res_average_of_invariant _ _ fun h => by
    rw [act_tPow_cup, Nat.sub_add_cancel Fintype.card_pos, scalar_pow_card, one_smul]

/-- The class `u` in the cohomology ring. -/
abbrev evenGen : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))) :=
  cohomologyOf _ (evenClass φ t)

/-- The class `v` in the cohomology ring. -/
abbrev oddGen : CohomologyRing (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))) :=
  cohomologyOf _ (oddClass φ t s)

theorem resRing_evenGen :
    (baseModel p φ).resRing (evenGen φ t) = baseOf p 2 t ^ Fintype.card Q := by
  rw [CoverModel.resRing_of, res_evenClass]
  exact baseOf_tPow p t _

theorem resRing_oddGen : (baseModel p φ).resRing (oddGen φ t s) =
    baseOf p 2 t ^ (Fintype.card Q - 1) * baseOf p 1 s := by
  rw [CoverModel.resRing_of, res_oddClass]
  exact baseOf_tPow_cup p t s _

theorem injective_resRing : Function.Injective (baseModel p φ).resRing :=
  Function.LeftInverse.injective (baseModel p φ).averageRing_res

variable {t s} (hφ : Function.Injective φ) (ht : t ≠ 0) (hs : s ≠ 0)

omit [Invertible (Fintype.card Q : ZMod p)] in
theorem dvd_of_scalar_pow (hφ : Function.Injective φ) (i : ℕ) (h : ∀ g, scalar φ g ^ i = 1) :
    Fintype.card Q ∣ i := by
  by_contra h0
  have h1 := sum_scalar_pow φ hφ i h0
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h1
  exact card_ne_zero_of_injective φ hφ h1

include hφ ht hs

/-- A homogeneous class of `BG` is a multiple of some `uᵏ` or `uᵏ v`; in particular the cohomology
is zero in the degrees not congruent to `0` or `-1` modulo `2n`. -/
theorem isMonomialClass_semidirect (m : ℕ)
    (x : CohomologyGroup (ZMod p) (TopCat.of (classifyingSpace (Cg p ⋊[φ] Q))) m) :
    IsMonomialClass (2 * Fintype.card Q) (2 * (Fintype.card Q - 1) + 1) (evenGen φ t)
      (oddGen φ t s) m x := by
  have hn : 0 < Fintype.card Q := Fintype.card_pos
  have key {i : ℕ} (c : ZMod p) (w : Coh p m) (hw : w ≠ 0) (h : (baseModel p φ).res m x = c • w)
      (ha : ∀ g, (baseModel p φ).act g m w = scalar φ g ^ i • w) :
      x = 0 ∨ Fintype.card Q ∣ i := by
    by_cases hc : c = 0
    · left
      apply (baseModel p φ).injective_res m
      rw [h, hc, zero_smul, map_zero]
    · right
      refine dvd_of_scalar_pow φ hφ i fun g => ?_
      have h1 := (baseModel p φ).act_res g m x
      rw [h, map_smul, ha, ← sub_eq_zero, ← smul_sub, smul_eq_zero] at h1
      have h2 := h1.resolve_left hc
      nth_rewrite 2 [← one_smul (ZMod p) w] at h2
      rw [← sub_smul, smul_eq_zero] at h2
      exact sub_eq_zero.mp (h2.resolve_right hw)
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · obtain ⟨c, hc⟩ := CyclicCohomologyRing.exists_smul_tPow p ht i ((baseModel p φ).res _ x)
    rcases key c _ (CyclicCohomologyRing.tPow_ne_zero p ht i) hc.symm
      (fun g => act_tPow φ g t i) with h0 | ⟨k, rfl⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨k, c, by ring, injective_resRing φ ?_⟩)
      rw [CoverModel.resRing_of, ← hc, map_smul, map_smul, map_pow, resRing_evenGen, ← pow_mul,
        ← baseOf_tPow]
  · obtain ⟨c, hc⟩ := CyclicCohomologyRing.exists_smul_tPow_cup p ht hs i
      ((baseModel p φ).res _ x)
    rcases key c _ (CyclicCohomologyRing.tPow_cup_ne_zero p ht hs i) hc.symm
      (fun g => act_tPow_cup φ g t s i) with h0 | ⟨k, hk⟩
    · exact Or.inl h0
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := k) (by rintro rfl; omega)
      have hi : i = Fintype.card Q * k + (Fintype.card Q - 1) := by
        rw [Nat.mul_succ] at hk
        omega
      subst hi
      refine Or.inr (Or.inr ⟨k, c, by ring, injective_resRing φ ?_⟩)
      rw [CoverModel.resRing_of, ← hc, map_smul, map_smul, map_mul, map_pow, resRing_evenGen,
        resRing_oddGen, ← pow_mul, ← mul_assoc, ← pow_add, ← baseOf_tPow_cup]

omit hφ hs in
theorem evenGen_pow_ne_zero (k : ℕ) : evenGen φ t ^ k ≠ 0 := fun h => by
  have h1 := congrArg (baseModel p φ).resRing h
  rw [map_pow, resRing_evenGen, ← pow_mul, map_zero] at h1
  exact pow_ne_zero_cyclic ht _ h1

omit hφ in
theorem evenGen_pow_mul_ne_zero (k : ℕ) : evenGen φ t ^ k * oddGen φ t s ≠ 0 := fun h => by
  have h1 := congrArg (baseModel p φ).resRing h
  rw [map_mul, map_pow, resRing_evenGen, resRing_oddGen, ← pow_mul, ← mul_assoc, ← pow_add,
    map_zero] at h1
  exact pow_mul_ne_zero_cyclic ht hs _ h1

omit [Invertible (Fintype.card Q : ZMod p)] hφ ht hs in
theorem degree_oddClass : 2 * (Fintype.card Q - 1) + 1 + 1 = 2 * Fintype.card Q := by
  have : 0 < Fintype.card Q := Fintype.card_pos
  omega

/-- **The cohomology ring** `H^*(BG; 𝔽_p) = 𝔽_p[u] ⊗ Λ(v)` of `G = ℤ/p ⋊ Q`, for odd `p` and a
finite group `Q` of order `n` acting faithfully on `ℤ/p`; the classes `u` and `v` have degrees `2n`
and `2n - 1`. -/
theorem isExteriorPolynomial_semidirect (hp : p ≠ 2) :
    IsExteriorPolynomial (ZMod p) (evenGen φ t) (oddGen φ t s) :=
  isExteriorPolynomial_of_classes _ _ degree_oddClass (by omega) (even_two_mul _)
    (evenGen_pow_ne_zero φ ht) (evenGen_pow_mul_ne_zero φ ht hs)
    (injective_resRing φ (by
      have H := isExteriorPolynomial_cyclic ht hs hp
      rw [map_mul, resRing_oddGen, map_zero, mul_assoc, ← mul_assoc (baseOf p 1 s),
        ← (H.comm.pow_left _).eq, mul_assoc _ (baseOf p 1 s), H.mul_self, mul_zero, mul_zero]))
    (isMonomialClass_semidirect φ hφ ht hs)

/-- The evaluation for `BG` is the restriction of the evaluation for `BN`. -/
theorem evalOne_semidirect (hp : p ≠ 2) :
    (isExteriorPolynomial_semidirect φ hφ ht hs hp).evalOne =
      (isExteriorPolynomial_cyclic ht hs hp).evalOne.comp (baseModel p φ).resRing :=
  (isExteriorPolynomial_semidirect φ hφ ht hs hp).algHom_ext _ _
    (by
      rw [IsExteriorPolynomial.evalOne_U, AlgHom.comp_apply, resRing_evenGen, map_pow,
        IsExteriorPolynomial.evalOne_U, one_pow])
    (by
      rw [IsExteriorPolynomial.evalOne_V, AlgHom.comp_apply, resRing_oddGen, map_mul,
        IsExteriorPolynomial.evalOne_V, mul_zero])

end Semidirect

end TopComb.PeriodicExtensions
