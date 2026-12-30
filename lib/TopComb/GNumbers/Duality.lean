module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TopComb.GNumbers.Basic

/-!
# Functionals of a graded algebra with Poincaré duality

Let `J` be an ideal of the polynomial ring `P = K[x]` over a field, and let `δ` be a linear
functional that induces a perfect pairing between the parts of the degrees `i` and `n - i` of
`H = P / J`. All statements are formulated for polynomials.

* `TopComb.GNumbers.IsDegreeFunctional J n δ`: the assumptions on `J` and `δ`.
* `TopComb.GNumbers.isDegreeFunctional_degreeMap`: the generic reduction of a homology sphere in
  characteristic two and its degree map satisfy the assumptions.
* `TopComb.GNumbers.IsDegreeFunctional.exists_eq_mul`: every functional on the polynomials of
  degree `j` that vanishes on `J` has the form `q ↦ δ (t q)`.
* `TopComb.GNumbers.IsDegreeFunctional.exists_sub_mul_mem`: if multiplication by the linear form
  `l` is injective in degree `j`, it is surjective from degree `n - j - 1` to degree `n - j`.
-/

@[expose] public section

open MvPolynomial PreAbstractSimplicialComplex TopComb.FaceRing TopComb.GTheorem Module

namespace TopComb.GNumbers

universe u v

section LinearAlgebra

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A functional that vanishes on the right radical of a bilinear form is given by an element. -/
theorem exists_eq_of_forall_radical (B : U →ₗ[K] Dual K V) (f : Dual K V)
    (h : ∀ v, (∀ u, B u v = 0) → f v = 0) : ∃ u, B u = f := by
  have h1 : f ∈ (LinearMap.range B).dualCoannihilator.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [Submodule.mem_dualCoannihilator] at hv
    exact h v fun u => hv _ ⟨u, rfl⟩
  rwa [Subspace.dualCoannihilator_dualAnnihilator_eq] at h1

end LinearAlgebra

section Abstract

variable {ι K : Type*} [Field K]

/-- The functional `δ` induces a perfect pairing between the parts of the degrees `i` and `j` of the
quotient by the homogeneous ideal `J`, for `i + j = n`, and the quotient is zero in the degrees
above `n`. -/
structure IsDegreeFunctional (J : Ideal (MvPolynomial ι K)) (n : ℕ)
    (δ : MvPolynomial ι K →ₗ[K] K) : Prop where
  homogeneousComponent_mem : ∀ p ∈ J, ∀ i, homogeneousComponent i p ∈ J
  map_eq_zero : ∀ p ∈ J, p.IsHomogeneous n → δ p = 0
  mem_of_lt : ∀ i p, n < i → p.IsHomogeneous i → p ∈ J
  mem_of_forall : ∀ i j p, i + j = n → p.IsHomogeneous i →
    (∀ q : MvPolynomial ι K, q.IsHomogeneous j → δ (q * p) = 0) → p ∈ J

/-- The polynomials of degree `i + 1` are spanned by the products of the variables with polynomials
of degree `i`. -/
theorem mem_of_forall_X_mul_mem {W : Submodule K (MvPolynomial ι K)} {i : ℕ}
    (h : ∀ v, ∀ q : MvPolynomial ι K, q.IsHomogeneous i → X v * q ∈ W) {p : MvPolynomial ι K}
    (hp : p.IsHomogeneous (i + 1)) : p ∈ W := by
  classical
  rw [p.as_sum]
  refine W.sum_mem fun m hm => ?_
  have hm' : m.degree = i + 1 :=
    not_imp_comm.mp hp.coeff_eq_zero (mem_support_iff.mp hm)
  obtain ⟨v, hv⟩ : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 => by
    rw [h0, map_zero] at hm'
    omega
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
  have h1 : monomial m (p.coeff m) = X v * monomial (m - Finsupp.single v 1) (p.coeff m) := by
    rw [X, monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
  rw [h1]
  refine h v _ (isHomogeneous_monomial _ ?_)
  have h2 := congrArg Finsupp.degree (add_tsub_cancel_of_le hle)
  rw [map_add, Finsupp.degree_single, hm'] at h2
  omega

/-- A functional on the polynomials of degree `j` that vanishes on the radical of the form
`(q, v) ↦ δ (q a v)`. -/
theorem exists_isHomogeneous_forall_eq [Finite ι] (δ f : MvPolynomial ι K →ₗ[K] K)
    (a : MvPolynomial ι K) (i j : ℕ)
    (h : ∀ v : MvPolynomial ι K, v.IsHomogeneous j →
      (∀ q : MvPolynomial ι K, q.IsHomogeneous i → δ (q * (a * v)) = 0) → f v = 0) :
    ∃ q : MvPolynomial ι K, q.IsHomogeneous i ∧
      ∀ v : MvPolynomial ι K, v.IsHomogeneous j → δ (q * (a * v)) = f v := by
  have : FiniteDimensional K (homogeneousSubmodule ι K j) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B : homogeneousSubmodule ι K i →ₗ[K] Dual K (homogeneousSubmodule ι K j) :=
    ((LinearMap.mul K (MvPolynomial ι K)).compl₂ (LinearMap.mulLeft K a) |>.compr₂ δ).domRestrict₁₂
      _ _
  obtain ⟨q, hq⟩ := exists_eq_of_forall_radical B (f.domRestrict _) fun v hv =>
    h v v.2 fun q hq => hv ⟨q, hq⟩
  exact ⟨q, q.2, fun v hv => LinearMap.congr_fun hq ⟨v, hv⟩⟩

namespace IsDegreeFunctional

variable {J : Ideal (MvPolynomial ι K)} {n : ℕ} {δ : MvPolynomial ι K →ₗ[K] K}
  (hδ : IsDegreeFunctional J n δ)
include hδ

/-- The elements of the ideal `J + (l)` of degree `i + 1`. -/
theorem exists_isHomogeneous_sub_mul_mem {l p q : MvPolynomial ι K} (hl : l.IsHomogeneous 1) {i : ℕ}
    (hp : p.IsHomogeneous (i + 1)) (h : p - l * q ∈ J) :
    ∃ q' : MvPolynomial ι K, q'.IsHomogeneous i ∧ p - l * q' ∈ J := by
  refine ⟨homogeneousComponent i q, homogeneousComponent_isHomogeneous i q, ?_⟩
  have h1 := hδ.homogeneousComponent_mem _ h (i + 1)
  rwa [map_sub, homogeneousComponent_succ_mul hl, homogeneousComponent_of_mem hp,
    ite_eq_left rfl] at h1

/-- The elements of the ideal `J + (l)` of degree zero are in `J`. -/
theorem mem_of_sub_mul_mem_zero {l p q : MvPolynomial ι K} (hl : l.IsHomogeneous 1)
    (hp : p.IsHomogeneous 0) (h : p - l * q ∈ J) : p ∈ J := by
  have h1 := hδ.homogeneousComponent_mem _ h 0
  rwa [map_sub, homogeneousComponent_zero_mul hl, homogeneousComponent_of_mem hp,
    ite_eq_left rfl, sub_zero] at h1

variable [Finite ι]

/-- **Functionals on the parts of the quotient**: a functional that vanishes on the elements of `J`
of degree `j` is given by the multiplication with a polynomial of degree `n - j`. -/
theorem exists_eq_mul {i j : ℕ} (hij : i + j = n) (f : MvPolynomial ι K →ₗ[K] K)
    (hf : ∀ p ∈ J, p.IsHomogeneous j → f p = 0) :
    ∃ t : MvPolynomial ι K, t.IsHomogeneous i ∧
      ∀ q : MvPolynomial ι K, q.IsHomogeneous j → δ (t * q) = f q := by
  obtain ⟨t, ht, h⟩ := exists_isHomogeneous_forall_eq δ f 1 i j fun v hv h => hf v
    (hδ.mem_of_forall j i v (by omega) hv fun q hq => by simpa only [one_mul] using h q hq) hv
  exact ⟨t, ht, fun q hq => by simpa only [one_mul] using h q hq⟩

/-- **Surjectivity by duality**: if the multiplication by `l` is injective in degree `j`, it is
surjective from degree `i` to degree `i + 1`, for `i + 1 + j = n`. -/
theorem exists_sub_mul_mem {l : MvPolynomial ι K} (hl : l.IsHomogeneous 1) {i j : ℕ}
    (hij : i + 1 + j = n)
    (hinj : ∀ q : MvPolynomial ι K, q.IsHomogeneous j → l * q ∈ J → q ∈ J)
    {p : MvPolynomial ι K} (hp : p.IsHomogeneous (i + 1)) :
    ∃ q : MvPolynomial ι K, q.IsHomogeneous i ∧ p - l * q ∈ J := by
  obtain ⟨q, hq, h⟩ := exists_isHomogeneous_forall_eq δ (δ ∘ₗ LinearMap.mulLeft K p) l i j
    fun v hv h => hδ.map_eq_zero _ (J.mul_mem_left p (hinj v hv
      (hδ.mem_of_forall (1 + j) i _ (by omega) (hl.mul hv) h))) (hij ▸ hp.mul hv)
  refine ⟨q, hq, hδ.mem_of_forall (i + 1) j _ hij
    (hp.sub (Nat.add_comm 1 i ▸ hl.mul hq)) fun v hv => ?_⟩
  have h1 : δ (q * (l * v)) = δ (p * v) := h v hv
  rw [mul_sub, map_sub, mul_comm v p, ← h1, sub_eq_zero]
  congr 1
  ring

end IsDegreeFunctional

end Abstract

/-! ### The generic reduction -/

section Generic

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {L : PreAbstractSimplicialComplex ι}
  {d : ℕ}

variable (k L d) in
/-- The ideal of the polynomials whose class in the generic reduction is zero: it is generated by
the monomials of the nonfaces and the `d + 1` generic linear forms. -/
noncomputable def paramKernel : Ideal (MvPolynomial ι (GenericField k ι (d + 1))) :=
  RingHom.ker (reduction L (genericMatrix k ι (d + 1)))

theorem mem_paramKernel_iff {p : MvPolynomial ι (GenericField k ι (d + 1))} :
    p ∈ paramKernel k L d ↔ reduction L (genericMatrix k ι (d + 1)) p = 0 := Iff.rfl

/-- The elements of the ideal of the generic linear forms and the nonfaces. -/
theorem mem_stressIdeal_iff {p : MvPolynomial ι (GenericField k ι (d + 1))} :
    p ∈ stressIdeal k L d ↔
      ∃ q, p - genericForm (genericRow k ι (d + 1)) * q ∈ paramKernel k L d := by
  refine mem_lefschetzIdeal_iff.trans (exists_congr fun q => ?_)
  rw [mem_paramKernel_iff, map_sub, sub_eq_zero, mul_comm q]

theorem paramKernel_le_stressIdeal : paramKernel k L d ≤ stressIdeal k L d := fun p hp =>
  mem_stressIdeal_iff.mpr ⟨0, by rwa [mul_zero, sub_zero]⟩

variable [CharP k 2] [DecidableEq ι]

variable (k L d) in
/-- The degree map of the generic reduction. -/
noncomputable abbrev genericDegree :
    MvPolynomial ι (GenericField k ι (d + 1)) →ₗ[GenericField k ι (d + 1)]
      GenericField k ι (d + 1) :=
  degreeMap (genericMatrix k ι (d + 1)) (firstUnitVector _ (d + 1)) (facetList L (d + 1))

/-- **Poincaré duality for the generic reduction** of a homology sphere in characteristic two. -/
theorem isDegreeFunctional_degreeMap (hL : IsGorensteinStar k L d) :
    IsDegreeFunctional (paramKernel k L d) (d + 1) (genericDegree k L d) where
  homogeneousComponent_mem _ hp i := reduction_homogeneousComponent hp i
  map_eq_zero _ hp h := (isFacetSystem_genericMatrix hL).degreeMap_eq_zero_of_isHomogeneous h hp
  mem_of_lt i p hi hp := by
    have h1 := finrank_gradedPiece_genericMatrix hL i
    rw [hNumber_eq_zero_of_lt hi] at h1
    have h2 : gradedPiece L (genericMatrix k ι (d + 1)) i = ⊥ :=
      Submodule.finrank_eq_zero.mp (by exact_mod_cast h1)
    exact (Submodule.eq_bot_iff _).mp h2 _ ⟨p, hp, rfl⟩
  mem_of_forall i j p hij hp h := by
    by_contra h0
    obtain ⟨m, hm, h1⟩ := exists_degreeMap_ne_zero_of_isGorensteinStar hL (by omega) hp h0
    refine h1 ?_
    rw [mul_comm]
    exact h _ (isHomogeneous_monomial _ (by omega))

/-- **The weak Lefschetz property** in terms of polynomials. -/
theorem mem_paramKernel_of_genericForm_mul_mem (hL : IsGorensteinStar k L d) {i : ℕ}
    (hi : 2 * i < d + 1) {p : MvPolynomial ι (GenericField k ι (d + 1))} (hp : p.IsHomogeneous i)
    (h : genericForm (genericRow k ι (d + 1)) * p ∈ paramKernel k L d) :
    p ∈ paramKernel k L d := by
  by_contra h0
  refine genericForm_mul_ne_zero_of_isGorensteinStar hL hi ⟨p, hp, rfl⟩ h0 ?_
  have h1 := mem_paramKernel_iff.mp h
  rwa [map_mul] at h1

end Generic

end TopComb.GNumbers
