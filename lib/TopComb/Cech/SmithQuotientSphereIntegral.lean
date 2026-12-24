module

public import TopComb.Cech.SmithQuotientSphereCech
public import TopComb.Cech.Transfer

/-!
# The integral Čech cohomology of the orbit space of a sphere

The cohomology form of the integral part of Exercise III.3 of Bredon, *Introduction to Compact
Transformation Groups* (p. 167), for finitistic spaces: let `G` of prime order `p` act on a
finitistic paracompact Hausdorff space `X` which is an integral Čech cohomology `n`-sphere. By
Theorem III.7.11, `X^G` is a mod `p` Čech cohomology sphere of some dimension `r`, `−1 ≤ r ≤ n`. The
coefficient sequence `0 → ℤ → ℤ → ℤ_p → 0` and the transfer give the groups `Ȟⁱ(X/G; ℤ)`: `ℤ` for
`i = 0`, `ℤ` for `i = n` if `n − r` is even, and `ℤ_p` for `i = r + 3, r + 5, …` up to `n`.

* `Cech.exists_isFixedCohomologySphere`: the fixed set of a sphere.
* `Cech.isMixedGroup_quotient_cohomology`: the groups `Ȟⁱ(X/G; ℤ)`.
* `Cech.odd_iff_forall_smulCohomologyMap_eq_id`: `n − r` is even if and only if `G` acts trivially
  on `Ȟⁿ(X; ℤ)`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Limits MulAction
open scoped Pointwise

namespace TopComb.Cech

universe u

section Coefficients

variable (p : ℕ) [Fact p.Prime] {Y : Type u} [TopologicalSpace Y] (B : Set Y)

/-- **Reduction mod `p`** `Ȟⁱ(Y, B; ℤ) → Ȟⁱ(Y, B; ℤ_p)`, a homomorphism of abelian groups. -/
def cohomologyReduction (i : ℕ) :
    cohomology PUnit.{1} Y B intCoeff.{u} i →+ cohomology PUnit.{1} Y B (modCoeff.{u} p) i :=
  (coefficientMap (G := PUnit.{1}) .rel B (reductionCoeff p) i).hom.toAddMonoidHom

/-- **The Bockstein map** `Ȟⁱ(Y, B; ℤ_p) → Ȟⁱ⁺¹(Y, B; ℤ)`, a homomorphism of abelian groups. -/
def cohomologyBockstein (i : ℕ) :
    cohomology PUnit.{1} Y B (modCoeff.{u} p) i →+ cohomology PUnit.{1} Y B intCoeff.{u} (i + 1) :=
  (bockstein (G := PUnit.{1}) p .rel B i).hom.toAddMonoidHom

/-- The coefficient sequence at `Ȟⁱ(Y, B; ℤ)`, the target of the multiplication by `p`. -/
theorem cohomologyReduction_eq_zero_iff (i : ℕ) (x : cohomology PUnit.{1} Y B intCoeff.{u} i) :
    cohomologyReduction p B i x = 0 ↔ ∃ y, p • y = x := by
  refine (exact_coefficientMap_mul_reduction (G := PUnit.{1}) p .rel B i x).trans ?_
  simp only [Set.mem_range, coefficientMap_mul_apply]

/-- The coefficient sequence at `Ȟⁱ(Y, B; ℤ_p)`. -/
theorem cohomologyBockstein_eq_zero_iff (i : ℕ)
    (y : cohomology PUnit.{1} Y B (modCoeff.{u} p) i) :
    cohomologyBockstein p B i y = 0 ↔ ∃ x, cohomologyReduction p B i x = y :=
  exact_coefficientMap_reduction_bockstein (G := PUnit.{1}) p .rel B i y

/-- The coefficient sequence at `Ȟⁱ⁺¹(Y, B; ℤ)`, the source of the multiplication by `p`. -/
theorem nsmul_eq_zero_iff_exists_cohomologyBockstein (i : ℕ)
    (x : cohomology PUnit.{1} Y B intCoeff.{u} (i + 1)) :
    p • x = 0 ↔ ∃ y, cohomologyBockstein p B i y = x := by
  rw [← coefficientMap_mul_apply (G := PUnit.{1}) p .rel B (i + 1) x]
  exact exact_bockstein_coefficientMap_mul (G := PUnit.{1}) p .rel B i x

/-- The order of `Ȟⁱ(Y, B; ℤ_p)`. -/
theorem card_modCohomology {i k : ℕ}
    (h : rankENat (ZMod p) (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) = k) :
    Nat.card (cohomology PUnit.{1} Y B (modCoeff.{u} p) i) = p ^ k := by
  obtain ⟨hfd, hfr⟩ := finrank_eq_of_rankENat h
  have h1 : Nat.card (cohomology PUnit.{1} Y B (Smith.fieldCoeff.{0, u} (ZMod p)) i) = p ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, hfr]
  rw [← h1]
  exact Nat.card_congr
    (modCohomologyIso (G := PUnit.{1}) p .rel B i).toLinearEquiv.toEquiv.symm

end Coefficients

section Quotient

variable (G : Type*) [Group G] [Fintype G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]

variable (X) in
/-- **The projection** `π^* : Ȟⁱ(X/G; ℤ) → Ȟⁱ(X; ℤ)`. -/
def intPullback (i : ℕ) :
    cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅) intCoeff.{u} i →+
      cohomology PUnit.{1} X ∅ intCoeff.{u} i :=
  (quotientProjCohomologyMap G ∅ intCoeff.{u} i).hom.toAddMonoidHom

variable (X) in
/-- **The transfer** `μ^* : Ȟⁱ(X; ℤ) → Ȟⁱ(X/G; ℤ)`. -/
def intCohomologyTransfer (i : ℕ) :
    cohomology PUnit.{1} X ∅ intCoeff.{u} i →+
      cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅)
        intCoeff.{u} i :=
  (transferCohomology intCoeff.{u} i (smul_empty_subset_empty (G := G))).hom.toAddMonoidHom

theorem intCohomologyTransfer_intPullback (i : ℕ) (y : cohomology PUnit.{1}
    (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅) intCoeff.{u} i) :
    intCohomologyTransfer G X i (intPullback G X i y) = Fintype.card G • y := by
  have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (quotientProjCohomologyMap_comp_transferCohomology intCoeff.{u} i
      (smul_empty_subset_empty (G := G) (X := X)))) y
  exact h

omit [Fintype G] [T2Space X] [ParacompactSpace X] in
theorem smulCohomologyMap_intPullback (i : ℕ) (g : G) (y : cohomology PUnit.{1}
    (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅) intCoeff.{u} i) :
    (smulCohomologyMap intCoeff.{u} i (smul_empty_subset_empty (G := G)) g).hom
      (intPullback G X i y) = intPullback G X i y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (quotientProjCohomologyMap_comp_smulCohomologyMap (A := (∅ : Set X)) intCoeff.{u} i
      (smul_empty_subset_empty (G := G)) g)) y

theorem intPullback_intCohomologyTransfer (i : ℕ)
    (h : ∀ g : G, smulCohomologyMap intCoeff.{u} i (smul_empty_subset_empty (G := G) (X := X)) g =
      𝟙 _) (x : cohomology PUnit.{1} X ∅ intCoeff.{u} i) :
    intPullback G X i (intCohomologyTransfer G X i x) = Fintype.card G • x := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (transferCohomology_comp_quotientProjCohomologyMap intCoeff.{u} i
      (smul_empty_subset_empty (G := G) (X := X)))) x
  rw [Finset.sum_congr rfl fun g _ => h g, Finset.sum_const, Finset.card_univ] at h1
  exact h1

variable {G} {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) (hX : Finitistic X) {n s : ℕ}

omit [Fintype G] in
include hG hX in
/-- **The fixed set of a sphere** (Theorem III.7.11, p. 145): it is a mod `p` Čech cohomology sphere
of some dimension `s − 1 ≤ n`, with `n − (s − 1)` even if `p` is odd. -/
theorem exists_isFixedCohomologySphere [Finite G] (hS : IsModCohomologySphere p X n) :
    ∃ s ≤ n + 1, IsFixedCohomologySphere p G X s ∧ (p ≠ 2 → Odd (n + s)) := by
  obtain ⟨g, hg⟩ := Smith.exists_generator_of_card_eq_prime hG
  rcases prime_fixed_isModCohomologySphere hG hg hX hS with ⟨hF, hn⟩ | ⟨r, hr, hF, hn⟩
  · exact ⟨0, by omega, Or.inl ⟨rfl, hF⟩, fun hp => by simpa using hn hp⟩
  · refine ⟨r + 1, by omega, Or.inr ⟨r, rfl, hF⟩, fun hp => ?_⟩
    obtain ⟨k, hk⟩ := hn hp
    exact ⟨r + k, by omega⟩

include hG hX in
/-- **The integral cohomology of the orbit space of a sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.3, p. 167, in cohomology for finitistic spaces): let `G` of
prime order `p` act on a finitistic integral Čech cohomology `n`-sphere `X` with `X^G` a mod `p`
Čech cohomology sphere of dimension `r = s − 1 ≤ n`. Then `Ȟⁱ(X/G; ℤ)` is `(ℤ/p)ᵗ × ℤᶜ`, where
`t = 1` for `i = r + 3, r + 5, …` up to `n` and `t = 0` otherwise, and `c` counts `1` for `i = 0`,
and `1` for `i = n` if `n − r` is even. -/
theorem isMixedGroup_quotient_cohomology (hS : IsIntCohomologySphere X n) (hsn : s ≤ n + 1)
    (hF : IsFixedCohomologySphere p G X s) (i : ℕ) :
    IsMixedGroup p (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅ intCoeff.{u} i)
      (quotientSphereCotorsion n s i) (quotientSphereFree n s i) := by
  obtain ⟨g, hg⟩ := Smith.exists_generator_of_card_eq_prime hG
  have hcard : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card, hG]
  have hmod := hS.isModCohomologySphere p
  obtain ⟨x₀⟩ := nonempty_of_isModCohomologySphere hmod
  have : Nonempty (orbitRel.Quotient G X) := ⟨Quotient.mk _ x₀⟩
  have hset : Quotient.mk (orbitRel G X) '' (∅ : Set X) = ∅ := image_empty _
  have hne : ∃ x : cohomology PUnit.{1} (orbitRel.Quotient G X) (Quotient.mk (orbitRel G X) '' ∅)
      intCoeff.{u} 0, x ≠ 0 := by
    rw [hset]
    obtain ⟨v, hv⟩ := exists_reduction_ne_zero p (X := orbitRel.Quotient G X)
    exact ⟨v, fun h => hv (by rw [h, map_zero])⟩
  have hB : ∀ j, rankENat (ZMod p) (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' ∅) (Smith.fieldCoeff.{0, u} (ZMod p)) j) =
        (quotientSphereBetti n s j : ℕ) := by
    rw [hset]
    exact rankENat_quotient_cohomology_of_isFixedCohomologySphere hG hg hX hmod hsn hF
  have key := isMixedGroup_of_cohomology_sequence (p := p) (n := n) (s := s) hsn
    (cohomologyReduction p (Quotient.mk (orbitRel G X) '' ∅))
    (cohomologyBockstein p (Quotient.mk (orbitRel G X) '' ∅))
    (cohomologyReduction_eq_zero_iff p _) (cohomologyBockstein_eq_zero_iff p _)
    (nsmul_eq_zero_iff_exists_cohomologyBockstein p _)
    (eq_zero_of_prime_smul_eq_zero_zero p) (fun j => card_modCohomology p _ (hB j))
    (fun j => (hS j).map LinearEquiv.toAddEquiv) (intPullback G X) (intCohomologyTransfer G X)
    (fun j y => by rw [intCohomologyTransfer_intPullback, hcard]) hne i
  rwa [hset] at key

include hG hX in
/-- **Parity and the action on the top cohomology of a sphere** (Bredon, *Introduction to Compact
Transformation Groups*, Exercise III.3, p. 167, in cohomology for finitistic spaces): let `G` of
prime order `p` act on a finitistic integral Čech cohomology `n`-sphere `X` with `X^G` a mod `p`
Čech cohomology sphere of dimension `r = s − 1 ≤ n`. Then `n − r` is even if and only if `G` acts
trivially on `Ȟⁿ(X; ℤ)`. -/
theorem odd_iff_forall_smulCohomologyMap_eq_id (hS : IsIntCohomologySphere X n) (hsn : s ≤ n + 1)
    (hF : IsFixedCohomologySphere p G X s) :
    Odd (n + s) ↔ ∀ g : G, smulCohomologyMap intCoeff.{u} n
      (smul_empty_subset_empty (G := G) (X := X)) g = 𝟙 _ := by
  have hcard : Fintype.card G = p := by rw [← Nat.card_eq_fintype_card, hG]
  have hA : IsMixedGroup p (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' ∅) intCoeff.{u} n)
      (quotientSphereCotorsion n s n) (quotientSphereFree n s n) := by
    rw [image_empty]
    exact isMixedGroup_quotient_cohomology hG hX hS hsn hF n
  obtain ⟨e⟩ := (hS n).map LinearEquiv.toAddEquiv
  have e' : cohomology PUnit.{1} X ∅ intCoeff.{u} n ≃+ (Fin (sphereBetti n n) → ℤ) := e
  rw [odd_iff_quotientSphereFree_eq]
  constructor
  · intro h g
    rw [h] at hA
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact eq_self_of_comp_transfer_eq hA e' (intPullback G X n) (intCohomologyTransfer G X n)
      (fun y => by rw [intCohomologyTransfer_intPullback, hcard])
      (smulCohomologyMap intCoeff.{u} n (smul_empty_subset_empty (G := G)) g).hom.toAddMonoidHom
      (smulCohomologyMap_intPullback G n g) x
  · intro h
    have h1 := le_of_transfer_comp_eq hA e' (intPullback G X n) (intCohomologyTransfer G X n)
      (fun x => by rw [intPullback_intCohomologyTransfer G n h, hcard])
    refine le_antisymm ?_ h1
    rw [quotientSphereFree, sphereBetti, ite_eq_left (c := n = n) rfl]
    split_ifs <;> omega

end Quotient

end TopComb.Cech
