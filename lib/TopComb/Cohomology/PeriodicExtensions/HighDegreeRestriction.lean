module

public import TopComb.Cohomology.PeriodicExtensions.CyclicFamilies
public import TopComb.Cohomology.PeriodicExtensions.TrivialPowerAction

/-!
# Restriction to the singular set in high degrees

We combine the localization theorem for pairs, the periodicity in high degrees and the injectivity
of the multiplication by `t` on the singular set. This gives T. tom Dieck, *Transformation Groups*
(de Gruyter 1987), III.(4.9), p. 199, for pairs of spaces and the coefficients for which `t` is
injective on the singular set without further hypotheses.

* `TopComb.PeriodicExtensions.injective_cyclicMul_of_dvd`: for `G = ℤ/m`, if `p` divides the
  orders of all isotropy groups and `p = 0` in `K`, the multiplication by `t` is injective;
* `TopComb.PeriodicExtensions.cyclic_restriction_prime`: the restriction for coefficients of
  characteristic `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair)
open TopComb.CirclePeriodicity (mulT)
open TopComb.Volovikov.Periodicity (Cg)

namespace TopComb.PeriodicExtensions

/-! ### Finite cyclic groups -/

section Cyclic

variable (m : ℕ) [NeZero m] {X : Type} [TopologicalSpace X] [MulAction (Cg m) X]

/-- A subgroup of `ℤ/m` contains the preimages of the roots of unity whose order divides its
order. -/
theorem exists_mem_rotHom_eq (H : Subgroup (Cg m)) {c : Circle} (hc : c ^ Nat.card H = 1) :
    ∃ g ∈ H, rotHom m g = c := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let f : H → Cech.circleRoots (Nat.card H) := fun g ↦ ⟨rotHom m g.1, Cech.mem_circleRoots.2 (by
    rw [← map_pow]
    exact (congrArg (rotHom m) (congrArg Subtype.val (pow_card_eq_one' (x := g)))).trans
      (map_one _))⟩
  have hf : Function.Injective f := fun a b h ↦ Subtype.ext (Multiplicative.toAdd.injective
    (ZMod.injective_toCircle (congrArg Subtype.val h)))
  have := finite_circleRoots_of_neZero (Nat.card H)
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card f).2
    ⟨hf, (natCard_circleRoots (Nat.card H)).symm⟩).2 ⟨c, Cech.mem_circleRoots.2 hc⟩
  exact ⟨g.1, g.2, congrArg Subtype.val hg⟩

variable [ContinuousConstSMul (Cg m) X] {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- **Injectivity of the multiplication by `t`**, `G = ℤ/m`: if `p` divides the orders of all
isotropy groups of `X` and `p = 0` in `K`, then the multiplication by `t` is injective on
`H_G^*(X, A; M)`. -/
theorem injective_cyclicMul_of_dvd {p : ℕ} (hp : p ≠ 0) (hK : (p : K) = 0)
    (hX : ∀ x : X, p ∣ Nat.card (stabilizer (Cg m) x)) (A : SubMulAction (Cg m) X) (n : ℕ) :
    Function.Injective (cyclicMul m M A n) := by
  have hW (c : Circle) (hc : c ^ p = 1) (w : RotationCircle.Orbit m X) : c • w = w := by
    obtain ⟨x, z, rfl⟩ := orbitMk_surjective w
    obtain ⟨d, hd⟩ := hX x
    obtain ⟨g, hg, hgc⟩ := exists_mem_rotHom_eq m (stabilizer (Cg m) x) (c := c⁻¹) (by
      rw [hd, inv_pow, pow_mul, hc, one_pow, inv_one])
    rw [smul_orbitMk]
    exact (orbitMk_eq_iff m).2 ⟨g, hg, by rw [hgc]⟩
  have h := injective_mulT_of_roots hp hW M (inducedPart m A) hK n
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (inductionEquiv m A M n).surjective x
  rw [← inductionEquiv_mulT] at hx
  have h₁ := (inductionEquiv m A M (n + 2)).injective (hx.trans (map_zero _).symm)
  exact (congrArg _ (h (h₁.trans (map_zero _).symm))).trans (map_zero _)

omit [NeZero m] in
/-- In a ring with `p = 0`, `p` prime, the integers prime to `p` are units. -/
theorem isUnit_natCast_of_not_dvd {K : Type} [CommRing K] {p : ℕ} (hp : p.Prime)
    (hK : (p : K) = 0) {n : ℕ} (h : ¬ p ∣ n) : IsUnit (n : K) := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((hp.coprime_iff_not_dvd).2 h)
  have h₁ := congrArg (Int.cast : ℤ → K) hab
  push_cast at h₁
  rw [hK, mul_zero, zero_add, mul_comm] at h₁
  exact IsUnit.of_mul_eq_one _ h₁

omit [NeZero m] in
/-- For coefficients of prime characteristic `p` the order of a subgroup is invertible on `M` if and
only if it is prime to `p`. -/
theorem isInvertibleOn_iff_of_prime {p : ℕ} (hp : p.Prime) (hK : (p : K) = 0) [Nontrivial M]
    (H : Subgroup (Cg m)) : IsInvertibleOn m M H ↔ ¬ p ∣ Nat.card H := by
  constructor
  · rintro h ⟨d, hd⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have h₀ (z : M) : Nat.card H • z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul K, hd, Nat.cast_mul, hK, zero_mul, zero_smul]
    exact hxy (h.1 ((h₀ x).trans (h₀ y).symm))
  · intro h
    have h₁ : Function.Bijective fun x : M ↦ (Nat.card H : K) • x :=
      (isUnit_natCast_of_not_dvd hp hK h).smul_bijective
    simp only [Nat.cast_smul_eq_nsmul] at h₁
    exact h₁

/-- **Restriction in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.9)), for `G =
ℤ/m`, a pair `(X, A)` and coefficients in a module `M ≠ 0` over a ring with `p = 0`, `p` prime. Let
`F` be the set of the points whose isotropy group has an order divisible by `p`, let `F` be taut in
`X` and `F ∩ A` in `A`, let `X ∖ F` be of finite type for the family `𝔉`, and let
`Hⁱ(X, A; M) = 0` for `i > n`. Then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for
`r > n` and an epimorphism for `r > n - 1`. -/
theorem cyclic_restriction_prime {p : ℕ} (hp : p.Prime) (hK : (p : K) = 0) [Nontrivial M]
    [T2Space X] (A : SubMulAction (Cg m) X) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))
    (htaut : IsBorelTautSubset M (singularIsotropy m X M))
    (htaut' : IsBorelTautSubset M (restrictPart A (singularIsotropy m X M)))
    (hfin : IsFiniteInvertibleType m M (subMulActionCompl (singularIsotropy m X M))) (r : ℕ) :
    (n < r → Function.Bijective (pairRestrict M (singularIsotropy m X M) A r)) ∧
      (n < r + 1 → Function.Surjective (pairRestrict M (singularIsotropy m X M) A r)) := by
  have hu (H : Subgroup (Cg m)) (hH : IsInvertibleOn m M H) : IsUnit (Nat.card H : K) :=
    isUnit_natCast_of_not_dvd hp hK ((isInvertibleOn_iff_of_prime m M hp hK H).1 hH)
  have ht (k : ℕ) : Function.Injective
      (cyclicMul m M (restrictPart (singularIsotropy m X M) A) k) := by
    refine injective_cyclicMul_of_dvd m M hp.ne_zero hK (fun x ↦ ?_) _ k
    have hx : ¬ IsInvertibleOn m M (stabilizer (Cg m) (x : X)) := x.2
    rw [isInvertibleOn_iff_of_prime m M hp hK, not_not] at hx
    rwa [SubMulAction.stabilizer_of_subMul]
  have h := cyclic_restriction m hu A hX (isClosed_singularIsotropy m M) htaut htaut' hfin r
  exact ⟨fun hr ↦ ⟨h.1 hr, h.2 (by omega) fun k _ ↦ ht k⟩, fun hr ↦ h.2 hr fun k _ ↦ ht k⟩

end Cyclic

end TopComb.PeriodicExtensions
