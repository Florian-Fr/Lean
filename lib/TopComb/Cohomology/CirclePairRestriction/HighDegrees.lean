module

public import TopComb.Cohomology.PeriodicExtensions.HighDegreeRestriction
public import TopComb.ClassifyingSpaces.CircleActions.CircleComplexes
public import TopComb.Mackey.OrdinaryTheory.CircleQuotients

/-!
# Restriction to the points with non-invertible isotropy groups for circle spaces

Let `G = S¹` and let `M` be a module over a commutative ring `K`. We say that the order of a
subgroup `H` of `G` is invertible on `M` if `H` is finite and the multiplication by `|H|` is
bijective on `M`, or if `M = 0`; in both cases this means that the multiplication by `Nat.card H`
is bijective on `M`, since `Nat.card H = 0` for infinite groups. Let `F ⊆ X` be the set of the
points of a Hausdorff `G`-space whose isotropy group does not have this property. If the
localization theorem applies and `Hⁱ(X, A; M) = 0` for `i > n`, then the restriction
`Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n - 1`, and it is surjective for
`r > n - 2` if the class `t` acts injectively on `H_G^*(F, F ∩ A; M)` in the degrees from `r` on.
This condition is satisfied if `p = 0` in `K` for a prime number `p`, or if the integers `k ≠ 0` are
invertible in `K`. See T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.9) and the
conventions of III.4, pp. 197–199. The corresponding statements for finite cyclic groups are in the
files `CyclicFamilies` and `HighDegreeRestriction` of the directory `PeriodicExtensions`.

* `TopComb.CirclePairRestriction.singularIsotropy`: the set `F`, and
  `TopComb.CirclePairRestriction.isClosed_singularIsotropy`;
* `TopComb.CirclePairRestriction.IsFiniteInvertibleType`: finite type for the family `𝔉`;
* `TopComb.CirclePairRestriction.circle_restriction`: the restriction in high degrees;
* `TopComb.CirclePairRestriction.circle_restriction_prime`,
  `TopComb.CirclePairRestriction.circle_restriction_rational`: coefficients of characteristic `p`
  and of characteristic zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti
open TopComb.PairLocalization (H R pull rel)
open TopComb.RelativeDouble (pair)
open TopComb.CirclePeriodicity (mulT)
open TopComb.PeriodicExtensions

namespace TopComb.CirclePairRestriction

/-! ### Small subgroups and isotropy groups -/

section Isotropy

/-- A subgroup of the circle in the ball of radius `1/2` about `1` is trivial. -/
theorem eq_one_of_forall_norm_lt {S : Subgroup Circle}
    (hS : ∀ z ∈ S, ‖(z : ℂ) - 1‖ < 1 / 2) {z : Circle} (hz : z ∈ S) : z = 1 := by
  by_contra hne
  have hd : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.2 fun h ↦ hne (Circle.ext (sub_eq_zero.1 h))
  have h1 (k : ℕ) : ‖(z : ℂ) - 1‖ * (3 / 2) ^ k ≤ ‖((z ^ 2 ^ k : Circle) : ℂ) - 1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      let w : Circle := z ^ 2 ^ k
      have hw : ‖(w : ℂ) - 1‖ < 1 / 2 := hS w (S.pow_mem hz _)
      have h2 : ((z ^ 2 ^ (k + 1) : Circle) : ℂ) - 1 = ((w : ℂ) - 1) * ((w : ℂ) + 1) := by
        have : (z ^ 2 ^ (k + 1) : Circle) = w * w := by rw [pow_succ, pow_mul, pow_two]
        rw [this, Circle.coe_mul]
        ring
      have h3 : 3 / 2 ≤ ‖(w : ℂ) + 1‖ := by
        have h4 := norm_sub_norm_le (2 : ℂ) (1 - (w : ℂ))
        rw [show (2 : ℂ) - (1 - (w : ℂ)) = (w : ℂ) + 1 by ring, norm_sub_rev,
          Complex.norm_ofNat] at h4
        linarith
      rw [h2, norm_mul, pow_succ, ← mul_assoc]
      exact mul_le_mul ih h3 (by norm_num) (norm_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖(z : ℂ) - 1‖)
    (by norm_num : (1 : ℝ) < 3 / 2)
  have h5 := (div_lt_iff₀' hd).1 hk
  exact absurd (hS _ (S.pow_mem hz (2 ^ k))) (not_lt.2 (h5.le.trans (h1 k)))

variable {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- The circle is infinite. -/
theorem infinite_circle : Infinite Circle := by
  have := (Ioc_infinite (neg_lt_self Real.pi_pos)).to_subtype
  exact Infinite.of_injective _ Circle.argEquiv.symm.injective

/-- The elements of a finite subgroup of the circle of order `k` are the `k`-th roots of unity. -/
theorem mem_iff_pow_card {S : Subgroup Circle} [Finite S] {z : Circle} :
    z ∈ S ↔ z ^ Nat.card S = 1 := by
  obtain ⟨m, hm, rfl⟩ := eq_circleRoots_of_isClosed (H := S) (S : Set Circle).toFinite.isClosed
    fun h ↦ by
      have h1 : Finite (⊤ : Subgroup Circle) := h ▸ inferInstance
      have : Finite Circle := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
      exact infinite_circle.not_finite this
  have : NeZero m := ⟨hm.ne'⟩
  have hc : Nat.card (Cech.circleRoots m) = m := natCard_circleRoots m
  rw [hc]
  exact Cech.mem_circleRoots

/-- **Isotropy groups near a point with a finite isotropy group**: if `Sₓ` is finite, then
`S_y ⊆ Sₓ` for the points `y` of a neighbourhood of `x`. -/
theorem eventually_stabilizer_le [T2Space X] [ContinuousSMul Circle X] (x : X)
    [Finite (stabilizer Circle x)] :
    ∀ᶠ y in 𝓝 x, stabilizer Circle y ≤ stabilizer Circle x := by
  let k := Nat.card (stabilizer Circle x)
  let D : Set Circle := {z | ‖((z ^ k : Circle) : ℂ) - 1‖ < 1 / 2}
  have hD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have h1 : Dᶜ ×ˢ {x} ⊆ {w : Circle × X | w.1 • w.2 ≠ w.2} := by
    rintro ⟨z, y⟩ ⟨hz, rfl⟩ h
    refine hz ?_
    have h2 : z ^ k = 1 := mem_iff_pow_card.1 (h : z ∈ stabilizer Circle y)
    change ‖((z ^ k : Circle) : ℂ) - 1‖ < 1 / 2
    rw [h2]
    norm_num
  obtain ⟨U, V, -, hV, hU, hxV, hUV⟩ := generalized_tube_lemma hD.isClosed_compl.isCompact
    isCompact_singleton (isClosed_eq (continuous_smul (M := Circle) (X := X))
      continuous_snd).isOpen_compl h1
  filter_upwards [hV.mem_nhds (hxV rfl)] with y hy z hz
  have h3 (w : Circle) (hw : w ∈ stabilizer Circle y) : ‖((w ^ k : Circle) : ℂ) - 1‖ < 1 / 2 := by
    by_contra h
    exact hUV (show (w, y) ∈ U ×ˢ V from ⟨hU h, hy⟩) hw
  refine mem_iff_pow_card.2 (eq_one_of_forall_norm_lt
    (S := (stabilizer Circle y).map (powMonoidHom k)) ?_ ⟨z, hz, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩
  exact h3 w hw

end Isotropy

/-! ### The family of a coefficient module -/

section Family

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- The multiplication by the order of `H` is bijective on `M`; for infinite groups `H` this means
`M = 0`. -/
def IsInvertibleOn (S : Subgroup Circle) : Prop :=
  Function.Bijective fun x : M ↦ Nat.card S • x

/-- The order of an infinite group is invertible on `M` only for `M = 0`. -/
theorem isInvertibleOn_iff_of_infinite (S : Subgroup Circle) [Infinite S] :
    IsInvertibleOn M S ↔ Subsingleton M := by
  have h (x : M) : Nat.card S • x = 0 := by rw [Nat.card_eq_zero_of_infinite, zero_smul]
  refine ⟨fun hS ↦ ⟨fun x y ↦ hS.1 ((h x).trans (h y).symm)⟩, fun hM ↦
    ⟨fun x y _ ↦ Subsingleton.elim x y, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩

/-- **Finite type for the family** `𝔉` (T. tom Dieck, *Transformation Groups*, III.(3.2)): the
space is covered by finitely many open invariant sets with equivariant maps to orbits `S¹/H`, where
the order of `H` is invertible on `M`. -/
def IsFiniteInvertibleType (Y : Type) [TopologicalSpace Y] [MulAction Circle Y] : Prop :=
  ∃ (r : ℕ) (U : Fin r → SubMulAction Circle Y) (S : Fin r → Subgroup Circle),
    (∀ j, IsOpen (U j : Set Y)) ∧ (∀ y : Y, ∃ j, y ∈ U j) ∧ (∀ j, IsInvertibleOn M (S j)) ∧
      ∀ j, Nonempty (EquivariantMap Circle (U j) (Circle ⧸ S j))

variable (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- **The set** `F` of the points whose isotropy group has an order that is not invertible on `M`
(the complement of the part `X(𝔉)` for the family `𝔉` of III.4, p. 197). -/
def singularIsotropy : SubMulAction Circle X where
  carrier := {x | ¬ IsInvertibleOn M (stabilizer Circle x)}
  smul_mem' g x hx := by
    change ¬ IsInvertibleOn M (stabilizer Circle (g • x))
    have h : stabilizer Circle (g • x) = stabilizer Circle x := by
      ext a
      rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_smul, mul_comm, ← smul_smul,
        smul_left_cancel_iff]
    rw [h]
    exact hx

variable {M} in
/-- If the order of `H` is invertible on `M`, so are the orders of the subgroups of `H`. -/
theorem IsInvertibleOn.mono {S S' : Subgroup Circle} (h : IsInvertibleOn M S') (hS : S ≤ S') :
    IsInvertibleOn M S := by
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hS
  have he : (fun x : M ↦ Nat.card S' • x) = fun x ↦ Nat.card S • c • x :=
    funext fun x ↦ by rw [hc, mul_smul]
  have he' : (fun x : M ↦ Nat.card S' • x) = fun x ↦ c • Nat.card S • x :=
    funext fun x ↦ by rw [hc, mul_comm, mul_smul]
  rw [IsInvertibleOn] at h
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · rw [he'] at h
    exact h.1 (congrArg (c • ·) hxy)
  · rw [he] at h
    obtain ⟨x, hx⟩ := h.2 y
    exact ⟨c • x, hx⟩

variable {X}

/-- The set `F` is closed in a Hausdorff space. -/
theorem isClosed_singularIsotropy [T2Space X] [ContinuousSMul Circle X] :
    IsClosed (singularIsotropy M X : Set X) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx ↦ ?_)
  have hx' : IsInvertibleOn M (stabilizer Circle x) := not_not.1 hx
  cases finite_or_infinite (stabilizer Circle x) with
  | inl h =>
    filter_upwards [eventually_stabilizer_le x] with y hy h'
    exact h' (hx'.mono hy)
  | inr h =>
    have hM := (isInvertibleOn_iff_of_infinite M _).1 hx'
    refine Filter.univ_mem' fun y h' ↦ h' ?_
    exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩

end Family

/-! ### Torsion of the class `t` -/

section Torsion

variable (K : Type) [CommRing K] {X : Type} [TopologicalSpace X] [MulAction Circle X]

/-- The class `t` restricts to the class `t` of an invariant subset. -/
theorem cohomologyMap_borelInclusion_baseChern (A : SubMulAction Circle X) :
    cohomologyMap (TopCat.ofHom (borelInclusion A)) 2 (CircleBorel.baseChern K X) =
      CircleBorel.baseChern K A :=
  baseChern_borelOf K _ _

/-- The character `gH ↦ g^{|H|}` of the orbit `S¹/H` with values in the circle. -/
def orbitCharacter (S : Subgroup Circle) : C(Circle ⧸ S, Circle) where
  toFun := Quotient.lift (fun g : Circle ↦ g ^ Nat.card S) fun a b h ↦ by
    have hab : a⁻¹ * b ∈ S := QuotientGroup.leftRel_apply.1 h
    have h' : (a⁻¹ * b) ^ Nat.card S = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨a⁻¹ * b, hab⟩ : S)))
    rw [mul_pow, inv_pow, inv_mul_eq_one] at h'
    exact h'
  continuous_toFun := (continuous_pow _).quotient_lift _

/-- The character of an orbit is equivariant along the power map. -/
theorem orbitCharacter_smul (S : Subgroup Circle) (g : Circle) (z : Circle ⧸ S) :
    orbitCharacter S (g • z) = g ^ Nat.card S * orbitCharacter S z :=
  Quotient.inductionOn z fun z ↦ mul_pow g z _

variable [ContinuousConstSMul Circle X]

/-- **Torsion over an orbit**: if there is an equivariant map `X → S¹/H`, then `|H| t = 0` in
`H²(X_G; K)`. -/
theorem nsmul_baseChern_eq_zero_of_orbit {S : Subgroup Circle}
    (f : EquivariantMap Circle X (Circle ⧸ S)) :
    Nat.card S • CircleBorel.baseChern K X = 0 :=
  CircleBorel.nsmul_baseChern_eq_zero K _
    ((orbitCharacter S).comp ⟨f, f.continuous_toFun⟩) fun g x ↦
      (congrArg (orbitCharacter S) (f.map_smul' g x)).trans (orbitCharacter_smul S g (f x))

variable {K} (M : ModuleCat.{0} K)
  (hK : ∀ S : Subgroup Circle, IsInvertibleOn M S → IsUnit (Nat.card S : K))

include hK

/-- On a space of finite type for the family `𝔉` a power of the class `t` vanishes. -/
theorem exists_classPower_eq_zero (hX : IsFiniteInvertibleType M X) :
    ∃ r, classPower (TopCat.of (BorelQuotient Circle X)) (CircleBorel.baseChern K X) r = 0 := by
  obtain ⟨r, U, S, hU, hcov, hS, hf⟩ := hX
  refine ⟨r, Volovikov.cupProd_eq_zero_of_iUnion_eq_univ _ (fun j ↦ range (borelInclusion (U j)))
    (fun j ↦ (isOpenEmbedding_borelInclusion _ (hU j)).isOpen_range)
    (eq_univ_of_forall fun z ↦ ?_) fun j ↦ ?_⟩
  · induction z using Quotient.inductionOn with | _ z
    obtain ⟨j, hj⟩ := hcov z.2
    exact mem_iUnion.2 ⟨j, Quotient.mk _ (z.1, ⟨z.2, hj⟩), rfl⟩
  · refine singularCohomologyMap_subtypeVal_range_eq_zero (ModuleCat.of K K)
      (isOpenEmbedding_borelInclusion _ (hU j)) _ ?_
    refine (cohomologyMap_borelInclusion_baseChern K (U j)).trans ?_
    have h := nsmul_baseChern_eq_zero_of_orbit K (hf j).some
    rw [← Nat.cast_smul_eq_nsmul K] at h
    exact (hK _ (hS j)).smul_eq_zero.1 h

end Torsion

/-! ### Restriction in high degrees -/

section Restriction

variable {K : Type} [CommRing K] {M : ModuleCat.{0} K} {X : Type} [TopologicalSpace X]
  [MulAction Circle X] [ContinuousSMul Circle X]
  (A : SubMulAction Circle X) {n : ℕ}
  (hX : ∀ i, n < i → Subsingleton (R M (pair (A : Set X)) i))

section General

variable (hK : ∀ S : Subgroup Circle, IsInvertibleOn M S → IsUnit (Nat.card S : K))
  {F : SubMulAction Circle X} (hF : IsClosed (F : Set X)) (htaut : IsBorelTautSubset M F)
  (htaut' : IsBorelTautSubset M (restrictPart A F))
  (hfin : IsFiniteInvertibleType M (subMulActionCompl F))

include hK hX hF htaut htaut' hfin

/-- **Restriction in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.9)), for
`G = S¹`, a pair `(X, A)` and coefficients in `M`. Let `F` be closed and taut in `X`, let `F ∩ A` be
taut in `A`, let `X ∖ F` be of finite type for the family `𝔉`, and let `Hⁱ(X, A; M) = 0` for
`i > n`. Then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is injective for `r > n - 1`, and it is surjective
for `r > n - 2` if `t` acts injectively on `H_G^k(F, F ∩ A; M)` for `k ≥ r`. -/
theorem circle_restriction (r : ℕ) :
    (n < r + 1 → Function.Injective (pairRestrict M F A r)) ∧
      (n < r + 2 → (∀ k, r ≤ k → Function.Injective (mulT M (restrictPart F A) k)) →
        Function.Surjective (pairRestrict M F A r)) := by
  obtain ⟨s, hs⟩ := exists_classPower_eq_zero M hK hfin
  rw [← cohomologyMap_borelInclusion_baseChern] at hs
  have h := pairLocalIso (A := A) hF htaut htaut' hs
  rw [cohomologyMap_borelInclusion_baseChern] at h
  have hc (k : ℕ) (x : R M (pair (borelPart A)) k) :
      pairRestrict M F A (k + 2) (mulT M A k x) =
        mulT M (restrictPart F A) k (pairRestrict M F A k x) := by
    have h' := rel_relCup M (borelInclusion F) (mapsTo_borelInclusion F A)
      (CircleBorel.baseChern K X) k (k + 2) (add_comm 2 k) x
    rw [cohomologyMap_borelInclusion_baseChern] at h'
    exact h'
  have h' := localIso_high_degree (f := fun k ↦ pairRestrict M F A k) hc h r
  exact ⟨fun hr ↦ h'.1 fun k hk ↦ ((CirclePeriodicity.high_degree M A hX k).1 (by omega)).1,
    fun hr hF' ↦ h'.2 (fun k hk ↦ (CirclePeriodicity.high_degree M A hX k).2 (by omega)) hF'⟩

/-- **Restriction in high degrees** with the bound for `F`: if in addition
`Hⁱ(F, F ∩ A; M) = 0` for `i > n`, then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is bijective for
`r > n - 1`. -/
theorem circle_restriction_of_vanishing
    (hF' : ∀ i, n < i → Subsingleton (R M (pair (restrictPart F A : Set F)) i)) (r : ℕ)
    (hr : n < r + 1) : Function.Bijective (pairRestrict M F A r) :=
  have h := circle_restriction A hX hK hF htaut htaut' hfin r
  ⟨h.1 hr, h.2 (by omega) fun k hk ↦
    ((CirclePeriodicity.high_degree M (restrictPart F A) hF' k).1 (by omega)).1⟩

end General

variable [T2Space X] [Nontrivial M] (htaut : IsBorelTautSubset M (singularIsotropy M X))
  (htaut' : IsBorelTautSubset M (restrictPart A (singularIsotropy M X)))
  (hfin : IsFiniteInvertibleType M (subMulActionCompl (singularIsotropy M X)))

/-- For coefficients of prime characteristic `p` the order of a subgroup is invertible on `M` if and
only if the subgroup is finite of an order prime to `p`; in the other case `Nat.card H` is divisible
by `p`. -/
theorem isInvertibleOn_iff_of_prime (M : ModuleCat.{0} K) [Nontrivial M] {p : ℕ} (hp : p.Prime)
    (hK : (p : K) = 0) (S : Subgroup Circle) : IsInvertibleOn M S ↔ ¬ p ∣ Nat.card S := by
  constructor
  · rintro h ⟨d, hd⟩
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M
    have h₀ (z : M) : Nat.card S • z = 0 := by
      rw [← Nat.cast_smul_eq_nsmul K, hd, Nat.cast_mul, hK, zero_mul, zero_smul]
    exact hxy (h.1 ((h₀ x).trans (h₀ y).symm))
  · intro h
    have h₁ : Function.Bijective fun x : M ↦ (Nat.card S : K) • x :=
      (isUnit_natCast_of_not_dvd hp hK h).smul_bijective
    simp only [Nat.cast_smul_eq_nsmul] at h₁
    exact h₁

/-- For coefficients in which the integers `k ≠ 0` are invertible the order of a subgroup is
invertible on `M ≠ 0` if and only if the subgroup is finite. -/
theorem isInvertibleOn_iff_of_rational (M : ModuleCat.{0} K) [Nontrivial M]
    (hK : ∀ k : ℕ, k ≠ 0 → IsUnit (k : K)) (S : Subgroup Circle) :
    IsInvertibleOn M S ↔ Finite S := by
  constructor
  · intro h
    by_contra h'
    have := not_finite_iff_infinite.1 h'
    exact not_subsingleton M ((isInvertibleOn_iff_of_infinite M S).1 h)
  · intro h
    have h₁ : Function.Bijective fun x : M ↦ (Nat.card S : K) • x :=
      (hK _ Nat.card_pos.ne').smul_bijective
    simp only [Nat.cast_smul_eq_nsmul] at h₁
    exact h₁

omit [Nontrivial M] in
/-- The isotropy groups of a Hausdorff circle space are closed. -/
theorem isClosed_stabilizer_circle (x : X) : IsClosed (stabilizer Circle x : Set Circle) :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

/-- A closed subgroup of the circle whose order is divisible by `p`, or which is infinite, contains
the `p`-th roots of unity. -/
theorem mem_of_dvd_card {S : Subgroup Circle} (hS : IsClosed (S : Set Circle)) {p : ℕ}
    (h : p ∣ Nat.card S) {c : Circle} (hc : c ^ p = 1) : c ∈ S := by
  by_cases htop : S = ⊤
  · rw [htop]
    exact Subgroup.mem_top c
  · have := CircleBorel.finite_of_isClosed_circle hS htop
    obtain ⟨d, hd⟩ := h
    exact mem_iff_pow_card.2 (by rw [hd, pow_mul, hc, one_pow])

section Prime

variable {p : ℕ} (hp : p.Prime) (hK : (p : K) = 0)

include hX hp hK htaut htaut' hfin

/-- **Restriction in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.9)), for
`G = S¹`, a pair `(X, A)` and coefficients in a module `M ≠ 0` over a ring with `p = 0`, `p` prime.
Let `F` be the set of the points whose isotropy group is infinite or has an order divisible by `p`,
let `F` be taut in `X` and `F ∩ A` in `A`, let `X ∖ F` be of finite type for the family `𝔉`, and let
`Hⁱ(X, A; M) = 0` for `i > n`. Then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for
`r > n - 1` and an epimorphism for `r > n - 2`. -/
theorem circle_restriction_prime (r : ℕ) :
    (n < r + 1 → Function.Bijective (pairRestrict M (singularIsotropy M X) A r)) ∧
      (n < r + 2 → Function.Surjective (pairRestrict M (singularIsotropy M X) A r)) := by
  have hu (S : Subgroup Circle) (hS : IsInvertibleOn M S) : IsUnit (Nat.card S : K) :=
    isUnit_natCast_of_not_dvd hp hK ((isInvertibleOn_iff_of_prime M hp hK S).1 hS)
  have ht (k : ℕ) : Function.Injective (mulT M (restrictPart (singularIsotropy M X) A) k) := by
    refine injective_mulT_of_roots hp.ne_zero (fun c hc w ↦ Subtype.ext ?_) M _ hK k
    have hw : ¬ IsInvertibleOn M (stabilizer Circle (w : X)) := w.2
    rw [isInvertibleOn_iff_of_prime M hp hK, not_not] at hw
    exact mem_of_dvd_card (isClosed_stabilizer_circle (w : X)) hw hc
  have h := circle_restriction A hX hu (isClosed_singularIsotropy M) htaut htaut' hfin r
  exact ⟨fun hr ↦ ⟨h.1 hr, h.2 (by omega) fun k _ ↦ ht k⟩, fun hr ↦ h.2 hr fun k _ ↦ ht k⟩

end Prime

/-- If the circle acts trivially on `W`, then the multiplication by `t` is injective. -/
theorem injective_mulT_of_trivial {W : Type} [TopologicalSpace W] [a : MulAction Circle W]
    (h : ∀ (c : Circle) (w : W), c • w = w) (M : ModuleCat.{0} K) (B : SubMulAction Circle W)
    (k : ℕ) : Function.Injective (mulT M B k) := by
  obtain rfl : a = (inferInstanceAs (MulAction Circle (TrivialCircle W)) : MulAction Circle W) :=
    MulAction.ext (funext fun c ↦ funext fun w ↦ h c w)
  exact injective_mulT_trivial M B k

/-- For coefficients in which the integers `k ≠ 0` are invertible the set `F` is the fixed point
set. -/
theorem coe_singularIsotropy_of_rational (hK : ∀ k : ℕ, k ≠ 0 → IsUnit (k : K)) :
    (singularIsotropy M X : Set X) = fixedPoints Circle X := by
  ext x
  refine (not_congr (isInvertibleOn_iff_of_rational M hK (stabilizer Circle x))).trans
    ⟨fun h ↦ ?_, fun h hf ↦ ?_⟩
  · have h1 : stabilizer Circle x = ⊤ := by
      by_contra hne
      exact h (CircleBorel.finite_of_isClosed_circle (isClosed_stabilizer_circle x) hne)
    exact fun c ↦ (h1 ▸ Subgroup.mem_top c : c ∈ stabilizer Circle x)
  · have h1 : stabilizer Circle x = ⊤ := eq_top_iff.2 fun c _ ↦ h c
    have h2 : Finite (⊤ : Subgroup Circle) := h1 ▸ hf
    have : Finite Circle := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
    exact infinite_circle.not_finite this

include hX htaut htaut' hfin

/-- **Restriction in high degrees** (T. tom Dieck, *Transformation Groups*, III.(4.9)), for
`G = S¹`, a pair `(X, A)` and coefficients in a module `M ≠ 0` over a ring `K` in which the integers
`k ≠ 0` are invertible, for example a field of characteristic zero. The set `F` is the fixed point
set. Let `F` be taut in `X` and `F ∩ A` in `A`, let `X ∖ F` be of finite type, and let
`Hⁱ(X, A; M) = 0` for `i > n`. Then `Hʳ_G(X, A; M) → Hʳ_G(F, F ∩ A; M)` is an isomorphism for
`r > n - 1` and an epimorphism for `r > n - 2`. -/
theorem circle_restriction_rational (hK : ∀ k : ℕ, k ≠ 0 → IsUnit (k : K)) (r : ℕ) :
    (n < r + 1 → Function.Bijective (pairRestrict M (singularIsotropy M X) A r)) ∧
      (n < r + 2 → Function.Surjective (pairRestrict M (singularIsotropy M X) A r)) := by
  have hu (S : Subgroup Circle) (hS : IsInvertibleOn M S) : IsUnit (Nat.card S : K) := by
    have := (isInvertibleOn_iff_of_rational M hK S).1 hS
    exact hK _ Nat.card_pos.ne'
  have ht (k : ℕ) : Function.Injective (mulT M (restrictPart (singularIsotropy M X) A) k) := by
    refine injective_mulT_of_trivial (fun c w ↦ Subtype.ext ?_) M _ k
    have hw : (w : X) ∈ fixedPoints Circle X := by
      rw [← coe_singularIsotropy_of_rational (M := M) hK]
      exact w.2
    exact hw c
  have h := circle_restriction A hX hu (isClosed_singularIsotropy M) htaut htaut' hfin r
  exact ⟨fun hr ↦ ⟨h.1 hr, h.2 (by omega) fun k _ ↦ ht k⟩, fun hr ↦ h.2 hr fun k _ ↦ ht k⟩

end Restriction

end TopComb.CirclePairRestriction
