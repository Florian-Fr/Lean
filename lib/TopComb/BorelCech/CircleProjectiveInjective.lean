module

public import TopComb.BorelCech.CircleProjectiveComponents

/-!
# Circle actions on cohomology projective spaces: the restriction to the fixed set

Let the circle act with finitely many orbit types on the finitistic paracompact Hausdorff space
`X ∼_ℤ Pʰ(2k)`, `k ≥ 1`, let `F` be the fixed set, `a` a generator of `Ȟ²ᵏ(X; ℤ)` and
`α ∈ Ȟ²ᵏ_{S¹}(X; ℤ)` a class restricting to `a`.

* `BorelCech.fixedRingRestriction`: the restriction
  `j^* : Ȟ^*_{S¹}(X; R) → Ȟ^*_{S¹}(F; R)`, a homomorphism of rings.
* `BorelCech.eq_zero_of_fixedRingRestriction_eq_zero`: if `∑ Pⱼ(t) αʲ` restricts to zero on the
  fixed set, all polynomials `Pⱼ ∈ ℤ[t]`, `j ≤ h`, are zero.
* `BorelCech.injective_fixedRingRestriction`: `j^*` is a monomorphism (Bredon, *Introduction to
  Compact Transformation Groups*, Proposition VII.5.4, p. 396).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.CechBorel TopComb.JoinStages
  DirectSum

namespace TopComb.BorelCech

universe v

section Restriction

variable (R : Type v) [CommRing R] (X : Type) [TopologicalSpace X] [MulAction Circle X]

/-- **The restriction of the equivariant cohomology ring to the fixed set** of the circle. -/
def fixedRingRestriction :
    EquivariantRing R Circle X →ₐ[R] EquivariantRing R Circle (fixedSub Circle X) :=
  equivariantRingMap R (ContinuousMonoidHom.id Circle) ⟨Subtype.val, continuous_subtype_val⟩
    fun _ _ => rfl

end Restriction

/- The cohomology groups with integral coefficients carry the `ℤ`-module structure of
`ModuleCat ℤ`. -/
attribute [-instance] AddCommGroup.toIntModule ZSMul.toSMul Ring.toIntAlgebra

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X]

/-- The restriction of `t` to the subgroup `C_p`, as a class of `X`. -/
theorem circleToBorel_circleElement_space {p : ℕ} [Fact p.Prime]
    {W : ClassifyingGenerators.{0} p (Cech.circleRoots p)} {u : ZMod p}
    (hu : circleToBorel p PUnit (circleElement ℤ PUnit) = u • W.pull PUnit 2) :
    circleToBorel p X (circleElement ℤ X) = u • W.pull X 2 := by
  have h := circleToBorel_equivariantRingMap p (.const X PUnit.unit.{1}) (fun _ _ => rfl)
    (circleElement ℤ PUnit)
  rw [hu, map_smul, borelRingMap_pull] at h
  exact (congrArg _ (equivariantRingMap_circleElement ℤ _ _).symm).trans h

/-- The components of the image under the homomorphism of rings of an equivariant map. -/
theorem borelRingMap_apply {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f : X → Y}
    (hf : Continuous f) (hfe : ∀ (c : G) x, f (c • x) = c • f x) (z : BorelRing p G Y) (n : ℕ) :
    borelRingMap hf hfe z n = borelGroupMap (p := p) hf hfe n (z n) := by
  classical
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | of m a =>
    rw [borelRingMap_of]
    by_cases h : n = m
    · subst h
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h, map_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hx, hy]

/-- An equivariant class whose restriction to the fixed set is zero has no components of large
degree. -/
theorem eq_zero_of_fixedRingMap_eq_zero {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {X : Type}
    [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : Nat.card G = p) (hX : Cech.Finitistic X) {m : ℕ}
    (hm : ∀ i > m, Subsingleton (Cech.CohomologyGroup (ZMod p) X i)) {N : ℕ} (hN : m < N)
    (z : BorelRing p G X) (hz : fixedRingMap p G X z = 0) : z N = 0 := by
  refine (bijective_borelGroupMap_fixed hG hX hm hN).1 ?_
  rw [map_zero]
  exact (borelRingMap_apply continuous_subtype_val (fun _ _ => rfl) z N).symm.trans
    (by rw [show borelRingMap (p := p) _ _ z = 0 from hz, DirectSum.zero_apply])

/-- Classes that restrict to zero on the fixed set of the circle restrict to zero on the fixed set
of `C_p`, if the two sets agree. -/
theorem fixedRingMap_circleToBorel_eq_zero {p : ℕ} [Fact p.Prime]
    (hF : fixedPoints (Cech.circleRoots p) X = fixedPoints Circle X)
    {z : EquivariantRing ℤ Circle X}
    (hz : fixedRingRestriction ℤ X z = 0) :
    fixedRingMap p (Cech.circleRoots p) X (circleToBorel p X z) = 0 := by
  have hFc : ParacompactSpace (fixedSub Circle X) :=
    (TauCeti.isClosed_fixedPoints_of_continuousConstSMul :
      IsClosed (fixedPoints Circle X)).isClosedEmbedding_subtypeVal.paracompactSpace
  let ι : C(fixedSub (Cech.circleRoots p) X, fixedSub Circle X) :=
    ⟨fun x => ⟨x, (hF.le x.2 : (x : X) ∈ fixedPoints Circle X)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hι : ∀ (g : Cech.circleRoots p) x, ι (g • x) = g • ι x := fun g x => Subtype.ext rfl
  have h₂ := circleToBorel_equivariantRingMap p (X := fixedSub Circle X) (Y := X)
    ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) z
  have h₃ : circleToBorel p (fixedSub Circle X) (fixedRingRestriction ℤ X z) = 0 := by
    rw [hz, map_zero]
  have h₄ := congrArg (borelRingMap (p := p) (G := Cech.circleRoots p) ι.continuous hι)
    (h₂.symm.trans h₃)
  have h₅ := borelRingMap_borelRingMap (p := p) (f := ι)
    (g := (Subtype.val : fixedSub Circle X → X))
    (l := (Subtype.val : fixedSub (Cech.circleRoots p) X → X)) ι.continuous hι
    continuous_subtype_val (fun (_ : Cech.circleRoots p) _ => rfl) continuous_subtype_val
    (fun _ _ => rfl) (fun _ => rfl) (circleToBorel p X z)
  exact h₅.symm.trans (h₄.trans (map_zero _))

/-- The component of degree `2e + 2m` of `w_{2m} P(t) βʲ` in the equivariant cohomology of the
subgroup `C_p`. -/
theorem degreePart_pull_mul_aeval {p : ℕ} [Fact p.Prime]
    {W : ClassifyingGenerators.{0} p (Cech.circleRoots p)} {u : ZMod p}
    (hu : circleToBorel p PUnit (circleElement ℤ PUnit) = u • W.pull PUnit 2) {k : ℕ}
    (β : BorelGroup p (Cech.circleRoots p) X (2 * k)) (e m j : ℕ) (P : Polynomial ℤ) :
    degreePart (ZMod p) (BorelGroup p (Cech.circleRoots p) X) (2 * e + 2 * m)
      (W.pull X (2 * m) * (circleToBorel p X (Polynomial.aeval (circleElement ℤ X) P) *
        of (BorelGroup p (Cech.circleRoots p) X) (2 * k) β ^ j)) =
      (if j * k ≤ e then ((P.coeff (e - j * k) : ℤ) : ZMod p) * u ^ (e - j * k) else 0) •
        (W.pull X (2 * e + 2 * m - j * (2 * k)) *
          of (BorelGroup p (Cech.circleRoots p) X) (2 * k) β ^ j) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add, map_add, add_mul, mul_add, map_add, hP, hQ, ← add_smul]
    split_ifs
    · rw [Polynomial.coeff_add, Int.cast_add, add_mul]
    · rw [add_zero]
  | monomial i c =>
    have h₁ : ∀ i, (u • W.pull X 2) ^ i = u ^ i • W.pull X (2 * i) := by
      intro i
      induction i with
      | zero => rw [pow_zero, pow_zero, one_smul, mul_zero, CechBorel.pull_zero W]
      | succ i ih =>
        rw [pow_succ, ih, smul_mul_smul_comm,
          CechBorel.pull_mul W (Or.inr (Or.inr even_two)), pow_succ,
          Nat.mul_succ]
    have h₂ : W.pull X (2 * m) * (circleToBorel p X (Polynomial.aeval (circleElement ℤ X)
        (Polynomial.monomial i c)) * of (BorelGroup p (Cech.circleRoots p) X) (2 * k) β ^ j) =
        ((c : ZMod p) * u ^ i) • (W.pull X (2 * m + 2 * i) *
          of (BorelGroup p (Cech.circleRoots p) X) (2 * k) β ^ j) := by
      rw [Polynomial.aeval_monomial, map_mul, map_pow, circleToBorel_circleElement_space hu, h₁,
        eq_intCast, map_intCast,
        ← map_intCast (algebraMap (ZMod p) (BorelRing p (Cech.circleRoots p) X)),
        ← Algebra.smul_def, smul_smul, smul_mul_assoc, mul_smul_comm, ← mul_assoc,
        CechBorel.pull_mul W (Or.inr (Or.inl (even_two_mul m)))]
    rw [h₂, map_smul]
    obtain ⟨v, hv⟩ := exists_of_eq_pull_mul_pow W β (rfl : 2 * m + 2 * i + j * (2 * k) = _)
    rw [← hv, degreePart_apply]
    by_cases h : i + j * k = e
    · have h₃ : 2 * e + 2 * m = 2 * m + 2 * i + j * (2 * k) := by rw [← h]; ring
      have h₄ : e - j * k = i := by omega
      have h₅ : 2 * e + 2 * m - j * (2 * k) = 2 * m + 2 * i := by omega
      rw [ite_eq_left (by omega), h₄, Polynomial.coeff_monomial_same, h₅, ← hv, h₃,
        DirectSum.of_eq_same]
    · have h₃ : 2 * e + 2 * m ≠ 2 * m + 2 * i + j * (2 * k) := by
        have : j * (2 * k) = 2 * (j * k) := by ring
        omega
      rw [DirectSum.of_eq_of_ne _ _ _ h₃, map_zero, smul_zero]
      split_ifs with h₄
      · rw [Polynomial.coeff_monomial_of_ne _ (by omega), Int.cast_zero, zero_mul, zero_smul]
      · rw [zero_smul]

/-- **Independence over the fixed set**: let `1, a, …, aʰ` be a basis of `Ȟ^*(X; ℤ)`,
`deg a = 2k`, and let `α` be an equivariant class restricting to `a`. If `∑ Pⱼ(t) αʲ` restricts to
zero on the fixed set of the circle, then all `Pⱼ` are zero. The hypothesis `hF` holds if there are
finitely many orbit types. -/
theorem eq_zero_of_fixedRingRestriction_eq_zero (hX : Cech.Finitistic X)
    (hF : ∃ N, ∀ m, N < m → fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X) {h k : ℕ}
    {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a) (P : Fin (h + 1) → Polynomial ℤ)
    (hP : fixedRingRestriction ℤ X (∑ j, Polynomial.aeval (circleElement ℤ X) (P j) *
      of (Cech.CohomologyGroup ℤ _) (2 * k) α ^ (j : ℕ)) = 0) : P = 0 := by
  by_contra hP0
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hP0
  obtain ⟨i₀, hi₀⟩ : ∃ i, (P j₀).coeff i ≠ 0 := by
    by_contra h
    exact hj₀ (Polynomial.leadingCoeff_eq_zero.1 (not_not.1 fun h' => h ⟨_, h'⟩))
  -- a large prime
  obtain ⟨N, hN⟩ := hF
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (N + ((P j₀).coeff i₀).natAbs + 1)
  have : Fact p.Prime := ⟨hpr⟩
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} p (card_circleRoots p)
  obtain ⟨u, hu0, hu⟩ := circleToBorel_circleElement p W
  obtain ⟨β, hβ⟩ := exists_circleToBorel_of p α
  have hβa : (toCech (G := Cech.circleRoots p) (∅ : Set X) (Fp.{0} p) (2 * k)).hom β =
      reduceHom p ∅ (2 * k) a := by
    refine DirectSum.of_injective (β := Cech.CohomologyGroup (ZMod p) X) (2 * k) ?_
    rw [← fibreRingMap_of, ← hβ, fibreRingMap_circleToBorel, hα, reduceRingHom_of]
  have hap := bijective_powers_reduce p ha
  let z := ∑ j, Polynomial.aeval (circleElement ℤ X) (P j) *
      of (Cech.CohomologyGroup ℤ _) (2 * k) α ^ (j : ℕ)
  have h₁ : fixedRingMap p (Cech.circleRoots p) X (circleToBorel p X z) = 0 :=
    fixedRingMap_circleToBorel_eq_zero (hN p (by omega)) hP
  -- the component of degree `2e + 2m`
  let e := i₀ + j₀ * k
  let m := h * k + 1
  have hm : ∀ i > h * (2 * k), Subsingleton (Cech.CohomologyGroup (ZMod p) X i) := fun i hi =>
    subsingleton_of_bijective_powers hap fun j hj hij => by
      have := Nat.mul_le_mul_right (2 * k) hj
      omega
  have hmk : h * (2 * k) = 2 * (h * k) := by ring
  have h₅ : degreePart (ZMod p) (BorelGroup p (Cech.circleRoots p) X) (2 * e + 2 * m)
      (W.pull X (2 * m) * circleToBorel p X z) = 0 := by
    rw [degreePart_apply, eq_zero_of_fixedRingMap_eq_zero (card_circleRoots p) hX hm
      (N := 2 * e + 2 * m) (by omega) _ (by rw [map_mul, h₁, mul_zero]), map_zero]
  have hz : circleToBorel p X z = ∑ j, circleToBorel p X (Polynomial.aeval (circleElement ℤ X)
      (P j)) * of (BorelGroup p (Cech.circleRoots p) X) (2 * k) β ^ (j : ℕ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, hβ]
  rw [hz, Finset.mul_sum, map_sum, Finset.sum_congr rfl fun (j : Fin (h + 1)) _ =>
    degreePart_pull_mul_aeval hu β e m j (P j)] at h₅
  obtain ⟨Φ, hΦ⟩ := exists_basis_powers W (card_circleRoots p) hap hβa
    (N := 2 * e + 2 * m) (by omega)
  rw [← hΦ fun j => if (j : ℕ) * k ≤ e then
    (((P j).coeff (e - j * k) : ℤ) : ZMod p) * u ^ (e - j * k) else 0] at h₅
  have h₆ := congrFun ((map_eq_zero_iff Φ Φ.injective).1
    (DirectSum.of_injective _ (h₅.trans (map_zero _).symm))) j₀
  have h₇ : e - j₀ * k = i₀ := Nat.add_sub_cancel _ _
  simp only [Pi.zero_apply] at h₆
  rw [ite_eq_left (Nat.le_add_left _ _), h₇] at h₆
  have h₈ := (mul_eq_zero.1 h₆).resolve_right (pow_ne_zero _ hu0)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h₈
  exact hi₀ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h₈ (by rw [Int.natAbs_natCast]; omega))

omit [ParacompactSpace X] in
/-- For a circle action with finitely many orbit types the fixed set of the circle is the fixed set
of the subgroups of large finite order. -/
theorem exists_fixedPoints_circleRoots_eq
    (hfin : (range fun x : X => stabilizer Circle x).Finite) :
    ∃ N, ∀ m, N < m → fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X := by
  obtain ⟨N, hN, hH⟩ := Cech.exists_stabilizer_le_circleRoots hfin
  exact ⟨N, fun m hm => fixedPoints_circleRoots hN hH hm⟩

/-- **The restriction to the fixed set is a monomorphism** (Bredon, *Introduction to Compact
Transformation Groups*, Proposition VII.5.4, p. 396). Let the circle act with finitely many orbit
types on the finitistic paracompact Hausdorff space `X`, let `1, a, …, aʰ` be a basis of
`Ȟ^*(X; ℤ)`, `deg a = 2k`, and let `a` be the restriction of an equivariant class. Then
`j^* : Ȟ^*_{S¹}(X; ℤ) → Ȟ^*_{S¹}(F; ℤ)` is injective. -/
theorem injective_fixedRingRestriction (hX : Cech.Finitistic X)
    (hF : ∃ N, ∀ m, N < m → fixedPoints (Cech.circleRoots m) X = fixedPoints Circle X) {h k : ℕ}
    {a : Cech.CohomologyGroup ℤ X (2 * k)}
    (ha : Function.Bijective fun c : Fin (h + 1) → ℤ =>
      ∑ j, c j • of (Cech.CohomologyGroup ℤ X) (2 * k) a ^ (j : ℕ))
    {α : Cech.CohomologyGroup ℤ (AssocSpace Circle (MilnorJoin Circle) X) (2 * k)}
    (hα : fibreRestriction ℤ Circle X (of (Cech.CohomologyGroup ℤ _) (2 * k) α) =
      of (Cech.CohomologyGroup ℤ X) (2 * k) a) :
    Function.Injective (fixedRingRestriction ℤ X) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨P, rfl⟩ := exists_sum_aeval_mul_pow (h := h) α (by rw [hα]; exact ha.2) z
  rw [eq_zero_of_fixedRingRestriction_eq_zero hX hF ha hα P hz]
  simp

end TopComb.BorelCech
