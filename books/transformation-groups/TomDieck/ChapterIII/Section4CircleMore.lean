module

public import TopComb.CircleFixedSpheres.FixedSpheres
public import TopComb.CircleFixedSpheres.FreeOrbits
public import TopComb.CircleSerreCollapse.CircleTower
public import TopComb.Cohomology.CircleRelativeInvariants

/-!
# Chapter III, Section 4. Circle actions on cohomology spheres and on pairs

T. tom Dieck, *Transformation Groups*, III.4, pp. 198–204, for the group `G = S¹` and singular
cohomology, from (4.16) on with coefficients in a field `K` of characteristic zero (`K = ℚ` in the
book).

**(4.23)–(4.29)** (pp. 202–204) for `S¹`-complexes of finite dimension with finitely many isotropy
groups. Only `X` (and `Y`) is assumed to be a cohomology sphere; that the fixed point set is empty
or a cohomology sphere is part of the statements. The number of cells is arbitrary. In the displays
the dimension `r` of the fixed sphere enters through a nonzero class `u` of `H̃ʳ(X^G; K)`, which is
also the orientation of `X^G`. The displays under hypotheses on `X^G` are in
`TomDieck.ChapterIII.Section4CircleSpheres`.

* `theorem_III_4_23_circle_complex`: the fixed point set;
* `proposition_III_4_24_circle_complex`, `display_III_4_25_circle_complex` (with (4.26)),
  `display_III_4_28_circle_complex` (with (4.27)), `display_III_4_29_circle_complex`;
* `lemma_III_4_26_circle_complex_free`, `display_III_4_28_circle_complex_free`,
  `display_III_4_29_circle_complex_free`: the case `r = -1`.

**(4.16)** (pp. 200–202) for a pair `(X, A)`: the inequality (i) and the equivalence of (ii)–(v). In
(v) the spectral sequence is the Leray–Serre spectral sequence `TopComb.circleTower A K` of
`(X_G, A_G) → BG` for the filtration of `BG = P(ℂ^∞)` by the skeleta `P(ℂᵈ)`. In (iv) the dimension
of `Hʳ_G(X, A)` for `r > n` is compared with the sum of the dimensions of the groups `Hᵏ(X, A)`,
`k ≡ r` mod 2, as in the displays (4.18) and (4.19) for `p = 0`. An equivalent form is that the
dimensions of `Hʳ_G(X, A)` and `Hʳ⁺¹_G(X, A)` add up to the dimension of `H*(X, A)`.

* `proposition_III_4_16_circle_pair`: under the hypotheses of the localization theorem;
* `proposition_III_4_16_circle_pair_taut`, `proposition_III_4_16_circle_pair_complex`: sufficient
  conditions;
* `proposition_III_4_16_circle_pair_iv`: the comparison of the single groups `Hʳ_G(X, A)` with all
  of `H*(X, A)`.

**(4.5)** (p. 198) for a pair `(X, A)` of `S¹`-spaces and the unit sphere `SV` of a finite
dimensional complex vector space, on which `S¹` acts by scalars. The coefficients are a module over
a commutative ring.

* `display_III_4_5_circle_pair`: `H*_G((X, A) × SV) ≅ H*((X × SV)/G, (A × SV)/G)`;
* `display_III_4_5_circle_pair_line`: for `V = ℂ` both sides are isomorphic to `H*(X, A)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set MulAction

namespace TomDieck

/-! ### Display (4.5) for pairs -/

section Free

open TopComb TopComb.CircleFree
open TopComb.PairLocalization (rel R)
open TopComb.RelativeDouble (pair orbitSet)

variable {R₀ : Type} [CommRing R₀] (M : ModuleCat.{0} R₀) {X : Type} [TopologicalSpace X]
  [MulAction Circle X]

/-- **Display (4.5)** (p. 198) for `G = S¹` and a pair `(X, A)`. Let `SV` be the unit sphere of a
finite dimensional complex vector space `V`, on which `G` acts by scalars. The diagonal action on
`X × SV` is free, and the projection `(X × SV)_G → (X × SV)/G` induces isomorphisms
`Hⁱ((X × SV)/G, (A × SV)/G; M) ≅ Hⁱ_G(X × SV, A × SV; M)`. -/
theorem display_III_4_5_circle_pair [ContinuousConstSMul Circle X] (A : SubMulAction Circle X)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (i : ℕ) :
    (∀ (g : Circle) (y : X × Metric.sphere (0 : V) 1), g • y = y → g = 1) ∧
      Function.Bijective (rel M (orbitProj (prodSphere V A)) i) :=
  ⟨fun _ _ h ↦ eq_one_of_smul_prod_eq V h, bijective_sphereOrbitProj M V A i⟩

/-- **Display (4.5)** (p. 198) for `G = S¹`, a pair and the standard representation `V = ℂ` used in
(4.4): the homeomorphism `(X × SV)/G ≅ X`, `[x, z] ↦ z⁻¹ x`, and the projection of the Borel
construction induce isomorphisms `Hⁱ(X, A; M) ≅ Hⁱ_G(X × SV, A × SV; M)`. -/
theorem display_III_4_5_circle_pair_line [ContinuousSMul Circle X] (A : SubMulAction Circle X)
    (i : ℕ) :
    (∀ x z, unitOrbits X (Quotient.mk _ (x, z)) = (toCircle z)⁻¹ • x) ∧
      Function.Bijective (rel M (unitOrbitsPair A).hom i) ∧
      Function.Bijective (rel M (orbitProj (prodSphere ℂ A) ≫ (unitOrbitsPair A).hom) i) := by
  have h := (bijective_sphereOrbitProj M ℂ A i).comp (bijective_unitOrbitsPair M A i)
  refine ⟨fun _ _ ↦ rfl, bijective_unitOrbitsPair M A i, ?_⟩
  have he : (rel M (orbitProj (prodSphere ℂ A) ≫ (unitOrbitsPair A).hom) i : _ → _) =
      rel M (orbitProj (prodSphere ℂ A)) i ∘ rel M (unitOrbitsPair A).hom i :=
    funext fun x ↦ (RelativeDouble.rel_rel _ _ i x).symm
  rw [he]
  exact h

end Free

/-! ### Cohomology spheres -/

section Spheres

open TopComb TopComb.CircleBorel TopComb.CircleEuler TopComb.CircleNumeration

variable {K : Type} [Field K] [CharZero K] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Circle X] [MulAction Circle Y] [ContinuousSMul Circle X] [ContinuousSMul Circle Y]
  (L : GCWComplex Circle (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
  (hL : (range (stabilizer Circle : X → Subgroup Circle)).Finite)
  (M : GCWComplex Circle (univ : Set Y)) {e : ℕ} (he : M.skeletonLT e = univ)
  (hM : (range (stabilizer Circle : Y → Subgroup Circle)).Finite)
  {n r : ℕ} (hX : IsSphere K X n) (hY : IsSphere K Y n)

include L hd hL hX

/-- **Theorem (4.23)** (p. 202) for `G = S¹` and an `S¹`-complex `X` of finite dimension with
finitely many isotropy groups: if `X` is a `K`-cohomology sphere of dimension `n`, then `X^G` is
empty or a `K`-cohomology sphere of a dimension `r ≤ n`, and `n - r` is even, where `r = -1` if
`X^G` is empty. -/
theorem theorem_III_4_23_circle_complex :
    (fixedPoints Circle X = ∅ ∧ Odd n) ∨
      ∃ r ≤ n, IsSphere K (fixedSetSubMulAction Circle X) r ∧ Even (n - r) :=
  (isEmpty_or_sphereAction_of_complex K L hd hL hX).imp
    (fun hF ↦ ⟨hF, hX.odd (exists_baseClass_pow_eq_zero_of_complex L K hd hL hF)⟩)
    fun ⟨r, hr, h, h'⟩ ↦ ⟨r, hr, h.fixed, h'⟩

/-- **Proposition (4.24)** (p. 203) for `G = S¹`: if `H̃ⁿ(X^G)` is not zero, the inclusion
`X^G ⊆ X` induces isomorphisms of the cohomology groups in all degrees. -/
theorem proposition_III_4_24_circle_complex {u : Reduced K (fixedSetSubMulAction Circle X) n}
    (hu : u ≠ 0) (i : ℕ) :
    Function.Bijective (ordinaryPull (K := K) (fixedInclusion X) i) :=
  (sphereAction_of_complex_of_ne_zero K L hd hL hX hu).bijective_restriction i

/-- **Display (4.25) and Lemma (4.26)** (p. 203) for `G = S¹`: the Thom class of `X` restricts to
the product of the Euler class `e(X, X^G) ∈ H^{n-r}(BG)` with the Thom class of `X^G`, the Euler
class is not zero, and `n - r` is even. -/
theorem display_III_4_25_circle_complex {x : Reduced K X n} (hx : x ≠ 0)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0) :
    ∃ h : SphereAction K X n r,
      reducedBorelPull (fixedInclusion X) n (h.sphere.thom h.nonempty x) =
        baseAction (Nat.sub_add_cancel h.le) (euler h x hu) (h.fixed.thom h.nonempty_fixed u) ∧
      euler h x hu ≠ 0 ∧ Even (n - r) :=
  have h := sphereAction_of_complex_of_ne_zero K L hd hL hX hu
  ⟨h, euler_spec h x hu, euler_ne_zero h hx hu, h.even_sub⟩

section Maps

include M he hM hY

/-- **Displays (4.27) and (4.28)** (p. 203) for `G = S¹`: the degrees `d(f)` and `d(f^G)` of a
`G`-map `f : X → Y` are defined by `f^* y = d(f) x` and `(f^G)^* v = d(f^G) u`, and
`d(f^G) e(Y, Y^G) = d(f) e(X, X^G)`. -/
theorem display_III_4_28_circle_complex {x : Reduced K X n} (hx : x ≠ 0) (y : Reduced K Y n)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0)
    {v : Reduced K (fixedSetSubMulAction Circle Y) r} (hv : v ≠ 0) (f : EquivariantMap Circle X Y) :
    ∃ (h : SphereAction K X n r) (h' : SphereAction K Y n r),
      reducedPull f n y = h.sphere.degree hx y f • x ∧
      reducedPull (fixedEquivariant f) r v = h.fixed.degree hu v (fixedEquivariant f) • u ∧
      h.fixed.degree hu v (fixedEquivariant f) • euler h' y hv =
        h.sphere.degree hx y f • euler h x hu :=
  have h := sphereAction_of_complex_of_ne_zero K L hd hL hX hu
  have h' := sphereAction_of_complex_of_ne_zero K M he hM hY hv
  ⟨h, h', h.sphere.degree_spec hx y f, h.fixed.degree_spec hu v (fixedEquivariant f),
    degree_formula h h' hx hu hv f⟩

/-- **Display (4.29)** (p. 204) for `G = S¹`: `d(f^G) ≠ 0` if and only if `d(f) ≠ 0`. In terms of
the induced maps: `(f^G)^*` is not zero on `H̃ʳ(Y^G)` if and only if `f^*` is not zero on
`H̃ⁿ(Y)`. -/
theorem display_III_4_29_circle_complex {y : Reduced K Y n} (hy : y ≠ 0)
    {u : Reduced K (fixedSetSubMulAction Circle X) r} (hu : u ≠ 0)
    {v : Reduced K (fixedSetSubMulAction Circle Y) r} (hv : v ≠ 0) (f : EquivariantMap Circle X Y) :
    reducedPull (fixedEquivariant f) r v ≠ 0 ↔ reducedPull f n y ≠ 0 := by
  have h := sphereAction_of_complex_of_ne_zero K L hd hL hX hu
  have h' := sphereAction_of_complex_of_ne_zero K M he hM hY hv
  obtain ⟨x, hx⟩ := hX.exists_ne_zero
  rw [h.sphere.degree_spec hx y f, h.fixed.degree_spec hu v (fixedEquivariant f),
    smul_ne_zero_iff, smul_ne_zero_iff, and_iff_left hu, and_iff_left hx]
  exact degree_ne_zero_iff h h' hx hu hv f hy

end Maps

/-- **Displays (4.25) and (4.26)** (p. 203) for `G = S¹` and `r = -1`: if `X` has no fixed points,
the class of `Hⁿ⁺¹(BG)` attached to the orientation `x` is not zero, its image in `Hⁿ⁺¹_G(X)` is
zero, and `n` is odd. -/
theorem lemma_III_4_26_circle_complex_free (hF : fixedPoints Circle X = ∅) {x : Reduced K X n}
    (hx : x ≠ 0) : ∃ ht : ∃ k, baseClass K X ^ k = 0,
      hX.freeEuler ht x ≠ 0 ∧ basePull K X (n + 1) (hX.freeEuler ht x) = 0 ∧ Odd n :=
  have ht := exists_baseClass_pow_eq_zero_of_complex L K hd hL hF
  ⟨ht, hX.freeEuler_ne_zero ht hx, hX.basePull_freeEuler ht x, hX.odd ht⟩

omit L hd hL in
include M he hM in
/-- **Display (4.28)** (p. 203) for `G = S¹` and `r = -1`, with `d(f^G) = 1`: if `Y` has no fixed
points, then `e(Y, ∅) = d(f) e(X, ∅)`. The complex `X` has no fixed points either. -/
theorem display_III_4_28_circle_complex_free (hF : fixedPoints Circle Y = ∅) {x : Reduced K X n}
    (hx : x ≠ 0) (y : Reduced K Y n) (f : EquivariantMap Circle X Y) :
    ∃ (ht : ∃ k, baseClass K X ^ k = 0) (ht' : ∃ k, baseClass K Y ^ k = 0),
      hY.freeEuler ht' y = hX.degree hx y f • hX.freeEuler ht x :=
  have ht' := exists_baseClass_pow_eq_zero_of_complex M K he hM hF
  have ht := ht'.imp fun _ hk ↦ baseClass_pow_eq_zero_of_map f hk
  ⟨ht, ht', hX.freeEuler_degree ht hY ht' hx y f⟩

omit L hd hL in
include M he hM hY in
/-- **Display (4.29)** (p. 204) for `G = S¹` and `r = -1`: if the `S¹`-complex `Y` has no fixed
points, every `G`-map `X → Y` of cohomology spheres of the same dimension has a nonzero degree. -/
theorem display_III_4_29_circle_complex_free (hF : fixedPoints Circle Y = ∅) {x : Reduced K X n}
    (hx : x ≠ 0) {y : Reduced K Y n} (hy : y ≠ 0) (f : EquivariantMap Circle X Y) :
    hX.degree hx y f ≠ 0 :=
  hX.degree_ne_zero hY (exists_baseClass_pow_eq_zero_of_complex M K he hM hF) hx hy f

end Spheres

/-! ### Proposition (4.16) for pairs -/

section Betti

open TopComb TopComb.CircleBorel TopComb.CirclePairs
open TopComb.CircleRelative (underlying fixed parity actionPull)
open Module (finrank)

variable {K : Type} [Field K] {X : Type} [TopologicalSpace X] [MulAction Circle X]
  [ContinuousSMul Circle X] (A : SubMulAction Circle X)
  [Module.Finite K (PairCohomology.Total K (underlying A))] {n : ℕ}
  (hn : ∀ i, n < i → Subsingleton (PairCohomology.Group K (underlying A) i))

include hn

/-- **Proposition (4.16)** (pp. 200–201) for a pair `(X, A)` and `p = 0`, `G = S¹`. Let the
restrictions of the Borel cohomology of `X` and of `A` to the fixed point sets be isomorphisms after
inverting `t`, let `H*(X, A)` be finite dimensional and `Hⁱ(X, A) = 0` for `i > n`. Then
(i) `dim H*(X^G, A^G) ≤ dim H*(X, A)`, and the following are equivalent:
(ii) equality holds in (i);
(iii) `(X, A)` is totally nonhomologous to zero in `(X_G, A_G)`;
(iv) for all `r > n` the dimension of `Hʳ_G(X, A)` is the sum of the dimensions of the groups
`Hⁱ(X, A)`, `i ≡ r` mod 2;
(iv') `dim Hʳ_G(X, A) + dim Hʳ⁺¹_G(X, A) = dim H*(X, A)` for all `r > n`;
(v) `G` acts trivially on `H*(X, A)` and the Leray–Serre spectral sequence of
`(X, A) → (X_G, A_G) → BG` degenerates. -/
theorem proposition_III_4_16_circle_pair
    (hX : IsCircleLocalIso K (fixedSetSubMulAction Circle X))
    (hA : IsCircleLocalIso K (fixedSetSubMulAction Circle A)) (e : MilnorJoin Circle) :
    (Module.Finite K (PairCohomology.Total K (underlying (fixed A))) ∧
      finrank K (PairCohomology.Total K (underlying (fixed A))) ≤
        finrank K (PairCohomology.Total K (underlying A))) ∧
    List.TFAE [
      finrank K (PairCohomology.Total K (underlying (fixed A))) =
        finrank K (PairCohomology.Total K (underlying A)),
      ∀ j, Function.Surjective (fiberPull K A e j),
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
        parity (fun i ↦ finrank K (PairCohomology.Group K (underlying A) i)) r,
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
          finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) =
        finrank K (PairCohomology.Total K (underlying A)),
      (∀ j (u : PairCohomology.Group K (underlying A) j) (g : Circle), actionPull K A j g u = u) ∧
        (circleTower A K).Degenerates] := by
  have hf (i : ℕ) : FiniteDimensional K (PairCohomology.Group K (underlying A) i) :=
    GradedDimensions.finite_component (V := PairCohomology.Group K (underlying A)) i
  refine ⟨⟨(finrank_fixed_eq hX hA hn hf le_rfl).1, finrank_fixed_le hX hA hn hf⟩, ?_⟩
  have ht := tfae_surjective_fiberPull hf hn e
  tfae_have 1 ↔ 2 := finrank_fixed_eq_iff hX hA hn hf e
  tfae_have 2 ↔ 3 := ht.out 1 3
  tfae_have 2 ↔ 4 := ht.out 1 2
  tfae_have 2 ↔ 5 := (surjective_fiberPull_iff_degenerates e).trans
    ⟨fun h ↦ ⟨fun j u g ↦ LinearMap.congr_fun (CircleRelative.actionPull_eq_id K A j g) u, h⟩,
      fun h ↦ h.2⟩
  tfae_finish

/-- **Proposition (4.16) (iv)** (p. 201) for `p = 0`: the single groups `Hʳ_G(X, A)`, `r > n`, all
have the dimension of `H*(X, A)` if and only if `H*(X, A) = 0`. -/
theorem proposition_III_4_16_circle_pair_iv :
    (∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
      finrank K (PairCohomology.Total K (underlying A))) ↔
        ∀ i, Subsingleton (PairCohomology.Group K (underlying A) i) :=
  forall_finrank_borel_eq_total_iff (fun i ↦
    GradedDimensions.finite_component (V := PairCohomology.Group K (underlying A)) i) hn

/-- **Proposition (4.16)** (pp. 200–201) for a pair and `G = S¹`: the localization theorem holds for
`X` and `A` if `X` is a Hausdorff space, `X^G` and `A^G` are taut in `X` and `A`, `X ∖ X^G` has
finite subgroup type and `K` has characteristic zero. -/
theorem proposition_III_4_16_circle_pair_taut [CharZero K] [T2Space X]
    (hX : IsCircleTaut K (fixedSetSubMulAction Circle X))
    (hA : IsCircleTaut K (fixedSetSubMulAction Circle A))
    (hfin : IsFiniteSubgroupType (subMulActionCompl (fixedSetSubMulAction Circle X)))
    (e : MilnorJoin Circle) :
    (Module.Finite K (PairCohomology.Total K (underlying (fixed A))) ∧
      finrank K (PairCohomology.Total K (underlying (fixed A))) ≤
        finrank K (PairCohomology.Total K (underlying A))) ∧
    List.TFAE [
      finrank K (PairCohomology.Total K (underlying (fixed A))) =
        finrank K (PairCohomology.Total K (underlying A)),
      ∀ j, Function.Surjective (fiberPull K A e j),
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
        parity (fun i ↦ finrank K (PairCohomology.Group K (underlying A) i)) r,
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
          finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) =
        finrank K (PairCohomology.Total K (underlying A)),
      (∀ j (u : PairCohomology.Group K (underlying A) j) (g : Circle), actionPull K A j g u = u) ∧
        (circleTower A K).Degenerates] :=
  have h := isCircleLocalIso_pair hX hA hfin
  proposition_III_4_16_circle_pair A hn h.1 h.2 e

/-- **Proposition (4.16)** (pp. 200–201) for `G = S¹` and `S¹`-complexes `X` and `A` of finite
dimension, where `X` has finitely many isotropy groups, with an arbitrary number of cells; the
coefficients are a field of characteristic zero. -/
theorem proposition_III_4_16_circle_pair_complex [CharZero K]
    (L : GCWComplex Circle (univ : Set X)) {d : ℕ} (hd : L.skeletonLT d = univ)
    (M : GCWComplex Circle (univ : Set A)) {d' : ℕ} (hd' : M.skeletonLT d' = univ)
    (hfin : (range (stabilizer Circle : X → Subgroup Circle)).Finite) (e : MilnorJoin Circle) :
    (Module.Finite K (PairCohomology.Total K (underlying (fixed A))) ∧
      finrank K (PairCohomology.Total K (underlying (fixed A))) ≤
        finrank K (PairCohomology.Total K (underlying A))) ∧
    List.TFAE [
      finrank K (PairCohomology.Total K (underlying (fixed A))) =
        finrank K (PairCohomology.Total K (underlying A)),
      ∀ j, Function.Surjective (fiberPull K A e j),
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) =
        parity (fun i ↦ finrank K (PairCohomology.Group K (underlying A) i)) r,
      ∀ r, n < r → finrank K (PairCohomology.Group K (CircleRelative.borel A) r) +
          finrank K (PairCohomology.Group K (CircleRelative.borel A) (r + 1)) =
        finrank K (PairCohomology.Total K (underlying A)),
      (∀ j (u : PairCohomology.Group K (underlying A) j) (g : Circle), actionPull K A j g u = u) ∧
        (circleTower A K).Degenerates] :=
  have h := isCircleLocalIso_pair_of_complex K L hd M hd' hfin
  proposition_III_4_16_circle_pair A hn h.1 h.2 e

end Betti

end TomDieck
