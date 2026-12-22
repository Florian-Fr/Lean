module

public import TopComb.Cohomology.BorelExcision
public import TopComb.Cohomology.BorelEulerObstruction
public import TopComb.GCW.BorelCellLocalization

/-!
# Chapter III, Section 3. Orbit covers and fixed-point localization

T. tom Dieck, *Transformation Groups*, III.(3.2)–(3.15), pp. 191–197.
We use singular cohomology of the Borel construction. A local isomorphism
means that the kernel and cokernel of the restriction are elementwise
torsion for the specified multiplicative set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti TopComb MulAction Set

namespace TomDieck

section Covers

variable {G X : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {k : Type} [CommRing k] {S : Set (BorelClass G k)}

/-- **Definition (3.2)**, p. 191. For finite groups on paracompact Hausdorff spaces,
a bounded-order numerable orbit cover is equivalent to a finite orbit cover. -/
theorem definition_III_3_2_numerable [Finite G] [T2Space X] [ParacompactSpace X] :
    IsNumerableSType k S X ↔ IsFiniteSType k S X :=
  ⟨IsNumerableSType.finite, OrbitCover.numerable_of_finite⟩

/-- **Theorem (3.3)**, p. 191. A single denominator works for all degrees and
classes, even for an infinite numerable cover of bounded order with finitely
many target orbits. -/
theorem theorem_III_3_3_numerable (hS : IsMultiplicative S) (hX : IsNumerableSType k S X)
    (M : ModuleCat.{0} k) :
    ∃ s ∈ S, ∀ q (y : borelCohomology G X (ModuleCat.of k k) k M q),
      borelCupAction k M s.1 q (s.1 + q) rfl s.2 y = 0 :=
  exists_mem_borelCupAction_eq_zero hS hX.finite M

/-- **Display (3.7)**, p. 192. Excision of `A` in `(X,V)` gives the isomorphism
in each degree already before localization. -/
theorem display_III_3_7 {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C]
    (R : C) (K : Type*) [Ring K] [Linear K C] (M : C)
    {A V : SubMulAction G X} (hV : IsOpen (V : Set X)) (hA : IsClosed (A : Set X))
    (hAV : A ≤ V) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := M)
      (PairLocalization.restriction V (subMulActionCompl A)) n) :=
  PairLocalization.excision V R K M hV hA hAV n

/-- **Exercise (3.15), 1**, p. 196, the step used for Exercise 2. On a finitistic orbit
space the isotropy condition supplies an orbit cover of finite `S`-type. The printed
criteria for `G`-finitisticity are not stated. -/
theorem exercise_III_3_15_1 [Finite G] [T2Space X] [ParacompactSpace X]
    (hX : Cech.Finitistic (orbitRel.Quotient G X))
    (h : ∀ x : X, stabilizer G x ∈ borelFamily k S) : IsFiniteSType k S X :=
  OrbitCover.finiteType_of_orbits hX h

/-- **Exercise (3.15), 2**, p. 196. Theorem (3.6) on finitistic spaces.
Only the isotropy condition is imposed outside the closed taut subspace. -/
theorem exercise_III_3_15_2 [Finite G] [T2Space X] [ParacompactSpace X]
    (hX : Cech.Finitistic X) (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) (htaut : IsBorelTaut M A)
    (hout : ∀ x : X, x ∉ A → stabilizer G x ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  borelLocalization_of_finitistic hX hS M hA htaut hout

end Covers

section Cells

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] {A : SubMulAction G X}
  (K : RelGCWComplex G univ (A : Set X)) {k : Type} [CommRing k] {S : Set (BorelClass G k)}

include K in
/-- **Exercise II(1.17), 3**, p. 103. The base of a relative complex is a
`G`-cofibration. In particular it is a neighborhood retract. -/
theorem exercise_II_1_17_3 :
    IsGCofibration G (A : Set X) ∧
      ∃ (V : SubMulAction G X) (_ : A ≤ V) (_ : IsOpen (V : Set X)) (r : EquivariantMap G V A),
        ∀ x : V, x.val ∈ A → (r x).val = x.val :=
  ⟨K.isGCofibration, exists_open_retraction A K.isGCofibration⟩

include K in
/-- Tautness in **Theorem (3.8)** follows from homotopy extension. -/
theorem taut_III_3_8 (M : ModuleCat.{0} k) : IsBorelTaut M A :=
  isBorelTaut_of_cofibration M A K.isGCofibration

variable [IsTopologicalGroup G] [DiscreteTopology G]

/-- **Theorem (3.8)**, p. 192. The relative complex has bounded dimension and
finitely many isotropy labels. The number of cells can be infinite. -/
theorem theorem_III_3_8 (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {d : ℕ} (hd : K.skeletonLT d = univ)
    (hfin : {H | ∃ n, ∃ j : K.cell n, K.isotropy n j = H}.Finite)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  OrbitCover.localization K hS M hd hfin h

/-- **Theorem (3.8)** for every finite group. -/
theorem theorem_III_3_8_finite [Finite G] (hS : IsMultiplicative S) (M : ModuleCat.{0} k)
    {d : ℕ} (hd : K.skeletonLT d = univ)
    (h : ∀ n (j : K.cell n), K.isotropy n j ∈ borelFamily k S) :
    IsBorelLocalIso M S (Volovikov.subMulActionIncl A) :=
  theorem_III_3_8 K hS M hd (toFinite _) h

end Cells

section Euler

variable {G X V : Type} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [NormedAddCommGroup V] [DistribMulAction G V]
  [NormedSpace ℂ V] [FiniteDimensional ℂ V] [SMulCommClass G ℂ V]
  {k : Type} [Field k] {r : ℕ}

attribute [local instance] borelContinuousConstSMul

/-- **Proposition (3.10)**, p. 194, for singular Borel cohomology. A map to
the punctured complex representation makes the Euler class vanish on `X`
and annihilates all products with that class. -/
theorem proposition_III_3_10 (f : EquivariantMap G X V) (hf : ∀ x, f x ≠ 0)
    (t : borelCohomologyRel (ModuleCat.of k k) k (ModuleCat.of k k) (borelNonzero G X V) r)
    (M : ModuleCat.{0} k) (i j : ℕ) (h : i + r = j) :
    borelEuler t = 0 ∧ borelEulerCup M t i j h = 0 :=
  ⟨borelEuler_eq_zero_of_map f hf t, borelEulerCup_eq_zero_of_map f hf M t i j h⟩

end Euler

open ElementaryLocalization

variable {G X : Type} [CommGroup G] [Finite G] [TopologicalSpace X]
  [MulAction G X] [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X]
  {p : ℕ} [Fact p.Prime] (hexp : ∀ g : G, g ^ p = 1) (hX : Cech.Finitistic X)

include hexp hX

/-- **Theorem (3.13)**, p. 196. Inverting the character classes of a finite
elementary abelian group localizes cohomology at its fixed set. -/
theorem theorem_III_3_13 (M : ModuleCat.{0} (ZMod p))
    (htaut : IsBorelTaut M (fixedSetSubMulAction G X)) :
    IsBorelLocalIso M (denominators p (⊤ : Subgroup G))
      (Volovikov.subMulActionIncl (fixedSetSubMulAction G X)) :=
  localization_top hexp hX M htaut

/-- **Proposition (3.14)**, p. 196. A fixed point, a continuous section of
the Borel projection and injectivity of pullback in every degree are equivalent. -/
theorem proposition_III_3_14 :
    List.TFAE [(fixedPoints G X).Nonempty,
      ∃ σ : C(classifyingSpace G, borelSpace G X),
        (borelBaseProj G X).comp σ = ContinuousMap.id _,
      ∀ n, Function.Injective (borelBaseCohomologyPullback G X
        (ModuleCat.of (ZMod p) (ZMod p)) (ZMod p) (ModuleCat.of (ZMod p) (ZMod p)) n)] :=
  fixed_section_injective hexp hX

end TomDieck
