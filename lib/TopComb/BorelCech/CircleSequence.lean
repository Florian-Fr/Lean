module

public import TopComb.BorelCech.CircleOrbits
public import TopComb.BorelCech.SubspaceSequence
public import TopComb.CechBorel.Localization

/-!
# The exact sequence of the fixed set for circle actions

Let the circle act on a paracompact Hausdorff space `X` with finitistic orbit space `X*`, let `F` be
the fixed set and `A ⊆ X` closed and invariant. For coefficients in a module `M` over a `ℚ`-algebra
the sequence

`0 → Ȟ⁰(X*, A* ∪ F; M) → ⋯ → Ȟⁿ(X*, A* ∪ F; M) --i^*--> Ȟⁿ_G(X, A; M) --j^*--> Ȟⁿ_G(F, A ∩ F; M)
--δ^*--> Ȟⁿ⁺¹(X*, A* ∪ F; M) → ⋯`

is exact, and its maps are linear over `H^*(BS¹)`, `δ^*` up to sign (Bredon, *Introduction to
Compact Transformation Groups*, (1.2) and (1.3), p. 371, for the circle).

* `BorelCech.orbitProjection`, `BorelCech.fixedRestriction`, `BorelCech.circleFixedConnecting`: the
  maps `i^*`, `j^*`, `δ^*`; the first two are defined for every group.
* `BorelCech.circleOrbitAct`: the action of `H^*(BS¹; R)` on `Ȟ^*(X*, A* ∪ F; M)` given by
  Proposition VII.1.1.
* `BorelCech.injective_orbitProjection_zero`, `BorelCech.exact_circleFixed₁`,
  `BorelCech.exact_circleFixed₂`, `BorelCech.exact_circleFixed₃`: exactness.
* `BorelCech.orbitProjection_circleOrbitAct`, `BorelCech.fixedRestriction_act`,
  `BorelCech.circleFixedConnecting_act`: linearity.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

section General

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]
  {R : Type v} [CommRing R]

/-- **The map** `i^* : Ȟⁿ(X*, S*; M) → Ȟⁿ_G(X, A; M)` of the projection `(X_G, A_G) → (X*, S*)`, for
`A ⊆ S ⊆ X` (Bredon, *Introduction to Compact Transformation Groups*, (1.3), p. 371, with
`S = A ∪ F`). -/
def orbitProjection {A S : Set X} (hAS : A ⊆ S) (M : ModuleCat.{v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient G X) (orbitMk G X '' S) M n ⟶
      cohomology G X A M n :=
  fromOrbits G S M n ≫ mapOfSubset hAS M n

/-- **The map** `j^* : Ȟⁿ_G(X, A; M) → Ȟⁿ_G(F, A ∩ F; M)`, the restriction to the fixed set `F`
(Bredon, *Introduction to Compact Transformation Groups*, (1.3), p. 371). -/
abbrev fixedRestriction (A : Set X) (M : ModuleCat.{v} R) (n : ℕ) :
    cohomology G X A M n ⟶ cohomology G (CechBorel.fixedSub G X) (Subtype.val ⁻¹' A) M n :=
  subspaceMapOver (MilnorJoin G) (CechBorel.fixedSub G X) A M n

/-- **The restriction to the fixed set is linear over** `H^*(BG; R)`. -/
theorem fixedRestriction_act (A : Set X) {M : ModuleCat.{v} R} {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology G R p) (x : cohomology G X A M q) :
    (fixedRestriction (G := G) A M n).hom (act h a x) =
      act h a ((fixedRestriction (G := G) A M q).hom x) :=
  subspaceMapOver_act _ A h a x

/-- The union of an invariant subspace with the fixed set. -/
def unionFixed (A : SubMulAction G X) : SubMulAction G X :=
  ⟨A ∪ fixedPoints G X, fun g _ hx => hx.imp (A.smul_mem g)
    fun h => (CechBorel.fixedSub G X).smul_mem g h⟩

end General

section Circle

variable {X : Type} [TopologicalSpace X] [MulAction Circle X] [ContinuousSMul Circle X] [T2Space X]
  [ParacompactSpace X] {R : Type v} [CommRing R] [Algebra ℚ R]
  (hB : Finitistic (orbitRel.Quotient Circle X)) {A : SubMulAction Circle X}
  (hA : IsClosed (A : Set X)) {S : Set X} (hS : (A : Set X) ∪ fixedPoints Circle X = S)
  (M : ModuleCat.{v} R)

/-- **Proposition VII.1.1 for the circle as an isomorphism**
`Ȟⁿ(X*, A* ∪ F; M) ≅ Ȟⁿ_G(X, A ∪ F; M)`. -/
def circleOrbitsEquiv (n : ℕ) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M n ≃ₗ[R]
      cohomology Circle X S M n :=
  LinearEquiv.ofBijective (fromOrbits Circle S M n).hom <| by
    subst hS
    exact bijective_fromOrbits_circle M hB (B := unionFixed A)
      (hA.union TauCeti.isClosed_fixedPoints_of_continuousConstSMul) subset_union_right n

/-- **The connecting map** `δ^* : Ȟⁿ_G(F, A ∩ F; M) → Ȟⁿ⁺¹(X*, A* ∪ F; M)`: that of the triple
`(X, A ∪ F, A)`, up to excision and Proposition VII.1.1 (Bredon, *Introduction to Compact
Transformation Groups*, (1.3), p. 371, for the circle). -/
def circleFixedConnecting (n : ℕ) :
    cohomology Circle (CechBorel.fixedSub Circle X) (Subtype.val ⁻¹' (A : Set X)) M n →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M (n + 1) :=
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  (circleOrbitsEquiv hB hA hS M (n + 1)).symm.toLinearMap ∘ₗ
    subspaceConnectingOver (K := CechBorel.fixedSub Circle X) (MilnorJoin Circle)
      TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA hS M n

/-- **The action of** `H^*(BS¹; R)` **on** `Ȟ^*(X*, A* ∪ F; M)`, given by the isomorphism of
Proposition VII.1.1 (Bredon, *Introduction to Compact Transformation Groups*, p. 371). -/
def circleOrbitAct {p q n : ℕ} (h : p + q = n) (a : classifyingCohomology Circle R p) :
    Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M q →ₗ[R]
      Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M n :=
  (circleOrbitsEquiv hB hA hS M n).symm.toLinearMap ∘ₗ act h a ∘ₗ
    (circleOrbitsEquiv hB hA hS M q).toLinearMap

theorem orbitProjection_symm {n : ℕ} (hAS : (A : Set X) ⊆ S) (x : cohomology Circle X S M n) :
    (orbitProjection hAS M n).hom ((circleOrbitsEquiv hB hA hS M n).symm x) =
      (mapOfSubset hAS M n).hom x :=
  congrArg (mapOfSubset hAS M n).hom
    ((circleOrbitsEquiv hB hA hS M n).apply_symm_apply x)

/-- **Linearity of** `i^*`. -/
theorem orbitProjection_circleOrbitAct (hAS : (A : Set X) ⊆ S) {p q n : ℕ} (h : p + q = n)
    (a : classifyingCohomology Circle R p)
    (x : Cech.cohomology PUnit.{1} (orbitRel.Quotient Circle X) (orbitMk Circle X '' S) M q) :
    (orbitProjection hAS M n).hom (circleOrbitAct hB hA hS M h a x) =
      act h a ((orbitProjection hAS M q).hom x) :=
  (orbitProjection_symm hB hA hS M hAS _).trans (mapOfSubsetOver_act hAS h a _)

/-- **Linearity of** `δ^*` up to sign: `δ^*(a · y) = (−1)ᵖ a · δ^* y` for `a` of degree `p`. -/
theorem circleFixedConnecting_act {p q n : ℕ} (h : p + q = n) (h' : p + (q + 1) = n + 1)
    (a : classifyingCohomology Circle R p)
    (y : cohomology Circle (CechBorel.fixedSub Circle X) (Subtype.val ⁻¹' (A : Set X)) M q) :
    circleFixedConnecting hB hA hS M n (act h a y) = (-1 : R) ^ p •
      circleOrbitAct hB hA hS M h' a (circleFixedConnecting hB hA hS M q y) := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  refine (congrArg (circleOrbitsEquiv hB hA hS M (n + 1)).symm
    (subspaceConnectingOver_act (K := CechBorel.fixedSub Circle X) hS
      TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA M h h' a y)).trans ?_
  rw [map_smul]
  exact congrArg (fun z => (-1 : R) ^ p • (circleOrbitsEquiv hB hA hS M (n + 1)).symm
    (act h' a z)) ((circleOrbitsEquiv hB hA hS M (q + 1)).apply_symm_apply _).symm

include hB hA hS

/-- **Exactness of (1.3) at** `Ȟ⁰(X*, A* ∪ F; M)`: the map `i^*` is injective in degree `0`. -/
theorem injective_orbitProjection_zero (hAS : (A : Set X) ⊆ S) :
    Function.Injective (orbitProjection (G := Circle) hAS M 0).hom := by
  have h : Function.Injective (mapOfSubset (G := Circle) hAS M 0).hom := by
    rw [mapOfSubset, mapOfSubsetOver_eq, Cech.cohomologyMap_id_eq_cohomologyMapOfSubset
      (h := orbitSet_mono hAS)]
    exact Cech.injective_cohomologyMapOfSubset_zero .rel _ M
  exact h.comp (circleOrbitsEquiv hB hA hS M 0).injective

/-- **Exactness of (1.3) at** `Ȟⁿ_G(X, A; M)`. -/
theorem exact_circleFixed₁ (hAS : (A : Set X) ⊆ S) (n : ℕ) :
    Function.Exact (orbitProjection (G := Circle) hAS M n).hom
      (fixedRestriction (G := Circle) (A : Set X) M n).hom := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  intro x
  rw [exact_subspace₁ (K := CechBorel.fixedSub Circle X) hS
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA M n x]
  exact ⟨fun ⟨z, hz⟩ => ⟨(circleOrbitsEquiv hB hA hS M n).symm z,
    (orbitProjection_symm hB hA hS M hAS z).trans hz⟩, fun ⟨z, hz⟩ => ⟨_, hz⟩⟩

/-- **Exactness of (1.3) at** `Ȟⁿ_G(F, A ∩ F; M)`. -/
theorem exact_circleFixed₂ (n : ℕ) :
    Function.Exact (fixedRestriction (G := Circle) (A : Set X) M n).hom
      (circleFixedConnecting hB hA hS M n) := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  intro y
  exact (LinearEquiv.map_eq_zero_iff (circleOrbitsEquiv hB hA hS M (n + 1)).symm).trans
    (exact_subspace₂ (K := CechBorel.fixedSub Circle X) hS
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA M n y)

/-- **Exactness of (1.3) at** `Ȟⁿ⁺¹(X*, A* ∪ F; M)`. -/
theorem exact_circleFixed₃ (hAS : (A : Set X) ⊆ S) (n : ℕ) :
    Function.Exact (circleFixedConnecting hB hA hS M n)
      (orbitProjection (G := Circle) hAS M (n + 1)).hom := by
  have := Lashof.borel_paracompact Circle X
  have := Lashof.borel_t2 Circle X
  intro x
  refine (exact_subspace₃ (K := CechBorel.fixedSub Circle X) hS
    TauCeti.isClosed_fixedPoints_of_continuousConstSMul hA M n _).trans ?_
  exact exists_congr fun y => ((circleOrbitsEquiv hB hA hS M (n + 1)).symm_apply_eq).symm

end Circle

end TopComb.BorelCech
