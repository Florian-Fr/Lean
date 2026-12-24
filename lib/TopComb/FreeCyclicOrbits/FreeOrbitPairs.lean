module

public import TopComb.Cohomology.BorelPairs
public import TopComb.ClassifyingSpaces.FiniteSkeleta.RelativeGysin
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Algebra.Homology.DerivedCategory.KProjective

/-!
# The Borel cohomology of pairs of free spaces over a discrete group

Let a discrete group `G` act on `Y` such that `Y → Y/G` is a covering, and let `B ⊆ Y` be an
invariant subset. The projection `(Y_G, B_G) → (Y/G, B/G)` of the Borel construction induces
isomorphisms in cohomology with coefficients in any module
(`TopComb.FreeOrbits.bijective_orbitProj`).

The orbit map `Y → Y/G` is a covering if there is an equivariant map from `Y` to a `G`-space `W`
with this property, and if `G` is finite and acts freely on a Hausdorff space. So we obtain, for a
finite group `G`, a free Hausdorff `G`-space `W` and any pair `(X, A)` of `G`-spaces,

`Hⁿ_G((X, A) × W; M) ≅ Hⁿ((X × W)/G, (A × W)/G; M)`

(`TopComb.FreeOrbits.bijective_orbitProj_prodLeft`). Compare T. tom Dieck, *Transformation Groups*
(de Gruyter 1987), III.(4.5), p. 198.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set Topology MulAction AlgebraicTopology
open TopComb.PairLocalization (rel)
open TopComb.RelativeDouble (orbitSet pair mk_mem_orbitSet)

namespace TopComb.FreeOrbits

variable {G Y W : Type} [Group G] [TopologicalSpace Y] [TopologicalSpace W] [MulAction G Y]
  [MulAction G W]

/-- Every point has a neighbourhood which is disjoint from its translates. -/
def Wandering (G Y : Type) [Group G] [TopologicalSpace Y] [MulAction G Y] : Prop :=
  ∀ y : Y, ∃ U ∈ 𝓝 y, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1

/-- An equivariant map to `W` pulls the neighbourhoods back. -/
theorem Wandering.comap (hW : Wandering G W) (l : C(Y, W)) (hl : ∀ (g : G) y, l (g • y) = g • l y) :
    Wandering G Y := fun y ↦ by
  obtain ⟨U, hU, h⟩ := hW (l y)
  refine ⟨l ⁻¹' U, l.continuous.continuousAt.preimage_mem_nhds hU, fun g ⟨z, ⟨x, hx, hz⟩, hz'⟩ ↦ ?_⟩
  refine h g ⟨l z, ⟨l x, hx, ?_⟩, hz'⟩
  exact (hl g x).symm.trans (congrArg l hz)

/-- A free action of a finite group on a Hausdorff space. -/
theorem wandering_of_finite [Finite G] [T2Space W] [ContinuousConstSMul G W]
    (hfree : ∀ (g : G) (w : W), g • w = w → g = 1) : Wandering G W := fun w ↦ by
  have h (g : G) : ∃ V ∈ 𝓝 w, g ≠ 1 → Disjoint ((g • ·) '' V) V := by
    by_cases hg : g = 1
    · exact ⟨univ, Filter.univ_mem, fun h ↦ (h hg).elim⟩
    · obtain ⟨S, T, hS, hT, hwS, hwT, hd⟩ := t2_separation fun h ↦ hg (hfree g w h)
      refine ⟨(g • ·) ⁻¹' S ∩ T, Filter.inter_mem
        ((continuous_const_smul g).continuousAt.preimage_mem_nhds (hS.mem_nhds hwS))
        (hT.mem_nhds hwT), fun _ ↦ hd.mono ?_ inter_subset_right⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1
  choose V hV hd using h
  refine ⟨⋂ g, V g, Filter.iInter_mem.2 hV, fun g ⟨z, ⟨x, hx, hz⟩, hz'⟩ ↦ ?_⟩
  by_contra hg
  exact (disjoint_left.1 (hd g hg)) ⟨x, mem_iInter.1 hx g, hz⟩ (mem_iInter.1 hz' g)

/-- The orbit map is a covering. -/
theorem Wandering.isQuotientCoveringMap [ContinuousConstSMul G Y] (h : Wandering G Y) :
    IsQuotientCoveringMap (Quotient.mk (orbitRel G Y)) G where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq
  disjoint := h

variable (B : SubMulAction G Y)

/-- The orbit map of an invariant subset, with values in its image in the orbit space. -/
def subProj : B → orbitSet B := fun b ↦ ⟨Quotient.mk (orbitRel G Y) b.1, mk_mem_orbitSet B |>.2 b.2⟩

/-- The orbit map of an invariant subset is a covering. -/
theorem isQuotientCoveringMap_subProj [ContinuousConstSMul G Y] (h : Wandering G Y) :
    IsQuotientCoveringMap (subProj B) G where
  toIsQuotientMap := by
    have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G Y)) := isOpenQuotientMap_quotientMk
    have hc : Continuous (subProj B) := (hq.continuous.comp continuous_subtype_val).subtype_mk _
    refine IsOpenMap.isQuotientMap (fun U hU ↦ ?_) hc ?_
    · obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      refine isOpen_induced_iff.2 ⟨_, hq.isOpenMap V hV, ?_⟩
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨y, (mk_mem_orbitSet B).1 hz⟩, hy, rfl⟩
      · rintro ⟨b, hb, h⟩
        exact ⟨b.1, hb, congrArg Subtype.val h⟩
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  continuous_const_smul g :=
    ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _
  apply_eq_iff_mem_orbit {x y} := by
    refine Subtype.ext_iff.trans (Quotient.eq.trans ?_)
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩⟩
  disjoint := h.comap ⟨Subtype.val, continuous_subtype_val⟩ fun _ _ ↦ rfl

variable [ContinuousConstSMul G Y] (h : Wandering G Y)

/-- The projection `(Y_G, B_G) → (Y/G, B/G)`, `[e, y] ↦ [y]`. -/
def orbitProj : borelPair B ⟶ pair (orbitSet B) :=
  TopPair.ofHom (X := borelPair B) (Y := pair (orbitSet B))
    (TopCat.ofHom (borelQuotientProj h.isQuotientCoveringMap))
    (TopCat.ofHom (borelQuotientProj (isQuotientCoveringMap_subProj B h)))
    (TopCat.ext fun z ↦ by
      obtain ⟨⟨e, b⟩, rfl⟩ := borelMk_surjective z
      exact (congrArg (borelQuotientProj h.isQuotientCoveringMap)
        (borelMap_mk (Volovikov.subMulActionIncl B) e b)).symm)

/-- The projection sends the class of `(e, y)` to the orbit of `y`. -/
theorem orbitProj_mk (e : universalGSpace G) (y : Y) :
    (TopPair.Hom.fst (orbitProj B h)).hom (borelMk G e y) = Quotient.mk (orbitRel G Y) y :=
  rfl

variable {K : Type} [CommRing K] (M : ModuleCat.{0} K)

/-- A weak homotopy equivalence induces isomorphisms in singular cohomology with coefficients in any
module, since the singular chain complexes are free. -/
theorem isIso_of_isWeakHomotopyEquivalence {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {f : C(X, Z)} (hf : f.IsWeakHomotopyEquivalence) (n : ℕ) :
    IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom f) n) :=
  have := hf.quasiIso_chainComplexMap (ModuleCat.of K K)
  have : QuasiIso (TopCat.singularCochainComplexMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom f)) :=
    (HomologicalComplex.mem_quasiIso_iff _).1 <| homotopyEquivalences_le_quasiIso _ _ _
      (ChainComplex.homotopyEquivalences_linearYonedaFunctor_map_of_projective
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of K K)) K M)
  inferInstance

/-- **The Borel cohomology of a pair of free spaces** with coefficients in a module `M`: the
projection induces `Hⁿ(Y/G, B/G; M) ≅ Hⁿ_G(Y, B; M)`. -/
theorem bijective_orbitProj (n : ℕ) : Function.Bijective (rel M (orbitProj B h) n) := by
  have := TopPair.isIso_singularCohomologyMap_of_forall_isIso (R := ModuleCat.of K K) (k := K)
    (M := M) (orbitProj B h)
    (fun m ↦ isIso_of_isWeakHomotopyEquivalence M (isWeakHomotopyEquivalence_borelQuotientProj
      h.isQuotientCoveringMap) m)
    (fun m ↦ isIso_of_isWeakHomotopyEquivalence M (isWeakHomotopyEquivalence_borelQuotientProj
      (isQuotientCoveringMap_subProj B h)) m) n
  exact ConcreteCategory.bijective_of_isIso _

/-- The Borel cohomology of a free space with coefficients in a module `M`: the projection induces
`Hⁿ(Y/G; M) ≅ Hⁿ_G(Y; M)`. -/
theorem bijective_quotientProj (n : ℕ) :
    Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := M)
      (TopCat.ofHom (borelQuotientProj h.isQuotientCoveringMap)) n) :=
  have := isIso_of_isWeakHomotopyEquivalence M
    (isWeakHomotopyEquivalence_borelQuotientProj h.isQuotientCoveringMap) n
  ConcreteCategory.bijective_of_isIso _

/-! ### Products with a free space -/

section Product

variable {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [ContinuousConstSMul G W]

variable (W) in
/-- The invariant subset `A × W` of `X × W`. -/
def prodLeft (A : SubMulAction G X) : SubMulAction G (X × W) where
  carrier := {z | z.1 ∈ A}
  smul_mem' g _ hz := A.smul_mem g hz

omit [ContinuousConstSMul G X] [ContinuousConstSMul G W] in
/-- The orbits in a product with a free space. -/
theorem Wandering.prodLeft (hW : Wandering G W) : Wandering G (X × W) :=
  hW.comap ⟨Prod.snd, continuous_snd⟩ fun _ _ ↦ rfl

/-- **The Borel cohomology of the product of a pair with a free space** (T. tom Dieck,
*Transformation Groups*, III.(4.5)): `Hⁿ((X × W)/G, (A × W)/G; M) ≅ Hⁿ_G(X × W, A × W; M)`. -/
theorem bijective_orbitProj_prodLeft (hW : Wandering G W) (A : SubMulAction G X) (n : ℕ) :
    Function.Bijective (rel M (orbitProj (TopComb.FreeOrbits.prodLeft W A) hW.prodLeft) n) :=
  bijective_orbitProj _ _ M n

end Product

end TopComb.FreeOrbits
