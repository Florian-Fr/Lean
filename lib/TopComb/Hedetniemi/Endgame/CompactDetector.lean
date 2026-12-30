module

public import TopComb.Cohomology.ModTwo.BinomialCupPower
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Models
public import TopComb.Index.Spaces
public import TauCeti.Topology.Covering.Proper

/-!
# Compact detection of singular cohomology

A nonzero mod-two singular cohomology class remains nonzero on a compact subset, the union of the
images of the finitely many singular simplices in a detecting cycle; for free actions the subset
can be taken invariant.
-/

@[expose] public section

noncomputable section
open Set Topology CategoryTheory AlgebraicTopology TauCeti Finsupp Simplicial
namespace TopComb.Hedetniemi.Endgame
open TopComb.Height

/-- The mod-two singular chain complex of a topological space. -/
abbrev SC (X : Type) [TopologicalSpace X] := (singularChains F).obj (_root_.TopCat.of X)

/-- The inclusion of a subspace as a continuous map. -/
def inclMap {X : Type} [TopologicalSpace X] (S : Set X) : C(S,X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Inclusion of a subspace is injective on singular chains in every degree. -/
theorem chains_incl_injective {X : Type} [TopologicalSpace X] (S : Set X) (n : ℕ) :
    Function.Injective (((singularChains F).map
      (_root_.TopCat.ofHom (inclMap S))).f n) := by
  intro a b h
  have hcoord := congrArg (singularCoord F (_root_.TopCat.of X) n) h
  have ha := (singularModelPresentation F).coord_map
    (_root_.TopCat.ofHom (inclMap S)) n a
  have hb := (singularModelPresentation F).coord_map
    (_root_.TopCat.ofHom (inclMap S)) n b
  change singularCoord F _ n (((singularChains F).map
    (_root_.TopCat.ofHom (inclMap S))).f n a) = _ at ha
  change singularCoord F _ n (((singularChains F).map
    (_root_.TopCat.ofHom (inclMap S))).f n b) = _ at hb
  rw [ha,hb] at hcoord
  have hinj : Function.Injective (fun σ : simplexModel n ⟶ _root_.TopCat.of S =>
    σ ≫ _root_.TopCat.ofHom (inclMap S)) := by
    intro σ τ he
    apply _root_.TopCat.ext
    intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom he x
  have hco := Finsupp.mapDomain_injective hinj hcoord
  have hsa := (singularModelPresentation F).sum_coord (_root_.TopCat.of S) n a
  have hsb := (singularModelPresentation F).sum_coord (_root_.TopCat.of S) n b
  change (singularCoord F (_root_.TopCat.of S) n a).sum _ = a at hsa
  change (singularCoord F (_root_.TopCat.of S) n b).sum _ = b at hsb
  -- The two chains have exactly the same finite coordinate list.
  change singularCoord F (_root_.TopCat.of S) n a = singularCoord F (_root_.TopCat.of S) n b at hco
  rw [← hsa,← hsb,hco]

/-- Every singular chain comes from the union of the images of finitely many
simplices, hence from a compact subspace. -/
theorem chain_compact_support {X : Type} [TopologicalSpace X] (n : ℕ)
    (c : (SC X).X n) : ∃ S : Set X, IsCompact S ∧
      ∃ z : (SC S).X n,
        ((singularChains F).map (_root_.TopCat.ofHom (inclMap S))).f n z = c := by
  classical
  let f := singularCoord F (_root_.TopCat.of X) n c
  let S : Set X := ⋃ σ ∈ f.support, Set.range σ.hom
  have hS : IsCompact S := by
    let : CompactSpace (simplexModel n) :=
      inferInstanceAs (CompactSpace (ULift (Convexity.StdSimplex ℝ (Fin (n+1)))))
    exact f.support.finite_toSet.isCompact_biUnion
      (fun σ _ => isCompact_range σ.hom.continuous)
  let lift (σ : f.support) : simplexModel n ⟶ _root_.TopCat.of S :=
    _root_.TopCat.ofHom ⟨fun x => ⟨σ.val.hom x,
      Set.mem_iUnion.mpr ⟨σ.val, Set.mem_iUnion.mpr ⟨σ.property, Set.mem_range_self x⟩⟩⟩,
      σ.val.hom.continuous.subtype_mk _⟩
  have hlift (σ : f.support) : lift σ ≫ _root_.TopCat.ofHom (inclMap S) = σ.val :=
    _root_.TopCat.ext fun _ => rfl
  let z : (SC S).X n := ∑ σ ∈ f.support.attach, f σ.val •
    ((singularChains F).map (lift σ)).f n (simplexChain (idSimplex n) 1)
  refine ⟨S,hS,z,?_⟩
  have hcoord := (singularModelPresentation F).sum_coord (_root_.TopCat.of X) n c
  change f.sum _ = c at hcoord
  rw [← hcoord]
  unfold z
  rw [map_sum]
  simp only [map_smul, Finsupp.sum]
  rw [← Finset.sum_attach f.support]
  apply Finset.sum_congr rfl
  intro σ _
  congr 1
  have hmap := Functor.map_comp (singularChains F) (lift σ)
    (_root_.TopCat.ofHom (inclMap S))
  rw [hlift σ] at hmap
  exact ConcreteCategory.congr_hom (congrArg (fun u => u.f n) hmap.symm) _

/-- Every singular homology class comes from a compact subspace. -/
theorem homology_compact_support {X : Type} [TopologicalSpace X] (n : ℕ)
    (c : (SC X).homology n) : ∃ S : Set X, IsCompact S ∧
      ∃ z : (SC S).homology n,
        HomologicalComplex.homologyMap
          ((singularChains F).map (_root_.TopCat.ofHom (inclMap S))) n z = c := by
  let K := SC X
  obtain ⟨x,hx⟩ := K.moduleCat_homologyπ_surjective n c
  obtain ⟨S,hS,y,hy⟩ := chain_compact_support n (K.iCycles n x)
  let L := SC S
  let A := (singularChains F).map (_root_.TopCat.ofHom (inclMap S))
  let m := (ComplexShape.down ℕ).next n
  have hzero : K.d n m (K.iCycles n x) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d n m) x
  have hz : L.d n m y = 0 := by
    apply chains_incl_injective S m
    rw [map_zero]
    have hcomm := ConcreteCategory.congr_hom (A.comm n m) y
    change K.d n m (A.f n y) = A.f m (L.d n m y) at hcomm
    rw [← hcomm,hy]
    exact hzero
  let y' := L.moduleCatCyclesMk y m rfl hz
  have hy' : L.iCycles n y' = y := L.iCycles_moduleCatCyclesMk n y m rfl hz
  have hc : HomologicalComplex.cyclesMap A n y' = x := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
    have eq := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i A n) y'
    change K.iCycles n (HomologicalComplex.cyclesMap A n y') = A.f n (L.iCycles n y') at eq
    rw [eq,hy',hy]
  refine ⟨S,hS,L.homologyπ n y',?_⟩
  have eq := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality A n) y'
  change HomologicalComplex.homologyMap A n (L.homologyπ n y') =
    K.homologyπ n (HomologicalComplex.cyclesMap A n y') at eq
  rw [eq,hc,hx]

/-- Every nonzero mod-two singular cohomology class has a nonzero restriction
to a compact subspace, with no local contractibility hypothesis. -/
theorem cohomology_compact_detector {X : Type} [TopologicalSpace X] {n : ℕ}
    (a : H X n) (ha : a ≠ 0) :
    ∃ S : Set X, IsCompact S ∧ TopComb.Postnikov.pull (inclMap S) R n a ≠ 0 := by
  obtain ⟨c,hc⟩ := exists_kronecker_ne_zero a ha
  obtain ⟨S,hS,z,hz⟩ := homology_compact_support n c
  refine ⟨S,hS,?_⟩
  intro h
  have eq := ConcreteCategory.congr_hom
    (_root_.TopCat.singularKronecker_naturality (_root_.TopCat.ofHom (inclMap S)) F n a) z
  change (_root_.TopCat.of S).singularKronecker F n
    (TopComb.Postnikov.pull (inclMap S) R n a) z =
    (_root_.TopCat.of X).singularKronecker F n a
      (HomologicalComplex.homologyMap
        ((singularChains F).map (_root_.TopCat.ofHom (inclMap S))) n z) at eq
  rw [h,map_zero,hz] at eq
  exact hc eq.symm

section InvariantCompact

open TopComb TopComb.Z2 TopComb.Height.DoubleCover

variable {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
  [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]

/-- The orbit map of a Hausdorff free C₂-space is proper. -/
theorem orbitMap_proper : IsProperMap (orbitMap X) := by
  let h := isQuotientCoveringMap_orbitMap (X := X)
  apply (h.isCoveringMap _ _).isProperMap
  intro q
  obtain ⟨x,rfl⟩ := h.toIsQuotientMap.surjective q
  let g : ℤˣ → ((orbitMap X) ⁻¹' {orbitMap X x}) := fun u =>
    ⟨u • x, by simp only [Set.mem_preimage, Set.mem_singleton_iff, orbitMap_smul]⟩
  apply Finite.of_surjective g
  intro y
  obtain ⟨u,hu⟩ := MulAction.mem_orbit_iff.mp
    (h.apply_eq_iff_mem_orbit.mp y.property)
  exact ⟨u,Subtype.ext hu⟩

/-- The invariant preimage under the orbit projection of a subset of the quotient. -/
def orbitRestriction (S : Set (Orbits X)) : SubMulAction ℤˣ X where
  carrier := (orbitMap X) ⁻¹' S
  smul_mem' g x hx := by simpa only [Set.mem_preimage, orbitMap_smul] using hx

/-- The restriction of the orbit projection to the preimage of a subset of the orbit space. -/
def restrictedOrbitCover (S : Set (Orbits X)) : C(orbitRestriction S,S) :=
  ⟨S.restrictPreimage (orbitMap X), (orbitMap X).continuous.restrictPreimage⟩

theorem restrictedOrbitCover_principal (S : Set (Orbits X)) :
    IsQuotientCoveringMap (restrictedOrbitCover S) ℤˣ := by
  let h := isQuotientCoveringMap_orbitMap (X := X)
  let A := orbitRestriction S
  have hcancel : IsCancelSMul ℤˣ A := Z2.isCancelSMul_of_ne
    (fun x hx => neg_one_smul_ne x.val (congrArg Subtype.val hx))
  apply (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
  refine ⟨(h.isCoveringMap _ _).restrictPreimage S,
    h.toIsQuotientMap.surjective.restrictPreimage S,
    inferInstance,hcancel,?_⟩
  intro x y
  constructor
  · intro he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp
      (h.apply_eq_iff_mem_orbit.mp (congrArg Subtype.val he))
    exact MulAction.mem_orbit_iff.mpr ⟨g,Subtype.ext hg⟩
  · intro he
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp he
    apply Subtype.ext
    change orbitMap X x.val = orbitMap X y.val
    rw [← hg]
    exact orbitMap_smul g y.val

/-- A positive Stiefel–Whitney height is detected on a compact invariant
subspace, by actual singular cohomology and the principal covering map.
This needs neither a CW structure nor local contractibility. -/
theorem height_compact_detector {d : ℕ} (hd : 0<d) (h : HeightGE X d) :
    ∃ A : SubMulAction ℤˣ X, IsCompact (A : Set X) ∧ HeightGE A d := by
  obtain ⟨hc,_,hh⟩ := h
  obtain ⟨S,hS,hne⟩ := cohomology_compact_detector
    (power (w₁ hc) (d-1)) (hh (d-1) (by omega))
  let A := orbitRestriction S
  let p := restrictedOrbitCover S
  let hp := restrictedOrbitCover_principal S
  have hpow : power (w₁ hp) (d-1) ≠ 0 := by
    have hw := w₁_natural hp hc (inclMap (A : Set X)) (inclMap S)
      (fun _ => rfl) (fun _ => rfl)
    change TopComb.Postnikov.pull (inclMap S) R 1 (w₁ hc) = w₁ hp at hw
    have eq := TopComb.Geometry.height_map (w₁ hc) (inclMap S) (d-1)
    rw [hw] at eq
    exact fun he => hne (eq.trans he)
  refine ⟨A,orbitMap_proper.isCompact_preimage hS, (heightGE_iff_of_cover hp).mpr ⟨?_,?_⟩⟩
  · by_cases hn : Nonempty A
    · exact hn
    · have : IsEmpty A := not_nonempty_iff.mp hn
      exact (hpow ((heightLE_iff_of_cover hp).mp (heightLE_of_isEmpty (d-1)))).elim
  · intro j hj hz
    exact hpow (persist _ hz (by omega))

end InvariantCompact
end TopComb.Hedetniemi.Endgame
