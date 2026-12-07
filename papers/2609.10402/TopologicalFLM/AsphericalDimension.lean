module

public import TopologicalFLM.CellularCoverMaps
public import TopologicalFLM.ResolutionDomination
public import TopologicalFLM.EquivariantLift
import all TauCeti.Topology.CWComplex.Comparison
import all TauCeti.Topology.CWComplex.Classical.Covering

public section
noncomputable section
namespace TopologicalFLM.Geometry

open Set Topology Topology.RelCWComplex TauCeti CategoryTheory ContinuousMap ConnectedCover

variable {B D E U G : Type} [TopologicalSpace B] [T2Space B] [TopologicalSpace D] [T2Space D]
    [TopologicalSpace E] [TopologicalSpace U] [Group G] [MulAction G E] [MulAction G U]

private abbrev PreservesSkeleton [CWComplex (univ : Set B)] [CWComplex (univ : Set D)] (f : C(B,D)) :=
  ∀ n : ℕ, MapsTo f (skeletonLT (univ : Set B) (n : ℕ∞)) (skeletonLT (univ : Set D) (n : ℕ∞))

private theorem cellular_approximation [CWComplex (univ : Set B)] [CWComplex (univ : Set D)] (f : C(B,D)) :
    ∃ g : C(B,D), PreservesSkeleton g ∧ f.Homotopic g := by
  let a := (Homeomorph.Set.univ B).symm
  let b := Homeomorph.Set.univ D
  obtain ⟨g,hg,H⟩ := exists_isCellular_homotopic (C := (univ : Set B)) (C' := (univ : Set D))
    (TopCat.ofHom ((b.symm.toHomotopyEquiv.toFun.comp f).comp a.symm.toHomotopyEquiv.toFun))
  let u := b.toHomotopyEquiv.toFun.comp (g.hom.comp a.toHomotopyEquiv.toFun)
  refine ⟨u,fun n x hx => hg n (x := a x) hx,?_⟩
  exact (Homotopic.refl b.toHomotopyEquiv.toFun).comp (H.comp (Homotopic.refl a.toHomotopyEquiv.toFun))

private def onTotal {p : E → B} {q : U → D} (F : C(E,U)) :
    C(↥(p ⁻¹' univ),↥(q ⁻¹' univ)) :=
  ⟨fun x => ⟨F x.1,trivial⟩, (F.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem lifted_cellularity [CWComplex (univ : Set B)] [CWComplex (univ : Set D)]
    {p : E → B} {q : U → D} (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G)
    {f : C(B,D)} (hf : PreservesSkeleton f) {F : C(E,U)} (hF : ∀ x, q (F x) = f (p x)) :
    letI := cwComplexPreimage univ hp.isCoveringMap; letI := cwComplexPreimage univ hq.isCoveringMap
    haveI := hp.isCoveringMap.t2Space; haveI := hq.isCoveringMap.t2Space
    IsCellular _ _ (TopCat.ofHom (onTotal (p := p) (q := q) F)) := by
  let := cwComplexPreimage univ hp.isCoveringMap
  let := cwComplexPreimage univ hq.isCoveringMap
  have := hp.isCoveringMap.t2Space
  have := hq.isCoveringMap.t2Space
  intro n x hx
  apply (cover_mem_skeleton hq univ n (F x.1)).2
  rw [hF]
  exact hf n ((cover_mem_skeleton hp univ n x.1).1 hx)

omit [T2Space B] [T2Space D] in
private theorem lifted_equivariance {p : E → B} {q : U → D}
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q G) {F : C(E,U)}
    (h : Equivariant G F) (g : G) :
    preimageSMul univ hp g ≫ TopCat.ofHom (onTotal (p := p) (q := q) F) =
      TopCat.ofHom (onTotal (p := p) (q := q) F) ≫ preimageSMul univ hq g := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (h g x.1)

/-- A CW base with a contractible principal cover, homotopy dominated by a CW complex
of dimension at most `d`, has covering group of integral cohomological dimension at most `d`. -/
theorem cd_of_cw_domination [CWComplex (univ : Set B)] [CWComplex (univ : Set D)] [ContractibleSpace E]
    {p : C(E,B)} (hp : IsQuotientCoveringMap p G) (f : C(B,D)) (g : C(D,B))
    (hom : (g.comp f).Homotopic (ContinuousMap.id B)) {d : ℕ}
    (dim : ∀ n, d < n → IsEmpty (cell (univ : Set D) n)) : CdLE G d := by
  obtain ⟨a,ha,fa⟩ := cellular_approximation f
  obtain ⟨b,hb,gb⟩ := cellular_approximation g
  let q := Pull.fst hp b
  let hq := Pull.quotient hp b
  have H := hom.symm.trans (gb.comp fa)
  obtain ⟨u,hu,hu',_⟩ := EquivariantMorse.equivariant_end hp p hp.map_smul (ContinuousMap.id E)
    (fun _ _ => rfl) H (fun _ => rfl)
  let v : C(E,Pull hp b) := ⟨fun x => ⟨(a (p x),u x),(hu' x).symm⟩,
    ((a.continuous.comp p.continuous).prodMk u.continuous).subtype_mk _⟩
  have hv : Equivariant G v := fun t x => Subtype.ext (Prod.ext (congrArg a (hp.map_smul t)) (hu t x))
  let w := Pull.snd hp b
  have hw : Equivariant G w := fun _ _ => rfl
  have hvcell := lifted_cellularity hp hq ha (F := v) (fun _ => rfl)
  have hwcell := lifted_cellularity hq hp hb (F := w) (fun x => x.2.symm)
  let i := coverChainMap hp hq univ univ _ hvcell (lifted_equivariance hp hq hv)
  let j := coverChainMap hq hp univ univ _ hwcell (lifted_equivariance hq hp hw)
  have hi := coverChainMap_augmentation hp hq univ univ _ hvcell (lifted_equivariance hp hq hv)
  have hj := coverChainMap_augmentation hq hp univ univ _ hwcell (lifted_equivariance hq hp hw)
  have haug : (i ≫ j) ≫ cellularChainComplexRepAugmentation univ hp ℤ = cellularChainComplexRepAugmentation univ hp ℤ := by
    rw [Category.assoc]; exact (congrArg (i ≫ ·) hj).trans hi
  have : ContractibleSpace (p ⁻¹' univ) :=
    ((Homeomorph.setCongr (preimage_univ (f := p))).trans (Homeomorph.Set.univ E)).contractibleSpace
  let P := cellularResolution univ hp ℤ
  let e := eqToIso (cellularResolution_complex univ hp ℤ)
  apply resolution_domination_vanishing ℤ P (e.hom ≫ i) (j ≫ e.inv)
  · dsimp only [P]
    rw [cellularResolution_π]
    change ((e.hom ≫ i) ≫ (j ≫ e.inv)) ≫ (e.hom ≫ _) = e.hom ≫ _
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using congrArg (e.hom ≫ ·) haug
  intro n hn
  have := dim n hn
  exact coverChain_isZero hq univ n

/-- The fundamental group of an aspherical homotopy triangulation on `N` vertices has
integral cohomological dimension at most the dimension in the Postnikov factorization. -/
theorem cohomological_dimension_unconditional {V X : Type} [Fintype V] [TopologicalSpace X]
    [PathConnectedSpace X] (K : AbstractSimplicialComplex V) (e : HomotopyEquiv K.Realization X)
    (ht : Truncated.IsType X 1) (x : X) :
    CdLE (FundamentalGroup X x) (Postnikov.dimension 1 (Fintype.card V)) := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ := K.realizationCWComplex
  have : CWType X := e.symm.cwType
  let G := FundamentalGroup X x
  have hx : IsAspherical X x := isAspherical_iff.mpr ⟨inferInstance,fun n => ht (n+2) (by omega) x⟩
  obtain ⟨b,_,_⟩ := hx.exists_homotopyEquiv_classifyingSpace (MulEquiv.refl G)
  let u := e.trans b
  let p : C(universalGSpace G,classifyingSpace G) := ⟨classifyingSpaceProj G,continuous_classifyingSpaceProj G⟩
  have hp : IsQuotientCoveringMap p G := isQuotientCoveringMap_classifyingSpaceProj G
  have : ContractibleSpace (Pull hp u.toFun) := (hp.isCoveringMap.pullbackHomotopyEquiv u).contractibleSpace
  obtain ⟨Z,f,g,H⟩ := domination K e ht
  let _ := cwComplexUniv Z.set
  have h := ((Homotopic.refl e.invFun).comp (H.comp (Homotopic.refl e.toFun))).trans e.left_inv
  apply cd_of_cw_domination (Pull.quotient hp u.toFun) (f.comp e.toFun) (e.invFun.comp g) h
  intro n hn
  exact ((toRelativeCWComplex Z.set).toRelCWComplexCellEquiv n).isEmpty_congr.2 (Z.dim n hn)

end TopologicalFLM.Geometry
