module

public import TopComb.Evasive.FourFifths.GraphBridge
public import TopComb.Simplicial.Homology.Bridge
public import TopComb.Arrangement.ChainConeCohomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
open Set Finset TopComb TopComb.EvasiveProperties TauCeti
open AbstractSimplicialComplex PreAbstractSimplicialComplex TopComb.Smith
namespace TopComb.Evasive.FourFifths

section Orbit
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {G : Type} [Group G] [Finite G] [MulAction G ι]
variable (A : Set (Finset ι)) (hA : IsLowerSet A)
variable (q : ι→κ) (hq : Function.Surjective q)
variable (horb : ∀ x y, q x=q y ↔ ∃ g:G,g•x=y)

abbrev origK := familyComplex A hA

def orbitFamily : Set (Finset κ) := {T | orbitUnion q T ∈ A}

include hA in
theorem orbitFamily_lower : IsLowerSet (orbitFamily A q) := by
  intro S T hTS hS
  apply hA _ hS
  intro x hx
  exact mem_orbitUnion.mpr (hTS (mem_orbitUnion.mp hx))

abbrev reducedK := familyComplex (orbitFamily A q) (orbitFamily_lower A hA q)

variable [IsInvariant (origK A hA) G]

@[instance_reducible] def vertAction : MulAction G (origK A hA).vertices where
  smul g v := ⟨g•v.1, by
    have hv : ({v.1} : Finset ι)∈origK A hA := v.2
    have hh := IsInvariant.smul_mem (L:=origK A hA) g hv
    change ({g•v.1} : Finset ι)∈origK A hA
    simpa only [Finset.map_singleton,Function.Embedding.coeFn_mk] using hh⟩
  one_smul v := Subtype.ext (one_smul G v.1)
  mul_smul g h v := Subtype.ext (mul_smul g h v.1)
attribute [local instance] vertAction

@[local instance] theorem vertSimplicial :
    (origK A hA).vertexComplex.IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ?_⟩
  rw [mem_vertexComplex] at hσ ⊢
  have hh := IsInvariant.smul_mem (L:=origK A hA) g hσ
  convert hh using 1
  ext x
  simp only [Finset.mem_image,Finset.mem_map,Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,⟨w,hw,rfl⟩,rfl⟩
  · rintro ⟨w,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨v,hv,rfl⟩,rfl⟩

abbrev orbK := orbitSimplices (origK A hA).vertexComplex G

/-- Label an orbit of genuine vertices by the given orbit-label map. -/
def orbitLabel : MulAction.orbitRel.Quotient G (origK A hA).vertices → κ :=
  Quotient.lift (q ∘ Subtype.val) (by
    intro a b h
    change ∃ g : G, g • b = a at h
    obtain ⟨g,hg⟩ := h
    exact ((horb b.1 a.1).mpr ⟨g,congrArg Subtype.val hg⟩).symm)

theorem orbitLabel_mk (x : (origK A hA).vertices) :
    orbitLabel A hA q horb (orbitQuotMk G x)=q x.val := rfl

theorem orbitLabel_inj : Function.Injective (orbitLabel A hA q horb) := by
  intro a b h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep a
  obtain ⟨y,rfl⟩ := Quotient.exists_rep b
  change q x.val=q y.val at h
  obtain ⟨g,hg⟩ := (horb x.val y.val).mp h
  exact Quotient.sound ⟨g⁻¹,inv_smul_eq_iff.mpr (Subtype.ext hg.symm)⟩

def orbitLabelEmbedding :
    MulAction.orbitRel.Quotient G (origK A hA).vertices ↪ κ :=
  ⟨orbitLabel A hA q horb,orbitLabel_inj A hA q horb⟩

include hq in
open Classical in
theorem orbitLabel_map :
    (orbK A hA).map (orbitLabelEmbedding A hA q horb) = reducedK A hA q := by
  let e := orbitLabelEmbedding (G:=G) A hA q horb
  ext T
  constructor
  · intro hT
    obtain ⟨S,hS,hST⟩ := mem_map_iff.mp hT
    obtain ⟨hSne,σ,hσ,hiff⟩ := mem_orbitSimplices.mp hS
    have hσ' := mem_vertexComplex.mp hσ
    have hne : T.Nonempty := by rw [←hST]; exact hSne.image _
    refine ⟨hne,?_⟩
    change orbitUnion q T ∈ A
    have heq : σ.image Subtype.val=orbitUnion q T := by
      ext x
      simp only [Finset.mem_image,mem_orbitUnion]
      constructor
      · rintro ⟨y,hy,rfl⟩
        rw [←hST]
        exact Finset.mem_image.mpr ⟨orbitQuotMk G y,(hiff y).mp hy,rfl⟩
      · intro hx
        rw [←hST] at hx
        obtain ⟨z,hz,hzx⟩ := Finset.mem_image.mp hx
        obtain ⟨y,rfl⟩ := Quotient.exists_rep z
        have hy := (hiff y).mpr hz
        have hrel : q y.val=q x := hzx
        obtain ⟨g,hg⟩ := (horb y.val x).mp hrel
        let x' : (origK A hA).vertices := g•y
        have hx' : orbitQuotMk G x'=orbitQuotMk G y :=
          Quotient.sound (MulAction.mem_orbit y g)
        exact ⟨x',(hiff x').mpr (by rw [hx']; exact hz),hg⟩
    rw [←heq]
    exact hσ'.2
  · intro hT
    have hTne := hT.1
    have hU : orbitUnion q T ∈ A := hT.2
    have hx : ∀ x∈orbitUnion q T, x∈(origK A hA).vertices := by
      intro x hx
      exact ⟨singleton_nonempty _,hA (singleton_subset_iff.mpr hx) hU⟩
    let σ : Finset (origK A hA).vertices := Finset.univ.filter (fun x=>q x.val∈T)
    have hσmem : ∀ x, x∈σ ↔ q x.val∈T := by intro x; simp [σ]
    have hσval : σ.image Subtype.val=orbitUnion q T := by
      ext x
      simp only [Finset.mem_image,mem_orbitUnion]
      constructor
      · rintro ⟨y,hy,rfl⟩; exact (hσmem y).mp hy
      · intro h
        exact ⟨⟨x,hx x (mem_orbitUnion.mpr h)⟩,(hσmem _).mpr h,rfl⟩
    have hσ : σ ∈ (origK A hA).vertexComplex := by
      rw [mem_vertexComplex,hσval]
      exact ⟨(orbitUnion_nonempty_iff hq).mpr hTne,hU⟩
    let S := σ.image (orbitQuotMk G)
    have hS : S∈orbK A hA := by
      refine ⟨((origK A hA).vertexComplex.isRelLowerSet_faces hσ).1.image _,σ,hσ,?_⟩
      intro v
      constructor
      · exact fun hv=>Finset.mem_image_of_mem _ hv
      · intro hv
        obtain ⟨x,hx,hxv⟩ := Finset.mem_image.mp hv
        apply (hσmem v).mpr
        have eq := congrArg (orbitLabel A hA q horb) hxv
        change q x.val=q v.val at eq
        exact eq ▸ (hσmem x).mp hx
    have hST : S.image e=T := by
      ext x
      simp only [S,Finset.image_image,Finset.mem_image]
      constructor
      · rintro ⟨v,hv,rfl⟩; exact (hσmem v).mp hv
      · intro h
        obtain ⟨v,rfl⟩ := hq x
        let v' : (origK A hA).vertices := ⟨v,hx v (mem_orbitUnion.mpr h)⟩
        exact ⟨v',(hσmem v').mpr h,rfl⟩
    exact mem_map_iff.mpr ⟨S,hS,hST⟩


attribute [local instance] AbstractSimplicialComplex.realizationMulAction

include hq in
def orbitHomeo :
    MulAction.fixedPoints G (origK A hA).vertexComplex.Realization ≃ₜ
      (reducedK A hA q).vertexComplex.Realization := by
  classical
  let O := orbK (G:=G) A hA
  let L := reducedK A hA q
  let e := orbitLabelEmbedding A hA q horb
  have hmap : O.map e = L := orbitLabel_map (G:=G) A hA q hq horb
  let e1 := fixedPointsHomeomorphOrbitSimplices (origK A hA).vertexComplex G
  let e2 := subcomplexPolyhedronHomeomorph (PreAbstractSimplicialComplex.le_top O)
  let e3 := O.relabelingHomeomorph e (PreAbstractSimplicialComplex.le_top O)
    (show O.map e ≤ (⊤ : AbstractSimplicialComplex κ).toPreAbstractSimplicialComplex by
      rw [hmap]; exact PreAbstractSimplicialComplex.le_top L)
  let e4 := Homeomorph.setCongr
    (s := {x : (⊤ : AbstractSimplicialComplex κ).Realization | x.val.support ∈ O.map e})
    (t := {x : (⊤ : AbstractSimplicialComplex κ).Realization | x.val.support ∈ L})
    (by rw [hmap])
  exact e1.trans (e2.trans (e3.trans (e4.trans
    (subcomplexPolyhedronHomeomorph (PreAbstractSimplicialComplex.le_top L)).symm)))

variable [Nonempty ι] {p : ℕ} [Fact p.Prime]

include hq horb in
theorem orbit_modDisk (hne : A.Nonempty) (hev : ¬IsEvasiveFamily A)
    (hpG : IsPGroup p G) :
    Cech.IsModCohomologyDisk p (reducedK A hA q).vertexComplex.Realization ∅ 0 := by
  have hcoll : Collapsible (origK A hA) := by
    have hn : IsNonevasive (origK A hA) := by
      rwa [←simplexFamily_familyComplex hA hne,isEvasiveFamily_simplexFamily_iff,not_not] at hev
    exact hn.collapsible
  let K := (origK A hA).vertexComplex
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hENR := isGENR_realization K G
  have hD : Cech.IsModCohomologyDisk p K.Realization ∅ 0 :=
    hENR.isENR.isModCohomologyDisk_iff_isSingularModAcyclic.mpr
      (isSingularModAcyclic_of_collapsible (p:=p) hcoll)
  have := hENR.continuousSMul
  have := hENR.isENR.metrizableSpace
  obtain ⟨r,hr,hd,-⟩ := Cech.fixed_isModCohomologyDisk (G:=G) (X:=K.Realization)
    hpG Cech.finitistic_of_compactSpace isClosed_empty (fun _ => by simp) hD
  obtain rfl : r=0 := Nat.le_zero.mp hr
  exact hd.of_homeomorph (orbitHomeo (G:=G) A hA q hq horb) (by simp)


end Orbit

open CategoryTheory Module in
theorem rational_hZero_of_modDisk {α : Type} [Fintype α] [LinearOrder α]
    (K : AbstractSimplicialComplex α) {p : ℕ} [Fact p.Prime]
    (h : Cech.IsModCohomologyDisk p K.Realization ∅ 0) {k : ℕ} (hk : 0<k) :
    SetChain.HZero ℚ (SetChain.cxFaces K) k := by
  have hENR := isENR_realization_of_finite K
  have hfg := hENR.cohomologyFG
  have hi := hENR.isIso_cechToSingular ℚ Cech.ratCoeff.{0} k
  let e := (asIso (Cech.cechToSingular (TopCat.of K.Realization) ℚ Cech.ratCoeff.{0} k)).toLinearEquiv.trans
    (Smith.cohomologyDualEquiv.{0,0} _ k)
  have hf : Module.Finite ℚ (Cech.cohomology PUnit.{1} K.Realization ∅ Cech.ratCoeff.{0} k) :=
    (Cech.gradedFG_cohomology_rat hfg).1 k
  have hdual := Module.Finite.equiv e
  have hs : Module.Finite ℚ (Smith.singularHomologyModule ℚ K.Realization k) :=
    (Module.finite_dual_iff ℚ).1 hdual
  have hr := Cech.finrank_cohomology_rat_of_isModCohomologyDisk hfg h k
  rw [ite_eq_right (Nat.ne_of_gt hk),e.finrank_eq,Subspace.dual_finrank_eq] at hr
  have hsub := Module.finrank_zero_iff.mp hr
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  apply (SetChain.isZero_singularHomology_iff_hZero ℚ m).mp
  exact ModuleCat.isZero_iff_subsingleton.mpr hsub


section Ghost
variable {α : Type} [LinearOrder α] (L : PreAbstractSimplicialComplex α)

open Finsupp SetChain

def ghostFaceMap (s : Finset L.vertices) : Finset α :=
  s.map ⟨Subtype.val,Subtype.val_injective⟩

theorem ghostFaceMap_inj : Function.Injective (ghostFaceMap L) :=
  Finset.map_injective _

theorem ghostFaceMap_card (s : Finset L.vertices) :
    (ghostFaceMap L s).card=s.card := Finset.card_map _

theorem ghostFaceMap_pos (s : Finset L.vertices) (v : L.vertices) :
    pos (ghostFaceMap L s) v.val=pos s v := by
  classical
  rw [pos,ghostFaceMap,Finset.filter_map,Finset.card_map]
  rfl

def ghostPush : (Finset L.vertices→₀ ℚ) →ₗ[ℚ] (Finset α→₀ ℚ) :=
  Finsupp.lmapDomain ℚ ℚ (ghostFaceMap L)

theorem ghostPush_inj : Function.Injective (ghostPush L) :=
  Finsupp.mapDomain_injective (ghostFaceMap_inj L)

theorem ghostPush_single (s : Finset L.vertices) (a : ℚ) :
    ghostPush L (single s a) = single (ghostFaceMap L s) a := Finsupp.mapDomain_single

theorem ghostPush_boundary (c : Finset L.vertices→₀ ℚ) :
    ghostPush L (bd ℚ c)=bd ℚ (ghostPush L c) := by
  let : DecidableEq L.vertices := LinearOrder.toDecidableEq
  let : DecidableEq α := LinearOrder.toDecidableEq
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s a =>
    rw [bd_single,map_smul,ghostPush_single,bd_single]
    congr 1
    rw [bdFace, map_sum,bdFace,ghostFaceMap]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul,ghostPush_single]
    have he : ghostFaceMap L (s.erase v) = (s.map ⟨Subtype.val,Subtype.val_injective⟩).erase v.val := by
      ext x
      simp only [ghostFaceMap,Finset.mem_map,Finset.mem_erase,Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y,⟨hy,hys⟩,rfl⟩
        exact ⟨fun hh => hy (Subtype.ext hh),y,hys,rfl⟩
      · rintro ⟨h, y,hy,rfl⟩
        exact ⟨y,⟨fun hh=>h (congrArg Subtype.val hh),hy⟩,rfl⟩
    change sgn ℚ s v • (Finsupp.single (ghostFaceMap L (s.erase v)) (1:ℚ)) =
      sgn ℚ (ghostFaceMap L s) v.val •
        Finsupp.single ((ghostFaceMap L s).erase v.val) (1:ℚ)
    rw [he]
    congr 1
    exact congrArg ((-1:ℚ)^·) (ghostFaceMap_pos L s v).symm

theorem ghostFaces_iff (s : Finset L.vertices) :
    s ∈ SetChain.cxFaces L.vertexComplex ↔ ghostFaceMap L s = ∅ ∨ ghostFaceMap L s ∈ L := by
  rw [SetChain.cxFaces,Set.mem_ofPred_eq,mem_vertexComplex]
  rw [show s.image Subtype.val=ghostFaceMap L s from by unfold ghostFaceMap; rw [Finset.map_eq_image]; rfl]
  rw [ghostFaceMap,Finset.map_eq_empty]

theorem ghostFace_exists {s : Finset α} (hs : s∈L) :
    ∃ t : Finset L.vertices, ghostFaceMap L t=s := by
  classical
  let t : Finset L.vertices := s.attach.map ⟨fun (x : ↥s) => ⟨x.val,(L.isRelLowerSet_faces hs).2
      (singleton_subset_iff.mpr x.property) (singleton_nonempty _)⟩,
      fun a b he => Subtype.ext (congrArg (fun y : L.vertices => y.val) he)⟩
  refine ⟨t,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨v,hv,hvx⟩ := Finset.mem_map.mp hx
    obtain ⟨w,hw,hwv⟩ := Finset.mem_map.mp hv
    have hwx : w.val=x := (congrArg Subtype.val hwv).trans hvx
    exact hwx ▸ w.property
  · intro hx
    let w : ↥s := ⟨x,hx⟩
    exact Finset.mem_map.mpr ⟨⟨x,(L.isRelLowerSet_faces hs).2
      (singleton_subset_iff.mpr hx) (singleton_nonempty _)⟩,
      Finset.mem_map.mpr ⟨w,Finset.mem_attach s w,rfl⟩,rfl⟩

theorem ghost_hzero (A : Set (Finset α)) (hA : IsLowerSet A)
    {k : ℕ} (hk : 0<k)
    (h : HZero ℚ (cxFaces (familyComplex A hA).vertexComplex) k) :
    HZero ℚ A k := by
  classical
  let L := familyComplex A hA
  intro z hz hb
  have hrange : ↑z.support ⊆ Set.range (ghostFaceMap L) := by
    intro s hs
    have hsz := ((SetChain.supp_iff ℚ).mp hz) s (Finsupp.mem_support_iff.mp hs)
    exact ghostFace_exists L ⟨Finset.card_pos.mp (by rw [hsz.2]; omega),hsz.1⟩
  let z' := Finsupp.comapDomain (ghostFaceMap L) z ((ghostFaceMap_inj L).injOn)
  have hzz' : ghostPush L z'=z := Finsupp.mapDomain_comapDomain _ (ghostFaceMap_inj L) z hrange
  have hz' : SetChain.supp ℚ (cxFaces L.vertexComplex) (k+1) z' := by
    apply (SetChain.supp_iff ℚ).mpr
    intro s hs
    have hsz := (SetChain.supp_iff ℚ).mp hz (ghostFaceMap L s) hs
    refine ⟨(ghostFaces_iff L s).mpr (Or.inr ⟨Finset.card_pos.mp (by rw [hsz.2]; omega),hsz.1⟩),
      (ghostFaceMap_card L s).symm.trans hsz.2⟩
  have hb' : bd ℚ z'=0 := by
    apply ghostPush_inj L
    rw [ghostPush_boundary,hzz',hb,map_zero]
  obtain ⟨y',hy',hby'⟩ := h z' hz' hb'
  refine ⟨ghostPush L y', ?_, by rw [←ghostPush_boundary,hby',hzz']⟩
  apply (SetChain.supp_iff ℚ).mpr
  intro s hs
  have hr : s∈Set.range (ghostFaceMap L) := by
    by_contra hnr
    apply hs
    exact Finsupp.mapDomain_of_notMem_range _ _ hnr
  obtain ⟨s',rfl⟩ := hr
  have hs' : y' s'≠0 := by
    change Finsupp.mapDomain (ghostFaceMap L) y' (ghostFaceMap L s') ≠ 0 at hs
    rwa [Finsupp.mapDomain_apply_of_injective (ghostFaceMap_inj L)] at hs
  obtain ⟨hsm,hsc⟩ := (SetChain.supp_iff ℚ).mp hy' s' hs'
  refine ⟨?_,(ghostFaceMap_card L s').trans hsc⟩
  rcases (ghostFaces_iff L s').mp hsm with hzero | hmem
  · exact False.elim (by have hc:=ghostFaceMap_card L s'; rw [hzero,Finset.card_empty,hsc] at hc; omega)
  · exact hmem.2

end Ghost

section FullOrbit
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [LinearOrder κ]
    {G : Type} [Group G] [Finite G] [MulAction G ι]
    {p : ℕ} [Fact p.Prime]
    (A : Set (Finset ι)) (hA : IsLowerSet A) (hne : A.Nonempty)
    (hev : ¬IsEvasiveFamily A)
    (hinv : ∀ g : G, ∀ S∈A, S.map ⟨(g•·),MulAction.injective g⟩∈A)
    (q : ι→κ) (hq : Function.Surjective q)
    (horb : ∀ x y, q x=q y ↔ ∃g:G,g•x=y)
    (hpG : IsPGroup p G)

include hA hne hev hinv hq horb hpG in
theorem orbit_hZero {k : ℕ} (hk : 0<k) :
    SetChain.HZero ℚ (orbitFamily A q) k := by
  classical
  let : IsInvariant (origK A hA) G := isInvariant_familyComplex hA hinv
  let : Fintype (reducedK A hA q).vertices := Fintype.ofFinite _
  exact ghost_hzero _ (orbitFamily_lower A hA q) hk
    (rational_hZero_of_modDisk (reducedK A hA q).vertexComplex
      (orbit_modDisk A hA q hq horb hne hev hpG) hk)

end FullOrbit

open Classical in
theorem restriction_orbit_hZero {V : Type} (f : GraphProperty V) {d : ℕ}
    (hf : DecidesWithin f d) (U F : Set (PotentialEdge V))
    [Fintype U] [Nonempty U] (hd : d < Fintype.card U)
    (hempty : restrictedValue f U F ∅=false)
    {G : Type} [Group G] [Finite G] [MulAction G U] {p : ℕ} [Fact p.Prime]
    (hpG : IsPGroup p G)
    {κ : Type} [Fintype κ] [LinearOrder κ] (q : U→κ) (hq : Function.Surjective q)
    (horb : ∀ x y, q x=q y ↔ ∃g:G,g•x=y)
    (hinv : ∀ g : G, ∀ S : Finset U,
      restrictedValue f U F (S.map ⟨(g•·),MulAction.injective g⟩ : Finset U) =
        restrictedValue f U F S)
    {k : ℕ} (hk : 0<k) :
    SetChain.HZero ℚ {S : Finset κ | restrictedValue f U F (orbitUnion q S : Finset U)=false} k := by
  let A := {S : Finset U | restrictedValue f U F S=false}
  have hev : ¬IsEvasiveFamily A :=
    (restricted_decidedWithin f hf U F).not_isEvasiveProblem (by rwa [Nat.card_eq_fintype_card])
  have hinv' : ∀ g : G, ∀ S∈A, S.map ⟨(g•·),MulAction.injective g⟩∈A := by
    intro g S hs
    change restrictedValue f U F _=false
    rw [hinv]
    exact hs
  exact orbit_hZero A (restriction_lower f U F) ⟨∅, by change restrictedValue f U F ((∅:Finset U):Set U)=false; simpa using hempty⟩ hev hinv' q hq horb hpG hk

end TopComb.Evasive.FourFifths





/-- info: 'TopComb.Evasive.FourFifths.orbitFamily_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitFamily_lower

/-- info: 'TopComb.Evasive.FourFifths.vertSimplicial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.vertSimplicial

/-- info: 'TopComb.Evasive.FourFifths.orbitLabel_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitLabel_inj

/-- info: 'TopComb.Evasive.FourFifths.orbitLabel_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitLabel_map

/-- info: 'TopComb.Evasive.FourFifths.orbitHomeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbitHomeo

/-- info: 'TopComb.Evasive.FourFifths.orbit_modDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbit_modDisk

/-- info: 'TopComb.Evasive.FourFifths.rational_hZero_of_modDisk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.rational_hZero_of_modDisk

/-- info: 'TopComb.Evasive.FourFifths.ghostFaceMap_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.ghostFaceMap_pos

/-- info: 'TopComb.Evasive.FourFifths.ghostPush_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.ghostPush_boundary

/-- info: 'TopComb.Evasive.FourFifths.ghostFace_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.ghostFace_exists

/-- info: 'TopComb.Evasive.FourFifths.ghost_hzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.ghost_hzero

/-- info: 'TopComb.Evasive.FourFifths.orbit_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.orbit_hZero

/-- info: 'TopComb.Evasive.FourFifths.restriction_orbit_hZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TopComb.Evasive.FourFifths.restriction_orbit_hZero
