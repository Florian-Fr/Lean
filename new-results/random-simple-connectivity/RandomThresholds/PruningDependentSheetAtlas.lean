import RandomThresholds.TopologySimpleCells
import RandomThresholds.PlanarEnumerationGlobalMarks

/-! Translate the genuinely dependent family of repaired simple
triangular spheres into one common finite ambient vertex type. All
roles are kept distinct by Sigma tags; original labels, actual
auxiliary-face marks, and support face coverage are exact. -/
namespace RandomThresholds.PlanarEnumeration
open Finset TriComplex PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
noncomputable section
set_option linter.unusedSectionVars false
variable {I : Type} [Fintype I] [DecidableEq I]
variable {V E F : I→Type} [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (F i)]
variable (X : ∀ i,TriComplex (V i) (E i) (F i))
variable {W H : Type} [DecidableEq W] [DecidableEq H]
local instance : ∀ i,DecidableEq (V i) := fun _=>Classical.decEq _
local instance : ∀ i,DecidableEq (F i) := fun _=>Classical.decEq _

abbrev SheetRole := Sigma V
noncomputable local instance : LinearOrder (SheetRole (V:=V)) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

def dependentSheet (i : I) : PC (Sigma V) := (X i).simplePrecomplex.map (Sigma.mk i)

theorem dependentSheet_sphere (hS : ∀ i, (X i).simplePrecomplex.IsCombinatorialSphere 2) :
    ∀ i,(dependentSheet X i).IsCombinatorialSphere 2 :=
  fun i => (hS i).map _ (fun _ _ h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2)

def dependentSheetVertices (i : I) : Finset (Sigma V) := univ.image (Sigma.mk i)

theorem dependentSheet_vertices (i : I) :
    (dependentSheet X i).vertices=↑(dependentSheetVertices (V:=V) i) := by
  ext v
  constructor
  · intro hv
    change ({v}:Finset (Sigma V))∈(X i).simplePrecomplex.map (Sigma.mk i) at hv
    obtain ⟨s,hs,he⟩ := hv
    obtain ⟨u,hu⟩ := (X i).simplePrecomplex.isRelLowerSet_faces hs |>.1
    have hmem : Sigma.mk i u∈({v}:Finset (Sigma V)) := he ▸ mem_image_of_mem _ hu
    exact mem_image.mpr ⟨u,mem_univ _,mem_singleton.mp hmem⟩
  · intro hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    change ({Sigma.mk i u}:Finset (Sigma V))∈(X i).simplePrecomplex.map (Sigma.mk i)
    exact ⟨{u},⟨Cell.vertex u,rfl⟩,image_singleton _ _⟩

def dependentSheetRoleMap : Sigma V→I×Sigma V := fun v=>(v.1,v)

theorem dependentSheetRoleMap_inj : Function.Injective (dependentSheetRoleMap (V:=V)) :=
  fun _ _ h=>congrArg Prod.snd h

theorem dependentSheetVertices_eq :
    sheetVertices (dependentSheet X)=univ.image (dependentSheetRoleMap (V:=V)) := by
  ext p
  rw [mem_sheetVertices,dependentSheet_vertices]
  constructor
  · intro hp
    obtain ⟨v,_,he⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨⟨p.1,v⟩,mem_univ _,Prod.ext rfl he⟩
  · intro hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact mem_image.mpr ⟨v.2,mem_univ _,rfl⟩

theorem dependentSheetVertices_card :
    (sheetVertices (dependentSheet X)).card=∑ i,Fintype.card (V i) := by
  rw [dependentSheetVertices_eq,card_image_of_injective _ dependentSheetRoleMap_inj,card_univ,Fintype.card_sigma]

def dependentSheetLabel (lab : ∀ i,V i→W) : I×Sigma V→W :=
  fun p=>lab p.2.1 p.2.2

theorem dependentSheetLabels_image (lab : ∀ i,V i→W) :
    (sheetVertices (dependentSheet X)).image (dependentSheetLabel lab) =
      univ.image (fun p : Sigma V=>lab p.1 p.2) := by
  rw [dependentSheetVertices_eq,image_image]
  rfl

def dependentSheetFace (i : I) (f : F i) : Finset (Sigma V) :=
  ((X i).faceVertexSet f).image (Sigma.mk i)

theorem dependentSheetFace_mem (i : I) (f : F i) :
    dependentSheetFace X i f∈dependentSheet X i ∧ (dependentSheetFace X i f).card=3 := by
  have hi : Function.Injective (Sigma.mk i : V i→Sigma V) := fun _ _ h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact ⟨⟨(X i).faceVertexSet f,⟨Cell.face f,rfl⟩,rfl⟩,
    (card_image_of_injective _ hi).trans ((X i).faceVertexSet_card f)⟩

theorem dependentSheetFace_surj (i : I) (g : Finset (Sigma V))
    (hg : g∈dependentSheet X i) (hc : g.card=3) :
    ∃ f : F i, dependentSheetFace X i f=g := by
  obtain ⟨s,⟨cell,rfl⟩,rfl⟩ := hg
  have hi : Function.Injective (Sigma.mk i : V i→Sigma V) := fun _ _ h=>eq_of_heq (Sigma.mk.inj_iff.mp h).2
  rw [card_image_of_injective _ hi] at hc
  cases cell with
  | vertex v => rw [(X i).cellVertices_card_vertex] at hc; omega
  | edge e => rw [(X i).cellVertices_card_edge] at hc; omega
  | face f => exact ⟨f,rfl⟩

theorem dependentSheetFace_image (lab : ∀ i,V i→W) (i : I) (f : F i) :
    (dependentSheetFace X i f).image (fun v=>dependentSheetLabel lab (i,v)) =
      ((X i).faceVertexSet f).image (lab i) := by
  rw [dependentSheetFace,image_image]
  rfl

def dependentSheetAux (faceLab : ∀ i,F i→Option H) : Finset (I×Finset (Sigma V)) :=
  (univ.filter (fun p : Sigma F=>faceLab p.1 p.2=none)).image
    (fun p=>(p.1,dependentSheetFace X p.1 p.2))

theorem dependentSheetAux_budget (faceLab : ∀ i,F i→Option H) :
    (dependentSheetAux X faceLab).card ≤ ∑ i,(univ.filter fun f : F i=>faceLab i f=none).card := by
  let S := univ.filter (fun p : Sigma F=>faceLab p.1 p.2=none)
  have he : S=univ.sigma (fun i=>(univ.filter fun f : F i=>faceLab i f=none)) := by
    ext p
    simp [S]
  exact card_image_le.trans (by change S.card ≤ _; rw [he,card_sigma])

theorem dependentSheetAux_actual (faceLab : ∀ i,F i→Option H) :
    ∀ p∈dependentSheetAux X faceLab,p.2∈dependentSheet X p.1 ∧ p.2.card=3 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact dependentSheetFace_mem X q.1 q.2

theorem dependentSheet_unmarked (faceLab : ∀ i,F i→Option H) (i : I) (f : Finset (Sigma V))
    (hf : f∈dependentSheet X i) (hc : f.card=3)
    (hn : (i,f)∉dependentSheetAux X faceLab) :
    ∃ t : F i, ∃ a : H, dependentSheetFace X i t=f ∧ faceLab i t=some a := by
  obtain ⟨t,rfl⟩ := dependentSheetFace_surj X i f hf hc
  cases he : faceLab i t with
  | none => exact False.elim (hn (mem_image.mpr ⟨⟨i,t⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩))
  | some a => exact ⟨t,a,rfl,he⟩

theorem dependentSheet_face_coverage (lab : ∀ i,V i→W)
    (faceLab : ∀ i,F i→Option H) (faceSet : H→Finset W)
    (hEq : ∀ i f a, faceLab i f=some a → ((X i).faceVertexSet f).image (lab i)=faceSet a)
    (S lost : Finset H)
    (hcover : ∀ a∈S \ lost,∃ i f,faceLab i f=some a) :
    ∀ a∈S \ lost,∃ i g,g∈dependentSheet X i ∧ g.card=3 ∧
      g.image (fun v=>dependentSheetLabel lab (i,v))=faceSet a := by
  intro a ha
  obtain ⟨i,f,hf⟩ := hcover a ha
  exact ⟨i,dependentSheetFace X i f,(dependentSheetFace_mem X i f).1,
    (dependentSheetFace_mem X i f).2,(dependentSheetFace_image X lab i f).trans (hEq i f a hf)⟩

theorem dependentSheet_unmarked_label (lab : ∀ i,V i→W)
    (faceLab : ∀ i,F i→Option H) (faceSet : H→Finset W)
    (hEq : ∀ i f a, faceLab i f=some a → ((X i).faceVertexSet f).image (lab i)=faceSet a)
    (S : Finset H)
    (hGood : ∀ i f a,faceLab i f=some a → a∈S) :
    ∀ i g,g∈dependentSheet X i → g.card=3 → (i,g)∉dependentSheetAux X faceLab →
      ∃ a∈S,faceSet a=g.image (fun v=>dependentSheetLabel lab (i,v)) := by
  intro i g hg hc hn
  obtain ⟨f,a,rfl,he⟩ := dependentSheet_unmarked X faceLab i g hg hc hn
  exact ⟨a,hGood i f a he,((dependentSheetFace_image X lab i f).trans (hEq i f a he)).symm⟩

theorem dependentSheet_label_coherence {W' : Type} [DecidableEq W'] (lab0 : ∀ i,V i→W)
    (lab : ∀ i,V i→W') (φ : W→W')
    (h : ∀ i v,lab i v=φ (lab0 i v)) :
    ∀ p : I×Sigma V,dependentSheetLabel lab p=φ (dependentSheetLabel lab0 p) :=
  fun p=>h p.2.1 p.2.2

#print axioms dependentSheet_face_coverage
#print axioms dependentSheet_unmarked_label
#print axioms dependentSheetVertices_card
#print axioms dependentSheetAux_budget
#print axioms dependentSheet_unmarked
end
end RandomThresholds.PlanarEnumeration
