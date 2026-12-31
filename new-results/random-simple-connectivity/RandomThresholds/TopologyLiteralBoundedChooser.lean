import RandomThresholds.TopologyLiteralBoundedCatalogue
import RandomThresholds.TopologyLiteralMarkChooser

/-! The actual singular geometric atlas supplies the concrete finite
local code, with specified sheet and defect budgets. -/
namespace RandomThresholds
open Finset PlanarEnumeration Pruning
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
variable (test : B→Finset (Fin n)) (T : LiteralSphereAtlas test)
noncomputable local instance literalChosenCodeIndex : Fintype T.Index := @Fintype.ofFinite _ T.finiteIndex
noncomputable local instance literalChosenCodeVertex : ∀ i,Fintype (T.Vertex i) := fun i=>@Fintype.ofFinite _ (T.finiteVertex i)
noncomputable local instance literalChosenCodeIndexEq : DecidableEq T.Index := Classical.decEq _
noncomputable local instance literalChosenCodeOrder : LinearOrder (Sigma T.Vertex) :=
  LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective

theorem literal_bounded_marked_atlas_chooser
    (V : Finset (Fin n)) (hRange : T.labelRange test=↑V)
    (hTest : ∀ a,(test a).card=3 ∧ test a⊆V)
    (q0 D : ℕ)
    (hChoose : ∀ (r : T.Index→Finset (Sigma T.Vertex)) (trees : T.Index→BlockTree (Sigma T.Vertex)),
      (∀ i,Represents (literalSheet test T i) (r i) (trees i)) →
      ∃ M : Finset (T.Index×Finset (Sigma T.Vertex)),
        (∀ p∈M,p.2∈literalSheet test T p.1 ∧ p.2.card=3) ∧
        (∀ i,LeavesHit (sheetMarks M i) (trees i)) ∧ M.card≤D)
    (hI : Nat.card T.Index≤D)
    (hV : T.vertexCount test≤q0+D) (hRep : T.vertexCount test-V.card≤D)
    (hAux : T.auxCount test+Nat.card T.lost≤D) :
    ∃ A : BoundedMarkedAtlas q0 V.card D, ∃ l : Fin V.card→Fin n,
      univ.image l=V ∧ boundedMarkedTriangles A l=literalTestSupport test := by
  classical
  let q := fun i => (literalSheet test T i).vertices.ncard
  obtain ⟨J,C,labels,E,hJ,hE,hLabels,hDecode⟩ :=
    literal_marked_catalogue_chooser test T D hChoose
  let m := Fintype.card T.Index
  let e : Fin m≃T.Index := (Fintype.equivFin T.Index).symm
  let q' := fun i : Fin m=>q (e i)
  let J' := fun i : Fin m=>J (e i)
  let C' : ∀ i,MarkedClass (Fin (q' i)) (J' i) := fun i=>C (e i)
  let labels' : ∀ i,Fin (q' i)→Fin n := fun i=>labels (e i)
  let E' : ∀ i,Finset (Finset (Fin (q' i))) := fun i=>E (e i)
  have hV' : ∑ i,q' i=T.vertexCount test := by
    rw [show (∑ i,q' i)=(∑ i,q i) from Equiv.sum_comp e q,
      ← sheetVertices_card_sum,literalSheet_vertexCount]
  have hJ' : (∑ i,J' i)≤D := by
    rw [show (∑ i,J' i)=(∑ i,J i) from Equiv.sum_comp e J]
    exact hJ
  have hE' : (∑ i,(E' i).card)+ (literalLostTests test T).card≤D := by
    have hSum : (∑ i,(E' i).card)=(∑ i,(E i).card) := Equiv.sum_comp e (fun i => (E i).card)
    rw [hSum]
    have hx := sum_le_sum (s:=univ) (fun i _=>hE i)
    rw [sum_sheetMarks_card] at hx
    exact (Nat.add_le_add (hx.trans (literalSheet_auxCount test T)) (literalLostTests_card test T)).trans hAux
  have hr : (sheetVertices (literalSheet test T)).image (literalLabel test T)=V := by
    have h := literalSheet_projected_roles test T (id : Fin n→Fin n)
    change (sheetVertices (literalSheet test T)).image (literalLabel test T)=univ.image
      (fun v : Sigma T.Vertex=>T.lab v.1 v.2) at h
    rw [h]
    ext v
    change v∈univ.image (fun u : Sigma T.Vertex=>T.lab u.1 u.2) ↔ v∈(↑V : Set (Fin n))
    rw [← hRange]
    constructor
    · intro hv
      obtain ⟨a,_,ha⟩ := mem_image.mp hv
      exact ⟨a,ha⟩
    · rintro ⟨a,ha⟩
      exact mem_image.mpr ⟨a,mem_univ _,ha⟩
  have hLabels' : ∀ v:Fin n,v∈V↔∃ i a,labels' i a=v := by
    intro v
    rw [← hr,hLabels]
    constructor
    · rintro ⟨i,a,ha⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,a,ha⟩
    · rintro ⟨i,a,ha⟩
      exact ⟨e i,a,ha⟩
  have hDecode' : literalTestSupport test=literalLostTests test T ∪
      univ.biUnion (fun i : Fin m => (chartTriangles (C' i) \ E' i).image (fun f=>f.image (labels' i))) := by
    rw [hDecode]
    congr 1
    ext f
    simp only [mem_biUnion,mem_univ,true_and]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := h
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
  have hL : ∀ f∈literalLostTests test T,f.card=3 ∧ ∀ v∈f,v∈V := by
    intro f hf
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    exact ⟨(hTest a).1,fun v hv=>(hTest a).2 hv⟩
  have hm : m≤D := by simpa only [m,← Nat.card_eq_fintype_card] using hI
  have h3 (i : Fin m) : 3≤q' i := by
    have h := (C' i).val.out.rooted.root_card
    have hle := Finset.card_le_univ (C' i).val.out.rooted.root
    rw [h,Fintype.card_fin] at hle
    exact hle
  exact bounded_marked_atlas_of_catalogue q' J' C' labels' E' (literalLostTests test T) _
    V hDecode' hLabels' rfl hL hm (hV'.trans_le hV) (by rw [hV']; exact hRep) hJ' hE' h3
end
end RandomThresholds
