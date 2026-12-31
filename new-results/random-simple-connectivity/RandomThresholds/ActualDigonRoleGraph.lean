import RandomThresholds.ActualDigonEndpoint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds.TriComplex
variable {V E F C : Type} (X : TriComplex V E F) (cls : V → C) [LinearOrder C]
variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- The exact set of distinct original labels appearing in selected
crossing edge roles. -/
def roleLabels (S : Set (X.FoldedEdge cls)) : Set V :=
  Set.range (fun v : X.rolesAbove cls S × Bool => X.crossEndpoint cls v.1.val v.2)

def digonInternalIndex (g : X.DigonTest cls) : Fin 3 :=
  Classical.choose (X.digon_unique_internal cls g).exists

theorem digonInternalIndex_spec (g : X.DigonTest cls) :
    cls (X.start (X.boundary g.val (X.digonInternalIndex cls g)))=
      cls (X.finish (X.boundary g.val (X.digonInternalIndex cls g))) :=
  Classical.choose_spec (X.digon_unique_internal cls g).exists

theorem digonInternalIndex_unique (g : X.DigonTest cls) (k : Fin 3)
    (hk : cls (X.start (X.boundary g.val k))=cls (X.finish (X.boundary g.val k))) :
    k=X.digonInternalIndex cls g := by
  obtain ⟨j,hj,huniq⟩ := X.digon_unique_internal cls g
  exact (huniq k hk).trans (huniq _ (X.digonInternalIndex_spec cls g)).symm

theorem selected_digon_corner_mem_roleLabels (S : Set (X.FoldedEdge cls))
    (g : X.testsAbove cls S) (t : Fin 3) :
    X.start (X.boundary g.val.val t)∈X.roleLabels cls S := by
  have ha := (X.testsAbove_endpoints cls S) g.val g.property
  rcases X.digon_corner_crossEndpoint cls (X.digonTest_witness cls g.val) t with ⟨b,hb⟩|⟨b,hb⟩
  · exact ⟨(⟨_,ha.1⟩,b),hb⟩
  · exact ⟨(⟨_,ha.2⟩,b),hb⟩

/-- Exactly one edge between actual original labels is charged to each
retained digon test, namely its internal side. -/
def digonRoleGraph (S : Set (X.FoldedEdge cls)) (D : Finset (X.DigonTest cls))
    (hD : ∀ g∈D,g∈X.testsAbove cls S) :
    TriComplex (X.roleLabels cls S) D PEmpty.{1} where
  endpoint g b := ⟨
    if b then X.finish (X.boundary g.val.val (X.digonInternalIndex cls g.val))
      else X.start (X.boundary g.val.val (X.digonInternalIndex cls g.val)),
    by cases b
       · exact X.selected_digon_corner_mem_roleLabels cls S ⟨g.val,hD g.val g.property⟩ _
       · simp only [ite_true]
         rw [X.finish_boundary_cycle]
         exact X.selected_digon_corner_mem_roleLabels cls S ⟨g.val,hD g.val g.property⟩ _⟩
  endpoint_ne g h := X.start_ne_finish _ (congrArg Subtype.val h)
  boundary f := f.elim
  cyclic f := f.elim
  edge_inj f := f.elim
  corner_inj f := f.elim

/-- Components of the actual-label graph, with a total optional map on
the original ambient vertex type. -/
def digonRoleMap (S : Set (X.FoldedEdge cls)) (D : Finset (X.DigonTest cls))
    (hD : ∀ g∈D,g∈X.testsAbove cls S) (v : V) :
    Option (X.digonRoleGraph cls S D hD).GraphClass :=
  if h : v∈X.roleLabels cls S then some ((X.digonRoleGraph cls S D hD).graphClass ⟨v,h⟩)
  else none

theorem digonRoleMap_internal (S : Set (X.FoldedEdge cls)) (D : Finset (X.DigonTest cls))
    (hD : ∀ g∈D,g∈X.testsAbove cls S) (g : D) (k : Fin 3)
    (hk : cls (X.start (X.boundary g.val.val k))=cls (X.finish (X.boundary g.val.val k))) :
    X.digonRoleMap cls S D hD (X.start (X.boundary g.val.val k)) =
      X.digonRoleMap cls S D hD (X.finish (X.boundary g.val.val k)) := by
  rw [X.digonInternalIndex_unique cls g.val k hk]
  let G := X.digonRoleGraph cls S D hD
  have h1 := (G.endpoint g false).property
  have h2 := (G.endpoint g true).property
  exact (by
    change X.digonRoleMap cls S D hD (G.endpoint g false).val =
      X.digonRoleMap cls S D hD (G.endpoint g true).val
    simp [digonRoleMap,h1,h2]
    exact G.graphClass_edge g)

theorem digonRoleMap_selected_test (S : Set (X.FoldedEdge cls)) (D : Finset (X.DigonTest cls))
    (hD : ∀ g∈D,g∈X.testsAbove cls S) (g : D) (t : Bool) :
    X.digonRoleMap cls S D hD (X.crossEndpoint cls (X.digonTestFirst cls g.val) t) =
      X.digonRoleMap cls S D hD (X.crossEndpoint cls (X.digonTestSecond cls g.val) t) :=
  X.digonWitness_map_eq cls _ (X.digonTest_witness cls g.val)
    (fun k hk => X.digonRoleMap_internal cls S D hD g k hk) t

/-- Genuine selected forest paths propagate the aligned role component,
not just the original endpoint-class label. -/
theorem digonRoleMap_folded_eq (S : Set (X.FoldedEdge cls)) (D : Finset (X.DigonTest cls))
    (hD : ∀ g∈D,g∈X.testsAbove cls S)
    {κ : Type} (a : κ → X.testsAbove cls S) (ha : ∀ k,(a k).val∈D)
    (hf : ∀ u v : X.rolesAbove cls S,
      ((X.relevantDigonTestGraph cls (X.rolesAbove cls S) (X.testsAbove cls S)
        (X.testsAbove_endpoints cls S)).graphSelect a).graphSetoid.r u v ↔
        X.foldEdge cls u.val=X.foldEdge cls v.val)
    (u v : X.rolesAbove cls S) (huv : X.foldEdge cls u.val=X.foldEdge cls v.val) (t : Bool) :
    X.digonRoleMap cls S D hD (X.crossEndpoint cls u.val t) =
      X.digonRoleMap cls S D hD (X.crossEndpoint cls v.val t) := by
  let H := (X.relevantDigonTestGraph cls (X.rolesAbove cls S) (X.testsAbove cls S)
        (X.testsAbove_endpoints cls S)).graphSelect a
  have hr : H.graphSetoid.r u v := (hf u v).mpr huv
  induction hr with
  | rel u v h =>
    obtain ⟨k,hu,hv⟩ := h
    have hu' : X.digonTestFirst cls (a k).val=u.val := congrArg Subtype.val hu
    have hv' : X.digonTestSecond cls (a k).val=v.val := congrArg Subtype.val hv
    rw [← hu',← hv']
    exact X.digonRoleMap_selected_test cls S D hD ⟨(a k).val,ha k⟩ t
  | refl => rfl
  | symm u v h ih => exact (ih ((hf u v).mp h)).symm
  | trans u v w h1 h2 ih₁ ih₂ => exact (ih₁ ((hf u v).mp h1)).trans (ih₂ ((hf v w).mp h2))

end RandomThresholds.TriComplex

