import RandomThresholds.PruningBaseConnectorCost
import RandomThresholds.PruningChartRootWord

/-! Actual local permitted caps are precisely bounded null loops
in the chart. In particular their nullity survives mapping the
chart into the ambient complex. -/
namespace RandomThresholds
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace LocalGlobal.PathCost
variable {ι : Type} {K : AbstractSimplicialComplex ι}
theorem homotopic {a b : ι} {p q : K.EdgePath a b} {n : ℕ}
    (h : PathCost n p q) : K.EdgePathHomotopic p q := by
  obtain ⟨k,hk,h⟩ := h
  clear hk
  induction h with
  | zero => exact .refl _
  | succ _ hs ih => exact .tail ih hs
end LocalGlobal.PathCost

namespace TriComplex
variable {V E F : Type} (X : TriComplex V E F)
variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

theorem null_of_liftClass {c : Cell V E F} (p : X.barycentric.EdgePath c c)
    (h : X.liftClass p = WordClass.id (X.anchor c)) :
    EdgePathGroup.mk p = 1 := by
  obtain ⟨w,hw,hlen,hclass,H⟩ := Pruning.base_path_connector_cost X p
  have hrel : X.PathRel (X.anchor c) (X.anchor c) w [] :=
    WordClass.eq_of_mk hw (.nil _) (hclass.trans h)
  have hb := X.baryClass_pathRel hrel
  rw [X.baryClass_nil] at hb
  have he := EdgePathClass.sound H.homotopic
  rw [← EdgePathClass.comp_mk,← EdgePathClass.comp_mk] at he
  change (EdgePathClass.mk p).comp (EdgePathClass.mk (Pruning.anchorConnector X c)) =
    (EdgePathClass.mk (Pruning.anchorConnector X c)).comp (X.baryClass hw) at he
  rw [hb,EdgePathClass.comp_id] at he
  have hcan := congrArg (fun u => u.comp (EdgePathClass.mk (Pruning.anchorConnector X c)).inv) he
  rw [EdgePathClass.comp_assoc,EdgePathClass.comp_inv,EdgePathClass.comp_id] at hcan
  exact hcan

theorem liftClass_null_iff {c : Cell V E F} (p : X.barycentric.EdgePath c c) :
    X.liftClass p = WordClass.id (X.anchor c) ↔ EdgePathGroup.mk p = 1 := by
  constructor
  · exact X.null_of_liftClass p
  · intro h
    have hh : X.barycentric.EdgePathHomotopic p (.nil : X.barycentric.EdgePath c c) :=
      EdgePathClass.exact (by rw [← EdgePathGroup.mk_def,← EdgePathGroup.mk_def,EdgePathGroup.mk_nil,h])
    exact (X.liftClass_homotopic hh).trans (X.liftClass_nil c)

end TriComplex

namespace Pruning.CappedDiskChart
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable {d : WeakDrawnDisk γ} {C : ℕ} (B : CappedDiskChart X d C)

theorem localCapPred_iff (c : CapIndex B.BaryChart) :
    B.localCapPred c ↔ shortNullCap r c := by
  exact and_congr_right fun _ => (X.vertexChart B.support).liftClass_null_iff c.circle.edgeLoop

def mapLocalCap (c : B.LocalCap) : OriginalCap (X:=X) (r:=r) := by
  let g := X.vertexChartMap B.support
  refine ⟨⟨c.val.b,g.baryCircle c.val.circle⟩,c.property.1,?_⟩
  have hc := c.property.2
  have hn := g.baryCircle_class c.val.circle
  rw [hc,VertexWordMorphism.mapClass_id] at hn
  have ha := g.baryCell_anchor (c.val.circle.vertex 0)
  have haux {x y : V} (h : x=y) :
      HEq (WordClass.id (X:=X) x) (WordClass.id (X:=X) y) := by subst y; rfl
  exact X.null_of_liftClass _ (eq_of_heq (hn.symm.trans (haux ha)))

@[simp] theorem mapLocalCap_localCap (c : OriginalCap (X:=X) (r:=r))
    (hc : c ∈ touchedCaps d) : B.mapLocalCap (B.localCap c hc)=c := by
  apply Subtype.ext
  change (⟨c.val.b,(X.vertexChartMap B.support).baryCircle
    (chartCircle X c.val B.support (B.rim c hc))⟩ : CapIndex X.barycentric) = c.val
  rw [chartCircle_eq_original]

def backVertex : MultiCapVertex B.localCapPred → MultiCapVertex (shortNullCap (K:=X.barycentric) r)
  | .inl x => .inl (X.chartCellLabel B.support x)
  | .inr ⟨c,i⟩ => .inr ⟨B.mapLocalCap c,i⟩

theorem backVertex_restricted (v : Fin d.domain.n) :
    B.backVertex (B.restrictedVertex v) = d.vertexMap v := by
  cases H : d.vertexMap v with
  | inl x =>
    rw [B.restrictedVertex_base v x H]
    exact congrArg Sum.inl (X.chartCell_label _ _ _)
  | inr x =>
    rw [B.restrictedVertex_cap v x.1 x.2 H]
    unfold backVertex
    have he := B.mapLocalCap_localCap x.1 (touchedCaps_mem d v x.1 x.2 H)
    have haux (c' : OriginalCap (X:=X) (r:=r)) (he : c'=x.1) :
        ∀ i : Fin (c'.val.b+3) ⊕ PUnit.{1},
          i ≍ x.2 → (Sum.inr ⟨c',i⟩ : MultiCapVertex (shortNullCap (K:=X.barycentric) r)) = Sum.inr x := by
      subst c'
      intro i hi
      have hi' := eq_of_heq hi
      subst i
      rfl
    exact haux _ he x.2 HEq.rfl


/-- Every face of the local cap target maps to a genuine ambient
face, with the original cap parameterization retained. -/
theorem backVertex_simplicial :
    IsSimplicialVertexMap (multiCapComplex B.localCapPred)
      (multiCapComplex (shortNullCap (K:=X.barycentric) r)) B.backVertex := by
  classical
  letI : DecidableEq (MultiCapVertex B.localCapPred) := Classical.decEq _
  letI : DecidableEq (MultiCapVertex (shortNullCap (K:=X.barycentric) r)) := Classical.decEq _
  intro s hs
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · have hu' := X.chartLabel_face B.support u hu
    obtain ⟨z,hz,hm⟩ := multiCap_base_simplicial (shortNullCap (K:=X.barycentric) r)
      (u.image (X.chartCellLabel B.support)) hu'
    refine ⟨z,hz,?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hst hv)
    exact hm _ (mem_image_of_mem _ hx)
  · obtain ⟨z,hz,hm⟩ := multiCap_map_simplicial (shortNullCap (K:=X.barycentric) r)
      (B.mapLocalCap c) u hu
    refine ⟨z,hz,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hst hv)
    have H : B.backVertex (multiCapMap B.localCapPred c j) =
        multiCapMap (shortNullCap (K:=X.barycentric) r) (B.mapLocalCap c) j := by
      cases h : capDomainLabel c.val.b j with
      | inl i =>
        simp only [multiCapMap,Function.comp_apply,h,Sum.elim_inl,backVertex,mapLocalCap]
        apply congrArg Sum.inl
        change X.chartCellLabel B.support (c.val.circle.vertex i) = (X.vertexChartMap B.support).baryCell (c.val.circle.vertex i)
        cases c.val.circle.vertex i <;> rfl
      | inr i => simp [multiCapMap,h,backVertex,mapLocalCap]
    rw [H]
    exact hm _ hj

#print axioms backVertex_simplicial
#print axioms localCapPred_iff
#print axioms mapLocalCap_localCap
#print axioms backVertex_restricted
end Pruning.CappedDiskChart
end
end RandomThresholds
