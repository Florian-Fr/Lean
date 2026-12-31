import RandomThresholds.LocalGlobalWitnessChart

/-! The chart-to-ambient map sends its permitted local caps only to
the witnessed ambient family. This uses compression inside the
already small chart, not compression of its image's global
nullity. The map returns exactly the original drawn vertex labels. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex RandomThresholds.Pruning Finset
noncomputable section
set_option linter.unusedSectionVars false

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F} {r C M b : ℕ}
local notation "S" => WitnessedCap X r C
local notation "T" => shortNullCap (K:=X.barycentric) r
variable {γ : WeakDrawnCircle (multiCapComplex (WitnessedCap X r C)) b}
variable (d : WeakDrawnDisk γ) (B : CappedDiskChart X (witnessedOldDisk d) C)
variable (compress : LocalShortWordCompression X r M C) (hB : B.support.card≤M)

def witnessBackIndex (c : B.LocalCap) : {c : CapIndex X.barycentric // S c} :=
  ⟨(B.mapLocalCap c).val,localCap_to_witnessed X compress B.support hB c.val ((B.localCapPred_iff c.val).mp c.property)⟩

def witnessBackVertex : MultiCapVertex B.localCapPred → MultiCapVertex S
  | .inl x => .inl (X.chartCellLabel B.support x)
  | .inr ⟨c,i⟩ => .inr ⟨witnessBackIndex d B compress hB c,i⟩

theorem witnessBack_old (v : MultiCapVertex B.localCapPred) :
    includeCapVertex (witnessedInclusion (X:=X) (r:=r) (C:=C))
      (witnessBackVertex d B compress hB v)=B.backVertex v := by
  cases v <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem witnessBack_restricted (v : Fin d.domain.n) :
    witnessBackVertex d B compress hB (B.restrictedVertex v)=d.vertexMap v := by
  apply includeCapVertex_injective (witnessedInclusion (X:=X) (r:=r) (C:=C))
  rw [witnessBack_old d B compress hB,B.backVertex_restricted]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem witnessBackVertex_simplicial :
    IsSimplicialVertexMap (multiCapComplex B.localCapPred) (multiCapComplex S) (witnessBackVertex d B compress hB) := by
  classical
  let : DecidableEq (MultiCapVertex B.localCapPred) := Classical.decEq _
  intro s hs
  obtain ⟨_,t,ht,hst⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · have hu' := X.chartLabel_face B.support u hu
    obtain ⟨z,hz,hm⟩ := multiCap_base_simplicial S (u.image (X.chartCellLabel B.support)) hu'
    refine ⟨z,hz,?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hst hv)
    exact hm _ (mem_image_of_mem _ hx)
  · obtain ⟨z,hz,hm⟩ := multiCap_map_simplicial S (witnessBackIndex d B compress hB c) u hu
    refine ⟨z,hz,?_⟩
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp (hst hv)
    have H : witnessBackVertex d B compress hB (multiCapMap B.localCapPred c j) =
        multiCapMap S (witnessBackIndex d B compress hB c) j := by
      cases h : capDomainLabel c.val.b j with
      | inl i =>
        simp only [multiCapMap,Function.comp_apply,h,Sum.elim_inl,witnessBackVertex,witnessBackIndex,CappedDiskChart.mapLocalCap]
        apply congrArg Sum.inl
        change X.chartCellLabel B.support (c.val.circle.vertex i) = (X.vertexChartMap B.support).baryCell (c.val.circle.vertex i)
        cases c.val.circle.vertex i <;> rfl
      | inr i => simp [multiCapMap,h,witnessBackVertex,witnessBackIndex,CappedDiskChart.mapLocalCap]
    rw [H]
    exact hm _ hj

theorem witnessBack_boundary :
    B.restrictedCircle.word.map (witnessBackVertex d B compress hB)=γ.word := by
  rw [WeakDrawnCircle.word,List.map_ofFn,WeakDrawnCircle.word]
  congr 1
  funext i
  exact (witnessBack_restricted d B compress hB (d.domain.boundaryVertex i)).trans (d.boundary_agrees i)

end
end RandomThresholds.LocalGlobal
