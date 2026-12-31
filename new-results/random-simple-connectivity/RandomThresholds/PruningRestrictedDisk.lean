import RandomThresholds.PruningCapChartAssembly
import RandomThresholds.LocalGlobalCapAnchor

/-! Relabel a genuine finite drawn disk in the full cap target into
the corresponding cap target of one bounded actual induced chart.
No simplex or boundary is identified by endpoint pairs. -/
namespace RandomThresholds.Pruning
open Finset TopComb AbstractSimplicialComplex TriComplex LocalGlobal
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
variable {X : TriComplex V E F}
variable {r b : ℕ}
variable {γ : WeakDrawnCircle (multiCapComplex (shortNullCap (K:=X.barycentric) r)) b}
variable {d : WeakDrawnDisk γ} {C : ℕ}
variable (B : CappedDiskChart X d C)
namespace CappedDiskChart

abbrev BaryChart := (X.vertexChart B.support).barycentric

def localCapPred (c : CapIndex B.BaryChart) : Prop :=
  c.b+3 ≤ r ∧ (X.vertexChart B.support).liftClass c.circle.edgeLoop =
    WordClass.id ((X.vertexChart B.support).anchor (c.circle.vertex 0))

abbrev OriginalCap := {c : CapIndex X.barycentric // shortNullCap r c}
abbrev LocalCap := {c : CapIndex B.BaryChart // B.localCapPred c}

def localCap (c : OriginalCap (X:=X) (r:=r)) (hc : c ∈ touchedCaps d) :
    B.LocalCap :=
  ⟨⟨c.val.b,chartCircle X c.val B.support (B.rim c hc)⟩,⟨c.property.1,B.capNull c hc⟩⟩

def restrictedVertex (v : Fin d.domain.n) : MultiCapVertex B.localCapPred :=
  match h : d.vertexMap v with
  | .inl x => .inl (X.chartCell B.support x (B.base x (touchedBase_mem d v x h)))
  | .inr ⟨c,i⟩ => .inr ⟨B.localCap c (touchedCaps_mem d v c i h),i⟩

theorem restrictedVertex_base (v : Fin d.domain.n) (x : Cell V E F)
    (h : d.vertexMap v = Sum.inl x) :
    B.restrictedVertex v = Sum.inl (X.chartCell B.support x (B.base x (touchedBase_mem d v x h))) := by
  unfold restrictedVertex
  split
  · rename_i y hy
    have he := Sum.inl.inj (h.symm.trans hy)
    subst y
    rfl
  · rename_i c i hy
    have hcontr := h.symm.trans hy
    contradiction

theorem restrictedVertex_cap (v : Fin d.domain.n) (c : OriginalCap (X:=X) (r:=r))
    (i : Fin (c.val.b+3) ⊕ PUnit.{1}) (h : d.vertexMap v = Sum.inr ⟨c,i⟩) :
    B.restrictedVertex v = Sum.inr ⟨B.localCap c (touchedCaps_mem d v c i h),i⟩ := by
  unfold restrictedVertex
  split
  · rename_i y hy
    have hcontr := h.symm.trans hy
    contradiction
  · rename_i c' i' hy
    have he := Sum.inr.inj (h.symm.trans hy)
    cases he
    rfl

theorem restrictedVertex_map (v : Fin d.domain.n) (c : OriginalCap (X:=X) (r:=r))
    (hc : c ∈ touchedCaps d) (j : Fin (capDomain c.val.b).n)
    (h : d.vertexMap v = multiCapMap (shortNullCap r) c j) :
    B.restrictedVertex v = multiCapMap B.localCapPred (B.localCap c hc) j := by
  cases H : capDomainLabel c.val.b j with
  | inl i =>
    have hh : d.vertexMap v = Sum.inl (c.val.circle.vertex i) := by
      simpa [multiCapMap,H] using h
    rw [B.restrictedVertex_base v _ hh]
    simp [multiCapMap,H,localCap,chartCircle]
  | inr i =>
    have hh : d.vertexMap v = Sum.inr ⟨c,i⟩ := by
      simpa [multiCapMap,H] using h
    rw [B.restrictedVertex_cap v c i hh]
    simp [multiCapMap,H,localCap]

/-- Faces entirely in the base are mapped to an actual base chart
face, even when their original witness was a cap generator. -/
theorem restricted_base_face (s : Finset (Fin d.domain.n))
    (hs : s ∈ d.domain.complex)
    (hbase : ∀ v ∈ s, ∃ x, d.vertexMap v = Sum.inl x) :
    ∃ t ∈ multiCapComplex B.localCapPred, ∀ v ∈ s, B.restrictedVertex v ∈ t := by
  classical
  have hne : s.Nonempty := (d.domain.complex.isRelLowerSet_faces hs).1
  obtain ⟨t,ht,hm⟩ := d.simplicial s hs
  have hi : s.image d.vertexMap ∈ multiCapComplex (shortNullCap (K:=X.barycentric) r) :=
    ((multiCapComplex (shortNullCap r)).isRelLowerSet_faces ht).2
      (by intro x hx; obtain ⟨v,hv,rfl⟩ := mem_image.mp hx; exact hm _ hv) (hne.image _)
  have hno : ∀ z ∈ s.image d.vertexMap, ¬capIsApex (shortNullCap r) z := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx⟩ := hbase v hv
    rw [hx]
    exact not_capIsApex_bottom _ _
  obtain ⟨u,hu,hu'⟩ := capAnchor_image_face _ hi hno
  let a (v : {v // v ∈ s}) : X.ChartCell B.support :=
    X.chartCell B.support (Classical.choose (hbase v.1 v.2))
      (B.base _ (touchedBase_mem d v.1 _ (Classical.choose_spec (hbase v.1 v.2))))
  let z := s.attach.image a
  have hz : z.Nonempty := by
    obtain ⟨v,hv⟩ := hne
    exact ⟨a ⟨v,hv⟩,mem_image_of_mem _ (mem_attach _ _)⟩
  have hsub : z.image (X.chartCellLabel B.support) ⊆ u := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    rw [show X.chartCellLabel B.support (a v) = Classical.choose (hbase v.1 v.2) from X.chartCell_label _ _ _]
    have h := hu' (d.vertexMap v.1) (mem_image_of_mem _ v.2)
    rw [Classical.choose_spec (hbase v.1 v.2)] at h
    exact h
  have hface : z ∈ B.BaryChart := X.chartBary_face B.support z
    ((X.barycentric.isRelLowerSet_faces hu).2 hsub (hz.image _))
  obtain ⟨t',ht',hm'⟩ := multiCap_base_simplicial B.localCapPred z hface
  refine ⟨t',ht',?_⟩
  intro v hv
  rw [B.restrictedVertex_base v _ (Classical.choose_spec (hbase v hv))]
  exact hm' (a ⟨v,hv⟩) (mem_image_of_mem _ (mem_attach _ _))

theorem restrictedVertex_simplicial :
    IsSimplicialVertexMap d.domain.complex (multiCapComplex B.localCapPred) B.restrictedVertex := by
  classical
  letI : DecidableEq (MultiCapVertex (shortNullCap (K:=X.barycentric) r)) := Classical.decEq _
  intro s hs
  by_cases hbase : ∀ v ∈ s, ∃ x, d.vertexMap v = Sum.inl x
  · exact B.restricted_base_face s hs hbase
  · push Not at hbase
    obtain ⟨v,hv,hn⟩ := hbase
    have hone : ∃ c : OriginalCap (X:=X) (r:=r), ∃ i, d.vertexMap v = Sum.inr ⟨c,i⟩ := by
      cases h : d.vertexMap v with
      | inl x => exact (hn x h).elim
      | inr x => exact ⟨x.1,x.2,rfl⟩
    obtain ⟨c,i,hci⟩ := hone
    have hne : s.Nonempty := ⟨v,hv⟩
    obtain ⟨t,ht,hm⟩ := d.simplicial s hs
    obtain ⟨_,u,hu,htu⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp ht
    have hmem : d.vertexMap v ∈ u := htu (hm _ hv)
    rcases hu with ⟨z,hz,he⟩|⟨c',z,hz,he⟩
    · rw [he,hci] at hmem
      obtain ⟨x,_,hx⟩ := mem_image.mp hmem
      contradiction
    · have hcc : c'=c := by
        rw [he,hci] at hmem
        obtain ⟨j,_,hj⟩ := mem_image.mp hmem
        cases hlabel : capDomainLabel c'.val.b j with
        | inl x => simp [multiCapMap,hlabel] at hj
        | inr x =>
          have hh : (Sum.inr ⟨c',x⟩ : MultiCapVertex (shortNullCap (K:=X.barycentric) r)) = Sum.inr ⟨c,i⟩ := by
            simpa [multiCapMap,hlabel] using hj
          have heq := Sum.inr.inj hh
          exact congrArg Sigma.fst heq
      subst c'
      have hc := touchedCaps_mem d v c i hci
      obtain ⟨L,hL,hmap⟩ := multiCap_map_simplicial B.localCapPred (B.localCap c hc) z hz
      refine ⟨L,hL,?_⟩
      intro x hx
      have hx' := htu (hm x hx)
      rw [he] at hx'
      obtain ⟨j,hj,heq⟩ := mem_image.mp hx'
      rw [B.restrictedVertex_map x c hc j heq.symm]
      exact hmap j hj

#print axioms restrictedVertex_simplicial
end CappedDiskChart
end
end RandomThresholds.Pruning
