import RandomThresholds.PruningGraphIncidence

/-! Exact retrieval of the actual oriented connector from every genuine
incidence-lift label. This bridges the abstract tree and the assembled
cell cover without inventing parallel edge identifications. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

abbrev ActualConnector := GAGroup (J := J) V E F X a × (BaseTreeEdge A ⊕ J)

def connectorDart (k : ActualConnector (J := J) V E F X a A) (b : Bool) :
    Dart (GAEdge (J := J) V E F X a A) := ((k.1,.inr k.2),b)

theorem inverseWord_inv_prod (w : GraphWord (J := J) (blockGroup V E F X a)) :
    inverseWord V E F X a w.prod⁻¹ = w := by
  apply (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))).symm.injective
  change (inverseWord V E F X a w.prod⁻¹).prod = w.prod
  rw [inverseWord_prod,inv_inv]

/-- Connector attached to a base spanning-tree edge at a specified
genuine group word, or to the source word of a directed chord. -/
noncomputable def retrieveConnector :
    IncidenceLift (J := J) (blockGroup V E F X a) A →
      ActualConnector (J := J) V E F X a A × Bool
  | .base w i k h =>
    if hlt : i < k then ⟨⟨w.prod⁻¹,.inl ⟨(i,k),h,hlt⟩⟩,false⟩
    else ⟨⟨w.prod⁻¹,.inl ⟨(k,i),h.symm,lt_of_le_of_ne (le_of_not_gt hlt) h.ne.symm⟩⟩,true⟩
  | .forward w _ j _ => ⟨⟨w.prod⁻¹,.inr j⟩,false⟩
  | .backward w _ j _ => ⟨⟨w.prod⁻¹,.inr j⟩,true⟩

noncomputable def retrieveDart (l : IncidenceLift (J := J) (blockGroup V E F X a) A) :
    Dart (GAEdge (J := J) V E F X a A) :=
  connectorDart V E F X a A (retrieveConnector V E F X a A l).1
    (retrieveConnector V E F X a A l).2

theorem retrieve_base (w : GraphWord (J := J) (blockGroup V E F X a)) (i k : I)
    (h : A.Adj i k) :
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start
      (retrieveDart V E F X a A (.base w i k h))) = vertexCosetOf _ w i ∧
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish
      (retrieveDart V E F X a A (.base w i k h))) = vertexCosetOf _ w k := by
  by_cases hlt : i < k
  · simp only [retrieveDart,retrieveConnector,dite_eq_left hlt,connectorDart]
    change vertexCosetOf _ (inverseWord V E F X a w.prod⁻¹) i = _ ∧
      vertexCosetOf _ (inverseWord V E F X a (w.prod⁻¹ * 1)) k = _
    simp [inverseWord_inv_prod]
  · simp only [retrieveDart,retrieveConnector,dite_eq_right hlt,connectorDart]
    change vertexCosetOf _ (inverseWord V E F X a (w.prod⁻¹ * 1)) i = _ ∧
      vertexCosetOf _ (inverseWord V E F X a w.prod⁻¹) k = _
    simp [inverseWord_inv_prod]

theorem inverseWord_chord (w z : GraphWord (J := J) (blockGroup V E F X a)) (j : J)
    (hm : z.prod = of (M := graphFactors (J := J) (blockGroup V E F X a))
      (chordGenerator (blockGroup V E F X a) j) * w.prod) :
      inverseWord V E F X a (w.prod⁻¹ *
        (of (M := graphFactors (J := J) (blockGroup V E F X a))
        (chordGenerator (blockGroup V E F X a) j))⁻¹) = z := by
  apply (Word.equiv (M := graphFactors (J := J) (blockGroup V E F X a))).symm.injective
  change (inverseWord V E F X a _).prod = z.prod
  rw [inverseWord_prod,mul_inv_rev,inv_inv,inv_inv,hm]

/-- The real retrieved cover edge has exactly the prescribed developed
incidence endpoints. -/
theorem retrieve_endpoints (l : IncidenceLift (J := J) (blockGroup V E F X a) A) :
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start
      (retrieveDart V E F X a A l)) = l.start src dst ∧
    graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish
      (retrieveDart V E F X a A l)) = l.finish src dst := by
  cases l with
  | base w i k h => exact retrieve_base V E F X a p A src dst P w i k h
  | forward w z j h =>
    change vertexCosetOf _ (inverseWord V E F X a w.prod⁻¹) (src j) = _ ∧
      vertexCosetOf _ (inverseWord V E F X a (w.prod⁻¹ * (of (M := graphFactors (J := J) (blockGroup V E F X a)) (chordGenerator (blockGroup V E F X a) j))⁻¹)) (dst j) = _
    rw [inverseWord_inv_prod, inverseWord_chord V E F X a w z j h]
    exact ⟨rfl,rfl⟩
  | backward w z j h =>
    change vertexCosetOf _ (inverseWord V E F X a (w.prod⁻¹ * (of (M := graphFactors (J := J) (blockGroup V E F X a)) (chordGenerator (blockGroup V E F X a) j))⁻¹)) (dst j) = _ ∧
      vertexCosetOf _ (inverseWord V E F X a w.prod⁻¹) (src j) = _
    rw [inverseWord_inv_prod,inverseWord_chord V E F X a w z j h]
    exact ⟨rfl,rfl⟩

/-- Every edge of the algebraically developed tree is genuinely
represented by an oriented edge in the actual assembly cover. -/
theorem graph_incidence_edge_lifts (hA : A.IsTree)
    {x y : VertexCoset (J := J) (blockGroup V E F X a)}
    (hxy : (incidenceDevelopment _ A src dst).Adj x y) :
    ∃ (k : ActualConnector (J := J) V E F X a A) (b : Bool),
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).start
        (connectorDart V E F X a A k b)) = x ∧
      graphComponent V E F X a ((graphAssemblyCover V E F X a p A src dst P).finish
        (connectorDart V E F X a A k b)) = y := by
  obtain ⟨l,hl,_⟩ := incidenceDevelopment_existsUnique_lift (M := blockGroup V E F X a) (A := A) src dst hA hxy
  have he := retrieve_endpoints V E F X a p A src dst P l
  exact ⟨(retrieveConnector V E F X a A l).1,(retrieveConnector V E F X a A l).2,
    he.1.trans hl.1,he.2.trans hl.2⟩

#print axioms retrieveConnector
#print axioms retrieve_endpoints
#print axioms graph_incidence_edge_lifts

end RandomThresholds.Pruning
