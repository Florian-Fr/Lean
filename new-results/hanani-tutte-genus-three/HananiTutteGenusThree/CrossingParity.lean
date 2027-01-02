import HananiTutteGenusThree.CrossingGeometry

namespace HananiTutteGenusThree.Planarization

open HananiTutteGenusThree.Ribbon
open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex Set

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def IndependentNat (a b : Nat) : Prop :=
  let e := ag originalEdges a
  let f := ag originalEdges b
  e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2
instance (a b : Nat) : Decidable (IndependentNat a b) := by unfold IndependentNat; infer_instance

def Independent (a b : Fin 12) : Prop := IndependentNat a.val b.val

theorem independent_ne {a b : Fin 12} (h : Independent a b) : a≠b := by
  intro he
  subst b
  exact h.1 rfl

def EndpointProps (c v : Nat) : Prop :=
  incidentColor v c=true ↔ v=(ag originalEdges c).1 ∨ v=(ag originalEdges c).2
instance (c v : Nat) : Decidable (EndpointProps c v) := by unfold EndpointProps; infer_instance

theorem endpoint_incident (c v : Nat) (hc:c<12) (hv:v<5) : EndpointProps c v := by
  have h : checkRange 0 12 (fun c => checkRange 0 5 (fun v => decide (EndpointProps c v)))=true := by decide
  exact of_decide_eq_true (checkRange_sound (checkRange_sound h (by omega) (by omega)) (by omega) (by omega))

def OddPairProps (a b : Nat) : Prop :=
  IndependentNat a b → ([2,54,106] : List Nat).contains (pairIndex a b)=false
instance (a b : Nat) : Decidable (OddPairProps a b) := by unfold OddPairProps; infer_instance

theorem independent_not_odd (a b : Fin 12) (h : Independent a b) :
    ([2,54,106] : List Nat).contains (pairIndex a.val b.val)=false := by
  have hh : checkRange 0 12 (fun a => checkRange 0 12 (fun b => decide (OddPairProps a b)))=true := by decide
  have hp : OddPairProps a.val b.val :=
    of_decide_eq_true (checkRange_sound (checkRange_sound hh (by omega) (by omega)) (by omega) (by omega))
  exact hp h

theorem dartColorBound (d : Nat) (hd:d<1228) : color d<12 := by
  have h := edgeCheck_valid (d/2) (by omega)
  simp only [edgeCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.2.2.2.1

theorem pairIndex_bound {a b : Nat} (ha:a<12) (hb:b<12) : pairIndex a b<144 := by
  unfold pairIndex
  by_cases h:a≤b <;> simp [Nat.min_def,Nat.max_def,h] <;> omega

theorem pairIndex_eq_unordered {a b c d : Nat} (ha:a<12) (hb:b<12) (hc:c<12) (hd:d<12)
    (h : pairIndex a b=pairIndex c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  unfold pairIndex at h
  by_cases h1:a≤b <;> by_cases h2:c≤d <;>
    simp [Nat.min_def,Nat.max_def,h1,h2] at h <;> omega

theorem pairIndex_comm (a b : Nat) : pairIndex a b=pairIndex b a := by
  simp [pairIndex,min_comm,max_comm]

theorem groupProps (k : Nat) (hk:k<144) :
    (row crossingGroups k).Nodup ∧
    (((row crossingGroups k).length%2==1)=([2,54,106] : List Nat).contains k) ∧
    ∀ v ∈ row crossingGroups k, 5≤v ∧ v<306 ∧ actualPair v=k := by
  have hh := groupCheck_valid k hk
  simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,List.mem_range] at hh
  refine ⟨hh.1.1,hh.1.2,?_⟩
  intro v hv
  obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.1 hv
  have h := hh.2 j hj
  have hlg : lg (row crossingGroups k) j=v := by
    unfold lg
    rw [List.getElem?_eq_getElem hj]
    exact hget
  rw [hlg] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.2⟩

theorem incident_pair_group (c c' : Fin 12) (hne:c≠c') (v : V) (hv:5≤v.val) :
    (incidentColor v.val c.val=true ∧ incidentColor v.val c'.val=true) ↔
      v.val ∈ row crossingGroups (pairIndex c.val c'.val) := by
  let a := color (lg (row rotations v.val) 0)
  let b := color (lg (row rotations v.val) 1)
  have hvR := crossingLocalProps v.val v.isLt hv
  have hloc := localColorProps c.val v.val c.isLt v.isLt hv
  have hloc' := localColorProps c'.val v.val c'.isLt v.isLt hv
  change (incidentColor v.val c.val=true ↔ c.val=a ∨ c.val=b) at hloc
  change (incidentColor v.val c'.val=true ↔ c'.val=a ∨ c'.val=b) at hloc'
  constructor
  · rintro ⟨h,h'⟩
    have hp : pairIndex c.val c'.val=pairIndex a b := by
      rcases hloc.1 h with he|he <;> rcases hloc'.1 h' with he'|he'
      · exact False.elim (hne (Fin.ext (he.trans he'.symm)))
      · rw [he,he']
      · rw [he,he',pairIndex_comm]
      · exact False.elim (hne (Fin.ext (he.trans he'.symm)))
    rw [hp]
    exact List.contains_iff_mem.1 hvR.2.2.2.2
  · intro h
    obtain ⟨_,_,hp⟩ := (groupProps (pairIndex c.val c'.val) (pairIndex_bound c.isLt c'.isLt)).2.2 v.val h
    change pairIndex a b=pairIndex c.val c'.val at hp
    have hr := (vertexRowProps v.val v.isLt).2
    have h0 : 0<(row rotations v.val).length := by rw [hvR.1]; decide
    have h1 : 1<(row rotations v.val).length := by rw [hvR.1]; decide
    have ha : a<12 := dartColorBound _ (hr 0 h0).1
    have hb : b<12 := dartColorBound _ (hr 1 h1).1
    rcases pairIndex_eq_unordered ha hb c.isLt c'.isLt hp with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact ⟨hloc.2 (.inl h1.symm),hloc'.2 (.inr h2.symm)⟩
    · exact ⟨hloc.2 (.inr h2.symm),hloc'.2 (.inl h1.symm)⟩

/-- For independent edges no intersection can be an original endpoint. -/
theorem independent_no_endpoint (c c' : Fin 12) (h : Independent c c') (v : V)
    (h1 : incidentColor v.val c.val=true) (h2 : incidentColor v.val c'.val=true) :
    5≤v.val := by
  by_contra! hv
  have e := (endpoint_incident c.val v.val c.isLt hv).1 h1
  have e' := (endpoint_incident c'.val v.val c'.isLt hv).1 h2
  rcases e with e|e <;> rcases e' with e'|e'
  · exact h.1 (e.symm.trans e')
  · exact h.2.1 (e.symm.trans e')
  · exact h.2.2.1 (e.symm.trans e')
  · exact h.2.2.2 (e.symm.trans e')

/-- The intersection of two independent actual colored arcs is exactly the set of
certified proper crossing points, with no hidden endpoints or additional intersections. -/
theorem independent_intersections (c c' : Fin 12) (h : Independent c c') :
    range (colorArc c) ∩ range (colorArc c') =
      vertexSite '' {v : V | v.val∈row crossingGroups (pairIndex c.val c'.val)} := by
  rw [common_points_exact c c' (independent_ne h)]
  congr 1
  ext v
  constructor
  · rintro ⟨h1,h2⟩
    exact (incident_pair_group c c' (independent_ne h) v (independent_no_endpoint c c' h v h1 h2)).1 ⟨h1,h2⟩
  · intro hv
    have hlow := ((groupProps _ (pairIndex_bound c.isLt c'.isLt)).2.2 _ hv).1
    exact (incident_pair_group c c' (independent_ne h) v hlow).2 hv

theorem group_vertex_count (k : Nat) (hk:k<144) :
    ({v : V | v.val∈row crossingGroups k} : Set V).ncard = (row crossingGroups k).length := by
  have h := groupProps k hk
  have heq : (fun v : V => v.val) '' {v : V | v.val∈row crossingGroups k} =
      ((row crossingGroups k).toFinset : Set Nat) := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact List.mem_toFinset.2 hv
    · intro hx
      have hv := List.mem_toFinset.1 hx
      have hb := (h.2.2 x hv).2.1
      exact ⟨⟨x,hb⟩,hv,rfl⟩
  rw [← Set.ncard_image_of_injective _ Fin.val_injective,heq,Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h.1]

/-- Independently even as an actual finite intersection count of embedded PL arcs on
the certified orientable genus-two surface. -/
theorem independent_even (c c' : Fin 12) (h : Independent c c') :
    (range (colorArc c) ∩ range (colorArc c')).ncard %2=0 := by
  rw [independent_intersections c c' h,Set.ncard_image_of_injective _ vertexSite_injective,
    group_vertex_count _ (pairIndex_bound c.isLt c'.isLt)]
  have hh := (groupProps _ (pairIndex_bound c.isLt c'.isLt)).2.1
  rw [independent_not_odd c c' h] at hh
  by_contra! hn
  have h1 : (row crossingGroups (pairIndex c.val c'.val)).length%2=1 := by omega
  simp [h1] at hh

#print axioms independent_intersections
#print axioms independent_even

end HananiTutteGenusThree.Planarization
