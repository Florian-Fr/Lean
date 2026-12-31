import RandomThresholds.LocalGlobalCollarMoves
import RandomThresholds.LocalGlobalExactCapFaces

/-! Actual short endpoint connectors and bounded homotopy of a fan
edge to its projected rim prefix. The fan recurrence uses exactly
one fan move and the two actual annulus moves per side. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex Finset
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local notation "Kp" => multiCapComplex S

def capConnector : ∀ v : MultiCapVertex S, (Kp).EdgePath v (Sum.inl (capAnchor S v))
  | Sum.inl _ => .nil
  | Sum.inr ⟨c,Sum.inl i⟩ => EdgePath.single (capSpoke S c i)
  | Sum.inr ⟨c,Sum.inr _⟩ => (EdgePath.single (capTopRimEdge S c 0)).append (EdgePath.single (capSpoke S c 0))

theorem capConnector_length (v : MultiCapVertex S) : edgePathLength (capConnector S v)≤2 := by
  rcases v with v|⟨c,v⟩
  · simp [capConnector,edgePathLength]
  · rcases v with i|⟨⟩ <;> simp [capConnector,EdgePath.single,edgePathLength]

private theorem map_base_append {a b c : ι} (p : K.EdgePath a b) (q : K.EdgePath b c) :
    (multiCap_base_simplicial S).edgePath (p.append q)=
      ((multiCap_base_simplicial S).edgePath p).append ((multiCap_base_simplicial S).edgePath q) :=
  IsSimplicialVertexMap.edgePath_append _ p q

set_option backward.isDefEq.respectTransparency false in
theorem capTop_connector_steps (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    PathCost (3*i.val)
      ((EdgePath.single (capTopRimEdge S c i)).append (capConnector S (capRim S c i)))
      ((capConnector S (capTop S c)).append ((multiCap_base_simplicial S).edgePath (c.val.circle.rimPrefix i))) := by
  have H : ∀ k : ℕ, ∀ j : Fin (c.val.b+3), j.val=k →
      PathCost (3*j.val)
        ((EdgePath.single (capTopRimEdge S c j)).append (capConnector S (capRim S c j)))
        ((capConnector S (capTop S c)).append ((multiCap_base_simplicial S).edgePath (c.val.circle.rimPrefix j))) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have he : j=0 := Fin.ext hj
      subst j
      rw [c.val.circle.prefix_zero]
      change PathCost 0 _ (((EdgePath.single (capTopRimEdge S c 0)).append (EdgePath.single (capSpoke S c 0))).append .nil)
      rw [EdgePath.append_nil]
      exact PathCost.of_steps (.zero _)
    | succ k ih =>
      intro j hj
      let a : Fin (c.val.b+3) := ⟨k,by omega⟩
      have hlt : a.val+1<c.val.b+3 := by change k+1<c.val.b+3; rw [← hj]; exact j.isLt
      have he : j=a+1 := by
        apply Fin.ext
        rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hlt,hj]
      rw [he]
      have h₁ := PathCost.of_steps (EdgePathSteps.contract_triangle (capTopRimEdge S c a) (capRimEdge S c a)
        (capTopRimEdge S c (a+1)) (capFan_triangle S c a)).symm
      have h₂ := PathCost.of_steps (collar_rim_spoke_steps S c a)
      have h₃ := ih a rfl
      have hv := h₁.append_right (capConnector S (capRim S c (a+1)))
      have hv' := PathCost.append_left (EdgePath.single (capTopRimEdge S c a)) h₂
      have H₁ := hv.trans (by
        simpa only [EdgePath.append_assoc,capRim,capConnector] using hv' :
          PathCost 2 _ _)
      have H₂ := h₃.append_right (EdgePath.single (capBottomEdge S c a))
      have H₃ := H₁.trans (by
        simpa only [EdgePath.append_assoc,capRim,capConnector] using H₂ :
          PathCost (3*a.val) _ _)
      have hprefix := c.val.circle.prefix_next a hlt
      have hmap : (multiCap_base_simplicial S).edgePath (c.val.circle.rimPrefix (a+1)) =
          ((multiCap_base_simplicial S).edgePath (c.val.circle.rimPrefix a)).append (EdgePath.single (capBottomEdge S c a)) :=
        (congrArg (multiCap_base_simplicial S).edgePath hprefix).symm.trans (map_base_append S _ _)
      rw [hmap]
      change PathCost (3*(a+1).val) _ ((capConnector S (capTop S c)).append
        (((multiCap_base_simplicial S).edgePath (c.val.circle.rimPrefix a)).append (EdgePath.single (capBottomEdge S c a))))
      apply H₃.mono
      rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt hlt]
      omega
  exact H i.val i rfl


set_option backward.isDefEq.respectTransparency false in
theorem capEdgePath_reverse {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) :
    capEdgePath S h.symm=(capEdgePath S h).reverse := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    rcases edge_with_top S c b h with rfl|⟨i,rfl⟩
    · rw [capEdgePath_top_self]; rfl
    · rw [capEdgePath_rim_top,capEdgePath_top_rim]
  · by_cases hb : capIsApex S b
    · obtain ⟨c,rfl⟩ := hb
      rcases edge_with_top S c a h.symm with rfl|⟨i,rfl⟩
      · exact False.elim (ha (capIsApex_top S c))
      · rw [capEdgePath_top_rim,capEdgePath_rim_top,EdgePath.reverse_reverse]
    · rw [capEdgePath_nonApex S h ha hb,capEdgePath_nonApex S h.symm hb ha]
      rfl

/-- Reversing an endpoint-connector comparison adds at most twice
the two connector lengths (at most eight here). -/
theorem reverse_connector_cost {α : Type*} {L : AbstractSimplicialComplex α} {a b u v : α}
    (e : L.EdgePath a b) (ca : L.EdgePath a u) (cb : L.EdgePath b v)
    (p : L.EdgePath u v) {n : ℕ}
    (h : PathCost n (e.append cb) (ca.append p)) :
    PathCost (n+2*edgePathLength ca+2*edgePathLength cb)
      (e.reverse.append ca) (cb.append p.reverse) := by
  have hrev := h.reverse
  rw [EdgePath.reverse_append,EdgePath.reverse_append] at hrev
  have h' := (hrev.append_left cb).append_right ca
  have hc₁ := (PathCost.of_steps (EdgePathSteps.cancel cb)).append_right (e.reverse.append ca)
  have hc₁' : PathCost (2*edgePathLength cb)
      ((cb.append (cb.reverse.append e.reverse)).append ca) (e.reverse.append ca) := by
    simpa only [EdgePath.append_assoc,EdgePath.nil_append] using hc₁
  have hc₂ := (PathCost.of_steps (EdgePathSteps.cancel ca.reverse)).append_left (cb.append p.reverse)
  have hc₂' : PathCost (2*edgePathLength ca)
      ((cb.append (p.reverse.append ca.reverse)).append ca) (cb.append p.reverse) := by
    simpa only [edgePathLength_reverse,EdgePath.reverse_reverse,EdgePath.append_assoc,EdgePath.append_nil] using hc₂
  have hh := (hc₁'.symm.trans h').trans hc₂'
  simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_reverse_step {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) {n : ℕ}
    (hh : PathCost n ((EdgePath.single h).append (capConnector S b))
      ((capConnector S a).append ((multiCap_base_simplicial S).edgePath (capEdgePath S h)))) :
    PathCost (n+8) ((EdgePath.single h.symm).append (capConnector S a))
      ((capConnector S b).append ((multiCap_base_simplicial S).edgePath (capEdgePath S h.symm))) := by
  have h' := reverse_connector_cost (EdgePath.single h) (capConnector S a) (capConnector S b)
    ((multiCap_base_simplicial S).edgePath (capEdgePath S h)) hh
  rw [capEdgePath_reverse S h,IsSimplicialVertexMap.edgePath_reverse]
  apply h'.mono
  have ha := capConnector_length S a
  have hb := capConnector_length S b
  omega

end
end RandomThresholds.LocalGlobal
