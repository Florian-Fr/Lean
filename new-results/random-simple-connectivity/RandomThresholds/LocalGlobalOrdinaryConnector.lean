import RandomThresholds.LocalGlobalCapConnector

/-! All non-apex edge connectors use a bounded number of actual
moves. For collar edges, use the exact staircase witness, not
merely the two possible endpoints of an image edge. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex Finset
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local notation "Kp" => multiCapComplex S
local instance decEqOrdinaryConnector : DecidableEq (MultiCapVertex S) := Classical.decEq _

abbrev connectorCost {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) (n : ℕ) : Prop :=
  PathCost n ((EdgePath.single h).append (capConnector S b))
    ((capConnector S a).append ((multiCap_base_simplicial S).edgePath (capEdgePath S h)))

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_bottom {a b : ι} (h : (Kp).IsEdge (Sum.inl a) (Sum.inl b)) :
    connectorCost S h 0 := by
  unfold connectorCost
  rw [capEdgePath_nonApex S h (not_capIsApex_bottom S a) (not_capIsApex_bottom S b)]
  exact PathCost.of_steps (.zero _)

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_loop_nonApex (a : MultiCapVertex S) (h : (Kp).IsEdge a a)
    (ha : ¬capIsApex S a) : connectorCost S h 2 := by
  unfold connectorCost
  rw [capEdgePath_nonApex S h ha ha]
  let p := capConnector S a
  have h₁ := EdgePathSteps.single (EdgePathStep.loop_del .nil h p)
  have h₂ := EdgePathSteps.single (EdgePathStep.loop_ins p ((multiCap_base_simplicial S).isEdge (capAnchor_edge S h ha ha)) .nil)
  change PathCost 2 (.cons h p) (p.append (.cons ((multiCap_base_simplicial S).isEdge (capAnchor_edge S h ha ha)) .nil))
  apply PathCost.of_steps
  simp only [EdgePath.nil_append,EdgePath.append_nil] at h₁ h₂
  exact h₁.trans h₂

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_rim_pair (c : {c : CapIndex K // S c})
    (i j q : Fin (c.val.b+3)) (hne : i≠j) (he : indexEdge q={i,j})
    (h : (Kp).IsEdge (capRim S c i) (capRim S c j)) : connectorCost S h 2 := by
  let eB : (Kp).IsEdge (capBottom S c i) (capBottom S c j) :=
    (multiCap_base_simplicial S).isEdge (capAnchor_edge S h (not_capIsApex_rim S c i) (not_capIsApex_rim S c j))
  unfold connectorCost
  rw [capEdgePath_nonApex S h (not_capIsApex_rim S c i) (not_capIsApex_rim S c j)]
  change PathCost 2 ((EdgePath.single h).append (EdgePath.single (capSpoke S c j)))
    ((EdgePath.single (capSpoke S c i)).append (EdgePath.single eB))
  apply PathCost.of_steps
  rcases lt_or_gt_of_ne hne with hij|hij
  · let T₁ := collar_lower_triangle S c i j q hij he
    let T₂ := collar_upper_triangle S c i j q hij he
    have t₁ : (Kp).IsTriangle (capRim S c i) (capBottom S c i) (capRim S c j) := T₁.perm₂₁₃
    have t₂ : (Kp).IsTriangle (capBottom S c i) (capRim S c j) (capBottom S c j) := by
      obtain ⟨t,ht,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp T₂
      exact (Kp).isTriangle_iff.mpr ⟨t,ht,ha,hc,hb⟩
    have h₁ := (EdgePathSteps.contract_triangle (capSpoke S c i) T₁.isEdge₁₃ h t₁).symm
    have h₂ := EdgePathSteps.contract_triangle T₁.isEdge₁₃ (capSpoke S c j) eB t₂
    simpa only [EdgePath.append_assoc] using
      (h₁.append_right (EdgePath.single (capSpoke S c j))).trans
        (h₂.append_left (EdgePath.single (capSpoke S c i)))
  · let he' := he.trans (pair_comm _ _)
    let T₁ := collar_lower_triangle S c j i q hij he'
    let T₂ := collar_upper_triangle S c j i q hij he'
    exact (EdgePathSteps.contract_triangle h (capSpoke S c j) T₁.isEdge₁₃.symm
      (EdgePathSteps.triangle_reverse T₁)).trans
      (EdgePathSteps.contract_triangle (capSpoke S c i) eB T₁.isEdge₁₃.symm (EdgePathSteps.triangle_reverse T₂)).symm

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_bottom_rim (c : {c : CapIndex K // S c}) (i j q : Fin (c.val.b+3))
    (hi : i∈indexEdge q) (hj : j∈indexEdge q) (hle : i≤j)
    (h : (Kp).IsEdge (capBottom S c i) (capRim S c j)) :
    connectorCost S h 3 := by
  let eB : (Kp).IsEdge (capBottom S c i) (capBottom S c j) :=
    (multiCap_base_simplicial S).isEdge (capAnchor_edge S h
      (not_capIsApex_bottom S (c.val.circle.vertex i)) (not_capIsApex_rim S c j))
  unfold connectorCost
  rw [capEdgePath_nonApex S h (not_capIsApex_bottom S (c.val.circle.vertex i)) (not_capIsApex_rim S c j)]
  change PathCost 3 ((EdgePath.single h).append (EdgePath.single (capSpoke S c j))) (EdgePath.single eB)
  by_cases heq : i=j
  · subst j
    have h₁ := EdgePathSteps.contract_spur h
    have h₂ := EdgePathSteps.single (EdgePathStep.loop_ins .nil eB .nil)
    exact PathCost.of_steps (h₁.trans h₂)
  · have he := indexEdge_eq_of_contains heq hi hj
    let T := collar_upper_triangle S c i j q (lt_of_le_of_ne hle heq) he
    have htri : (Kp).IsTriangle (capBottom S c i) (capRim S c j) (capBottom S c j) := by
      obtain ⟨t,ht,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp T
      exact (Kp).isTriangle_iff.mpr ⟨t,ht,ha,hc,hb⟩
    exact (PathCost.of_steps (EdgePathSteps.contract_triangle h (capSpoke S c j) eB htri)).mono (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_collar (c : {c : CapIndex K // S c}) (r : Bool × Fin (c.val.b+3))
    (u v : Fin (c.val.b+3) × Fin 2) (hu : u∈staircaseTriangle r) (hv : v∈staircaseTriangle r)
    (h : (Kp).IsEdge (collarVertex S c u) (collarVertex S c v)) :
    connectorCost S h 11 := by
  obtain ⟨i,k⟩ := u
  obtain ⟨j,l⟩ := v
  have hi := (mem_cylinderStaircase.mp hu).1
  have hj := (mem_cylinderStaircase.mp hv).1
  rcases Fin.exists_fin_two.mp ⟨k,rfl⟩ with rfl|rfl <;>
    rcases Fin.exists_fin_two.mp ⟨l,rfl⟩ with rfl|rfl
  · exact (capConnector_bottom S h).mono (by decide)
  · have hle : i≤j := by
      have h₁ := (mem_cylinderStaircase.mp hu).2
      have h₂ := (mem_cylinderStaircase.mp hv).2
      rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
      · have hh := h₂.1; change (1:Fin 2)=0 at hh; exact False.elim (by omega)
      · exact h₁.2.trans h₂.2
      · have hh := h₁.1; change (0:Fin 2)=1 at hh; exact False.elim (by omega)
      · have hh := h₁.1; change (0:Fin 2)=1 at hh; exact False.elim (by omega)
    exact (capConnector_bottom_rim S c i j r.2 hi hj hle h).mono (by decide)
  · have hle : j ≤ i := by
      have h₁ := (mem_cylinderStaircase.mp hu).2
      have h₂ := (mem_cylinderStaircase.mp hv).2
      rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
      · have hh := h₁.1; change (1:Fin 2)=0 at hh; exact False.elim (by omega)
      · have hh := h₁.1; change (1:Fin 2)=0 at hh; exact False.elim (by omega)
      · exact h₂.2.trans h₁.2
      · have hh := h₂.1; change (0:Fin 2)=1 at hh; exact False.elim (by omega)
    exact capConnector_reverse_step S h.symm (capConnector_bottom_rim S c j i r.2 hj hi hle h.symm)
  · by_cases he : i=j
    · subst j
      exact (capConnector_loop_nonApex S (capRim S c i) h (not_capIsApex_rim S c i)).mono (by decide)
    · exact (capConnector_rim_pair S c i j r.2 he (indexEdge_eq_of_contains he hi hj) h).mono (by decide)

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_nonApex {a b : MultiCapVertex S} (h : (Kp).IsEdge a b)
    (ha : ¬capIsApex S a) (hb : ¬capIsApex S b) :
    connectorCost S h 11 := by
  obtain ⟨s,hs,ha',hb'⟩ := (Kp).isEdge_iff.mp h
  rcases multiCap_exact_face_class S s hs with ⟨t,ht,hsub⟩|⟨c,r,hsub⟩|⟨c,i,hsub⟩
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub ha')
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hsub hb')
    exact (capConnector_bottom S h).mono (by decide)
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp (hsub ha')
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (hsub hb')
    exact capConnector_collar S c r u v hu hv h
  · have haa := hsub ha'
    have hbb := hsub hb'
    simp only [capTargetFan,mem_insert,mem_singleton] at haa hbb
    rcases haa with rfl|rfl|rfl <;> rcases hbb with rfl|rfl|rfl
    all_goals first
      | exact False.elim (ha (capIsApex_top S c))
      | exact False.elim (hb (capIsApex_top S c))
      | exact (capConnector_loop_nonApex S _ h (not_capIsApex_rim S c _)).mono (by decide)
      | exact (capConnector_rim_pair S c i (i+1) i (index_ne_next i) rfl h).mono (by decide)
      | exact (capConnector_rim_pair S c (i+1) i i (index_ne_next i).symm (pair_comm _ _) h).mono (by decide)

end
end RandomThresholds.LocalGlobal
