import RandomThresholds.LocalGlobalOrdinaryConnector

/-! Every actual capped path has a uniformly bounded connector
homotopy to its projected base path, with a linear cost in the
number of edges and the maximum cap perimeter. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local notation "Kp" => multiCapComplex S

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_step (r : ℕ) (hcap : ∀ c : {c : CapIndex K // S c}, c.val.b+3≤r)
    {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) :
    connectorCost S h (3*r+11) := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    rcases edge_with_top S c b h with rfl|⟨i,rfl⟩
    · have hh : connectorCost S h 1 := by
        unfold connectorCost
        rw [capEdgePath_top_self]
        change PathCost 1 (.cons h (capConnector S (capTop S c))) ((capConnector S (capTop S c)).append .nil)
        rw [EdgePath.append_nil]
        exact PathCost.of_steps (EdgePathSteps.single (.loop_del .nil h _))
      exact hh.mono (by omega)
    · have hh : connectorCost S h (3*i.val) := by
        unfold connectorCost
        rw [capEdgePath_top_rim]
        exact capTop_connector_steps S c i
      have hi := i.isLt
      have hr := hcap c
      exact hh.mono (by omega)
  · by_cases hb : capIsApex S b
    · obtain ⟨c,rfl⟩ := hb
      rcases edge_with_top S c a h.symm with rfl|⟨i,rfl⟩
      · exact False.elim (ha (capIsApex_top S c))
      · have hh : connectorCost S h.symm (3*i.val) := by
          unfold connectorCost
          rw [capEdgePath_top_rim]
          exact capTop_connector_steps S c i
        have h' : connectorCost S h (3*i.val+8) := capConnector_reverse_step S h.symm hh
        have hi := i.isLt
        have hr := hcap c
        exact h'.mono (by omega)
    · exact (capConnector_nonApex S h ha hb).mono (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_path (r : ℕ) (hcap : ∀ c : {c : CapIndex K // S c}, c.val.b+3≤r)
    {a b : MultiCapVertex S} (p : (Kp).EdgePath a b) :
    PathCost ((3*r+11)*edgePathLength p) (p.append (capConnector S b))
      ((capConnector S a).append ((multiCap_base_simplicial S).edgePath (capPath S p))) := by
  induction p with
  | nil =>
    simp [capPath]
    exact PathCost.of_steps (.zero _)
  | @cons a v b h p ih =>
    let q := (multiCap_base_simplicial S).edgePath (capPath S p)
    have h₁ := PathCost.append_left (EdgePath.single h) ih
    have h₂ := (capConnector_step S r hcap h).append_right q
    have h₂' : PathCost (3*r+11)
        ((EdgePath.single h).append ((capConnector S v).append q))
        ((capConnector S a).append (((multiCap_base_simplicial S).edgePath (capEdgePath S h)).append q)) := by
      simpa only [EdgePath.append_assoc] using h₂
    have H := h₁.trans h₂'
    change PathCost ((3*r+11)*(edgePathLength p+1))
      ((EdgePath.single h).append (p.append (capConnector S b)))
      ((capConnector S a).append ((multiCap_base_simplicial S).edgePath ((capEdgePath S h).append (capPath S p))))
    rw [IsSimplicialVertexMap.edgePath_append,Nat.mul_add,Nat.mul_one]
    exact H

/-- Convert a bounded homotopy with endpoint connectors into a
genuine drawing of the original loop. The area cost is at most
five per homotopy move and twenty per connector edge. -/
theorem drawing_of_conjugate_connector {α : Type*} {L : AbstractSimplicialComplex α} {a b : α}
    (p : L.EdgePath a a) (q : L.EdgePath b b) (c : L.EdgePath a b) (n A : ℕ)
    (h : PathCost n (p.append c) (c.append q))
    (hq : edgePathLength q<3 ∨ WordDrawing L (edgeWord q) A) (hp : 3≤edgePathLength p) :
    WordDrawing L (edgeWord p) (A+5*n+20*edgePathLength c) := by
  let z := c.append (q.append c.reverse)
  have h₁ := (PathCost.of_steps (EdgePathSteps.cancel c)).symm.append_left p
  have h₂ := h.append_right c.reverse
  have h₁' : PathCost (2*edgePathLength c) p ((p.append c).append c.reverse) := by
    simpa only [EdgePath.append_assoc,EdgePath.append_nil] using h₁
  have hz : PathCost (2*edgePathLength c+n) p z := by
    simpa only [z,EdgePath.append_assoc] using h₁'.trans h₂
  have hn : PathCost (2*edgePathLength c) q (q.append (c.reverse.append c)) := by
    have hh := (PathCost.of_steps (EdgePathSteps.cancel c.reverse)).symm.append_left q
    simpa only [EdgePath.reverse_reverse,edgePathLength_reverse,EdgePath.append_nil] using hh
  have hz' : (edgeWord z).length<3 ∨ WordDrawing L (edgeWord z) (A+10*edgePathLength c) := by
    by_cases hzlen : edgePathLength z<3
    · exact Or.inl (by rwa [edgeWord_length])
    · have hlen : 3≤edgePathLength (q.append (c.reverse.append c)) := by
        simp only [z,edgePathLength_append,edgePathLength_reverse] at hzlen ⊢
        omega
      have hdraw := hn.drawing (A:=A) (by
        rcases hq with h|h
        · exact Or.inl (by rwa [edgeWord_length])
        · exact Or.inr h) hlen
      rw [edgeWord_append,edgeWord_append,← List.append_assoc] at hdraw
      have hdraw' := hdraw.append_swap
      right
      simpa only [z,edgeWord_append,← Nat.mul_assoc,List.append_assoc] using hdraw'
  have h' := hz.symm.drawing hz' hp
  exact h'.mono (by omega)

set_option backward.isDefEq.respectTransparency false in
theorem capConnector_drawing (r : ℕ) (hcap : ∀ c : {c : CapIndex K // S c}, c.val.b+3≤r)
    {a : MultiCapVertex S} (p : (Kp).EdgePath a a) (A : ℕ)
    (h : edgePathLength ((multiCap_base_simplicial S).edgePath (capPath S p))<3 ∨
      WordDrawing (Kp) (edgeWord ((multiCap_base_simplicial S).edgePath (capPath S p))) A)
    (hp : 3≤edgePathLength p) :
    WordDrawing (Kp) (edgeWord p) (A+5*(3*r+11)*edgePathLength p+40) := by
  have hd := drawing_of_conjugate_connector p ((multiCap_base_simplicial S).edgePath (capPath S p))
    (capConnector S a) _ A (capConnector_path S r hcap p) h hp
  apply hd.mono
  have hc := capConnector_length S a
  rw [Nat.mul_assoc]
  omega

end
end RandomThresholds.LocalGlobal
