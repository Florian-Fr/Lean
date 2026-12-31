import RandomThresholds.LocalGlobalCapProjection

/-! Retain actual projected paths, not just their classes. Non-apex
edges use one anchored base edge. An apex edge uses a bounded rim
prefix; the reverse uses the reverse path. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local notation "Kp" => multiCapComplex S

def capTopEdgePath (c : {c : CapIndex K // S c}) :
    ∀ v : MultiCapVertex S, (Kp).IsEdge (capTop S c) v → K.EdgePath (capAnchor S (capTop S c)) (capAnchor S v)
  | Sum.inl x,h => False.elim (by
    rcases edge_with_top S c _ h with h|⟨i,h⟩ <;> contradiction)
  | Sum.inr ⟨d,Sum.inl i⟩,h => by
    have he := capTop_edge_same_rim S c d i h
    subst d
    exact c.val.circle.rimPrefix i
  | Sum.inr ⟨d,Sum.inr x⟩,h => by
    cases x
    have he := capTop_edge_same_top S c d h
    subst d
    exact .nil

theorem capTopEdgePath_rim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capTop S c) (capRim S c i)) :
    capTopEdgePath S c _ h=c.val.circle.rimPrefix i := rfl

theorem capTopEdgePath_self (c : {c : CapIndex K // S c}) (h : (Kp).IsEdge (capTop S c) (capTop S c)) :
    capTopEdgePath S c _ h=.nil := rfl

def capEdgePath : ∀ {a b : MultiCapVertex S}, (Kp).IsEdge a b → K.EdgePath (capAnchor S a) (capAnchor S b)
  | Sum.inl a, Sum.inl b, h => .cons (capAnchor_edge S h (not_capIsApex_bottom S a) (not_capIsApex_bottom S b)) .nil
  | Sum.inl a, Sum.inr ⟨d,Sum.inl i⟩, h => .cons (capAnchor_edge S h (not_capIsApex_bottom S a) (not_capIsApex_rim S d i)) .nil
  | Sum.inl a, Sum.inr ⟨d,Sum.inr _⟩, h => (capTopEdgePath S d (Sum.inl a) h.symm).reverse
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inl b, h => .cons (capAnchor_edge S h (not_capIsApex_rim S c i) (not_capIsApex_bottom S b)) .nil
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inr ⟨d,Sum.inl j⟩, h => .cons (capAnchor_edge S h (not_capIsApex_rim S c i) (not_capIsApex_rim S d j)) .nil
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inr ⟨d,Sum.inr _⟩, h => (capTopEdgePath S d (capRim S c i) h.symm).reverse
  | Sum.inr ⟨c,Sum.inr _⟩, b, h => capTopEdgePath S c b h

theorem capEdgePath_nonApex {a b : MultiCapVertex S} (h : (Kp).IsEdge a b)
    (ha : ¬capIsApex S a) (hb : ¬capIsApex S b) :
    capEdgePath S h=.cons (capAnchor_edge S h ha hb) .nil := by
  rcases a with a|⟨c,a⟩ <;> rcases b with b|⟨d,b⟩
  · rfl
  · rcases b with b|⟨⟩
    · rfl
    · exact False.elim (hb (capIsApex_top S d))
  · rcases a with a|⟨⟩
    · rfl
    · exact False.elim (ha (capIsApex_top S c))
  · rcases a with a|⟨⟩ <;> rcases b with b|⟨⟩
    · rfl
    · exact False.elim (hb (capIsApex_top S d))
    · exact False.elim (ha (capIsApex_top S c))
    · exact False.elim (ha (capIsApex_top S c))

theorem capEdgePath_top_rim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capTop S c) (capRim S c i)) :
    capEdgePath S h=c.val.circle.rimPrefix i := rfl

theorem capEdgePath_rim_top (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capRim S c i) (capTop S c)) :
    capEdgePath S h=(c.val.circle.rimPrefix i).reverse := rfl

theorem capEdgePath_top_self (c : {c : CapIndex K // S c}) (h : (Kp).IsEdge (capTop S c) (capTop S c)) :
    capEdgePath S h=.nil := rfl

theorem capEdgePath_length_le (r : ℕ) (hr : 1≤r)
    (hcap : ∀ c : {c : CapIndex K // S c}, c.val.b+3≤r)
    {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) :
    edgePathLength (capEdgePath S h)≤r := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    rcases edge_with_top S c b h with rfl|⟨i,rfl⟩
    · rw [capEdgePath_top_self,edgePathLength_nil]
      omega
    · rw [capEdgePath_top_rim]
      change edgePathLength (c.val.circle.rimPrefix i)≤r
      rw [c.val.circle.prefix_length]
      exact i.isLt.le.trans (hcap c)
  · by_cases hb : capIsApex S b
    · obtain ⟨c,rfl⟩ := hb
      rcases edge_with_top S c a h.symm with rfl|⟨i,rfl⟩
      · exact False.elim (ha (capIsApex_top S c))
      · rw [capEdgePath_rim_top]
        change edgePathLength (c.val.circle.rimPrefix i).reverse≤r
        rw [edgePathLength_reverse,c.val.circle.prefix_length]
        exact i.isLt.le.trans (hcap c)
    · rw [capEdgePath_nonApex S h ha hb,edgePathLength_cons,edgePathLength_nil]
      omega

def capPath : ∀ {a b : MultiCapVertex S}, (Kp).EdgePath a b → K.EdgePath (capAnchor S a) (capAnchor S b)
  | _,_,.nil => .nil
  | _,_,.cons h p => (capEdgePath S h).append (capPath p)

theorem capPath_length_le (r : ℕ) (hr : 1≤r)
    (hcap : ∀ c : {c : CapIndex K // S c}, c.val.b+3≤r)
    {a b : MultiCapVertex S} (p : (Kp).EdgePath a b) :
    edgePathLength (capPath S p)≤r*edgePathLength p := by
  induction p with
  | nil => simp [capPath]
  | cons h p ih =>
    change edgePathLength ((capEdgePath S h).append (capPath S p))≤r*(edgePathLength p+1)
    rw [edgePathLength_append,Nat.mul_add,Nat.mul_one]
    have he := capEdgePath_length_le S r hr hcap h
    omega

namespace WordProjection
variable {V E F : Type*} {X : TriComplex V E F} (P : WordProjection K X)

theorem path_reverse {a b : ι} (p : K.EdgePath a b) :
    P.path p.reverse=(P.path p).inv := by
  induction p with
  | nil => exact (WordClass.inv_id _).symm
  | cons h p ih =>
    rw [EdgePath.reverse_cons,P.path_append,P.path_cons,P.path_nil,WordClass.comp_id,ih,
      P.path_cons,WordClass.inv_comp_distrib,P.edge_symm]

end WordProjection

variable {V E F : Type*} {X : TriComplex V E F} (P : WordProjection K X)

theorem capEdgePath_class {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) :
    P.path (capEdgePath S h)=capEdgeClass S P h := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    rcases edge_with_top S c b h with rfl|⟨i,rfl⟩
    · rw [capEdgePath_top_self,capEdgeClass_loop,P.path_nil]
      rfl
    · rw [capEdgePath_top_rim,capEdgeClass_top_rim]
      rfl
  · by_cases hb : capIsApex S b
    · obtain ⟨c,rfl⟩ := hb
      rcases edge_with_top S c a h.symm with rfl|⟨i,rfl⟩
      · exact False.elim (ha (capIsApex_top S c))
      · rw [capEdgePath_rim_top,capEdgeClass_rim_top]
        exact P.path_reverse _
    · rw [capEdgePath_nonApex S h ha hb,capEdgeClass_nonApex S P h ha hb,P.path_cons,P.path_nil,WordClass.comp_id]

theorem capPath_class (hn : ∀ c : {c : CapIndex K // S c}, P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)))
    {a b : MultiCapVertex S} (p : (Kp).EdgePath a b) :
    P.path (capPath S p)=(extendWordProjection S P hn).path p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    change P.path ((capEdgePath S h).append (capPath S p)) = (capEdgeClass S P h).comp ((extendWordProjection S P hn).path p)
    rw [P.path_append,capEdgePath_class S P h,ih]
    rfl

end
end RandomThresholds.LocalGlobal
