import RandomThresholds.LocalGlobalCapAnchor
import RandomThresholds.LocalGlobalCapPrefix

/-! Extend an actual word-groupoid projection across all redundant
caps. Ordinary edges project to their anchored base edge; apex
edges project along actual rim prefixes and in reverse along
inverse prefixes. The only new relation needed is precisely the
nullity of the attached boundary loop. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex RandomThresholds.TriComplex Finset
noncomputable section

variable {ι V E F : Type*} {K : AbstractSimplicialComplex ι} {X : TriComplex V E F}
variable (S : CapIndex K → Prop) (P : WordProjection K X)
local notation "Kp" => multiCapComplex S
local notation "anchor" => (P.vertex ∘ capAnchor S)

theorem capRim_eq_index (c d : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) (j : Fin (d.val.b+3))
    (h : capRim S c i=capRim S d j) : c=d := by
  exact congrArg Sigma.fst (Sum.inr.inj h)

theorem capTop_edge_same_rim (c d : {c : CapIndex K // S c}) (i : Fin (d.val.b+3))
    (h : (Kp).IsEdge (capTop S c) (capRim S d i)) : c=d := by
  rcases edge_with_top S c _ h with h'|⟨j,h'⟩
  · exact False.elim (not_capIsApex_rim S d i (h'.symm ▸ capIsApex_top S c))
  · exact (capRim_eq_index S d c i j h').symm

theorem capTop_edge_same_top (c d : {c : CapIndex K // S c})
    (h : (Kp).IsEdge (capTop S c) (capTop S d)) : c=d := by
  rcases edge_with_top S c _ h with h'|⟨j,h'⟩
  · exact (capTop_injective S h').symm
  · exact False.elim (not_capIsApex_rim S c j (h' ▸ capIsApex_top S d))

def capTopEdgeClass (c : {c : CapIndex K // S c}) :
    ∀ (v : MultiCapVertex S), (Kp).IsEdge (capTop S c) v → X.WordClass (anchor (capTop S c)) (anchor v)
  | Sum.inl x,h => False.elim (by
    rcases edge_with_top S c _ h with h|⟨i,h⟩ <;> contradiction)
  | Sum.inr ⟨d,Sum.inl i⟩,h => by
    have he := capTop_edge_same_rim S c d i h
    subst d
    exact P.path (c.val.circle.rimPrefix i)
  | Sum.inr ⟨d,Sum.inr x⟩,h => by
    cases x
    have he := capTop_edge_same_top S c d h
    subst d
    exact WordClass.id _

theorem capTopEdgeClass_self (c : {c : CapIndex K // S c}) (h : (Kp).IsEdge (capTop S c) (capTop S c)) :
    capTopEdgeClass S P c _ h=WordClass.id (anchor (capTop S c)) := by
  rfl

theorem capTopEdgeClass_rim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capTop S c) (capRim S c i)) :
    capTopEdgeClass S P c _ h=P.path (c.val.circle.rimPrefix i) := by
  rfl

def capEdgeClass : ∀ {a b : MultiCapVertex S}, (Kp).IsEdge a b → X.WordClass (anchor a) (anchor b)
  | Sum.inl a, Sum.inl b, h => P.edge (capAnchor_edge S h (not_capIsApex_bottom S a) (not_capIsApex_bottom S b))
  | Sum.inl a, Sum.inr ⟨d,Sum.inl i⟩, h => P.edge (capAnchor_edge S h (not_capIsApex_bottom S a) (not_capIsApex_rim S d i))
  | Sum.inl a, Sum.inr ⟨d,Sum.inr _⟩, h => (capTopEdgeClass S P d (Sum.inl a) h.symm).inv
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inl b, h => P.edge (capAnchor_edge S h (not_capIsApex_rim S c i) (not_capIsApex_bottom S b))
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inr ⟨d,Sum.inl j⟩, h => P.edge (capAnchor_edge S h (not_capIsApex_rim S c i) (not_capIsApex_rim S d j))
  | Sum.inr ⟨c,Sum.inl i⟩, Sum.inr ⟨d,Sum.inr _⟩, h => (capTopEdgeClass S P d (capRim S c i) h.symm).inv
  | Sum.inr ⟨c,Sum.inr _⟩, b, h => capTopEdgeClass S P c b h

theorem capEdgeClass_nonApex {a b : MultiCapVertex S} (h : (Kp).IsEdge a b)
    (ha : ¬capIsApex S a) (hb : ¬capIsApex S b) :
    capEdgeClass S P h=P.edge (capAnchor_edge S h ha hb) := by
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

theorem capEdgeClass_top_rim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capTop S c) (capRim S c i)) :
    capEdgeClass S P h=P.path (c.val.circle.rimPrefix i) := capTopEdgeClass_rim S P c i h

theorem capEdgeClass_rim_top (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (h : (Kp).IsEdge (capRim S c i) (capTop S c)) :
    capEdgeClass S P h=(P.path (c.val.circle.rimPrefix i)).inv := by
  change (capTopEdgeClass S P c _ h.symm).inv=_
  rw [capTopEdgeClass_rim]
  rfl

theorem capEdgeClass_loop (a : MultiCapVertex S) (h : (Kp).IsEdge a a) :
    capEdgeClass S P h=WordClass.id (anchor a) := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    exact capTopEdgeClass_self S P c h
  · rw [capEdgeClass_nonApex S P h ha ha]
    exact P.loop _ _

theorem WordProjection.edge_symm {a b : ι} (h : K.IsEdge a b) :
    P.edge h.symm=(P.edge h).inv := by
  have ht := P.triangle h h.symm (K.isEdge_self a) h.isTriangle_back
  rw [P.loop] at ht
  have h' := congrArg (WordClass.comp (P.edge h).inv) ht
  simpa only [← WordClass.comp_assoc,WordClass.inv_comp,WordClass.id_comp,WordClass.comp_id] using h'

theorem capEdgeClass_symm {a b : MultiCapVertex S} (h : (Kp).IsEdge a b) :
    capEdgeClass S P h.symm=(capEdgeClass S P h).inv := by
  by_cases ha : capIsApex S a
  · obtain ⟨c,rfl⟩ := ha
    rcases edge_with_top S c b h with rfl|⟨i,rfl⟩
    · rw [capEdgeClass_loop,WordClass.inv_id]
    · rw [capEdgeClass_top_rim,capEdgeClass_rim_top]
      rfl
  · by_cases hb : capIsApex S b
    · obtain ⟨c,rfl⟩ := hb
      rcases edge_with_top S c a h.symm with rfl|⟨i,rfl⟩
      · exact False.elim (ha (capIsApex_top S c))
      · rw [capEdgeClass_top_rim,capEdgeClass_rim_top]
        exact (WordClass.inv_inv _).symm
    · rw [capEdgeClass_nonApex S P h ha hb,capEdgeClass_nonApex S P h.symm hb ha]
      exact P.edge_symm _

/-- On every fan triangle the apex prefix identity is exactly the
boundary relation needed (including the cyclic wrap edge). -/
theorem capFan_comp (c : {c : CapIndex K // S c})
    (hn : P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)))
    (i : Fin (c.val.b+3)) (h₁ : (Kp).IsEdge (capTop S c) (capRim S c i))
    (h₂ : (Kp).IsEdge (capRim S c i) (capRim S c (i+1)))
    (h₃ : (Kp).IsEdge (capTop S c) (capRim S c (i+1))) :
    (capEdgeClass S P h₁).comp (capEdgeClass S P h₂)=capEdgeClass S P h₃ := by
  rw [capEdgeClass_top_rim,capEdgeClass_nonApex S P h₂ (not_capIsApex_rim S _ _) (not_capIsApex_rim S _ _),capEdgeClass_top_rim]
  exact P.path_prefix_step c.val.circle hn i


def fanVertex (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) : Option Bool → MultiCapVertex S
  | none => capTop S c
  | some false => capRim S c i
  | some true => capRim S c (i+1)

def fanPotential (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    ∀ j : Option Bool, X.WordClass (anchor (capTop S c)) (anchor (fanVertex S c i j))
  | none => WordClass.id _
  | some false => P.path (c.val.circle.rimPrefix i)
  | some true => P.path (c.val.circle.rimPrefix (i+1))

theorem fanVertex_surj (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) (v : MultiCapVertex S)
    (hv : v∈capTargetFan S c i) : ∃ j, v=fanVertex S c i j := by
  simp only [capTargetFan,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨none,rfl⟩
  · exact ⟨some false,rfl⟩
  · exact ⟨some true,rfl⟩

theorem fanPotential_forward (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (hn : P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)))
    (h : (Kp).IsEdge (capRim S c i) (capRim S c (i+1))) :
    capEdgeClass S P h=(P.path (c.val.circle.rimPrefix i)).inv.comp (P.path (c.val.circle.rimPrefix (i+1))) := by
  rw [capEdgeClass_nonApex S P h (not_capIsApex_rim S _ _) (not_capIsApex_rim S _ _)]
  have hstep := P.path_prefix_step c.val.circle hn i
  have h' := congrArg (WordClass.comp (P.path (c.val.circle.rimPrefix i)).inv) hstep
  rw [← WordClass.comp_assoc,WordClass.inv_comp,WordClass.id_comp] at h'
  exact h'

theorem fanPotential_factor (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3))
    (hn : P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)))
    (j k : Option Bool) (h : (Kp).IsEdge (fanVertex S c i j) (fanVertex S c i k)) :
    capEdgeClass S P h=(fanPotential S P c i j).inv.comp (fanPotential S P c i k) := by
  rcases j with _|j <;> rcases k with _|k
  · simp only [fanVertex,fanPotential] at h ⊢
    rw [capEdgeClass_loop,WordClass.inv_id,WordClass.id_comp]
  · cases k <;> simp only [fanVertex,fanPotential] at h ⊢
    · rw [capEdgeClass_top_rim,WordClass.inv_id,WordClass.id_comp]
      rfl
    · rw [capEdgeClass_top_rim,WordClass.inv_id,WordClass.id_comp]
      rfl
  · cases j <;> simp only [fanVertex,fanPotential] at h ⊢
    · rw [capEdgeClass_rim_top,WordClass.comp_id]
      rfl
    · rw [capEdgeClass_rim_top,WordClass.comp_id]
      rfl
  · cases j <;> cases k <;> simp only [fanVertex,fanPotential] at h ⊢
    · rw [capEdgeClass_loop,WordClass.inv_comp]
    · exact fanPotential_forward S P c i hn h
    · have hf := fanPotential_forward S P c i hn h.symm
      rw [capEdgeClass_symm S P h] at hf
      have hh := congrArg WordClass.inv hf
      rw [WordClass.inv_inv] at hh
      refine hh.trans ( (WordClass.inv_comp_distrib (P.path (c.val.circle.rimPrefix i)).inv (P.path (c.val.circle.rimPrefix (i+1)))).trans ?_)
      rw [WordClass.inv_inv]
      rfl
    · rw [capEdgeClass_loop,WordClass.inv_comp]

theorem capEdgeClass_triangle
    (hn : ∀ c : {c : CapIndex K // S c}, P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0)))
    {a b c : MultiCapVertex S} (hab : (Kp).IsEdge a b) (hbc : (Kp).IsEdge b c)
    (hac : (Kp).IsEdge a c) (htr : (Kp).IsTriangle a b c) :
    (capEdgeClass S P hab).comp (capEdgeClass S P hbc)=capEdgeClass S P hac := by
  by_cases hno : ¬capIsApex S a ∧ ¬capIsApex S b ∧ ¬capIsApex S c
  · rw [capEdgeClass_nonApex S P hab hno.1 hno.2.1,
      capEdgeClass_nonApex S P hbc hno.2.1 hno.2.2,capEdgeClass_nonApex S P hac hno.1 hno.2.2]
    exact P.triangle _ _ _ (capAnchor_triangle S htr hno.1 hno.2.1 hno.2.2)
  · obtain ⟨s,hs,ha,hb,hc⟩ := (Kp).isTriangle_iff.mp htr
    have htop : ∃ d : {d : CapIndex K // S d}, capTop S d∈s := by
      by_contra! h'
      apply hno
      exact ⟨fun ⟨d,hd⟩ => h' d (hd ▸ ha),fun ⟨d,hd⟩ => h' d (hd ▸ hb),fun ⟨d,hd⟩ => h' d (hd ▸ hc)⟩
    obtain ⟨d,hd⟩ := htop
    obtain ⟨i,hi⟩ := face_with_top S hs d hd
    obtain ⟨j,rfl⟩ := fanVertex_surj S d i a (hi ha)
    obtain ⟨k,rfl⟩ := fanVertex_surj S d i b (hi hb)
    obtain ⟨l,rfl⟩ := fanVertex_surj S d i c (hi hc)
    rw [fanPotential_factor S P d i (hn d) j k hab,fanPotential_factor S P d i (hn d) k l hbc,
      fanPotential_factor S P d i (hn d) j l hac]
    rw [WordClass.comp_assoc,← WordClass.comp_assoc (fanPotential S P d i k),WordClass.comp_inv,WordClass.id_comp]

/-- All actual cap triangles respect the base word groupoid after
extending by prefix paths. This is a genuine local projection when
the base is an induced local chart whose cap loops are null. -/
def extendWordProjection
    (hn : ∀ c : {c : CapIndex K // S c}, P.path c.val.circle.edgeLoop=WordClass.id (P.vertex (c.val.circle.vertex 0))) :
    WordProjection (Kp) X where
  vertex := anchor
  edge := capEdgeClass S P
  loop := capEdgeClass_loop S P
  triangle := capEdgeClass_triangle S P hn

end
end RandomThresholds.LocalGlobal
