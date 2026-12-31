import RandomThresholds.LocalGlobalCapFaces

/-! Every non-apex cap edge projects to an actual base edge, and
every triangle without an apex projects to a single base simplex.
Any triangle meeting an apex belongs to that very cap's fan. -/
namespace RandomThresholds.LocalGlobal
open Finset TopComb AbstractSimplicialComplex
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} (S : CapIndex K → Prop)
local instance decEqCapAnchor : DecidableEq (MultiCapVertex S) := Classical.decEq _

def capAnchor : MultiCapVertex S → ι
  | Sum.inl x => x
  | Sum.inr ⟨c,Sum.inl i⟩ => c.val.circle.vertex i
  | Sum.inr ⟨c,Sum.inr _⟩ => c.val.circle.vertex 0

def capIsApex (v : MultiCapVertex S) : Prop :=
  ∃ c : {c : CapIndex K // S c}, v=capTop S c

@[simp] theorem capIsApex_top (c : {c : CapIndex K // S c}) :
    capIsApex S (capTop S c) := ⟨c,rfl⟩

@[simp] theorem not_capIsApex_bottom (x : ι) : ¬capIsApex S (Sum.inl x) := by
  rintro ⟨c,h⟩
  contradiction

@[simp] theorem not_capIsApex_rim (c : {c : CapIndex K // S c}) (i : Fin (c.val.b+3)) :
    ¬capIsApex S (capRim S c i) := by
  rintro ⟨d,h⟩
  have he : (⟨c,Sum.inl i⟩ : Σ c : {c : CapIndex K // S c}, Fin (c.val.b+3) ⊕ PUnit.{1})=⟨d,Sum.inr PUnit.unit⟩ :=
    Sum.inr.inj h
  have hd := congrArg Sigma.fst he
  change c=d at hd
  subst d
  have he' := Sigma.mk.inj_iff.mp he
  have hcontr : (Sum.inl i : Fin (c.val.b+3) ⊕ PUnit.{1})=Sum.inr PUnit.unit := eq_of_heq he'.2
  contradiction

theorem capTop_injective : Function.Injective (capTop S) := by
  intro c d h
  exact congrArg Sigma.fst (Sum.inr.inj h)

theorem capSquare_not_top (c d : {c : CapIndex K // S c}) (i : Fin (d.val.b+3)) :
    capTop S c∉capTargetSquare S d i := by
  intro h
  simp only [capTargetSquare,mem_insert,mem_singleton] at h
  rcases h with h|h|h|h
  · exact not_capIsApex_bottom S _ (h ▸ capIsApex_top S c)
  · exact not_capIsApex_bottom S _ (h ▸ capIsApex_top S c)
  · exact not_capIsApex_rim S _ _ (h ▸ capIsApex_top S c)
  · exact not_capIsApex_rim S _ _ (h ▸ capIsApex_top S c)

theorem capTop_mem_fan_iff (c d : {c : CapIndex K // S c}) (i : Fin (d.val.b+3)) :
    capTop S c∈capTargetFan S d i ↔ c=d := by
  constructor
  · intro h
    simp only [capTargetFan,mem_insert,mem_singleton] at h
    rcases h with h|h|h
    · exact capTop_injective S h
    · exact False.elim (not_capIsApex_rim S _ _ (h ▸ capIsApex_top S c))
    · exact False.elim (not_capIsApex_rim S _ _ (h ▸ capIsApex_top S c))
  · rintro rfl
    simp [capTargetFan]

theorem face_with_top {s : Finset (MultiCapVertex S)} (hs : s∈multiCapComplex S)
    (c : {c : CapIndex K // S c}) (hc : capTop S c∈s) :
    ∃ i, s⊆capTargetFan S c i := by
  rcases multiCap_face_class S s hs with ⟨t,ht,hsub⟩|⟨d,i,hsub⟩|⟨d,i,hsub⟩
  · obtain ⟨x,_,hx⟩ := mem_image.mp (hsub hc)
    contradiction
  · exact False.elim (capSquare_not_top S c d i (hsub hc))
  · have he := (capTop_mem_fan_iff S c d i).mp (hsub hc)
    subst d
    exact ⟨i,hsub⟩

theorem edge_with_top (c : {c : CapIndex K // S c}) (v : MultiCapVertex S)
    (h : (multiCapComplex S).IsEdge (capTop S c) v) :
    v=capTop S c ∨ ∃ i, v=capRim S c i := by
  obtain ⟨s,hs,hc,hv⟩ := (multiCapComplex S).isEdge_iff.mp h
  obtain ⟨i,hi⟩ := face_with_top S hs c hc
  have hv' := hi hv
  simp only [capTargetFan,mem_insert,mem_singleton] at hv'
  rcases hv' with h|h|h
  · exact Or.inl h
  · exact Or.inr ⟨i,h⟩
  · exact Or.inr ⟨i+1,h⟩

theorem capAnchor_image_face {s : Finset (MultiCapVertex S)} (hs : s∈multiCapComplex S)
    (hno : ∀ v∈s, ¬capIsApex S v) :
    ∃ t∈K,∀ v∈s,capAnchor S v∈t := by
  rcases multiCap_face_class S s hs with ⟨t,ht,hsub⟩|⟨c,i,hsub⟩|⟨c,i,hsub⟩
  · refine ⟨t,ht,?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hv)
    exact hx
  · obtain ⟨t,ht,h₁,h₂⟩ := K.isEdge_iff.mp (c.val.circle.edge i)
    refine ⟨t,ht,?_⟩
    intro v hv
    have hv' := hsub hv
    simp only [capTargetSquare,mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl|rfl <;> assumption
  · obtain ⟨t,ht,h₁,h₂⟩ := K.isEdge_iff.mp (c.val.circle.edge i)
    refine ⟨t,ht,?_⟩
    intro v hv
    have hv' := hsub hv
    simp only [capTargetFan,mem_insert,mem_singleton] at hv'
    rcases hv' with rfl|rfl|rfl
    · exact False.elim (hno _ hv (capIsApex_top S c))
    · exact h₁
    · exact h₂

theorem capAnchor_edge {a b : MultiCapVertex S} (h : (multiCapComplex S).IsEdge a b)
    (ha : ¬capIsApex S a) (hb : ¬capIsApex S b) :
    K.IsEdge (capAnchor S a) (capAnchor S b) := by
  obtain ⟨s,hs,ha',hb'⟩ := (multiCapComplex S).isEdge_iff.mp h
  let t : Finset (MultiCapVertex S) := {a,b}
  have ht : t∈multiCapComplex S := (multiCapComplex S).isRelLowerSet_faces hs |>.2
    (by intro v hv; simp only [t,mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption)
    ⟨a,mem_insert_self _ _⟩
  have hno : ∀ v∈t,¬capIsApex S v := by
    intro v hv
    simp only [t,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> assumption
  obtain ⟨u,hu,hm⟩ := capAnchor_image_face S ht hno
  exact K.isEdge_iff.mpr ⟨u,hu,hm _ (by simp [t]),hm _ (by simp [t])⟩

theorem capAnchor_triangle {a b c : MultiCapVertex S} (h : (multiCapComplex S).IsTriangle a b c)
    (ha : ¬capIsApex S a) (hb : ¬capIsApex S b) (hc : ¬capIsApex S c) :
    K.IsTriangle (capAnchor S a) (capAnchor S b) (capAnchor S c) := by
  obtain ⟨s,hs,ha',hb',hc'⟩ := (multiCapComplex S).isTriangle_iff.mp h
  let t : Finset (MultiCapVertex S) := {a,b,c}
  have ht : t∈multiCapComplex S := (multiCapComplex S).isRelLowerSet_faces hs |>.2
    (by intro v hv; simp only [t,mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl|rfl <;> assumption)
    ⟨a,mem_insert_self _ _⟩
  have hno : ∀ v∈t,¬capIsApex S v := by
    intro v hv
    simp only [t,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl <;> assumption
  obtain ⟨u,hu,hm⟩ := capAnchor_image_face S ht hno
  exact K.isTriangle_iff.mpr ⟨u,hu,hm _ (by simp [t]),hm _ (by simp [t]),hm _ (by simp [t])⟩

end
end RandomThresholds.LocalGlobal
