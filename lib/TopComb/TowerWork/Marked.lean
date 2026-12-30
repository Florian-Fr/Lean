module

public import TopComb.TowerBases.Connectivity

/-!
# One component marking suffices for the incidence scan

For a residual column only the component of its positive endpoint has
to be marked. Its other endpoint is the chosen representative, or the
graveyard. Components are computed before testing any candidate at this
grade. The criterion gives the same decisions as successive span tests.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerWork

open TopComb.TowerBases

variable {I V : Type u} [AddCommGroup V] {k : Type} [Field k] [Module k V]
variable (B : Basis I k V) (K : Submodule k V) (M : Submodule k K)
variable (old : Set K) (π : V →ₗ[k] V)

/-- An edge directed from a generator to its chosen representative. -/
def ToRep (x : K) (i j : Option I) : Prop :=
  x.val = vertex B i - vertex B j ∧ π (vertex B j) = vertex B j

/-- Equality of component labels in the graph of inherited relations. -/
def Same (i j : Option I) : Prop :=
  vertex B i - vertex B j ∈ M.map K.subtype

theorem same_iff (hm : Submodule.span k old = M) (he : ∀ x ∈ old, Edge B x.val)
    (i j : Option I) :
    Same B K M i j ↔ Joined B (K.subtype '' old) i j := by
  unfold Same
  rw [← hm,Submodule.map_span]
  exact ⟨span_joined B (by rintro _ ⟨x,hx,rfl⟩; exact he x hx), joined_span B⟩

/-- When the tested edge runs between different inherited components, the
only remaining test is whether its positive component has already appeared. -/
theorem mark_test (hm : Submodule.span k old = M) (he : ∀ x ∈ old, Edge B x.val)
    (hπ : ∀ z : K, π z.val = 0)
    (x : K) (i j : Option I) (hx : ToRep B K π x i j)
    (S : Set K) (start : K → Option I) (hs : ∀ y ∈ S, ∃ b, ToRep B K π y (start y) b) :
    M.mkQ x ∈ Submodule.span k (M.mkQ '' S) ↔
      Same B K M i j ∨ ∃ y ∈ S, Same B K M i (start y) := by
  have anchor (z : K) (a b) (hz : ToRep B K π z a b) : π (vertex B a) = vertex B b := by
    have h := hπ z
    rw [hz.1,map_sub,hz.2] at h
    exact sub_eq_zero.mp h
  have hsame (a) (ha : Same B K M i a) : π (vertex B i) = π (vertex B a) := by
    obtain ⟨z,_,hz⟩ := ha
    rw [← sub_eq_zero,← map_sub,← hz]
    exact hπ z
  rw [greedy_test]
  constructor
  · intro h
    by_contra! hn
    let c (a) : k := if Same B K M i a then 1 else 0
    let f := B.constr k (fun a => c (some a) - c none)
    have fv (a) : f (vertex B a) = c a - c none := by
      cases a <;> simp [vertex,f]
    have diff (a b) : f (vertex B a - vertex B b) = c a - c b := by
      rw [map_sub,fv,fv,sub_sub_sub_cancel_right]
    have same (a b) (hab : vertex B a - vertex B b ∈ M.map K.subtype) :
        c a = c b := by
      have e : Same B K M i a ↔ Same B K M i b := by
        unfold Same
        exact ⟨fun ha => by simpa only [sub_add_sub_cancel] using
          (M.map K.subtype).add_mem ha hab,fun hb => by
          simpa only [sub_sub_sub_cancel_right] using (M.map K.subtype).sub_mem hb hab⟩
      simp only [c,e]
    have zero (y : K) (hy : y ∈ old) : f y.val = 0 := by
      have hy' : y.val ∈ M.map K.subtype :=
        ⟨y,hm ▸ Submodule.subset_span hy,rfl⟩
      rcases he y hy with ⟨a,ha⟩ | ⟨a,b,_,hab⟩
      · have e : y.val = vertex B (some a) - vertex B none := by simp [ha,vertex]
        rw [e] at hy' ⊢
        rw [diff,same _ _ hy',sub_self]
      · change y.val = vertex B (some a) - vertex B (some b) at hab
        rw [hab] at hy' ⊢
        rw [diff,same _ _ hy',sub_self]
    have hle : M ⊔ Submodule.span k S ≤ LinearMap.ker (f ∘ₗ K.subtype) := by
      refine sup_le ?_ (Submodule.span_le.mpr ?_)
      · rw [← hm]
        exact Submodule.span_le.mpr fun y hy => LinearMap.mem_ker.mpr (zero y hy)
      intro y hy
      obtain ⟨b,hz⟩ := hs y hy
      have ha : ¬ Same B K M i (start y) := hn.2 y hy
      have hb : ¬ Same B K M i b := by
        intro hi
        have ee : vertex B j = vertex B b := (anchor x i j hx).symm.trans
          ((hsame b hi).trans hz.2)
        exact hn.1 (by unfold Same; rw [ee]; exact hi)
      change f y.val = 0
      rw [hz.1,diff,show c (start y) = 0 from ite_eq_right ha,
        show c b = 0 from ite_eq_right hb,sub_self]
    have hz : f x.val = 0 := LinearMap.mem_ker.mp (hle h)
    have hii : Same B K M i i := by unfold Same; rw [sub_self]; exact Submodule.zero_mem _
    rw [hx.1,diff,show c i = 1 from ite_eq_left hii,show c j = 0 from ite_eq_right hn.1,
      sub_zero] at hz
    exact one_ne_zero hz
  · rintro (h | ⟨y,hy,ha⟩)
    · obtain ⟨z,hz,he⟩ := h
      exact (le_sup_left : M ≤ M ⊔ Submodule.span k S) (show x ∈ M from
        (show z = x from Subtype.ext (he.trans hx.1.symm)) ▸ hz)
    obtain ⟨b,hz⟩ := hs y hy
    have he : vertex B j = vertex B b := (anchor x i j hx).symm.trans
      ((hsame (start y) ha).trans (anchor y (start y) b hz))
    obtain ⟨z,hz',he'⟩ := ha
    have hxy : x - y ∈ M := by
      have ee : z = x-y := Subtype.ext (by
        change z.val = x.val - y.val
        rw [hx.1,hz.1,he,sub_sub_sub_cancel_right]
        exact he')
      exact ee ▸ hz'
    exact Submodule.mem_sup.mpr ⟨_,hxy,y,Submodule.subset_span hy,sub_add_cancel _ _⟩

end TopComb.TowerWork
