module

public import TopComb.SphereReconstruction.FirstFacet
import Mathlib.Tactic.Tauto

/-!
# Cuts on dual polygons

A symmetric marking of edges is a cut if it records changes of a
two-coloring. When extending a coloring to a new vertex, compatibility
at two neighbors follows from a dual polygon through them on which the
marking is a cut. Only the degree-two property of polygons is needed.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*}

/-- The marked edges in the induced graph are exactly those changing color. -/
def Colors (G : SimpleGraph V) (S : Set V) (m : V → V → Prop) (p : V → Prop) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → ((p v ↔ p w) ↔ ¬ m v w)

/-- Existence of a two-coloring realizing the marking. -/
def IsCut (G : SimpleGraph V) (S : Set V) (m : V → V → Prop) : Prop :=
  ∃ p, Colors G S m p

variable {G : SimpleGraph V} {S U C : Set V} {t v w : V} {m : V → V → Prop}
  {p : V → Prop}

/-- A regular induced subgraph of degree two. -/
def Polygon (G : SimpleGraph V) (U : Set V) : Prop :=
  ∀ u ∈ U, (G.neighborSet u ∩ U).ncard = 2

variable [Finite V]

theorem Polygon.frame_pair (h : Polygon G U) (ht : t ∈ U)
    (hv : v ∈ G.neighborSet t ∩ U) (hw : w ∈ G.neighborSet t ∩ U) (hne : v ≠ w) :
    G.neighborSet t ∩ U = {v,w} :=
  (eq_of_subset_of_ncard_le (insert_subset hv (singleton_subset_iff.mpr hw))
    (by rw [h t ht,ncard_pair hne])).symm

/-- A subset of a polygon cannot have a single vertex of odd degree. -/
theorem Polygon.close (h : Polygon G U) (hC : C ⊆ U) (ht : t ∈ C)
    (hv : v ∈ G.neighborSet t ∩ C)
    (hc : ∀ u ∈ C, u ≠ t → G.neighborSet u ∩ U ⊆ C) :
    G.neighborSet t ∩ U ⊆ C := by
  intro w hw
  by_contra hn
  have he := h.frame_pair (hC ht) ⟨hv.1,hC hv.2⟩ hw (fun e => hn (e ▸ hv.2))
  have hs : G.neighborSet t ∩ C = {v} := by
    refine (Set.Subset.antisymm ?_ (singleton_subset_iff.mpr hv))
    intro u hu
    have hu' : u ∈ G.neighborSet t ∩ U := ⟨hu.1,hC hu.2⟩
    rw [he] at hu'
    rcases hu' with heq | heq
    · exact heq
    · exact (hn ((show u = w from heq) ▸ hu.2)).elim
  obtain ⟨u,hu,hut,ho⟩ := odd_neighbor (G := G) ht (hs ▸ ncard_singleton v)
  have he' : G.neighborSet u ∩ C = G.neighborSet u ∩ U :=
    Set.Subset.antisymm (inter_subset_inter_right _ hC) fun x hx => ⟨hx.1,hc u hu hut hx⟩
  rw [he',h u (hC hu)] at ho
  exact (by decide : ¬ Odd 2) ho

/-- A single marked edge is impossible on a polygon carrying a cut. -/
theorem Polygon.not_single (h : Polygon G U) (hm : IsCut G U m)
    (ht : t ∈ U) (hw : w ∈ U) (htw : G.Adj t w) (hmark : m t w)
    (hone : ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → m a b →
      (a = t ∧ b = w) ∨ (a = w ∧ b = t)) : False := by
  obtain ⟨p,hp⟩ := hm
  let C := {u ∈ U | p u ↔ p t}
  have hC : C ⊆ U := fun _ hu => hu.1
  have htC : t ∈ C := ⟨ht,Iff.rfl⟩
  have hwC : w ∉ C := fun hh => ((hp t ht w hw htw).mp hh.2.symm) hmark
  obtain ⟨v,hv,hne⟩ : ∃ v ∈ G.neighborSet t ∩ U, v ≠ w := by
    by_contra! he
    have hs := ncard_le_one_iff (toFinite (G.neighborSet t ∩ U)) |>.mpr
      (fun ha hb => (he _ ha).trans (he _ hb).symm)
    rw [h t ht] at hs
    omega
  have hvC : v ∈ C := by
    refine ⟨hv.2,((hp t ht v hv.2 hv.1).mpr fun hx => ?_).symm⟩
    rcases hone t ht v hv.2 hv.1 hx with hh | hh
    · exact hne hh.2
    · exact htw.ne hh.1
  apply hwC
  apply h.close hC htC (v := v) ⟨hv.1,hvC⟩ _ ⟨htw,hw⟩
  rintro u hu hut a ⟨hua,ha⟩
  refine ⟨ha, Iff.trans ((hp u hu.1 a ha hua).mpr fun hx => ?_).symm hu.2⟩
  rcases hone u hu.1 a ha hua hx with hh | hh
  · exact hut hh.1
  · exact hwC (hh.1 ▸ hu)

/-- The two neighbors of a new vertex prescribe the same color if their
incident edges belong to a polygon on which the marking is a cut. -/
theorem Colors.agree (hp : Colors G S m p)
    (h : Polygon G U) (ht : t ∈ U) (hu : U ⊆ insert t S) (hm : IsCut G U m)
    (hv : v ∈ G.neighborSet t ∩ U) (hw : w ∈ G.neighborSet t ∩ U) :
    ((p v ↔ ¬ m t v) ↔ (p w ↔ ¬ m t w)) := by
  obtain ⟨q,hq⟩ := hm
  let C := {u ∈ U | u = t ∨ ((p u ↔ q u) ↔ (p v ↔ q v))}
  have hC : C ⊆ U := fun _ e => e.1
  have htC : t ∈ C := ⟨ht,.inl rfl⟩
  have hvC : v ∈ C := ⟨hv.2,.inr Iff.rfl⟩
  have hold (a : V) (ha : a ∈ U) (hne : a ≠ t) : a ∈ S :=
    (mem_insert_iff.mp (hu ha)).resolve_left hne
  have hwC : w ∈ C := by
    apply h.close hC htC (v := v) ⟨hv.1,hvC⟩ _ hw
    rintro a ha hat b ⟨hab,hb⟩
    refine ⟨hb,or_iff_not_imp_left.mpr fun hbt => ?_⟩
    have he := (hp a (hold a ha.1 hat) b (hold b hb hbt) hab).trans (hq a ha.1 b hb hab).symm
    refine Iff.trans ?_ (ha.2.resolve_left hat)
    tauto
  have he := hwC.2.resolve_left (show G.Adj t w from hw.1).ne.symm
  rw [← hq t ht v hv.2 hv.1,← hq t ht w hw.2 hw.1]
  tauto

omit [Finite V] in
theorem Colors.extend (hp : Colors G S m p) (hs : ∀ a b, m a b ↔ m b a)
    (ht : t ∉ S) (h : ∀ a ∈ G.neighborSet t ∩ S, ∀ b ∈ G.neighborSet t ∩ S,
      ((p a ↔ ¬ m t a) ↔ (p b ↔ ¬ m t b))) : IsCut G (insert t S) m := by
  classical
  let c := ∃ a ∈ G.neighborSet t ∩ S, p a ↔ ¬ m t a
  have he (a) (ha : a ∈ G.neighborSet t ∩ S) : c ↔ (p a ↔ ¬ m t a) :=
    ⟨by rintro ⟨b,hb,k⟩; exact (h _ hb _ ha).mp k,fun k => ⟨_,ha,k⟩⟩
  refine ⟨fun a => if a = t then c else p a,?_⟩
  have hne : ∀ a ∈ S, a ≠ t := fun a ha e => ht (e ▸ ha)
  rintro a (rfl | ha) b (rfl | hb) hab
  · exact (hab.ne rfl).elim
  · simp only [ite_true,ite_eq_right (hne b hb),he b ⟨hab,hb⟩]
    tauto
  · simp only [ite_true,ite_eq_right (hne a ha),he a ⟨hab.symm,ha⟩]
    rw [hs a]
    tauto
  · simp only [ite_eq_right (hne a ha),ite_eq_right (hne b hb)]
    exact hp _ ha _ hb hab

end TopComb.SphereReconstruction
