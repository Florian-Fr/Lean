module

public import TopComb.Elser.Marking

/-! # Components under edge contraction -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

/-- Remove a single labelled edge. -/
def Graph.del (G : Graph V E) (e : E) : Graph V E where
  v := G.v
  e := G.e.erase e
  l := G.l
  r := G.r
  ends := fun a ha => G.ends a (mem_erase.mp ha).2

/-- Identify the left endpoint with the right endpoint. -/
def Graph.q (G : Graph V E) (e : E) (z : V) := if z = G.l e then G.r e else z

theorem q_mem (ha : e ∈ G.e) (hne : G.l e ≠ G.r e) (hx : x ∈ G.v) :
    G.q e x ∈ G.v.erase (G.l e) := by
  unfold Graph.q
  split
  · exact mem_erase.mpr ⟨hne.symm,(G.ends e ha).2⟩
  next h => exact mem_erase.mpr ⟨h,hx⟩

/-- Contraction deletes the edge and retains all other edge labels, so
every edge parallel to the contracted one becomes a loop. -/
def Graph.contract (G : Graph V E) (e : E) (ha : e ∈ G.e) (hne : G.l e ≠ G.r e) :
    Graph V E where
  v := G.v.erase (G.l e)
  e := G.e.erase e
  l := G.q e ∘ G.l
  r := G.q e ∘ G.r
  ends := fun a h =>
    ⟨q_mem ha hne (G.ends a (mem_erase.mp h).2).1,
     q_mem ha hne (G.ends a (mem_erase.mp h).2).2⟩

variable (ha : e ∈ G.e) (hne : G.l e ≠ G.r e)

theorem flat_pull {P : V → Prop} (h : (G.contract e ha hne).Flat D P) :
    G.Flat (insert e D) (P ∘ G.q e) := by
  intro a he
  rcases mem_insert.mp he with rfl|h'
  · simp [Graph.q,hne.symm]
  exact h _ h'

theorem flat_factor {P : V → Prop} (h : G.Flat (insert e D) P) (x : V) :
    P (G.q e x) ↔ P x := by
  unfold Graph.q
  split
  next h' => rw [h']; exact (h _ (mem_insert_self ..)).symm
  rfl

theorem link_contract :
    G.Link (insert e D) x y ↔ (G.contract e ha hne).Link D (G.q e x) (G.q e y) := by
  constructor
  · exact fun h P hp => h _ (flat_pull ha hne hp)
  intro h P hp
  have he : (G.contract e ha hne).Flat D P := fun a h' =>
    (flat_factor hp _).trans ((hp _ (mem_insert_of_mem h')).trans (flat_factor hp _).symm)
  exact (flat_factor hp _).symm.trans ((h _ he).trans (flat_factor hp _))

theorem contract_conn (hg : G.Conn) : (G.contract e ha hne).Conn := by
  intro x hx y hy
  have he : insert e (G.e.erase e) = G.e := insert_erase ha
  obtain ⟨hx',hx⟩ := mem_erase.mp hx
  obtain ⟨hy',hy⟩ := mem_erase.mp hy
  have h : G.Link (insert e (G.e.erase e)) x y := he.symm ▸ hg x hx y hy
  change (G.contract e ha hne).Link (G.e.erase e) x y
  simpa only [Graph.q,hx',hy',ite_false] using (link_contract ha hne).mp h

/-- Pullback of a vertex set under contraction. -/
def Graph.pull (G : Graph V E) (e : E) (W : Finset V) :=
  G.v.filter fun z => G.q e z ∈ W

theorem q_pull (hw : W ⊆ (G.contract e ha hne).v) : (G.pull e W).image (G.q e) = W := by
  refine Subset.antisymm (image_subset_iff.mpr fun _ h => (mem_filter.mp h).2) ?_
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_erase.mp (hw hy)
  have he : G.q e y = y := by simp [Graph.q,h₁]
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨h₂,he.symm ▸ hy⟩,he⟩

theorem pull_q (hw : W ⊆ G.v) (hc : G.Component (insert e D) W) :
    G.pull e (W.image (G.q e)) = W := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp h).2
    exact (flat_factor hc.2.2 z).mp (he ▸ (flat_factor hc.2.2 x).mpr hx)
  exact fun h => mem_filter.mpr ⟨hw h,mem_image_of_mem _ h⟩

theorem comp_image (hw : W ⊆ G.v) (hc : G.Component (insert e D) W) (hd : D ⊆ G.e) :
    (G.contract e ha hne).Component D (W.image (G.q e)) := by
  refine ⟨hc.1.image _,?_,?_⟩
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (link_contract ha hne).mp (hc.2.1 x hx y hy)
  · have he (x) (hx : x ∈ G.v) : G.q e x ∈ W.image (G.q e) ↔ x ∈ W := by
      conv_rhs => rw [← pull_q hw hc]
      simp [Graph.pull,hx]
    intro a h
    exact (he _ (G.ends _ (hd h)).1).trans ((hc.2.2 a (mem_insert_of_mem h)).trans
      (he _ (G.ends _ (hd h)).2).symm)

theorem comp_pull (hw : W ⊆ (G.contract e ha hne).v)
    (hc : (G.contract e ha hne).Component D W) (hd : D ⊆ G.e) :
    G.Component (insert e D) (G.pull e W) := by
  refine ⟨?_,?_,?_⟩
  · have h := hc.1
    rw [← q_pull ha hne hw] at h
    exact image_nonempty.mp h
  · intro x hx y hy
    exact (link_contract ha hne).mpr
      (hc.2.1 _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  intro a h
  have hh := G.ends a (insert_subset ha hd h)
  simp only [Graph.pull,mem_filter,hh.1,hh.2,true_and]
  exact flat_pull ha hne hc.2.2 a h

end TopComb.Elser
