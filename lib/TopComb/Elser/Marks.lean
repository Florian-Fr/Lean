module

public import TopComb.Elser.Sides

/-! # Transferring marks across a vertex deletion -/

@[expose] public section
noncomputable section
namespace TopComb.Elser
open Finset
open scoped Classical

variable {V E : Type}

variable {G : Graph V E} {D : Finset E} {A U W : Finset V} {x y : V} {e : E}

theorem Graph.Hits.mono (h : G.Hits U) (hs : U ⊆ W) : G.Hits W := by
  intro x A ha
  obtain ⟨u,hu,hua⟩ := h ha
  exact ⟨u,hs hu,hua⟩

theorem Graph.Hits.ignore_cut (h : G.Hits (insert x U)) (hg : G.Conn) (hx : G.Cut x) :
    G.Hits U := by
  intro y A ha
  obtain ⟨u,hu,hua⟩ := h ha
  rcases mem_insert.mp hu with rfl|h'
  · obtain ⟨B,hb,hby⟩ := hx.avoid y
    obtain ⟨v,hv,hvb⟩ := h hb
    exact ⟨v,(mem_insert.mp hv).resolve_left (fun e => hb.out (e ▸ hvb)),
      ha.within hb hg hua hby hvb⟩
  exact ⟨u,h',hua⟩

theorem Graph.Hits.transfer (h : G.Hits (insert x U)) :
    (G.drop x).Hits (U ∪ G.nb x) := by
  intro y A ha
  by_contra! hn
  have hout : x ∉ A := fun hx => (mem_erase.mp (ha.mem hx)).1 rfl
  have hg : G.Side y A := by
    refine ⟨(mem_erase.mp ha.base).2,ha.ne,fun z hz =>
      mem_erase.mpr ⟨(mem_erase.mp (ha.sub hz)).1,(mem_erase.mp (ha.mem hz)).2⟩,?_⟩
    intro u hu v hv hn'
    have hvx : v ≠ x := by
      rintro rfl
      exact hn u (mem_union_right _ (nb_symm hv)) hu
    exact ha.closed u hu v (nb_drop.mpr
      ⟨hv,(mem_erase.mp (ha.mem hu)).1,hvx⟩) hn'
  obtain ⟨z,hz,hza⟩ := h hg
  exact hn z (mem_union_left _ ((mem_insert.mp hz).resolve_left
    (by rintro rfl; contradiction))) hza

theorem Graph.Side.avoid (ha : G.Side y A) (hxa : x ∉ A) (hy : y ≠ x) :
    (G.drop x).Side y A := by
  have hn (u) (hu : u ∈ A) : u ≠ x := fun he => hxa (he ▸ hu)
  refine ⟨mem_erase.mpr ⟨hy,ha.base⟩,ha.ne,fun u hu =>
    mem_erase.mpr ⟨(mem_erase.mp (ha.sub hu)).1,
      mem_erase.mpr ⟨hn u hu,ha.mem hu⟩⟩,?_⟩
  exact fun u hu v hv => ha.closed u hu v (nb_drop.mp hv).1

theorem hits_lift (h : (G.drop x).Hits (U ∪ G.nb x)) (hx : (G.drop x).Conn)
    (hu : U.Nonempty) (hs : U ⊆ (G.drop x).v) : G.Hits (insert x U) := by
  intro y A ha
  by_cases hy : y = x
  · subst y
    obtain ⟨u,hu⟩ := hu
    exact ⟨u,mem_insert_of_mem hu,ha.all hx (hs hu)⟩
  by_cases hxa : x ∈ A
  · exact ⟨x,mem_insert_self ..,hxa⟩
  obtain ⟨z,hz,hza⟩ := h (ha.avoid hxa hy)
  rcases mem_union.mp hz with hzu|hzn
  · exact ⟨z,mem_insert_of_mem hzu,hza⟩
  exact (hxa (ha.closed z hza x (nb_symm hzn) (Ne.symm hy))).elim

theorem nb_lift (h : (G.drop x).Hits (G.nb x)) (hx : (G.drop x).Conn)
    (hy : y ∈ G.v) : (G.drop y).Conn := by
  by_cases he : y = x
  · exact he.symm ▸ hx
  by_contra hn
  obtain ⟨A,ha,hxa⟩ := Graph.Cut.avoid (G := G) ⟨hy,hn⟩ x
  obtain ⟨z,hz,hza⟩ := h (ha.avoid hxa he)
  exact hxa (ha.closed z hza x (nb_symm hz) (Ne.symm he))


/-- Absence of cut vertices. -/
def Graph.Solid (G : Graph V E) := ∀ y ∈ G.v, (G.drop y).Conn

theorem Graph.Solid.two (h : G.Solid) (hx : x ∈ G.v) (hy : y ∈ G.v) (hne : x ≠ y) :
    G.Hits {x,y} := by
  intro z A ha
  by_cases hz : y = z
  · subst z
    exact ⟨x,by simp,ha.all (h y ha.base) (mem_erase.mpr ⟨hne,hx⟩)⟩
  exact ⟨y,by simp,ha.all (h z ha.base) (mem_erase.mpr ⟨hz,hy⟩)⟩

theorem Graph.Solid.hits_nb (h : G.Solid) (hx : x ∈ G.v) : (G.drop x).Hits (G.nb x) := by
  intro y A ha
  obtain ⟨hn,hy⟩ := mem_erase.mp ha.base
  obtain ⟨z,hz,hza⟩ := (h.two hx hy hn.symm).transfer ha
  exact ⟨z,(mem_union.mp hz).resolve_left (fun he =>
    ha.out (mem_singleton.mp he ▸ hza)),hza⟩

end TopComb.Elser
