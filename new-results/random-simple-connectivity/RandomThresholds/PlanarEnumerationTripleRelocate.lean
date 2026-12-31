import RandomThresholds.PlanarEnumerationForestOrder
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

theorem relocate_set_triple {S T : Set V} {a b c x y z : V}
    (ha : a∈S) (hb : b∈S) (hc : c∈S) (hx : x∈T) (hy : y∈T) (hz : z∈T)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hsize : S.ncard+T.ncard ≤ Nat.card V+1) :
    ∃ p : Equiv.Perm V, p x=a ∧ p y=b ∧ p z=c ∧ S∩(p '' T)={a,b,c} := by
  classical
  obtain ⟨p,hpx,hpy,hi⟩ := relocate_set_pair ha hb hx hy hab hxy hsize
  have hpzA : p z≠a := fun h => hxz (p.injective (hpx.trans h.symm))
  have hpzB : p z≠b := fun h => hyz (p.injective (hpy.trans h.symm))
  have hpzS : p z∉S := by
    intro hm
    have hh : p z∈S∩(p '' T) := ⟨hm,⟨z,hz,rfl⟩⟩
    rw [hi] at hh
    exact hh.elim hpzA hpzB
  have hcT : c∉p '' T := by
    intro hm
    have hh : c∈S∩(p '' T) := ⟨hc,hm⟩
    rw [hi] at hh
    exact hh.elim (fun h => hac h.symm) (fun h => hbc h.symm)
  let q := p.trans (Equiv.swap (p z) c)
  have hqx : q x=a := by simp [q,hpx,Equiv.swap_apply_of_ne_of_ne,hpzA.symm,hac]
  have hqy : q y=b := by simp [q,hpy,Equiv.swap_apply_of_ne_of_ne,hpzB.symm,hbc]
  have hqz : q z=c := by simp [q]
  refine ⟨q,hqx,hqy,hqz,?_⟩
  ext v
  constructor
  · rintro ⟨hv,u,hu,rfl⟩
    by_cases huz : u=z
    · subst u
      exact Or.inr (Or.inr hqz)
    · have hne : p u≠p z := fun h => huz (p.injective h)
      have hnc : p u≠c := fun h => hcT ⟨u,hu,h⟩
      have hq : q u=p u := by simp [q,Equiv.swap_apply_of_ne_of_ne,hne,hnc]
      have hm : p u∈S∩(p '' T) := ⟨hq ▸ hv,⟨u,hu,rfl⟩⟩
      rw [hi] at hm
      exact hm.elim (fun h => Or.inl (hq.trans h)) (fun h => Or.inr (Or.inl (hq.trans h)))
  · rintro (rfl|rfl|rfl)
    · exact ⟨ha,⟨x,hx,hqx⟩⟩
    · exact ⟨hb,⟨y,hy,hqy⟩⟩
    · exact ⟨hc,⟨z,hz,hqz⟩⟩

theorem relocate_triangle_disk (K : PC V) (D : OrderedDisk V 0)
    {a b c : V} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hT : ({a,b,c}:Finset V)∈K)
    (hsize : K.vertices.ncard+D.disk.vertices.ncard ≤ Nat.card V+1) :
    ∃ R : OrderedDisk V 0, OrderedDisk.Rel D R ∧
      R.order 0=a ∧ R.order 1=b ∧ R.order 2=c ∧
      K.vertices∩R.disk.vertices=({a,b,c}:Finset V) := by
  have ha := mem_vertices_of_mem hT (show a∈({a,b,c}:Finset V) by simp)
  have hb := mem_vertices_of_mem hT (show b∈({a,b,c}:Finset V) by simp)
  have hc := mem_vertices_of_mem hT (show c∈({a,b,c}:Finset V) by simp)
  have hxy : D.order 0≠D.order 1 := fun h => by have hh := congrArg Fin.val (D.injective h); simp at hh
  have hxz : D.order 0≠D.order 2 := fun h => by have hh := congrArg Fin.val (D.injective h); simp at hh
  have hyz : D.order 1≠D.order 2 := fun h => by have hh := congrArg Fin.val (D.injective h); simp at hh
  obtain ⟨p,h0,h1,h2,hI⟩ := relocate_set_triple ha hb hc (orderedDisk_order_vertex D 0)
    (orderedDisk_order_vertex D 1) (orderedDisk_order_vertex D 2) hab hac hbc hxy hxz hyz hsize
  refine ⟨D.relabel p,D.relabel_rel p,h0,h1,h2,?_⟩
  change K.vertices∩(D.disk.map p).vertices=_
  rw [vertices_map_perm,hI]
  ext v
  simp

#print axioms relocate_triangle_disk
end RandomThresholds.PlanarEnumeration
