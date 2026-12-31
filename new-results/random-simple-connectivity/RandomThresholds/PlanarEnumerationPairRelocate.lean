import RandomThresholds.PlanarEnumerationTriangleChordGraft
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

/-- The spare ambient label permits singleton relocation, then a swap
to align the second root vertex without introducing any further overlap. -/
theorem relocate_set_pair {S T : Set V} {x z y w : V}
    (hx : x∈S) (hz : z∈S) (hy : y∈T) (hw : w∈T)
    (hxz : x≠z) (hyw : y≠w)
    (hsize : S.ncard+T.ncard ≤ Nat.card V+1) :
    ∃ p : Equiv.Perm V, p y=x ∧ p w=z ∧ S∩(p '' T)={x,z} := by
  classical
  obtain ⟨p,hp,hi⟩ := relocate_set_singleton hx hy hsize
  have hpw : p w≠x := fun he => hyw (p.injective (hp.trans he.symm))
  have hpwS : p w∉S := by
    intro hm
    have hh : p w∈S∩(p '' T) := ⟨hm,⟨w,hw,rfl⟩⟩
    rw [hi] at hh
    exact hpw hh
  have hzT : z∉p '' T := by
    intro hm
    have hh : z∈S∩(p '' T) := ⟨hz,hm⟩
    rw [hi] at hh
    exact hxz hh.symm
  let q := p.trans (Equiv.swap (p w) z)
  have hqy : q y=x := by simp [q,hp,Equiv.swap_apply_of_ne_of_ne,hpw.symm,hxz]
  have hqw : q w=z := by simp [q]
  refine ⟨q,hqy,hqw,?_⟩
  ext v
  constructor
  · rintro ⟨hv,u,hu,rfl⟩
    by_cases huw : u=w
    · subst u
      exact Or.inr hqw
    · have hne : p u≠p w := fun h => huw (p.injective h)
      have hnz : p u≠z := fun h => hzT ⟨u,hu,h⟩
      have hq : q u=p u := by simp [q,Equiv.swap_apply_of_ne_of_ne,hne,hnz]
      have hm : p u∈S∩(p '' T) := ⟨hq ▸ hv,⟨u,hu,rfl⟩⟩
      rw [hi] at hm
      exact Or.inl (hq.trans hm)
  · rintro (rfl|rfl)
    · exact ⟨hx,⟨y,hy,hqy⟩⟩
    · exact ⟨hz,⟨w,hw,hqw⟩⟩

theorem relocate_disk_pair {A B : PC V} {x z y w : V}
    (hxz : x≠z) (hyw : y≠w)
    (hA : ({x,z}:Finset V)∈A) (hB : ({y,w}:Finset V)∈B)
    (hsize : A.vertices.ncard+B.vertices.ncard ≤ Nat.card V+1) :
    ∃ p : Equiv.Perm V, p y=x ∧ p w=z ∧ A⊓B.map p=simplex {x,z} := by
  have hx : x∈A.vertices := (A.isRelLowerSet_faces hA).2 (by simp) (by simp)
  have hz : z∈A.vertices := (A.isRelLowerSet_faces hA).2 (by simp) (by simp)
  have hy : y∈B.vertices := (B.isRelLowerSet_faces hB).2 (by simp) (by simp)
  have hw : w∈B.vertices := (B.isRelLowerSet_faces hB).2 (by simp) (by simp)
  obtain ⟨p,hp,hw',hi⟩ := relocate_set_pair hx hz hy hw hxz hyw hsize
  refine ⟨p,hp,hw',?_⟩
  apply SetLike.ext
  intro f
  rw [mem_inf,mem_simplex]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨(A.isRelLowerSet_faces ha).1,?_⟩
    intro u hu
    have hm : u∈A.vertices∩(B.map p).vertices :=
      ⟨(A.isRelLowerSet_faces ha).2 (singleton_subset_iff.mpr hu) (by simp),
        ((B.map p).isRelLowerSet_faces hb).2 (singleton_subset_iff.mpr hu) (by simp)⟩
    rw [vertices_map_perm,hi] at hm
    simpa using hm
  · rintro ⟨hn,hs⟩
    have hAB : ({x,z}:Finset V)∈B.map p :=
      mem_map_iff.mpr ⟨{y,w},hB,by simp [hp,hw']⟩
    exact ⟨(A.isRelLowerSet_faces hA).2 hs hn,((B.map p).isRelLowerSet_faces hAB).2 hs hn⟩

#print axioms relocate_set_pair
#print axioms relocate_disk_pair
end RandomThresholds.PlanarEnumeration
