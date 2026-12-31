import RandomThresholds.PlanarEnumerationSplitCharts
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [LinearOrder V] in
/-- Given enough ambient labels, move the second finite vertex set so
that it meets the first exactly at a prescribed vertex. -/
theorem relocate_set_singleton
    {S T : Set V} {x y : V} (hx : x∈S) (hy : y∈T)
    (hsize : S.ncard+T.ncard ≤ Nat.card V+1) :
    ∃ p : Equiv.Perm V, p y=x ∧ S∩(p '' T)={x} := by
  classical
  have hcap : (T \ {y}).ncard ≤ Sᶜ.ncard := by
    rw [Set.ncard_sdiff_singleton_of_mem hy,Set.ncard_compl]
    have hTpos : 0<T.ncard := by
      have hh := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hy)
      simp only [Set.ncard_singleton] at hh
      omega
    omega
  let : Fintype ↥(T \ {y}) := Fintype.ofFinite _
  let : Fintype ↥Sᶜ := Fintype.ofFinite _
  have hcard : Fintype.card ↥(T \ {y}) ≤ Fintype.card ↥Sᶜ := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact hcap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f : ↥T → V := fun v => if hv : v.val=y then x else (e ⟨v.val,v.2,hv⟩).val
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    unfold f at he
    split_ifs at he with ha hb hb
    · exact ha.trans hb.symm
    · have hm := (e ⟨b.val,b.2,hb⟩).2
      exact False.elim (hm (he ▸ hx))
    · have hm := (e ⟨a.val,a.2,ha⟩).2
      exact False.elim (hm (he.symm ▸ hx))
    · have h' : e ⟨a.val,a.2,ha⟩ = e ⟨b.val,b.2,hb⟩ := Subtype.ext he
      exact congrArg (fun v : ↥(T \ {y}) => v.val) (e.injective h')
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : ↥T→V) f Subtype.coe_injective hf
  have hpy : p y=x := by have hh := hp ⟨y,hy⟩; simpa [f] using hh
  refine ⟨p,hpy,?_⟩
  ext v
  constructor
  · rintro ⟨hv,w,hw,rfl⟩
    by_cases he : w=y
    · subst w
      exact hpy
    · have hh := hp ⟨w,hw⟩
      simp [f,he] at hh
      exact False.elim ((e ⟨w,hw,he⟩).2 (hh ▸ hv))
  · intro hv
    have hvx : v=x := hv
    subst v
    exact ⟨hx,⟨y,hy,hpy⟩⟩

theorem relocate_disk_singleton {A B : PC V} {x y : V}
    (hx : x∈A.vertices) (hy : y∈B.vertices)
    (hsize : A.vertices.ncard+B.vertices.ncard ≤ Nat.card V+1) :
    ∃ p : Equiv.Perm V, p y=x ∧ A⊓B.map p=simplex {x} := by
  obtain ⟨p,hp,hi⟩ := relocate_set_singleton hx hy hsize
  refine ⟨p,hp,?_⟩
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
    exact mem_singleton.mpr (Set.mem_singleton_iff.mp hm)
  · rintro ⟨hne,hsub⟩
    have he : f={x} := eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact hne.card_pos)
    subst f
    exact ⟨hx,mem_map_iff.mpr ⟨{y},hy,by simp [hp]⟩⟩

#print axioms relocate_disk_singleton
end RandomThresholds.PlanarEnumeration
