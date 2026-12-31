import RandomThresholds.PlanarEnumerationPairRelocate
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [LinearOrder V] in theorem merge_permutations_overlap
    {S T S' T' : Set V} (e g : Equiv.Perm V)
    (he : e '' S=S') (hg : g '' T=T')
    (hc : e '' (S∩T)=S'∩T') (hag : ∀ v∈S∩T,e v=g v) :
    ∃ p : Equiv.Perm V, (∀ v∈S,p v=e v) ∧ (∀ v∈T,p v=g v) := by
  classical
  let f : ↥(S∪T) → V := fun v => if v.val∈S then e v.val else g v.val
  have hfe : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    unfold f at hab
    split_ifs at hab with ha hb hb
    · exact e.injective hab
    · have ha' : e a.val∈S' := he ▸ ⟨a.val,ha,rfl⟩
      have hb' : g b.val∈T' := hg ▸ ⟨b.val,b.2.resolve_left hb,rfl⟩
      have hm : e a.val∈S'∩T' := ⟨ha',hab.symm ▸ hb'⟩
      rw [← hc] at hm
      obtain ⟨v,hv,hva⟩ := hm
      have h := e.injective hva
      exact h.symm.trans (g.injective ((hag v hv).symm.trans (hva.trans hab)))
    · have ha' : g a.val∈T' := hg ▸ ⟨a.val,a.2.resolve_left ha,rfl⟩
      have hb' : e b.val∈S' := he ▸ ⟨b.val,hb,rfl⟩
      have hm : e b.val∈S'∩T' := ⟨hb',hab ▸ ha'⟩
      rw [← hc] at hm
      obtain ⟨v,hv,hvb⟩ := hm
      exact (g.injective (hab.trans (hvb.symm.trans (hag v hv)))).trans (e.injective hvb)
    · exact g.injective hab
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : ↥(S∪T)→V) f
    Subtype.coe_injective hfe
  refine ⟨p,?_,?_⟩
  · intro v hv
    have hh := hp ⟨v,Or.inl hv⟩
    simpa [f,hv] using hh
  · intro v hv
    have hh := hp ⟨v,Or.inr hv⟩
    by_cases hs : v∈S
    · simpa [f,hs,hag v ⟨hs,hv⟩] using hh
    · simpa [f,hs] using hh

theorem merge_disk_pair_charts {A B A' B' : PC V} {x z x' z' : V}
    (hI : A⊓B=simplex {x,z}) (hI' : A'⊓B'=simplex {x',z'})
    (e g : Equiv.Perm V) (he : A.map e=A') (hg : B.map g=B')
    (hex : e x=x') (hez : e z=z') (hgx : g x=x') (hgz : g z=z') :
    ∃ p : Equiv.Perm V, A.map p=A' ∧ B.map p=B' ∧
      (∀ v∈A.vertices,p v=e v) ∧ (∀ v∈B.vertices,p v=g v) := by
  have hS := congrArg PreAbstractSimplicialComplex.vertices hI
  have hT := congrArg PreAbstractSimplicialComplex.vertices hI'
  rw [vertices_inf_eq,vertices_simplex_eq] at hS hT
  have he' := congrArg PreAbstractSimplicialComplex.vertices he
  have hg' := congrArg PreAbstractSimplicialComplex.vertices hg
  rw [vertices_map_perm] at he' hg'
  have hc : e '' (A.vertices∩B.vertices)=A'.vertices∩B'.vertices := by
    rw [hS,hT]
    simp [hex,hez]
  have hag : ∀ v∈A.vertices∩B.vertices,e v=g v := by
    intro v hv
    rw [hS] at hv
    simp only [Finset.mem_coe,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hex.trans hgx.symm
    · exact hez.trans hgz.symm
  obtain ⟨p,hpA,hpB⟩ := merge_permutations_overlap e g he' hg' hc hag
  refine ⟨p,?_,?_,hpA,hpB⟩
  · rw [map_eq_on_disk_vertices A p e hpA,he]
  · rw [map_eq_on_disk_vertices B p g hpB,hg]

#print axioms merge_permutations_overlap
#print axioms merge_disk_pair_charts
end RandomThresholds.PlanarEnumeration
