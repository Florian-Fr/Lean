import RandomThresholds.PlanarEnumerationSplitUnique
import Mathlib.Logic.Equiv.Fintype
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [LinearOrder V] in
/-- Two finite piecewise relabelings agreeing at a common single vertex
extend to a common permutation of the ambient labels. -/
theorem merge_permutations_singleton
    {S T S' T' : Set V} {z z' : V}
    (hS : S ∩ T={z}) (hT : S'∩T'={z'})
    (e g : Equiv.Perm V) (he : e '' S = S') (hg : g '' T=T')
    (hez : e z=z') (hgz : g z=z') :
    ∃ p : Equiv.Perm V, (∀ v∈S,p v=e v) ∧ (∀ v∈T,p v=g v) := by
  classical
  let f : ↥(S∪T) → V := fun v => if v.val∈S then e v.val else g v.val
  have hfe : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    unfold f at hab
    split_ifs at hab with ha hb hb
    · exact e.injective hab
    · have hbT : b.val∈T := b.2.resolve_left hb
      have ha' : e a.val∈S' := he ▸ ⟨a.val,ha,rfl⟩
      have hb' : g b.val∈T' := hg ▸ ⟨b.val,hbT,rfl⟩
      have hcommon : e a.val∈S'∩T' := ⟨ha',hab.symm ▸ hb'⟩
      rw [hT,Set.mem_singleton_iff] at hcommon
      exact (e.injective (hcommon.trans hez.symm)).trans
        (g.injective (hab.symm.trans (hcommon.trans hgz.symm))).symm
    · have haT : a.val∈T := a.2.resolve_left ha
      have ha' : g a.val∈T' := hg ▸ ⟨a.val,haT,rfl⟩
      have hb' : e b.val∈S' := he ▸ ⟨b.val,hb,rfl⟩
      have hcommon : e b.val∈S'∩T' := ⟨hb',hab ▸ ha'⟩
      rw [hT,Set.mem_singleton_iff] at hcommon
      exact (g.injective (hab.trans (hcommon.trans hgz.symm))).trans
        (e.injective (hcommon.trans hez.symm)).symm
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
    · have hz : v∈S∩T := ⟨hs,hv⟩
      rw [hS,Set.mem_singleton_iff] at hz
      subst v
      simpa [f,hs,hez,hgz] using hh
    · simpa [f,hs] using hh

omit [Finite V] in theorem map_eq_on_disk_vertices (K : PC V) (p q : Equiv.Perm V)
    (he : ∀ v∈K.vertices,p v=q v) : K.map p=K.map q := by
  have himage : ∀ f∈K, f.image p=f.image q := by
    intro f hf
    apply Finset.image_congr
    intro v hv
    exact he v ((K.isRelLowerSet_faces hf).2 (singleton_subset_iff.mpr hv) (by simp))
  apply SetLike.ext
  intro f
  rw [mem_map_iff,mem_map_iff]
  constructor
  · rintro ⟨s,hs,hf⟩
    exact ⟨s,hs,(himage s hs).symm.trans hf⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨s,hs,(himage s hs).trans hf⟩

theorem merge_disk_charts {A B A' B' : PC V} {z z' : V}
    (hI : A⊓B=simplex {z}) (hI' : A'⊓B'=simplex {z'})
    (e g : Equiv.Perm V) (he : A.map e=A') (hg : B.map g=B')
    (hez : e z=z') (hgz : g z=z') :
    ∃ p : Equiv.Perm V, A.map p=A' ∧ B.map p=B' ∧
      (∀ v∈A.vertices,p v=e v) ∧ (∀ v∈B.vertices,p v=g v) := by
  have hS := congrArg PreAbstractSimplicialComplex.vertices hI
  have hT := congrArg PreAbstractSimplicialComplex.vertices hI'
  rw [vertices_inf_eq,vertices_simplex_eq,Finset.coe_singleton] at hS hT
  have he' := congrArg PreAbstractSimplicialComplex.vertices he
  have hg' := congrArg PreAbstractSimplicialComplex.vertices hg
  rw [vertices_map_perm] at he' hg'
  obtain ⟨p,hpA,hpB⟩ := merge_permutations_singleton hS hT e g he' hg' hez hgz
  refine ⟨p,?_,?_,hpA,hpB⟩
  · rw [map_eq_on_disk_vertices A p e hpA,he]
  · rw [map_eq_on_disk_vertices B p g hpB,hg]

#print axioms merge_disk_charts
end RandomThresholds.PlanarEnumeration
