import RandomThresholds.PlanarEnumerationFamilyRootUnique
import RandomThresholds.PlanarEnumerationFamilyRelabel
import Mathlib.Logic.Equiv.Fintype

namespace RandomThresholds.PlanarEnumeration
open Finset Set Function PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem valid_family_nodup (b : IrredBlock V) (fam : RootFamily V)
    (h : ValidRootFamily b fam) : fam.Nodup := by
  induction fam with
  | nil => simp
  | cons a as ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun hm => (h.2.2.2.2.2.2.1 a hm).1 rfl,ih h.2.2.2.2.2.2.2⟩

/-- Assemble compatible relabelings on all the children simultaneously.
Outside the root block the child vertex sets are disjoint, and each
chosen child permutation fixes the attachment triangle pointwise. -/
theorem family_parent_rel (b : IrredBlock V) (fam gam : RootFamily V)
    (hf : ValidRootFamily b fam) (hg : ValidRootFamily b gam)
    {S R : PC V} (hS : RealizesRootFamily b fam S) (hR : RealizesRootFamily b gam R)
    (hmatch : ∀ a∈fam,∃ c∈gam,a.1=c.1 ∧ ∃ p : Equiv.Perm V,
      a.2.map p=c.2 ∧ ∀ v∈a.1,p v=v)
    (hrev : ∀ c∈gam,∃ a∈fam,a.1=c.1) :
    ∃ p : Equiv.Perm V, S.map p=R ∧ ∀ v∈b.sphere.vertices,p v=v := by
  let Child := {a : Finset V × PC V // a∈fam}
  let dst (a : Child) := Classical.choose (hmatch a.val a.property)
  have hdst (a : Child) : dst a∈gam ∧ a.val.1=(dst a).1 ∧
      ∃ p : Equiv.Perm V,a.val.2.map p=(dst a).2 ∧ ∀ v∈a.val.1,p v=v :=
    Classical.choose_spec (hmatch a.val a.property)
  let perm (a : Child) : Equiv.Perm V := Classical.choose (hdst a).2.2
  have hp (a : Child) : a.val.2.map (perm a)=(dst a).2 ∧ ∀ v∈a.val.1,perm a v=v :=
    Classical.choose_spec (hdst a).2.2
  have chooseChild (v : S.vertices) (h : v.val∉b.sphere.vertices) :
      ∃ a : Child,v.val∈a.val.2.vertices := by
    obtain ⟨a,ha,hav⟩ := ((hS.vertices v.val).mp v.property).resolve_left h
    exact ⟨⟨a,ha⟩,hav⟩
  let child (v : S.vertices) (h : v.val∉b.sphere.vertices) : Child :=
    Classical.choose (chooseChild v h)
  have hchild (v : S.vertices) (h : v.val∉b.sphere.vertices) :
      v.val∈(child v h).val.2.vertices := Classical.choose_spec (chooseChild v h)
  let F : S.vertices→V := fun v => if h : v.val∈b.sphere.vertices then v.val
    else perm (child v h) v.val
  have Froot (v : S.vertices) (hv : v.val∈b.sphere.vertices) : F v=v.val := by dsimp only [F]; rw [dite_eq_left hv]
  have Fchild (a : Child) (v : S.vertices) (hv : v.val∈a.val.2.vertices) : F v=perm a v.val := by
    by_cases hb : v.val∈b.sphere.vertices
    · have hi : v.val∈b.sphere.vertices∩a.val.2.vertices := ⟨hb,hv⟩
      rw [(valid_family_member_all b fam hf a.val a.property).2.2.2.2.2] at hi
      rw [Froot v hb,(hp a).2 _ hi]
    · have hslot : (child v hb).val.1=a.val.1 := by
        by_contra hn
        exact hb (valid_family_cross b fam hf (child v hb).property a.property hn ⟨hchild v hb,hv⟩)
      have he : child v hb=a := Subtype.ext (valid_family_slot_inj b fam hf
        (child v hb).property a.property hslot)
      dsimp only [F]
      rw [dite_eq_right hb,he]
  have Fdst (a : Child) (v : S.vertices) (hv : v.val∈a.val.2.vertices) :
      F v∈(dst a).2.vertices := by
    rw [Fchild a v hv,← (hp a).1,vertices_map_perm,Set.mem_image_equiv]
    simpa using hv
  have Foutside (v : S.vertices) (hv : v.val∉b.sphere.vertices) : F v∉b.sphere.vertices := by
    intro hn
    let a := child v hv
    have hI : F v∈b.sphere.vertices∩(dst a).2.vertices := ⟨hn,Fdst a v (hchild v hv)⟩
    rw [(valid_family_member_all b gam hg (dst a) (hdst a).1).2.2.2.2.2,← (hdst a).2.1] at hI
    have hfix := (hp a).2 (F v) hI
    have he : v.val=F v := (perm a).injective ((Fchild a v (hchild v hv)).symm.trans hfix.symm)
    exact hv (he.symm ▸ hn)
  have hF : Injective F := by
    intro v w he
    by_cases hv : v.val∈b.sphere.vertices
    · by_cases hw : w.val∈b.sphere.vertices
      · exact Subtype.ext ((Froot v hv).symm.trans (he.trans (Froot w hw)))
      · exact False.elim (Foutside w hw (he ▸ ((Froot v hv).symm ▸ hv)))
    · by_cases hw : w.val∈b.sphere.vertices
      · exact False.elim (Foutside v hv (he.symm ▸ ((Froot w hw).symm ▸ hw)))
      · let a := child v hv
        let c := child w hw
        have hs : a.val.1=c.val.1 := by
          by_contra hn
          have hdstne : (dst a).1≠(dst c).1 := by rw [← (hdst a).2.1,← (hdst c).2.1]; exact hn
          exact Foutside v hv (valid_family_cross b gam hg (hdst a).1 (hdst c).1 hdstne
            ⟨Fdst a v (hchild v hv),he.symm ▸ Fdst c w (hchild w hw)⟩)
        have hac : a=c := Subtype.ext (valid_family_slot_inj b fam hf a.property c.property hs)
        apply Subtype.ext
        apply (perm a).injective
        calc
          _ = F v := (Fchild a v (hchild v hv)).symm
          _ = F w := he
          _ = perm c w.val := Fchild c w (hchild w hw)
          _ = _ := by rw [hac]
  obtain ⟨p,hpF⟩ := Equiv.Perm.exists_extending_pair (fun v:S.vertices => v.val) F Subtype.val_injective hF
  have hpRoot (v : V) (hv : v∈b.sphere.vertices) : p v=v := by
    let a : S.vertices := ⟨v,(hS.vertices v).mpr (Or.inl hv)⟩
    exact (hpF a).trans (Froot a hv)
  have hpChild (a : Child) (v : V) (hv : v∈a.val.2.vertices) : p v=perm a v := by
    let u : S.vertices := ⟨v,(hS.vertices v).mpr (Or.inr ⟨a.val,a.property,hv⟩)⟩
    exact (hpF u).trans (Fchild a u hv)
  have hRootMap : b.sphere.map p=b.sphere := by
    calc
      _ = b.sphere.map id := PreAbstractSimplicialComplex.map_congr hpRoot
      _ = _ := PreAbstractSimplicialComplex.map_id
  have hMapPair (a : Child) :
      (a.val.1.map p.toEmbedding,a.val.2.map p)=dst a := by
    apply Prod.ext
    · rw [← (hdst a).2.1]
      ext v
      constructor
      · intro hv
        obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
        change p u∈a.val.1
        rw [hpRoot u (mem_vertices_of_mem (valid_family_member_all b fam hf a.val a.property).1 hu)]
        exact hu
      · intro hv
        exact Finset.mem_map.mpr ⟨v,hv,hpRoot v (mem_vertices_of_mem
          (valid_family_member_all b fam hf a.val a.property).1 hv)⟩
    · rw [← (hp a).1]
      exact PreAbstractSimplicialComplex.map_congr (hpChild a)
  have hmem : ∀ a,a∈mapFamily p fam↔a∈gam := by
    intro a
    constructor
    · intro ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      change (u.1.map p.toEmbedding,u.2.map p)∈gam
      rw [hMapPair (⟨u,hu⟩ : Child)]
      exact (hdst ⟨u,hu⟩).1
    · intro ha
      obtain ⟨u,hu,hs⟩ := hrev a ha
      have he : dst ⟨u,hu⟩=a := valid_family_slot_inj b gam hg (hdst ⟨u,hu⟩).1 ha
        ((hdst ⟨u,hu⟩).2.1.symm.trans hs)
      exact List.mem_map.mpr ⟨u,hu,(hMapPair ⟨u,hu⟩).trans he⟩
  have hnodup : (mapFamily p fam).Nodup := by
    apply (valid_family_nodup b fam hf).map
    intro a c he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    apply Prod.ext
    · exact Finset.map_injective p.toEmbedding h1
    · have h := congrArg (fun K : PC V => K.map p.symm) h2
      change (a.2.map p).map p.symm=(c.2.map p).map p.symm at h
      rw [PreAbstractSimplicialComplex.map_map,PreAbstractSimplicialComplex.map_map,
        show (p.symm : V→V) ∘ p=id by funext v; simp,PreAbstractSimplicialComplex.map_id,
        PreAbstractSimplicialComplex.map_id] at h
      exact h
  have hperm : (mapFamily p fam).Perm gam :=
    List.perm_of_nodup_nodup_toFinset_eq hnodup (valid_family_nodup b gam hg) (by ext a; simpa using hmem a)
  refine ⟨p,?_,hpRoot⟩
  apply sphere_eq_of_faceIndicator (hS.sphere.map p p.injective) hR.sphere
  intro f
  let u := f.map p.symm.toEmbedding
  have hu : u.map p.toEmbedding=f := by
    unfold u
    rw [Finset.map_map]
    have h : p.symm.toEmbedding.trans p.toEmbedding=Function.Embedding.refl V := by ext v; simp
    rw [h,Finset.map_refl]
  have hS' := hS.facets u
  rw [← faceIndicator_map S p u,← faceIndicator_map b.sphere p u,hRootMap,
    ← familySlotCount_map p fam u,← familyFacetCount_map p fam u,hu] at hS'
  have hsc : familySlotCount f (mapFamily p fam)=familySlotCount f gam :=
    (hperm.map Prod.fst).count_eq _
  have hfc : familyFacetCount f (mapFamily p fam)=familyFacetCount f gam :=
    (hperm.map fun pr : Finset V × PC V => faceIndicator pr.2 f).sum_eq
  rw [hsc,hfc] at hS'
  have hR' := hR.facets f
  omega

end
end RandomThresholds.PlanarEnumeration
