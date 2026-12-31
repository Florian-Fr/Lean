import RandomThresholds.PlanarEnumerationLMRoleTemplate
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex LMActualPaths LMWitnessForest
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem lmActualTemplate_tests (t : LMType k) :
    (lmActualTemplate t).tests=(lmDiskFaces (lmTypeDisk t)).image
      (fun f=>f.map (lmRoleEquiv t).symm.toEmbedding) := rfl

theorem lmDiskFaces_cover (t : LMType k) (a : Option (Fin (k+3))) :
    ∃ f∈lmDiskFaces (lmTypeDisk t),a∈f := by
  cases a with
  | none => exact ⟨_,mem_insert_self _ _,by simp [lmPoleFace]⟩
  | some a =>
    have ha : ({a}:Finset _)∈(lmTypeDisk t).disk := by
      change a∈(lmTypeDisk t).disk.vertices
      rw [lmTypeDisk_full];trivial
    obtain ⟨f,hf,hs,hfc⟩ := (lmTypeDisk t).isBall.isPure.exists_coface ha
    exact ⟨f.image some,(lmDiskFaces_old_iff _ _).mpr ⟨hf,hfc⟩,
      mem_image_of_mem _ (hs (by simp))⟩

theorem lmTemplate_cover (t : LMType k) (a : Role k) :
    ∃ f∈(lmActualTemplate t).tests,a∈f := by
  obtain ⟨f,hf,ha⟩:=lmDiskFaces_cover t (lmRoleEquiv t a)
  exact ⟨f.map (lmRoleEquiv t).symm.toEmbedding,mem_image.mpr ⟨f,hf,rfl⟩,
    mem_map.mpr ⟨lmRoleEquiv t a,ha,(lmRoleEquiv t).symm_apply_apply a⟩⟩

variable {V : Type} [DecidableEq V]
theorem lmTemplate_image_range (t : LMType k) (e : Role k↪V) :
    Set.range e = {v | ∃ f∈(lmActualTemplate t).tests.image (fun f=>f.map e), v∈f} := by
  ext v
  constructor
  · rintro ⟨a,rfl⟩
    obtain ⟨f,hf,ha⟩:=lmTemplate_cover t a
    exact ⟨f.map e,mem_image.mpr ⟨f,hf,rfl⟩,mem_map.mpr ⟨a,ha,rfl⟩⟩
  · rintro ⟨f,hf,ha⟩
    obtain ⟨g,_,rfl⟩:=mem_image.mp hf
    obtain ⟨a,_,rfl⟩:=mem_map.mp ha
    exact ⟨a,rfl⟩

/-- Two embedded canonical LM tests with ordered state endpoints and
poles respected are equal only for the identical rooted disk type and
identical interior labelling. -/
theorem lmTemplate_embed_unique (t u : LMType k) (e g : Role k↪V)
    (hp : ∀ b, e (rolePole k b)=g (rolePole k b))
    (hs : ∀ j : Fin 2,e (Sum.inr (Sum.inl j))=g (Sum.inr (Sum.inl j)))
    (hT : (lmActualTemplate t).tests.image (fun f=>f.map e)=
      (lmActualTemplate u).tests.image (fun f=>f.map g)) :
    t=u ∧ e=g := by
  have hR : Set.range e=Set.range g := by rw [lmTemplate_image_range t e,lmTemplate_image_range u g,hT]
  let f : Role k→Role k := fun a=>Function.invFun g (e a)
  have hf (a : Role k) : g (f a)=e a := by
    have ha : e a∈Set.range g := hR ▸ ⟨a,rfl⟩
    obtain ⟨b,hb⟩:=ha
    change g (Function.invFun g (e a))=_
    rw [←hb,Function.leftInverse_invFun g.injective]
  have hi : Function.Injective f := by
    intro a b h
    exact e.injective ((hf a).symm.trans ((congrArg g h).trans (hf b)))
  let p : Role k ≃ Role k := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have hpf (a : Role k) : g (p a)=e a := hf a
  have hpp (b : Bool) : p (rolePole k b)=rolePole k b :=
    g.injective ((hpf _).trans (hp b))
  have hps (j : Fin 2) : p (Sum.inr (Sum.inl j))=Sum.inr (Sum.inl j) :=
    g.injective ((hpf _).trans (hs j))
  have hmap : (lmActualTemplate t).tests.image (fun f=>f.map p.toEmbedding)=
      (lmActualTemplate u).tests := by
    apply Finset.image_injective (Finset.map_injective g)
    rw [← hT,Finset.image_image]
    congr 1
    funext z
    change (z.map p.toEmbedding).map g=z.map e
    rw [Finset.map_map]
    congr 1
    ext a
    exact hpf a
  let q : Option (Fin (k+3)) ≃ Option (Fin (k+3)) :=
    (lmRoleEquiv t).symm.trans (p.trans (lmRoleEquiv u))
  have hq0 : q none=none := by
    change lmRoleEquiv u (p ((lmRoleEquiv t).symm none))=_
    have hh : (lmRoleEquiv t).symm none=rolePole k false :=
      (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t false).symm
    rw [hh,hpp,lmRoleEquiv_pole];rfl
  have hqo (i : Fin 3) : q (some ((lmTypeDisk t).order i))=some ((lmTypeDisk u).order i) := by
    change lmRoleEquiv u (p ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order i))))=_
    fin_cases i
    · change lmRoleEquiv u (p ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 0))))=some ((lmTypeDisk u).order 0)
      have hh : (lmRoleEquiv t).symm (some ((lmTypeDisk t).order 0))=rolePole k true :=
        (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t true).symm
      rw [hh,hpp,lmRoleEquiv_pole];rfl
    · change lmRoleEquiv u (p ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 1))))=some ((lmTypeDisk u).order 1)
      rw [←lmRoleEquiv_state0 t,Equiv.symm_apply_apply,hps,lmRoleEquiv_state0]
    · change lmRoleEquiv u (p ((lmRoleEquiv t).symm (some ((lmTypeDisk t).order 2))))=some ((lmTypeDisk u).order 2)
      rw [←lmRoleEquiv_state1 t,Equiv.symm_apply_apply,hps,lmRoleEquiv_state1]
  have hqT : (lmDiskFaces (lmTypeDisk t)).image (fun f=>f.map q.toEmbedding)=lmDiskFaces (lmTypeDisk u) := by
    have h := congrArg (fun T : Finset (Finset (Role k))=>T.image (fun f=>f.map (lmRoleEquiv u).toEmbedding)) hmap
    rw [lmActualTemplate_tests,lmActualTemplate_tests] at h
    rw [Finset.image_image,Finset.image_image,Finset.image_image] at h
    have h1 : ((fun f : Finset (Role k)=>f.map (lmRoleEquiv u).toEmbedding) ∘
      (fun f : Finset (Role k)=>f.map p.toEmbedding) ∘
      (fun f : Finset (Option (Fin (k+3)))=>f.map (lmRoleEquiv t).symm.toEmbedding))=
        (fun f=>f.map q.toEmbedding) := by
      funext f
      simp only [Function.comp_apply,Finset.map_map]
      rfl
    have h2 : ((fun f : Finset (Role k)=>f.map (lmRoleEquiv u).toEmbedding) ∘
      (fun f : Finset (Option (Fin (k+3)))=>f.map (lmRoleEquiv u).symm.toEmbedding))=id := by
      funext f
      simp only [Function.comp_apply,Finset.map_map]
      have he : (lmRoleEquiv u).symm.toEmbedding.trans (lmRoleEquiv u).toEmbedding=Function.Embedding.refl _ := by
        apply Function.Embedding.ext
        intro a
        exact (lmRoleEquiv u).apply_symm_apply a
      rw [he,Finset.map_refl]
      rfl
    rw [Function.comp_assoc] at h
    rw [h1,h2,Finset.image_id] at h
    exact h
  have htu := lmType_test_injective q hq0 hqo hqT
  subst u
  have hq := lmType_test_rigid t q hq0 hqo hqT
  refine ⟨rfl,?_⟩
  apply Function.Embedding.ext
  intro a
  have he := congrArg (fun z : Option (Fin (k+3)) ≃ Option (Fin (k+3))=>z (lmRoleEquiv t a)) hq
  have hh : lmRoleEquiv t (p a)=lmRoleEquiv t a := by
    change lmRoleEquiv t (p ((lmRoleEquiv t).symm (lmRoleEquiv t a)))=lmRoleEquiv t a at he
    simpa using he
  exact (hpf a).symm.trans (congrArg g ((lmRoleEquiv t).injective hh))

#print axioms lmTemplate_embed_unique
end
end RandomThresholds.PlanarEnumeration
