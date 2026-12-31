import RandomThresholds.PlanarEnumerationLMBlock
import RandomThresholds.LMWitnessBlockMap
import RandomThresholds.LMActualPaths
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex LMActualPaths LMWitnessForest
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {k : ℕ} (t : LMType k)

def lmInteriorEquiv : Fin k ≃ {v : Fin (k+3) // v∉triangleRoot (lmTypeDisk t)} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    have h := lmRole_interior_card t
    rw [lmRoleInterior,Set.ncard_image_of_injective _ (Option.some_injective _)] at h
    change k=Nat.card ↥{v : Fin (k+3) | v∉triangleRoot (lmTypeDisk t)}
    rw [Nat.card_coe_set_eq,h])

def lmRoleFun : Role k→Option (Fin (k+3))
  | Sum.inl false => none
  | Sum.inl true => lmRolePole t
  | Sum.inr (Sum.inl j) => some ((lmTypeDisk t).order (if j=0 then 1 else 2))
  | Sum.inr (Sum.inr j) => some ((lmInteriorEquiv t j).val)

theorem lmRoleFun_states : lmRoleFun t '' roleStates k=lmRoleRoot t := by
  ext v
  constructor
  · rintro ⟨a,⟨j,rfl⟩,rfl⟩
    fin_cases j <;> simp [lmRoleFun,lmRoleRoot]
  · rintro (rfl|rfl)
    · exact ⟨Sum.inr (Sum.inl 0),⟨0,rfl⟩,by simp [lmRoleFun]⟩
    · exact ⟨Sum.inr (Sum.inl 1),⟨1,rfl⟩,by simp [lmRoleFun]⟩

theorem lmRoleFun_interior : lmRoleFun t '' roleInterior k=lmRoleInterior t := by
  ext v
  constructor
  · rintro ⟨a,⟨j,rfl⟩,rfl⟩
    exact ⟨_,(lmInteriorEquiv t j).property,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨j,hj⟩ := (lmInteriorEquiv t).surjective ⟨u,hu⟩
    exact ⟨Sum.inr (Sum.inr j),⟨j,rfl⟩,by simp [lmRoleFun,hj]⟩

theorem lmRoleFun_inj : Function.Injective (lmRoleFun t) := by
  intro a b h
  rcases a with a|a <;> rcases b with b|b
  · cases a <;> cases b <;> simp [lmRoleFun,lmRolePole] at h ⊢
  · rcases b with b|b
    · cases a
      · simp [lmRoleFun] at h
      · fin_cases b <;> simp [lmRoleFun,lmRolePole,(lmTypeDisk t).injective.ne (by decide : (0:Fin 3)≠1),
           (lmTypeDisk t).injective.ne (by decide : (0:Fin 3)≠2)] at h
    · cases a
      · simp [lmRoleFun] at h
      · have hh := (lmRole_interior_poles t).2
        exact False.elim (hh ⟨_,(lmInteriorEquiv t b).property,h.symm⟩)
  · rcases a with a|a
    · cases b
      · simp [lmRoleFun] at h
      · fin_cases a <;> simp [lmRoleFun,lmRolePole,(lmTypeDisk t).injective.ne (by decide : (1:Fin 3)≠0),
           (lmTypeDisk t).injective.ne (by decide : (2:Fin 3)≠0)] at h
    · cases b
      · simp [lmRoleFun] at h
      · exact False.elim ((lmRole_interior_poles t).2 ⟨_,(lmInteriorEquiv t a).property,h⟩)
  · rcases a with a|a <;> rcases b with b|b
    · fin_cases a <;> fin_cases b <;> simp [lmRoleFun,(lmTypeDisk t).injective.ne (by decide : (1:Fin 3)≠2),
        (lmTypeDisk t).injective.ne (by decide : (2:Fin 3)≠1)] at h ⊢
    · exact False.elim (Set.disjoint_left.mp (lmRole_disjoint t) ⟨_,(lmInteriorEquiv t b).property,h.symm⟩
        (by fin_cases a <;> simp [lmRoleFun,lmRoleRoot]))
    · exact False.elim (Set.disjoint_left.mp (lmRole_disjoint t) ⟨_,(lmInteriorEquiv t a).property,h⟩
        (by fin_cases b <;> simp [lmRoleFun,lmRoleRoot]))
    · have he := (lmInteriorEquiv t).injective (Subtype.ext (Option.some.inj h))
      exact congrArg (fun j : Fin k => Sum.inr (Sum.inr j)) he

theorem lmRoleFun_surj : Function.Surjective (lmRoleFun t) := by
  intro a
  by_cases h : a=none
  · exact ⟨Sum.inl false,h.symm⟩
  by_cases h' : a=lmRolePole t
  · exact ⟨Sum.inl true,h'.symm⟩
  rcases (lmRole_coverage t a).mpr ⟨h,h'⟩ with hr|hi
  · rw [←lmRoleFun_states] at hr
    obtain ⟨a,_,ha⟩:=hr
    exact ⟨a,ha⟩
  · rw [←lmRoleFun_interior] at hi
    obtain ⟨a,_,ha⟩:=hi
    exact ⟨a,ha⟩

def lmRoleEquiv : Role k ≃ Option (Fin (k+3)) :=
  Equiv.ofBijective (lmRoleFun t) ⟨lmRoleFun_inj t,lmRoleFun_surj t⟩

theorem lmRoleEquiv_pole (b : Bool) : lmRoleEquiv t (rolePole k b) = if b then lmRolePole t else none := by
  cases b <;> rfl

theorem lmRoleEquiv_state0 : lmRoleEquiv t (Sum.inr (Sum.inl 0))=some ((lmTypeDisk t).order 1) := by rfl
theorem lmRoleEquiv_state1 : lmRoleEquiv t (Sum.inr (Sum.inl 1))=some ((lmTypeDisk t).order 2) := by rfl

theorem lmRoleEquiv_symm_states : (lmRoleEquiv t).symm '' lmRoleRoot t=roleStates k := by
  rw [←lmRoleFun_states t]
  change (lmRoleEquiv t).symm '' (lmRoleEquiv t '' roleStates k)=_
  simp [Set.image_image]

theorem lmRoleEquiv_symm_interior : (lmRoleEquiv t).symm '' lmRoleInterior t=roleInterior k := by
  rw [←lmRoleFun_interior t]
  change (lmRoleEquiv t).symm '' (lmRoleEquiv t '' roleInterior k)=_
  simp [Set.image_image]

def block_recast {U : Type} [Finite U] [DecidableEq U] {S : Set U} {r x r' x' : U}
    (B : Block S r x) (hr : r=r') (hx : x=x') : Block S r' x' := by
  subst r';subst x';exact B

theorem block_recast_fields {U : Type} [Finite U] [DecidableEq U] {S : Set U} {r x r' x' : U}
    (B : Block S r x) (hr : r=r') (hx : x=x') :
    (block_recast B hr hx).roots=B.roots ∧ (block_recast B hr hx).interior=B.interior ∧ (block_recast B hr hx).tests=B.tests := by
  subst r';subst x';exact ⟨rfl,rfl,rfl⟩

def lmActualTemplate : Template k := by
  let B := (lmCanonicalBlock t).map (lmRoleEquiv t).symm.toEmbedding (roleStates k)
    (by change (lmRoleEquiv t).symm '' lmRoleRoot t⊆_;rw [lmRoleEquiv_symm_states])
    (by
      change Disjoint ((lmRoleEquiv t).symm '' lmRoleInterior t) _
      rw [lmRoleEquiv_symm_interior]
      apply Set.disjoint_left.mpr
      rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
      cases hj)
  have hf : (lmRoleEquiv t).symm none=rolePole k false := (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t false).symm
  have ht : (lmRoleEquiv t).symm (lmRolePole t)=rolePole k true := (lmRoleEquiv t).symm_apply_eq.mpr (lmRoleEquiv_pole t true).symm
  have hr : B.roots=roleStates k := lmRoleEquiv_symm_states t
  have hi : B.interior=roleInterior k := lmRoleEquiv_symm_interior t
  let tests := (lmDiskFaces (lmTypeDisk t)).image (fun f=>f.map (lmRoleEquiv t).symm.toEmbedding)
  have htests : B.tests=↑tests := by
    change (fun f : Finset (Option (Fin (k+3))) => f.map (lmRoleEquiv t).symm.toEmbedding) '' (lmRoleTests t)=↑tests
    simp [tests,lmRoleTests,Finset.coe_image]
  have H := block_recast_fields B hf ht
  exact ⟨block_recast B hf ht,H.1.trans hr,H.2.1.trans hi,tests,H.2.2.trans htests⟩

#print axioms lmRoleEquiv
#print axioms lmActualTemplate
end
end RandomThresholds.PlanarEnumeration
