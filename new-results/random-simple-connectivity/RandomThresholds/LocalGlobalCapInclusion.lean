import RandomThresholds.LocalGlobalCapFunctor

/-! A predicate restriction of the cap family embeds into the larger
cap complex, preserving exact original cap IDs and position labels. -/
namespace RandomThresholds.LocalGlobal
open TopComb AbstractSimplicialComplex Finset
noncomputable section

variable {ι : Type*} {K : AbstractSimplicialComplex ι} {S T : CapIndex K → Prop}
variable (h : ∀ c, S c→T c)

def includeCapIndex (c : {c : CapIndex K // S c}) : {c : CapIndex K // T c} :=
  ⟨c.val,h c.val c.property⟩

def includeCapVertex : MultiCapVertex S → MultiCapVertex T
  | Sum.inl x => Sum.inl x
  | Sum.inr ⟨c,i⟩ => Sum.inr ⟨includeCapIndex h c,i⟩

theorem includeCapVertex_cap (c : {c : CapIndex K // S c}) (i : Fin (capDomain c.val.b).n) :
    includeCapVertex h (multiCapMap S c i)=multiCapMap T (includeCapIndex h c) i := by
  cases he : capDomainLabel c.val.b i <;> simp [multiCapMap,Function.comp_apply,he,includeCapVertex,includeCapIndex]

theorem includeCapVertex_simplicial :
    IsSimplicialVertexMap (multiCapComplex S) (multiCapComplex T) (includeCapVertex h) := by
  classical
  let : DecidableEq (MultiCapVertex S) := Classical.decEq _
  intro s hs
  obtain ⟨_,t,ht,hsub⟩ := TauCeti.AbstractSimplicialComplex.mem_ofGenerators.mp hs
  change multiCapGenerator S t at ht
  rcases ht with ⟨u,hu,rfl⟩|⟨c,u,hu,rfl⟩
  · obtain ⟨z,hz,hm⟩ := multiCap_base_simplicial T u hu
    refine ⟨z,hz,?_⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub ha)
    exact hm x hx
  · obtain ⟨z,hz,hm⟩ := multiCap_map_simplicial T (includeCapIndex h c) u hu
    refine ⟨z,hz,?_⟩
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub ha)
    rw [includeCapVertex_cap h]
    exact hm x hx

theorem includeCapVertex_injective : Function.Injective (includeCapVertex h) := by
  intro a b he
  rcases a with a|⟨c,i⟩ <;> rcases b with b|⟨d,j⟩
  · exact congrArg Sum.inl (Sum.inl.inj he)
  · contradiction
  · contradiction
  · have he' : (⟨includeCapIndex h c,i⟩ : Σ c : {c : CapIndex K // T c}, Fin (c.val.b+3) ⊕ PUnit.{1})=⟨includeCapIndex h d,j⟩ :=
      Sum.inr.inj he
    have hc : c=d := Subtype.ext (congrArg (fun z : {c : CapIndex K // T c} => z.val) (congrArg Sigma.fst he'))
    subst d
    have hj : i=j := eq_of_heq (Sigma.mk.inj_iff.mp he').2
    subst j
    rfl

theorem includeCapVertex_baseWord (w : List ι) :
    (w.map (Sum.inl : ι → MultiCapVertex S)).map (includeCapVertex h)=(w.map (Sum.inl : ι → MultiCapVertex T)) := by
  rw [List.map_map]
  rfl

end
end RandomThresholds.LocalGlobal
