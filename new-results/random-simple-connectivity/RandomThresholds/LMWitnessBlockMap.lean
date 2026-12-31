import RandomThresholds.LMWitnessForest
namespace RandomThresholds.LMWitnessForest
open Set Finset
open scoped Classical
noncomputable section
variable {U V : Type} [Finite U] [Finite V] [DecidableEq U] [DecidableEq V]
variable {S : Set U} {r x : U}

omit [Finite U] [Finite V] [DecidableEq U] [DecidableEq V] in
theorem Block.map_mem_support (B : Block S r x) (e : U↪V)
    (f : Finset V) (hf : f∈(fun t : Finset U => t.map e) '' B.tests)
    (a : V) (ha : a∈f) (hr : a≠e r) (hx : a≠e x) :
    a∈e '' B.roots ∪ e '' B.interior := by
  obtain ⟨g,hg,rfl⟩:=hf
  obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
  rcases B.support g hg u hu (fun h=>hr (congrArg e h)) (fun h=>hx (congrArg e h)) with hh|hh
  · exact Or.inl ⟨u,hh,rfl⟩
  · exact Or.inr ⟨u,hh,rfl⟩

omit [Finite U] [Finite V] [DecidableEq U] [DecidableEq V] in
theorem Block.map_strict (B : Block S r x) (e : U↪V)
    (u : V) (hu : u∈e '' B.roots) (L : Set V) (hL : L⊆e '' B.roots ∪ e '' B.interior)
    (huL : u∈L) (T : Set (Finset V)) (hT : T⊆(fun t : Finset U => t.map e) '' B.tests)
    (hTL : ∀ f∈T,∀ a∈f,a≠e r→a≠e x→a∈L) :
    T.ncard≤2*(L.ncard-1) ∧ (T.ncard=2*(L.ncard-1) →
      (L={u} ∧ T=∅) ∨ (L=e '' B.roots ∪ e '' B.interior ∧ T=(fun t : Finset U => t.map e) '' B.tests)) := by
  obtain ⟨v,hv,rfl⟩:=hu
  let L' := e ⁻¹' L
  let T' := (fun f : Finset U => f.map e) ⁻¹' T
  have hL' : L'⊆B.roots∪B.interior := by
    intro a ha
    rcases hL ha with hh|hh
    · obtain ⟨b,hb,he⟩:=hh
      exact Or.inl (e.injective he ▸ hb)
    · obtain ⟨b,hb,he⟩:=hh
      exact Or.inr (e.injective he ▸ hb)
  have hT' : T'⊆B.tests := by
    intro f hf
    obtain ⟨g,hg,he⟩:=hT hf
    exact Finset.map_injective e he ▸ hg
  have hLe : e '' L'=L := by
    refine Set.Subset.antisymm (by rintro a ⟨b,hb,rfl⟩;exact hb) ?_
    intro a ha
    rcases hL ha with ⟨b,_,rfl⟩|⟨b,_,rfl⟩ <;> exact ⟨b,ha,rfl⟩
  have hTe : (fun f : Finset U => f.map e) '' T'=T := by
    refine Set.Subset.antisymm (by rintro a ⟨b,hb,rfl⟩;exact hb) ?_
    intro a ha
    obtain ⟨b,_,rfl⟩ := hT ha
    exact ⟨b,ha,rfl⟩
  have hLc : L'.ncard=L.ncard := by rw [←hLe,Set.ncard_image_of_injective _ e.injective]
  have hTc : T'.ncard=T.ncard := by rw [←hTe,Set.ncard_image_of_injective _ (Finset.map_injective e)]
  have hh := B.strict v hv L' hL' huL T' hT' (fun f hf a ha hr hx =>
    hTL (f.map e) hf (e a) (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (fun h=>hr (e.injective h)) (fun h=>hx (e.injective h)))
  rw [hLc,hTc] at hh
  refine ⟨hh.1,fun he=>?_⟩
  rcases hh.2 he with ⟨h1,h2⟩|⟨h1,h2⟩
  · left; rw [←hLe,←hTe,h1,h2];simp
  · right; rw [←hLe,←hTe,h1,h2,Set.image_union];simp

/-- Injectively relabel a genuine block, provided only its roots are states
and the interior labels stay outside the state pool. -/
def Block.map (B : Block S r x) (e : U↪V) (S' : Set V)
    (hR : e '' B.roots⊆S') (hI : Disjoint (e '' B.interior) S') :
    Block S' (e r) (e x) where
  roots := e '' B.roots
  interior := e '' B.interior
  tests := (fun t : Finset U => t.map e) '' B.tests
  roots_card := by rw [Set.ncard_image_of_injective _ e.injective,B.roots_card]
  roots_type := hR
  interior_type := hI
  roots_poles := ⟨fun ⟨a,ha,he⟩=>B.roots_poles.1 (e.injective he ▸ ha),
    fun ⟨a,ha,he⟩=>B.roots_poles.2 (e.injective he ▸ ha)⟩
  interior_poles := ⟨fun ⟨a,ha,he⟩=>B.interior_poles.1 (e.injective he ▸ ha),
    fun ⟨a,ha,he⟩=>B.interior_poles.2 (e.injective he ▸ ha)⟩
  test_card := by rintro f ⟨g,hg,rfl⟩;rw [Finset.card_map];exact B.test_card g hg
  support := B.map_mem_support e
  fresh_pole_test := by
    obtain ⟨f,hf,he⟩:=B.fresh_pole_test
    refine ⟨f.map e,⟨f,hf,rfl⟩,?_⟩
    rw [Finset.coe_map,he,Set.image_insert_eq]
  only_fresh_pole := by
    rintro f ⟨g,hg,rfl⟩ hf
    have h := B.only_fresh_pole g hg (by simpa using hf)
    rw [Finset.coe_map,h,Set.image_insert_eq]
  other_test := by
    rintro f ⟨g,hg,rfl⟩ hn
    rcases B.other_test g hg (fun h=>hn (Finset.mem_map.mpr ⟨r,h,rfl⟩)) with ⟨a,ha,hag⟩|⟨hi,he⟩
    · exact Or.inl ⟨e a,⟨a,ha,rfl⟩,Finset.mem_map.mpr ⟨a,hag,rfl⟩⟩
    · right;simp only [hi,Set.image_empty,Finset.coe_map,he,Set.image_insert_eq]; trivial
  interior_connected := by
    intro a b
    let φ : B.interior→(e '' B.interior) := fun v=>⟨e v.val,⟨v.val,v.property,rfl⟩⟩
    obtain ⟨u,hu,ha⟩:=a.property
    obtain ⟨v,hv,hb⟩:=b.property
    have ha' : φ ⟨u,hu⟩=a := Subtype.ext ha
    have hb' : φ ⟨v,hv⟩=b := Subtype.ext hb
    rw [←ha',←hb']
    have hm : ∀ w : B.interior, Relation.ReflTransGen (interiorShadow B.interior B.tests).Adj ⟨u,hu⟩ w →
        (interiorShadow (e '' B.interior) ((fun t : Finset U=>t.map e) '' B.tests)).Reachable (φ ⟨u,hu⟩) (φ w) := by
      intro w hw
      induction hw with
      | refl => exact .refl _
      | @tail i j hij hadj ih =>
        apply ih.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨fun h=>hadj.1 (Subtype.ext (e.injective (congrArg Subtype.val h))),?_⟩
        obtain ⟨f,hf,hi,hj⟩:=hadj.2
        exact ⟨f.map e,⟨f,hf,rfl⟩,Finset.mem_map.mpr ⟨i.val,hi,rfl⟩,Finset.mem_map.mpr ⟨j.val,hj,rfl⟩⟩
    exact hm _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp (B.interior_connected ⟨u,hu⟩ ⟨v,hv⟩))
  root_neighbor := by
    rintro a ⟨u,hu,rfl⟩ hi
    obtain ⟨b,hb,f,hf,huf,hbf⟩:=B.root_neighbor u hu (by obtain ⟨v,w,hw,_⟩:=hi;exact ⟨w,hw⟩)
    exact ⟨e b,⟨b,hb,rfl⟩,f.map e,⟨f,hf,rfl⟩,Finset.mem_map.mpr ⟨u,huf,rfl⟩,Finset.mem_map.mpr ⟨b,hbf,rfl⟩⟩
  balanced := by
    rw [←Set.image_union,Set.ncard_image_of_injective _ e.injective,
      Set.ncard_image_of_injective _ (Finset.map_injective e),B.balanced]
  strict := B.map_strict e

#print axioms Block.map
end
end RandomThresholds.LMWitnessForest
