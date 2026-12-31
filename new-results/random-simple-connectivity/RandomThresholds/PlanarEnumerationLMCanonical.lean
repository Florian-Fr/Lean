import RandomThresholds.PlanarEnumerationLMTwoPoleWitness
import RandomThresholds.PlanarEnumerationRigid
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped Classical
noncomputable section
variable {V : Type} [LinearOrder V] [Fintype V]

theorem lm_old_test_iff (K : PC V) (root : Finset V) (z w : V)
    (f : Finset V) :
    f.image some ∈ lmDiskTwoPoleFaces K root z w ↔
      f∈K ∧ f.card=3 ∧ f≠root := by
  constructor
  · intro h
    rcases mem_insert.mp h with h|h
    · have hh := lmPoleFace_not_old ({f}:Finset (Finset V)) z w
      exact False.elim (hh (mem_image.mpr ⟨f,by simp,h⟩))
    · obtain ⟨g,hg,he⟩ := mem_image.mp h
      have he' := Finset.image_injective (Option.some_injective V) he
      subst g
      exact ⟨((mem_sphereTriangles K f).mp (mem_erase.mp hg).2).1,
        ((mem_sphereTriangles K f).mp (mem_erase.mp hg).2).2,(mem_erase.mp hg).1⟩
  · rintro ⟨h,hc,hn⟩
    exact mem_insert_of_mem (mem_image.mpr ⟨f,mem_erase.mpr ⟨hn,(mem_sphereTriangles K f).mpr ⟨h,hc⟩⟩,rfl⟩)

/-- Recover the old sphere (including its removed root triangle) from the
two-pole test family and its ordered root, under any permitted relabelling. -/
theorem lm_test_recovers_facets {K L : PC V} {r s : Finset V} {z w z' w' : V}
    (e : V ≃ V) (hr : r∈K) (hs : s∈L) (hroot : r.map e.toEmbedding=s)
    (p : Option V ≃ Option V) (hp : ∀ v, p (some v)=some (e v))
    (hT : (lmDiskTwoPoleFaces K r z w).image (fun f=>f.map p.toEmbedding)=
      lmDiskTwoPoleFaces L s z' w') :
    ∀ f : Finset V, f.card=3 → (f∈K ↔ f.map e.toEmbedding∈L) := by
  intro f hc
  by_cases hf : f=r
  · subst f
    rw [hroot]; exact iff_of_true hr hs
  have hne : f.map e.toEmbedding≠s := fun hh=>hf (Finset.map_injective _ (hh.trans hroot.symm))
  have hm : (f.image some).map p.toEmbedding=(f.map e.toEmbedding).image some := by
    ext a
    simp only [Finset.mem_map,Finset.mem_image,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u,⟨v,hv,rfl⟩,h⟩
      exact ⟨e v,⟨v,hv,rfl⟩, (hp v).symm.trans h⟩
    · rintro ⟨u,⟨v,hv,rfl⟩,h⟩
      exact ⟨some v,⟨v,hv,rfl⟩,(hp v).trans h⟩
  have he : f.image some∈lmDiskTwoPoleFaces K r z w ↔
      (f.map e.toEmbedding).image some∈lmDiskTwoPoleFaces L s z' w' := by
    rw [←hT,←hm]
    exact ⟨fun h=>mem_image.mpr ⟨_,h,rfl⟩,fun h=>by
      obtain ⟨g,hg,he⟩:=mem_image.mp h
      have he' := Finset.map_injective p.toEmbedding he
      exact he' ▸ hg⟩
  rw [lm_old_test_iff,lm_old_test_iff,Finset.card_map] at he
  simpa [hc,hf,hne] using he

omit [LinearOrder V] [Fintype V] in
theorem option_perm_old (p : Option V ≃ Option V) (hp : p none=none) :
    ∃ e : V ≃ V, ∀ v, p (some v)=some (e v) := by
  have H (v : V) : ∃ w : V, p (some v)=some w := by
    cases h : p (some v) with
    | none => have := p.injective (h.trans hp.symm); simp at this
    | some w => exact ⟨w,rfl⟩
  let f := fun v => (H v).choose
  have hf (v : V) : p (some v)=some (f v) := (H v).choose_spec
  have hi : Function.Injective f := by
    intro u v h
    exact Option.some.inj (p.injective ((hf u).trans (h ▸ (hf v).symm)))
  have hs : Function.Surjective f := by
    intro w
    obtain ⟨v,hv⟩ := p.surjective (some w)
    cases v with
    | none => rw [hp] at hv; contradiction
    | some v => exact ⟨v,Option.some.inj ((hf v).symm.trans hv)⟩
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,hf⟩

/-- Any colored test isomorphism fixing the new pole is induced by an old
sphere isomorphism with the three ordered root vertices respected. -/
theorem lm_test_recovers_sphere {K L : PC V} (hK : K.IsCombinatorialSphere 2)
    (hL : L.IsCombinatorialSphere 2) {x z w x' z' w' : V}
    (hr : ({x,z,w}:Finset V)∈K) (hs : ({x',z',w'}:Finset V)∈L)
    (p : Option V ≃ Option V) (hp : p none=none)
    (hx : p (some x)=some x') (hz : p (some z)=some z') (hw : p (some w)=some w')
    (hT : (lmDiskTwoPoleFaces K {x,z,w} z w).image (fun f=>f.map p.toEmbedding)=
      lmDiskTwoPoleFaces L {x',z',w'} z' w') :
    ∃ e : V ≃ V, (∀ v, p (some v)=some (e v)) ∧
      e x=x' ∧ e z=z' ∧ e w=w' ∧ K.map e=L := by
  obtain ⟨e,he⟩ := option_perm_old p hp
  have ex := Option.some.inj ((he x).symm.trans hx)
  have ez := Option.some.inj ((he z).symm.trans hz)
  have ew := Option.some.inj ((he w).symm.trans hw)
  have hroot : ({x,z,w}:Finset V).map e.toEmbedding={x',z',w'} := by simp [ex,ez,ew]
  have hF := lm_test_recovers_facets e hr hs hroot p he hT
  refine ⟨e,he,ex,ez,ew,?_⟩
  apply le_antisymm
  · intro F hF'
    obtain ⟨f,hf,rfl⟩ := mem_map_iff.mp hF'
    obtain ⟨g,hg,hfg,hgc⟩ := hK.isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hf
    have hgc' : g.card=3 := by omega
    exact L.isRelLowerSet_faces ((hF g hgc').mp hg) |>.2
      (by simpa [Finset.map_eq_image] using Finset.image_subset_image hfg)
      (by simpa [Finset.map_eq_image] using (K.isRelLowerSet_faces hf).1)
  · intro F hF'
    obtain ⟨g,hg,hfg,hgc⟩ := hL.isPseudomanifold.isWeakPseudomanifold.isPure.exists_coface hF'
    let f := g.map e.symm.toEmbedding
    have hfe : f.map e.toEmbedding=g := by simp [f,Finset.map_map]
    have hfc : f.card=3 := by simp [f]; omega
    have hf := (hF f hfc).mpr (hfe.symm ▸ hg)
    have hgm : g∈K.map e := mem_map_iff.mpr ⟨f,hf,by simpa [Finset.map_eq_image] using hfe⟩
    exact (K.map e).isRelLowerSet_faces hgm |>.2 hfg ((L.isRelLowerSet_faces hF').1)

/-- Pointwise-fixed poles and ordered states force every old vertex to be
fixed, when the rooted two-pole test system is full-support. -/
theorem lm_test_rigid {K : PC V} (hK : K.IsCombinatorialSphere 2)
    (hfull : ∀ v : V, ({v}:Finset V)∈K) {x z w : V}
    (hxz : x≠z) (hxw : x≠w) (hzw : z≠w)
    (hr : ({x,z,w}:Finset V)∈K)
    (p : Option V ≃ Option V) (hp : p none=none)
    (hx : p (some x)=some x) (hz : p (some z)=some z) (hw : p (some w)=some w)
    (hT : (lmDiskTwoPoleFaces K {x,z,w} z w).image (fun f=>f.map p.toEmbedding)=
      lmDiskTwoPoleFaces K {x,z,w} z w) : p=Equiv.refl _ := by
  obtain ⟨e,he,ex,ez,ew,hm⟩:=lm_test_recovers_sphere hK hK hr hr p hp hx hz hw hT
  have hh : ∀ v∈K.vertices, e v=v := sphere_aut_rigid_root_triangle hK e
    (fun F hF=>by rw [←hm]; exact mem_map_iff.mpr ⟨F,hF,by simp [Finset.map_eq_image]⟩)
    ⟨hr,by simp [hxz,hxw,hzw]⟩ (by intro v hv; simp at hv; rcases hv with rfl|rfl|rfl <;> assumption)
  apply Equiv.ext
  intro v
  cases v with
  | none => exact hp
  | some v => rw [he,hh v (by simpa using hfull v)]; rfl

#print axioms option_perm_old
#print axioms lm_test_recovers_sphere
#print axioms lm_test_rigid
#print axioms lm_old_test_iff
#print axioms lm_test_recovers_facets
end
end RandomThresholds.PlanarEnumeration
