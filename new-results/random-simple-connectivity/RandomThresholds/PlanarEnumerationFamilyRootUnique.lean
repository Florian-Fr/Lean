import RandomThresholds.PlanarEnumerationFamilyUnique
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
variable {V : Type} [LinearOrder V] [Finite V]

omit [Finite V] in theorem valid_family_slot_inj (b : IrredBlock V) (fam : RootFamily V)
    (hf : ValidRootFamily b fam) {p q : Finset V × PC V} (hp : p∈fam) (hq : q∈fam)
    (he : p.1=q.1) : p=q := by
  induction fam generalizing p q with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp hp with h|hp'
    · subst p
      rcases List.mem_cons.mp hq with h|hq'
      · exact h.symm
      · exact False.elim ((hf.2.2.2.2.2.2.1 q hq').1 he)
    · rcases List.mem_cons.mp hq with h|hq'
      · subst q
        exact False.elim ((hf.2.2.2.2.2.2.1 p hp').1 he.symm)
      · exact ih hf.2.2.2.2.2.2.2 hp' hq' he

theorem familyRoot_vertex (b : IrredBlock V) (fam : RootFamily V) (hv : ValidRootFamily b fam)
    {S : PC V} (hS : RealizesRootFamily b fam S) (v : V) :
    v∈b.sphere.vertices ↔ rootInseparable S b.root v := by
  constructor
  · intro h
    refine ⟨(hS.vertices v).mpr (Or.inl h),?_⟩
    intro u hu t ht hut hvt W hW huW
    have hWb : ClosedAway b.sphere t W := by
      intro a ha c hat hct he
      by_cases hac : a=c
      · exact hac ▸ ha
      · exact hW a ha c hat hct ((hS.edges {a,c} (card_pair hac)).mpr (Or.inl he))
    exact irred_closedAway b (mem_vertices_of_mem b.root_mem hu) h ht hut hvt hWb huW
  · rintro ⟨hV,hh⟩
    by_contra hn
    obtain ⟨p,hp,hpv⟩ := ((hS.vertices v).mp hV).resolve_left hn
    obtain ⟨hpt,hp3,hpr,hpball,hproot,hI⟩ := valid_family_member_all b fam hv p hp
    let W : Set V := {a | a∉p.2.vertices ∨ a∈b.sphere.vertices}
    have hvW : v∉W := fun h => h.elim (fun h=>h hpv) hn
    have hvt : v∉p.1 := fun h=>hn (mem_vertices_of_mem hpt h)
    have hnot : ¬b.root⊆p.1 := fun h => hpr (eq_of_subset_of_card_le h (by rw [hp3,b.root_card])).symm
    obtain ⟨u,hu,hut⟩ := not_subset.mp hnot
    apply hvW
    apply hh u hu p.1 (by omega) hut hvt W
    · intro a ha c hat hct he
      by_contra hc
      have hcB : c∈p.2.vertices := by by_contra hcB; exact hc (Or.inl hcB)
      have hcN : c∉b.sphere.vertices := fun h => hc (Or.inr h)
      by_cases hac : a=c
      · exact hc (hac ▸ ha)
      · rcases (hS.edges {a,c} (card_pair hac)).mp he with hb|⟨q,hq,hqe⟩
        · exact hcN (mem_vertices_of_mem hb (by simp))
        · have hcv := mem_vertices_of_mem hqe (show c∈({a,c}:Finset V) by simp)
          by_cases heq : p.1=q.1
          · have hm : p=q := by
              exact valid_family_slot_inj b fam hv hp hq heq
            subst q
            have hav := mem_vertices_of_mem hqe (show a∈({a,c}:Finset V) by simp)
            have hab := ha.resolve_left (fun h => h hav)
            have hm : a∈b.sphere.vertices∩p.2.vertices := ⟨hab,hav⟩
            rw [hI] at hm
            exact hat hm
          · exact hcN (valid_family_cross b fam hv hp hq heq ⟨hcB,hcv⟩)
    · exact Or.inr (mem_vertices_of_mem b.root_mem hu)

omit [Finite V] in theorem familyRoot_edge (b : IrredBlock V) (fam : RootFamily V) (hv : ValidRootFamily b fam)
    {S : PC V} (hS : RealizesRootFamily b fam S) {e : Finset V}
    (he : e.card=2) (hve : ∀ a∈e,a∈b.sphere.vertices) : e∈b.sphere ↔ e∈S := by
  rw [hS.edges e he]
  constructor
  · exact Or.inl
  · rintro (h|⟨p,hp,hpe⟩)
    · exact h
    · have hh := valid_family_member_all b fam hv p hp
      apply (b.sphere.isRelLowerSet_faces hh.1).2 _ (card_pos.mp (by omega))
      intro a ha
      have hm : a∈b.sphere.vertices∩p.2.vertices := ⟨hve a ha,mem_vertices_of_mem hpe ha⟩
      rwa [hh.2.2.2.2.2] at hm

theorem familyRoot_unique (b c : IrredBlock V) (fam gam : RootFamily V)
    (hb : ValidRootFamily b fam) (hc : ValidRootFamily c gam)
    {S : PC V} (hS : RealizesRootFamily b fam S) (hT : RealizesRootFamily c gam S)
    (hr : b.root=c.root) : b.sphere=c.sphere := by
  have hV : b.sphere.vertices=c.sphere.vertices := by
    ext v
    rw [familyRoot_vertex b fam hb hS,familyRoot_vertex c gam hc hT,hr]
  have helper : ∀ (P Q : IrredBlock V) (p q : RootFamily V),
      ValidRootFamily P p → ValidRootFamily Q q → RealizesRootFamily P p S →
      RealizesRootFamily Q q S → P.sphere.vertices=Q.sphere.vertices → P.sphere≤Q.sphere := by
    intro P Q p q hp hq hPS hQS hV' f hf
    obtain ⟨g,hg,hsub,hgc⟩ := P.sphere_isSphere.isPure.exists_coface hf
    have htri : g∈Q.sphere := by
      apply irred_all_triangles Q g hgc
      intro a ha d hd
      have hPa := mem_vertices_of_mem hg ha
      have hPd := mem_vertices_of_mem hg hd
      by_cases had : a=d
      · subst d
        have hQa : a∈Q.sphere.vertices := hV' ▸ hPa
        change ({a}:Finset V)∈Q.sphere at hQa
        simpa using hQa
      · have he : ({a,d}:Finset V)∈P.sphere :=
          (P.sphere.isRelLowerSet_faces hg).2 (by simp [insert_subset,ha,hd]) (by simp)
        have hpe : ∀ v∈({a,d}:Finset V),v∈P.sphere.vertices := by
          intro v hv
          simp only [mem_insert,mem_singleton] at hv
          exact hv.elim (· ▸ hPa) (· ▸ hPd)
        have hqe : ∀ v∈({a,d}:Finset V),v∈Q.sphere.vertices := fun v hv => hV' ▸ hpe v hv
        exact (familyRoot_edge Q q hq hQS (card_pair had) hqe).mpr
          ((familyRoot_edge P p hp hPS (card_pair had) hpe).mp he)
    exact (Q.sphere.isRelLowerSet_faces htri).2 hsub (P.sphere.isRelLowerSet_faces hf).1
  exact le_antisymm (helper b c fam gam hb hc hS hT hV) (helper c b gam fam hc hb hT hS hV.symm)

theorem familyChild_unique (b : IrredBlock V) (fam gam : RootFamily V)
    (hf : ValidRootFamily b fam) (hg : ValidRootFamily b gam) {S : PC V}
    (hS : RealizesRootFamily b fam S) (hT : RealizesRootFamily b gam S)
    {p : Finset V × PC V} (hp : p∈fam) :
    p∈gam := by
  have h := valid_family_member_all b fam hf p hp
  have hn : p.1∉S := fun hm => ((family_root_facet_present_iff b fam hf hS h.1 h.2.1).mp hm) ⟨p,hp,rfl⟩
  have hq : ∃ q∈gam,q.1=p.1 := by
    by_contra hno
    exact hn ((family_root_facet_present_iff b gam hg hT h.1 h.2.1).mpr hno)
  obtain ⟨q,hq,he⟩ := hq
  obtain ⟨ht,P,hP,hPS,hrP,htr⟩ := root_family_child_cut b fam hf hS p hp
  obtain ⟨ht',Q,hQ,hQS,hrQ,hqr⟩ := root_family_child_cut b gam hg hT q hq
  rcases p with ⟨t,B⟩
  rcases q with ⟨s,C⟩
  change s=t at he
  subst s
  have hBC := (graft_pair_unique ht P Q (hPS.trans hQS.symm) b.root_card htr.symm hrP hrQ).2
  have hEq : B=C := hP.symm.trans (hBC.trans hQ)
  subst C
  exact hq

#print axioms familyRoot_unique
#print axioms familyChild_unique
end RandomThresholds.PlanarEnumeration
