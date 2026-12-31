import RandomThresholds.PlanarEnumerationLeafObstruction
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open scoped BigOperators
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [LinearOrder V]

noncomputable def sheetVertices (S : I→PC V) : Finset (I×V) := by
  classical
  exact Finset.univ.filter (fun iv => iv.2∈(S iv.1).vertices)

omit [DecidableEq I] [LinearOrder V] in theorem mem_sheetVertices (S : I→PC V) (iv : I×V) :
    iv∈sheetVertices S ↔ iv.2∈(S iv.1).vertices := by
  classical
  simp [sheetVertices]

noncomputable def sheetMarks (M : Finset (I×Finset V)) (i : I) : Finset (Finset V) :=
  (M.filter (fun f => f.1=i)).image Prod.snd

omit [Fintype I] [Fintype V] in theorem mem_sheetMarks (M : Finset (I×Finset V)) (i : I) (f : Finset V) :
    f∈sheetMarks M i ↔ (i,f)∈M := by
  simp only [sheetMarks,mem_image,mem_filter]
  constructor
  · rintro ⟨⟨j,g⟩,⟨hm,hj⟩,hg⟩
    dsimp at hj hg
    subst j; subst g; exact hm
  · intro hm; exact ⟨(i,f),⟨hm,rfl⟩,rfl⟩

omit [Fintype V] in theorem sum_sheetMarks_card (M : Finset (I×Finset V)) :
    ∑ i, (sheetMarks M i).card = M.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=Finset.univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro i _
  apply card_image_of_injOn
  rintro ⟨j,f⟩ hj ⟨k,g⟩ hk hfg
  obtain ⟨_,hj'⟩ := mem_filter.mp hj
  obtain ⟨_,hk'⟩ := mem_filter.mp hk
  exact Prod.ext (hj'.trans hk'.symm) hfg

/-- Across a disjoint family of capped sheets, count every duplicate label
globally, so a clean interior vertex can have no occurrence on another
sheet either. Each duplicate role receives one incident marked face. -/
theorem global_clean_marks_exists {n : ℕ} (X : AbstractSimplicialComplex (Fin n))
    (S : I→PC V) (hS : ∀ i, (S i).IsCombinatorialSphere 2)
    (aux : Finset (I×Finset V)) (lab : I×V → Fin n)
    (haux : ∀ i f, f∈S i → f.card=3 → (i,f)∉aux →
      (f.image (fun v => lab (i,v))).card=3 ∧ f.image (fun v => lab (i,v))∈X)
    (hauxOrig : ∀ jf∈aux, jf.2∈S jf.1 ∧ jf.2.card=3) :
    ∃ M : Finset (I×Finset V), aux⊆M ∧
      (∀ jf∈M, jf.2∈S jf.1 ∧ jf.2.card=3) ∧
      (∀ i, CleanLeafRoles X (S i) (sheetMarks M i) (fun v => lab (i,v))) ∧
      (∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f) ∧
      (∑ i, (sheetMarks M i).card) ≤ aux.card + 2*((sheetVertices S).card -
        ((sheetVertices S).image lab).card) := by
  classical
  let A := sheetVertices S
  let D := duplicateVertices A lab
  have hfac : ∀ v : D, ∃ f∈S v.val.1, f.card=3 ∧ v.val.2∈f := by
    intro v
    have hv : v.val.2∈(S v.val.1).vertices :=
      (mem_sheetVertices S v.val).mp ((mem_duplicateVertices A lab v.val).mp v.property).1
    obtain ⟨f,hf,hle,hc⟩ := (hS v.val.1).isPure.exists_coface hv
    exact ⟨f,hf,hc,singleton_subset_iff.mp hle⟩
  choose mark hmark using hfac
  let markPair : D → I×Finset V := fun a => (a.val.1,mark a)
  let M := aux∪D.attach.image markPair
  have hm : aux⊆M := subset_union_left
  have him : ∀ iv∈D, ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f := by
    intro iv hiv
    let a : D := ⟨iv,hiv⟩
    refine ⟨mark a,(mem_sheetMarks M iv.1 (mark a)).mpr (mem_union.mpr (Or.inr
      (mem_image.mpr ⟨a,mem_attach _ _,rfl⟩))),hmark a⟩
  refine ⟨M,hm,?_,?_,him,?_⟩
  · intro jf hjf
    rcases mem_union.mp hjf with hh|hh
    · exact hauxOrig jf hh
    · obtain ⟨a,_,rfl⟩ := mem_image.mp hh
      exact ⟨(hmark a).1,(hmark a).2.1⟩
  · intro i
    refine ⟨?_,?_⟩
    · intro v hv w hw hn he
      have hd : (i,v)∈D := (mem_duplicateVertices A lab (i,v)).mpr
        ⟨(mem_sheetVertices S (i,v)).mpr hv,(i,w),(mem_sheetVertices S (i,w)).mpr hw,
          (fun h => hn (congrArg Prod.snd h)),he⟩
      exact him (i,v) hd
    · intro f hf hc hno
      exact haux i f hf hc (fun h => hno ((mem_sheetMarks M i f).mpr (hm h)))
  · rw [sum_sheetMarks_card]
    have hle := card_union_le aux (D.attach.image markPair)
    have hcard := card_image_le (f:=markPair) (s:=D.attach)
    rw [card_attach] at hcard
    have hD := duplicateVertices_card A lab
    change M.card ≤ aux.card + 2*(A.card-(A.image lab).card)
    change M.card ≤ aux.card +(D.attach.image markPair).card at hle
    change D.card ≤ 2*(A.card-(A.image lab).card) at hD
    omega

#print axioms global_clean_marks_exists

/-- Globally unique original labels for all interior vertices of an
unmarked leaf, not merely uniqueness among vertices on its own sheet. -/
theorem clean_interior_global_unique {n : ℕ} (S : I→PC V)
    (i : I) (hS : (S i).IsCombinatorialSphere 2) (lab : I×V→Fin n)
    (M : Finset (I×Finset V))
    (hdup : ∀ iv∈duplicateVertices (sheetVertices S) lab,
        ∃ f∈sheetMarks M iv.1, f∈S iv.1 ∧ f.card=3 ∧ iv.2∈f)
    {r : Finset V} {T : BlockTree V} (h : Represents (S i) r T)
    {b : IrredBlock V} (hb : LeafIn b T)
    (hclean : ∀ f∈b.sphere, f.card=3 → f∉sheetMarks M i)
    {v : V} (hv : v∈b.sphere.vertices) (hvr : v∉b.root)
    (jw : I×V) (hw : jw∈sheetVertices S) (hl : lab (i,v)=lab jw) : jw=(i,v) := by
  have hverts : b.sphere.vertices⊆(S i).vertices := by
    rw [← vertices_erase_triangle b.root_card b.sphere_isSphere b.root_mem]
    exact vertices_mono (represented_leaf_disk h hb).2.1
  by_contra hn
  have hd : (i,v)∈duplicateVertices (sheetVertices S) lab :=
    (mem_duplicateVertices _ _ _).mpr ⟨(mem_sheetVertices S (i,v)).mpr (hverts hv),jw,hw,Ne.symm hn,hl⟩
  obtain ⟨f,hm,hf,hc,hvf⟩ := hdup (i,v) hd
  exact hclean f (leaf_interior_facet hS h hb hv hvr hf hc hvf).1 hc hm

#print axioms clean_interior_global_unique
end RandomThresholds.PlanarEnumeration
