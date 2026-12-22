module

public import GHSpheres.KatzFaceJoin
public import TopComb.Nerve.Functorial
public import TopComb.Nerve.FiberLemma

/-!
# Restricting a good cover for Remark 5.7

A subfamily that covers the same space induces a homotopy equivalence on
nerves. Shrink each omitted open set by intersection with a member of the
subfamily. The functorial nerve lemma compares this refinement with the
original cover. The omitted vertices in the refined nerve retract to the
chosen members by a simplicial map contiguous to the identity.
-/

@[expose] public section

noncomputable section
namespace GHSpheres.Katz

open TopComb.Nerve AbstractSimplicialComplex PreAbstractSimplicialComplex
open scoped ContinuousMap

universe u
variable {ι : Type u}

/-- A vertex retraction that is contiguous to the identity realizes to a
homotopy inverse to the inclusion of a full subcomplex. -/
theorem retract_full [DecidableEq ι] (K : AbstractSimplicialComplex ι) (S : Set ι)
    (r : ι → ι) (hm : ∀ i, r i ∈ S) (hf : ∀ i ∈ S, r i = i)
    (hc : ∀ s ∈ K, s ∪ s.image r ∈ K) :
    InclusionHomotopyEquiv (fullSub K.toPreAbstractSimplicialComplex S)
      K.toPreAbstractSimplicialComplex := by
  let M := fullSub K.toPreAbstractSimplicialComplex S
  let f : SimplicialMap K.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex :=
    ⟨r, fun s hs => (K.isRelLowerSet_faces (hc s hs)).2 Finset.subset_union_right
      ((K.isRelLowerSet_faces hs).1.image _)⟩
  have hom : f.realizationMap.Homotopic (.id _) := by
    refine homotopic_of_forall_support_subset _ _ fun s => ⟨_, hc _ s.2, fun x => ?_⟩
    rw [TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
      ContinuousMap.id_apply, faceInclusion_val]
    exact ⟨(Finset.image_subset_image (StandardSimplex.support_subset x)).trans
      Finset.subset_union_right, (StandardSimplex.support_subset x).trans Finset.subset_union_left⟩
  let e := realizationHomeomorph K
  let i : C(Poly M, K.Realization) := (e.symm : C(_, _)).comp (polyInclusion (fullSub_le ..))
  have hi (x : Poly M) : (i x).1 = x.1.1 := by
    rw [← realizationHomeomorph_val]
    change (e (e.symm _)).1.1 = _
    rw [e.apply_symm_apply]
    rfl
  have hM (y : K.Realization) : (e (f.realizationMap y)).1.1.support ∈ M := by
    rw [realizationHomeomorph_val,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap]
    refine ⟨f.map_face (support_mem K y), ?_⟩
    intro a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
    exact hm b
  let g : C(K.Realization, Poly M) :=
    ⟨fun y => ⟨(e (f.realizationMap y)).1, hM y⟩, (continuous_subtype_val.comp
      (e.continuous.comp f.realizationMap.continuous)).subtype_mk _⟩
  have h₁ : g.comp i = .id _ := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (e (f.realizationMap (i x))).1.1 = x.1.1
    rw [realizationHomeomorph_val, SimplicialMap.realizationMap_val, hi]
    exact (Finsupp.mapDomain_congr (g := id) (fun a ha => hf a (x.2.2 ha))).trans
      Finsupp.mapDomain_id
  have h₂ : i.comp g = f.realizationMap := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    exact (hi (g y)).trans (realizationHomeomorph_val K _)
  let w : Poly M ≃ₕ K.Realization :=
    ⟨i, g, by rw [h₁], by rw [h₂]; exact hom⟩
  refine ⟨w.trans e.toHomotopyEquiv, fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ((polyInclusion (fullSub_le ..)) x))


variable {X : Type u} [TopologicalSpace X] [ParacompactSpace X] [NormalSpace X]

/-- Restricting a good open cover to a subfamily that still covers induces
a homotopy equivalence by inclusion, even for an infinite family. -/
theorem nerve_subcover {U : ι → Set X} (hU : ∀ i, (U i).Nonempty)
    (ho : ∀ i, IsOpen (U i))
    (hg : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (S : Set ι) (hS : ⋃ i ∈ S, U i = Set.univ) :
    InclusionHomotopyEquiv (fullSub (nerve U hU).toPreAbstractSimplicialComplex S)
      (nerve U hU).toPreAbstractSimplicialComplex := by
  classical
  have hex (i : ι) : ∃ j ∈ S, (U i ∩ U j).Nonempty ∧ (i ∈ S → j = i) := by
    obtain ⟨x, hx⟩ := hU i
    by_cases hi : i ∈ S
    · exact ⟨i, hi, ⟨x, hx, hx⟩, fun _ => rfl⟩
    obtain ⟨j, hj, hk⟩ := Set.mem_iUnion₂.mp (hS.symm ▸ Set.mem_univ x : x ∈ ⋃ i ∈ S, U i)
    exact ⟨j, hj, ⟨x, hx, hk⟩, fun h => (hi h).elim⟩
  choose r hr hV hf using hex
  let V := fun i => U i ∩ U (r i)
  have eq (i : ι) (hi : i ∈ S) : V i = U i := by simp [V, hf i hi]
  have he (s : Finset ι) : (⋂ i ∈ s, V i) = ⋂ i ∈ s ∪ s.image r, U i := by
    ext x
    simp only [Set.mem_iInter₂]
    constructor
    · intro h i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact (h i hi).1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact (h j hj).2
    intro h i hi
    exact ⟨h i (Finset.mem_union_left _ hi),
      h (r i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))⟩
  have hc : ⋃ i, V i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hS.symm ▸ Set.mem_univ x : x ∈ ⋃ i ∈ S, U i)
    exact Set.mem_iUnion.mpr ⟨i, (eq i hi).symm ▸ hx⟩
  have hgv (s : Finset ι) (hs : s.Nonempty) (hn : (⋂ i ∈ s, V i).Nonempty) :
      ContractibleSpace ↥(⋂ i ∈ s, V i) := by
    rw [he] at hn ⊢
    exact hg _ (hs.mono Finset.subset_union_left) hn
  have hVU : ∀ i, V i ⊆ U i := fun _ => Set.inter_subset_left
  obtain ⟨e, he'⟩ := exists_homotopyEquiv_realizationMap_nerve
    (fun i => (ho i).inter (ho (r i))) ho hV hU hc hgv hg hVU
  have hnr := nerve_mono hV hU hVU
  have hsame : fullSub (nerve U hU).toPreAbstractSimplicialComplex S =
      fullSub (nerve V hV).toPreAbstractSimplicialComplex S := by
    refine SetLike.ext fun s => ?_
    constructor
    · rintro ⟨hs, ht⟩
      obtain ⟨hn, x, hx⟩ := mem_nerve_iff.mp hs
      exact ⟨mem_nerve_iff.mpr ⟨hn, x, Set.mem_iInter₂.mpr fun i hi =>
        (eq i (ht hi)).symm ▸ Set.mem_iInter₂.mp hx i hi⟩, ht⟩
    exact fun h => ⟨hnr h.1, h.2⟩
  have adj (s : Finset ι) (hs : s ∈ nerve V hV) : s ∪ s.image r ∈ nerve V hV := by
    obtain ⟨hn, x, hx⟩ := mem_nerve_iff.mp hs
    refine mem_nerve_iff.mpr ⟨hn.mono Finset.subset_union_left, x, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact Set.mem_iInter₂.mp hx i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [eq _ (hr _)]
    exact (Set.mem_iInter₂.mp hx j hj).2
  rw [hsame]
  refine (retract_full (nerve V hV) S r hr hf adj).trans ?_
  let a := realizationHomeomorph (nerve V hV)
  let b := realizationHomeomorph (nerve U hU)
  refine ⟨a.symm.toHomotopyEquiv.trans (e.trans b.toHomotopyEquiv), fun p => ?_⟩
  apply Subtype.ext
  change (b (e.toFun (a.symm p))).1.1 = p.1.1
  rw [realizationHomeomorph_val, he', realizationMap_val, ← realizationHomeomorph_val]
  exact congrArg (fun z => z.1.1) (a.apply_symm_apply p)

end GHSpheres.Katz
