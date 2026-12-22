module

public import NeuralCodes.Decide
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursive recognition of collapsible complexes

In the collapsibility problem of Lemma 5.17, a list of lists of natural numbers specifies
the nonempty faces. The order and repetitions of faces or vertices are immaterial. The
test `collapseLists` runs the free-pair search of `NeuralCodes.Decide` for as many steps as
there are rows. To show primitive recursiveness, we also give the search in breadth-first
form, iterating a function on lists of complexes.
-/

@[expose] public section

namespace NeuralCodes

open Primrec PreAbstractSimplicialComplex

/-- Collapsibility test on a list of faces. -/
def collapseLists (F : List (List ℕ)) : Prop :=
  collapsibleSearch F.length (F.map List.toFinset).toFinset = true

/-- The face-list test recognizes collapsibility by free pairs (Definition B.1). -/
theorem collapseLists_iff_collapsible {K : PreAbstractSimplicialComplex ℕ}
    {F : List (List ℕ)} (hF : ∀ σ, σ ∈ K ↔ σ ∈ (F.map List.toFinset).toFinset) :
    collapseLists F ↔ Collapsible K := by
  apply collapsibleSearch_eq_true_iff _ _ _ hF
  exact (List.toFinset_card_le _).trans (by simp)

theorem primrec_mem : PrimrecRel fun (x : ℕ) (s : List ℕ) => x ∈ s.toFinset :=
  (Primrec.eq.exists_mem_list.swap).of_eq fun _ _ => by simp

theorem primrec_subset : PrimrecRel fun s t : List ℕ => s.toFinset ⊆ t.toFinset :=
  primrec_mem.forall_mem_list.of_eq fun _ _ => by simp [Finset.subset_iff]

theorem primrec_same : PrimrecRel fun s t : List ℕ => s.toFinset = t.toFinset :=
  (PrimrecPred.and primrec_subset primrec_subset.swap).primrecRel.of_eq fun _ _ =>
    ⟨fun h => Finset.Subset.antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

private def faces (F : List (List ℕ)) : Finset (Finset ℕ) :=
  (F.map List.toFinset).toFinset

private theorem mem_faces {F : List (List ℕ)} {σ : Finset ℕ} :
    σ ∈ faces F ↔ ∃ s ∈ F, s.toFinset = σ := by simp [faces]

private theorem primrec_card_one : PrimrecPred fun s : List ℕ => s.toFinset.card = 1 := by
  have h : PrimrecRel fun (x : ℕ) (s : List ℕ) => ∀ y ∈ s, y = x :=
    Primrec.eq.forall_mem_list.swap
  refine (h.exists_mem_list.comp .id .id).of_eq fun s => ?_
  change (∃ x ∈ s, ∀ y ∈ s, y = x) ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, ?_⟩
    ext y
    rw [List.mem_toFinset, Finset.mem_singleton]
    exact ⟨h y, fun h => h.symm ▸ hx⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, by rw [← List.mem_toFinset, hx]; simp, fun y hy => ?_⟩
    rwa [← List.mem_toFinset, hx, Finset.mem_singleton] at hy

private theorem primrec_point : PrimrecPred fun F => IsPointFaces (faces F) := by
  have h : PrimrecRel fun (s : List ℕ) (F : List (List ℕ)) =>
      (∀ t ∈ F, t.toFinset = s.toFinset) ∧ s.toFinset.card = 1 :=
    PrimrecPred.and primrec_same.forall_mem_list.swap (primrec_card_one.comp fst)
  refine (h.exists_mem_list.comp .id .id).of_eq fun F => ?_
  change (∃ s ∈ F, (∀ t ∈ F, t.toFinset = s.toFinset) ∧ s.toFinset.card = 1) ↔ _
  constructor
  · rintro ⟨s, hs, hall, hcard⟩
    refine ⟨s.toFinset, mem_faces.mpr ⟨s, hs, rfl⟩, ?_, hcard⟩
    ext σ
    rw [mem_faces, Finset.mem_singleton]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact hall t ht, fun h => ⟨s, hs, h.symm⟩⟩
  · rintro ⟨σ, hσ, hF, hcard⟩
    obtain ⟨s, hs, rfl⟩ := mem_faces.mp hσ
    refine ⟨s, hs, fun t ht => ?_, hcard⟩
    rw [← Finset.mem_singleton, ← hF]
    exact mem_faces.mpr ⟨t, ht, rfl⟩

/-- Testing a candidate lower face against the list of possible upper faces. -/
theorem primrec_free : PrimrecRel fun (s : List ℕ) (F : List (List ℕ)) =>
    ∃ t ∈ F, IsFreeIn (F.map List.toFinset).toFinset s.toFinset t.toFinset := by
  have h : PrimrecRel fun (w : List ℕ) (st : List ℕ × List ℕ) =>
      ¬ st.1.toFinset ⊆ w.toFinset ∨
      w.toFinset = st.1.toFinset ∨ w.toFinset = st.2.toFinset :=
    PrimrecPred.or (primrec_subset.comp (fst.comp snd) fst).not
      ((primrec_same.comp fst (fst.comp snd)).or (primrec_same.comp fst (snd.comp snd)))
  have g : PrimrecRel fun (t : List ℕ) (p : List ℕ × List (List ℕ)) =>
      IsFreeIn (faces p.2) p.1.toFinset t.toFinset := by
    refine (PrimrecPred.and
      ((primrec_subset.comp (fst.comp snd) fst).and (primrec_subset.comp fst (fst.comp snd)).not)
      (h.forall_mem_list.comp (snd.comp snd) ((fst.comp snd).pair fst))).primrecRel.of_eq
      fun t p => ?_
    simp [IsFreeIn, mem_faces, Finset.ssubset_def, ← imp_iff_not_or]
  exact g.exists_mem_list.comp snd .id

private def remove (F : List (List ℕ)) (s : List ℕ) : List (List ℕ) :=
  F.filter fun w => ¬ s.toFinset ⊆ w.toFinset

private theorem faces_remove (F : List (List ℕ)) (s : List ℕ) :
    faces (remove F s) = (faces F).filter fun ω => ¬ s.toFinset ⊆ ω := by
  ext ω
  simp only [mem_faces, remove, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
  constructor
  · rintro ⟨w, ⟨hw, h⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, h⟩
  · rintro ⟨⟨w, hw, rfl⟩, h⟩
    exact ⟨w, ⟨hw, h⟩, rfl⟩

/-- Descendants after one step. A point stays in the search. -/
private def descendants (F : List (List ℕ)) : List (List (List ℕ)) :=
  (if IsPointFaces (faces F) then [F] else []) ++
    (F.filter fun s => ∃ t ∈ F, IsFreeIn (faces F) s.toFinset t.toFinset).map (remove F)

private theorem primrec_descendants : Primrec descendants := by
  have hr : Primrec₂ remove := primrec_subset.swap.not.listFilter
  exact list_append.comp (Primrec.ite primrec_point
    (list_cons.comp .id (const [])) (const []))
    (list_map (primrec_free.listFilter.comp .id .id) hr)

private theorem search_succ (k : ℕ) (F : List (List ℕ)) :
    collapsibleSearch (k + 1) (faces F) = true ↔
      ∃ G ∈ descendants F, collapsibleSearch k (faces G) = true := by
  rw [collapsibleSearch, Bool.or_eq_true]
  simp only [decide_eq_true_eq, mem_faces, descendants, List.mem_append, List.mem_map,
    List.mem_filter]
  by_cases h : IsPointFaces (faces F)
  · have hk : collapsibleSearch k (faces F) = true := by
      cases k <;> simp [collapsibleSearch, h]
    exact ⟨fun _ => ⟨F, .inl (by simp [h]), hk⟩, fun _ => .inl h⟩
  simp [h, faces_remove]
  aesop

private theorem search_breadth (k : ℕ) (L : List (List (List ℕ))) :
    (∃ F ∈ L, collapsibleSearch k (faces F) = true) ↔
      ∃ F ∈ (fun M : List (List (List ℕ)) => M.flatMap descendants)^[k] L,
        IsPointFaces (faces F) := by
  induction k generalizing L with
  | zero => simp [collapsibleSearch]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ← ih]
    simp only [search_succ, List.mem_flatMap]
    constructor
    · rintro ⟨F, hF, G, hG, h⟩
      exact ⟨G, ⟨F, hF, hG⟩, h⟩
    · rintro ⟨G, ⟨F, hF, hG⟩, h⟩
      exact ⟨F, hF, G, hG, h⟩

/-- The free-pair search defines a primitive recursive predicate on lists of faces. -/
theorem primrec_collapseLists : PrimrecPred collapseLists := by
  have p : Primrec fun L : List (List (List ℕ)) => L.flatMap descendants :=
    list_flatMap .id (primrec_descendants.comp₂ .right)
  refine (primrec_point.exists_mem_list.comp
    (nat_iterate list_length (list_cons.comp .id (const [])) (p.comp₂ .right))).of_eq
      fun F => ?_
  simpa [collapseLists, faces] using (search_breadth F.length [F]).symm

/-- Proposition B.2 when the set of faces is finite, allowing an infinite set of labels. -/
theorem proposition_B_2_of_finite_faces {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite) :
    PaperCollapsible K ↔ Collapsible K := by
  rw [PaperCollapsible, collapsible_iff]
  refine exists_congr fun v => ⟨fun h => ?_, fun h =>
    h.property_of_elementaryCollapsesTo (p := Relation.ReflTransGen ElemCollapse K)
      (fun _ _ he h₀ => h₀.tail (elemCollapse_of_elementaryCollapsesTo he)) .refl⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact CollapsesTo.refl _
  | head hstep _ ih =>
    obtain ⟨σ, τ, hσ, hστ, hu, rfl⟩ := hstep
    refine CollapsesTo.trans ?_ (ih (hfin.subset fun _ h => (mem_deletion.mp h).1))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr hστ.2))
    refine collapsesTo_deletion_of_card k _ σ τ hk hσ hστ.1 hu.1.1 ?_
    intro ω hω hσω
    obtain ⟨ρ, hωρ, hmax⟩ := hfin.exists_le_maximal hω
    have hρ : IsFacet _ ρ := ⟨hmax.prop, fun _ h h' => (hmax.eq_of_le h h').symm⟩
    exact hu.2.2 hρ (hσω.trans hωρ) ▸ hωρ

/-- On a face list the primitive recursive test decides Definition 5.1(2). -/
theorem collapseLists_iff {K : PreAbstractSimplicialComplex ℕ} {F : List (List ℕ)}
    (hF : ∀ σ, σ ∈ K ↔ σ ∈ (F.map List.toFinset).toFinset) :
    collapseLists F ↔ PaperCollapsible K := by
  have hfin := (F.map List.toFinset).toFinset.finite_toSet
  exact (collapseLists_iff_collapsible hF).trans
    (proposition_B_2_of_finite_faces (hfin.subset fun σ hσ => (hF σ).mp hσ)).symm

end NeuralCodes
