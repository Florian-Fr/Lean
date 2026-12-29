module

public import TopComb.Probability.RandomGraph.DeferredArrivalRanks
public import TopComb.Probability.RandomGraph.ExceptionalCliqueCount

@[expose] public section

/-! # The ordinary parent-child rule for actual clique facets -/

noncomputable section

open Finset SimpleGraph
open scoped Classical

namespace TopComb.RandomGraph

variable {V : Type} [DecidableEq V]
variable {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

namespace ArrivalRanks

variable (C : ArrivalRanks G d root A)

/-- An ordinary facet is the unique facet built using the prescribed parent
of a non-root arrival. -/
def ordinary (f : DFace d (allCliqueFaces G)) : Prop :=
  ∃ x ∈ A, x ∉ root ∧ f.val = Insert.insert x (C.parent x)

/-- The vertex of an ordinary facet that arrives last. -/
def latest (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) : V := h.choose

theorem latest_mem (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    C.latest f h ∈ A := h.choose_spec.1

theorem latest_not_root (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    C.latest f h ∉ root := h.choose_spec.2.1

theorem val_eq_insert_latest (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    f.val = Insert.insert (C.latest f h) (C.parent (C.latest f h)) := h.choose_spec.2.2

theorem rank_latest_pos (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    0 < C.rank (C.latest f h) := by
  have hz := C.rank_zero _ (C.latest_mem f h)
  by_contra! hn
  exact C.latest_not_root f h (hz.1 (by omega))

theorem mem_latest (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    C.latest f h ∈ f.val := by rw [C.val_eq_insert_latest f h]; simp

theorem rank_le_latest (f : DFace d (allCliqueFaces G)) (h : C.ordinary f)
    (y : V) (hy : y ∈ f.val) : C.rank y ≤ C.rank (C.latest f h) := by
  rw [C.val_eq_insert_latest f h] at hy
  rcases mem_insert.1 hy with rfl | hy
  · exact le_rfl
  · exact (C.parent_earlier _ (C.latest_mem f h) (C.latest_not_root f h) y hy).le

theorem latest_eq_of_rank_eq (f g : DFace d (allCliqueFaces G))
    (hf : C.ordinary f) (hg : C.ordinary g)
    (he : C.rank (C.latest f hf) = C.rank (C.latest g hg)) : f=g := by
  have hxy := C.rank_inj _ (C.latest_mem f hf) _ (C.latest_mem g hg)
    (C.rank_latest_pos f hf) he
  apply Subtype.ext
  rw [C.val_eq_insert_latest f hf,C.val_eq_insert_latest g hg,hxy]

theorem latest_not_mem_parent (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    C.latest f h ∉ C.parent (C.latest f h) := by
  intro hm
  exact (lt_irrefl _) (C.parent_earlier _ (C.latest_mem f h) (C.latest_not_root f h) _ hm)

/-- For an ordinary facet enumerate its d parent vertices, hence its d
new ridges, one opposite each older vertex. -/
def parentEnum (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) :
    Fin d ≃ (C.parent (C.latest f h) : Finset V) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe]
    exact C.parent_card _ (C.latest_mem f h) (C.latest_not_root f h))).symm

/-- The ridge whose test adds the last vertex of an ordinary facet. -/
def actualParent (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) : DRidge d V :=
  ⟨C.parent (C.latest f h),C.parent_card _ (C.latest_mem f h) (C.latest_not_root f h)⟩

/-- The `i`th new ridge of an ordinary facet: it contains the last vertex. -/
def actualCreated (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) (i : Fin d) :
    DRidge d V :=
  ⟨f.val.erase (C.parentEnum f h i).val, by
    have hm : (C.parentEnum f h i).val ∈ f.val := by
      rw [C.val_eq_insert_latest f h]
      exact mem_insert_of_mem (C.parentEnum f h i).property
    rw [card_erase_of_mem hm,f.property.2]
    omega⟩

theorem actualCreated_incident (f : DFace d (allCliqueFaces G)) (h : C.ordinary f) (i : Fin d) :
    dFaceIncident f (C.actualCreated f h i) := erase_subset _ _

theorem latest_mem_actualCreated (f : DFace d (allCliqueFaces G)) (h : C.ordinary f)
    (i : Fin d) : C.latest f h ∈ (C.actualCreated f h i).val := by
  apply mem_erase.2
  refine ⟨?_,C.mem_latest f h⟩
  intro he
  have hh := C.parent_earlier _ (C.latest_mem f h) (C.latest_not_root f h)
    _ (C.parentEnum f h i).property
  have hr := congrArg C.rank he
  omega

/-- Uniqueness rule: every other ordinary coface of an ordinary created
ridge is later, and that whole ridge is its prescribed parent. -/
theorem actualParent_eq_created_of_incident (f g : DFace d (allCliqueFaces G))
    (hf : C.ordinary f) (hg : C.ordinary g) (hne : g ≠ f) (i : Fin d)
    (hi : dFaceIncident g (C.actualCreated f hf i)) :
    C.actualParent g hg = C.actualCreated f hf i := by
  have hle := C.rank_le_latest g hg _ (hi (C.latest_mem_actualCreated f hf i))
  have hlt : C.rank (C.latest f hf) < C.rank (C.latest g hg) := by
    by_contra h
    exact hne (C.latest_eq_of_rank_eq g f hg hf (by omega))
  apply Subtype.ext
  apply (eq_of_subset_of_card_le ?_ (by rw [(C.actualParent g hg).property,
    (C.actualCreated f hf i).property])).symm
  intro y hy
  have hgy := hi hy
  rw [C.val_eq_insert_latest g hg] at hgy
  rcases mem_insert.1 hgy with he | hyP
  · have hfy := C.rank_le_latest f hf y (C.actualCreated_incident f hf i hy)
    rw [he] at hfy
    omega
  · exact hyP

/-- The abstract CoreLocalization ordinary-child assumptions now hold for the
actual finite clique complex. The arbitrary fallback is irrelevant on ordinary facets. -/
def ordinaryParent (fallback : DRidge d V) (f : DFace d (allCliqueFaces G)) : DRidge d V :=
  if h : C.ordinary f then C.actualParent f h else fallback

/-- The new ridges of an ordinary facet, with a fixed value for all other facets. -/
def ordinaryCreated (fallback : DRidge d V) (f : DFace d (allCliqueFaces G)) (i : Fin d) :
    DRidge d V :=
  if h : C.ordinary f then C.actualCreated f h i else fallback

theorem hasOrdinaryChildren (fallback : DRidge d V) :
    HasOrdinaryChildren C.ordinary dFaceIncident (C.ordinaryParent fallback)
      (C.ordinaryCreated fallback) := by
  constructor
  · intro f hf i
    simpa [ordinaryCreated,hf] using C.actualCreated_incident f hf i
  · intro f g hf hg hne i hinc
    simp [ordinaryParent,ordinaryCreated,hf,hg] at hinc ⊢
    exact C.actualParent_eq_created_of_incident f g hf hg hne i hinc


variable [Fintype V]

/-- Older neighbors, including the prescribed d-edge bundle. -/
def olderNeighbors (x : V) : Finset V :=
  A.filter fun y => C.rank y < C.rank x ∧ G.Adj x y

omit [Fintype V] in
theorem parent_subset_olderNeighbors (x : V) (hx : x ∈ A) (hn : x ∉ root) :
    C.parent x ⊆ C.olderNeighbors x := by
  intro y hy
  refine mem_filter.2 ⟨C.parent_subset x hx hn hy,C.parent_earlier x hx hn y hy,?_⟩
  have hne : x ≠ y := by
    intro h
    have hh := C.parent_earlier x hx hn y hy
    rw [← h] at hh
    exact (lt_irrefl _) hh
  exact C.parent_clique x hx hn (mem_insert_self _ _) (mem_insert_of_mem hy) hne

/-- Discovered nonordinary facets, including the initial root. -/
def marks : Finset (DFace d (allCliqueFaces G)) :=
  univ.filter fun f => f.val ⊆ A ∧ ¬ C.ordinary f

/-- Every discovered nonordinary facet other than the root has a latest
vertex and a nonprescribed d-set of older neighbors. -/
theorem mem_marks_representative (hroot : root.card=d+1)
    (f : DFace d (allCliqueFaces G)) (hf : f ∈ C.marks) (hne : f.val ≠ root) :
    ∃ t ∈ exceptionalFacetRepresentatives (A \ root) d C.parent C.olderNeighbors,
      f.val = Insert.insert t.1 t.2 := by
  obtain ⟨hsub,hnorm⟩ := (mem_filter.1 hf).2
  have hn : f.val.Nonempty := card_pos.1 (by rw [f.property.2]; omega)
  obtain ⟨x,hx,hmax⟩ := exists_max_image f.val C.rank hn
  have hxA := hsub hx
  have hxroot : x ∉ root := by
    intro hr
    have hz := (C.rank_zero x hxA).2 hr
    have hs : f.val ⊆ root := by
      intro y hy
      apply (C.rank_zero y (hsub hy)).1
      have hh := hmax y hy
      omega
    exact hne (eq_of_subset_of_card_le hs (by rw [f.property.2,hroot]))
  let B := f.val.erase x
  have hcard : B.card=d := by rw [card_erase_of_mem hx,f.property.2]; omega
  have hB : B ⊆ C.olderNeighbors x := by
    intro y hy
    obtain ⟨hyx,hyf⟩ := mem_erase.1 hy
    have hyl := hmax y hyf
    have hlt : C.rank y < C.rank x := by
      by_contra! he
      have hpos : 0 < C.rank x := by
        have hn := C.rank_zero x hxA
        by_contra! hz
        exact hxroot (hn.1 (by omega))
      exact hyx (C.rank_inj x hxA y (hsub hyf) hpos (by omega)).symm
    exact mem_filter.2 ⟨hsub hyf,hlt,f.property.1 hx hyf (Ne.symm hyx)⟩
  have hEq : Insert.insert x B=f.val := insert_erase hx
  have hneP : B ≠ C.parent x := by
    intro he
    apply hnorm
    exact ⟨x,hxA,hxroot,by rw [← he,hEq]⟩
  refine ⟨⟨x,B⟩,?_,hEq.symm⟩
  exact mem_sigma.2 ⟨mem_sdiff.2 ⟨hxA,hxroot⟩,
    mem_erase.2 ⟨hneP,mem_powersetCard.2 ⟨hB,hcard⟩⟩⟩

/-- Actual bound by the total number of extra older edges. -/
theorem card_marks_le (hroot : root.card=d+1) (J : ℕ)
    (hbudget : ∑ x ∈ A \ root, (C.olderNeighbors x \ C.parent x).card ≤ J) :
    C.marks.card ≤ 1 + J * (d+J).choose d := by
  let reps := exceptionalFacetRepresentatives (A \ root) d C.parent C.olderNeighbors
  let targets := Insert.insert root (reps.image fun t => Insert.insert t.1 t.2)
  have hsub : C.marks.image Subtype.val ⊆ targets := by
    intro U hU
    obtain ⟨f,hf,rfl⟩ := mem_image.1 hU
    by_cases hEq : f.val=root
    · simp [targets,hEq]
    · obtain ⟨t,ht,he⟩ := C.mem_marks_representative hroot f hf hEq
      exact mem_insert_of_mem (mem_image.2 ⟨t,ht,he.symm⟩)
  calc
    C.marks.card = (C.marks.image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ targets.card := card_le_card hsub
    _ ≤ (reps.image fun t => Insert.insert t.1 t.2).card+1 := card_insert_le _ _
    _ ≤ reps.card+1 := Nat.add_le_add_right card_image_le _
    _ ≤ _ := by
      have hb := card_exceptionalFacetRepresentatives_le (A \ root) C.parent C.olderNeighbors
        (fun x hx => C.parent_subset_olderNeighbors x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2)
        (fun x hx => C.parent_card x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2) hbudget
      change reps.card ≤ J * (d + J).choose d at hb
      omega

/-- Every ambient facet lying in the discovered ball is either ordinary
or a mark. -/
theorem ordinaryOffMarks_of_arrived (level : DFace d (allCliqueFaces G) → ℕ) (L : ℕ)
    (hcover : ∀ f, level f ≤ L → f.val ⊆ A) :
    OrdinaryOffMarks C.ordinary level C.marks L := by
  intro f hf hn
  by_contra h
  exact hn (mem_filter.2 ⟨mem_univ _,hcover f hf,h⟩)

end ArrivalRanks

end TopComb.RandomGraph
