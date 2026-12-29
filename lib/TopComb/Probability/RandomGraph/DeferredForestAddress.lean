module

public import TopComb.Probability.RandomGraph.DeferredArrivalBudget
public import TopComb.Probability.RandomGraph.DeferredRegularPoissonTree

/-!
# Addressing the genealogy of ordinary ridge attachments

Every new ordinary ridge has a unique creating facet and a unique
position in that facet. The parent ridge precedes it. A finite forest
with these properties has an injective address: its seed ridge followed
by the sequence of (offspring group, ridge position) choices. The
addresses fit into the regular capped Poisson tree, and an actual
ordinary downward bush forces survival in the corresponding subtree.
-/

@[expose] public section
noncomputable section

open Finset Function
open scoped Classical

namespace TopComb.RandomGraph

section Actual

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {d : ℕ} {root A : Finset V}

namespace ArrivalRanks

variable (C : ArrivalRanks G d root A)

/-- The d new ridges of an ordinary facet are distinct. -/
theorem actualCreated_injective (f : DFace d (allCliqueFaces G)) (hf : C.ordinary f) :
    Function.Injective (C.actualCreated f hf) := by
  intro i j hij
  have he : f.val.erase (C.parentEnum f hf i).val =
      f.val.erase (C.parentEnum f hf j).val := congrArg Subtype.val hij
  apply (C.parentEnum f hf).injective
  apply Subtype.ext
  by_contra! h
  have hj : (C.parentEnum f hf j).val ∈ f.val := by
    rw [C.val_eq_insert_latest f hf]
    exact mem_insert_of_mem (C.parentEnum f hf j).property
  have hm := mem_erase.mpr ⟨h.symm,hj⟩
  rw [he] at hm
  exact (notMem_erase _ _) hm

/-- A created ridge determines its creating ordinary facet, since its
unique latest vertex is that facet's latest vertex. -/
theorem actualCreated_eq_implies_facet_eq (f g : DFace d (allCliqueFaces G))
    (hf : C.ordinary f) (hg : C.ordinary g) (i j : Fin d)
    (he : C.actualCreated f hf i = C.actualCreated g hg j) : f = g := by
  have hfg := C.rank_le_latest g hg _ (C.actualCreated_incident g hg j
    (he ▸ C.latest_mem_actualCreated f hf i))
  have hgf := C.rank_le_latest f hf _ (C.actualCreated_incident f hf i
    (he.symm ▸ C.latest_mem_actualCreated g hg j))
  exact C.latest_eq_of_rank_eq f g hf hg (by omega)

/-- Both the creating facet and the created-ridge position are unique. -/
theorem actualCreated_unique (f g : DFace d (allCliqueFaces G))
    (hf : C.ordinary f) (hg : C.ordinary g) (i j : Fin d)
    (he : C.actualCreated f hf i = C.actualCreated g hg j) : f = g ∧ i = j := by
  obtain rfl : f = g := C.actualCreated_eq_implies_facet_eq f g hf hg i j he
  exact ⟨rfl,C.actualCreated_injective f hf he⟩

end ArrivalRanks
end Actual

/-- A genealogy with unique ridge creators, injective sibling slots, and
a strictly increasing level along every ordinary attachment. -/
structure RidgeGenealogy (F Q : Type*) (d D : ℕ) where
  /-- The ordinary facets. -/
  ordinary : F → Prop
  /-- The ridge from which a facet arises. -/
  parent : F → Q
  /-- The `d` new ridges of a facet. -/
  created : F → Fin d → Q
  /-- The position of a facet among those with the same parent. -/
  slot : F → Fin D
  /-- The level of a ridge. -/
  level : Q → ℕ
  creator_unique : ∀ f g, ordinary f → ordinary g → ∀ i j,
    created f i = created g j → f = g ∧ i = j
  slot_unique : ∀ f g, ordinary f → ordinary g →
    parent f = parent g → slot f = slot g → f = g
  level_step : ∀ f, ordinary f → ∀ i, level (parent f) < level (created f i)

namespace RidgeGenealogy

variable {F Q : Type*} {d D : ℕ} (C : RidgeGenealogy F Q d D)

/-- A seed ridge has no ordinary creator. -/
def Seed (q : Q) : Prop := ¬ ∃ f, ∃ i, C.ordinary f ∧ C.created f i = q

/-- Descriptive path from the unique seed, with the ordered child-address
letters. The well-founded recursion is on the actual strictly increasing
level of each created ridge. -/
def path (q : Q) : Q × List (Fin D × Fin d) :=
  if h : ∃ f, ∃ i, C.ordinary f ∧ C.created f i = q then
    let f := h.choose
    let i := h.choose_spec.choose
    let p := path (C.parent f)
    (p.1,p.2 ++ [(C.slot f,i)])
  else (q,[])
termination_by C.level q
decreasing_by
  have hh := h.choose_spec.choose_spec
  simpa only [hh.2] using C.level_step h.choose hh.1 h.choose_spec.choose

theorem path_of_seed {q : Q} (h : C.Seed q) : C.path q = (q,[]) := by
  rw [path,dite_eq_right h]

/-- Creating a new ridge appends the unique group-position address letter. -/
theorem path_created (f : F) (hf : C.ordinary f) (i : Fin d) :
    C.path (C.created f i) =
      ((C.path (C.parent f)).1,(C.path (C.parent f)).2 ++ [(C.slot f,i)]) := by
  have h : ∃ g, ∃ j, C.ordinary g ∧ C.created g j = C.created f i := ⟨f,i,hf,rfl⟩
  rw [path,dite_eq_left h]
  obtain ⟨h₁,h₂⟩ := C.creator_unique h.choose f h.choose_spec.choose_spec.1 hf _ _
    h.choose_spec.choose_spec.2
  change ((C.path (C.parent h.choose)).1,
    (C.path (C.parent h.choose)).2 ++ [(C.slot h.choose,h.choose_spec.choose)]) = _
  rw [congrArg (fun g => C.path (C.parent g)) h₁,congrArg C.slot h₁,h₂]

/-- Decode one group-position address letter from its parent. If the
letter has no corresponding ordinary facet the arbitrary fallback is
irrelevant for genuine paths. -/
def followOne (q : Q) (a : Fin D × Fin d) : Q :=
  if h : ∃ f, C.ordinary f ∧ C.parent f = q ∧ C.slot f = a.1 then
    C.created h.choose a.2
  else q

theorem followOne_created (f : F) (hf : C.ordinary f) (i : Fin d) :
    C.followOne (C.parent f) (C.slot f,i) = C.created f i := by
  have h : ∃ g, C.ordinary g ∧ C.parent g = C.parent f ∧ C.slot g = C.slot f :=
    ⟨f,hf,rfl,rfl⟩
  rw [followOne,dite_eq_left h]
  rw [C.slot_unique h.choose f h.choose_spec.1 hf h.choose_spec.2.1 h.choose_spec.2.2]

/-- Decode an entire path by applying its letters successively. -/
def follow (q : Q) (l : List (Fin D × Fin d)) : Q := l.foldl C.followOne q

theorem follow_append_single (q : Q) (l : List (Fin D × Fin d)) (a : Fin D × Fin d) :
    C.follow q (l ++ [a]) = C.followOne (C.follow q l) a := by
  simp [follow,List.foldl_append]

/-- Every ridge's genealogy starts at an actual seed, has at most its
level many letters, and decodes back to the original ridge. -/
theorem path_spec (q : Q) :
    C.Seed (C.path q).1 ∧ (C.path q).2.length ≤ C.level q ∧
      C.follow (C.path q).1 (C.path q).2 = q := by
  have aux (n : ℕ) : ∀ q, C.level q = n →
      C.Seed (C.path q).1 ∧ (C.path q).2.length ≤ C.level q ∧
        C.follow (C.path q).1 (C.path q).2 = q := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro q hq
      by_cases h : ∃ f, ∃ i, C.ordinary f ∧ C.created f i = q
      · obtain ⟨f,i,hf,rfl⟩ := h
        have hlt := C.level_step f hf i
        obtain ⟨hs,hl,he⟩ := ih _ (by omega : C.level (C.parent f) < n) (C.parent f) rfl
        rw [C.path_created f hf i]
        refine ⟨hs,?_,?_⟩
        · simp only [List.length_append,List.length_singleton]
          omega
        · change C.follow (C.path (C.parent f)).1
            ((C.path (C.parent f)).2 ++ [(C.slot f,i)]) = C.created f i
          rw [C.follow_append_single,he,C.followOne_created f hf i]
      · rw [C.path_of_seed h]
        exact ⟨h,by simp,rfl⟩
  exact aux _ q rfl

/-- A seed and its child-address letters uniquely identify the ridge. -/
theorem path_injective : Function.Injective C.path := by
  intro q r h
  have hq := (C.path_spec q).2.2
  have hr := (C.path_spec r).2.2
  rw [h] at hq
  exact hq.symm.trans hr

end RidgeGenealogy

/-- Decode an address in a regular tree to its child-address letters. -/
def regularAddressList (D d : ℕ) : (t : ℕ) →
    RegularPoissonAddress D d t → List (Fin D × Fin d)
  | 0,a => PEmpty.elim a
  | _+1,none => []
  | t+1,some (i,j,a) => (i,j) :: regularAddressList D d t a

theorem regularAddressList_length_lt (D d : ℕ) (t : ℕ)
    (a : RegularPoissonAddress D d t) : (regularAddressList D d t a).length < t := by
  induction t with
  | zero => exact PEmpty.elim a
  | succ t ih =>
    change Option (Fin D × (Fin d × RegularPoissonAddress D d t)) at a
    rcases a with _ | ⟨i,j,a⟩
    · simp [regularAddressList]
    · simp only [regularAddressList,List.length_cons]
      have := ih a
      omega

/-- Encode every list of length strictly smaller than the tree depth. -/
def regularAddressOfList (D d : ℕ) : (t : ℕ) → (l : List (Fin D × Fin d)) →
    l.length < t → RegularPoissonAddress D d t
  | 0,_,h => False.elim (by omega)
  | _+1,[],_ => none
  | t+1,(i,j)::l,h => some (i,j,regularAddressOfList D d t l (by simp at h; omega))

theorem regularAddressList_ofList (D d : ℕ) (t : ℕ)
    (l : List (Fin D × Fin d)) (h : l.length < t) :
    regularAddressList D d t (regularAddressOfList D d t l h) = l := by
  induction t generalizing l with
  | zero => omega
  | succ t ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rcases a with ⟨i,j⟩
      simp [regularAddressOfList,regularAddressList,ih]

theorem regularAddressOfList_list (D d : ℕ) (t : ℕ)
    (a : RegularPoissonAddress D d t) :
    regularAddressOfList D d t (regularAddressList D d t a)
      (regularAddressList_length_lt D d t a) = a := by
  induction t with
  | zero => exact PEmpty.elim a
  | succ t ih =>
    change Option (Fin D × (Fin d × RegularPoissonAddress D d t)) at a
    rcases a with _ | ⟨i,j,a⟩
    · rfl
    · simp [regularAddressOfList,regularAddressList,ih] ; rfl

theorem regularAddressList_injective (D d t : ℕ) :
    Function.Injective (regularAddressList D d t) := by
  intro a b h
  have h₁ := regularAddressOfList_list D d t a
  have h₂ := regularAddressOfList_list D d t b
  exact h₁.symm.trans (by simp only [h]; exact h₂)

/-- The regular subtree whose addresses have the given prefix embeds
injectively in a larger complete capped tree. -/
def regularPrefixEmbedding (D d t cap : ℕ) (l : List (Fin D × Fin d))
    (hfit : l.length + t ≤ cap) :
    RegularPoissonAddress D d t ↪ RegularPoissonAddress D d cap where
  toFun a := regularAddressOfList D d cap (l ++ regularAddressList D d t a) (by
    rw [List.length_append]
    have := regularAddressList_length_lt D d t a
    omega)
  inj' := by
    intro a b h
    have h' := congrArg (regularAddressList D d cap) h
    simp only [regularAddressList_ofList] at h'
    exact regularAddressList_injective D d t (List.append_cancel_left h')

namespace RidgeGenealogy

variable {F Q : Type*} {d D : ℕ} (C : RidgeGenealogy F Q d D)

/-- The actual seed of a ridge, packaged with its seed proof. -/
def seedOf (q : Q) : {s : Q // C.Seed s} :=
  ⟨(C.path q).1,(C.path_spec q).1⟩

/-- The actual sequence of child letters from the ridge's seed. -/
def letters (q : Q) : List (Fin D × Fin d) := (C.path q).2

theorem seedOf_created (f : F) (hf : C.ordinary f) (i : Fin d) :
    C.seedOf (C.created f i) = C.seedOf (C.parent f) := by
  apply Subtype.ext
  change (C.path (C.created f i)).1 = (C.path (C.parent f)).1
  rw [C.path_created f hf i]

theorem letters_created (f : F) (hf : C.ordinary f) (i : Fin d) :
    C.letters (C.created f i) = C.letters (C.parent f) ++ [(C.slot f,i)] :=
  congrArg Prod.snd (C.path_created f hf i)

/-- Every reached ridge has a unique capped-tree address if the level
is bounded, and seeds are injectively labelled by an ambient label set. -/
def address {S : Type*} (label : {s : Q // C.Seed s} ↪ S) (cap : ℕ)
    (hlevel : ∀ q, C.level q < cap) : Q ↪ S × RegularPoissonAddress D d cap where
  toFun q := (label (C.seedOf q),regularAddressOfList D d cap (C.letters q) (by
    exact lt_of_le_of_lt (C.path_spec q).2.1 (hlevel q)))
  inj' := by
    intro q r h
    have hseed := congrArg Prod.fst h
    have hlet := congrArg (fun a => regularAddressList D d cap a.2) h
    simp only [regularAddressList_ofList] at hlet
    apply C.path_injective
    exact Prod.ext (congrArg Subtype.val (label.injective hseed)) hlet

/-- Embedding a regular subtree below a given actual ridge, into the
finite array of all possible labelled addresses. -/
def subtreeEmbedding {S : Type*} (label : {s : Q // C.Seed s} ↪ S)
    (q : Q) (t cap : ℕ) (hfit : (C.letters q).length+t ≤ cap) :
    RegularPoissonAddress D d t ↪ S × RegularPoissonAddress D d cap where
  toFun a := (label (C.seedOf q),regularPrefixEmbedding D d t cap (C.letters q) hfit a)
  inj' := fun _ _ h => (regularPrefixEmbedding D d t cap (C.letters q) hfit).injective
    (congrArg Prod.snd h)

/-- An actual bush in the genealogy forces survival in the corresponding
regular deterministic subtree, whenever each actual ordinary child group
is dominated by the stored Poisson count at its parent's address. -/
theorem regular_survival_of_bush {S : Type*} (label : {s : Q // C.Seed s} ↪ S)
    (cap : ℕ) (w : S × RegularPoissonAddress D d cap → ℕ)
    (hdom : ∀ f, C.ordinary f → ∀ h : (C.letters (C.parent f)).length < cap,
      (C.slot f).val < w (label (C.seedOf (C.parent f)),
        regularAddressOfList D d cap (C.letters (C.parent f)) h))
    {t : ℕ} {q : Q} (hfit : (C.letters q).length+t ≤ cap)
    (hbush : DownwardBush C.ordinary C.parent C.created t q) :
    regularPoissonSurvives D d t (fun a => w (C.subtreeEmbedding label q t cap hfit a)) := by
  induction t generalizing q with
  | zero => exact True.intro
  | succ t ih =>
    obtain ⟨f,hf,rfl,hchildren⟩ := hbush
    refine ⟨C.slot f,?_,fun j => ?_⟩
    · have hh : (C.letters (C.parent f)).length < cap := by omega
      simpa [subtreeEmbedding,regularPrefixEmbedding,regularAddressList] using hdom f hf hh
    · have hfit' : (C.letters (C.created f j)).length+t ≤ cap := by
        rw [C.letters_created f hf j,List.length_append,List.length_singleton]
        omega
      have hs := ih hfit' (hchildren j)
      have he : (fun a : RegularPoissonAddress D d t =>
        w (C.subtreeEmbedding label (C.created f j) t cap hfit' a)) =
          (fun a : RegularPoissonAddress D d t =>
            w (C.subtreeEmbedding label (C.parent f) (t+1) cap hfit (some (C.slot f,j,a)))) := by
        funext a
        apply congrArg w
        apply Prod.ext
        · exact congrArg label (C.seedOf_created f hf j)
        · change regularAddressOfList D d cap
            (C.letters (C.created f j) ++ regularAddressList D d t a) _ =
            regularAddressOfList D d cap (C.letters (C.parent f) ++
              regularAddressList D d (t+1) (some (C.slot f,j,a))) _
          apply regularAddressList_injective D d cap
          simp only [regularAddressList_ofList,C.letters_created f hf j,regularAddressList,
            List.append_assoc,List.singleton_append]
      rwa [he] at hs

end RidgeGenealogy

end TopComb.RandomGraph
