module

public import TopComb.SimpleHomotopyTypes.Cells
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Attaching suspensions

* `TopComb.SimpleHomotopy.susp`: the suspension of a simplicial complex `P`;
* `TopComb.SimpleHomotopy.disjSum`: the disjoint union of two complexes, and
  `TopComb.SimpleHomotopy.IsSimple.exists_disjSum`: a simple class `|K| → |L|` extends to the
  disjoint unions with a further complex;
* `TopComb.SimpleHomotopy.wedge`: the disjoint union of the suspension of `P` and `K`, joined by an
  edge, and `TopComb.SimpleHomotopy.exists_wedge_map`: a simple class `|K| → |R|` extends to these
  complexes;
* `TopComb.SimpleHomotopy.exists_wedge_simple`: if the suspension of `P` is mapped to
  `L = R ∪ v * P`, where `v` is a new vertex, such that the second suspension point is mapped
  to `v`, then `L` arises from `R` in the same way;
* `TopComb.SimpleHomotopy.isSimple_wedge_cone`: attaching a cone over the suspension undoes the
  construction.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

/-! ### Suspensions and disjoint unions -/

section Defs

variable {π ι α β : Type}

/-- The suspension of a simplicial complex. -/
def susp (P : AbstractSimplicialComplex π) : AbstractSimplicialComplex (π ⊕ Bool) where
  faces := {s | s.Nonempty ∧ Aug P.toPreAbstractSimplicialComplex s.toLeft ∧
    ∀ b ∈ s.toRight, ∀ b' ∈ s.toRight, b = b'}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h₁, h₂⟩
    exact ⟨hs, fun t hts ht => ⟨ht, h₁.subset (Finset.toLeft_subset_toLeft hts),
      fun b hb b' hb' => h₂ b (Finset.toRight_subset_toRight hts hb) b'
        (Finset.toRight_subset_toRight hts hb')⟩⟩
  singleton_mem := by
    classical
    rintro (a | b)
    · refine ⟨Finset.singleton_nonempty _, fun _ => ?_, fun b hb => by simp at hb⟩
      have h : ({.inl a} : Finset (π ⊕ Bool)).toLeft = {a} := by ext; simp
      rw [h]
      exact P.singleton_mem a
    · refine ⟨Finset.singleton_nonempty _, ?_, fun b hb b' hb' => ?_⟩
      · have h : ({.inr b} : Finset (π ⊕ Bool)).toLeft = ∅ := by ext; simp
        rw [h]
        exact aug_empty
      · simp only [Finset.mem_toRight, Finset.mem_singleton, Sum.inr.injEq] at hb hb'
        exact hb.trans hb'.symm

/-- The suspension as a precomplex. -/
abbrev susp' (P : AbstractSimplicialComplex π) : PreAbstractSimplicialComplex (π ⊕ Bool) :=
  (susp P).toPreAbstractSimplicialComplex

theorem mem_susp {P : AbstractSimplicialComplex π} {s : Finset (π ⊕ Bool)} : s ∈ susp' P ↔
    s.Nonempty ∧ Aug P.toPreAbstractSimplicialComplex s.toLeft ∧
      ∀ b ∈ s.toRight, ∀ b' ∈ s.toRight, b = b' := Iff.rfl

variable [DecidableEq π] [DecidableEq ι] [DecidableEq α] [DecidableEq β]

/-- The disjoint union of two complexes. -/
def disjSum (J : PreAbstractSimplicialComplex ι) (K : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex (ι ⊕ α) := J.map Sum.inl ⊔ K.map Sum.inr

variable {J : PreAbstractSimplicialComplex ι} {K : PreAbstractSimplicialComplex α}
  {L : PreAbstractSimplicialComplex β}

theorem mapsFaces_inl : MapsFaces Sum.inl J (disjSum J K) :=
  mapsFaces_of_map_le le_sup_left

theorem mapsFaces_inr : MapsFaces Sum.inr K (disjSum J K) :=
  mapsFaces_of_map_le le_sup_right

theorem finite_disjSum (hJ : J.faces.Finite) (hK : K.faces.Finite) :
    (disjSum J K).faces.Finite := (finite_faces_map hJ _).union (finite_faces_map hK _)

omit [DecidableEq α] in
/-- A relabeling, with the image given up to equality. -/
theorem IsSimple.relabel' (hK : K.faces.Finite) (f : α → β)
    (hf : Set.InjOn f {x | ({x} : Finset α) ∈ K}) (hL : K.map f = L) (h : MapsFaces f K L) :
    IsSimple K L (cls (polyMap f h)) := by
  subst hL
  exact .relabel hK f hf

/-- **A simple class extends to the disjoint unions with a further complex.** -/
theorem IsSimple.exists_disjSum (hJ : J.faces.Finite) {φ : Cls (Poly K) (Poly L)}
    (h : IsSimple K L φ) : ∃ φ' : Cls (Poly (disjSum J K)) (Poly (disjSum J L)),
      IsSimple (disjSum J K) (disjSum J L) φ' ∧
      φ' ⊚ cls (polyMap Sum.inl mapsFaces_inl) = cls (polyMap Sum.inl mapsFaces_inl) ∧
      φ' ⊚ cls (polyMap Sum.inr mapsFaces_inr) = cls (polyMap Sum.inr mapsFaces_inr) ⊚ φ := by
  suffices key : ∀ {α β : Type} {K : PreAbstractSimplicialComplex α}
      {L : PreAbstractSimplicialComplex β} {φ : Cls (Poly K) (Poly L)}, IsSimple K L φ →
      ∀ [DecidableEq α] [DecidableEq β],
      ∃ φ' : Cls (Poly (disjSum J K)) (Poly (disjSum J L)),
      IsSimple (disjSum J K) (disjSum J L) φ' ∧
      φ' ⊚ cls (polyMap Sum.inl mapsFaces_inl) = cls (polyMap Sum.inl mapsFaces_inl) ∧
      φ' ⊚ cls (polyMap Sum.inr mapsFaces_inr) = cls (polyMap Sum.inr mapsFaces_inr) ⊚ φ from key h
  clear h φ
  intro α β K L φ h
  induction h with
  | @incl α K L hK hc =>
    intro d₀ d₁
    obtain rfl : d₀ = d₁ := Subsingleton.elim _ _
    have h₁ : CollapsesTo (disjSum J K) (disjSum J L) := by
      have h := collapsesTo_sup (hc.map (Sum.inr : α → ι ⊕ α) Sum.inr_injective) (J.map Sum.inl)
        fun σ hσ hσ' => ?_
      · rwa [sup_comm, sup_comm (L.map _)] at h
      · obtain ⟨a, ha⟩ := nonempty_of_mem (mem_map_inl.1 hσ').1
        exact (Finset.notMem_empty a ((mem_map_inr.1 hσ).2 ▸ ha)).elim
    exact ⟨_, .incl (finite_disjSum hJ hK) h₁, by rw [cls_comp]; rfl,
      by rw [cls_comp, cls_comp]; rfl⟩
  | @relabel α β d K hK f hf =>
    intro d₀ d₁
    obtain rfl : d = d₁ := Subsingleton.elim _ _
    have hm : (disjSum J K).map (Sum.map id f) = disjSum J (K.map f) := by
      rw [disjSum, map_sup', map_map, map_map, disjSum, map_map]
      rfl
    have h₁ : MapsFaces (Sum.map id f) (disjSum J K) (disjSum J (K.map f)) :=
      mapsFaces_of_map_le hm.le
    refine ⟨cls (polyMap _ h₁), .relabel' (finite_disjSum hJ hK) _ ?_ hm h₁, ?_, ?_⟩
    · have hv : ∀ x : α, ({.inr x} : Finset (ι ⊕ α)) ∈ disjSum J K → ({x} : Finset α) ∈ K := by
        rintro x (h | h)
        · have h₂ : x ∈ ({.inr x} : Finset (ι ⊕ α)).toRight := by simp
          exact (Finset.notMem_empty x ((mem_map_inl.1 h).2 ▸ h₂)).elim
        · have h₂ := (mem_map_inr.1 h).1
          have h₃ : ({.inr x} : Finset (ι ⊕ α)).toRight = {x} := by ext; simp
          rwa [h₃] at h₂
      rintro (a | a) ha (b | b) hb hab
      · simpa using hab
      · simp at hab
      · simp at hab
      · exact congrArg _ (hf (hv a ha) (hv b hb) (by simpa using hab))
    · rw [cls_polyMap_comp]
      rfl
    · rw [cls_polyMap_comp, cls_polyMap_comp]
      rfl
  | @comp α γ β K M L φ χ hχ hφ ih₁ ih₂ =>
    intro _ _
    classical
    obtain ⟨χ', h₁, h₂, h₃⟩ := ih₁
    obtain ⟨φ', h₄, h₅, h₆⟩ := ih₂
    exact ⟨χ' ⊚ φ', h₁.comp h₄, by rw [comp_assoc, h₅, h₂],
      by rw [comp_assoc, h₆, comp_comp_eq h₃, comp_assoc]⟩
  | @inv α β K L φ χ hφ h₁ h₂ ih =>
    intro _ _
    obtain ⟨φ', h₃, h₄, h₅⟩ := ih
    obtain ⟨χ', h₆, h₇, -⟩ := h₃.exists_inv
    refine ⟨χ', h₆, ?_, ?_⟩
    · rw [← h₄, comp_comp_eq h₇, one_comp]
    · have h₈ := congrArg (χ' ⊚ · ⊚ χ) h₅
      rw [comp_assoc φ', comp_comp_eq h₇, one_comp, comp_assoc, h₂, comp_one] at h₈
      exact h₈.symm

end Defs

/-! ### Joining the suspension by an edge -/

section Wedge

variable {π α ρ : Type} [DecidableEq π] [DecidableEq α] [DecidableEq ρ]
  (P : AbstractSimplicialComplex π)

/-- The disjoint union of the suspension of `P` and `K`, together with the edge from the first
suspension point to the vertex `y`. -/
def wedge (K : PreAbstractSimplicialComplex α) (y : α) :
    PreAbstractSimplicialComplex ((π ⊕ Bool) ⊕ α) :=
  disjSum (susp' P) K ⊔ simplex {.inl (.inr true), .inr y}

variable {P} {K : PreAbstractSimplicialComplex α} {y : α}

theorem mapsFaces_wedge_inl : MapsFaces Sum.inl (susp' P) (wedge P K y) := fun _ hσ =>
  .inl (mapsFaces_inl _ hσ)

theorem mapsFaces_wedge_inr : MapsFaces Sum.inr K (wedge P K y) := fun _ hσ =>
  .inl (mapsFaces_inr _ hσ)

variable (P K y) in
/-- The class of the inclusion of the suspension. -/
def wedgeInl : Cls (Poly (susp' P)) (Poly (wedge P K y)) :=
  cls (polyMap Sum.inl mapsFaces_wedge_inl)

variable (P K y) in
/-- The class of the inclusion of `K`. -/
def wedgeInr : Cls (Poly K) (Poly (wedge P K y)) := cls (polyMap Sum.inr mapsFaces_wedge_inr)

omit [DecidableEq α] [DecidableEq π] in
theorem finite_susp [Finite π] : (susp' P).faces.Finite := Set.toFinite _

omit [DecidableEq α] [DecidableEq π] in
theorem card_le_of_mem_susp {m : ℕ} (hP : ∀ s ∈ P, s.card ≤ m) {s : Finset (π ⊕ Bool)}
    (hs : s ∈ susp P) : s.card ≤ m + 1 := by
  obtain ⟨-, h₁, h₂⟩ := hs
  have h₃ : s.toRight.card ≤ 1 := Finset.card_le_one.2 h₂
  have h₄ : s.toLeft.card ≤ m := by
    rcases s.toLeft.eq_empty_or_nonempty with h | h
    · rw [h]
      exact Nat.zero_le m
    · exact hP _ (h₁ h)
  have := s.card_toLeft_add_card_toRight
  omega

theorem finite_wedge [Finite π] (hK : K.faces.Finite) : (wedge P K y).faces.Finite :=
  (finite_disjSum finite_susp hK).union (finite_simplex _)

theorem bdry_edge_le (hy : ({y} : Finset α) ∈ K) :
    bdry {.inl (.inr true), .inr y} ≤ disjSum (susp' P) K := fun s hs => by
  obtain ⟨h₁, h₂⟩ := hs
  have h₃ : ∀ x ∈ s, x = .inl (.inr true) ∨ x = .inr y := fun x hx => by
    simpa using h₂.subset hx
  by_cases h₄ : (Sum.inr y : (π ⊕ Bool) ⊕ α) ∈ s
  · have h₅ : s = {.inr y} := by
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨h₄, fun x hx => (h₃ x hx).resolve_left ?_⟩
      rintro rfl
      exact h₂.not_subset (Finset.insert_subset hx (Finset.singleton_subset_iff.2 h₄))
    rw [h₅]
    exact .inr (mem_map_iff.2 ⟨{y}, hy, by simp⟩)
  · have h₅ : s = {.inl (.inr true)} := Finset.eq_singleton_iff_nonempty_unique_mem.2
      ⟨h₁, fun x hx => (h₃ x hx).resolve_right fun h => h₄ (h ▸ hx)⟩
    rw [h₅]
    exact .inl (mem_map_iff.2 ⟨{.inr true}, (susp P).singleton_mem _, by simp⟩)

/-- The retraction to the suspension. -/
theorem exists_wedge_retraction : ∃ ρ : Cls (Poly (wedge P K y)) (Poly (susp' P)),
    ρ ⊚ wedgeInl P K y = one _ := by
  have h : MapsFaces (Sum.elim id fun _ => .inr true) (wedge P K y) (susp' P) := by
    have h₁ : ({.inr true} : Finset (π ⊕ Bool)) ∈ susp' P := (susp P).singleton_mem _
    rintro s ((hs | hs) | hs)
    · obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      rw [Finset.image_image, Sum.elim_comp_inl, Finset.image_id]
      exact ht
    · refine mem_of_subset h₁ ?_ ((nonempty_of_mem hs).image _)
      obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
      rw [Finset.image_image]
      exact Finset.image_subset_iff.2 fun x _ => by simp
    · refine mem_of_subset h₁ (Finset.image_subset_iff.2 fun x hx => ?_) (hs.1.image _)
      have h₂ : x = .inl (.inr true) ∨ x = .inr y := by simpa using hs.2 hx
      rcases h₂ with rfl | rfl <;> simp
  refine ⟨cls (polyMap _ h), ?_⟩
  rw [wedgeInl, cls_polyMap_comp]
  exact congrArg cls (polyMap_eq_polyIncl le_rfl _ fun _ _ => rfl)

/-- **Attaching a cone over the suspension undoes the construction.** -/
theorem isSimple_wedge_cone [Finite π] (hK : K.faces.Finite) (hy : ({y} : Finset α) ∈ K) {β : Type}
    {L : PreAbstractSimplicialComplex β} {i : Cls (Poly (wedge P K y)) (Poly L)}
    (h : Att (susp P) (wedge P K y) (wedgeInl P K y) L i) :
    IsSimple K L (i ⊚ wedgeInr P K y) := by
  let W := wedge P K y
  let l : (π ⊕ Bool) ⊕ α → ((π ⊕ Bool) ⊕ α) ⊕ Unit := Sum.inl
  have hl : Function.Injective l := Sum.inl_injective
  let w : ((π ⊕ Bool) ⊕ α) ⊕ Unit := .inr ()
  let q : ((π ⊕ Bool) ⊕ α) ⊕ Unit := l (.inl (.inr true))
  have hw : ({w} : Finset (((π ⊕ Bool) ⊕ α) ⊕ Unit)) ∉ W.map l := fun h => by
    have h₁ : () ∈ ({w} : Finset (((π ⊕ Bool) ⊕ α) ⊕ Unit)).toRight := by simp [w]
    exact Finset.notMem_empty () ((mem_map_inl.1 h).2 ▸ h₁)
  have hW : W.faces.Finite := finite_wedge hK
  have hJW : (susp' P).map (l ∘ Sum.inl) ≤ W.map l :=
    map_le_of_mapsFaces ((mapsFaces_map l W).comp mapsFaces_wedge_inl)
  have a₁ := att_coneOn (T := susp P) (finite_faces_map hW l) (hl.comp Sum.inl_injective) hJW hw rfl
  let N := W.map l ⊔ coneOn ((susp' P).map (l ∘ Sum.inl)) w
  have hN : N.faces.Finite := finite_sup_coneOn (finite_faces_map hW l) hJW w
  -- the faces of the cone
  have hcone : ∀ s, s ∈ coneOn ((susp' P).map (l ∘ Sum.inl)) w ↔
      s = {w} ∨ s.erase w ∈ (susp' P).map (l ∘ Sum.inl) := fun s => by
    rw [mem_coneOn_iff]
    constructor
    · rintro (h | h | ⟨ρ, h, rfl⟩)
      · rw [Finset.erase_eq_of_notMem (notMem_of_singleton_notMem' hw (hJW h))]
        exact .inr h
      · exact .inl h
      · rw [Finset.erase_insert (notMem_of_singleton_notMem' hw (hJW h))]
        exact .inr h
    · rintro (h | h)
      · exact .inr (.inl h)
      · by_cases hws : w ∈ s
        · exact .inr (.inr ⟨_, h, (Finset.insert_erase hws).symm⟩)
        · rw [Finset.erase_eq_of_notMem hws] at h
          exact .inl h
  have hJN : ∀ s, s ∈ (susp' P).map (l ∘ Sum.inl) → s ∈ N := fun s h => .inl (hJW h)
  -- the first collapse, to the union of `K` and the edge
  let E : PreAbstractSimplicialComplex ((π ⊕ Bool) ⊕ α) :=
    K.map Sum.inr ⊔ simplex {.inl (.inr true), .inr y}
  have hEW : E ≤ W := sup_le_sup_right le_sup_right _
  have hwE : ∀ s ∈ E.map l, w ∉ s := fun s hs =>
    notMem_of_singleton_notMem' hw (map_mono' l hEW hs)
  have hqE : ∀ s ∈ E.map l, s ∈ (susp' P).map (l ∘ Sum.inl) → s ⊆ {q} := by
    rintro _ hs hs' x hx
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    obtain ⟨t', -, ht'⟩ := mem_map_iff.1 hs'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (ht' ▸ hx)
    have ha : Sum.inl a ∈ t := by simpa [l] using hx
    rcases ht with ht | ht
    · exact (Finset.notMem_empty a ((mem_map_inr.1 ht).2 ▸ Finset.mem_toLeft.2 ha)).elim
    · have h₁ : a = .inr true := by simpa using ht.2 ha
      simp [h₁, q]
  have hqJ : ({q} : Finset _) ∈ (susp' P).map (l ∘ Sum.inl) :=
    mem_map_iff.2 ⟨{.inr true}, (susp P).singleton_mem _, by simp [q]⟩
  have hqE' : ({q} : Finset _) ∈ E.map l :=
    mem_map_iff.2 ⟨{.inl (.inr true)}, .inr ⟨Finset.singleton_nonempty _, by simp⟩, by simp [q]⟩
  have hqw : q ≠ w := Sum.inl_ne_inr
  have hNE : ∀ s ∈ N, s ∉ E.map l → s = {w} ∨ s.erase w ∈ (susp' P).map (l ∘ Sum.inl) := by
    rintro s (hs | hs) hsE
    · obtain ⟨t, (ht | ht) | ht, rfl⟩ := mem_map_iff.1 hs
      · obtain ⟨t', ht', rfl⟩ := mem_map_iff.1 ht
        refine (hcone _).1 (mem_coneOn_iff.2 (.inl (mem_map_iff.2 ⟨t', ht', ?_⟩)))
        rw [Finset.image_image]
      · exact (hsE (mem_map_iff.2 ⟨t, .inl ht, rfl⟩)).elim
      · exact (hsE (mem_map_iff.2 ⟨t, .inr ht, rfl⟩)).elim
    · exact (hcone s).1 hs
  have hmemN : ∀ s, s = {w} ∨ s.erase w ∈ (susp' P).map (l ∘ Sum.inl) → s ∈ N := fun s hs =>
    .inr ((hcone s).2 hs)
  have c₁ : CollapsesTo N (E.map l) := by
    let k : Finset (((π ⊕ Bool) ⊕ α) ⊕ Unit) → WithBot (Finset (((π ⊕ Bool) ⊕ α) ⊕ Unit)) :=
      fun s => if s ⊆ {w, q} then ⊥ else ((s.erase w : Finset _) : WithBot (Finset _))
    have k₁ : ∀ {s}, s ⊆ {w, q} → k s = ⊥ := fun h => ite_eq_left h
    have k₂ : ∀ {s}, ¬ s ⊆ {w, q} → k s = ((s.erase w : Finset _) : WithBot (Finset _)) :=
      fun h => ite_eq_right h
    have hk : Monotone k := fun s t hst => by
      by_cases hs : s ⊆ {w, q}
      · rw [k₁ hs]
        exact bot_le
      · rw [k₂ hs, k₂ fun h => hs (hst.trans h)]
        exact WithBot.coe_le_coe.2 (Finset.erase_subset_erase _ hst)
    refine collapsesTo_of_exists_toggle hN ((map_mono' l hEW).trans le_sup_left) k hk
      fun ρ₀ hρ₀ hρ₀E => ?_
    by_cases h₀ : ρ₀ ⊆ {w, q}
    · refine ⟨q, fun ρ hρ hρE hkρ => ?_⟩
      have h₁ : ρ ⊆ {w, q} := by
        by_contra h
        rw [k₂ h, k₁ h₀] at hkρ
        exact WithBot.coe_ne_bot hkρ
      have h₂ : w ∈ ρ := by
        by_contra h
        refine hρE (?_ : ρ ∈ E.map l)
        have h₃ : ρ = {q} := Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨nonempty_of_mem hρ,
          fun x hx => (Finset.mem_insert.1 (h₁ hx)).elim (fun h' => (h (h' ▸ hx)).elim)
            Finset.mem_singleton.1⟩
        exact h₃ ▸ hqE'
      have h₃ : insert q ρ = {w, q} := Finset.Subset.antisymm
        (Finset.insert_subset (by simp) h₁)
        (Finset.insert_subset (Finset.mem_insert_of_mem h₂) (by simp))
      have h₄ : ρ.erase q = {w} := by
        ext x
        rw [Finset.mem_erase, Finset.mem_singleton]
        refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ⟨h ▸ hqw.symm, h ▸ h₂⟩⟩
        exact (Finset.mem_insert.1 (h₁ h')).resolve_right fun h'' =>
          h (Finset.mem_singleton.1 h'')
      rw [h₃, h₄, k₁ h₁, k₁ subset_rfl, k₁ (by simp)]
      refine ⟨hmemN _ (.inr ?_), rfl, hmemN _ (.inl rfl), fun h =>
        hwE _ h (Finset.mem_singleton_self w), rfl⟩
      rwa [Finset.erase_insert (by simp)]
    · refine ⟨w, fun ρ hρ hρE hkρ => ?_⟩
      have h₁ : ¬ ρ ⊆ {w, q} := fun h => by
        rw [k₁ h, k₂ h₀] at hkρ
        exact WithBot.bot_ne_coe hkρ
      have h₂ : ρ.erase w ∈ (susp' P).map (l ∘ Sum.inl) :=
        (hNE ρ hρ hρE).resolve_left fun h => h₁ (by simp [h])
      have h₃ : ¬ insert w ρ ⊆ {w, q} := fun h => h₁ ((Finset.subset_insert _ _).trans h)
      have h₄ : ¬ ρ.erase w ⊆ {w, q} := fun h => h₁ fun x hx => by
        by_cases hxw : x = w
        · simp [hxw]
        · exact h (Finset.mem_erase.2 ⟨hxw, hx⟩)
      rw [k₂ h₁, k₂ h₃, k₂ h₄, Finset.erase_insert_eq_erase, Finset.erase_idem]
      exact ⟨hmemN _ (.inr (by rwa [Finset.erase_insert_eq_erase])), rfl, hJN _ h₂,
        fun h => h₄ ((hqE _ h h₂).trans (by simp)), rfl⟩
  -- the second collapse
  have c₂ : CollapsesTo E (K.map Sum.inr) := by
    refine collapsesTo_of_exists_toggle ((finite_faces_map hK _).union (finite_simplex _))
      le_sup_left (fun _ => ()) monotone_const fun _ _ _ => ⟨.inr y, fun ρ hρ hρK _ => ?_⟩
    have h₁ : ρ ⊆ {.inl (.inr true), .inr y} := (hρ.resolve_left hρK).2
    have h₂ : (.inl (.inr true) : (π ⊕ Bool) ⊕ α) ∈ ρ := by
      by_contra h
      refine hρK (mem_map_iff.2 ⟨{y}, hy, ?_⟩)
      rw [Finset.image_singleton, eq_comm]
      exact Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨nonempty_of_mem hρ, fun x hx =>
        (Finset.mem_insert.1 (h₁ hx)).elim (fun h' => (h (h' ▸ hx)).elim) Finset.mem_singleton.1⟩
    have h₃ : (.inl (.inr true) : (π ⊕ Bool) ⊕ α) ∈ ρ.erase (.inr y) :=
      Finset.mem_erase.2 ⟨Sum.inl_ne_inr, h₂⟩
    refine ⟨.inr ⟨Finset.insert_nonempty _ _, Finset.insert_subset (by simp) h₁⟩, rfl,
      .inr ⟨⟨_, h₃⟩, (Finset.erase_subset _ _).trans h₁⟩, fun h => ?_, rfl⟩
    exact Finset.notMem_empty _ ((mem_map_inr.1 h).2 ▸ Finset.mem_toLeft.2 h₃)
  have c₃ : CollapsesTo N (K.map (l ∘ Sum.inr)) := by
    have h₁ := c₁.trans (c₂.map l hl)
    rwa [map_map] at h₁
  -- comparison
  have r := IsSimple.relabel hW l hl.injOn
  have a₂ := a₁.left (ψ := wedgeInl P K y) r (cls_polyMap_comp _ _)
  refine ((h.simpleUnder_same a₂).comp_right (wedgeInr P K y)).isSimple_iff.2 ?_
  have h₂ := (IsSimple.incl hN c₃).comp
    (IsSimple.relabel hK (l ∘ Sum.inr) (hl.comp Sum.inr_injective).injOn)
  rw [cls_comp, polyIncl_comp_polyMap] at h₂
  rw [comp_assoc, wedgeInr, cls_polyMap_comp, cls_comp, polyIncl_comp_polyMap]
  exact h₂

/-- **The suspension of `P` in `R ∪ v * P`.** Let `f` be an injective map of the vertices of the
suspension of `P` such that the first cone is mapped to `R` and the second suspension point is
mapped to a new vertex `v`. Then `R` with the image of the suspension arises from `R` by joining it
to a copy of the suspension by an edge. -/
theorem exists_wedge_simple [Finite π] {R : PreAbstractSimplicialComplex ρ} (hR : R.faces.Finite)
    {f : π ⊕ Bool → ρ} (hf : Function.Injective f) (hv : ({f (.inr false)} : Finset ρ) ∉ R)
    (hfR : ∀ s ∈ susp' P, .inr false ∉ s → s.image f ∈ R) :
    ∃ φ : Cls (Poly (wedge P R (f (.inr true)))) (Poly (R ⊔ (susp' P).map f)),
      IsSimple (wedge P R (f (.inr true))) (R ⊔ (susp' P).map f) φ ∧
      φ ⊚ wedgeInr P R _ = cls (polyIncl le_sup_left) ∧
      φ ⊚ wedgeInl P R _ = cls (polyMap f (mapsFaces_of_map_le le_sup_right)) := by
  let J := susp' P
  let I := J.map f
  let L := R ⊔ I
  let v' : π ⊕ Bool := .inr false
  let y' : π ⊕ Bool := .inr true
  let W := wedge P R (f y')
  have hJ : J.faces.Finite := finite_susp
  have hI : I.faces.Finite := finite_faces_map hJ f
  have hL : L.faces.Finite := hR.union hI
  have hJI : MapsFaces f J I := mapsFaces_map f J
  have hback : ∀ s : Finset (π ⊕ Bool), s.image f ∈ I → s ∈ J := fun s hs => by
    obtain ⟨t, ht, h⟩ := mem_map_iff.1 hs
    exact Finset.image_injective hf h ▸ ht
  let Z := cyl f J I ⊔ L.map Sum.inr
  have hZ : Z.faces.Finite := (finite_cyl hJ hI).union (finite_faces_map hL _)
  -- the collapse to `L`
  have c₀ : CollapsesTo Z (L.map Sum.inr) := by
    have h := collapsesTo_sup (collapsesTo_cyl_base (f := f) hJ hI) (L.map Sum.inr)
      fun σ hσ hσ' => mem_map_inr.2 ⟨?_, (mem_map_inr.1 hσ').2⟩
    · rwa [sup_eq_right.2 (map_mono' Sum.inr (le_sup_right : I ≤ L))] at h
    · have h₁ := hσ.2.2
      rw [(mem_map_inr.1 hσ').2, Finset.image_empty, Finset.empty_union] at h₁
      exact h₁ (nonempty_of_mem (mem_map_inr.1 hσ').1)
  -- the subcomplex of the faces that do not contain `v` or `v'` in the second place
  let Q : Finset ((π ⊕ Bool) ⊕ ρ) → Prop := fun s =>
    f v' ∈ s.toRight ∨ (v' ∈ s.toLeft ∧ s.toRight.Nonempty)
  have hQ : ∀ {s t}, s ⊆ t → Q s → Q t := fun hst h => h.imp
    (fun h => Finset.toRight_subset_toRight hst h)
    fun h => ⟨Finset.toLeft_subset_toLeft hst h.1, h.2.mono (Finset.toRight_subset_toRight hst)⟩
  let Z' : PreAbstractSimplicialComplex ((π ⊕ Bool) ⊕ ρ) :=
    { faces := {s | s ∈ Z ∧ ¬ Q s}
      isRelLowerSet_faces := fun s hs => ⟨nonempty_of_mem hs.1, fun t hts ht =>
        ⟨mem_of_subset hs.1 hts ht, fun h => hs.2 (hQ hts h)⟩⟩ }
  have hZ'Z : Z' ≤ Z := fun s hs => hs.1
  have hRv : ∀ s ∈ R, f v' ∉ s := fun s hs => notMem_of_singleton_notMem' hv hs
  have hZcyl : ∀ s ∈ Z, Q s → s ∈ cyl f J I := by
    rintro s (hs | hs) hQs
    · exact hs
    · obtain ⟨h₁, h₂⟩ := mem_map_inr.1 hs
      have h₃ : f v' ∈ s.toRight := hQs.resolve_right fun h =>
        Finset.notMem_empty _ (h₂ ▸ h.1)
      have h₄ : s.toRight ∈ I := h₁.resolve_left fun h => hRv _ h h₃
      exact map_inr_le_cyl (mem_map_inr.2 ⟨h₄, h₂⟩)
  -- faces of the cylinder in terms of the suspension
  have hins : ∀ s : Finset ((π ⊕ Bool) ⊕ ρ), s ∈ cyl f J I → ∃ t ∈ J,
      t.image f = s.toLeft.image f ∪ s.toRight ∧ ∀ a, (f a ∈ s.toRight ∨ a = y' ∧
        v' ∉ s.toLeft ∧ f v' ∉ s.toRight) → insert a t ∈ J := fun s hs => by
    have hne : (s.toLeft.image f ∪ s.toRight).Nonempty := by
      obtain ⟨b | b, hb⟩ := hs.1
      · exact ⟨f b, Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_toLeft.2 hb))⟩
      · exact ⟨b, Finset.mem_union_right _ (Finset.mem_toRight.2 hb)⟩
    obtain ⟨t, ht, ht'⟩ := mem_map_iff.1 (hs.2.2 hne)
    refine ⟨t, ht, ht', fun a ha => ?_⟩
    rcases ha with ha | ⟨rfl, h₂, h₃⟩
    · have : a ∈ t := by
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 (ht'.symm ▸ Finset.mem_union_right _ ha)
        exact hf hab ▸ hb
      rwa [Finset.insert_eq_of_mem this]
    · have h₄ : v' ∉ t := fun h => by
        rcases Finset.mem_union.1 (ht' ▸ Finset.mem_image_of_mem f h) with h | h
        · obtain ⟨b, hb, hab⟩ := Finset.mem_image.1 h
          exact h₂ (hf hab ▸ hb)
        · exact h₃ h
      have h₅ : ∀ b ∈ (insert y' t).toRight, b = true := fun b hb => by
        rcases Finset.mem_insert.1 (Finset.mem_toRight.1 hb) with h | h
        · exact Sum.inr_injective h
        · cases b
          · exact (h₄ h).elim
          · rfl
      refine ⟨Finset.insert_nonempty _ _, ?_, fun b hb b' hb' =>
        (h₅ b hb).trans (h₅ b' hb').symm⟩
      rw [show (insert y' t).toLeft = t.toLeft from Finset.toLeft_insert_inr]
      exact ht.2.1
  have hinl : ∀ s : Finset ((π ⊕ Bool) ⊕ ρ), s ∈ cyl f J I → ∀ a, (f a ∈ s.toRight ∨ a = y' ∧
      v' ∉ s.toLeft ∧ f v' ∉ s.toRight) → insert (.inl a) s ∈ cyl f J I := fun s hs a ha => by
    obtain ⟨t, ht, ht', h⟩ := hins s hs
    refine ⟨Finset.insert_nonempty _ _, ?_, fun _ => ?_⟩
    · rw [Finset.toLeft_insert_inl]
      refine Aug.subset (aug_of_mem (h a ha)) (Finset.insert_subset_insert _ fun b hb => ?_)
      obtain ⟨c, hc, hbc⟩ := Finset.mem_image.1 (ht'.symm ▸ Finset.mem_union_left _
        (Finset.mem_image_of_mem f hb))
      exact hf hbc ▸ hc
    · rw [Finset.toLeft_insert_inl, Finset.toRight_insert_inl, Finset.image_insert,
        Finset.insert_union, ← ht', ← Finset.image_insert]
      exact hJI _ (h a ha)
  have hinr : ∀ s : Finset ((π ⊕ Bool) ⊕ ρ), s ∈ cyl f J I → v' ∉ s.toLeft → f v' ∉ s.toRight →
      insert (.inr (f y')) s ∈ cyl f J I := fun s hs h₁ h₂ => by
    obtain ⟨t, ht, ht', h⟩ := hins s hs
    refine ⟨Finset.insert_nonempty _ _, ?_, fun _ => ?_⟩
    · rw [Finset.toLeft_insert_inr]
      exact hs.2.1
    · rw [Finset.toLeft_insert_inr, Finset.toRight_insert_inr, Finset.union_insert, ← ht',
        ← Finset.image_insert]
      exact hJI _ (h y' (.inr ⟨rfl, h₁, h₂⟩))
  have hel : ∀ (s : Finset ((π ⊕ Bool) ⊕ ρ)) a, (s.erase (.inl a)).toLeft = s.toLeft.erase a :=
    fun s a => by ext; simp
  have hel' : ∀ (s : Finset ((π ⊕ Bool) ⊕ ρ)) a, (s.erase (.inl a)).toRight = s.toRight :=
    fun s a => by ext; simp
  have her : ∀ (s : Finset ((π ⊕ Bool) ⊕ ρ)) a, (s.erase (.inr a)).toRight = s.toRight.erase a :=
    fun s a => by ext; simp
  have her' : ∀ (s : Finset ((π ⊕ Bool) ⊕ ρ)) a, (s.erase (.inr a)).toLeft = s.toLeft :=
    fun s a => by ext; simp
  have c₁ : CollapsesTo Z Z' := by
    refine collapsesTo_of_exists_toggle hZ hZ'Z Finset.toRight Finset.toRight_monotone
      fun ρ₀ hρ₀ hρ₀' => ?_
    have hQ₀ : ∀ s ∈ Z, s ∉ Z' → Q s := fun s hs hs' => by
      by_contra h
      exact hs' ⟨hs, h⟩
    obtain ⟨a, ha, ha'⟩ : ∃ a, f a ∈ ρ₀.toRight ∧ (f v' ∈ ρ₀.toRight ∨ a ≠ v') := by
      by_cases h : f v' ∈ ρ₀.toRight
      · exact ⟨v', h, .inl h⟩
      · have h₁ := hQ₀ _ hρ₀ hρ₀'
        obtain ⟨r, hr⟩ := (h₁.resolve_left h).2
        obtain ⟨t, -, ht, -⟩ := hins _ (hZcyl _ hρ₀ h₁)
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (ht.symm ▸ Finset.mem_union_right _ hr)
        exact ⟨a, hr, .inr fun h' => h (h' ▸ hr)⟩
    refine ⟨.inl a, fun s hs hs' hk => ?_⟩
    rw [← hk] at ha ha'
    have h₁ := hQ₀ s hs hs'
    have h₂ : (.inr (f a) : (π ⊕ Bool) ⊕ ρ) ∈ s.erase (.inl a) :=
      Finset.mem_erase.2 ⟨Sum.inr_ne_inl, Finset.mem_toRight.1 ha⟩
    refine ⟨.inl (hinl s (hZcyl s hs h₁) a (.inl ha)), Finset.toRight_insert_inl,
      mem_of_subset hs (Finset.erase_subset _ _) ⟨_, h₂⟩, fun h => h.2 ?_, hel' s a⟩
    change _ ∨ _
    rw [hel', hel]
    rcases ha' with h' | h'
    · exact .inl h'
    · exact h₁.imp id fun h => ⟨Finset.mem_erase.2 ⟨h'.symm, h.1⟩, h.2⟩
  -- the collapse to the complex with the edge
  have hvR : ∀ s ∈ L, f v' ∉ s → s ∈ R := fun s hs h => hs.elim id fun hs => by
    obtain ⟨t, ht, rfl⟩ := mem_map_iff.1 hs
    exact hfR t ht fun h' => h (Finset.mem_image_of_mem f h')
  have hyR : ({f y'} : Finset ρ) ∈ R := by
    have h := hfR {y'} ((susp P).singleton_mem _) (by simp [y'])
    rwa [Finset.image_singleton] at h
  have hyv : y' ≠ v' := by simp [y', v']
  have hWZ : W ≤ Z' := by
    rintro s ((hs | hs) | hs)
    · refine ⟨.inl (map_inl_le_cyl hJI hs), fun h => ?_⟩
      have h₁ := (mem_map_inl.1 hs).2
      rcases h with h | h
      · exact Finset.notMem_empty _ (h₁ ▸ h)
      · exact h.2.ne_empty h₁
    · refine ⟨.inr (map_mono' _ le_sup_left hs), fun h => ?_⟩
      obtain ⟨h₁, h₂⟩ := mem_map_inr.1 hs
      rcases h with h | h
      · exact hRv _ h₁ h
      · exact Finset.notMem_empty _ (h₂ ▸ h.1)
    · have h₁ : s.toLeft ⊆ {y'} := fun a ha => by
        simpa [y'] using hs.2 (Finset.mem_toLeft.1 ha)
      have h₂ : s.toRight ⊆ {f y'} := fun a ha => by
        simpa [y'] using hs.2 (Finset.mem_toRight.1 ha)
      refine ⟨.inl ⟨hs.1, Aug.subset (aug_of_mem ((susp P).singleton_mem y')) h₁,
        Aug.subset (s := {f y'}) (aug_of_mem ?_) (Finset.union_subset ?_ h₂)⟩, fun h => ?_⟩
      · exact mem_map_iff.2 ⟨{y'}, (susp P).singleton_mem y', by simp⟩
      · exact (Finset.image_subset_image h₁).trans (by simp)
      · rcases h with h | h
        · exact hyv (hf (Finset.mem_singleton.1 (h₂ h))).symm
        · exact hyv (Finset.mem_singleton.1 (h₁ h.1)).symm
  have hW₁ : ∀ s : Finset ((π ⊕ Bool) ⊕ ρ), s.toLeft.Nonempty → s.toRight.Nonempty →
      ((s.toLeft.erase y').Nonempty ∨ (s.toRight.erase (f y')).Nonempty) → s ∉ W := by
    rintro s h₁ h₂ h₃ ((hs | hs) | hs)
    · exact h₂.ne_empty (mem_map_inl.1 hs).2
    · exact h₁.ne_empty (mem_map_inr.1 hs).2
    · rcases h₃ with ⟨a, ha⟩ | ⟨a, ha⟩
      · obtain ⟨h, h'⟩ := Finset.mem_erase.1 ha
        exact h (by simpa [y'] using hs.2 (Finset.mem_toLeft.1 h'))
      · obtain ⟨h, h'⟩ := Finset.mem_erase.1 ha
        exact h (by simpa [y'] using hs.2 (Finset.mem_toRight.1 h'))
  have hW₂ : ∀ s ∈ Z', s ∉ W → s ∈ cyl f J I ∧ s.toLeft.Nonempty ∧ s.toRight.Nonempty ∧
      ((s.toLeft.erase y').Nonempty ∨ (s.toRight.erase (f y')).Nonempty) ∧
      v' ∉ s.toLeft ∧ f v' ∉ s.toRight := fun s hs hsW => by
    have h₁ : s.toLeft.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      refine hsW (.inl (.inr (mem_map_inr.2 ⟨hvR _ ?_ fun h' => hs.2 (.inl h'), h⟩)))
      rcases hs.1 with h₁ | h₁
      · obtain ⟨t, ht, ht', -⟩ := hins s h₁
        rw [h, Finset.image_empty, Finset.empty_union] at ht'
        exact .inr (ht' ▸ hJI t ht)
      · exact (mem_map_inr.1 h₁).1
    have h₂ : s ∈ cyl f J I := hs.1.resolve_right fun h => h₁.ne_empty (mem_map_inr.1 h).2
    have h₃ : s.toRight.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hsW (.inl (.inl (mem_map_inl.2 ⟨h₂.2.1 h₁, h⟩)))
    refine ⟨h₂, h₁, h₃, ?_, fun h => hs.2 (.inr ⟨h, h₃⟩), fun h => hs.2 (.inl h)⟩
    by_contra h
    rw [not_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty,
      Finset.erase_eq_empty_iff, Finset.erase_eq_empty_iff] at h
    refine hsW (.inr ⟨nonempty_of_mem hs, ?_⟩)
    rintro (a | a) ha
    · have h₄ := h.1.resolve_left h₁.ne_empty ▸ Finset.mem_toLeft.2 ha
      simp [Finset.mem_singleton.1 h₄, y']
    · have h₄ := h.2.resolve_left h₃.ne_empty ▸ Finset.mem_toRight.2 ha
      simp [Finset.mem_singleton.1 h₄, y']
  have c₂ : CollapsesTo Z' W := by
    refine collapsesTo_of_exists_toggle (hZ.subset hZ'Z) hWZ
      (fun s => (s.toLeft.erase y', s.toRight.erase (f y')))
      (fun s t hst => Prod.mk_le_mk.2
        ⟨Finset.erase_subset_erase _ (Finset.toLeft_subset_toLeft hst),
        Finset.erase_subset_erase _ (Finset.toRight_subset_toRight hst)⟩) fun ρ₀ hρ₀ hρ₀' => ?_
    by_cases h₀ : (ρ₀.toRight.erase (f y')).Nonempty
    · refine ⟨.inr (f y'), fun s hs hsW hk => ?_⟩
      have hk₂ : s.toRight.erase (f y') = ρ₀.toRight.erase (f y') := congrArg Prod.snd hk
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hW₂ s hs hsW
      have h₇ : (s.toRight.erase (f y')).Nonempty := hk₂ ▸ h₀
      have h₈ : (s.erase (.inr (f y'))).Nonempty := by
        obtain ⟨a, ha⟩ := h₇
        rw [← her] at ha
        exact ⟨_, Finset.mem_toRight.1 ha⟩
      refine ⟨⟨.inl (hinr s h₁ h₅ h₆), ?_⟩, ?_, mem_of_subset hs (Finset.erase_subset _ _) h₈,
        hW₁ _ (by rwa [her']) (by rwa [her]) (.inr (by rwa [her, Finset.erase_idem])), ?_⟩
      · change ¬ (_ ∨ _)
        rw [Finset.toRight_insert_inr, Finset.toLeft_insert_inr]
        rintro (h | h)
        · exact (Finset.mem_insert.1 h).elim (fun h => hyv (hf h).symm) h₆
        · exact h₅ h.1
      · rw [Finset.toRight_insert_inr, Finset.toLeft_insert_inr, Finset.erase_insert_eq_erase]
      · rw [her, her', Finset.erase_idem]
    · refine ⟨.inl y', fun s hs hsW hk => ?_⟩
      have hk₂ : s.toRight.erase (f y') = ρ₀.toRight.erase (f y') := congrArg Prod.snd hk
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hW₂ s hs hsW
      have h₇ : (s.toLeft.erase y').Nonempty :=
        h₄.resolve_right fun h => h₀ (hk₂ ▸ h)
      have h₈ : (s.erase (.inl y')).Nonempty := by
        obtain ⟨a, ha⟩ := h₇
        rw [← hel] at ha
        exact ⟨_, Finset.mem_toLeft.1 ha⟩
      refine ⟨⟨.inl (hinl s h₁ y' (.inr ⟨rfl, h₅, h₆⟩)), ?_⟩, ?_,
        mem_of_subset hs (Finset.erase_subset _ _) h₈,
        hW₁ _ (by rwa [hel]) (by rwa [hel']) (.inl (by rwa [hel, Finset.erase_idem])), ?_⟩
      · change ¬ (_ ∨ _)
        rw [Finset.toRight_insert_inl, Finset.toLeft_insert_inl]
        rintro (h | h)
        · exact h₆ h
        · exact (Finset.mem_insert.1 h.1).elim (fun h => hyv h.symm) h₅
      · rw [Finset.toRight_insert_inl, Finset.toLeft_insert_inl, Finset.erase_insert_eq_erase]
      · rw [hel, hel', Finset.erase_idem]
  -- comparison
  have s₁ := IsSimple.incl hZ (c₁.trans c₂)
  have s₂ := (IsSimple.incl hZ c₀).comp (IsSimple.relabel hL (Sum.inr : ρ → (π ⊕ Bool) ⊕ ρ)
    Sum.inr_injective.injOn)
  obtain ⟨χ, hχ, h₁, h₂⟩ := s₂.exists_inv
  refine ⟨χ ⊚ cls (polyIncl (c₁.trans c₂).le), hχ.comp s₁, ?_, ?_⟩
  · have h : cls (polyIncl (c₁.trans c₂).le) ⊚ wedgeInr P R (f y') =
        (cls (polyIncl c₀.le) ⊚ cls (polyMap Sum.inr (mapsFaces_map Sum.inr L))) ⊚
          cls (polyIncl le_sup_left) := by
      rw [wedgeInr, cls_comp, cls_comp, cls_comp]
      rfl
    rw [comp_assoc, h, ← comp_assoc, h₁, one_comp]
  · have h : cls (polyIncl (c₁.trans c₂).le) ⊚ wedgeInl P R (f y') =
        (cls (polyIncl c₀.le) ⊚ cls (polyMap Sum.inr (mapsFaces_map Sum.inr L))) ⊚
          cls (polyMap f (mapsFaces_of_map_le le_sup_right)) := by
      rw [wedgeInl, cls_comp, cls_comp, polyIncl_comp_polyMap, polyIncl_comp_polyMap,
        cls_polyMap_comp]
      refine cls_polyMap_eq hJ _ _ fun σ hσ => .inl ?_
      have hl : (σ.image (Sum.inl : _ → (π ⊕ Bool) ⊕ ρ) ∪ σ.image (Sum.inr ∘ f)).toLeft = σ := by
        ext; simp
      have hr : (σ.image (Sum.inl : _ → (π ⊕ Bool) ⊕ ρ) ∪ σ.image (Sum.inr ∘ f)).toRight =
          σ.image f := by ext; simp
      refine ⟨((nonempty_of_mem hσ).image _).mono Finset.subset_union_left, ?_, ?_⟩
      · rw [hl]
        exact aug_of_mem hσ
      · rw [hl, hr, Finset.union_self]
        exact aug_of_mem (hJI σ hσ)
    rw [comp_assoc, h, ← comp_assoc, h₁, one_comp]

end Wedge

end TopComb.SimpleHomotopy
