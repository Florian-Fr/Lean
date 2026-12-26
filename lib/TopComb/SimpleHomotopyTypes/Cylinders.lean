module

public import TopComb.SimpleHomotopyTypes.SimpleMaps
public import PaperLib.AlgebraicTopology.SimplicialComplex.SubdivisionCollapse
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Map

/-!
# Collapses of mapping cylinders

* `TopComb.SimpleHomotopy.collapsesTo_of_toggle`: a finite complex collapses to a subcomplex if the
  other faces are matched by adding and removing a vertex which is constant on the classes of a
  monotone map to a partially ordered set;
* `TopComb.SimpleHomotopy.collapsesTo_sup`: collapses in a union of two subcomplexes;
* `TopComb.SimpleHomotopy.cyl`: the simplicial mapping cylinder of a simplicial map `f : S → K`. Its
  faces are the pairs of faces `s` of `S` and `r` of `K` (one of them may be empty) such that
  `f(s) ∪ r` is a face of `K`;
* `TopComb.SimpleHomotopy.collapsesTo_cyl`: the mapping cylinder of `f` collapses to that of the
  restriction of `f` to a subcomplex.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve

namespace TopComb.SimpleHomotopy

/-! ### Collapses from matchings by vertices -/

section Toggle

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}

omit [DecidableEq ι] in
theorem mem_of_subset {σ τ : Finset ι} (hσ : σ ∈ K) (h : τ ⊆ σ) (hτ : τ.Nonempty) : τ ∈ K :=
  (K.isRelLowerSet_faces hσ).2 h hτ

omit [DecidableEq ι] in
theorem nonempty_of_mem {σ : Finset ι} (hσ : σ ∈ K) : σ.Nonempty := (K.isRelLowerSet_faces hσ).1

/-- **Collapses from matchings by vertices.** Let `k` be a monotone map from finite sets to a
partially ordered set, and let `x` assign a vertex to each value of `k`. If the faces of the finite
complex `K` outside `L` stay faces outside `L` with the same value of `k` when the vertex `x (k ρ)`
is added to `ρ` or removed from `ρ`, then `K` collapses to `L`. -/
theorem collapsesTo_of_toggle {P : Type*} [PartialOrder P] (hK : K.faces.Finite) (hL : L ≤ K)
    (k : Finset ι → P) (hk : Monotone k) (x : P → ι)
    (h : ∀ ρ ∈ K, ρ ∉ L → insert (x (k ρ)) ρ ∈ K ∧ k (insert (x (k ρ)) ρ) = k ρ ∧
      ρ.erase (x (k ρ)) ∈ K ∧ ρ.erase (x (k ρ)) ∉ L ∧ k (ρ.erase (x (k ρ))) = k ρ) :
    CollapsesTo K L := by
  induction hN : (K.faces \ L.faces).ncard using Nat.strong_induction_on generalizing K with
  | _ N ih =>
  subst hN
  have hfin : (K.faces \ L.faces).Finite := hK.subset Set.sdiff_subset
  by_cases hne : (K.faces \ L.faces).Nonempty
  swap
  · have : K ≤ L := fun σ hσ => by
      by_contra h
      exact hne ⟨σ, hσ, h⟩
    rw [le_antisymm this hL]
  -- a face with maximal value of `k`
  obtain ⟨ρ₀, hρ₀, hmax₀⟩ := hfin.exists_maximalFor k _ hne
  -- a largest face without the vertex among those with the same value
  let C := {σ | σ ∈ K.faces \ L.faces ∧ k σ = k ρ₀ ∧ x (k ρ₀) ∉ σ}
  have hC : C.Nonempty := by
    obtain ⟨-, -, h₃, h₄, h₅⟩ := h ρ₀ hρ₀.1 hρ₀.2
    exact ⟨_, ⟨h₃, h₄⟩, h₅, Finset.notMem_erase _ _⟩
  obtain ⟨σ, ⟨hσ, hkσ, hxσ⟩, hmax⟩ :=
    (hfin.subset fun σ (hσ : σ ∈ C) => hσ.1).exists_maximalFor Finset.card C hC
  set v := x (k ρ₀) with hv
  have hσ' := h σ hσ.1 hσ.2
  rw [hkσ, ← hv] at hσ'
  have key : ∀ τ ∈ K, σ ⊆ τ → τ = σ ∨ τ = insert v σ := by
    intro τ hτ hστ
    have hτL : τ ∉ L := fun h' => hσ.2 (mem_of_subset h' hστ (nonempty_of_mem hσ.1))
    have hkτ : k τ = k ρ₀ :=
      le_antisymm (hmax₀ ⟨hτ, hτL⟩ (hkσ ▸ hk hστ)) (hkσ ▸ hk hστ)
    have hτ' := h τ hτ hτL
    rw [hkτ, ← hv] at hτ'
    have hsub : σ ⊆ τ.erase v := fun y hy =>
      Finset.mem_erase.2 ⟨fun h => hxσ (h ▸ hy), hστ hy⟩
    have heq : τ.erase v = σ := (Finset.eq_of_subset_of_card_le hsub
      (hmax ⟨⟨hτ'.2.2.1, hτ'.2.2.2.1⟩, hτ'.2.2.2.2, Finset.notMem_erase _ _⟩
        (Finset.card_le_card hsub))).symm
    by_cases hvτ : v ∈ τ
    · exact .inr (by rw [← heq, Finset.insert_erase hvτ])
    · exact .inl (by rw [← heq, Finset.erase_eq_of_notMem hvτ])
  have hfree : IsFreePair K σ (insert v σ) :=
    ⟨hσ.1, hσ'.1, Finset.ssubset_insert hxσ, fun τ hτ h => key τ hτ h⟩
  have hmem : ∀ {τ}, τ ∈ deletion K σ ↔ τ ∈ K ∧ τ ≠ σ ∧ τ ≠ insert v σ := fun {τ} => by
    rw [mem_deletion]
    exact ⟨fun h => ⟨h.1, fun h' => h.2 h'.symm.subset, fun h' =>
      h.2 (h' ▸ Finset.subset_insert _ _)⟩,
      fun h => ⟨h.1, fun h' => (key τ h.1 h').elim h.2.1 h.2.2⟩⟩
  have hinsL : insert v σ ∉ L := fun h' =>
    hσ.2 (mem_of_subset h' (Finset.subset_insert _ _) (nonempty_of_mem hσ.1))
  refine CollapsesTo.head (.of_isFreePair hfree rfl) (ih _ ?_ (hK.subset deletion_le)
    (fun τ hτ => hmem.2 ⟨hL hτ, ?_, ?_⟩) ?_ rfl)
  · refine Set.ncard_lt_ncard ?_ hfin
    refine ⟨fun τ hτ => ⟨(hmem.1 hτ.1).1, hτ.2⟩, fun h' => ?_⟩
    exact (hmem.1 (h' hσ).1).2.1 rfl
  · rintro rfl
    exact hσ.2 hτ
  · rintro rfl
    exact hinsL hτ
  · intro ρ hρ hρL
    obtain ⟨hρK, hρ₁, hρ₂⟩ := hmem.1 hρ
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h ρ hρK hρL
    have hsame : k ρ = k ρ₀ → ρ.erase v ≠ σ := fun hρ₀ h' => by
      by_cases hvρ : v ∈ ρ
      · exact hρ₂ (by rw [← h', Finset.insert_erase hvρ])
      · exact hρ₁ (by rw [← h', Finset.erase_eq_of_notMem hvρ])
    refine ⟨hmem.2 ⟨h₁, fun h' => ?_, fun h' => ?_⟩, h₂, hmem.2 ⟨h₃, fun h' => ?_, fun h' => ?_⟩,
      h₄, h₅⟩
    · have hρ₀ : k ρ = k ρ₀ := by rw [← h₂, h', hkσ]
      rw [hρ₀] at h'
      exact hxσ (h' ▸ Finset.mem_insert_self _ _)
    · have hρ₀ : k ρ = k ρ₀ := by rw [← h₂, h', hσ'.2.1]
      rw [hρ₀] at h'
      refine hsame hρ₀ ?_
      rw [← Finset.erase_insert hxσ, ← h']
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert]
      tauto
    · have hρ₀ : k ρ = k ρ₀ := by rw [← h₅, h', hkσ]
      rw [hρ₀] at h'
      exact hsame hρ₀ h'
    · have hρ₀ : k ρ = k ρ₀ := by rw [← h₅, h', hσ'.2.1]
      rw [hρ₀] at h'
      exact Finset.notMem_erase v ρ (h' ▸ Finset.mem_insert_self _ _)

/-- The form of `collapsesTo_of_toggle` in which the vertex is only given for the values of `k` on
the faces of `K` outside `L`. -/
theorem collapsesTo_of_exists_toggle {P : Type*} [PartialOrder P] (hK : K.faces.Finite) (hL : L ≤ K)
    (k : Finset ι → P) (hk : Monotone k)
    (h : ∀ ρ₀ ∈ K, ρ₀ ∉ L → ∃ x, ∀ ρ ∈ K, ρ ∉ L → k ρ = k ρ₀ →
      insert x ρ ∈ K ∧ k (insert x ρ) = k ρ ∧ ρ.erase x ∈ K ∧ ρ.erase x ∉ L ∧
        k (ρ.erase x) = k ρ) :
    CollapsesTo K L := by
  classical
  by_cases hne : ∃ ρ₀, ρ₀ ∈ K ∧ ρ₀ ∉ L
  swap
  · have : K ≤ L := fun σ hσ => by
      by_contra h
      exact hne ⟨σ, hσ, h⟩
    rw [le_antisymm this hL]
  obtain ⟨ρ₁, hρ₁, -⟩ := hne
  obtain ⟨z, -⟩ := nonempty_of_mem hρ₁
  let x : P → ι := fun p => if hp : ∃ ρ₀, ρ₀ ∈ K ∧ ρ₀ ∉ L ∧ k ρ₀ = p then
    (h hp.choose hp.choose_spec.1 hp.choose_spec.2.1).choose else z
  refine collapsesTo_of_toggle hK hL k hk x fun ρ hρ hρL => ?_
  have hp : ∃ ρ₀, ρ₀ ∈ K ∧ ρ₀ ∉ L ∧ k ρ₀ = k ρ := ⟨ρ, hρ, hρL, rfl⟩
  have hx : x (k ρ) = (h hp.choose hp.choose_spec.1 hp.choose_spec.2.1).choose := dite_eq_left hp
  rw [hx]
  exact (h hp.choose hp.choose_spec.1 hp.choose_spec.2.1).choose_spec ρ hρ hρL
    hp.choose_spec.2.2.symm

omit [DecidableEq ι] in
/-- **Collapses in a union.** If `K` collapses to `L` and the faces of `K` in `N` lie in `L`, then
`K ⊔ N` collapses to `L ⊔ N`. -/
theorem collapsesTo_sup (h : CollapsesTo K L) (N : PreAbstractSimplicialComplex ι)
    (hN : ∀ σ ∈ K, σ ∈ N → σ ∈ L) : CollapsesTo (K ⊔ N) (L ⊔ N) := by
  induction h using CollapsesTo.trans_induction_on with
  | refl => exact .refl _
  | trans hKL hLP h₁ h₂ =>
    exact (h₁ fun σ hσ hσN => hLP.le (hN σ hσ hσN)).trans
      (h₂ fun σ hσ hσN => hN σ (hKL.le hσ) hσN)
  | @single A B hAB =>
    obtain ⟨σ, τ, hfree, -, hmem⟩ := hAB.exists_pair
    have hσN : σ ∉ N := fun h => ((hmem σ).1 (hN σ hfree.lower_mem h)).2.1 rfl
    have hnot : ∀ {ω}, ω ∈ N → ¬ σ ⊆ ω := fun hω h =>
      hσN (mem_of_subset hω h (nonempty_of_mem hfree.lower_mem))
    refine .single (.of_isFreePair (σ := σ) (τ := τ) ⟨.inl hfree.lower_mem, .inl hfree.upper_mem,
      hfree.lower_ssubset_upper, fun ω hω hσω => ?_⟩ (SetLike.ext fun ω => ?_))
    · exact hω.elim (fun h => hfree.eq_lower_or_eq_upper h hσω) fun h => (hnot h hσω).elim
    · rw [mem_deletion]
      refine ⟨fun h => h.elim (fun h => ?_) fun h => ⟨.inr h, hnot h⟩, fun h => ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := (hmem ω).1 h
        exact ⟨.inl h₁, fun h' => (hfree.eq_lower_or_eq_upper h₁ h').elim h₂ h₃⟩
      · refine h.1.elim (fun h' => .inl ((hmem ω).2 ⟨h', fun h₁ => h.2 h₁.symm.subset, ?_⟩)) .inr
        exact fun h₁ => h.2 (h₁ ▸ hfree.lower_ssubset_upper.subset)

end Toggle

/-! ### Mapping cylinders -/

/-- A finite set is empty or a face. -/
def Aug {ι : Type*} (K : PreAbstractSimplicialComplex ι) (s : Finset ι) : Prop :=
  s.Nonempty → s ∈ K

theorem Aug.subset {ι : Type*} {K : PreAbstractSimplicialComplex ι} {s t : Finset ι} (h : Aug K s)
    (hts : t ⊆ s) : Aug K t := fun ht => mem_of_subset (h (ht.mono hts)) hts ht

theorem Aug.mono {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {s : Finset ι} (h : Aug K s)
    (hKL : K ≤ L) : Aug L s := fun hs => hKL (h hs)

@[simp]
theorem aug_empty {ι : Type*} {K : PreAbstractSimplicialComplex ι} : Aug K ∅ := fun h =>
  (Finset.not_nonempty_empty h).elim

theorem aug_of_mem {ι : Type*} {K : PreAbstractSimplicialComplex ι} {s : Finset ι} (h : s ∈ K) :
    Aug K s := fun _ => h

section Cyl

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- **The mapping cylinder** of a simplicial map `f : S → K`: the faces are the disjoint unions of a
face `s` of `S` and a face `r` of `K`, one of which may be empty, such that `f(s) ∪ r` is a face
of `K`. -/
def cyl (f : α → β) (S : PreAbstractSimplicialComplex α) (K : PreAbstractSimplicialComplex β) :
    PreAbstractSimplicialComplex (α ⊕ β) where
  faces := {s | s.Nonempty ∧ Aug S s.toLeft ∧ Aug K (s.toLeft.image f ∪ s.toRight)}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h₁, h₂⟩
    refine ⟨hs, fun t hts ht => ⟨ht, h₁.subset (Finset.toLeft_subset_toLeft hts), h₂.subset ?_⟩⟩
    exact Finset.union_subset_union (Finset.image_subset_image (Finset.toLeft_subset_toLeft hts))
      (Finset.toRight_subset_toRight hts)

variable {f : α → β} {S S' : PreAbstractSimplicialComplex α}
  {K K' : PreAbstractSimplicialComplex β}

omit [DecidableEq α] in
theorem mem_cyl {s : Finset (α ⊕ β)} :
    s ∈ cyl f S K ↔ s.Nonempty ∧ Aug S s.toLeft ∧ Aug K (s.toLeft.image f ∪ s.toRight) := Iff.rfl

theorem mem_map_inl {s : Finset (α ⊕ β)} :
    s ∈ S.map Sum.inl ↔ s.toLeft ∈ S ∧ s.toRight = ∅ := by
  rw [mem_map_iff]
  refine ⟨?_, fun h => ⟨s.toLeft, h.1, ?_⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    have h₁ : (σ.image (Sum.inl : α → α ⊕ β)).toLeft = σ := by ext; simp
    have h₂ : (σ.image (Sum.inl : α → α ⊕ β)).toRight = ∅ := by ext; simp
    exact ⟨h₁.symm ▸ hσ, h₂⟩
  · ext (a | b)
    · simp
    · simpa using fun hb => Finset.notMem_empty b (h.2 ▸ Finset.mem_toRight.2 hb)

theorem mem_map_inr {s : Finset (α ⊕ β)} :
    s ∈ K.map Sum.inr ↔ s.toRight ∈ K ∧ s.toLeft = ∅ := by
  rw [mem_map_iff]
  refine ⟨?_, fun h => ⟨s.toRight, h.1, ?_⟩⟩
  · rintro ⟨σ, hσ, rfl⟩
    have h₁ : (σ.image (Sum.inr : β → α ⊕ β)).toRight = σ := by ext; simp
    have h₂ : (σ.image (Sum.inr : β → α ⊕ β)).toLeft = ∅ := by ext; simp
    exact ⟨h₁.symm ▸ hσ, h₂⟩
  · ext (a | b)
    · simpa using fun hb => Finset.notMem_empty a (h.2 ▸ Finset.mem_toLeft.2 hb)
    · simp

theorem map_inl_le_cyl (hf : MapsFaces f S K) : S.map Sum.inl ≤ cyl f S K := fun s hs => by
  have h := nonempty_of_mem hs
  replace hs := mem_map_inl.1 hs
  exact ⟨h, aug_of_mem hs.1, by rw [hs.2, Finset.union_empty]; exact aug_of_mem (hf _ hs.1)⟩

theorem map_inr_le_cyl : K.map Sum.inr ≤ cyl f S K := fun s hs => by
  have h := nonempty_of_mem hs
  replace hs := mem_map_inr.1 hs
  refine ⟨h, by rw [hs.2]; exact aug_empty, ?_⟩
  rw [hs.2, Finset.image_empty, Finset.empty_union]
  exact aug_of_mem hs.1

omit [DecidableEq α] in
theorem cyl_mono (hS : S' ≤ S) (hK : K' ≤ K) : cyl f S' K' ≤ cyl f S K :=
  fun _ hs => ⟨hs.1, hs.2.1.mono hS, hs.2.2.mono hK⟩

omit [DecidableEq α] in
theorem finite_cyl (hS : S.faces.Finite) (hK : K.faces.Finite) : (cyl f S K).faces.Finite := by
  refine (((hS.insert ∅).prod (hK.insert ∅)).image fun p => p.1.disjSum p.2).subset ?_
  rintro s ⟨-, h₁, h₂⟩
  refine ⟨(s.toLeft, s.toRight), ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩
  · rcases s.toLeft.eq_empty_or_nonempty with h | h
    · exact .inl h
    · exact .inr (h₁ h)
  · rcases s.toRight.eq_empty_or_nonempty with h | h
    · exact .inl h
    · exact .inr (h₂.subset Finset.subset_union_right h)

/-- **The mapping cylinder collapses to the mapping cylinder of a restriction.** -/
theorem collapsesTo_cyl (hS : S.faces.Finite) (hK : K.faces.Finite) (hS' : S' ≤ S) :
    CollapsesTo (cyl f S K) (cyl f S' K) := by
  refine collapsesTo_of_exists_toggle (finite_cyl hS hK) (cyl_mono hS' le_rfl) Finset.toLeft
    Finset.toLeft_monotone fun ρ₀ hρ₀ hρ₀L => ?_
  have hne : ∀ ρ ∈ cyl f S K, ρ ∉ cyl f S' K → ¬ Aug S' ρ.toLeft := fun ρ hρ hρL h =>
    hρL ⟨hρ.1, h, hρ.2.2⟩
  obtain ⟨a, ha⟩ : ρ₀.toLeft.Nonempty := by
    by_contra h
    exact hne ρ₀ hρ₀ hρ₀L (by rw [Finset.not_nonempty_iff_eq_empty.1 h]; exact aug_empty)
  refine ⟨.inr (f a), fun ρ hρ hρL hk => ?_⟩
  rw [← hk] at ha
  have h₁ : (insert (Sum.inr (f a)) ρ).toLeft = ρ.toLeft := Finset.toLeft_insert_inr
  have h₂ : (ρ.erase (Sum.inr (f a))).toLeft = ρ.toLeft := by ext; simp
  have h₃ : ρ.toLeft.image f ∪ (insert (Sum.inr (f a)) ρ).toRight =
      ρ.toLeft.image f ∪ ρ.toRight := by
    rw [Finset.toRight_insert_inr, Finset.union_insert]
    exact Finset.insert_eq_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem f ha))
  have h₄ : (ρ.erase (Sum.inr (f a))).Nonempty :=
    ⟨.inl a, Finset.mem_erase.2 ⟨by simp, Finset.mem_toLeft.1 ha⟩⟩
  refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, h₁, mem_of_subset hρ (Finset.erase_subset _ _) h₄,
    fun h => hne ρ hρ hρL (h₂ ▸ h.2.1), h₂⟩
  · rw [h₁]
    exact hρ.2.1
  · rw [h₁, h₃]
    exact hρ.2.2

theorem cyl_bot : cyl f ⊥ K = K.map Sum.inr := SetLike.ext fun s => by
  rw [mem_cyl, mem_map_inr]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have h : s.toLeft = ∅ := Finset.not_nonempty_iff_eq_empty.1 fun h => (h₂ h).elim
    rw [h, Finset.image_empty, Finset.empty_union] at h₃
    refine ⟨h₃ ?_, h⟩
    obtain ⟨a | b, hx⟩ := h₁
    · exact (Finset.notMem_empty a (h ▸ Finset.mem_toLeft.2 hx)).elim
    · exact ⟨b, Finset.mem_toRight.2 hx⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₂, Finset.image_empty, Finset.empty_union]
    obtain ⟨b, hb⟩ := nonempty_of_mem h₁
    exact ⟨⟨_, Finset.mem_toRight.1 hb⟩, aug_empty, aug_of_mem h₁⟩

/-- The mapping cylinder collapses to its base. -/
theorem collapsesTo_cyl_base (hS : S.faces.Finite) (hK : K.faces.Finite) :
    CollapsesTo (cyl f S K) (K.map Sum.inr) := by
  rw [← cyl_bot (f := f)]
  exact collapsesTo_cyl hS hK bot_le

/-- The mapping cylinder of a map into a subcomplex. -/
theorem collapsesTo_cyl_sup (hS : S.faces.Finite) (hK : K.faces.Finite) (hK' : K' ≤ K) :
    CollapsesTo (cyl f S K) (cyl f S K' ⊔ K.map Sum.inr) := by
  refine collapsesTo_of_exists_toggle (finite_cyl hS hK) (sup_le (cyl_mono le_rfl hK')
    map_inr_le_cyl) Finset.toLeft Finset.toLeft_monotone fun ρ₀ hρ₀ hρ₀L => ?_
  have hL : ∀ ρ ∈ cyl f S K, ρ ∉ cyl f S K' ⊔ K.map Sum.inr ↔
      ρ.toLeft.Nonempty ∧ ¬ Aug K' (ρ.toLeft.image f ∪ ρ.toRight) := fun ρ hρ => by
    refine ⟨fun h => ⟨?_, fun h' => h (.inl ⟨hρ.1, hρ.2.1, h'⟩)⟩, ?_⟩
    · by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine h (.inr ?_)
      have h' : ρ ∈ cyl f ⊥ K := ⟨hρ.1, by rw [hne]; exact aug_empty, hρ.2.2⟩
      rwa [cyl_bot] at h'
    · rintro ⟨h₁, h₂⟩ (h | h)
      · exact h₂ h.2.2
      · exact h₁.ne_empty (mem_map_inr.1 h).2
  obtain ⟨a, ha⟩ := ((hL ρ₀ hρ₀).1 hρ₀L).1
  refine ⟨.inr (f a), fun ρ hρ hρL hk => ?_⟩
  rw [← hk] at ha
  have h₁ : (insert (Sum.inr (f a)) ρ).toLeft = ρ.toLeft := Finset.toLeft_insert_inr
  have h₂ : (ρ.erase (Sum.inr (f a))).toLeft = ρ.toLeft := by ext; simp
  have hfa : f a ∈ ρ.toLeft.image f := Finset.mem_image_of_mem f ha
  have h₃ : ρ.toLeft.image f ∪ (insert (Sum.inr (f a)) ρ).toRight =
      ρ.toLeft.image f ∪ ρ.toRight := by
    rw [Finset.toRight_insert_inr, Finset.union_insert]
    exact Finset.insert_eq_of_mem (Finset.mem_union_left _ hfa)
  have h₅ : ρ.toLeft.image f ∪ (ρ.erase (Sum.inr (f a))).toRight =
      ρ.toLeft.image f ∪ ρ.toRight := by
    ext y
    by_cases hy : y = f a
    · simp only [Finset.mem_union, hy, hfa, true_or]
    · simp [hy]
  have h₄ : (ρ.erase (Sum.inr (f a))).Nonempty :=
    ⟨.inl a, Finset.mem_erase.2 ⟨by simp, Finset.mem_toLeft.1 ha⟩⟩
  have h₆ : ρ.erase (Sum.inr (f a)) ∈ cyl f S K := mem_of_subset hρ (Finset.erase_subset _ _) h₄
  refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_⟩, h₁, h₆, (hL _ h₆).2 ?_, h₂⟩
  · rw [h₁]
    exact hρ.2.1
  · rw [h₁, h₃]
    exact hρ.2.2
  · rw [h₂, h₅]
    exact (hL ρ hρ).1 hρL

/-- The mapping cylinder of a map into a complex that collapses to a subcomplex which contains the
image. -/
theorem collapsesTo_cyl_of_collapsesTo (hS : S.faces.Finite) (hK : K.faces.Finite)
    (h : CollapsesTo K K') : CollapsesTo (cyl f S K) (cyl f S K') := by
  refine (collapsesTo_cyl_sup hS hK h.le).trans ?_
  have h₁ := collapsesTo_sup (h.map (Sum.inr : β → α ⊕ β) Sum.inr_injective) (cyl f S K')
    fun σ hσ hσ' => ?_
  · rwa [sup_eq_right.2 map_inr_le_cyl, sup_comm] at h₁
  · rw [mem_map_inr] at hσ ⊢
    refine ⟨?_, hσ.2⟩
    have h₂ := hσ'.2.2
    rw [hσ.2, Finset.image_empty, Finset.empty_union] at h₂
    exact h₂ (nonempty_of_mem hσ.1)

/-- The cylinder of the identity collapses to its upper end. -/
theorem collapsesTo_cyl_id (hS : S.faces.Finite) :
    CollapsesTo (cyl id S S) (S.map Sum.inl) := by
  refine collapsesTo_of_exists_toggle (finite_cyl hS hS) (map_inl_le_cyl fun σ hσ => by
    rwa [Finset.image_id]) Finset.toRight Finset.toRight_monotone fun ρ₀ hρ₀ hρ₀L => ?_
  have hS₁ : ∀ ρ, ρ ∈ cyl id S S ↔ ρ.Nonempty ∧ Aug S (ρ.toLeft ∪ ρ.toRight) := fun ρ => by
    rw [mem_cyl, Finset.image_id]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.subset Finset.subset_union_left, h.2⟩⟩
  have hL : ∀ ρ ∈ cyl id S S, ρ ∉ S.map Sum.inl ↔ ρ.toRight.Nonempty := fun ρ hρ => by
    rw [mem_map_inl, not_and, Finset.nonempty_iff_ne_empty]
    refine ⟨fun h h' => h ?_ h', fun h _ => h⟩
    obtain ⟨h₁, h₂⟩ := (hS₁ ρ).1 hρ
    rw [h', Finset.union_empty] at h₂
    refine h₂ ?_
    obtain ⟨a | b, hx⟩ := h₁
    · exact ⟨a, Finset.mem_toLeft.2 hx⟩
    · exact (Finset.notMem_empty b (h' ▸ Finset.mem_toRight.2 hx)).elim
  obtain ⟨a, ha⟩ := (hL ρ₀ hρ₀).1 hρ₀L
  refine ⟨.inl a, fun ρ hρ hρL hk => ?_⟩
  rw [← hk] at ha
  have h₁ : (insert (Sum.inl a) ρ).toRight = ρ.toRight := Finset.toRight_insert_inl
  have h₂ : (ρ.erase (Sum.inl a)).toRight = ρ.toRight := by ext; simp
  have h₄ : (ρ.erase (Sum.inl a)).Nonempty :=
    ⟨.inr a, Finset.mem_erase.2 ⟨by simp, Finset.mem_toRight.1 ha⟩⟩
  have h₆ : ρ.erase (Sum.inl a) ∈ cyl id S S := mem_of_subset hρ (Finset.erase_subset _ _) h₄
  refine ⟨(hS₁ _).2 ⟨Finset.insert_nonempty _ _, ?_⟩, h₁, h₆, (hL _ h₆).2 (h₂ ▸ ⟨a, ha⟩), h₂⟩
  rw [h₁, Finset.toLeft_insert_inl, Finset.insert_union,
    Finset.insert_eq_of_mem (Finset.mem_union_right _ ha)]
  exact ((hS₁ ρ).1 hρ).2

end Cyl

end TopComb.SimpleHomotopy
