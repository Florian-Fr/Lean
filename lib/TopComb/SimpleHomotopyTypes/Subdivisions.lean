module

public import TopComb.SimpleHomotopyTypes.AttachingCones
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic

/-!
# Subdivisions of attaching maps

* `TopComb.SimpleHomotopy.sdCyl`: a complex whose faces are the unions of a face `s` of `S` and a
  chain of faces of `S` that contain `s`. It collapses to `S` and to the barycentric subdivision.
* `TopComb.SimpleHomotopy.simpleUnder_sd`: a simplicial map of `S` can be replaced by a simplicial
  map of the barycentric subdivision, up to simple classes.
* `TopComb.SimpleHomotopy.simpleUnder_of_contiguous`: contiguous simplicial maps give the same
  result up to simple classes.

## References

* M. M. Cohen, *A Course in Simple-Homotopy Theory*, 1973.
-/

@[expose] public section

noncomputable section

open PreAbstractSimplicialComplex AbstractSimplicialComplex TopComb.Nerve TauCeti.SetLike

namespace TopComb.SimpleHomotopy

/-! ### The cylinder of the barycentric subdivision -/

section SdCyl

variable {α : Type} (S : AbstractSimplicialComplex α)

/-- A vertex of a face. -/
def pick (σ : Face S) : α := (S.isRelLowerSet_faces σ.2).1.choose

theorem pick_mem (σ : Face S) : pick S σ ∈ σ.1 := (S.isRelLowerSet_faces σ.2).1.choose_spec

/-- The barycentric subdivision as a precomplex. -/
abbrev sd : PreAbstractSimplicialComplex (Face S) :=
  S.barycentricSubdivision.toPreAbstractSimplicialComplex

theorem mem_sd {c : Finset (Face S)} :
    c ∈ sd S ↔ c.Nonempty ∧ ∀ σ ∈ c, ∀ τ ∈ c, σ.1 ⊆ τ.1 ∨ τ.1 ⊆ σ.1 :=
  TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'

/-- A chain of faces has a largest element. -/
theorem exists_top {c : Finset (Face S)} (hc : c ∈ sd S) : ∃ τ ∈ c, ∀ σ ∈ c, σ.1 ⊆ τ.1 := by
  obtain ⟨hne, h⟩ := (mem_sd S).1 hc
  obtain ⟨τ, hτ, hmax⟩ := c.exists_max_image (fun σ => σ.1.card) hne
  refine ⟨τ, hτ, fun σ hσ => (h σ hσ τ hτ).elim id fun h' => ?_⟩
  exact (Finset.eq_of_subset_of_card_le h' (hmax σ hσ)).symm.subset

/-- A chain of faces has a smallest element. -/
theorem exists_bot {c : Finset (Face S)} (hc : c ∈ sd S) : ∃ τ ∈ c, ∀ σ ∈ c, τ.1 ⊆ σ.1 := by
  obtain ⟨hne, h⟩ := (mem_sd S).1 hc
  obtain ⟨τ, hτ, hmin⟩ := c.exists_min_image (fun σ => σ.1.card) hne
  refine ⟨τ, hτ, fun σ hσ => (h σ hσ τ hτ).elim (fun h' => ?_) id⟩
  exact (Finset.eq_of_subset_of_card_le h' (hmin σ hσ)).symm.subset

/-- The faces are the unions of a face `s` of `S` and a chain of faces of `S` containing `s`; one of
the two may be empty. -/
def sdCyl : PreAbstractSimplicialComplex (α ⊕ Face S) where
  faces := {s | s.Nonempty ∧ Aug S.toPreAbstractSimplicialComplex s.toLeft ∧ Aug (sd S) s.toRight ∧
    ∀ σ ∈ s.toRight, s.toLeft ⊆ σ.1}
  isRelLowerSet_faces := by
    rintro s ⟨hs, h₁, h₂, h₃⟩
    exact ⟨hs, fun t hts ht => ⟨ht, h₁.subset (Finset.toLeft_subset_toLeft hts),
      h₂.subset (Finset.toRight_subset_toRight hts), fun σ hσ =>
        (Finset.toLeft_subset_toLeft hts).trans (h₃ σ (Finset.toRight_subset_toRight hts hσ))⟩⟩

variable {S}

theorem mem_sdCyl {s : Finset (α ⊕ Face S)} : s ∈ sdCyl S ↔ s.Nonempty ∧
    Aug S.toPreAbstractSimplicialComplex s.toLeft ∧ Aug (sd S) s.toRight ∧
      ∀ σ ∈ s.toRight, s.toLeft ⊆ σ.1 := Iff.rfl

theorem finite_sd (hS : S.faces.Finite) : (sd S).faces.Finite := by
  have : Finite (Face S) := hS.to_subtype
  exact Set.toFinite _

theorem finite_sdCyl (hS : S.faces.Finite) : (sdCyl S).faces.Finite := by
  refine (((hS.insert ∅).prod ((finite_sd hS).insert ∅)).image fun p => p.1.disjSum p.2).subset ?_
  rintro s ⟨-, h₁, h₂, -⟩
  refine ⟨(s.toLeft, s.toRight), ⟨?_, ?_⟩, Finset.toLeft_disjSum_toRight⟩
  · rcases s.toLeft.eq_empty_or_nonempty with h | h
    · exact .inl h
    · exact .inr (h₁ h)
  · rcases s.toRight.eq_empty_or_nonempty with h | h
    · exact .inl h
    · exact .inr (h₂ h)

variable [DecidableEq α]

theorem map_inl_le_sdCyl : S.toPreAbstractSimplicialComplex.map Sum.inl ≤ sdCyl S := fun s hs => by
  have h := nonempty_of_mem hs
  replace hs := mem_map_inl.1 hs
  exact ⟨h, aug_of_mem hs.1, by rw [hs.2]; exact aug_empty, by simp [hs.2]⟩

theorem map_inr_le_sdCyl : (sd S).map Sum.inr ≤ sdCyl S := fun s hs => by
  have h := nonempty_of_mem hs
  replace hs := mem_map_inr.1 hs
  exact ⟨h, by rw [hs.2]; exact aug_empty, aug_of_mem hs.1, by simp [hs.2]⟩

/-- The cylinder collapses to the complex. -/
theorem collapsesTo_sdCyl_left (hS : S.faces.Finite) :
    CollapsesTo (sdCyl S) (S.toPreAbstractSimplicialComplex.map Sum.inl) := by
  classical
  refine collapsesTo_of_exists_toggle (finite_sdCyl hS) map_inl_le_sdCyl Finset.toRight
    Finset.toRight_monotone fun ρ₀ hρ₀ hρ₀L => ?_
  have hL : ∀ ρ ∈ sdCyl S, ρ ∉ S.toPreAbstractSimplicialComplex.map Sum.inl ↔
      ρ.toRight.Nonempty := fun ρ hρ => by
    rw [mem_map_inl, not_and, Finset.nonempty_iff_ne_empty]
    refine ⟨fun h h' => h ?_ h', fun h _ => h⟩
    refine hρ.2.1 ?_
    obtain ⟨a | b, hx⟩ := hρ.1
    · exact ⟨a, Finset.mem_toLeft.2 hx⟩
    · exact (Finset.notMem_empty b (h' ▸ Finset.mem_toRight.2 hx)).elim
  have hne := (hL ρ₀ hρ₀).1 hρ₀L
  obtain ⟨τ, hτ, hmin⟩ := exists_bot S (hρ₀.2.2.1 hne)
  refine ⟨.inl (pick S τ), fun ρ hρ hρL hk => ?_⟩
  rw [← hk] at hne hτ hmin
  have h₁ : (insert (Sum.inl (pick S τ)) ρ).toRight = ρ.toRight := Finset.toRight_insert_inl
  have h₂ : (ρ.erase (Sum.inl (pick S τ))).toRight = ρ.toRight := by ext; simp
  have h₄ : (ρ.erase (Sum.inl (pick S τ))).Nonempty :=
    ⟨.inr τ, Finset.mem_erase.2 ⟨by simp, Finset.mem_toRight.1 hτ⟩⟩
  have h₆ := mem_of_subset hρ (Finset.erase_subset (Sum.inl (pick S τ)) ρ) h₄
  have h₇ : insert (pick S τ) ρ.toLeft ⊆ τ.1 :=
    Finset.insert_subset (pick_mem S τ) (hρ.2.2.2 τ hτ)
  refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_⟩, h₁, h₆, (hL _ h₆).2 (h₂ ▸ hne), h₂⟩
  · rw [Finset.toLeft_insert_inl]
    exact Aug.subset (K := S.toPreAbstractSimplicialComplex) (aug_of_mem τ.2) h₇
  · rw [h₁]
    exact hρ.2.2.1
  · rw [h₁, Finset.toLeft_insert_inl]
    exact fun σ hσ => h₇.trans (hmin σ hσ)

/-- The cylinder collapses to the barycentric subdivision. -/
theorem collapsesTo_sdCyl_right (hS : S.faces.Finite) :
    CollapsesTo (sdCyl S) ((sd S).map Sum.inr) := by
  classical
  refine collapsesTo_of_exists_toggle (finite_sdCyl hS) map_inr_le_sdCyl Finset.toLeft
    Finset.toLeft_monotone fun ρ₀ hρ₀ hρ₀L => ?_
  have hL : ∀ ρ ∈ sdCyl S, ρ ∉ (sd S).map Sum.inr ↔ ρ.toLeft.Nonempty := fun ρ hρ => by
    rw [mem_map_inr, not_and, Finset.nonempty_iff_ne_empty]
    refine ⟨fun h h' => h ?_ h', fun h _ => h⟩
    refine hρ.2.2.1 ?_
    obtain ⟨a | b, hx⟩ := hρ.1
    · exact (Finset.notMem_empty a (h' ▸ Finset.mem_toLeft.2 hx)).elim
    · exact ⟨b, Finset.mem_toRight.2 hx⟩
  have hne := (hL ρ₀ hρ₀).1 hρ₀L
  let τ : Face S := ⟨ρ₀.toLeft, hρ₀.2.1 hne⟩
  refine ⟨.inr τ, fun ρ hρ hρL hk => ?_⟩
  have hτ : τ.1 = ρ.toLeft := hk.symm
  rw [← hk] at hne
  have h₁ : (insert (Sum.inr τ) ρ).toLeft = ρ.toLeft := Finset.toLeft_insert_inr
  have h₂ : (ρ.erase (Sum.inr τ)).toLeft = ρ.toLeft := by ext; simp
  obtain ⟨a, ha⟩ := hne
  have h₄ : (ρ.erase (Sum.inr τ)).Nonempty :=
    ⟨.inl a, Finset.mem_erase.2 ⟨by simp, Finset.mem_toLeft.1 ha⟩⟩
  have h₆ := mem_of_subset hρ (Finset.erase_subset (Sum.inr τ) ρ) h₄
  refine ⟨⟨Finset.insert_nonempty _ _, ?_, ?_, ?_⟩, h₁, h₆, (hL _ h₆).2 (h₂ ▸ ⟨a, ha⟩), h₂⟩
  · rw [h₁]
    exact hρ.2.1
  · rw [Finset.toRight_insert_inr]
    refine aug_of_mem ((mem_sd S).2 ⟨Finset.insert_nonempty _ _, fun σ hσ σ' hσ' => ?_⟩)
    rcases Finset.mem_insert.1 hσ with rfl | hσ <;> rcases Finset.mem_insert.1 hσ' with rfl | hσ'
    · exact .inl subset_rfl
    · exact .inl (hτ ▸ hρ.2.2.2 σ' hσ')
    · exact .inr (hτ ▸ hρ.2.2.2 σ hσ)
    · exact ((mem_sd S).1 (hρ.2.2.1 ⟨σ, hσ⟩)).2 σ hσ σ' hσ'
  · rw [h₁, Finset.toRight_insert_inr]
    intro σ hσ
    rcases Finset.mem_insert.1 hσ with rfl | hσ
    · exact hτ.symm.subset
    · exact hρ.2.2.2 σ hσ

/-- The retraction of the cylinder to the complex. -/
theorem mapsFaces_elim_pick :
    MapsFaces (Sum.elim id (pick S)) (sdCyl S) S.toPreAbstractSimplicialComplex := fun s hs => by
  rcases s.toRight.eq_empty_or_nonempty with h | h
  · have h₁ : s ∈ S.toPreAbstractSimplicialComplex.map (Sum.inl : α → α ⊕ Face S) := by
      refine mem_map_inl.2 ⟨hs.2.1 ?_, h⟩
      obtain ⟨a | b, hx⟩ := hs.1
      · exact ⟨a, Finset.mem_toLeft.2 hx⟩
      · exact (Finset.notMem_empty b (h ▸ Finset.mem_toRight.2 hx)).elim
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 h₁
    rw [Finset.image_image, Sum.elim_comp_inl, Finset.image_id]
    exact hσ
  · obtain ⟨τ, hτ, hmax⟩ := exists_top S (hs.2.2.1 h)
    refine mem_of_subset τ.2 (Finset.image_subset_iff.2 ?_) (hs.1.image _)
    rintro (a | σ) hx
    · exact hs.2.2.2 τ hτ (Finset.mem_toLeft.2 hx)
    · exact hmax σ (Finset.mem_toRight.2 hx) (pick_mem S σ)

theorem mapsFaces_pick : MapsFaces (pick S) (sd S) S.toPreAbstractSimplicialComplex :=
  MapsFaces.comp (g := Sum.elim id (pick S)) mapsFaces_elim_pick fun _ hσ =>
    map_inr_le_sdCyl (mem_map_iff.2 ⟨_, hσ, rfl⟩)

/-- In the cylinder, the inclusion of the subdivision is homotopic to the map given by the choice of
vertices. -/
theorem cls_inr_sdCyl (hS : S.faces.Finite) :
    cls (polyMap Sum.inr fun _ hσ => map_inr_le_sdCyl (mem_map_iff.2 ⟨_, hσ, rfl⟩)) =
      cls (polyMap Sum.inl fun _ hσ => map_inl_le_sdCyl (S := S) (mem_map_iff.2 ⟨_, hσ, rfl⟩)) ⊚
        cls (polyMap (pick S) mapsFaces_pick) := by
  have h₁ : IsSimple S.toPreAbstractSimplicialComplex (sdCyl S) (cls (polyMap Sum.inl fun _ hσ =>
      map_inl_le_sdCyl (S := S) (mem_map_iff.2 ⟨_, hσ, rfl⟩))) := by
    have h := (IsSimple.incl (finite_sdCyl hS) (collapsesTo_sdCyl_left hS)).comp
      (IsSimple.relabel hS (Sum.inl : α → α ⊕ Face S) Sum.inl_injective.injOn)
    rwa [cls_comp, polyIncl_comp_polyMap] at h
  obtain ⟨ψ, -, h₂, h₃⟩ := h₁.exists_inv
  have h₄ : cls (polyMap _ (mapsFaces_elim_pick (S := S))) = ψ := by
    rw [← comp_one (cls _), ← h₃, ← comp_assoc, cls_polyMap_comp]
    rw [show cls (polyMap (Sum.elim id (pick S) ∘ Sum.inl) _) = one _ from
      congrArg cls (polyMap_eq_polyIncl le_rfl _ fun x _ => rfl), one_comp]
  rw [show cls (polyMap (pick S) mapsFaces_pick) = cls (polyMap _ (mapsFaces_elim_pick (S := S))) ⊚
      cls (polyMap Sum.inr fun _ hσ => map_inr_le_sdCyl (mem_map_iff.2 ⟨_, hσ, rfl⟩)) by
    rw [cls_polyMap_comp]
    rfl, h₄, comp_comp_eq h₃, one_comp]

variable {β : Type} [DecidableEq β] {K : PreAbstractSimplicialComplex β}

/-- Replacing a simplicial map of `S` by a simplicial map of the barycentric subdivision. -/
theorem simpleUnder_sd (hS : S.faces.Finite) (hK : K.faces.Finite) {f : α → β}
    (hf : MapsFaces f S.toPreAbstractSimplicialComplex K) :
    SimpleUnder (attachIncl f S.toPreAbstractSimplicialComplex K)
      (attachIncl (f ∘ pick S) (sd S) K) := by
  classical
  have h₁ := simpleUnder_attachCone_of_collapsesTo (finite_sdCyl hS) hK
    (hf.comp mapsFaces_elim_pick) Sum.inl Sum.inl_injective (collapsesTo_sdCyl_left hS)
  have h₂ := simpleUnder_attachCone_of_collapsesTo (finite_sdCyl hS) hK
    (hf.comp mapsFaces_elim_pick) Sum.inr Sum.inr_injective (collapsesTo_sdCyl_right hS)
  exact h₁.trans h₂.symm

/-- Contiguous simplicial maps give the same result up to simple classes. -/
theorem simpleUnder_of_contiguous {T : PreAbstractSimplicialComplex α} (hT : T.faces.Finite)
    (hK : K.faces.Finite) {f g : α → β} (h : ∀ σ ∈ T, σ.image f ∪ σ.image g ∈ K) :
    SimpleUnder (attachIncl f T K) (attachIncl g T K) := by
  have hF : MapsFaces (Sum.elim f g) (cyl id T T) K := fun s hs => by
    obtain ⟨h₁, -, h₂⟩ := hs
    rw [Finset.image_id] at h₂
    have hne : (s.toLeft ∪ s.toRight).Nonempty := by
      obtain ⟨a | b, hx⟩ := h₁
      · exact ⟨a, Finset.mem_union_left _ (Finset.mem_toLeft.2 hx)⟩
      · exact ⟨b, Finset.mem_union_right _ (Finset.mem_toRight.2 hx)⟩
    refine mem_of_subset (h _ (h₂ hne)) (Finset.image_subset_iff.2 ?_) (h₁.image _)
    rintro (a | b) hx
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem f
        (Finset.mem_union_left _ (Finset.mem_toLeft.2 hx)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem g
        (Finset.mem_union_right _ (Finset.mem_toRight.2 hx)))
  have h₁ := simpleUnder_attachCone_of_collapsesTo (finite_cyl hT hT) hK hF Sum.inl
    Sum.inl_injective (collapsesTo_cyl_id hT)
  have h₂ := simpleUnder_attachCone_of_collapsesTo (finite_cyl hT hT) hK hF Sum.inr
    Sum.inr_injective (collapsesTo_cyl_base hT hT)
  exact h₁.trans h₂.symm

end SdCyl

end TopComb.SimpleHomotopy
