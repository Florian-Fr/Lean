module

public import TopComb.Simplicial.OrientedChains
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import Mathlib.Data.Finset.Grade

/-!
# Simplicial homology of a collapse

Let `T ⊆ S` be families of faces. `SetChain.SameHomology R S T` says that the inclusion of `T`
into `S` is an isomorphism on reduced simplicial homology in every degree, in terms of chains:
every cycle of `S` is homologous in `S` to a cycle of `T`, and a cycle of `T` that bounds in `S`
bounds in `T`.

* `SetChain.sameHomology_of_pair`: the statement for `T = S \ {ρ, τ}`, where `τ` has one more
  vertex than `ρ` and is the only face of `S` that properly contains `ρ`.
* `SetChain.sameHomology_of_collapsesTo`: the statement for a collapse of simplicial complexes,
  over every commutative ring. No complex is assumed to be finite.
* `SetChain.mem_boundaries_of_collapsesTo`: if a complex collapses to a complex whose faces have
  at most `d` vertices, then all its reduced homology in degrees at least `d` vanishes.
-/

@[expose] public section

noncomputable section

open Finset Finsupp

namespace TopComb.SetChain

variable {α : Type*} [LinearOrder α] (R : Type*) [CommRing R]

/-- The inclusion of `T` into `S` induces an isomorphism on reduced simplicial homology in every
degree, expressed by cycles and boundaries. -/
structure SameHomology (S T : Set (Finset α)) : Prop where
  /-- `T` is a subfamily of `S`. -/
  subset : T ⊆ S
  /-- Every cycle of `S` is homologous in `S` to a cycle of `T`. -/
  exists_cycle : ∀ d, ∀ z ∈ cycles R S d, ∃ w ∈ cycles R T d, z - w ∈ boundaries R S d
  /-- A cycle of `T` that bounds in `S` bounds in `T`. -/
  boundary : ∀ d, ∀ w ∈ cycles R T d, w ∈ boundaries R S d → w ∈ boundaries R T d

variable {R}

theorem boundaries_mono {S T : Set (Finset α)} (h : T ⊆ S) (d : ℕ) :
    boundaries R T d ≤ boundaries R S d :=
  Submodule.map_mono (Finsupp.supported_mono fun _ hs => ⟨h hs.1, hs.2⟩)

theorem cycles_mono {S T : Set (Finset α)} (h : T ⊆ S) (d : ℕ) :
    cycles R T d ≤ cycles R S d :=
  inf_le_inf_right _ (Finsupp.supported_mono fun _ hs => ⟨h hs.1, hs.2⟩)

theorem SameHomology.refl (S : Set (Finset α)) : SameHomology R S S :=
  ⟨subset_rfl, fun d z hz => ⟨z, hz, by simp⟩, fun _ _ _ h => h⟩

theorem SameHomology.trans {S T U : Set (Finset α)} (h : SameHomology R S T)
    (h' : SameHomology R T U) : SameHomology R S U := by
  refine ⟨h'.subset.trans h.subset, fun d z hz => ?_, fun d w hw hb => ?_⟩
  · obtain ⟨w, hw, hzw⟩ := h.exists_cycle d z hz
    obtain ⟨u, hu, hwu⟩ := h'.exists_cycle d w hw
    refine ⟨u, hu, ?_⟩
    rw [show z - u = z - w + (w - u) by abel]
    exact add_mem hzw (boundaries_mono h.subset d hwu)
  · exact h'.boundary d w hw (h.boundary d w (cycles_mono h'.subset d hw) hb)

/-- The coefficient of `bdFace τ` at a face obtained by deleting one vertex is a unit. -/
theorem isUnit_bdFace_apply {ρ τ : Finset α} (hρτ : ρ ⊂ τ) (hcard : τ.card = ρ.card + 1) :
    IsUnit (bdFace R τ ρ) := by
  classical
  obtain ⟨v, hvτ, hvρ⟩ := Finset.exists_of_ssubset hρτ
  have he : τ.erase v = ρ := (Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_erase.2 ⟨fun h => hvρ (by rwa [← h]), hρτ.subset hx⟩)
    (by rw [Finset.card_erase_of_mem hvτ]; omega)).symm
  rw [bdFace_apply, Finset.sum_eq_single v]
  · rw [ite_eq_left he]
    exact isUnit_neg_one.pow _
  · intro w hw hne
    refine ite_eq_right fun h => hne ?_
    by_contra hwv
    have : v ∈ τ.erase w := Finset.mem_erase.2 ⟨Ne.symm hwv, hvτ⟩
    exact hvρ (h ▸ this)
  · exact fun h => absurd hvτ h

/-- If `τ` is the only face properly containing `ρ` in the support of a chain, then the boundary
of the chain at `ρ` is a multiple of the coefficient at `τ`. -/
theorem bd_apply_of_unique {ρ τ : Finset α} {c : Finset α →₀ R}
    (hc : ∀ s, c s ≠ 0 → ρ ⊂ s → s = τ) : bd R c ρ = c τ * bdFace R τ ρ := by
  classical
  rw [bd, linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  have hz : ∀ s, c s ≠ 0 → s ≠ τ → bdFace R s ρ = 0 := by
    intro s hs hne
    rw [bdFace_apply]
    refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h => hne (hc s hs ?_)
    rw [← h]
    exact Finset.erase_ssubset hv
  by_cases hτ : c τ = 0
  · rw [hτ, zero_mul]
    refine Finset.sum_eq_zero fun s hs => ?_
    have hs' := Finsupp.mem_support_iff.1 hs
    rw [Finsupp.smul_apply, hz s hs' (fun h => hs' (h ▸ hτ)), smul_zero]
  · rw [Finset.sum_eq_single τ]
    · rfl
    · intro s hs hne
      rw [Finsupp.smul_apply, hz s (Finsupp.mem_support_iff.1 hs) hne, smul_zero]
    · exact fun h => absurd (Finsupp.mem_support_iff.2 hτ) h

section Pair

variable {S : Set (Finset α)} {ρ τ : Finset α}

/-- A chain of `S` in the degree of `ρ` can be changed by a multiple of the boundary of `τ` so
that it avoids `ρ`. -/
theorem exists_sub_bd_single (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hτ : τ ∈ S) (hρτ : ρ ⊂ τ)
    (hcard : τ.card = ρ.card + 1) {c : Finset α →₀ R} (hc : supp R S ρ.card c) :
    ∃ a : R, supp R (S \ {ρ, τ}) ρ.card (c - bd R (single τ a)) := by
  obtain ⟨u, hu⟩ := isUnit_bdFace_apply (R := R) hρτ hcard
  refine ⟨c ρ * ↑u⁻¹, (supp_iff R).2 fun s hs => ?_⟩
  have hbd : supp R S ρ.card (bd R (single τ (c ρ * ↑u⁻¹))) :=
    supp_bd R hS (Finsupp.single_mem_supported R _ ⟨hτ, hcard⟩)
  have hsS := (supp_iff R).1 (Submodule.sub_mem _ hc hbd) s hs
  refine ⟨⟨hsS.1, ?_⟩, hsS.2⟩
  rintro (rfl | rfl)
  · apply hs
    rw [Finsupp.sub_apply, bd_single, Finsupp.smul_apply, ← hu, smul_eq_mul, mul_assoc,
      Units.inv_mul, mul_one, sub_self]
  · have := hsS.2
    omega

omit [LinearOrder α] in
theorem supp_diff_of_card_ne {n : ℕ} (hn : n ≠ ρ.card) (hn' : n ≠ τ.card) {c : Finset α →₀ R}
    (hc : supp R S n c) : supp R (S \ {ρ, τ}) n c := by
  refine (supp_iff R).2 fun s hs => ?_
  have h := (supp_iff R).1 hc s hs
  refine ⟨⟨h.1, ?_⟩, h.2⟩
  rintro (rfl | rfl)
  · exact hn h.2.symm
  · exact hn' h.2.symm

/-- A chain in the degree of `τ` whose boundary vanishes at `ρ` avoids `τ`. -/
theorem supp_diff_of_bd_apply_eq_zero (hρτ : ρ ⊂ τ) (hcard : τ.card = ρ.card + 1)
    (huniq : ∀ s ∈ S, ρ ⊂ s → s = τ) {c : Finset α →₀ R} (hc : supp R S τ.card c)
    (h0 : bd R c ρ = 0) : supp R (S \ {ρ, τ}) τ.card c := by
  have hcτ : c τ = 0 := by
    rw [bd_apply_of_unique fun s hs => huniq s ((supp_iff R).1 hc s hs).1] at h0
    exact (isUnit_bdFace_apply hρτ hcard).mul_left_eq_zero.1 h0
  refine (supp_iff R).2 fun s hs => ?_
  have h := (supp_iff R).1 hc s hs
  refine ⟨⟨h.1, ?_⟩, h.2⟩
  rintro (rfl | rfl)
  · have := h.2
    omega
  · exact hs hcτ

/-- **Homology of an elementary collapse.** If `τ` has one more vertex than `ρ` and is the only
face of `S` that properly contains `ρ`, then removing `ρ` and `τ` does not change the reduced
homology. -/
theorem sameHomology_of_pair (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) (hτ : τ ∈ S) (hρτ : ρ ⊂ τ)
    (hcard : τ.card = ρ.card + 1) (huniq : ∀ s ∈ S, ρ ⊂ s → s = τ) :
    SameHomology R S (S \ {ρ, τ}) := by
  refine ⟨Set.sdiff_subset, fun d z hz => ?_, fun d w hw hb => ?_⟩
  · obtain ⟨hz1, hz2⟩ := mem_cycles.1 hz
    by_cases h1 : d + 1 = ρ.card
    · rw [h1] at hz1
      obtain ⟨a, ha⟩ := exists_sub_bd_single hS hτ hρτ hcard hz1
      refine ⟨_, mem_cycles.2 ⟨h1 ▸ ha, by rw [map_sub, hz2, bd_bd, sub_zero]⟩, ?_⟩
      rw [sub_sub_cancel]
      exact ⟨_, Finsupp.single_mem_supported R _ ⟨hτ, by omega⟩, rfl⟩
    · by_cases h2 : d + 1 = τ.card
      · refine ⟨z, mem_cycles.2 ⟨?_, hz2⟩, by simp⟩
        rw [h2] at hz1 ⊢
        exact supp_diff_of_bd_apply_eq_zero hρτ hcard huniq hz1 (by rw [hz2]; rfl)
      · exact ⟨z, mem_cycles.2 ⟨supp_diff_of_card_ne h1 h2 hz1, hz2⟩, by simp⟩
  · obtain ⟨c, hc, rfl⟩ := hb
    change supp R S (d + 2) c at hc
    by_cases h1 : d + 2 = ρ.card
    · rw [h1] at hc
      obtain ⟨a, ha⟩ := exists_sub_bd_single hS hτ hρτ hcard hc
      refine ⟨_, h1 ▸ ha, ?_⟩
      rw [map_sub, bd_bd, sub_zero]
    · by_cases h2 : d + 2 = τ.card
      · refine ⟨c, ?_, rfl⟩
        change supp R (S \ {ρ, τ}) (d + 2) c
        rw [h2] at hc ⊢
        refine supp_diff_of_bd_apply_eq_zero hρτ hcard huniq hc ?_
        by_contra h
        exact ((supp_iff R).1 (mem_cycles.1 hw).1 ρ h).1.2 (Or.inl rfl)
      · exact ⟨c, supp_diff_of_card_ne h1 h2 hc, rfl⟩

end Pair

/-! ### Collapses of simplicial complexes -/

/-- The faces of a complex together with the empty face. -/
def augFaces (K : PreAbstractSimplicialComplex α) : Set (Finset α) := {s | s = ∅ ∨ s ∈ K}

omit [LinearOrder α] in
theorem augFaces_down (K : PreAbstractSimplicialComplex α) :
    ∀ s ∈ augFaces K, ∀ t ⊆ s, t ∈ augFaces K := by
  rintro s (rfl | hs) t ht
  · exact Or.inl (Finset.subset_empty.1 ht)
  · by_cases h : t = ∅
    · exact Or.inl h
    · exact Or.inr (K.isRelLowerSet_faces.mem_of_le hs ht (Finset.nonempty_iff_ne_empty.2 h))

/-- An elementary collapse does not change the reduced simplicial homology. -/
theorem sameHomology_of_elementaryCollapsesTo {K L : PreAbstractSimplicialComplex α}
    (h : K.ElementaryCollapsesTo L) : SameHomology R (augFaces K) (augFaces L) := by
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h.exists_pair
  have hσ : σ.Nonempty := (K.isRelLowerSet_faces hfree.lower_mem).1
  have hτ : τ.Nonempty := (K.isRelLowerSet_faces hfree.upper_mem).1
  have he : augFaces L = augFaces K \ {σ, τ} := by
    ext s
    simp only [augFaces, Set.mem_ofPred_eq, hmem, Set.mem_sdiff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨Or.inl rfl, hσ.ne_empty.symm, hτ.ne_empty.symm⟩
      · exact ⟨Or.inr h1, h2, h3⟩
    · rintro ⟨rfl | h1, h2, h3⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2, h3⟩
  rw [he]
  refine sameHomology_of_pair (augFaces_down K) (Or.inr hfree.upper_mem) hcov.lt ?_ ?_
  · obtain ⟨a, ha, rfl⟩ := Finset.covBy_iff_exists_insert.1 hcov
    exact Finset.card_insert_of_notMem ha
  · rintro s (rfl | hs) hσs
    · exact absurd (Finset.subset_empty.1 hσs.subset) hσ.ne_empty
    · exact (hfree.eq_lower_or_eq_upper hs hσs.subset).resolve_left hσs.ne'

/-- **Homology of a collapse.** The inclusion of the final complex of a collapse is an
isomorphism on reduced simplicial homology, over every commutative ring. -/
theorem sameHomology_of_collapsesTo {K L : PreAbstractSimplicialComplex α}
    (h : K.CollapsesTo L) : SameHomology R (augFaces K) (augFaces L) := by
  induction h using PreAbstractSimplicialComplex.CollapsesTo.trans_induction_on with
  | refl K => exact .refl _
  | single h => exact sameHomology_of_elementaryCollapsesTo h
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- If a complex collapses to a complex whose faces have at most `d` vertices, then every cycle in
a degree `i ≥ d` is a boundary. -/
theorem mem_boundaries_of_collapsesTo {K L : PreAbstractSimplicialComplex α}
    (h : K.CollapsesTo L) {d i : ℕ} (hL : ∀ s ∈ L, s.card ≤ d) (hi : d ≤ i)
    {z : Finset α →₀ R} (hz : z ∈ cycles R (augFaces K) i) : z ∈ boundaries R (augFaces K) i := by
  obtain ⟨w, hw, hzw⟩ := (sameHomology_of_collapsesTo (R := R) h).exists_cycle i z hz
  have hw0 : w = 0 := by
    ext s
    by_contra hs
    obtain ⟨rfl | hsL, hc⟩ := (supp_iff R).1 (mem_cycles.1 hw).1 s hs
    · simp at hc
    · have := hL s hsL
      omega
  rwa [hw0, sub_zero] at hzw

end TopComb.SetChain
