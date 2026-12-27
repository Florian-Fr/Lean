module

public import TopComb.Polytopes.SimplexFaces

/-!
# Boolean ordered sets and their coatoms

* `TopComb.Polytopes.isBooleanPoset_iff_coatoms`: an ordered set with a greatest element is boolean
  if and only if there are finitely many coatoms, an element is determined by the coatoms above it
  (in the order-reversing sense), and every set of coatoms is the set of the coatoms above an
  element.
* `TopComb.Polytopes.ncard_coatoms_eq_iff_isBooleanPoset`: **a criterion by the number of the
  coatoms** for ordered sets in which every element of corank two lies below exactly two coatoms.
  It is applied to the upper intervals of the face lattices of diagrams.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Sections 2.2 and 5.3.
-/

@[expose] public section

open Set

namespace TopComb.Polytopes

variable {X : Type*} [PartialOrder X] [OrderTop X]

/-- **Boolean ordered sets in terms of coatoms.** -/
theorem isBooleanPoset_iff_coatoms : IsBooleanPoset X ↔ {c : X | IsCoatom c}.Finite ∧
    (∀ x y : X, (∀ c, IsCoatom c → y ≤ c → x ≤ c) → x ≤ y) ∧
    ∀ T : Set X, ∃ z, ∀ c, IsCoatom c → (z ≤ c ↔ c ∈ T) := by
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    have hco : ∀ i : Fin k, IsCoatom (e.symm {i}ᶜ) := fun i =>
      (e.symm.isCoatom_iff _).2 (Set.isCoatom_singleton_compl i)
    refine ⟨?_, fun x y h => ?_, fun T => ⟨e.symm {i | e.symm {i}ᶜ ∉ T}, fun c hc => ?_⟩⟩
    · exact Finite.subset (finite_range e.symm) fun c _ => ⟨e c, e.symm_apply_apply c⟩
    · rw [← e.le_iff_le]
      intro i hi
      by_contra hiy
      have h1 := h _ (hco i) (by
        rw [OrderIso.le_symm_apply]
        exact subset_compl_singleton_iff.2 hiy)
      rw [OrderIso.le_symm_apply] at h1
      exact h1 hi rfl
    · obtain ⟨i, hi⟩ := (Set.isCoatom_iff _).1 ((e.isCoatom_iff c).2 hc)
      have hci : c = e.symm {i}ᶜ := by rw [← hi, e.symm_apply_apply]
      rw [hci, e.symm.le_iff_le]
      change {i | e.symm {i}ᶜ ∉ T} ⊆ ({i}ᶜ : Set (Fin k)) ↔ _
      rw [subset_compl_singleton_iff, mem_ofPred_eq, not_not]
  · rintro ⟨hfin, h1, h2⟩
    have := hfin.to_subtype
    let g : X → (Set {c : X | IsCoatom c})ᵒᵈ := fun x => OrderDual.toDual {c | x ≤ c.1}
    have hg : ∀ x y, g x ≤ g y ↔ x ≤ y := fun x y =>
      ⟨fun h => h1 x y fun c hc hyc => h (show (⟨c, hc⟩ : {c : X | IsCoatom c}) ∈ {c | y ≤ c.1}
        from hyc), fun h c hc => h.trans hc⟩
    have hs : Function.Surjective g := fun T => by
      obtain ⟨z, hz⟩ := h2 (Subtype.val '' (OrderDual.ofDual T))
      refine ⟨z, congrArg OrderDual.toDual (Set.ext fun c => ?_)⟩
      exact (hz c.1 c.2).trans (Subtype.val_injective.mem_set_image)
    exact (isBooleanPoset_set _).dual.congr
      (RelIso.ofSurjective (OrderEmbedding.ofMapLEIff g hg) hs).symm

/-- In a boolean ordered set two different coatoms have a common lower cover. -/
theorem IsBooleanPoset.exists_covBy (h : IsBooleanPoset X) {c c' : X} (hc : IsCoatom c)
    (hc' : IsCoatom c') (hne : c' ≠ c) : ∃ r, r ⋖ c ∧ r ≤ c' := by
  obtain ⟨-, h1, h2⟩ := isBooleanPoset_iff_coatoms.1 h
  obtain ⟨z, hz⟩ := h2 {c, c'}
  have hzc : z ≤ c := (hz c hc).2 (.inl rfl)
  have hzc' : z ≤ c' := (hz c' hc').2 (.inr rfl)
  have hcc : ¬ c ≤ c' := fun h => (hc.le_iff.1 h).elim hc'.1 fun h => hne h
  refine ⟨z, ⟨hzc.lt_of_ne ?_, fun y hzy hyc => ?_⟩, hzc'⟩
  · rintro rfl
    exact hcc hzc'
  · by_cases hy : y ≤ c'
    · refine hzy.not_ge (h1 y z fun b hb hzb => ?_)
      rcases (hz b hb).1 hzb with rfl | rfl
      · exact hyc.le
      · exact hy
    · refine hyc.not_ge (h1 c y fun b hb hyb => ?_)
      rcases (hz b hb).1 (hzy.le.trans hyb) with rfl | rfl
      · exact le_rfl
      · exact (hy hyb).elim

/-- **Counting coatoms.** Let `X` be a finite ordered set with a greatest element and a coatom such
that every element `≠ ⊤` lies below a coatom. Assume that every lower cover `r` of a coatom `c` lies
below exactly one other coatom `c'`, and that `r` is the greatest lower bound of `c` and `c'`.
Assume that every coatom has at least `n` lower covers, with equality exactly if the interval below
it is boolean. Then `X` has `n + 1` coatoms if and only if `X` is boolean. -/
theorem ncard_coatoms_eq_iff_isBooleanPoset [Finite X] {n : ℕ} (hex : ∃ c : X, IsCoatom c)
    (hbelow : ∀ x : X, x ≠ ⊤ → ∃ c, IsCoatom c ∧ x ≤ c)
    (hcover : ∀ c : X, IsCoatom c → ∀ r, r ⋖ c → ∃ c', IsCoatom c' ∧ c' ≠ c ∧ r ≤ c' ∧
      ∀ b, IsCoatom b → r ≤ b → b = c ∨ b = c')
    (hmeet : ∀ c c' : X, IsCoatom c → IsCoatom c' → c' ≠ c → ∀ r, r ⋖ c → r ≤ c' →
      ∀ x, x ≤ c → x ≤ c' → x ≤ r)
    (hcard : ∀ c : X, IsCoatom c → n ≤ {r | r ⋖ c}.ncard)
    (hbool : ∀ c : X, IsCoatom c → ({r | r ⋖ c}.ncard = n ↔ IsBooleanPoset (Set.Iic c))) :
    {c : X | IsCoatom c}.ncard = n + 1 ↔ IsBooleanPoset X := by
  choose! o ho using hcover
  -- the map from the lower covers of `c` to the other coatoms
  have hmaps : ∀ c, IsCoatom c → MapsTo (o c) {r | r ⋖ c} ({b | IsCoatom b} \ {c}) :=
    fun c hc r hr => ⟨(ho c hc r hr).1, (ho c hc r hr).2.1⟩
  have hinjOn : ∀ c, IsCoatom c → InjOn (o c) {r | r ⋖ c} := fun c hc r hr s hs hrs =>
    (hmeet c (o c s) hc (ho c hc s hs).1 (ho c hc s hs).2.1 s hs (ho c hc s hs).2.2.1 r hr.le
      (hrs ▸ (ho c hc r hr).2.2.1)).antisymm
    (hmeet c (o c r) hc (ho c hc r hr).1 (ho c hc r hr).2.1 r hr (ho c hc r hr).2.2.1 s hs.le
      (hrs ▸ (ho c hc s hs).2.2.1))
  have hdiff : ∀ c : X, IsCoatom c →
      ({b : X | IsCoatom b} \ {c}).ncard + 1 = {b : X | IsCoatom b}.ncard := fun c hc =>
    ncard_sdiff_singleton_add_one hc (toFinite _)
  constructor
  · intro h
    -- every interval below a coatom is boolean, and the map is bijective
    have h1 : ∀ c, IsCoatom c → {r | r ⋖ c}.ncard = n := fun c hc => by
      have := ncard_le_ncard_of_injOn _ (hmaps c hc) (hinjOn c hc) (toFinite _)
      have := hdiff c hc
      have := hcard c hc
      omega
    have h2 : ∀ c, IsCoatom c → ∀ c', IsCoatom c' → c' ≠ c →
        ∃ r : X, r ⋖ c ∧ r ≤ c' := by
      intro c hc c' hc' hne
      have h3 := eq_of_subset_of_ncard_le (hmaps c hc).image_subset (by
        rw [(hinjOn c hc).ncard_image, h1 c hc]
        have := hdiff c hc
        omega) (toFinite _)
      obtain ⟨r, hr, rfl⟩ := h3.symm.subset ⟨hc', hne⟩
      exact ⟨r, hr, (ho c hc r hr).2.2.1⟩
    have h3 : ∀ c, IsCoatom c → _ := fun c hc =>
      isBooleanPoset_iff_coatoms.1 ((hbool c hc).1 (h1 c hc))
    have hco : ∀ (c : X) (r : Set.Iic c), IsCoatom r ↔ r.1 ⋖ c :=
      fun c r => Set.Iic.isCoatom_iff
    refine isBooleanPoset_iff_coatoms.2 ⟨toFinite _, fun x y hxy => ?_, fun T => ?_⟩
    · by_cases hy : y = ⊤
      · exact hy ▸ le_top
      obtain ⟨c, hc, hyc⟩ := hbelow y hy
      have hxc := hxy c hc hyc
      refine (h3 c hc).2.1 ⟨x, hxc⟩ ⟨y, hyc⟩ fun r hr hyr => ?_
      have hr' := (hco c r).1 hr
      have h4 := ho c hc r hr'
      have hxo : x ≤ o c r := hxy _ h4.1 ((show y ≤ r.1 from hyr).trans h4.2.2.1)
      exact hmeet c _ hc h4.1 h4.2.1 r hr' h4.2.2.1 x hxc hxo
    · by_cases hT : ∃ c, IsCoatom c ∧ c ∈ T
      · obtain ⟨c, hc, hcT⟩ := hT
        obtain ⟨z, hz⟩ := (h3 c hc).2.2 {r | o c r.1 ∈ T}
        refine ⟨z, fun b hb => ?_⟩
        by_cases hbc : b = c
        · exact iff_of_true (hbc ▸ z.2) (hbc ▸ hcT)
        obtain ⟨r, hr, hrb⟩ := h2 c hc b hb hbc
        have hbo : b = o c r := ((ho c hc r hr).2.2.2 b hb hrb).resolve_left hbc
        have h5 := hz ⟨r, hr.le⟩ ((hco c ⟨r, hr.le⟩).2 hr)
        rw [hbo]
        refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ h5
        · exact hmeet c b hc hb hbc r hr hrb z z.2 (hbo ▸ h)
        · exact (show z.1 ≤ r from h).trans (hbo ▸ hrb)
      · exact ⟨⊤, fun c hc => iff_of_false (fun h => hc.1 (top_le_iff.1 h))
          fun h => hT ⟨c, hc, h⟩⟩
  · intro h
    obtain ⟨c, hc⟩ := hex
    have h1 : {r | r ⋖ c}.ncard = n := (hbool c hc).2 (h.Iic c)
    have h2 : o c '' {r | r ⋖ c} = {b | IsCoatom b} \ {c} := by
      refine (hmaps c hc).image_subset.antisymm fun c' hc' => ?_
      obtain ⟨r, hr, hrc'⟩ := h.exists_covBy hc hc'.1 hc'.2
      exact ⟨r, hr, (((ho c hc r hr).2.2.2 c' hc'.1 hrc').resolve_left hc'.2).symm⟩
    rw [← hdiff c hc, ← h2, (hinjOn c hc).ncard_image, h1]

end TopComb.Polytopes
