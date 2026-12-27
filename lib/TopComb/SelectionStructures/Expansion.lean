module

public import TopComb.SelectionStructures.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton

/-!
# Links, deletions and skeleta of parallel expansions

Let `K` be a simplicial complex on `W`, and let `D w` be a finite set for every `w`. The parallel
expansion `parallelExpansion K D` replaces the vertex `w` by the vertices `(w, i)` with `i ∈ D w`.

* `deletion_parallelExpansion`: the deletion of `(w, i)` is the expansion for the sets in which `i`
  is removed from `D w`.
* `link_parallelExpansion`: the link of the vertex `(w, i)` is the expansion of the link of `w`.
  In particular it does not depend on `i`.
* `parallelExpansion_skeleton`, `inducedComplex_skeleton`: both constructions commute with skeleta.
* `parallelExpansion_eq_map`: if all sets `D w` have at most one element, the expansion is a copy of
  the complex induced on `{w | D w ≠ ∅}`.
* `parallelExpansion_induction`: an induction principle. A property of the expansions of `K` holds
  if it holds for the sets with at most one element and if it passes from `D` without `i` to `D` for
  every `w` and any two different elements `i`, `j` of `D w`.

The definitions are those of P. Soberón, *KKM theorems and discrete geometry beyond matroids*,
arXiv:2606.16832.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.SelectionStructures

variable {W : Type*} {K L : PreAbstractSimplicialComplex W}

/-! ### Induced complexes -/

theorem inducedComplex_le (K : PreAbstractSimplicialComplex W) (U : Finset W) :
    inducedComplex K U ≤ K := fun _ hσ => hσ.1

theorem inducedComplex_mono (K : PreAbstractSimplicialComplex W) {U U' : Finset W} (h : U ⊆ U') :
    inducedComplex K U ≤ inducedComplex K U' := fun _ hσ => ⟨hσ.1, hσ.2.trans h⟩

theorem inducedComplex_univ [Fintype W] (K : PreAbstractSimplicialComplex W) :
    inducedComplex K univ = K :=
  SetLike.ext fun _ => and_iff_left (subset_univ _)

theorem inducedComplex_skeleton (K : PreAbstractSimplicialComplex W) (U : Finset W) (d : ℕ) :
    inducedComplex (K.skeleton d) U = (inducedComplex K U).skeleton d := by
  refine SetLike.ext fun _ => ?_
  rw [mem_inducedComplex, mem_skeleton, mem_skeleton, mem_inducedComplex, and_right_comm]

theorem singleton_mem_of_mem {σ : Finset W} (hσ : σ ∈ K) {v : W} (hv : v ∈ σ) :
    ({v} : Finset W) ∈ K :=
  (K.isRelLowerSet_faces hσ).2 (singleton_subset_iff.2 hv) (singleton_nonempty v)

variable [DecidableEq W] {D D' : W → Finset ℕ} {w : W} {i : ℕ}

theorem link_inducedComplex {U σ : Finset W} (hσ : σ ⊆ U) :
    link (inducedComplex K U) σ = inducedComplex (link K σ) U := by
  refine SetLike.ext fun τ => ?_
  rw [mem_link_nonempty, mem_inducedComplex, mem_inducedComplex, mem_link_nonempty,
    union_subset_iff]
  exact ⟨fun ⟨h₁, h₂, h₃, h₄, _⟩ => ⟨⟨h₁, h₂, h₃⟩, h₄⟩,
    fun ⟨⟨h₁, h₂, h₃⟩, h₄⟩ => ⟨h₁, h₂, h₃, h₄, hσ⟩⟩

/-! ### Parallel expansions -/

theorem parallelExpansion_mono (hK : K ≤ L) (hD : ∀ w, D w ⊆ D' w) :
    parallelExpansion K D ≤ parallelExpansion L D' := fun _ hτ =>
  ⟨hK hτ.1, hτ.2.1, fun v hv => hD v.1 (hτ.2.2 v hv)⟩

/-- The sets `D w` matter only for the vertices `w` of `K`. -/
theorem parallelExpansion_congr (h : ∀ w, {w} ∈ K → D w = D' w) :
    parallelExpansion K D = parallelExpansion K D' := by
  refine SetLike.ext fun τ => ?_
  rw [mem_parallelExpansion, mem_parallelExpansion]
  refine and_congr_right fun hτ => and_congr_right fun _ => forall₂_congr fun v hv => ?_
  rw [h v.1 (singleton_mem_of_mem hτ (mem_image_of_mem _ hv))]

/-- The expansion of `K` is the expansion of the complex induced on `{w | D w ≠ ∅}`. -/
theorem parallelExpansion_inducedComplex {U : Finset W} (hU : ∀ w, (D w).Nonempty → w ∈ U) :
    parallelExpansion (inducedComplex K U) D = parallelExpansion K D := by
  refine le_antisymm (parallelExpansion_mono (inducedComplex_le K U) fun _ => Subset.rfl)
    fun τ hτ => ⟨⟨hτ.1, fun w hw => ?_⟩, hτ.2⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
  exact hU _ ⟨_, hτ.2.2 v hv⟩

theorem parallelExpansion_skeleton (K : PreAbstractSimplicialComplex W) (D : W → Finset ℕ)
    (d : ℕ) : parallelExpansion (K.skeleton d) D = (parallelExpansion K D).skeleton d := by
  refine SetLike.ext fun τ => ?_
  rw [mem_parallelExpansion, mem_skeleton, mem_skeleton, mem_parallelExpansion]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨h₁, h₃, h₄⟩, card_image_of_injOn h₃ ▸ h₂⟩
  · rintro ⟨⟨h₁, h₃, h₄⟩, h₂⟩
    exact ⟨⟨h₁, (card_image_of_injOn h₃).symm ▸ h₂⟩, h₃, h₄⟩

theorem singleton_mem_parallelExpansion :
    ({(w, i)} : Finset (W × ℕ)) ∈ parallelExpansion K D ↔ {w} ∈ K ∧ i ∈ D w := by
  simp

/-- The deletion of the vertex `(w, i)`: the element `i` is removed from `D w`. -/
theorem deletion_parallelExpansion (K : PreAbstractSimplicialComplex W) (D : W → Finset ℕ) (w : W)
    (i : ℕ) : deletion (parallelExpansion K D) {(w, i)} =
      parallelExpansion K (Function.update D w ((D w).erase i)) := by
  refine SetLike.ext fun τ => ?_
  rw [mem_deletion, mem_parallelExpansion, mem_parallelExpansion, singleton_subset_iff]
  have key : (∀ v ∈ τ, v.2 ∈ Function.update D w ((D w).erase i) v.1) ↔
      (∀ v ∈ τ, v.2 ∈ D v.1) ∧ (w, i) ∉ τ := by
    constructor
    · refine fun h => ⟨fun v hv => ?_, fun hwi => ?_⟩
      · have := h v hv
        by_cases hvw : v.1 = w
        · rw [hvw, Function.update_self] at this
          exact hvw ▸ mem_of_mem_erase this
        · rwa [Function.update_of_ne hvw] at this
      · have := h _ hwi
        rw [Function.update_self] at this
        exact notMem_erase i _ this
    · rintro ⟨h, hwi⟩ v hv
      by_cases hvw : v.1 = w
      · rw [hvw, Function.update_self]
        refine mem_erase.2 ⟨fun hvi => hwi ?_, hvw ▸ h v hv⟩
        rwa [← hvw, ← hvi]
      · rw [Function.update_of_ne hvw]
        exact h v hv
  rw [key]
  tauto

/-- **The link of the vertex `(w, i)` is the expansion of the link of `w`.** -/
theorem link_parallelExpansion (hi : i ∈ D w) :
    link (parallelExpansion K D) {(w, i)} = parallelExpansion (link K {w}) D := by
  refine SetLike.ext fun τ => ?_
  rw [mem_link_nonempty, mem_parallelExpansion, mem_parallelExpansion, mem_link_nonempty,
    image_union, image_singleton, image_nonempty, disjoint_singleton_right,
    disjoint_singleton_right]
  constructor
  · rintro ⟨hne, hwi, hK, hinj, hD⟩
    refine ⟨⟨hne, fun hw => ?_, hK⟩, hinj.mono (coe_subset.2 subset_union_left),
      fun v hv => hD v (mem_union_left _ hv)⟩
    obtain ⟨v, hv, hvw⟩ := mem_image.1 hw
    have : v = (w, i) := hinj (mem_union_left _ hv) (mem_union_right _ (mem_singleton_self _)) hvw
    exact hwi (this ▸ hv)
  · rintro ⟨⟨hne, hw, hK⟩, hinj, hD⟩
    refine ⟨hne, fun h => hw (mem_image_of_mem _ h), hK, ?_, fun v hv => ?_⟩
    · rw [union_singleton, coe_insert, Set.injOn_insert fun h => hw (mem_image_of_mem _ h)]
      refine ⟨hinj, ?_⟩
      rintro ⟨v, hv, hvw⟩
      exact hw (mem_image.2 ⟨v, hv, hvw⟩)
    · rcases mem_union.1 hv with hv | hv
      · exact hD v hv
      · rw [mem_singleton.1 hv]
        exact hi

/-- If all sets `D w` have at most one element, the expansion is a copy of the complex induced on
the set of all `w` with `D w ≠ ∅`. -/
theorem parallelExpansion_eq_map {U : Finset W} (hU : ∀ w, (D w).Nonempty ↔ w ∈ U)
    (hD : ∀ w, (D w).card ≤ 1) : ∃ f : W → W × ℕ, Function.Injective f ∧
      parallelExpansion K D = (inducedComplex K U).map f := by
  have hf : ∀ w ∈ U, D w = {(D w).sup id} := fun w hw => by
    obtain ⟨a, ha⟩ := card_eq_one.1 (le_antisymm (hD w) (card_pos.2 ((hU w).2 hw)))
    rw [ha, sup_singleton, id]
  refine ⟨fun w => (w, (D w).sup id), fun _ _ h => congrArg Prod.fst h,
    SetLike.ext fun τ => ?_⟩
  rw [mem_parallelExpansion, mem_map_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have hτU : ∀ v ∈ τ, v.1 ∈ U := fun v hv => (hU _).1 ⟨_, h₃ v hv⟩
    refine ⟨τ.image Prod.fst, ⟨h₁, fun w hw => ?_⟩, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hw
      exact hτU v hv
    · rw [image_image]
      refine (image_congr fun v hv => ?_).trans image_id
      have := h₃ v hv
      rw [hf _ (hτU v hv), mem_singleton] at this
      exact Prod.ext rfl this.symm
  · rintro ⟨σ, ⟨hσ, hσU⟩, rfl⟩
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · rw [image_image]
      convert hσ
      exact image_id
    · rw [coe_image]
      rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
      exact congrArg (fun w => (w, (D w).sup id)) h
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
      exact singleton_subset_iff.1 (hf a (hσU ha)).ge

/-- **Induction over parallel expansions.** Fix the set `U` of all `w` with `D w ≠ ∅`. A property of
`D` holds if it holds for the sets `D w` with at most one element, and if it passes to `D` from the
sets in which an element `i` of `D w` is removed, for any `w` and any two different elements
`i`, `j` of `D w`. -/
theorem parallelExpansion_induction [Finite W] {U : Finset W} {p : (W → Finset ℕ) → Prop}
    (base : ∀ D : W → Finset ℕ, (∀ w, (D w).Nonempty ↔ w ∈ U) → (∀ w, (D w).card ≤ 1) → p D)
    (step : ∀ (D : W → Finset ℕ) (w : W) (i j : ℕ), (∀ w, (D w).Nonempty ↔ w ∈ U) →
      i ∈ D w → j ∈ D w → i ≠ j → p (Function.update D w ((D w).erase i)) → p D)
    (D : W → Finset ℕ) (hD : ∀ w, (D w).Nonempty ↔ w ∈ U) : p D := by
  have := Fintype.ofFinite W
  induction hn : ∑ w, (D w).card using Nat.strong_induction_on generalizing D with
  | _ n ih =>
  by_cases h : ∀ w, (D w).card ≤ 1
  · exact base D hD h
  push Not at h
  obtain ⟨w, hw⟩ := h
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 hw
  refine step D w i j hD hi hj hij (ih _ ?_ _ (fun v => ?_) rfl)
  · rw [← hn]
    refine sum_lt_sum (fun v _ => ?_) ⟨w, mem_univ w, ?_⟩
    · by_cases hv : v = w
      · subst hv
        rw [Function.update_self]
        exact card_le_card (erase_subset _ _)
      · rw [Function.update_of_ne hv]
    · rw [Function.update_self]
      exact card_erase_lt_of_mem hi
  · rw [← hD v]
    by_cases hv : v = w
    · subst hv
      rw [Function.update_self]
      exact iff_of_true ⟨j, mem_erase.2 ⟨hij.symm, hj⟩⟩ ⟨j, hj⟩
    · rw [Function.update_of_ne hv]

/-- After the removal of `i` from `D w` the link of another vertex `(w, j)` is the link of `(w, i)`
in the expansion for `D`. -/
theorem link_parallelExpansion_update {j : ℕ} (hi : i ∈ D w) (hj : j ∈ D w) (hij : i ≠ j) :
    link (parallelExpansion K (Function.update D w ((D w).erase i))) {(w, j)} =
      link (parallelExpansion K D) {(w, i)} := by
  rw [link_parallelExpansion hi, link_parallelExpansion
    (by rw [Function.update_self]; exact mem_erase.2 ⟨hij.symm, hj⟩)]
  refine parallelExpansion_congr fun v hv => Function.update_of_ne ?_ _ _
  exact disjoint_singleton.1 (mem_link_nonempty.1 hv).2.1

end TopComb.SelectionStructures
