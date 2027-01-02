module

public import TopComb.QuasitoricManifolds.Resolution.FacetNumberings

/-!
# The numbering of the facets of a truncated polytope

Let `P` be a simple polytope with a numbering of its facets, and let the hyperplane `f = c` cut off
the face given by a set `S` of facets. The truncated polytope has the numbering in which the
section by the hyperplane gets an unused number `w`, and every other facet keeps its number. The
sets of the numbers of the facets through the vertices are those of the truncated incidence family.
In particular the truncated polytope is simple.

## Main results

* `TopComb.QuasitoricManifolds.IsFacetNumbering.truncate`: the numbering of the truncated polytope.
* `TopComb.QuasitoricManifolds.IsFacetNumbering.exists_isFaceCut`: the faces given by sets of
  facets can be cut off.
-/

@[expose] public section

open Set Convex TopComb.Polytopes TopComb.Polytope Function

namespace TopComb.QuasitoricManifolds

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}
  {s : LabelledFamily U} {e : ℕ → Set E} {S : Finset ℕ} {w d : ℕ} {μ : U}
  {f : E →ₗ[ℝ] ℝ} {c : ℝ}

/-- A set that contains the additional number `w` lies in a cell of the truncated family if and only
if the other numbers together with `S` lie in a cell, and do not contain `S`. -/
theorem LabelledFamily.exists_insert_subset_cell_iff (hA : s.IsUniform d) (hw : w ∉ s.ground)
    {T : Finset ℕ} (hT : T ⊆ s.ground) :
    (∃ I' ∈ (s.truncate S w μ).cells, insert w T ⊆ I') ↔
      (∃ I ∈ s.cells, T ∪ S ⊆ I) ∧ ¬ S ⊆ T := by
  have hwT : w ∉ T := fun h => hw (hT h)
  constructor
  · rintro ⟨I', hI', hTI⟩
    rcases LabelledFamily.mem_cells_truncate.1 hI' with ⟨hI, -⟩ | ⟨I, hI, hS, i, hi, rfl⟩
    · exact absurd ((hA I' hI).1 (hTI (Finset.mem_insert_self w T))) hw
    · have h1 : T ⊆ I.erase i := fun j hj =>
        Finset.mem_of_mem_insert_of_ne (hTI (Finset.mem_insert_of_mem hj))
          (by rintro rfl; exact hwT hj)
      exact ⟨⟨I, hI, Finset.union_subset (h1.trans (Finset.erase_subset _ _)) hS⟩,
        fun h => Finset.notMem_erase i I (h1 (h hi))⟩
  · rintro ⟨⟨I, hI, hTI⟩, hST⟩
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.1 hST
    exact ⟨_, LabelledFamily.mem_cells_truncate.2 (.inr ⟨I, hI,
      Finset.subset_union_right.trans hTI, i, hi, rfl⟩), Finset.insert_subset_insert _ fun j hj =>
        Finset.mem_erase.2 ⟨by rintro rfl; exact hiT hj, hTI (Finset.mem_union_left _ hj)⟩⟩

/-- The sets of the numbering of the truncated polytope: the section by the hyperplane gets the
number `w`, and the other sets are intersected with the half-space. -/
def cutNumbering (P : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ) (e : ℕ → Set E) (w : ℕ) : ℕ → Set E :=
  update (fun i => e i ∩ {x | c ≤ f x}) w {x ∈ P | f x = c}

@[simp] theorem cutNumbering_self : cutNumbering P f c e w w = {x ∈ P | f x = c} :=
  update_self ..

theorem cutNumbering_of_ne {i : ℕ} (h : i ≠ w) :
    cutNumbering P f c e w i = e i ∩ {x | c ≤ f x} := update_of_ne h ..

namespace IsFacetNumbering

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A nonempty set of facets with a common point gives a face that can be cut off. -/
theorem exists_isFaceCut (h : IsFacetNumbering P s.ground s.cells e) (hP : IsPolytope P)
    (hA : s.IsUniform d) (hS : S.Nonempty) (hSI : ∃ I ∈ s.cells, S ⊆ I) :
    ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), IsFaceCut P (P ∩ ⋂₀ (e '' (S : Set ℕ))) f c := by
  have hSA : S ⊆ s.ground := hSI.elim fun I hI => hI.2.trans (hA I hI.1).1
  obtain ⟨x, hxP, hx⟩ := (h.exists_mem_iff S hSA).2 hSI
  have hfac := h.isFacet_of_common_point hSA hx
  refine Polytopes.exists_isFaceCut hP (isFace_sInter hP fun F hF => (hfac F hF).1)
    ⟨x, hxP, by rintro _ ⟨i, hi, rfl⟩; exact hx i hi⟩ fun heq => ?_
  obtain ⟨i, hi⟩ := hS
  have hF := hfac (e i) ⟨i, hi, rfl⟩
  refine hF.2.2.1 (hF.1.subset.antisymm ?_)
  rw [← heq]
  exact fun y hy => hy.2 _ ⟨i, hi, rfl⟩

/-- **The numbering of the truncated polytope.** -/
theorem truncate (h : IsFacetNumbering P s.ground s.cells e) (hP : IsPolytope P) (hs : IsSimple P)
    (hA : s.IsUniform d) (hw : w ∉ s.ground) (hSI : ∃ I ∈ s.cells, S ⊆ I)
    (hcut : IsFaceCut P (P ∩ ⋂₀ (e '' (S : Set ℕ))) f c) :
    IsFacetNumbering (upperPart P f c) (s.truncate S w μ).ground (s.truncate S w μ).cells
      (cutNumbering P f c e w) := by
  have hSA : S ⊆ s.ground := hSI.elim fun I hI => hI.2.trans (hA I hI.1).1
  have hne {i : ℕ} (hi : i ∈ s.ground) : i ≠ w := fun h => hw (h ▸ hi)
  -- a facet whose part is not empty is not the face that is cut off
  have hL {i : ℕ} (hi : (e i ∩ {x | c ≤ f x}).Nonempty) : e i ≠ P ∩ ⋂₀ (e '' (S : Set ℕ)) := by
    rintro heq
    obtain ⟨x, hx, hxc⟩ := hi
    exact (hcut.lt_of_mem hP (heq ▸ hx)).not_ge hxc
  have hlev := hcut.isFacet_level hP
  -- the comparison of faces with the face that is cut off
  have hsub {T : Finset ℕ} (hT : T ⊆ s.ground) {x : E} (hxP : x ∈ P) (hx : ∀ i ∈ T, x ∈ e i) :
      P ∩ ⋂₀ (e '' (T : Set ℕ)) ⊆ P ∩ ⋂₀ (e '' (S : Set ℕ)) ↔ S ⊆ T :=
    ⟨h.subset_of_common_subset hP hs hSA hT hxP hx, fun hST => inter_subset_inter_right _
      (sInter_subset_sInter (image_mono (by exact_mod_cast hST)))⟩
  have hface {T : Finset ℕ} (hT : T ⊆ s.ground) {x : E} (hx : ∀ i ∈ T, x ∈ e i) :
      IsFace P (P ∩ ⋂₀ (e '' (T : Set ℕ))) :=
    isFace_sInter hP fun F hF => (h.isFacet_of_common_point hT hx F hF).1
  have hmem {T : Finset ℕ} {x : E} : x ∈ P ∩ ⋂₀ (e '' (T : Set ℕ)) ↔ x ∈ P ∧ ∀ i ∈ T, x ∈ e i := by
    simp
  refine ⟨fun i hi hi' => ?_, fun F hF => ?_, fun i hi j hj hi' hij => ?_, fun T hT => ?_⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · rwa [cutNumbering_self]
    · rw [cutNumbering_of_ne (hne hi)] at hi' ⊢
      exact hcut.isFacet_inter hP (h.isFacet i hi (hi'.mono inter_subset_left)) (hL hi')
  · rcases (hcut.isFacet_upperPart_iff hP).1 hF with rfl | ⟨F, hF', -, rfl⟩
    · exact ⟨w, Finset.mem_insert_self _ _, cutNumbering_self⟩
    · obtain ⟨i, hi, rfl⟩ := h.exists_eq F hF'
      exact ⟨i, Finset.mem_insert_of_mem hi, cutNumbering_of_ne (hne hi)⟩
  · rcases Finset.mem_insert.1 hi with hiw | hi <;> rcases Finset.mem_insert.1 hj with hjw | hj
    · rw [hiw, hjw]
    · rw [hij, cutNumbering_of_ne (hne hj)] at hi'
      rw [hiw, cutNumbering_self, cutNumbering_of_ne (hne hj)] at hij
      exact absurd hij.symm (hcut.inter_ne_level hP
        (h.isFacet j hj (hi'.mono inter_subset_left)) (hL hi'))
    · rw [cutNumbering_of_ne (hne hi)] at hi'
      rw [hjw, cutNumbering_self, cutNumbering_of_ne (hne hi)] at hij
      exact absurd hij (hcut.inter_ne_level hP
        (h.isFacet i hi (hi'.mono inter_subset_left)) (hL hi'))
    · rw [cutNumbering_of_ne (hne hi)] at hi'
      rw [cutNumbering_of_ne (hne hi), cutNumbering_of_ne (hne hj)] at hij
      have hj' := hij ▸ hi'
      have h1 := h.isFacet i hi (hi'.mono inter_subset_left)
      exact h.eq_of_eq i hi j hj h1.2.1 (hcut.injOn_inter hP ⟨h1, hL hi'⟩
        ⟨h.isFacet j hj (hj'.mono inter_subset_left), hL hj'⟩ hij)
  · by_cases hwT : w ∈ T
    · -- sets that contain the additional number
      obtain ⟨T, hwT', rfl⟩ : ∃ T' : Finset ℕ, w ∉ T' ∧ T = insert w T' :=
        ⟨T.erase w, Finset.notMem_erase w T, (Finset.insert_erase hwT).symm⟩
      have hTA : T ⊆ s.ground := fun i hi =>
        Finset.mem_of_mem_insert_of_ne (hT (Finset.mem_insert_of_mem hi))
          (by rintro rfl; exact hwT' hi)
      rw [LabelledFamily.exists_insert_subset_cell_iff hA hw hTA]
      have h1 : (∃ x ∈ upperPart P f c, ∀ i ∈ insert w T, x ∈ cutNumbering P f c e w i) ↔
          ∃ x ∈ P ∩ ⋂₀ (e '' (T : Set ℕ)), f x = c := by
        constructor
        · rintro ⟨x, hxP, hx⟩
          have hxw := hx w (Finset.mem_insert_self _ _)
          rw [cutNumbering_self] at hxw
          refine ⟨x, hmem.2 ⟨hxP.1, fun i hi => ?_⟩, hxw.2⟩
          have := hx i (Finset.mem_insert_of_mem hi)
          rw [cutNumbering_of_ne (hne (hTA hi))] at this
          exact this.1
        · rintro ⟨x, hxT, hxc⟩
          obtain ⟨hxP, hx⟩ := hmem.1 hxT
          refine ⟨x, ⟨hxP, hxc.ge⟩, fun i hi => ?_⟩
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [cutNumbering_self]
            exact ⟨hxP, hxc⟩
          · rw [cutNumbering_of_ne (hne (hTA hi))]
            exact ⟨hx i hi, hxc.ge⟩
      rw [h1, ← h.exists_mem_iff _ (Finset.union_subset hTA hSA)]
      constructor
      · rintro ⟨x, hxT, hxc⟩
        obtain ⟨hxP, hx⟩ := hmem.1 hxT
        obtain ⟨⟨y, hyT, hyL⟩, hn⟩ := (hcut.exists_eq_iff hP (hface hTA hx)).1 ⟨x, hxT, hxc⟩
        refine ⟨⟨y, hyT.1, fun i hi => ?_⟩, fun hST => hn ((hsub hTA hxP hx).2 hST)⟩
        rcases Finset.mem_union.1 hi with hi | hi
        · exact (hmem.1 hyT).2 i hi
        · exact (hmem.1 hyL).2 i hi
      · rintro ⟨⟨y, hyP, hy⟩, hST⟩
        have hyT : ∀ i ∈ T, y ∈ e i := fun i hi => hy i (Finset.mem_union_left _ hi)
        exact (hcut.exists_eq_iff hP (hface hTA hyT)).2 ⟨⟨y, hmem.2 ⟨hyP, hyT⟩, hmem.2 ⟨hyP,
          fun i hi => hy i (Finset.mem_union_right _ hi)⟩⟩,
          fun hn => hST ((hsub hTA hyP hyT).1 hn)⟩
    · -- sets of facets of the original polytope
      have hTA : T ⊆ s.ground := fun i hi =>
        Finset.mem_of_mem_insert_of_ne (hT hi) (by rintro rfl; exact hwT hi)
      have h1 : (∃ x ∈ upperPart P f c, ∀ i ∈ T, x ∈ cutNumbering P f c e w i) ↔
          ∃ x ∈ P ∩ ⋂₀ (e '' (T : Set ℕ)), c ≤ f x := by
        constructor
        · rintro ⟨x, hxP, hx⟩
          refine ⟨x, hmem.2 ⟨hxP.1, fun i hi => ?_⟩, hxP.2⟩
          have := hx i hi
          rw [cutNumbering_of_ne (hne (hTA hi))] at this
          exact this.1
        · rintro ⟨x, hxT, hxc⟩
          obtain ⟨hxP, hx⟩ := hmem.1 hxT
          refine ⟨x, ⟨hxP, hxc⟩, fun i hi => ?_⟩
          rw [cutNumbering_of_ne (hne (hTA hi))]
          exact ⟨hx i hi, hxc⟩
      rw [h1]
      constructor
      · rintro ⟨x, hxT, hxc⟩
        obtain ⟨hxP, hx⟩ := hmem.1 hxT
        refine LabelledFamily.exists_subset_cell_truncate (fun hST => ?_)
          ((h.exists_mem_iff T hTA).1 ⟨x, hxP, hx⟩)
        exact (hcut.exists_ge_iff hP (hface hTA hx)).1 ⟨x, hxT, hxc⟩ ((hsub hTA hxP hx).2 hST)
      · rintro ⟨I', hI', hTI⟩
        obtain ⟨x, hxP, hx⟩ := (h.exists_mem_iff T hTA).2
          (LabelledFamily.exists_subset_cell_of_truncate hwT ⟨I', hI', hTI⟩)
        exact (hcut.exists_ge_iff hP (hface hTA hx)).2 fun hn =>
          LabelledFamily.not_subset_of_mem_cells_truncate (fun h => hw (hSA h)) hI'
            (((hsub hTA hxP hx).1 hn).trans hTI)

end IsFacetNumbering

end TopComb.QuasitoricManifolds
