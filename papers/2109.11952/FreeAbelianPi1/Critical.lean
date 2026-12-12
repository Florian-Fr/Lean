module

public import FreeAbelianPi1.NormalForm
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic

/-!
# Dimension, sparse and critical sets

Definitions 3.6, 3.11 and 3.12, Lemma 3.13 and Corollary 3.14 of arXiv:2109.11952
(F. Frick, M. Superdock), for a 3-presentation `φ : ⟨S | R⟩ ≅ ℤⁿ`.

* `ThreePres.vec`: the vector `φ(g) ∈ ℤⁿ ⊆ ℝⁿ` of a generator.
* `ThreePres.dimS`: the dimension of a set `S'` of generators, `dim span φ(S')` (Definition 3.6).
* `ThreePres.dimR`: the dimension of a relation, the dimension of the generators of its normal
  form, which are the generators with nonzero exponent sum (`Word3.supp`, Lemma 3.2).
* `ThreePres.relsOn`: `R'[S']`, the relations of `R'` whose normal form uses only generators in
  `S'` (Definition 3.11).
* `ThreePres.Sparse`, `ThreePres.Critical`: Definition 3.12.
-/

@[expose] public section

namespace FreeAbelianPi1

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

/-- The vector `φ(g) ∈ ℤⁿ ⊆ ℝⁿ` of a generator `g`. -/
noncomputable def vec (g : P.S) : Fin n → ℝ :=
  fun i => ((Multiplicative.toAdd (P.φ (PresentedGroup.of g)) i : ℤ) : ℝ)

/-- Definition 3.6: the dimension `dim S' = dim span {φ(g) : g ∈ S'}` of a set of generators. -/
noncomputable def dimS (S' : Finset P.S) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (P.vec '' (S' : Set P.S)))

/-- Definition 3.6: the dimension of a relation, the dimension of the set of generators of its
normal form. -/
noncomputable def dimR (r : Word3 P.S) : ℕ := P.dimS r.supp

/-- Definition 3.11: `R'[S']`, the relations of `R'` whose normal form uses only generators of
`S'`. -/
def relsOn (R' : Finset (Word3 P.S)) (S' : Finset P.S) : Finset (Word3 P.S) :=
  R'.filter fun r => r.supp ⊆ S'

/-- Definition 3.12: `R'` is sparse on `S'` (with `dim S' = 2`) if `|R'[S']| ≤ |S'| − 1`. -/
def SparseOn (R' : Finset (Word3 P.S)) (S' : Finset P.S) : Prop :=
  (P.relsOn R' S').card + 1 ≤ S'.card

/-- Definition 3.12: `R'` is sparse if it is sparse on every set of generators of dimension two. -/
def Sparse (R' : Finset (Word3 P.S)) : Prop :=
  ∀ S' : Finset P.S, P.dimS S' = 2 → P.SparseOn R' S'

/-- Definition 3.12: `S'` is critical for `R'` if `dim S' = 2` and `|R'[S']| = |S'| − 1`. -/
def Critical (R' : Finset (Word3 P.S)) (S' : Finset P.S) : Prop :=
  P.dimS S' = 2 ∧ (P.relsOn R' S').card + 1 = S'.card

theorem relsOn_union_superset (R' : Finset (Word3 P.S)) (S₁ S₂ : Finset P.S) :
    P.relsOn R' S₁ ∪ P.relsOn R' S₂ ⊆ P.relsOn R' (S₁ ∪ S₂) := by
  intro r hr
  simp only [relsOn, Finset.mem_union, Finset.mem_filter] at hr ⊢
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.trans Finset.subset_union_left⟩
  · exact ⟨h1, h2.trans Finset.subset_union_right⟩

theorem relsOn_inter (R' : Finset (Word3 P.S)) (S₁ S₂ : Finset P.S) :
    P.relsOn R' S₁ ∩ P.relsOn R' S₂ = P.relsOn R' (S₁ ∩ S₂) := by
  ext r
  simp only [relsOn, Finset.mem_inter, Finset.mem_filter, Finset.subset_inter_iff]
  tauto

theorem relsOn_mono {R₁ R₂ : Finset (Word3 P.S)} (h : R₁ ⊆ R₂) (S' : Finset P.S) :
    P.relsOn R₁ S' ⊆ P.relsOn R₂ S' :=
  Finset.filter_subset_filter _ h

theorem span_mono {S₁ S₂ : Finset P.S} (h : S₁ ⊆ S₂) :
    Submodule.span ℝ (P.vec '' (S₁ : Set P.S)) ≤ Submodule.span ℝ (P.vec '' (S₂ : Set P.S)) :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

/-- If a subspace of dimension `2` contains the span of a relation of dimension `2`, the two
spans agree. -/
theorem span_eq_of_dimR {r : Word3 P.S} (hr : P.dimR r = 2) {S' : Finset P.S}
    (hS' : P.dimS S' = 2) (hsub : r.supp ⊆ S') :
    Submodule.span ℝ (P.vec '' (S' : Set P.S)) =
      Submodule.span ℝ (P.vec '' (r.supp : Set P.S)) :=
  (Submodule.eq_of_le_of_finrank_eq (P.span_mono hsub) (hr.trans hS'.symm)).symm

/-- **Lemma 3.13 of arXiv:2109.11952.** Let every relation of `R` have dimension two (the
conclusion of Lemma 3.10 for nonempty relations; in particular no relation of `R` is trivial in the
free group). If `R' ⊆ R` is sparse and `S'`, `S''` are critical for `R'` with
`R[S'] ∩ R[S''] ≠ ∅`, then `S' ∪ S''` is critical for `R'`. -/
theorem lemma_3_13 (hdim : ∀ r ∈ P.R, P.dimR r = 2) {R' : Finset (Word3 P.S)}
    (hsp : P.Sparse R') {S₁ S₂ : Finset P.S} (h₁ : P.Critical R' S₁) (h₂ : P.Critical R' S₂)
    (hne : (P.relsOn P.R S₁ ∩ P.relsOn P.R S₂).Nonempty) : P.Critical R' (S₁ ∪ S₂) := by
  obtain ⟨r, hr⟩ := hne
  rw [relsOn_inter] at hr
  simp only [relsOn, Finset.mem_filter, Finset.subset_inter_iff] at hr
  obtain ⟨hrR, hr₁, hr₂⟩ := hr
  have hr2 := hdim r hrR
  have e₁ := P.span_eq_of_dimR hr2 h₁.1 hr₁
  have e₂ := P.span_eq_of_dimR hr2 h₂.1 hr₂
  -- `dim (S₁ ∩ S₂) = 2`
  have hinter : P.dimS (S₁ ∩ S₂) = 2 := by
    have : Submodule.span ℝ (P.vec '' ((S₁ ∩ S₂ : Finset P.S) : Set P.S)) =
        Submodule.span ℝ (P.vec '' (r.supp : Set P.S)) := by
      refine le_antisymm ?_ (P.span_mono (Finset.subset_inter hr₁ hr₂))
      rw [← e₁]; exact P.span_mono Finset.inter_subset_left
    rw [dimS, this]; exact hr2
  -- `dim (S₁ ∪ S₂) = 2`
  have hunion : P.dimS (S₁ ∪ S₂) = 2 := by
    have : Submodule.span ℝ (P.vec '' ((S₁ ∪ S₂ : Finset P.S) : Set P.S)) =
        Submodule.span ℝ (P.vec '' (r.supp : Set P.S)) := by
      rw [Finset.coe_union, Set.image_union, Submodule.span_union, e₁, e₂, sup_idem]
    rw [dimS, this]; exact hr2
  refine ⟨hunion, le_antisymm (hsp _ hunion) ?_⟩
  -- inclusion–exclusion
  have hcard := Finset.card_union_add_card_inter (P.relsOn R' S₁) (P.relsOn R' S₂)
  have hsub := Finset.card_le_card (P.relsOn_union_superset R' S₁ S₂)
  rw [relsOn_inter] at hcard
  have hI := hsp _ hinter
  have hS := Finset.card_union_add_card_inter S₁ S₂
  unfold SparseOn at hI
  have := h₁.2
  have := h₂.2
  omega

/-- **Corollary 3.14 of arXiv:2109.11952.** Under the hypotheses of Lemma 3.13, there is a
collection `C` of critical sets for `R'` such that (1) every critical set is contained in a
member of `C` and (2) distinct members `S', S''` of `C` have `R[S'] ∩ R[S''] = ∅`. -/
theorem corollary_3_14 (hdim : ∀ r ∈ P.R, P.dimR r = 2) {R' : Finset (Word3 P.S)}
    (hsp : P.Sparse R') :
    ∃ C : Finset (Finset P.S), (∀ T ∈ C, P.Critical R' T) ∧
      (∀ T : Finset P.S, P.Critical R' T → ∃ T' ∈ C, T ⊆ T') ∧
      (∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁ ≠ T₂ → Disjoint (P.relsOn P.R T₁) (P.relsOn P.R T₂)) := by
  classical
  -- merge two members with a common relation until none is left
  have key : ∀ m : ℕ, ∀ C : Finset (Finset P.S), C.card = m → (∀ T ∈ C, P.Critical R' T) →
      (∀ T : Finset P.S, P.Critical R' T → ∃ T' ∈ C, T ⊆ T') →
      ∃ C' : Finset (Finset P.S), (∀ T ∈ C', P.Critical R' T) ∧
        (∀ T : Finset P.S, P.Critical R' T → ∃ T' ∈ C', T ⊆ T') ∧
        (∀ T₁ ∈ C', ∀ T₂ ∈ C', T₁ ≠ T₂ → Disjoint (P.relsOn P.R T₁) (P.relsOn P.R T₂)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro C hm hcrit hcov
      by_cases h : ∀ T₁ ∈ C, ∀ T₂ ∈ C, T₁ ≠ T₂ → Disjoint (P.relsOn P.R T₁) (P.relsOn P.R T₂)
      · exact ⟨C, hcrit, hcov, h⟩
      push Not at h
      obtain ⟨T₁, h₁, T₂, h₂, hne, hnd⟩ := h
      rw [Finset.not_disjoint_iff_nonempty_inter] at hnd
      have hU := P.lemma_3_13 hdim hsp (hcrit T₁ h₁) (hcrit T₂ h₂) hnd
      let C' := insert (T₁ ∪ T₂) ((C.erase T₁).erase T₂)
      have hlt : (insert (T₁ ∪ T₂) ((C.erase T₁).erase T₂)).card < m := by
        have h2 : T₂ ∈ C.erase T₁ := Finset.mem_erase.mpr ⟨hne.symm, h₂⟩
        have := Finset.card_insert_le (T₁ ∪ T₂) ((C.erase T₁).erase T₂)
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h₁] at this
        have hpos : 2 ≤ C.card := by
          have : ({T₁, T₂} : Finset (Finset P.S)) ⊆ C := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rwa [Finset.card_pair hne] at this
        omega
      refine ih _ hlt C' rfl ?_ ?_
      · intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hT
        · exact hU
        · exact hcrit T (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hT))
      · intro T hT
        obtain ⟨T', hT', hsub⟩ := hcov T hT
        by_cases e₁ : T' = T₁
        · exact ⟨T₁ ∪ T₂, Finset.mem_insert_self _ _, e₁ ▸ hsub.trans Finset.subset_union_left⟩
        by_cases e₂ : T' = T₂
        · exact ⟨T₁ ∪ T₂, Finset.mem_insert_self _ _, e₂ ▸ hsub.trans Finset.subset_union_right⟩
        exact ⟨T', Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e₂,
          Finset.mem_erase.mpr ⟨e₁, hT'⟩⟩), hsub⟩
  exact key _ (Finset.univ.filter fun T => P.Critical R' T) rfl (fun T hT => by simpa using hT)
    (fun T hT => ⟨T, by simpa using hT, le_rfl⟩)

end ThreePres

end FreeAbelianPi1
