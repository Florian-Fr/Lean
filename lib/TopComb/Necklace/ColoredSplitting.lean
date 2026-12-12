module

public import TopComb.Necklace.Splitting
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Colored necklace splitting

Necklace partitions in which every class receives at most one interval of each color class, as in
Theorem 4.1 of arXiv:1806.02484. The module defines the splitting statements and proves two
combinatorial tools: partial labels that respect the color classes extend to all intervals, and a
coloring of an initial segment of the intervals extends to a coloring with prescribed class sizes.
-/

@[expose] public section

noncomputable section
open Set Finset

namespace TopComb.Necklace

/-- A colored necklace splitting of `f` into `r` classes with `(r − 1)m` cuts: the intervals of
each color class go to pairwise distinct classes, and every function has equal class
increments. -/
def HasColoredSplitting (r : ℕ) {m : ℕ} {κ : Type*} (f : Fin m → ℝ → ℝ)
    (C : Fin ((r - 1) * m + 1) → κ) : Prop :=
  ∃ t : Fin ((r - 1) * m + 2) → ℝ, IsCutSeq t ∧
    ∃ T : Fin ((r - 1) * m + 1) → Fin r, (∀ v w, C v = C w → T v = T w → v = w) ∧
      ∀ k i i', classIncr (f k) t T i = classIncr (f k) t T i'

/-- Colored necklace splitting into `r` classes for every coloring of the intervals with color
classes of size at most `r − 1`, the statement of Theorem 4.1 of arXiv:1806.02484. -/
def ColoredSplits (r : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ k, ContinuousOn (f k) (Icc 0 1)) →
    ∀ (ℓ : ℕ) (C : Fin ((r - 1) * m + 1) → Fin ℓ),
      (∀ a, (univ.filter fun v ↦ C v = a).card ≤ r - 1) → HasColoredSplitting r f C

/-- The special case of Lemma 4.4 of arXiv:1806.02484: `m + 1` color classes, the last one a
singleton and the others of size `r − 1`. -/
def StdColoredSplits (r : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → ℝ → ℝ), (∀ k, ContinuousOn (f k) (Icc 0 1)) →
    ∀ C : Fin ((r - 1) * m + 1) → Fin (m + 1),
      (∀ a, a ≠ Fin.last m → (univ.filter fun v ↦ C v = a).card = r - 1) →
        (univ.filter fun v ↦ C v = Fin.last m).card = 1 → HasColoredSplitting r f C

/-- A partial labeling that is injective on the labeled part of each color class extends to a
labeling that is injective on every color class, provided every color class has at most `r`
elements. Unlabeled intervals of Theorem 4.1 of arXiv:1806.02484 are labeled this way. -/
theorem exists_classInjective_extension {r : ℕ} {V κ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq κ] (C : V → κ) (hC : ∀ v, (univ.filter fun w ↦ C w = C v).card ≤ r)
    (A : Set V) (L : V → Fin r) (hL : ∀ v ∈ A, ∀ w ∈ A, C v = C w → L v = L w → v = w) :
    ∃ T : V → Fin r, (∀ v ∈ A, T v = L v) ∧ ∀ v w, C v = C w → T v = T w → v = w := by
  classical
  suffices h : ∀ (U : Finset V) (L : V → Fin r),
      (∀ v w, v ∉ U → w ∉ U → C v = C w → L v = L w → v = w) →
      ∃ T : V → Fin r, (∀ v, v ∉ U → T v = L v) ∧
        ∀ v w, C v = C w → T v = T w → v = w by
    obtain ⟨T, hT, hinj⟩ := h (univ.filter fun v ↦ v ∉ A) L (by
      intro v w hv hw
      simp only [mem_filter, Finset.mem_univ, true_and, not_not] at hv hw
      exact hL v hv w hw)
    exact ⟨T, fun v hv ↦ hT v (by simpa using hv), hinj⟩
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro L hL
    exact ⟨L, fun _ _ ↦ rfl, fun v w ↦ hL v w (Finset.notMem_empty v) (Finset.notMem_empty w)⟩
  | insert a U ha ih =>
    intro L hL
    set S := univ.filter fun w ↦ w ∉ insert a U ∧ C w = C a with hSdef
    have hS : S.card < r := by
      have hsub : S ⊂ univ.filter fun w ↦ C w = C a := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, by simp, by simp [S]⟩
        intro w hw
        simp only [S, mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.2
      exact lt_of_lt_of_le (Finset.card_lt_card hsub) (hC a)
    obtain ⟨x, hx⟩ : ∃ x : Fin r, x ∉ S.image L := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (fun x (_ : x ∈ (univ : Finset (Fin r))) ↦ h x)
      have h2 := Finset.card_image_le (s := S) (f := L)
      simp only [card_univ, Fintype.card_fin] at h1
      omega
    obtain ⟨T, hT, hinj⟩ := ih (Function.update L a x) (by
      intro v w hv hw hc hl
      by_cases hva : v = a <;> by_cases hwa : w = a
      · rw [hva, hwa]
      · exfalso
        subst hva
        rw [Function.update_self, Function.update_of_ne hwa] at hl
        exact hx (Finset.mem_image.mpr ⟨w, by simp [S, hw, hwa, hc.symm], hl.symm⟩)
      · exfalso
        subst hwa
        rw [Function.update_self, Function.update_of_ne hva] at hl
        exact hx (Finset.mem_image.mpr ⟨v, by simp [S, hv, hva, hc], hl⟩)
      · rw [Function.update_of_ne hva, Function.update_of_ne hwa] at hl
        exact hL v w (by simp [hva, hv]) (by simp [hwa, hw]) hc hl)
    refine ⟨T, fun v hv ↦ ?_, hinj⟩
    have hva : v ≠ a := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    rw [hT v (fun h ↦ hv (Finset.mem_insert_of_mem h)), Function.update_of_ne hva]

/-- A function with prescribed fiber sizes exists when the sizes add up to the cardinality of the
domain. -/
theorem exists_fun_card_fiber {A κ : Type*} [Fintype A] [Fintype κ] [DecidableEq κ]
    (q : κ → ℕ) (hq : ∑ a, q a = Fintype.card A) :
    ∃ g : A → κ, ∀ a, (univ.filter fun x ↦ g x = a).card = q a := by
  classical
  have hc : Fintype.card A = Fintype.card (Σ a, Fin (q a)) := by simp [hq]
  let E := Fintype.equivOfCardEq hc
  refine ⟨fun x ↦ (E x).1, fun a ↦ ?_⟩
  have h1 : (univ.filter fun x ↦ (E x).1 = a).card =
      (univ.filter fun p : Σ a, Fin (q a) ↦ p.1 = a).card :=
    Finset.card_equiv E (by simp)
  have h2 : (univ.filter fun p : Σ a, Fin (q a) ↦ p.1 = a) =
      (univ : Finset (Fin (q a))).map ⟨Sigma.mk a, sigma_mk_injective⟩ := by
    ext ⟨b, y⟩
    simp only [mem_filter, Finset.mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro rfl
      exact ⟨y, rfl⟩
    · rintro ⟨z, hz⟩
      exact (Sigma.mk.inj_iff.mp hz).1.symm
  rw [h1, h2, card_map, card_univ, Fintype.card_fin]

/-- A coloring of part of a finite set extends to a coloring with prescribed fiber sizes, provided
the sizes are large enough and add up to the cardinality. This pads the color classes in the
proof of Lemma 4.4 of arXiv:1806.02484. -/
theorem exists_extension_card_fiber {V κ : Type*} [Fintype V] [Fintype κ] [DecidableEq κ]
    (P : V → Prop) [DecidablePred P] (c : {v // P v} → κ) (q : κ → ℕ)
    (hc : ∀ a, (univ.filter fun x ↦ c x = a).card ≤ q a) (hq : ∑ a, q a = Fintype.card V) :
    ∃ C : V → κ, (∀ v (h : P v), C v = c ⟨v, h⟩) ∧
      ∀ a, (univ.filter fun v ↦ C v = a).card = q a := by
  classical
  have hsum : ∑ a, (univ.filter fun x ↦ c x = a).card = Fintype.card {v // P v} := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (c x)), card_univ]
  have hV : Fintype.card {v // P v} + Fintype.card {v // ¬ P v} = Fintype.card V :=
    Fintype.card_subtype_compl P ▸ by
      have := Fintype.card_subtype_le P
      omega
  obtain ⟨g, hg⟩ := exists_fun_card_fiber (A := {v // ¬ P v})
    (fun a ↦ q a - (univ.filter fun x ↦ c x = a).card) (by
      rw [Finset.sum_tsub_distrib _ (fun a _ ↦ hc a), hq, hsum]
      omega)
  refine ⟨fun v ↦ if h : P v then c ⟨v, h⟩ else g ⟨v, h⟩, fun v h ↦ by simp [h], fun a ↦ ?_⟩
  rw [← Finset.card_filter_add_card_filter_not (s := univ.filter fun v ↦
    (if h : P v then c ⟨v, h⟩ else g ⟨v, h⟩) = a) P]
  have e1 : ((univ.filter fun v ↦ (if h : P v then c ⟨v, h⟩ else g ⟨v, h⟩) = a).filter P).card =
      (univ.filter fun x ↦ c x = a).card := by
    refine (Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_).symm
    · intro x hx
      simp only [mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by simp [x.2, hx], x.2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro v hv
      simp only [mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv.2⟩, by simpa [hv.2] using hv.1, rfl⟩
  have e2 : ((univ.filter fun v ↦ (if h : P v then c ⟨v, h⟩ else g ⟨v, h⟩) = a).filter
      (fun v ↦ ¬ P v)).card = (univ.filter fun x ↦ g x = a).card := by
    refine (Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_).symm
    · intro x hx
      simp only [mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨by simp [x.2, hx], x.2⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro v hv
      simp only [mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv.2⟩, by simpa [hv.2] using hv.1, rfl⟩
  rw [e1, e2, hg a]
  have := hc a
  omega

end TopComb.Necklace
