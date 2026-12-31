import RandomThresholds.OverlapAsymptotics
import Mathlib.Data.Fintype.Quotient

open Finset
open scoped BigOperators
noncomputable section

namespace RandomThresholds.IdentificationPatterns

variable {V W : Type*}

/-- A quotient class assignment is equivalent to a map on the slots
    with precisely the chosen equality pattern (no additional collisions). -/
def exactPatternEquiv (s : Setoid V) :
    {f : V → W // ∀ x y, f x = f y ↔ s.r x y} ≃ ((Quotient s) ↪ W) where
  toFun f :=
    ⟨Quotient.lift f.1 (fun x y h => (f.2 x y).mpr h), by
      intro x y h
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound ((f.2 _ _).mp h)⟩
  invFun g :=
    ⟨fun x => g (Quotient.mk s x), fun x y => ⟨
      fun h => Quotient.exact (g.injective h),
      fun h => congrArg g (Quotient.sound h)⟩⟩
  left_inv f := by apply Subtype.ext; funext x; rfl
  right_inv g := by
    ext x
    induction x using Quotient.inductionOn
    rfl

/-- There are only finitely many identification patterns for a fixed
    finite template, independent of the size of the label pool. -/
instance finiteSetoids [Finite V] : Finite (Setoid V) :=
  Finite.of_injective (fun s : Setoid V => s.r) (by
    intro s t h
    cases s
    cases t
    congr)

/-- Exact collision-pattern multiplicity for a finite pool. -/
theorem pattern_card [Fintype V] [Fintype W] (s : Setoid V) [Fintype (Quotient s)]
    [Fintype {f : V → W // ∀ x y, f x = f y ↔ s.r x y}] :
    Fintype.card {f : V → W // ∀ x y, f x = f y ↔ s.r x y} =
      (Fintype.card W).descFactorial (Fintype.card (Quotient s)) := by
  rw [Fintype.card_congr (exactPatternEquiv s), Fintype.card_embedding_eq]

/-- A distinct test is an unordered pair of classes. Injective labelling
    preserves the cardinality of the class test set; in particular all
    repeated actual tests are counted once. -/
theorem tests_card [DecidableEq (Sym2 W)] {s : Setoid V}
    [DecidableEq (Sym2 (Quotient s))] (g : Quotient s ↪ W)
    (E : Finset (Sym2 (Quotient s))) :
    (E.image (Sym2.map g)).card = E.card :=
  card_image_of_injective E (Sym2.map.injective g.injective)

/-- Passing from template tests to tests on the labelled graph factors
    through quotient classes exactly, including any collapsed repeats. -/
theorem tests_factor [DecidableEq (Sym2 W)] {s : Setoid V}
    [DecidableEq (Sym2 (Quotient s))] (g : Quotient s ↪ W)
    (T : Finset (Sym2 V)) :
    (T.image (Sym2.map (fun x => g (Quotient.mk s x)))).card =
      (T.image (Sym2.map (Quotient.mk s))).card := by
  rw [← tests_card g (T.image (Sym2.map (Quotient.mk s))), image_image]
  rw [← Sym2.map_comp]
  rfl


section Rooted

variable {R Q X : Type*}

/-- Fixed roots are labelled on a disjoint summand, not counted as new
    independent choices. Free class embeddings are exactly the remaining
    injections into the unrooted pool. -/
def rootedExtension (r : R ↪ Q)
    (g : {q : Q // q ∉ Set.range r} ↪ X) : Q ↪ (R ⊕ X) := by
  classical
  let f : Q → R ⊕ X := fun q =>
    if h : q ∈ Set.range r then Sum.inl (Classical.choose h)
      else Sum.inr (g ⟨q,h⟩)
  refine ⟨f,?_⟩
  intro q q' h
  change (if h : q ∈ Set.range r then Sum.inl (Classical.choose h)
      else Sum.inr (g ⟨q,h⟩)) = (if h : q' ∈ Set.range r then Sum.inl (Classical.choose h)
      else Sum.inr (g ⟨q',h⟩)) at h
  by_cases hq : q ∈ Set.range r <;> by_cases hq' : q' ∈ Set.range r
  · rw [dite_eq_left hq, dite_eq_left hq'] at h
    have hc := Sum.inl.inj h
    exact (Classical.choose_spec hq).symm.trans ((congrArg r hc).trans (Classical.choose_spec hq'))
  · rw [dite_eq_left hq, dite_eq_right hq'] at h
    contradiction
  · rw [dite_eq_right hq, dite_eq_left hq'] at h
    contradiction
  · rw [dite_eq_right hq, dite_eq_right hq'] at h
    exact congrArg Subtype.val (g.injective (Sum.inr.inj h))

theorem rootedExtension_root (r : R ↪ Q)
    (g : {q : Q // q ∉ Set.range r} ↪ X) (u : R) :
    rootedExtension r g (r u) = Sum.inl u := by
  classical
  have h : r u ∈ Set.range r := ⟨u,rfl⟩
  change (if h : r u ∈ Set.range r then Sum.inl (Classical.choose h)
    else Sum.inr (g ⟨r u,h⟩)) = Sum.inl u
  rw [dite_eq_left h]
  exact congrArg Sum.inl (r.injective (Classical.choose_spec h))

theorem rootedExtension_free (r : R ↪ Q)
    (g : {q : Q // q ∉ Set.range r} ↪ X) (q : {q : Q // q ∉ Set.range r}) :
    rootedExtension r g q = Sum.inr (g q) := by
  classical
  change (if h : (q : Q) ∈ Set.range r then Sum.inl (Classical.choose h)
    else Sum.inr (g ⟨q,h⟩)) = Sum.inr (g q)
  rw [dite_eq_right q.property]

/-- The inverse labels every nonroot class by its necessarily nonroot
    image. Injectivity rules out an image in the fixed-root summand. -/
def rootedRestriction (r : R ↪ Q) (f : Q ↪ (R ⊕ X))
    (hf : ∀ u, f (r u) = Sum.inl u) : {q : Q // q ∉ Set.range r} ↪ X := by
  classical
  have hx (q : {q : Q // q ∉ Set.range r}) : ∃ x : X, f q = Sum.inr x := by
    cases h : f q with
    | inl u => exact False.elim (q.property ⟨u, f.injective ((hf u).trans h.symm)⟩)
    | inr x => exact ⟨x,rfl⟩
  refine ⟨fun q => Classical.choose (hx q),?_⟩
  intro q q' h
  apply Subtype.ext
  apply f.injective
  exact (Classical.choose_spec (hx q)).trans ((congrArg Sum.inr h).trans (Classical.choose_spec (hx q')).symm)

theorem rootedRestriction_image (r : R ↪ Q) (f : Q ↪ (R ⊕ X))
    (hf : ∀ u, f (r u) = Sum.inl u) (q : {q : Q // q ∉ Set.range r}) :
    Sum.inr (rootedRestriction r f hf q) = f q := by
  classical
  unfold rootedRestriction
  have hx : ∃ x : X, f q = Sum.inr x := by
    cases h : f q with
    | inl u => exact False.elim (q.property ⟨u, f.injective ((hf u).trans h.symm)⟩)
    | inr x => exact ⟨x,rfl⟩
  change Sum.inr (Classical.choose hx) = f q
  exact (Classical.choose_spec hx).symm

def rootedEmbeddingEquiv (r : R ↪ Q) :
    {f : Q ↪ (R ⊕ X) // ∀ u, f (r u) = Sum.inl u} ≃
      ({q : Q // q ∉ Set.range r} ↪ X) where
  toFun f := rootedRestriction r f.1 f.2
  invFun g := ⟨rootedExtension r g, rootedExtension_root r g⟩
  left_inv f := by
    classical
    apply Subtype.ext
    ext q
    by_cases h : q ∈ Set.range r
    · obtain ⟨u,rfl⟩ := h
      exact (rootedExtension_root r _ u).trans (f.2 u).symm
    · exact (rootedExtension_free r _ ⟨q,h⟩).trans (rootedRestriction_image r f.1 f.2 ⟨q,h⟩)
  right_inv g := by
    ext q
    apply Sum.inr.inj
    exact (rootedRestriction_image r _ _ q).trans (rootedExtension_free r g q)

end Rooted

end RandomThresholds.IdentificationPatterns
