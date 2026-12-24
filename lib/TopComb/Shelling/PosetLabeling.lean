module

public import TopComb.Shelling.LexPoset

/-!
# Criteria for labelings of posets

Let `Q` be a poset and `ℓ : Q → Q → Λ` a labeling of its covering relations. This file has criteria
for the conditions of `TopComb.Shelling.Labeling` that only involve the first steps of chains.

## Main results

* `TopComb.isELLabeling_of_first_step`: a labeling of a finite poset is an EL-labeling if in every
  interval `[x, z]` with `x < z` there is a first step `x ⋖ a` whose label is smaller than those of
  the other first steps and smaller than those of all steps `a ⋖ b ≤ z`, and if no chain that begins
  with another first step has increasing labels.
* `TopComb.prefixCondition_of_injective`: the prefix condition holds if the labels of different
  covering relations `x ⋖ y`, `x ⋖ y'` with the same lower element are different.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 12.2.
-/

@[expose] public section

open CategoryTheory

universe w u

namespace TopComb

open AcyclicCat ArrowChain

variable {Q : Type u} [PartialOrder Q] {Λ : Type w} {ℓ : Q → Q → Λ} {x y z : Q}

/-- The indecomposable arrows of a poset are the covering relations. -/
theorem indecomposable_iff_covBy (f : x ⟶ y) : Indecomposable f ↔ x ⋖ y :=
  indecomposable_homOfLE_iff (leOfHom f)

/-- The chain that begins with the covering relation `x ⋖ y` and continues with `c`. -/
def covCons (h : x ⋖ y) (c : ArrowChain y z) : ArrowChain x z := cons (homOfLE h.le) h.ne c

@[simp]
theorem labels_covCons (h : x ⋖ y) (c : ArrowChain y z) :
    (covCons h c).labels (edgeLabeling ℓ) = ℓ x y :: c.labels (edgeLabeling ℓ) := rfl

@[simp]
theorem objs_covCons (h : x ⋖ y) (c : ArrowChain y z) : (covCons h c).objs = y :: c.objs := rfl

@[simp]
theorem length_covCons (h : x ⋖ y) (c : ArrowChain y z) : (covCons h c).length = c.length + 1 := rfl

@[simp]
theorem covCons_append {w : Q} (h : x ⋖ y) (c : ArrowChain y z) (d : ArrowChain z w) :
    covCons h c ++ d = covCons h (c ++ d) := rfl

@[simp]
theorem isSaturated_covCons (h : x ⋖ y) (c : ArrowChain y z) :
    (covCons h c).IsSaturated ↔ c.IsSaturated :=
  and_iff_right ((indecomposable_iff_covBy _).mpr h)

theorem AcyclicCat.ArrowChain.le (c : ArrowChain x z) : x ≤ z := leOfHom c.comp

/-- A saturated chain between different elements begins with a covering relation. -/
theorem exists_eq_covCons {c : ArrowChain x z} (hc : c.IsSaturated) (h : x ≠ z) :
    ∃ (y : Q) (hy : x ⋖ y) (d : ArrowChain y z), c = covCons hy d ∧ d.IsSaturated := by
  cases c with
  | nil => exact (h rfl).elim
  | cons f hf d => exact ⟨_, (indecomposable_iff_covBy f).mp hc.1, d, rfl, hc.2⟩

/-- Two chains that begin with a covering relation are equal if and only if the first steps and the
rests are equal. -/
theorem covCons_injective {h : x ⋖ y} {h' : x ⋖ y} {c d : ArrowChain y z}
    (e : covCons h c = covCons h' d) : c = d := eq_of_heq (cons.inj e).2.2

theorem eq_of_covCons_eq {y' : Q} {h : x ⋖ y} {h' : x ⋖ y'} {c : ArrowChain y z}
    {d : ArrowChain y' z} (e : covCons h c = covCons h' d) : y = y' := (cons.inj e).1

/-- **EL-labelings and first steps.** Let `ℓ` be a labeling of the covering relations of a finite
poset `Q`. Assume that for all `x < z` there is `a` with `x ⋖ a ≤ z` such that

* `ℓ x a < ℓ a b` for all `b` with `a ⋖ b ≤ z`;
* for all `b ≠ a` with `x ⋖ b ≤ z` the label `ℓ x a` is smaller than `ℓ x b`, and every maximal
  chain from `b` to `z` has a label that is not greater than `ℓ x b`.

Then `ℓ` is an EL-labeling. -/
theorem isELLabeling_of_first_step [Finite Q] [Preorder Λ]
    (h : ∀ ⦃x z : Q⦄, x < z → ∃ a, x ⋖ a ∧ a ≤ z ∧ (∀ b, a ⋖ b → b ≤ z → ℓ x a < ℓ a b) ∧
      ∀ b, x ⋖ b → b ≤ z → b ≠ a → ℓ x a < ℓ x b ∧
        ∀ d : ArrowChain b z, d.IsSaturated → ∃ l ∈ d.labels (edgeLabeling ℓ), ¬ ℓ x b < l) :
    IsELLabeling (edgeLabeling ℓ) := by
  intro x z m
  induction x using WellFoundedGT.induction with
  | ind x ih =>
    by_cases hxz : x = z
    · subst hxz
      exact ⟨.nil x, ⟨trivial, Subsingleton.elim _ _⟩, List.isChain_nil,
        fun d _ _ hne => (hne d.eq_nil).elim⟩
    obtain ⟨a, hxa, haz, h₁, h₂⟩ := h (lt_of_le_of_ne (leOfHom m) hxz)
    obtain ⟨c, ⟨hc, -⟩, hi, hu⟩ := ih a hxa.lt (homOfLE haz)
    refine ⟨covCons hxa c, ⟨(isSaturated_covCons _ _).mpr hc, Subsingleton.elim _ _⟩, ?_, ?_⟩
    · rw [IsIncreasing, labels_covCons]
      cases c with
      | nil => exact List.isChain_singleton _
      | cons f hf c =>
        exact List.isChain_cons_cons.mpr
          ⟨h₁ _ ((indecomposable_iff_covBy f).mp hc.1) c.le, hi⟩
    · intro d hd _ hne
      obtain ⟨b, hxb, d, rfl, hd'⟩ := exists_eq_covCons hd hxz
      rw [IsIncreasing, labels_covCons, labels_covCons, lexPrec_cons_cons]
      by_cases hba : b = a
      · subst hba
        obtain ⟨h₃, h₄⟩ := hu d hd' (Subsingleton.elim _ _) (by rintro rfl; exact hne rfl)
        exact ⟨fun h' => h₃ h'.tail, Or.inr ⟨rfl, h₄⟩⟩
      · obtain ⟨h₃, h₄⟩ := h₂ b hxb d.le hba
        refine ⟨fun h' => ?_, Or.inl h₃⟩
        obtain ⟨l, hl, hl'⟩ := h₄ d hd'
        exact hl' (List.rel_of_pairwise_cons (List.isChain_iff_pairwise.mp h') hl)

/-- The prefix condition holds if different covering relations with the same lower element have
different labels. -/
theorem prefixCondition_of_injective
    (h : ∀ ⦃x y y' : Q⦄, x ⋖ y → x ⋖ y' → ℓ x y = ℓ x y' → y = y') :
    PrefixCondition (edgeLabeling ℓ) := by
  intro x z c d hc hd _ hne hp
  induction c with
  | nil => exact hne d.eq_nil.symm
  | cons f hf c ih =>
    cases d with
    | nil => exact hf (IsAcyclicCat.obj_eq f c.comp)
    | cons g hg d =>
      rw [labels_cons, labels_cons, List.cons_prefix_cons] at hp
      obtain rfl := h ((indecomposable_iff_covBy f).mp hc.1) ((indecomposable_iff_covBy g).mp hd.1)
        hp.1
      obtain rfl : f = g := Subsingleton.elim _ _
      exact ih d hc.2 hd.2 (Subsingleton.elim _ _) (by rintro rfl; exact hne rfl) hp.2

end TopComb
