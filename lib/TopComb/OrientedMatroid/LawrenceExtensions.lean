module

public import TopComb.OrientedMatroid.FaceSets

/-!
# Lawrence extensions of oriented matroids

Let `M` be an oriented matroid on `E` and let `j : F → E`. The oriented matroid
`M.addOpposites j` on `E ⊕ F` has for every `f : F` an additional element opposite to `j f`. The
*Lawrence extension* `M.lawrence j` is defined by the same step for the dual oriented matroid: the
dual of `M.lawrence j` is `M.dual.addOpposites j`. In a vector configuration this replaces every
vector `v (j f)` by the two vectors `v (j f) + e f` and `v (j f) + 2 • e f`, where the vectors `e f`
are additional coordinate vectors (`TopComb.Polytopes.ofVectors_lawrenceLift`). For `j = id` all
elements are doubled; the result is the *Lawrence oriented matroid* of `M`.

## Main definitions

* `OrientedMatroid.addOpposites M j`: `M` with elements opposite to the elements `j f`.
* `OrientedMatroid.lawrence M j`: the Lawrence extension.

## Main results

* `OrientedMatroid.mem_covectors_lawrence`, `OrientedMatroid.isFaceSet_lawrence_iff`: the covectors
  and the face sets of the Lawrence oriented matroid in terms of the covectors of `M`.
* `OrientedMatroid.eq_lawrence_of_isFaceSet_iff`: **rigidity**: an oriented matroid with the same
  face sets as the Lawrence oriented matroid of `M` is equal to it.
* `OrientedMatroid.isFaceSet_lawrence_iff_iff`: two Lawrence oriented matroids have the same face
  sets if and only if `M` and `M'` are equal.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.6.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999, Section 9.3.
-/

@[expose] public section

namespace TopComb.OrientedMatroid

open SignVector Sum

variable {E F : Type*} {M M' : OrientedMatroid E} {X : E → SignType}

/-! ### Opposite elements -/

private theorem comp_neg_aux : ∀ a b : SignType,
    (if -a = 0 then -b else -a) = -(if a = 0 then b else a) := by decide

private theorem sep_neg_aux : ∀ a b : SignType, (a ≠ 0 ∧ a = -b) ↔ (-a ≠ 0 ∧ -a = - -b) := by
  decide

/-- The oriented matroid on `E ⊕ F` with the covectors `(X, -(X ∘ j))` for the covectors `X` of `M`:
for every `f : F` an element opposite to `j f` is added. -/
def addOpposites (M : OrientedMatroid E) (j : F → E) : OrientedMatroid (E ⊕ F) where
  covectors := (fun X => Sum.elim X (-(X ∘ j))) '' M.covectors
  zero_mem := ⟨0, M.zero_mem, by ext (e | f) <;> simp⟩
  neg_mem := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨-X, M.neg_mem hX, by ext (e | f) <;> simp⟩
  comp_mem := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
    refine ⟨X ∘ₛ Y, M.comp_mem hX hY, ?_⟩
    ext1 (e | f)
    · rfl
    · exact (comp_neg_aux _ _).symm
  elim := by
    rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ e he
    have key : ∀ e' : E, (∀ f, e = inr f → j f = e') → (∀ e'', e = inl e'' → e'' = e') →
        ∃ Z ∈ M.covectors, Z e' = 0 ∧ ∀ f ∉ sep X Y, Z f = (X ∘ₛ Y) f := by
      intro e' h1 h2
      refine M.elim hX hY ?_
      rcases e with e | f
      · exact h2 e rfl ▸ he
      · exact h1 f rfl ▸ (sep_neg_aux _ _).2 he
    obtain ⟨Z, hZ, h0, h1⟩ := key (Sum.elim id j e) (by rintro f rfl; rfl) (by rintro f rfl; rfl)
    refine ⟨_, ⟨Z, hZ, rfl⟩, ?_, ?_⟩
    · rcases e with e | f
      · exact h0
      · exact (congrArg Neg.neg h0).trans (by decide)
    · rintro (a | a) ha
      · exact h1 a ha
      · refine (congrArg Neg.neg (h1 (j a) fun h => ha ((sep_neg_aux _ _).1 h))).trans ?_
        exact (comp_neg_aux _ _).symm

theorem mem_covectors_addOpposites {j : F → E} {Z : E ⊕ F → SignType} :
    Z ∈ (M.addOpposites j).covectors ↔ ∃ X ∈ M.covectors, Sum.elim X (-(X ∘ j)) = Z := Iff.rfl

/-- Opposite vectors in a configuration. -/
theorem ofVectors_addOpposites {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup V] [Module K V] [Finite E] [Finite F] (v : E → V) (j : F → E) :
    ofVectors K (Sum.elim v fun f => -v (j f)) = (ofVectors K v).addOpposites j := by
  ext Z
  rw [mem_covectors_ofVectors, mem_covectors_addOpposites]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun e => SignType.sign (φ (v e)), ⟨φ, fun _ => rfl⟩, ?_⟩
    ext1 (e | f)
    · exact hφ (inl e)
    · rw [← hφ (inr f), Sum.elim_inr, Sum.elim_inr, map_neg, Left.sign_neg]
      rfl
  · rintro ⟨X, ⟨φ, hφ⟩, rfl⟩
    refine ⟨φ, ?_⟩
    rintro (e | f)
    · exact hφ e
    · rw [Sum.elim_inr, Sum.elim_inr, map_neg, Left.sign_neg, hφ]
      rfl

/-- The deletion of the added elements. -/
theorem restrict_inl_addOpposites (M : OrientedMatroid E) (j : F → E) :
    (M.addOpposites j).restrict inl = M := by
  ext X
  rw [mem_covectors_restrict]
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact hX
  · exact fun hX => ⟨_, ⟨X, hX, rfl⟩, rfl⟩

theorem addOpposites_injective (j : F → E) :
    Function.Injective fun M : OrientedMatroid E => M.addOpposites j := fun M M' h => by
  rw [← restrict_inl_addOpposites M j, ← restrict_inl_addOpposites M' j]
  exact congrArg (·.restrict inl) h

/-- An oriented matroid on `E ⊕ F` in which the elements `f : F` are opposite to elements `j f` of
`E` is of the form `addOpposites`. -/
theorem eq_addOpposites_of_forall {N : OrientedMatroid (E ⊕ F)} {j : F → E}
    (h : ∀ X ∈ N.covectors, ∀ f, X (inr f) = -X (inl (j f))) :
    N = (N.restrict inl).addOpposites j := by
  have key : ∀ X ∈ N.covectors, Sum.elim (X ∘ inl) (-((X ∘ inl) ∘ j)) = X := fun X hX => by
    ext1 (e | f)
    · rfl
    · exact (h X hX f).symm
  ext Z
  constructor
  · exact fun hZ => ⟨Z ∘ inl, ⟨Z, hZ, rfl⟩, key Z hZ⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact (key X hX).symm ▸ hX

/-! ### The vectors of a doubled oriented matroid -/

private theorem mul_aux : ∀ x a b y : SignType,
    ((a = b ∧ a ≠ 0) ∨ y = if a = 0 then -b else a) → (x * a = 1 ∨ -x * b = 1 →
      x * y = 1 ∨ (x * a = -1 ∨ -x * b = -1)) ∧ (x * a = -1 ∨ -x * b = -1 →
      x * y = -1 ∨ (x * a = 1 ∨ -x * b = 1)) ∧ (x * y = 1 → x * a = 1 ∨ -x * b = 1) ∧
      (x * y = -1 → x * a = -1 ∨ -x * b = -1) := by decide

private theorem mul_aux' : ∀ x a b : SignType, ¬(a = b ∧ a ≠ 0) → ∀ s, s ≠ 0 →
    (x * (if a = 0 then -b else a) = s ↔ x * a = s ∨ -x * b = s) := by decide

private theorem mul_aux'' : ∀ x a b : SignType, a = b → (x * a = 1 ↔ -x * b = -1) ∧
    (x * a = -1 ↔ -x * b = 1) := by decide

/-- **The vectors of a doubled oriented matroid**: the restrictions `(A, B)` to the two copies of
`E` belong to a vector if and only if there is a vector `Y` of `M` that has at `e` the sign of the
difference of `A` and `B`, unless both are equal and different from zero. -/
theorem mem_vectors_addOpposites_id [Finite E] {Z : E ⊕ E → SignType} :
    Z ∈ (M.addOpposites id).vectors ↔ ∃ Y ∈ M.vectors, ∀ e,
      (Z (inl e) = Z (inr e) ∧ Z (inl e) ≠ 0) ∨
        Y e = if Z (inl e) = 0 then -Z (inr e) else Z (inl e) := by
  rw [mem_vectors]
  constructor
  · intro h
    let P : Set E := {e | Z (inl e) = Z (inr e) ∧ Z (inl e) ≠ 0}
    obtain ⟨Y, hY, hYe⟩ := M.strongElim_covectors.exists_orthogonal_extension
      (Y := fun e => if Z (inl e) = 0 then -Z (inr e) else Z (inl e)) P.toFinite fun X hX hP => by
        have h1 := h _ ⟨X, hX, rfl⟩
        have h2 : ∀ s : SignType, s ≠ 0 →
            ((∃ e, X e * (if Z (inl e) = 0 then -Z (inr e) else Z (inl e)) = s) ↔
              ∃ e, Sum.elim X (-(X ∘ id)) e * Z e = s) := by
          intro s hs
          rw [Sum.exists, ← exists_or]
          refine exists_congr fun e => ?_
          by_cases he : e ∈ P
          · simp only [hP e he, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Function.comp_apply, id,
              zero_mul, neg_zero, or_self]
          · exact mul_aux' _ _ _ he s hs
        rwa [Orth, h2 1 (by decide), h2 (-1) (by decide)]
    exact ⟨Y, hY, fun e => or_iff_not_imp_left.2 fun he => hYe e he⟩
  · rintro ⟨Y, hY, hYe⟩ _ ⟨X, hX, rfl⟩
    have h1 : X ⟂ₛ Y := hY X hX
    rw [Orth, Sum.exists, Sum.exists, ← exists_or, ← exists_or]
    rw [Orth] at h1
    constructor
    · rintro ⟨e, he⟩
      rcases (mul_aux (X e) _ _ _ (hYe e)).1 he with h | h
      · obtain ⟨f, hf⟩ := h1.1 ⟨e, h⟩
        exact ⟨f, (mul_aux (X f) _ _ _ (hYe f)).2.2.2 hf⟩
      · exact ⟨e, h⟩
    · rintro ⟨e, he⟩
      rcases (mul_aux (X e) _ _ _ (hYe e)).2.1 he with h | h
      · obtain ⟨f, hf⟩ := h1.2 ⟨e, h⟩
        exact ⟨f, (mul_aux (X f) _ _ _ (hYe f)).2.2.1 hf⟩
      · exact ⟨e, h⟩

/-! ### Lawrence extensions -/

/-- **The Lawrence extension** of `M` at the elements `j f` (G. M. Ziegler, *Lectures on Polytopes*,
Theorem and Definition 6.26): the dual of `M.lawrence j` is the dual of `M` together with an element
opposite to `j f` for every `f : F`. For `j = id` this is the Lawrence oriented matroid of `M`. -/
def lawrence [Finite E] [Finite F] (M : OrientedMatroid E) (j : F → E) : OrientedMatroid (E ⊕ F) :=
  (M.dual.addOpposites j).dual

variable [Finite E]

@[simp]
theorem dual_lawrence [Finite F] (M : OrientedMatroid E) (j : F → E) :
    (M.lawrence j).dual = M.dual.addOpposites j := dual_dual _

theorem lawrence_injective [Finite F] (j : F → E) :
    Function.Injective fun M : OrientedMatroid E => M.lawrence j := fun M M' h => by
  have h1 := congrArg dual h
  simp only [dual_lawrence] at h1
  rw [← M.dual_dual, ← M'.dual_dual, addOpposites_injective j h1]

/-- **The covectors of the Lawrence oriented matroid**: `Z` is a covector if and only if there is a
covector `X` of `M` with `X e = Z e⁺` or, for `Z e⁺ = 0`, `X e = -Z e⁻`, for all elements `e` for
which the signs `Z e⁺` and `Z e⁻` are not equal or both zero. -/
theorem mem_covectors_lawrence {Z : E ⊕ E → SignType} :
    Z ∈ (M.lawrence id).covectors ↔ ∃ X ∈ M.covectors, ∀ e,
      (Z (inl e) = Z (inr e) ∧ Z (inl e) ≠ 0) ∨
        X e = if Z (inl e) = 0 then -Z (inr e) else Z (inl e) := by
  rw [lawrence, covectors_dual, mem_vectors_addOpposites_id, vectors_dual]

/-- **The face sets of the Lawrence oriented matroid** are given by the signed covectors `X` of `M`:
`J` is a face set if and only if for some `X` and all `e` the following holds. If `J` contains both
copies of `e`, then `X e = 0`; if it contains only the second copy, then `X e = 1`; if it contains
only the first copy, then `X e = -1`. -/
theorem isFaceSet_lawrence_iff {J : Set (E ⊕ E)} :
    (M.lawrence id).IsFaceSet J ↔ ∃ X ∈ M.covectors, ∀ e,
      (inl e ∈ J → inr e ∈ J → X e = 0) ∧ (inl e ∉ J → inr e ∈ J → X e = 1) ∧
        (inl e ∈ J → inr e ∉ J → X e = -1) := by
  classical
  rw [isFaceSet_iff_indicator, mem_covectors_lawrence]
  refine exists_congr fun X => and_congr_right fun _ => forall_congr' fun e => ?_
  by_cases h1 : inl e ∈ J <;> by_cases h2 : inr e ∈ J <;> simp [h1, h2]

/-- The Lawrence oriented matroid is acyclic. -/
theorem isAcyclic_lawrence (M : OrientedMatroid E) : (M.lawrence id).IsAcyclic := by
  rw [← isFaceSet_empty_iff, isFaceSet_lawrence_iff]
  exact ⟨0, M.zero_mem, fun e => by simp⟩

/-- An element of the Lawrence oriented matroid is a face set if and only if the corresponding
element of `M` is not a loop. -/
theorem isFaceSet_lawrence_singleton_iff {a : E ⊕ E} :
    (M.lawrence id).IsFaceSet {a} ↔ ∃ X ∈ M.covectors, X (Sum.elim id id a) ≠ 0 := by
  have hs : ∀ s : SignType, s ≠ 0 → s = 1 ∨ s = -1 := by decide
  have key : ∀ (e : E) (s : SignType), s = 1 ∨ s = -1 → (∃ X ∈ M.covectors, X e ≠ 0) →
      ∃ X ∈ M.covectors, X e = s := by
    rintro e s hs' ⟨X, hX, h⟩
    rcases hs _ h with h | h <;> rcases hs' with rfl | rfl
    · exact ⟨X, hX, h⟩
    · exact ⟨-X, M.neg_mem hX, congrArg Neg.neg h⟩
    · exact ⟨-X, M.neg_mem hX, congrArg Neg.neg h⟩
    · exact ⟨X, hX, h⟩
  rw [isFaceSet_lawrence_iff]
  constructor
  · rintro ⟨X, hX, h⟩
    refine ⟨X, hX, ?_⟩
    rcases a with e | e
    · exact ((h e).2.2 rfl (by simp)).symm ▸ (by decide)
    · exact ((h e).2.1 (by simp) rfl).symm ▸ (by decide)
  · intro h
    rcases a with e | e
    · obtain ⟨X, hX, h1⟩ := key e (-1) (Or.inr rfl) h
      refine ⟨X, hX, fun e' => ⟨by simp, by simp, ?_⟩⟩
      simp only [Set.mem_singleton_iff, inl.injEq]
      rintro rfl -
      exact h1
    · obtain ⟨X, hX, h1⟩ := key e 1 (Or.inl rfl) h
      refine ⟨X, hX, fun e' => ⟨by simp, ?_, by simp⟩⟩
      simp only [Set.mem_singleton_iff, inr.injEq]
      rintro - rfl
      exact h1

/-! ### Rigidity -/

private theorem opposite_aux : ∀ a b : SignType,
    ((a = 1 ∨ b = 1) ↔ (a = -1 ∨ b = -1)) → b = -a := by decide

private theorem one_aux : ∀ a : SignType, 0 ≤ a → a ≠ 0 → a = 1 := by decide

/-- **Rigidity of Lawrence oriented matroids** (G. M. Ziegler, *Lectures on Polytopes*, Theorem
6.27): an oriented matroid with the same face sets as the Lawrence oriented matroid of `M` is equal
to it. In the dual, the pairs of opposite elements are nonnegative vectors, and so every vector of
`M.dual` belongs to a nonnegative vector of `M.dual.addOpposites id`. -/
theorem eq_lawrence_of_isFaceSet_iff {N : OrientedMatroid (E ⊕ E)}
    (h : ∀ J, N.IsFaceSet J ↔ (M.lawrence id).IsFaceSet J) : N = M.lawrence id := by
  classical
  -- the pairs are complements of face sets
  have h1 : ∀ X ∈ N.dual.covectors, ∀ e, X (inr e) = -X (inl (id e)) := by
    intro X hX e
    have h2 : N.IsFaceSet {inl e, inr e}ᶜ := by
      rw [h, isFaceSet_lawrence_iff]
      refine ⟨0, M.zero_mem, fun e' => ?_⟩
      by_cases he : e' = e <;> simp [he]
    obtain ⟨Y, hY, h0, hz⟩ := h2
    have hY1 : ∀ a, a = inl e ∨ a = inr e → Y a = 1 := fun a ha =>
      one_aux _ (h0 a) fun h => (hz.le h : a ∉ _) ha
    have h3 := hX _ hY
    refine opposite_aux _ _ ?_
    rw [Orth] at h3
    have h4 : ∀ s : SignType, s ≠ 0 →
        ((∃ a, Y a * X a = s) ↔ X (inl e) = s ∨ X (inr e) = s) := by
      intro s hs
      constructor
      · rintro ⟨a, ha⟩
        by_cases h5 : a = inl e ∨ a = inr e
        · rw [hY1 a h5, one_mul] at ha
          rcases h5 with rfl | rfl
          exacts [Or.inl ha, Or.inr ha]
        · rw [show Y a = 0 from hz.ge h5, zero_mul] at ha
          exact absurd ha.symm hs
      · rintro (h5 | h5)
        · exact ⟨inl e, by rw [hY1 _ (Or.inl rfl), one_mul, h5]⟩
        · exact ⟨inr e, by rw [hY1 _ (Or.inr rfl), one_mul, h5]⟩
    rwa [h4 1 (by decide), h4 (-1) (by decide)] at h3
  have h2 := eq_addOpposites_of_forall h1
  have h3 : N = (N.dual.restrict inl).dual.lawrence id := by
    rw [lawrence, dual_dual, ← h2, dual_dual]
  -- the face sets determine the covectors
  have h4 : ∀ M₁ M₂ : OrientedMatroid E,
      (∀ J, (M₁.lawrence id).IsFaceSet J ↔ (M₂.lawrence id).IsFaceSet J) →
        M₁.covectors ⊆ M₂.covectors := by
    intro M₁ M₂ h12 X hX
    let J : Set (E ⊕ E) := {a | Sum.elim (fun e => X e ≠ 1) (fun e => X e ≠ -1) a}
    have hJ : (M₁.lawrence id).IsFaceSet J := by
      refine isFaceSet_lawrence_iff.2 ⟨X, hX, fun e => ?_⟩
      simp only [J, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr]
      generalize X e = s
      revert s
      decide
    obtain ⟨Y, hY, h5⟩ := isFaceSet_lawrence_iff.1 ((h12 J).1 hJ)
    have h6 : Y = X := by
      funext e
      have h7 := h5 e
      simp only [J, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at h7
      revert h7
      generalize X e = s
      generalize Y e = t
      revert s t
      decide
    exact h6 ▸ hY
  have h5 : (N.dual.restrict inl).dual = M := OrientedMatroid.ext
    (Set.Subset.antisymm (h4 _ _ fun J => h3 ▸ h J) (h4 _ _ fun J => (h3 ▸ h J).symm))
  rw [h3, h5]

/-- Two Lawrence oriented matroids have the same face sets if and only if they come from the same
oriented matroid. -/
theorem isFaceSet_lawrence_iff_iff :
    (∀ J, (M.lawrence id).IsFaceSet J ↔ (M'.lawrence id).IsFaceSet J) ↔ M = M' :=
  ⟨fun h => lawrence_injective id (eq_lawrence_of_isFaceSet_iff h), fun h _ => h ▸ Iff.rfl⟩

end TopComb.OrientedMatroid
