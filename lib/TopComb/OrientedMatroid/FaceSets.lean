module

public import TopComb.OrientedMatroid.Acyclic
public import TopComb.OrientedMatroid.ConformalDecomposition

/-!
# Face sets of an oriented matroid

A *face set* of an oriented matroid `M` is the zero set of a nonnegative covector. For the oriented
matroid of the vectors `(1, x i)` for points `x i` these are the sets of the points on the faces of
the convex hull (`TopComb.Polytopes.isFaceSet_pointMatroid_iff`); so the face sets with the
inclusion are the combinatorial form of the face lattice of a polytope.

## Main definitions

* `OrientedMatroid.IsFaceSet M J`: `J` is the zero set of a nonnegative covector.
* `OrientedMatroid.IsTotallyCyclic M`: the sign vector with all values `1` is a vector.

## Main results

* `OrientedMatroid.isFaceSet_iff_forall_cocircuits`: the complements of the face sets are the unions
  of the supports of nonnegative cocircuits, and `OrientedMatroid.maximal_isFaceSet_iff`: the
  maximal proper face sets are the zero sets of the nonnegative cocircuits.
* `OrientedMatroid.isFaceSet_contract`, `OrientedMatroid.isFaceSet_restrict`: the face sets of a
  contraction, and of the restriction to a face set.
* `OrientedMatroid.isAcyclic_and_isFaceSet_singleton_iff`: `M` is acyclic and all sets with one
  element are face sets if and only if all circuits have at least two positive elements.
* `OrientedMatroid.isAcyclic_iff_cocircuits`, `OrientedMatroid.isTotallyCyclic_iff_circuits` and
  their variants: descriptions of acyclic and totally cyclic oriented matroids.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Sections 6.1 and 6.4.
* A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, Cambridge
  University Press, 1999.
-/

@[expose] public section

namespace TopComb.OrientedMatroid

open SignVector

variable {E F : Type*} {M : OrientedMatroid E} {J : Set E} {X C : E → SignType} {e : E}

private theorem comp_nonneg_aux : ∀ a b : SignType, 0 ≤ a → 0 ≤ b → 0 ≤ if a = 0 then b else a := by
  decide

private theorem eq_one_aux : ∀ a : SignType, 0 ≤ a → a ≠ 0 → a = 1 := by decide

private theorem nonneg_of_ne : ∀ a : SignType, a ≠ -1 → 0 ≤ a := by decide

private theorem le_one_aux : ∀ a b : SignType, 0 ≤ b → (a ≠ 0 → a = b) → 0 ≤ a := by decide

/-- A sign vector that conforms to a nonnegative one is nonnegative. -/
theorem _root_.TopComb.SignVector.Conforms.nonneg {Y : E → SignType} (h : X ≤ₛ Y)
    (hY : ∀ e, 0 ≤ Y e) (e : E) : 0 ≤ X e := le_one_aux _ _ (hY e) (h e)

/-! ### Face sets -/

/-- A face set of an oriented matroid is the zero set of a nonnegative covector. -/
def IsFaceSet (M : OrientedMatroid E) (J : Set E) : Prop :=
  ∃ X ∈ M.covectors, (∀ e, 0 ≤ X e) ∧ zeros X = J

open Classical in
/-- The set `J` is a face set if and only if the sign vector that is `0` on `J` and `1` elsewhere is
a covector. -/
theorem isFaceSet_iff_indicator :
    M.IsFaceSet J ↔ (fun e => if e ∈ J then 0 else 1 : E → SignType) ∈ M.covectors := by
  constructor
  · rintro ⟨X, hX, h0, rfl⟩
    convert hX using 1
    funext e
    by_cases he : X e = 0
    · rw [ite_eq_left (show e ∈ zeros X from he), he]
    · rw [ite_eq_right (show e ∉ zeros X from he), eq_one_aux _ (h0 e) he]
  · intro h
    refine ⟨_, h, fun e => ?_, Set.ext fun e => ?_⟩
    · split_ifs <;> decide
    · by_cases he : e ∈ J <;> simp [he]

theorem isFaceSet_univ (M : OrientedMatroid E) : M.IsFaceSet Set.univ :=
  ⟨0, M.zero_mem, fun _ => le_rfl, zeros_zero⟩

/-- The empty set is a face set if and only if the oriented matroid is acyclic. -/
theorem isFaceSet_empty_iff : M.IsFaceSet ∅ ↔ M.IsAcyclic := by
  rw [isFaceSet_iff_indicator, IsAcyclic]
  simp only [Set.mem_empty_iff_false, ite_false]
  rfl

theorem IsFaceSet.inter {J' : Set E} (h : M.IsFaceSet J) (h' : M.IsFaceSet J') :
    M.IsFaceSet (J ∩ J') := by
  obtain ⟨X, hX, h0, rfl⟩ := h
  obtain ⟨Y, hY, h0', rfl⟩ := h'
  exact ⟨X ∘ₛ Y, M.comp_mem hX hY, fun e => comp_nonneg_aux _ _ (h0 e) (h0' e), zeros_comp X Y⟩

/-- The zero set of a nonnegative cocircuit is a face set. -/
theorem isFaceSet_zeros (hC : C ∈ M.covectors) (h0 : ∀ e, 0 ≤ C e) : M.IsFaceSet (zeros C) :=
  ⟨C, hC, h0, rfl⟩

/-- **Face sets and cocircuits**: `J` is a face set if and only if every element outside `J` is
positive in a nonnegative cocircuit that vanishes on `J`. So the complements of the face sets are
the unions of the supports of nonnegative cocircuits. -/
theorem isFaceSet_iff_forall_cocircuits [Finite E] : M.IsFaceSet J ↔
    ∀ e ∉ J, ∃ C ∈ M.cocircuits, (∀ f, 0 ≤ C f) ∧ C e = 1 ∧ ∀ f ∈ J, C f = 0 := by
  classical
  constructor
  · rintro ⟨X, hX, h0, rfl⟩ e he
    obtain ⟨C, hC, h1, h2⟩ := exists_cocircuit_conforms hX he
    exact ⟨C, hC, h1.nonneg h0, h2.trans (eq_one_aux _ (h0 e) he), fun f hf => h1.zeros_subset hf⟩
  · intro h
    rw [isFaceSet_iff_indicator]
    obtain ⟨Z, hZ, h1⟩ := exists_mem_eqOn M.zero_mem M.comp_mem
      (X := fun e => if e ∈ J then 0 else 1) Set.finite_univ fun e _ he => by
        have heJ : e ∉ J := fun h => he (ite_eq_left h)
        obtain ⟨C, hC, h1, h2, h3⟩ := h e heJ
        refine ⟨C, hC.1, h2.trans (ite_eq_right heJ).symm, fun f _ => ?_⟩
        by_cases hf : f ∈ J
        · exact Or.inl (h3 f hf)
        · rw [ite_eq_right hf]
          exact or_iff_not_imp_left.2 (eq_one_aux _ (h1 f))
    rwa [← show Z = _ from funext fun e => h1 e trivial]

/-- **The maximal proper face sets** are the zero sets of the nonnegative cocircuits. -/
theorem maximal_isFaceSet_iff [Finite E] :
    Maximal (fun J => M.IsFaceSet J ∧ J ≠ Set.univ) J ↔
      ∃ C ∈ M.cocircuits, (∀ e, 0 ≤ C e) ∧ zeros C = J := by
  constructor
  · rintro ⟨⟨hJ, hne⟩, hmax⟩
    obtain ⟨e, he⟩ := (Set.ne_univ_iff_exists_notMem J).1 hne
    obtain ⟨C, hC, h1, h2, h3⟩ := isFaceSet_iff_forall_cocircuits.1 hJ e he
    refine ⟨C, hC, h1, (hmax ⟨isFaceSet_zeros hC.1 h1, fun h => ?_⟩ h3).antisymm h3⟩
    exact hC.2.1 (zeros_eq_univ_iff.1 h)
  · rintro ⟨C, hC, h1, rfl⟩
    refine ⟨⟨isFaceSet_zeros hC.1 h1, fun h => hC.2.1 (zeros_eq_univ_iff.1 h)⟩, ?_⟩
    rintro _ ⟨⟨X, hX, h0, rfl⟩, hne⟩ hsub
    have h2 : X ≤ₛ C := fun e he => by
      rw [eq_one_aux _ (h0 e) he, eq_one_aux _ (h1 e) fun h => he (hsub h)]
    rw [hC.2.2 X hX (fun h => hne (zeros_eq_univ_iff.2 h)) h2]

/-- A set is a face set if and only if every circuit whose positive elements are in it has all its
elements in it. -/
theorem isFaceSet_iff_forall_circuits [Finite E] : M.IsFaceSet J ↔
    ∀ C ∈ M.circuits, (∀ e, C e = 1 → e ∈ J) → ∀ e, C e ≠ 0 → e ∈ J := by
  classical
  rw [isFaceSet_iff_indicator, mem_covectors_iff_forall_circuits]
  constructor
  · intro h C hC h1 e he
    by_contra heJ
    have h2 : ∃ f, C f * (if f ∈ J then 0 else 1 : SignType) = 1 := by
      refine (h C hC).2 ⟨e, ?_⟩
      dsimp only
      rw [ite_eq_right heJ, mul_one]
      exact (SignType.trichotomy (C e)).resolve_right fun h => h.elim he fun h => heJ (h1 e h)
    obtain ⟨f, hf⟩ := h2
    by_cases hfJ : f ∈ J
    · rw [ite_eq_left hfJ, mul_zero] at hf
      exact absurd hf (by decide)
    · rw [ite_eq_right hfJ, mul_one] at hf
      exact hfJ (h1 f hf)
  · have key : ∀ C : E → SignType, (∃ f, C f * (if f ∈ J then 0 else 1 : SignType) = 1) ↔
        ∃ f, C f = 1 ∧ f ∉ J := by
      intro C
      refine exists_congr fun f => ?_
      by_cases hf : f ∈ J <;> simp [hf]
    have key' : ∀ C : E → SignType, (∃ f, C f * (if f ∈ J then 0 else 1 : SignType) = -1) ↔
        ∃ f, C f = -1 ∧ f ∉ J := by
      intro C
      refine exists_congr fun f => ?_
      by_cases hf : f ∈ J <;> simp [hf]
    intro h C hC
    rw [Orth, key, key']
    constructor
    · rintro ⟨f, hf, hfJ⟩
      by_contra! h1
      refine hfJ (h (-C) (M.dual.neg_mem_cocircuits hC) (fun e he => h1 e ?_) f ?_)
      · rwa [Pi.neg_apply, neg_eq_iff_eq_neg] at he
      · rw [Pi.neg_apply, hf]; decide
    · rintro ⟨f, hf, hfJ⟩
      by_contra! h1
      exact hfJ (h C hC h1 f (by rw [hf]; decide))

/-! ### Minors -/

/-- The face sets of the contraction of `A` belong to the face sets that contain `A`. -/
theorem isFaceSet_contract {A : Set E} {J : Set ↥Aᶜ} :
    (M.contract A).IsFaceSet J ↔ M.IsFaceSet (A ∪ (↑) '' J) := by
  constructor
  · rintro ⟨X, hX, h0, rfl⟩
    obtain ⟨Y, hY, hA, rfl⟩ := mem_covectors_contract.1 hX
    refine ⟨Y, hY, fun e => ?_, Set.ext fun e => ?_⟩
    · by_cases he : e ∈ A
      · exact (hA e he).ge
      · exact h0 ⟨e, he⟩
    · by_cases he : e ∈ A
      · exact iff_of_true (hA e he) (Or.inl he)
      · refine ⟨fun h => Or.inr ⟨⟨e, he⟩, h, rfl⟩, ?_⟩
        rintro (h | ⟨f, hf, rfl⟩)
        exacts [absurd h he, hf]
  · rintro ⟨Y, hY, h0, h1⟩
    refine ⟨_, mem_covectors_contract.2 ⟨Y, hY, fun e he => ?_, rfl⟩, fun e => h0 e,
      Set.ext fun e => ?_⟩
    · exact h1.ge (Or.inl he)
    · refine (Set.ext_iff.1 h1 e).trans ⟨?_, fun h => Or.inr ⟨e, h, rfl⟩⟩
      rintro (h | ⟨f, hf, h⟩)
      exacts [absurd h e.2, Subtype.ext h ▸ hf]

/-- **The face sets of a face**: the face sets of the restriction to a face set `A` are the face
sets of `M` in `A`. -/
theorem isFaceSet_restrict {A : Set E} (hA : M.IsFaceSet A) {J : Set A} :
    (M.restrict ((↑) : A → E)).IsFaceSet J ↔ M.IsFaceSet ((↑) '' J) := by
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, h0, rfl⟩
    obtain ⟨Y, hY, h1, h2⟩ := hA
    have hYA : ∀ e, Y e = 0 ↔ e ∈ A := fun e => Set.ext_iff.1 h2 e
    refine ⟨Y ∘ₛ X, M.comp_mem hY hX, fun e => ?_, Set.ext fun e => ?_⟩
    · by_cases he : e ∈ A
      · rw [comp_of_eq_zero ((hYA e).2 he)]
        exact h0 ⟨e, he⟩
      · rw [comp_of_ne_zero (mt (hYA e).1 he)]
        exact h1 e
    · rw [mem_zeros, comp_eq_zero_iff, hYA]
      constructor
      · exact fun h => ⟨⟨e, h.1⟩, h.2, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f.2, hf⟩
  · rintro ⟨X, hX, h0, h1⟩
    refine ⟨_, ⟨X, hX, rfl⟩, fun e => h0 e, Set.ext fun e => ?_⟩
    exact (Set.ext_iff.1 h1 e).trans (Function.Injective.mem_set_image Subtype.val_injective)

/-! ### Acyclic and totally cyclic oriented matroids -/

section Acyclic

variable [Finite E]

/-- An oriented matroid is acyclic if and only if every element is positive in a nonnegative
cocircuit. -/
theorem isAcyclic_iff_cocircuits :
    M.IsAcyclic ↔ ∀ e, ∃ C ∈ M.cocircuits, (∀ f, 0 ≤ C f) ∧ C e = 1 := by
  rw [← isFaceSet_empty_iff, isFaceSet_iff_forall_cocircuits]
  simp

/-- An oriented matroid is totally cyclic if the sign vector with all values `1` is a vector. -/
def IsTotallyCyclic (M : OrientedMatroid E) : Prop := 1 ∈ M.vectors

theorem isAcyclic_dual_iff : M.dual.IsAcyclic ↔ M.IsTotallyCyclic := Iff.rfl

theorem isTotallyCyclic_dual_iff : M.dual.IsTotallyCyclic ↔ M.IsAcyclic := by
  rw [← isAcyclic_dual_iff, dual_dual]

/-- An oriented matroid is totally cyclic if and only if it has no nonnegative covector different
from zero. -/
theorem isTotallyCyclic_iff_covectors :
    M.IsTotallyCyclic ↔ ∀ X ∈ M.covectors, (∀ e, 0 ≤ X e) → X = 0 := by
  rw [← isAcyclic_dual_iff, isAcyclic_iff_vectors, vectors_dual]

/-- An oriented matroid is totally cyclic if and only if it has no nonnegative cocircuit. -/
theorem isTotallyCyclic_iff_cocircuits :
    M.IsTotallyCyclic ↔ ∀ C ∈ M.cocircuits, ∃ e, C e = -1 := by
  rw [← isAcyclic_dual_iff, isAcyclic_iff_circuits, circuits_dual]

/-- An oriented matroid is totally cyclic if and only if every element is positive in a nonnegative
circuit. -/
theorem isTotallyCyclic_iff_circuits :
    M.IsTotallyCyclic ↔ ∀ e, ∃ C ∈ M.circuits, (∀ f, 0 ≤ C f) ∧ C e = 1 := by
  rw [← isAcyclic_dual_iff, isAcyclic_iff_cocircuits, cocircuits_dual]

/-- **Points in convex position**: an oriented matroid is acyclic and has all sets with one element
as face sets if and only if every circuit has at least two positive elements. -/
theorem isAcyclic_and_isFaceSet_singleton_iff :
    (M.IsAcyclic ∧ ∀ e, M.IsFaceSet {e}) ↔ ∀ C ∈ M.circuits, 2 ≤ {e | C e = 1}.ncard := by
  constructor
  · rintro ⟨h, h1⟩ C hC
    by_contra! hlt
    rw [isAcyclic_iff_circuits] at h
    obtain ⟨e, he⟩ := h (-C) (M.dual.neg_mem_cocircuits hC)
    rw [Pi.neg_apply, neg_inj] at he
    have h2 : ∀ f, C f = 1 → f ∈ ({e} : Set E) := fun f hf =>
      (Set.ncard_le_one (Set.toFinite _)).1 (Nat.lt_succ_iff.1 hlt) f hf e he
    have h3 := isFaceSet_iff_forall_circuits.1 (h1 e) C hC h2
    obtain ⟨f, hf⟩ := h C hC
    have hfe : f = e := h3 f (by rw [hf]; decide)
    rw [hfe, he] at hf
    exact absurd hf (by decide)
  · intro h
    have h1 : ∀ C ∈ M.circuits, ∀ e, ∃ f, C f = 1 ∧ f ≠ e := fun C hC e => by
      obtain ⟨f, hf, hfe⟩ := Set.exists_ne_of_one_lt_ncard (Nat.lt_of_succ_le (h C hC)) e
      exact ⟨f, hf, hfe⟩
    refine ⟨isAcyclic_iff_circuits.2 fun C hC => ?_, fun e => ?_⟩
    · rcases isEmpty_or_nonempty E with hE | ⟨⟨e⟩⟩
      · exact (hC.2.1 (Subsingleton.elim _ _)).elim
      · obtain ⟨f, hf, -⟩ := h1 (-C) (M.dual.neg_mem_cocircuits hC) e
        exact ⟨f, neg_eq_iff_eq_neg.1 hf⟩
    · refine isFaceSet_iff_forall_circuits.2 fun C hC h2 => ?_
      obtain ⟨f, hf, hfe⟩ := h1 C hC e
      exact absurd (h2 f hf) hfe

end Acyclic

end TopComb.OrientedMatroid
