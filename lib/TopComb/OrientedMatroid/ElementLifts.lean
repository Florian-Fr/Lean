module

public import TopComb.OrientedMatroid.VectorConfigurations
public import TopComb.OrientedMatroid.Realizable

/-!
# Lifts of an oriented matroid by one element

Let `M` be an oriented matroid on a finite set `ι`. A *lift* of `M` by one element is an oriented
matroid `L` on `Option ι` whose contraction at the additional element `none` is `M`, and in which
this element is not a loop. In terms of arrangements, `L` is an affine arrangement with the
hyperplane at infinity `none`, and `M` is its restriction to infinity.

## Main definitions

* `OrientedMatroid.withSign X s`: the sign vector on `Option ι` that extends `X` by the sign `s`.
* `OrientedMatroid.IsLift M L`: `L` is a lift of `M`.
* `OrientedMatroid.affineCovectors L`: the sign vectors `X` for which `(X, +)` is a covector.

## Main results

* `OrientedMatroid.IsLift.covectors_eq`: the covectors of a lift are the vectors `(X, +)` and
  `(-X, -)` for the affine covectors `X`, and the vectors `(Y, 0)` for the covectors `Y` of `M`.
* `OrientedMatroid.IsLift.eq_of_affineCovectors_eq`: a lift is determined by its affine covectors.
* `OrientedMatroid.IsLift.mul_eq_zero`: a vector of `M` whose products with one affine covector are
  nonnegative and with another one nonpositive has only the products zero with both.
* `OrientedMatroid.IsLift.rank_eq`: the rank of a lift is the rank of `M` plus one.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 7.5.
* J. Richter-Gebert, G. M. Ziegler, *Zonotopal tilings and the Bohne–Dress theorem*, in: Jerusalem
  Combinatorics '93, Contemp. Math. 178 (1994), 211–232.
-/

@[expose] public section

open Set
open scoped TopComb.SignVector

namespace TopComb.OrientedMatroid

variable {ι : Type*} {M : OrientedMatroid ι} {L L' : OrientedMatroid (Option ι)}
  {X Y Z : ι → SignType} {s t : SignType}

/-- The sign vector on `Option ι` with the entries of `X` and the entry `s` at `none`. -/
def withSign (X : ι → SignType) (s : SignType) : Option ι → SignType := fun o => o.elim s X

@[simp] theorem withSign_none (X : ι → SignType) (s : SignType) : withSign X s none = s := rfl

@[simp] theorem withSign_some (X : ι → SignType) (s : SignType) (i : ι) :
    withSign X s (some i) = X i := rfl

theorem withSign_comp_some (W : Option ι → SignType) : withSign (W ∘ some) (W none) = W := by
  funext o
  cases o <;> rfl

theorem withSign_injective : Function.Injective fun X : ι → SignType => withSign X s :=
  fun _ _ h => funext fun i => congrFun h (some i)

theorem neg_withSign (X : ι → SignType) (s : SignType) : -withSign X s = withSign (-X) (-s) := by
  funext o
  cases o <;> rfl

theorem withSign_comp (X Y : ι → SignType) (s t : SignType) :
    withSign X s ∘ₛ withSign Y t = withSign (X ∘ₛ Y) (if s = 0 then t else s) := by
  funext o
  cases o <;> rfl

/-- The oriented matroid `L` on `Option ι` is a **lift of `M` by one element**: the contraction of
`L` at `none` is `M`, and `none` is not a loop of `L`. -/
structure IsLift (M : OrientedMatroid ι) (L : OrientedMatroid (Option ι)) : Prop where
  /-- The covectors of `L` that vanish at `none` are the covectors of `M`. -/
  mem_iff : ∀ X, withSign X 0 ∈ L.covectors ↔ X ∈ M.covectors
  /-- The element `none` is not a loop. -/
  exists_ne_zero : ∃ Y ∈ L.covectors, Y none ≠ 0

/-- A lift in terms of the contraction at `none`, with the ground set relabelled. -/
theorem isLift_iff : IsLift M L ↔
    (L.loopContract {none}).restrict some = M ∧ ∃ Y ∈ L.covectors, Y none ≠ 0 := by
  have key : ∀ X, withSign X 0 ∈ L.covectors ↔
      X ∈ ((L.loopContract {none}).restrict some).covectors := fun X => by
    rw [mem_covectors_restrict]
    constructor
    · exact fun h => ⟨_, ⟨h, fun e he => by rw [mem_singleton_iff.1 he]; rfl⟩, rfl⟩
    · rintro ⟨Y, ⟨hY, h0⟩, rfl⟩
      rwa [← h0 none rfl, withSign_comp_some]
  constructor
  · exact fun h => ⟨OrientedMatroid.ext (Set.ext fun X => (key X).symm.trans (h.mem_iff X)), h.2⟩
  · rintro ⟨rfl, h⟩
    exact ⟨key, h⟩

/-- The **affine covectors** of an oriented matroid on `Option ι`: the sign vectors `X` such that
`(X, +)` is a covector. -/
def affineCovectors (L : OrientedMatroid (Option ι)) : Set (ι → SignType) :=
  {X | withSign X 1 ∈ L.covectors}

theorem mem_affineCovectors : X ∈ L.affineCovectors ↔ withSign X 1 ∈ L.covectors := Iff.rfl

theorem withSign_neg_mem_iff : withSign (-X) (-1) ∈ L.covectors ↔ X ∈ L.affineCovectors := by
  rw [← neg_withSign, neg_mem_iff, mem_affineCovectors]

theorem comp_mem_affineCovectors (hX : X ∈ L.affineCovectors) (hY : Y ∈ L.affineCovectors) :
    X ∘ₛ Y ∈ L.affineCovectors := by
  have h := L.comp_mem hX hY
  rwa [withSign_comp, ite_eq_right one_ne_zero] at h

private theorem mul_aux : ∀ a s : SignType, a * 1 = s ↔ a = s := by decide

private theorem ne_neg_one_aux : ∀ a : SignType, 0 ≤ a → a ≠ -1 := by decide

private theorem ne_one_aux : ∀ a : SignType, a ≤ 0 → a ≠ 1 := by decide

private theorem eq_zero_aux : ∀ a : SignType, a ≠ 1 → a ≠ -1 → a = 0 := by decide

private theorem elim_sign_aux : ∀ a b : SignType, (if b = 0 then -a else b) = b ∨ b = 0 := by decide

private theorem notMem_sep_aux : ∀ b : SignType, ¬(b ≠ 0 ∧ b = -(-0)) := by decide

namespace IsLift

theorem affineCovectors_nonempty (h : IsLift M L) : L.affineCovectors.Nonempty := by
  obtain ⟨Y, hY, h0⟩ := h.exists_ne_zero
  rcases SignType.trichotomy (Y none) with h1 | h1 | h1
  · refine ⟨-(Y ∘ some), ?_⟩
    have h2 := L.neg_mem hY
    rwa [← withSign_comp_some Y, neg_withSign, h1, neg_neg] at h2
  · exact absurd h1 h0
  · refine ⟨Y ∘ some, ?_⟩
    rwa [← withSign_comp_some Y, h1] at hY

theorem comp_mem_right (h : IsLift M L) (hX : X ∈ L.affineCovectors) (hY : Y ∈ M.covectors) :
    X ∘ₛ Y ∈ L.affineCovectors := by
  have h1 := L.comp_mem hX ((h.mem_iff Y).2 hY)
  rwa [withSign_comp, ite_eq_right one_ne_zero] at h1

theorem comp_mem_left (h : IsLift M L) (hY : Y ∈ M.covectors) (hX : X ∈ L.affineCovectors) :
    Y ∘ₛ X ∈ L.affineCovectors := by
  have h1 := L.comp_mem ((h.mem_iff Y).2 hY) hX
  rwa [withSign_comp, ite_eq_left rfl] at h1

/-- **The covectors of a lift** in terms of its affine covectors and the covectors of `M`. -/
theorem covectors_eq (h : IsLift M L) :
    L.covectors = (fun X => withSign X 1) '' L.affineCovectors ∪
      (fun Y => withSign Y 0) '' M.covectors ∪
      (fun X => withSign (-X) (-1)) '' L.affineCovectors := by
  ext W
  constructor
  · intro hW
    rw [← withSign_comp_some W] at hW ⊢
    rcases SignType.trichotomy (W none) with h1 | h1 | h1 <;> rw [h1] at hW ⊢
    · refine Or.inr ⟨-(W ∘ some), ?_, by simp only [neg_neg]⟩
      rwa [← withSign_neg_mem_iff, neg_neg]
    · exact Or.inl (Or.inr ⟨_, (h.mem_iff _).1 hW, rfl⟩)
    · exact Or.inl (Or.inl ⟨_, hW, rfl⟩)
  · rintro ((⟨X, hX, rfl⟩ | ⟨Y, hY, rfl⟩) | ⟨X, hX, rfl⟩)
    · exact hX
    · exact (h.mem_iff Y).2 hY
    · exact withSign_neg_mem_iff.2 hX

/-- **A lift of `M` is determined by its affine covectors.** -/
theorem eq_of_affineCovectors_eq (h : IsLift M L) (h' : IsLift M L')
    (hL : L.affineCovectors = L'.affineCovectors) : L = L' :=
  OrientedMatroid.ext (by rw [h.covectors_eq, h'.covectors_eq, hL])

/-- If an affine covector `X` conforms to an affine covector `W`, then `W` is the composition of
`X` with a covector of `M`. -/
theorem exists_comp_eq (h : IsLift M L) (hX : X ∈ L.affineCovectors) (hW : Z ∈ L.affineCovectors)
    (hXW : X ≤ₛ Z) : ∃ Y ∈ M.covectors, X ∘ₛ Y = Z := by
  have h1 : (none : Option ι) ∈ SignVector.sep (withSign Z 1) (withSign (-X) (-1)) :=
    ⟨one_ne_zero, (neg_neg _).symm⟩
  obtain ⟨V, hV, hV0, hV1⟩ := L.elim hW (withSign_neg_mem_iff.2 hX) h1
  refine ⟨V ∘ some, (h.mem_iff _).1 (by rwa [← hV0, withSign_comp_some]), funext fun i => ?_⟩
  by_cases hi : X i = 0
  · have h2 : some i ∉ SignVector.sep (withSign Z 1) (withSign (-X) (-1)) := by
      rw [SignVector.mem_sep, withSign_some, withSign_some, Pi.neg_apply, hi]
      exact notMem_sep_aux _
    rw [SignVector.comp_of_eq_zero hi, Function.comp_apply, hV1 _ h2, SignVector.comp_apply,
      withSign_some, withSign_some, Pi.neg_apply, hi, neg_zero]
    exact ite_eq_right_iff.2 fun h => h.symm
  · rw [SignVector.comp_of_ne_zero hi, hXW i hi]

variable [Finite ι]

/-- Every vector of `M` extends to a vector of a lift. -/
theorem exists_withSign_mem_vectors (h : IsLift M L) (hZ : Z ∈ M.vectors) :
    ∃ s, withSign Z s ∈ L.vectors := by
  obtain ⟨V, hV, h1⟩ := L.strongElim_covectors.exists_orthogonal_extension
    (A := {none}) (toFinite _) (Y := withSign Z 0) fun W hW h0 => by
      have h2 := hZ _ ((h.mem_iff (W ∘ some)).1 (by
        rw [← h0 none rfl, withSign_comp_some]
        exact hW))
      have h3 : ∀ s : SignType, s ≠ 0 → ((∃ e, W e * withSign Z 0 e = s) ↔
          ∃ i, (W ∘ some) i * Z i = s) := fun s hs => by
        rw [Option.exists]
        exact or_iff_right fun h' => hs (h'.symm.trans (mul_zero _))
      rw [SignVector.Orth, h3 1 (by decide), h3 (-1) (by decide)]
      exact h2
  refine ⟨V none, ?_⟩
  have h2 : withSign Z (V none) = V := by
    funext o
    cases o with
    | none => rfl
    | some i => exact (h1 (some i) (by simp)).symm
  rwa [h2]

/-- **Two affine covectors and a vector.** Let `Z` be a vector of `M` such that its products with
the affine covector `X` are nonnegative and those with the affine covector `Y` are nonpositive. Then
all these products are zero. -/
theorem mul_eq_zero (h : IsLift M L) (hX : X ∈ L.affineCovectors) (hY : Y ∈ L.affineCovectors)
    (hZ : Z ∈ M.vectors) (hXZ : ∀ i, 0 ≤ X i * Z i) (hYZ : ∀ i, Y i * Z i ≤ 0) (i : ι) :
    X i * Z i = 0 ∧ Y i * Z i = 0 := by
  obtain ⟨s, hs⟩ := h.exists_withSign_mem_vectors hZ
  have h1 : (∃ e, withSign X 1 e * withSign Z s e = 1) ↔
      ∃ e, withSign X 1 e * withSign Z s e = -1 := hs _ hX
  have h2 : (∃ e, withSign Y 1 e * withSign Z s e = 1) ↔
      ∃ e, withSign Y 1 e * withSign Z s e = -1 := hs _ hY
  simp only [Option.exists, withSign_none, withSign_some, one_mul] at h1 h2
  have h3 : ¬∃ i, X i * Z i = -1 := fun ⟨i, hi⟩ => ne_neg_one_aux _ (hXZ i) hi
  have h4 : ¬∃ i, Y i * Z i = 1 := fun ⟨i, hi⟩ => ne_one_aux _ (hYZ i) hi
  have h5 : s ≠ 1 := fun hs1 => by
    rcases h1.1 (Or.inl hs1) with h' | h'
    · rw [hs1] at h'
      exact absurd h' (by decide)
    · exact h3 h'
  have h6 : s ≠ -1 := fun hs1 => by
    rcases h2.2 (Or.inl hs1) with h' | h'
    · rw [hs1] at h'
      exact absurd h' (by decide)
    · exact h4 h'
  constructor
  · refine eq_zero_aux _ (fun h' => ?_) fun h' => h3 ⟨i, h'⟩
    exact (h1.1 (Or.inr ⟨i, h'⟩)).elim h6 h3
  · refine eq_zero_aux _ (fun h' => h4 ⟨i, h'⟩) fun h' => ?_
    exact (h2.2 (Or.inr ⟨i, h'⟩)).elim h5 h4

/-- **The rank of a lift** is the rank of the oriented matroid plus one. -/
theorem rank_eq (h : IsLift M L) : L.rank = M.rank + 1 := by
  obtain ⟨I, hI⟩ := M.toMatroid.exists_isBase
  -- a basis of `M` together with `none` is independent
  have h1 : ∀ S : Set ι, S.Finite → S ⊆ I → L.Indep (insert none (some '' S)) := by
    intro S hS
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro _ e he
      obtain ⟨Y, hY, h0⟩ := h.exists_ne_zero
      rw [image_empty, insert_empty_eq, mem_singleton_iff] at he
      subst he
      refine ⟨Y, hY, h0, fun f hf hne => absurd ?_ hne⟩
      simpa using hf
    | @insert i S hiS _ ih =>
      intro hS
      obtain ⟨X, hX, hXi, hX0⟩ := indep_toMatroid.1 hI.indep i (hS (mem_insert i S))
      have h2 := (ih ((subset_insert i S).trans hS)).insert (X := withSign X 0) (e := some i)
        ((h.mem_iff X).2 hX) (by
          rintro _ (rfl | ⟨j, hj, rfl⟩)
          · rfl
          · exact hX0 j (hS (mem_insert_of_mem i hj)) fun h' => hiS (h' ▸ hj)) hXi
      rwa [image_insert_eq, insert_comm]
  have h2 : L.toMatroid.IsBase (insert none (some '' I)) := by
    refine Matroid.Indep.isBase_of_spanning (indep_toMatroid.2 (h1 I (toFinite _) subset_rfl)) ?_
    rw [Matroid.spanning_iff_closure_eq, ground_toMatroid, eq_univ_iff_forall]
    intro e
    rw [mem_closure_toMatroid]
    intro W hW hW0
    have h3 : W none = 0 := hW0 none (mem_insert _ _)
    have h4 : W ∘ some ∈ M.covectors := (h.mem_iff _).1 (by rwa [← h3, withSign_comp_some])
    cases e with
    | none => exact h3
    | some i =>
      have h5 : i ∈ M.toMatroid.closure I := by
        rw [hI.closure_eq]
        exact mem_univ i
      exact mem_closure_toMatroid.1 h5 _ h4 fun j hj => hW0 _ (mem_insert_of_mem _ ⟨j, hj, rfl⟩)
  have h3 := h2.encard_eq_eRank
  rw [encard_insert_of_notMem (by simp), (Option.some_injective ι).encard_image,
    hI.encard_eq_eRank, ← coe_rank, ← coe_rank] at h3
  exact_mod_cast h3.symm

end IsLift

end TopComb.OrientedMatroid
