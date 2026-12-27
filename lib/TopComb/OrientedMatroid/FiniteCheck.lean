module

public import TopComb.OrientedMatroid.Duality

/-!
# The circuits and the cocircuits from lists

Let `C` be a set of vectors and `D` a set of covectors of an oriented matroid `M`. If every sign
vector orthogonal to `C` is a conformal composition of elements of `D`, then the covectors are the
sign vectors orthogonal to `C`, and the cocircuits are the minimal elements of `D`. For explicit
lists of sign vectors on `Fin n` this condition is checked by the function `signCheck`, which the
kernel can evaluate for small `n`. In this way the circuits and the cocircuits of an explicit vector
configuration can be determined.

## Main definitions

* `signCheck C D`: the Boolean check for lists `C` and `D` of sign vectors. Each list contains one
  element of each pair `X`, `-X`.

## Main results

* `OrientedMatroid.covectors_eq_orthogonal`: the covectors from `C` and `D`.
* `OrientedMatroid.cocircuits_eq_of_forall`, `OrientedMatroid.circuits_eq_of_forall`: the cocircuits
  and the circuits from sets.
* `OrientedMatroid.cocircuits_eq_of_signCheck`, `OrientedMatroid.circuits_eq_of_signCheck`: the
  cocircuits and the circuits from lists.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, Section 6.3.
-/

@[expose] public section

namespace TopComb.OrientedMatroid

open SignVector

variable {E : Type*} [Finite E] {M : OrientedMatroid E} {C D : Set (E → SignType)}

private theorem mul_aux : ∀ a b c : SignType, a ≠ 0 → a = b → (a * c = 1 ↔ b * c = 1) ∧
    (a * c = -1 ↔ b * c = -1) := by decide

private theorem ne_zero_aux : ∀ a c : SignType, (a * c = 1 ∨ a * c = -1) → a ≠ 0 := by decide

/-- The covectors are the sign vectors orthogonal to a set `C` of vectors, if each of these is a
conformal composition of elements of a set `D` of covectors. -/
theorem covectors_eq_orthogonal (hC : C ⊆ M.vectors) (hD : D ⊆ M.covectors)
    (h : ∀ X ∈ orthogonal C, ∀ e, X e ≠ 0 → ∃ Y ∈ D, Y ≤ₛ X ∧ Y e ≠ 0) :
    M.covectors = orthogonal C := by
  refine Set.Subset.antisymm ?_ fun X hX => ?_
  · rw [← orthogonal_vectors]
    exact fun X hX Y hY => hX Y (hC hY)
  · rw [← orthogonal_vectors, mem_orthogonal]
    intro V hV
    -- an element of `D` below `X` is orthogonal to `V`
    have key : ∀ e, (X e * V e = 1 → ∃ f, X f * V f = -1) ∧
        (X e * V e = -1 → ∃ f, X f * V f = 1) := by
      intro e
      constructor
      · intro he
        obtain ⟨Y, hY, hYX, hYe⟩ := h X hX e (ne_zero_aux _ _ (Or.inl he))
        have h1 : Y ⟂ₛ V := hV Y (hD hY)
        obtain ⟨f, hf⟩ := h1.1 ⟨e, (mul_aux _ _ _ hYe (hYX e hYe)).1.2 he⟩
        have hYf := ne_zero_aux _ _ (Or.inr hf)
        exact ⟨f, (mul_aux _ _ _ hYf (hYX f hYf)).2.1 hf⟩
      · intro he
        obtain ⟨Y, hY, hYX, hYe⟩ := h X hX e (ne_zero_aux _ _ (Or.inr he))
        have h1 : Y ⟂ₛ V := hV Y (hD hY)
        obtain ⟨f, hf⟩ := h1.2 ⟨e, (mul_aux _ _ _ hYe (hYX e hYe)).2.2 he⟩
        have hYf := ne_zero_aux _ _ (Or.inl hf)
        exact ⟨f, (mul_aux _ _ _ hYf (hYX f hYf)).1.1 hf⟩
    have h2 : X ⟂ₛ V := ⟨fun ⟨e, he⟩ => (key e).1 he, fun ⟨e, he⟩ => (key e).2 he⟩
    exact h2.symm

/-- **The cocircuits from a list**: let `C` be a set of vectors and `D` an antichain of nonzero
covectors. If each sign vector orthogonal to `C` is a conformal composition of elements of `D`, then
`D` is the set of the cocircuits. -/
theorem cocircuits_eq_of_forall (hC : C ⊆ M.vectors) (hD : D ⊆ M.covectors)
    (h : ∀ X ∈ orthogonal C, ∀ e, X e ≠ 0 → ∃ Y ∈ D, Y ≤ₛ X ∧ Y e ≠ 0) (h0 : 0 ∉ D)
    (hanti : ∀ X ∈ D, ∀ Y ∈ D, X ≤ₛ Y → X = Y) : M.cocircuits = D := by
  have hcov := covectors_eq_orthogonal hC hD h
  have key : ∀ X ∈ M.covectors, X ≠ 0 → ∃ Y ∈ D, Y ≤ₛ X := fun X hX hX0 => by
    obtain ⟨e, he⟩ := Function.ne_iff.1 hX0
    obtain ⟨Y, hY, hYX, -⟩ := h X (hcov ▸ hX) e he
    exact ⟨Y, hY, hYX⟩
  ext X
  constructor
  · intro hX
    obtain ⟨Y, hY, hYX⟩ := key X hX.1 hX.2.1
    rwa [← hX.2.2 Y (hD hY) (fun h => h0 (h ▸ hY)) hYX]
  · intro hX
    refine ⟨hD hX, fun h => h0 (h ▸ hX), fun Y hY hY0 hYX => ?_⟩
    obtain ⟨Z, hZ, hZY⟩ := key Y hY hY0
    have h1 := hanti Z hZ X hX (hZY.trans hYX)
    exact Conforms.antisymm hYX (h1 ▸ hZY)

/-- **The circuits from a list**, the dual statement. -/
theorem circuits_eq_of_forall (hC : C ⊆ M.vectors) (hD : D ⊆ M.covectors)
    (h : ∀ X ∈ orthogonal D, ∀ e, X e ≠ 0 → ∃ Y ∈ C, Y ≤ₛ X ∧ Y e ≠ 0) (h0 : 0 ∉ C)
    (hanti : ∀ X ∈ C, ∀ Y ∈ C, X ≤ₛ Y → X = Y) : M.circuits = C := by
  rw [← cocircuits_dual]
  exact cocircuits_eq_of_forall (M := M.dual) (C := D) (by rwa [vectors_dual])
    (by rwa [covectors_dual]) h h0 hanti

/-! ### The Boolean check -/

namespace SignCheck

/-- Some product of corresponding entries of two lists is `s`. -/
def hasMul (s : SignType) : List SignType → List SignType → Bool
  | a :: l, b :: m => decide (a * b = s) || hasMul s l m
  | _, _ => false

/-- Orthogonality of two lists of signs. -/
def orth (l m : List SignType) : Bool := hasMul 1 l m == hasMul (-1) l m

/-- The conformal order for lists of signs. -/
def conforms : List SignType → List SignType → Bool
  | a :: l, b :: m => (decide (a = 0) || decide (a = b)) && conforms l m
  | _, _ => true

/-- The composition of two lists of signs. -/
def comp : List SignType → List SignType → List SignType
  | a :: l, b :: m => (if a = 0 then b else a) :: comp l m
  | _, _ => []

/-- A Boolean function is true for all lists of signs of length `n`. -/
def all : ℕ → (List SignType → Bool) → Bool
  | 0, p => p []
  | n + 1, p => all n (fun l => p (1 :: l)) &&
      (all n (fun l => p (0 :: l)) && all n fun l => p (-1 :: l))

theorem hasMul_ofFn {s : SignType} : ∀ {n : ℕ} {X Y : Fin n → SignType},
    hasMul s (List.ofFn X) (List.ofFn Y) = true ↔ ∃ e, X e * Y e = s
  | 0, X, Y => by simp [hasMul]
  | n + 1, X, Y => by
    rw [List.ofFn_succ, List.ofFn_succ, hasMul, Bool.or_eq_true, hasMul_ofFn, Fin.exists_fin_succ,
      decide_eq_true_iff]

theorem orth_ofFn {n : ℕ} {X Y : Fin n → SignType} :
    orth (List.ofFn X) (List.ofFn Y) = true ↔ X ⟂ₛ Y := by
  rw [orth, beq_iff_eq, Bool.eq_iff_iff, hasMul_ofFn, hasMul_ofFn]
  rfl

theorem conforms_ofFn : ∀ {n : ℕ} {X Y : Fin n → SignType},
    conforms (List.ofFn X) (List.ofFn Y) = true ↔ X ≤ₛ Y
  | 0, X, Y => by simp [conforms, Conforms]
  | n + 1, X, Y => by
    have h : X ≤ₛ Y ↔ (X 0 = 0 ∨ X 0 = Y 0) ∧ (fun i => X (Fin.succ i)) ≤ₛ fun i => Y i.succ := by
      rw [Conforms, Fin.forall_fin_succ]
      exact and_congr_left fun _ => Classical.or_iff_not_imp_left.symm
    rw [List.ofFn_succ, List.ofFn_succ, conforms, Bool.and_eq_true, Bool.or_eq_true, conforms_ofFn,
      decide_eq_true_iff, decide_eq_true_iff, h]

theorem comp_ofFn : ∀ {n : ℕ} {X Y : Fin n → SignType},
    comp (List.ofFn X) (List.ofFn Y) = List.ofFn (X ∘ₛ Y)
  | 0, X, Y => by simp [comp]
  | n + 1, X, Y => by
    rw [List.ofFn_succ, List.ofFn_succ, comp, comp_ofFn, List.ofFn_succ]
    rfl

theorem all_eq_true : ∀ {n : ℕ} {p : List SignType → Bool},
    all n p = true → ∀ X : Fin n → SignType, p (List.ofFn X) = true
  | 0, p, h, X => by simpa [all] using h
  | n + 1, p, h, X => by
    rw [all, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [List.ofFn_succ]
    rcases SignType.trichotomy (X 0) with h0 | h0 | h0 <;> rw [h0]
    · exact all_eq_true h.2.2 _
    · exact all_eq_true h.2.1 _
    · exact all_eq_true h.1 _

end SignCheck

open SignCheck

variable {n : ℕ}

/-- The Boolean check for lists `C` and `D` of sign vectors, which are completed by the negatives:
each sign vector orthogonal to `C` is the composition of the elements of `D` that conform to it,
and `D` is an antichain of nonzero sign vectors. -/
def signCheck (C D : List (Fin n → SignType)) : Bool :=
  let C' := C.map List.ofFn
  let D' := (D ++ D.map Neg.neg).map List.ofFn
  (all n fun X => !(C'.all fun c => orth c X) ||
      decide ((D'.filter fun Y => conforms Y X).foldr SignCheck.comp (List.replicate n 0) = X)) &&
    (D'.all fun X => decide (X ≠ List.replicate n 0) &&
      D'.all fun Y => !conforms X Y || decide (X = Y))

private theorem exists_of_foldr {X : Fin n → SignType} {e : Fin n} :
    ∀ L : List (Fin n → SignType),
      (L.map List.ofFn).foldr SignCheck.comp (List.replicate n 0) = List.ofFn X → X e ≠ 0 →
        ∃ Y ∈ L, Y e ≠ 0
  | [], h, h0 => by
    rw [List.map_nil, List.foldr_nil, ← List.ofFn_const, List.ofFn_injective.eq_iff] at h
    exact absurd (congrFun h e).symm h0
  | Y :: L, h, h0 => by
    by_cases hY : Y e = 0
    · obtain ⟨Z, hZ⟩ : ∃ Z : Fin n → SignType,
          (L.map List.ofFn).foldr SignCheck.comp (List.replicate n 0) = List.ofFn Z := by
        clear h
        induction L with
        | nil => exact ⟨0, by rw [List.map_nil, List.foldr_nil, ← List.ofFn_const]; rfl⟩
        | cons W L ih =>
          obtain ⟨Z, hZ⟩ := ih
          exact ⟨W ∘ₛ Z, by rw [List.map_cons, List.foldr_cons, hZ, comp_ofFn]⟩
      rw [List.map_cons, List.foldr_cons, hZ, comp_ofFn, List.ofFn_injective.eq_iff] at h
      have h1 : Z e ≠ 0 := by
        rwa [← h, comp_of_eq_zero hY] at h0
      obtain ⟨W, hW, hWe⟩ := exists_of_foldr L hZ h1
      exact ⟨W, List.mem_cons_of_mem _ hW, hWe⟩
    · exact ⟨Y, List.mem_cons_self, hY⟩

variable {M : OrientedMatroid (Fin n)} {C D : List (Fin n → SignType)}

/-- **The covectors and the cocircuits from lists.** Let `C` be a list of vectors and `D` a list of
covectors that pass the check. Then the covectors are the sign vectors orthogonal to all elements of
`C`, and the cocircuits are the elements of `D` and their negatives. -/
theorem cocircuits_eq_of_signCheck (hC : ∀ X ∈ C, X ∈ M.vectors) (hD : ∀ X ∈ D, X ∈ M.covectors)
    (h : signCheck C D = true) :
    M.covectors = orthogonal {X | X ∈ C} ∧ M.cocircuits = {X | X ∈ D ∨ -X ∈ D} := by
  rw [signCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have hmem : ∀ X, X ∈ {X | X ∈ D ∨ -X ∈ D} ↔ X ∈ D ++ D.map Neg.neg := fun X => by
    rw [List.mem_append, List.mem_map]
    exact or_congr_right ⟨fun h => ⟨_, h, neg_neg X⟩, fun ⟨Y, hY, h⟩ => by rwa [← h, neg_neg]⟩
  have hD' : {X | X ∈ D ∨ -X ∈ D} ⊆ M.covectors := by
    rintro X (hX | hX)
    · exact hD X hX
    · simpa using M.neg_mem (hD _ hX)
  have hcov : ∀ X ∈ orthogonal {X | X ∈ C}, ∀ e, X e ≠ 0 →
      ∃ Y ∈ {X | X ∈ D ∨ -X ∈ D}, Y ≤ₛ X ∧ Y e ≠ 0 := by
    intro X hX e he
    have h3 := all_eq_true h1 X
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_iff] at h3
    have h4 := h3.resolve_left (by
      rw [Bool.not_eq_false, List.all_eq_true]
      intro c hc
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hc
      exact orth_ofFn.2 (hX Y hY))
    rw [List.filter_map] at h4
    obtain ⟨Y, hY, hYe⟩ := exists_of_foldr _ h4 he
    rw [List.mem_filter] at hY
    exact ⟨Y, (hmem Y).2 hY.1, conforms_ofFn.1 hY.2, hYe⟩
  rw [List.all_eq_true] at h2
  have hC' : {X | X ∈ C} ⊆ M.vectors := hC
  refine ⟨covectors_eq_orthogonal hC' hD' hcov, cocircuits_eq_of_forall hC' hD' hcov (fun h0 => ?_)
    fun X hX Y hY hXY => ?_⟩
  · have h3 := h2 _ (List.mem_map_of_mem ((hmem _).1 h0))
    rw [Bool.and_eq_true, decide_eq_true_iff] at h3
    exact h3.1 (List.ofFn_const n 0)
  · have h3 := h2 _ (List.mem_map_of_mem ((hmem _).1 hX))
    rw [Bool.and_eq_true, List.all_eq_true] at h3
    have h4 := h3.2 _ (List.mem_map_of_mem ((hmem _).1 hY))
    rw [conforms_ofFn.2 hXY, Bool.not_true, Bool.false_or, decide_eq_true_iff] at h4
    exact List.ofFn_injective h4

/-- **The vectors and the circuits from lists**, the dual statement. -/
theorem circuits_eq_of_signCheck (hC : ∀ X ∈ C, X ∈ M.vectors) (hD : ∀ X ∈ D, X ∈ M.covectors)
    (h : signCheck D C = true) :
    M.vectors = orthogonal {X | X ∈ D} ∧ M.circuits = {X | X ∈ C ∨ -X ∈ C} := by
  rw [← covectors_dual, ← cocircuits_dual]
  exact cocircuits_eq_of_signCheck (by rwa [vectors_dual]) (by rwa [covectors_dual]) h

end TopComb.OrientedMatroid
