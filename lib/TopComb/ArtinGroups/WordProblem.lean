module

public import TopComb.ArtinGroups.GarsideNormalForm

/-!
# The word problem in an Artin group of finite type

This module gives an algorithm that computes the Garside normal form in an Artin group of finite
type, and with it a decision procedure for the equality of two words in the generators and their
inverses. The algorithm uses a finite list of data for the Coxeter group: the simple reflections,
the longest element and a test for the left descents.

A pair `(u, v)` of elements of the Coxeter group is made left weighted by moving left descents of
`v` that are not right descents of `u` from `v` to `u`. Lists are brought to normal form by this
step. A word with inverses is first multiplied by a power of the central element `Δ²`, since
`σ_i⁻¹ = Δ⁻² (σ_i⁻¹ Δ) Δ`, where `σ_i⁻¹ Δ` is the positive lift of `s_i w₀`.

## Main definitions

* `ArtinAlgorithm cs`: the data for the computation;
* `ArtinAlgorithm.weigh`, `ArtinAlgorithm.push`, `ArtinAlgorithm.normalForm`: the algorithm;
* `artinWord M ω`: the element of the Artin group given by a word in the generators and their
  inverses;
* `ArtinAlgorithm.positivePart`, `inverseCount`: the positive word and the power of `Δ²`.

## Main results

* `ArtinAlgorithm.isGarsideList_normalForm`, `ArtinAlgorithm.garsideProd_normalForm`: the
  algorithm computes the normal form;
* `ArtinAlgorithm.garsideProd_eq_iff`: the word problem for the positive elements;
* `ArtinAlgorithm.artinWord_eq_iff`: **the word problem in an Artin group of finite type**;
* `ArtinAlgorithm.decidableArtinWordEq`: the decision procedure.

## References

* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford 20 (1969), 235–254.
* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* D. B. A. Epstein et al., *Word processing in groups*, Jones and Bartlett, 1992, Chapter 9.
-/

@[expose] public section

open TauCeti

namespace TopComb.ArtinGroups

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **The data for the computation in an Artin group of finite type**: the simple reflections, the
longest element, a test for the left descents, a list of all letters and a bound for the
lengths. -/
structure ArtinAlgorithm [Finite W] where
  /-- The simple reflections. -/
  simple : B → W
  simple_eq : ∀ i, simple i = cs.simple i
  /-- The longest element. -/
  top : W
  top_eq : top = longest cs
  /-- The test for the left descents. -/
  isDescent : W → B → Bool
  isDescent_iff : ∀ w i, isDescent w i = true ↔ cs.IsLeftDescent w i
  /-- The list of all letters. -/
  letters : List B
  mem_letters : ∀ i, i ∈ letters
  /-- A bound for the lengths. -/
  bound : ℕ
  length_le_bound : ∀ w, cs.length w ≤ bound

variable (M) in
/-- The element of the Artin group given by a word in the generators and their inverses. -/
noncomputable def artinWord (ω : List (B × ℤˣ)) : ArtinGroup M :=
  (ω.map fun x => ArtinGroup.gen M x.1 ^ (x.2 : ℤ)).prod

@[simp] theorem artinWord_nil : artinWord M [] = 1 := rfl

@[simp] theorem artinWord_cons (x : B × ℤˣ) (ω : List (B × ℤˣ)) :
    artinWord M (x :: ω) = ArtinGroup.gen M x.1 ^ (x.2 : ℤ) * artinWord M ω := by
  simp [artinWord]

/-- The number of the inverse generators in a word. -/
def inverseCount : List (B × ℤˣ) → ℕ
  | [] => 0
  | x :: ω => if x.2 = 1 then inverseCount ω else inverseCount ω + 1

variable [Finite W]

/-! ### Heads of products -/

theorem isArtinHead_posLift (w : W) : IsArtinHead cs (posLift cs w) w := by
  have h := isArtinHead_posLift_mul cs (one_mem _) (u := w) (isArtinHead_one cs) fun i hi =>
    absurd hi (cs.not_isLeftDescent_one i)
  rwa [mul_one] at h

variable {cs} in
/-- **The head of a product** `u y` depends only on `u` and on the head of `y`. -/
theorem IsArtinHead.posLift_mul {y : ArtinGroup M} (hy : y ∈ positiveElements M) {u v w : W}
    (hv : IsArtinHead cs y v) (hw : IsArtinHead cs (posLift cs u * posLift cs v) w) :
    IsArtinHead cs (posLift cs u * y) w := by
  obtain ⟨h, hh⟩ := exists_isArtinHead cs (mul_mem (posLift_mem_positiveElements cs u) hy)
  suffices h1 : h = w by rwa [h1] at hh
  -- `h` begins with `w`
  have h1 := (hh w).1 (by
    have h2 : (posLift cs w)⁻¹ * (posLift cs u * y) =
        (posLift cs w)⁻¹ * (posLift cs u * posLift cs v) * ((posLift cs v)⁻¹ * y) := by group
    rw [h2]
    exact mul_mem hw.mem hv.mem)
  -- `w` begins with `h`
  have h3 := (hh u).1 (by rwa [inv_mul_cancel_left])
  have h4 : posLift cs h = posLift cs u * posLift cs (u⁻¹ * h) := by
    rw [← ArtinGroups.posLift_mul _ (by rw [mul_inv_cancel_left]; exact h3.symm),
      mul_inv_cancel_left]
  have h5 := hh.mem
  rw [h4, mul_inv_rev, mul_assoc, inv_mul_cancel_left, hv, ← isArtinHead_posLift cs v] at h5
  have h6 := hw.length_le (u := h) (by
    rw [h4, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact h5)
  exact (inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))).symm

namespace ArtinAlgorithm

variable {cs} (D : ArtinAlgorithm cs)

/-! ### The algorithm -/

/-- The left descents of `v` that are not right descents of `u` are moved from `v` to `u`. -/
def weigh : ℕ → W → W → W × W
  | 0, u, v => (u, v)
  | n + 1, u, v =>
    match D.letters.find? fun i => D.isDescent v i && !D.isDescent u⁻¹ i with
    | none => (u, v)
    | some i => weigh n (u * D.simple i) (D.simple i * v)

theorem weigh_spec (n : ℕ) (u v : W) (hv : cs.length v ≤ n) :
    posLift cs (D.weigh n u v).1 * posLift cs (D.weigh n u v).2 = posLift cs u * posLift cs v ∧
      IsLeftWeighted cs (D.weigh n u v).1 (D.weigh n u v).2 ∧
      cs.length u ≤ cs.length (D.weigh n u v).1 := by
  induction n generalizing u v with
  | zero =>
    refine ⟨rfl, fun i hi => ?_, le_rfl⟩
    have h1 : v = 1 := cs.length_eq_zero_iff.1 (by omega)
    exact absurd (h1 ▸ hi : cs.IsLeftDescent 1 i) (cs.not_isLeftDescent_one i)
  | succ n ih =>
    unfold weigh
    split
    · next h1 =>
      refine ⟨rfl, fun i hi => ?_, le_rfl⟩
      have h2 := List.find?_eq_none.1 h1 i (D.mem_letters i)
      rw [Bool.and_eq_true, not_and, Bool.not_eq_true', Bool.not_eq_false, D.isDescent_iff,
        D.isDescent_iff, cs.isLeftDescent_inv_iff] at h2
      exact h2 hi
    · next i h1 =>
      have h2 := List.find?_some h1
      rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, D.isDescent_iff,
        D.isDescent_iff, cs.isLeftDescent_inv_iff] at h2
      have h3 := cs.isLeftDescent_iff.1 h2.1
      have h4 := cs.not_isRightDescent_iff.1 h2.2
      rw [D.simple_eq]
      obtain ⟨h5, h6, h7⟩ := ih (u * cs.simple i) (cs.simple i * v) (by omega)
      refine ⟨h5.trans ?_, h6, by omega⟩
      have h8 : posLift cs v = ArtinGroup.gen M i * posLift cs (cs.simple i * v) := by
        rw [← posLift_simple cs, ← posLift_mul _ (by
          rw [cs.simple_mul_simple_cancel_left, cs.length_simple]; omega),
          cs.simple_mul_simple_cancel_left]
      rw [h8, posLift_mul _ (by rw [h4, cs.length_simple]), posLift_simple, mul_assoc]

variable [DecidableEq W]

/-- The normal form of the product of an element of the Coxeter group and a normal list. -/
def push : W → List W → List W
  | u, [] => if u = 1 then [] else [u]
  | u, v :: L => if u = 1 then v :: L else
      (D.weigh D.bound u v).1 :: push (D.weigh D.bound u v).2 L

/-- **The algorithm**: the normal form of a list of elements of the Coxeter group. -/
def normalForm (L : List W) : List W := L.foldr D.push []

theorem garsideProd_push (u : W) (L : List W) :
    garsideProd cs (D.push u L) = posLift cs u * garsideProd cs L := by
  induction L generalizing u with
  | nil =>
    unfold push
    split_ifs with h
    · rw [h, posLift_one, one_mul]
    · rw [garsideProd_cons]
  | cons v L ih =>
    unfold push
    split_ifs with h
    · rw [h, posLift_one, one_mul]
    · rw [garsideProd_cons, ih, garsideProd_cons, ← mul_assoc, ← mul_assoc,
        (D.weigh_spec _ u v (D.length_le_bound v)).1]

theorem isGarsideList_push (u : W) {L : List W} (hL : IsGarsideList cs L) :
    IsGarsideList cs (D.push u L) := by
  induction L generalizing u with
  | nil =>
    unfold push
    split_ifs with h
    · exact hL
    · exact ⟨by simpa using h, .singleton _⟩
  | cons v L ih =>
    unfold push
    split_ifs with h
    · exact hL
    · obtain ⟨h1, h2, h3⟩ := D.weigh_spec _ u v (D.length_le_bound v)
      refine isGarsideList_cons cs (fun h4 => h ?_) (ih _ hL.tail) ?_
      · rw [h4, cs.length_one] at h3
        exact cs.length_eq_zero_iff.1 (by omega)
      · rw [garsideProd_push, ← mul_assoc, h1, mul_assoc, ← garsideProd_cons]
        refine (isArtinHead_garsideProd cs hL).posLift_mul
          (garsideProd_mem_positiveElements cs _) ?_
        rw [← h1]
        exact isArtinHead_posLift_mul cs (posLift_mem_positiveElements cs _)
          (isArtinHead_posLift cs _) h2

/-- The algorithm does not change the product. -/
@[simp] theorem garsideProd_normalForm (L : List W) :
    garsideProd cs (D.normalForm L) = garsideProd cs L := by
  induction L with
  | nil => rfl
  | cons w L ih =>
    change garsideProd cs (D.push w (D.normalForm L)) = _
    rw [garsideProd_push, ih, garsideProd_cons]

/-- The algorithm gives a list in normal form. -/
theorem isGarsideList_normalForm (L : List W) : IsGarsideList cs (D.normalForm L) := by
  induction L with
  | nil => exact ⟨by simp [normalForm], .nil⟩
  | cons w L ih => exact D.isGarsideList_push w ih

/-- **The word problem for the positive elements.** -/
theorem garsideProd_eq_iff {L L' : List W} :
    garsideProd cs L = garsideProd cs L' ↔ D.normalForm L = D.normalForm L' :=
  ⟨fun h => (D.isGarsideList_normalForm L).eq_of_garsideProd_eq cs (D.isGarsideList_normalForm L')
    (by simpa using h), fun h => by rw [← D.garsideProd_normalForm L, h, garsideProd_normalForm]⟩

/-! ### Words with inverses -/

/-- The positive list of a word: the inverse of a generator `σ_i` is replaced by the list
`s_i w₀, w₀`, whose product is `Δ² σ_i⁻¹`. -/
def positivePart : List (B × ℤˣ) → List W
  | [] => []
  | x :: ω => if x.2 = 1 then D.simple x.1 :: positivePart ω else
      D.simple x.1 * D.top :: D.top :: positivePart ω

omit [DecidableEq W] in
theorem garsideProd_positivePart (ω : List (B × ℤˣ)) :
    garsideProd cs (D.positivePart ω) = (halfTurn cs ^ 2) ^ inverseCount ω * artinWord M ω := by
  induction ω with
  | nil => simp [positivePart, inverseCount]
  | cons x ω ih =>
    have hc := Subgroup.mem_center_iff.1
      (Subgroup.pow_mem _ (halfTurn_sq_mem_center cs) (inverseCount ω))
    obtain ⟨i, ε⟩ := x
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [positivePart, inverseCount, ite_true, garsideProd_cons, artinWord_cons, ih,
        D.simple_eq, posLift_simple, Units.val_one, zpow_one]
      rw [← mul_assoc, hc, mul_assoc]
    · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [positivePart, inverseCount, h1, ite_false, garsideProd_cons, artinWord_cons, ih,
        D.simple_eq, D.top_eq, Units.val_neg, Units.val_one, zpow_neg, zpow_one]
      have h2 := posLift_mul_posLift_eq_halfTurn cs (cs.simple i)
      rw [posLift_simple, cs.inv_simple, ← eq_inv_mul_iff_mul_eq] at h2
      rw [h2]
      change _ * (halfTurn cs * _) = _
      calc (ArtinGroup.gen M i)⁻¹ * halfTurn cs *
            (halfTurn cs * ((halfTurn cs ^ 2) ^ inverseCount ω * artinWord M ω))
          = ((ArtinGroup.gen M i)⁻¹ * (halfTurn cs ^ 2) ^ (inverseCount ω + 1)) *
              artinWord M ω := by rw [pow_succ' (halfTurn cs ^ 2), sq]; simp only [mul_assoc]
        _ = _ := by
          rw [Subgroup.mem_center_iff.1 (Subgroup.pow_mem _ (halfTurn_sq_mem_center cs) _),
            mul_assoc]

/-- The normal form of `Δ ^ (2 (k + m)) ω` for a word `ω` in the generators and their inverses,
where `m = inverseCount ω` is the number of the inverse generators in `ω`. The factor `Δ ^ (2 m)` is
contained in `positivePart ω`. -/
def shiftedForm (k : ℕ) (ω : List (B × ℤˣ)) : List W :=
  D.normalForm (List.replicate (2 * k) D.top ++ D.positivePart ω)

/-- **The word problem in an Artin group of finite type** (F. A. Garside, E. Brieskorn and
K. Saito): two words in the generators and their inverses give the same element if and only if the
computed normal forms are equal. -/
theorem artinWord_eq_iff {ω ω' : List (B × ℤˣ)} : artinWord M ω = artinWord M ω' ↔
    D.shiftedForm (inverseCount ω') ω = D.shiftedForm (inverseCount ω) ω' := by
  have h1 : ∀ (k : ℕ) (ω : List (B × ℤˣ)),
      garsideProd cs (List.replicate (2 * k) D.top ++ D.positivePart ω) =
        (halfTurn cs ^ 2) ^ (k + inverseCount ω) * artinWord M ω := by
    intro k ω
    have h2 : garsideProd cs (List.replicate (2 * k) D.top ++ D.positivePart ω) =
        halfTurn cs ^ (2 * k) * garsideProd cs (D.positivePart ω) := by
      simp [garsideProd, D.top_eq, halfTurn]
    rw [h2, garsideProd_positivePart, ← mul_assoc, pow_mul, pow_add]
  rw [shiftedForm, shiftedForm, ← garsideProd_eq_iff, h1, h1, add_comm (inverseCount ω),
    mul_right_inj]

/-- **The decision procedure** for the equality of two words in the generators and their
inverses. -/
@[instance_reducible]
def decidableArtinWordEq (ω ω' : List (B × ℤˣ)) : Decidable (artinWord M ω = artinWord M ω') :=
  decidable_of_iff _ D.artinWord_eq_iff.symm

end ArtinAlgorithm

end TopComb.ArtinGroups
