module

public import TopComb.Polytopes.PileCodes
public import TopComb.Polytopes.PileShellings

/-!
# Cells with the mutual position of unit cubes

Let a regular cell complex contain cells that are cubes with the same mutual position as unit cubes
in the space of dimension three. This file translates the test
`TopComb.Polytopes.PileCodes.stepTest` for the neighbouring positions of a cube to shellings of the
complex.

* `TopComb.Polytopes.IsCubeFamily E S`: for the positions `k` in the set `S` the embedding `E k` of
  the faces of a cube describes a cell of a complex, and the common faces of these cells are the
  common faces of the unit cubes with the smallest vertices `k`.
* `TopComb.Polytopes.isShellingStep_of_stepTest`, `TopComb.Polytopes.stepTest_of_isShellingStep`:
  the test and the steps of a shelling.
* `TopComb.Polytopes.isShelling_append_cubes`: **the cubes of a list can be added to a partial
  shelling**, if the test `TopComb.Polytopes.PileCodes.steps` is positive.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Section 8.1.
-/

@[expose] public section

open Set TopComb.CellShelling TopComb.Polytope TopComb.Polytopes.PileCodes

namespace TopComb.Polytopes

variable {Q : Type*} [PartialOrder Q] {k k' : Fin 3 → ℕ} {Y Z : CubeFace 3}
  {N : SignType → SignType → SignType → Bool}

/-! ### Neighbouring positions -/

/-- The position `k'` arises from `k` by adding the signs `Y`. -/
def IsNeighbor (k : Fin 3 → ℕ) (Y : CubeFace 3) (k' : Fin 3 → ℕ) : Prop :=
  ∀ i, k' i + 1 = shift (k i) (Y i)

theorem shift_zero (a : ℕ) : shift a 0 = a + 1 := rfl

theorem shift_one (a : ℕ) : shift a 1 = a + 2 := rfl

theorem shift_neg_one (a : ℕ) : shift a (-1) = a := rfl

theorem isNeighbor_iff_apply {a b : ℕ} {s : SignType} : b + 1 = shift a s ↔
    (s = 0 ∧ b = a) ∨ (s = 1 ∧ b = a + 1) ∨ (s = -1 ∧ b + 1 = a) := by
  rcases SignType.trichotomy s with rfl | rfl | rfl
  · rw [shift_neg_one]
    simp
  · rw [shift_zero]
    simp
  · rw [shift_one]
    simp

/-- The neighbours in the direction of a facet. -/
theorem isNeighbor_fixCoord_iff {j : Fin 3} {s : SignType} (hs : s ≠ 0) :
    IsNeighbor k (fixCoord ⊤ j s) k' ↔ k' ≠ k ∧ (∀ i, i ≠ j → k' i = k i) ∧
      (k' j = k j ∨ (s = 1 ∧ k' j = k j + 1) ∨ (s = -1 ∧ k' j + 1 = k j)) := by
  constructor
  · intro h
    have h1 : ∀ i, i ≠ j → k' i = k i := fun i hi => by
      have := h i
      rw [fixCoord_of_ne hi, CubeFace.top_apply, shift_zero] at this
      omega
    have h2 := h j
    rw [fixCoord_self, isNeighbor_iff_apply] at h2
    refine ⟨?_, h1, .inr (h2.resolve_left fun h' => hs h'.1)⟩
    rintro rfl
    rcases h2 with h2 | h2 | h2
    · exact hs h2.1
    · omega
    · omega
  · rintro ⟨hne, h1, h2⟩ i
    by_cases hi : i = j
    · subst hi
      rw [fixCoord_self, isNeighbor_iff_apply]
      refine .inr (h2.resolve_left fun h' => hne (funext fun i' => ?_))
      by_cases hi' : i' = i
      · exact hi' ▸ h'
      · exact h1 i' hi'
    · rw [fixCoord_of_ne hi, CubeFace.top_apply, shift_zero, h1 i hi]

/-- The digits of two positions are equal if and only if the positions are equal. -/
theorem digit_eq_codeDigit_iff (hk : ∀ i, k i ≤ 8) {n : ℕ} :
    digit (k 0) (k 1) (k 2) (Y 0) (Y 1) (Y 2) = codeDigit n ↔ IsNeighbor k Y (decode n) := by
  have hle : ∀ a s, shift a s ≤ a + 2 := fun a s => by
    rcases SignType.trichotomy s with rfl | rfl | rfl
    · rw [shift_neg_one]; omega
    · rw [shift_zero]; omega
    · rw [shift_one]
  have h0 := (hle (k 0) (Y 0)).trans (Nat.add_le_add_right (hk 0) 2)
  have h1 := (hle (k 1) (Y 1)).trans (Nat.add_le_add_right (hk 1) 2)
  have h2 : codeDigit n = (n % 9 + 1) + 11 * (n / 9 % 9 + 1) + 121 * (n / 81 + 1) := rfl
  rw [IsNeighbor, Fin.forall_fin_succ, Fin.forall_fin_two, h2, digit]
  change _ ↔ n % 9 + 1 = shift (k 0) (Y 0) ∧ n / 9 % 9 + 1 = shift (k 1) (Y 1) ∧
    n / 81 + 1 = shift (k 2) (Y 2)
  generalize shift (k 0) (Y 0) = a at *
  generalize shift (k 1) (Y 1) = b at *
  generalize shift (k 2) (Y 2) = c at *
  omega

/-- The value of a function on sign vectors, given as a function of the three signs. -/
def evalAt (N : SignType → SignType → SignType → Bool) (Y : CubeFace 3) : Bool :=
  N (Y 0) (Y 1) (Y 2)

/-- The digits of a list of cubes at the neighbours of a position. -/
theorem evalAt_bit_iff (hk : ∀ i, k i ≤ 8) {l : List ℕ} :
    evalAt (bit (maskOf l) (k 0) (k 1) (k 2)) Y = true ↔ ∃ n ∈ l, IsNeighbor k Y (decode n) := by
  rw [evalAt, bit, testBit_maskOf]
  exact exists_congr fun n => and_congr_right fun _ => by rw [eq_comm, digit_eq_codeDigit_iff hk]

/-! ### The test and the steps of a shelling -/

/-- The meaning of the test for a Boolean function. -/
theorem stepTest_iff : stepTest N = true ↔
    (∀ Y : CubeFace 3, Y ≠ ⊤ → evalAt N Y = true →
      ∃ j, Y j ≠ 0 ∧ evalAt N (fixCoord ⊤ j (Y j)) = true) ∧
    ((∀ j s, s ≠ 0 → evalAt N (fixCoord ⊤ j s) = true) ∨
      ∃ j s, s ≠ 0 ∧ evalAt N (fixCoord ⊤ j s) = true ∧
        ¬ evalAt N (fixCoord ⊤ j (-s)) = true) := by
  have hall : ∀ p : SignType → Bool, [.neg, .zero, .pos].all p = true ↔ ∀ s, p s = true := by
    intro p
    refine ⟨fun h s => ?_, fun h => by simp [h]⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    cases s
    exacts [h.2.1, h.1, h.2.2]
  have e0 : ∀ s, evalAt N (fixCoord ⊤ 0 s) = N s .zero .zero := fun _ => rfl
  have e1 : ∀ s, evalAt N (fixCoord ⊤ 1 s) = N .zero s .zero := fun _ => rfl
  have e2 : ∀ s, evalAt N (fixCoord ⊤ 2 s) = N .zero .zero s := fun _ => rfl
  have hs : ∀ p : SignType → Prop, (∀ s, s ≠ 0 → p s) ↔ p .pos ∧ p .neg := by
    refine fun p => ⟨fun h => ⟨h _ (by decide), h _ (by decide)⟩, fun h s hs => ?_⟩
    cases s
    exacts [(hs rfl).elim, h.2, h.1]
  have hs' : ∀ p : SignType → Prop, (∃ s, s ≠ 0 ∧ p s) ↔ p .pos ∨ p .neg := by
    refine fun p => ⟨?_, fun h => h.elim (fun h => ⟨_, by decide, h⟩) fun h => ⟨_, by decide, h⟩⟩
    rintro ⟨s, hs, h⟩
    cases s
    exacts [(hs rfl).elim, .inr h, .inl h]
  have hn : -SignType.pos = .neg ∧ -SignType.neg = .pos := ⟨rfl, rfl⟩
  rw [stepTest, Bool.and_eq_true]
  refine and_congr ?_ ?_
  · simp only [hall]
    constructor
    · intro h Y hY hNY
      have h1 := h (Y 0) (Y 1) (Y 2)
      change N (Y 0) (Y 1) (Y 2) = true at hNY
      simp only [hNY, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        bne_iff_ne] at h1
      rcases h1 with ((h1 | h1) | h1) | h1
      · refine (hY (funext fun i => ?_)).elim
        fin_cases i
        exacts [h1.1.1, h1.1.2, h1.2]
      · exact ⟨0, h1⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h1⟩
    · intro h r s t
      by_cases h0 : N r s t = true
      swap
      · simp [h0]
      let Z : CubeFace 3 := ![r, s, t]
      by_cases h1 : Z = ⊤
      · have h2 : r = 0 := congrFun h1 0
        have h3 : s = 0 := congrFun h1 1
        have h4 : t = 0 := congrFun h1 2
        subst h2 h3 h4
        simp only [Bool.or_eq_true]
        exact .inl (.inl (.inl (.inr rfl)))
      · obtain ⟨j, hj, h2⟩ := h Z h1 h0
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne]
        fin_cases j
        · exact .inl (.inl (.inr ⟨hj, h2⟩))
        · exact .inl (.inr ⟨hj, h2⟩)
        · exact .inr ⟨hj, h2⟩
  · simp only [Fin.forall_fin_succ, Fin.exists_fin_succ, hs, hs', hn, IsEmpty.forall_iff,
      IsEmpty.exists_iff, and_true, or_false]
    change _ ↔ ((N .pos .zero .zero = true ∧ N .neg .zero .zero = true) ∧
      (N .zero .pos .zero = true ∧ N .zero .neg .zero = true) ∧
        N .zero .zero .pos = true ∧ N .zero .zero .neg = true) ∨
      ((N .pos .zero .zero = true ∧ ¬ N .neg .zero .zero = true) ∨
        N .neg .zero .zero = true ∧ ¬ N .pos .zero .zero = true) ∨
      ((N .zero .pos .zero = true ∧ ¬ N .zero .neg .zero = true) ∨
        N .zero .neg .zero = true ∧ ¬ N .zero .pos .zero = true) ∨
      ((N .zero .zero .pos = true ∧ ¬ N .zero .zero .neg = true) ∨
        N .zero .zero .neg = true ∧ ¬ N .zero .zero .pos = true)
    generalize N .pos .zero .zero = a1
    generalize N .neg .zero .zero = a2
    generalize N .zero .pos .zero = a3
    generalize N .zero .neg .zero = a4
    generalize N .zero .zero .pos = a5
    generalize N .zero .zero .neg = a6
    revert a1 a2 a3 a4 a5 a6
    decide

/-- The proper faces of the cube. -/
theorem lt_top_iff_ne_top {Y : CubeFace 3} : Y < ⊤ ↔ Y ≠ ⊤ :=
  ⟨fun h => h.ne, fun h => lt_of_le_of_ne le_top h⟩

/-- An embedding onto a lower set maps the least element to the least element. -/
theorem map_bot_of_isLowerSet_range {P : Type*} [PartialOrder P] [OrderBot P] [OrderBot Q]
    {e : P ↪o Q} (he : IsLowerSet (range e)) : e ⊥ = ⊥ := by
  obtain ⟨x, hx⟩ := he bot_le (mem_range_self ⊥)
  exact le_bot_iff.1 ((e.monotone bot_le).trans hx.le)

variable {e : WithBot (CubeFace 3) ↪o Q} {U : Set Q}

/-- **A positive test gives a step of a shelling.** Let `e` describe the faces of a cube in a
complex, and let `U` be the union of the preceding cells. The function `N` describes the facets in
`U`, and every proper face in `U` lies in a face for which `N` is true. -/
theorem isShellingStep_of_stepTest (he : IsLowerSet (range e)) (hU : IsLowerSet U)
    (h0 : e ⊥ ∈ U) (hN : stepTest N = true)
    (h1 : ∀ j s, s ≠ 0 → (e (cubeFacet ⊤ j s) ∈ U ↔ evalAt N (fixCoord ⊤ j s) = true))
    (h2 : ∀ Y : CubeFace 3, Y ≠ ⊤ → e Y ∈ U → ∃ Z : CubeFace 3, Z ≠ ⊤ ∧ Y ≤ Z ∧
      evalAt N Z = true) :
    IsShellingStep U (e ((⊤ : CubeFace 3) : WithBot (CubeFace 3))) := by
  obtain ⟨h3, h4⟩ := stepTest_iff.1 hN
  rw [isShellingStep_iff_of_embedding e he, isShellingStep_cubeFace_iff (by simp)
    (fun a b hab hb => hU (e.monotone hab) hb) h0]
  refine ⟨fun Y hY hYU => ?_, ?_⟩
  · obtain ⟨Z, hZ, hYZ, hNZ⟩ := h2 Y hY.ne hYU
    obtain ⟨j, hj, h5⟩ := h3 Z hZ hNZ
    rw [← hYZ j hj] at h5
    have hj' : Y j ≠ 0 := by rwa [hYZ j hj]
    exact ⟨j, rfl, hj', (h1 j _ hj').2 h5⟩
  · refine h4.imp (fun h j s _ hs => (h1 j s hs).2 (h j s hs)) ?_
    rintro ⟨j, s, hs, h5, h6⟩
    exact ⟨j, s, rfl, hs, (h1 j s hs).2 h5, fun h => h6 ((h1 j _ (sign_neg_ne_zero hs)).1 h)⟩

/-- **A step of a shelling gives a positive test**, if the function `N` describes the facets in `U`
and is only true for faces in `U`. -/
theorem stepTest_of_isShellingStep (he : IsLowerSet (range e)) (hU : IsLowerSet U)
    (h0 : e ⊥ ∈ U) (h1 : ∀ j s, s ≠ 0 → (e (cubeFacet ⊤ j s) ∈ U ↔
      evalAt N (fixCoord ⊤ j s) = true))
    (h2 : ∀ Y : CubeFace 3, Y ≠ ⊤ → evalAt N Y = true → e Y ∈ U)
    (h : IsShellingStep U (e ((⊤ : CubeFace 3) : WithBot (CubeFace 3)))) :
    stepTest N = true := by
  rw [isShellingStep_iff_of_embedding e he, isShellingStep_cubeFace_iff (by simp)
    (fun a b hab hb => hU (e.monotone hab) hb) h0] at h
  obtain ⟨h3, h4⟩ := h
  refine stepTest_iff.2 ⟨fun Y hY hNY => ?_, ?_⟩
  · obtain ⟨j, -, hj, h5⟩ := h3 Y (lt_top_iff_ne_top.2 hY) (h2 Y hY hNY)
    exact ⟨j, hj, (h1 j _ hj).1 h5⟩
  · refine h4.imp (fun h j s hs => (h1 j s hs).1 (h j s rfl hs)) ?_
    rintro ⟨j, s, -, hs, h5, h6⟩
    exact ⟨j, s, hs, (h1 j s hs).1 h5, fun h => h6 ((h1 j _ (sign_neg_ne_zero hs)).2 h)⟩

/-! ### Families of cubes -/

/-- **Cells with the mutual position of unit cubes.** For `k ∈ S` the embedding `E k` describes the
faces of a cell of a complex by sign vectors. The face `Y` of the cell for `k` lies in the cell for
`k'` if and only if the corresponding face of the unit cube with the smallest vertex `k` lies in the
unit cube with the smallest vertex `k'`. -/
structure IsCubeFamily (E : (Fin 3 → ℕ) → WithBot (CubeFace 3) ↪o Q) (S : Set (Fin 3 → ℕ)) :
    Prop where
  /-- The faces of the cells are all described by sign vectors. -/
  isLowerSet_range : ∀ k ∈ S, IsLowerSet (range (E k))
  /-- The common faces. -/
  le_iff : ∀ k ∈ S, ∀ k' ∈ S, ∀ Y : CubeFace 3,
    E k Y ≤ E k' ((⊤ : CubeFace 3) : WithBot (CubeFace 3)) ↔
      ∀ i, k' i = k i ∨ (Y i = 1 ∧ k' i = k i + 1) ∨ (Y i = -1 ∧ k' i + 1 = k i)

/-- The cell of a family of cubes. -/
def cubeCell (E : (Fin 3 → ℕ) → WithBot (CubeFace 3) ↪o Q) (k : Fin 3 → ℕ) : Q :=
  E k ((⊤ : CubeFace 3) : WithBot (CubeFace 3))

namespace IsCubeFamily

variable {E : (Fin 3 → ℕ) → WithBot (CubeFace 3) ↪o Q} {S : Set (Fin 3 → ℕ)}
  (h : IsCubeFamily E S)
include h

theorem mono {S' : Set (Fin 3 → ℕ)} (hS : S' ⊆ S) : IsCubeFamily E S' :=
  ⟨fun k hk => h.isLowerSet_range k (hS hk), fun k hk k' hk' => h.le_iff k (hS hk) k' (hS hk')⟩

theorem eq_of_le (hk : k ∈ S) (hk' : k' ∈ S) (hle : cubeCell E k ≤ cubeCell E k') : k = k' :=
  funext fun i => (((h.le_iff k hk k' hk' ⊤).1 hle i).resolve_right (by
    rw [CubeFace.top_apply]
    rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide))).symm

/-- The facets that lie in another cell of the family. -/
theorem cubeFacet_le_iff (hk : k ∈ S) (hk' : k' ∈ S) (hne : k' ≠ k) {j : Fin 3} {s : SignType}
    (hs : s ≠ 0) : E k (cubeFacet ⊤ j s) ≤ cubeCell E k' ↔ IsNeighbor k (fixCoord ⊤ j s) k' := by
  rw [isNeighbor_fixCoord_iff hs, and_iff_right hne, cubeFacet, cubeCell, h.le_iff k hk k' hk']
  constructor
  · refine fun h => ⟨fun i hi => ?_, ?_⟩
    · have := h i
      rw [fixCoord_of_ne hi, CubeFace.top_apply] at this
      exact this.resolve_right (by rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide))
    · have := h j
      rwa [fixCoord_self] at this
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = j
    · subst hi
      rwa [fixCoord_self]
    · exact .inl (h1 i hi)

theorem le_of_isNeighbor (hk : k ∈ S) (hk' : k' ∈ S) (hY : IsNeighbor k Y k') :
    E k Y ≤ cubeCell E k' :=
  (h.le_iff k hk k' hk' Y).2 fun i => by
    rcases isNeighbor_iff_apply.1 (hY i) with ⟨-, h1⟩ | h1 | h1
    exacts [.inl h1, .inr (.inl h1), .inr (.inr h1)]

theorem exists_isNeighbor (hk : k ∈ S) (hk' : k' ∈ S) (hne : k' ≠ k)
    (hle : E k Y ≤ cubeCell E k') : ∃ Z : CubeFace 3, Z ≠ ⊤ ∧ Y ≤ Z ∧ IsNeighbor k Z k' := by
  have h1 : ∀ i, ∃ s : SignType, (s ≠ 0 → Y i = s) ∧ k' i + 1 = shift (k i) s := fun i => by
    rcases (h.le_iff k hk k' hk' Y).1 hle i with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, fun h => (h rfl).elim, isNeighbor_iff_apply.2 (.inl ⟨rfl, h1⟩)⟩
    · exact ⟨1, fun _ => h1, isNeighbor_iff_apply.2 (.inr (.inl ⟨rfl, h2⟩))⟩
    · exact ⟨-1, fun _ => h1, isNeighbor_iff_apply.2 (.inr (.inr ⟨rfl, h2⟩))⟩
  choose Z hZ hZ' using h1
  refine ⟨Z, ?_, hZ, hZ'⟩
  rintro rfl
  refine hne (funext fun i => ?_)
  have := hZ' i
  rw [CubeFace.top_apply, shift_zero] at this
  omega

end IsCubeFamily

variable {E : (Fin 3 → ℕ) → WithBot (CubeFace 3) ↪o Q} {K : Set Q}

/-- **Adding a list of cubes to a partial shelling.** Let `u₀` be a partial shelling, and let the
cubes with the codes in the list `l` belong to a family `E` of cells. The common faces of these
cells with the complex generated by `u₀` are described by the cubes with the codes in the list `u`:
a facet lies in the complex if and only if the cube at the neighbouring position is in `u`, and
every other common proper face lies in a face that belongs to the position of a cube in `u`. If the
test is positive, then `u₀` and the cells of `l` form a partial shelling. -/
theorem isShelling_append_cubes [OrderBot Q] {u₀ : List Q} {u l : List ℕ}
    (hsteps : steps (maskOf u) l = true) (hnd : l.Nodup) (hl8 : ∀ n ∈ l, ∀ i, decode n i ≤ 8)
    (hE : IsCubeFamily E {k | ∃ n ∈ l, decode n = k}) (hinj : InjOn decode {n | n ∈ l})
    (hmax : ∀ n ∈ l, Maximal (· ∈ K) (cubeCell E (decode n)))
    (hu₀ : ∀ a ∈ u₀, Maximal (· ∈ K) a) (hdisj : ∀ n ∈ l, cubeCell E (decode n) ∉ u₀)
    (hs : IsShelling {c | ∃ b ∈ u₀, c ≤ b} u₀) (hu : u = [] → u₀ = [])
    (h1 : ∀ n ∈ l, ∀ j s, s ≠ 0 → ((∃ b ∈ u₀, E (decode n) (cubeFacet ⊤ j s) ≤ b) ↔
      ∃ m ∈ u, IsNeighbor (decode n) (fixCoord ⊤ j s) (decode m)))
    (h2 : ∀ n ∈ l, ∀ Y : CubeFace 3, Y ≠ ⊤ → (∃ b ∈ u₀, E (decode n) Y ≤ b) →
      ∃ Z : CubeFace 3, Z ≠ ⊤ ∧ Y ≤ Z ∧ ∃ m ∈ u, IsNeighbor (decode n) Z (decode m)) :
    IsShelling {c | ∃ b ∈ u₀ ++ l.map fun n => cubeCell E (decode n), c ≤ b}
      (u₀ ++ l.map fun n => cubeCell E (decode n)) := by
  have hEinj : ∀ n ∈ l, ∀ m ∈ l, cubeCell E (decode n) ≤ cubeCell E (decode m) → n = m :=
    fun n hn m hm h => hinj hn hm (hE.eq_of_le ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩ h)
  have hmax' : ∀ a ∈ u₀ ++ l.map fun n => cubeCell E (decode n), Maximal (· ∈ K) a := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hu₀ a ha
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ha
      exact hmax n hn
  obtain ⟨hnd₀, hs⟩ := (isShelling_generated_iff hu₀).1 hs
  refine (isShelling_generated_iff hmax').2 ⟨List.nodup_append.2 ⟨hnd₀, ?_, ?_⟩,
    fun w a v he => ?_⟩
  · exact hnd.map_on fun n hn m hm h => hEinj n hn m hm h.le
  · rintro a ha b hb rfl
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
    exact hdisj n hn ha
  -- the position of the cell `a`
  have hcases : (∃ v', u₀ = w ++ a :: v') ∨ ∃ l₁ n l₂, l = l₁ ++ n :: l₂ ∧
      w = u₀ ++ l₁.map (fun n => cubeCell E (decode n)) ∧ a = cubeCell E (decode n) := by
    have key : ∀ x, l.map (fun n => cubeCell E (decode n)) = x ++ a :: v →
        ∃ l₁ n l₂, l = l₁ ++ n :: l₂ ∧ x = l₁.map (fun n => cubeCell E (decode n)) ∧
          a = cubeCell E (decode n) := by
      intro x hx
      obtain ⟨l₁, l', rfl, rfl, h3⟩ := List.map_eq_append_iff.1 hx
      obtain ⟨n, l₂, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 h3
      exact ⟨l₁, n, l₂, rfl, rfl, rfl⟩
    rcases List.append_eq_append_iff.1 he with ⟨x, rfl, hx⟩ | ⟨x, hx, hx'⟩
    · obtain ⟨l₁, n, l₂, h3, rfl, h4⟩ := key x hx
      exact .inr ⟨l₁, n, l₂, h3, rfl, h4⟩
    · cases x with
      | nil =>
        obtain ⟨l₁, n, l₂, h3, h4, h5⟩ := key [] hx'.symm
        exact .inr ⟨l₁, n, l₂, h3, by rw [← h4]; simpa using hx.symm, h5⟩
      | cons b x =>
        obtain ⟨rfl, -⟩ := List.cons.inj hx'
        exact .inl ⟨x, hx⟩
  rcases hcases with ⟨v', hv'⟩ | ⟨l₁, n, l₂, hl, rfl, rfl⟩
  · exact hs w a v' hv'
  have hn : n ∈ l := by simp [hl]
  have hl₁ : ∀ m ∈ l₁, m ∈ l ∧ decode m ≠ decode n := fun m hm => by
    have hm' : m ∈ l := by simp [hl, hm]
    refine ⟨hm', fun h => ?_⟩
    exact (List.nodup_append.1 (hl ▸ hnd)).2.2 m hm n (by simp) (hinj hm' hn h)
  have htest := (stepTest_of_steps hsteps hl).2
  have hlow := hE.isLowerSet_range _ ⟨n, hn, rfl⟩
  by_cases h0 : u₀ ++ l₁.map (fun n => cubeCell E (decode n)) = []
  · rw [h0]
    refine (isShellingStep_iff_of_embedding _ hlow).2 ?_
    simpa using isShellingStep_empty.2 (isShellable_Iio_cubeFace 3)
  have htest := htest.resolve_left fun h => h0 (by
    obtain ⟨h3, h4⟩ := List.append_eq_nil_iff.1 h
    rw [hu h3, h4]
    rfl)
  have hbit : ∀ Y : CubeFace 3, evalAt (bit (maskOf (u ++ l₁)) (n % 9) (n / 9 % 9) (n / 81)) Y =
      true ↔ ∃ m ∈ u ++ l₁, IsNeighbor (decode n) Y (decode m) := fun Y =>
    evalAt_bit_iff (hl8 n hn)
  refine isShellingStep_of_stepTest hlow (isLowerSet_generated _) ?_ htest (fun j s hs => ?_)
    fun Y hY hYU => ?_
  · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h0
    exact ⟨b, hb, (map_bot_of_isLowerSet_range hlow).trans_le bot_le⟩
  · rw [hbit]
    simp only [List.mem_append, or_and_right, exists_or, ← h1 n hn j s hs, mem_ofPred_eq]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨b, hb, hle⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      exact ⟨m, hm, (hE.cubeFacet_le_iff ⟨n, hn, rfl⟩ ⟨m, (hl₁ m hm).1, rfl⟩ (hl₁ m hm).2 hs).1 hle⟩
    · rintro ⟨m, hm, h3⟩
      exact ⟨_, List.mem_map_of_mem hm,
        (hE.cubeFacet_le_iff ⟨n, hn, rfl⟩ ⟨m, (hl₁ m hm).1, rfl⟩ (hl₁ m hm).2 hs).2 h3⟩
  · obtain ⟨b, hb, hle⟩ := hYU
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨Z, hZ, hYZ, m, hm, h3⟩ := h2 n hn Y hY ⟨b, hb, hle⟩
      exact ⟨Z, hZ, hYZ, (hbit Z).2 ⟨m, List.mem_append_left _ hm, h3⟩⟩
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      obtain ⟨Z, hZ, hYZ, h3⟩ :=
        hE.exists_isNeighbor ⟨n, hn, rfl⟩ ⟨m, (hl₁ m hm).1, rfl⟩ (hl₁ m hm).2 hle
      exact ⟨Z, hZ, hYZ, (hbit Z).2 ⟨m, List.mem_append_right _ hm, h3⟩⟩

end TopComb.Polytopes
