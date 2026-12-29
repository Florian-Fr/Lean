module

public import TopComb.ShellabilityObstructions.TwoDimensional

/-!
# Obstructions to shellability with five, six and seven vertices

The complex `bandComplex n` has the vertices `0, …, n - 1` and the facets `{i, i + 1, i + 2}`, where
sums are taken modulo `n`. For `n ≥ 5` it triangulates a cylinder if `n` is even and a Möbius strip
if `n` is odd. For `n = 5, 6, 7` it is an obstruction to shellability
(`TopComb.ShellabilityObstructions.exists_isObstruction_dimension_two`), so that the bound of seven
vertices for obstructions of dimension two is attained.

The bands are not shellable, since they have a cocycle modulo two that is not a coboundary: it
assigns `1` to the edges between `{n - 2, n - 1}` and `{0, 1}`. The proper induced subcomplexes are
shelled by a greedy search, in which sets of vertices are encoded by the binary digits of natural
numbers.

## References

* M. L. Wachs, *Obstructions to shellability*, arXiv:math/9707216, Theorem 5.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti.SetLike TauCeti.PreAbstractSimplicialComplex

namespace TopComb.ShellabilityObstructions

/-- The complex with the vertices `0, …, n - 1` and the facets `{i, i + 1, i + 2}`, where sums are
taken modulo `n`. -/
def bandComplex (n : ℕ) [NeZero n] : PreAbstractSimplicialComplex (Fin n) where
  faces := {σ | σ.Nonempty ∧ ∃ i : Fin n, σ ⊆ {i, i + 1, i + 2}}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hτσ hτ => ⟨hτ, hσ.2.imp fun _ h => hτσ.trans h⟩⟩

theorem mem_bandComplex {n : ℕ} [NeZero n] {σ : Finset (Fin n)} :
    σ ∈ bandComplex n ↔ σ.Nonempty ∧ ∃ i : Fin n, σ ⊆ {i, i + 1, i + 2} := Iff.rfl

theorem vertices_bandComplex (n : ℕ) [NeZero n] : (bandComplex n).vertices = Set.univ :=
  Set.eq_univ_of_forall fun i => ⟨singleton_nonempty i, i, by simp⟩

/-! ### Bands are not shellable -/

/-- The cocycle modulo two that counts the passages from the last two vertices to the first two. -/
def bandCocycle (n : ℕ) (p q : Fin n) : ZMod 2 :=
  if (p.1 + 2 = n + q.1 ∨ p.1 + 1 = n + q.1) ∨ (q.1 + 2 = n + p.1 ∨ q.1 + 1 = n + p.1) then 1 else 0

/-- A criterion for a band not to be shellable. -/
theorem not_isNonpureShellable_bandComplex {n : ℕ} [NeZero n]
    (hcard : ∀ i : Fin n, ({i, i + 1, i + 2} : Finset (Fin n)).card = 3)
    (hc : ∀ i : Fin n, ∀ p ∈ ({i, i + 1, i + 2} : Finset (Fin n)),
      ∀ q ∈ ({i, i + 1, i + 2} : Finset (Fin n)), ∀ r ∈ ({i, i + 1, i + 2} : Finset (Fin n)),
        p ≠ q → q ≠ r → p ≠ r → bandCocycle n p q + bandCocycle n q r = bandCocycle n p r)
    (hne : ∀ i : Fin n, i ≠ i + 1) (hsum : ∑ i : Fin n, bandCocycle n i (i + 1) = 1) :
    ¬ IsNonpureShellable (bandComplex n) := by
  intro h
  have hdim : ∀ σ ∈ bandComplex n, σ.card ≤ 3 := fun σ ⟨_, i, hi⟩ =>
    (card_le_card hi).trans (hcard i).le
  have hT := shellableFamily_triangles hdim (W := univ)
    (by rwa [subcomplexOn_eq_self (by simp)])
  have hmem : ∀ F ∈ triangles (bandComplex n) univ, ∃ i : Fin n, F = {i, i + 1, i + 2} := by
    intro F hF
    obtain ⟨-, ⟨-, i, hi⟩, h3⟩ := mem_triangles.mp hF
    exact ⟨i, eq_of_subset_of_card_le hi (by rw [hcard i, h3])⟩
  obtain ⟨f, hf⟩ := hT.exists_coboundary (fun F hF => (mem_triangles.mp hF).2.2)
    (c := bandCocycle n) (fun p q => by simp only [bandCocycle, or_comm]) (by
      intro F hF
      obtain ⟨i, rfl⟩ := hmem F hF
      exact hc i)
  have hedge : ∀ i : Fin n, bandCocycle n i (i + 1) = f i + f (i + 1) := fun i =>
    hf {i, i + 1, i + 2} (mem_triangles.mpr ⟨subset_univ _,
      ⟨insert_nonempty _ _, i, Subset.rfl⟩, hcard i⟩) i (by simp) (i + 1) (by simp) (hne i)
  have : ∑ i : Fin n, bandCocycle n i (i + 1) = 0 := by
    rw [sum_congr rfl fun i _ => hedge i, sum_add_distrib,
      show ∑ i : Fin n, f (i + 1) = ∑ i, f i from Equiv.sum_comp (Equiv.addRight 1) f,
      CharTwo.add_self_eq_zero]
  rw [hsum] at this
  exact one_ne_zero this

/-! ### A greedy search for shellings -/

/-- The set of the binary digits `1` of `m` below the place `n`. -/
def bitSet (n m : ℕ) : Finset (Fin n) := univ.filter fun i => m.testBit i

theorem mem_bitSet {n m : ℕ} {i : Fin n} : i ∈ bitSet n m ↔ m.testBit i = true := by
  simp [bitSet]

/-- A sufficient test for `Attachable`, for sets that are encoded by binary digits. -/
def attachTest (n : ℕ) (T : List ℕ) (F : ℕ) : Bool :=
  (List.finRange n).any (fun x => F.testBit x) &&
    T.all fun G => (List.finRange n).any (fun x => G.testBit x && !F.testBit x) &&
      T.any fun H => (List.finRange n).any fun x =>
        F.testBit x && !G.testBit x && (F &&& (H ||| 2 ^ x.1) == F)

theorem attachable_of_attachTest {n : ℕ} {T : List ℕ} {F : ℕ} (h : attachTest n T F = true) :
    Attachable (T.map (bitSet n)).toFinset (bitSet n F) := by
  simp only [attachTest, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_finRange,
    true_and, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨x, hx⟩, h⟩ := h
  refine ⟨⟨x, mem_bitSet.mpr hx⟩, fun G hG hsub => ?_, fun G hG => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
    obtain ⟨⟨y, hy, hy'⟩, -⟩ := h g hg
    have := mem_bitSet.mp (hsub (mem_bitSet.mpr hy))
    simp [hy'] at this
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hG)
    obtain ⟨-, k, hk, y, ⟨hy, hy'⟩, he⟩ := h g hg
    refine ⟨bitSet n k, List.mem_toFinset.mpr (List.mem_map_of_mem hk), y, mem_bitSet.mpr hy,
      fun h' => by simpa [hy'] using mem_bitSet.mp h', fun z hz hzy => ?_⟩
    have h1 := congrArg (Nat.testBit · z.1) he
    simp only [Nat.testBit_and, Nat.testBit_or, mem_bitSet.mp hz, Bool.true_and,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h1
    exact mem_bitSet.mpr (h1.resolve_right fun e => hzy (Fin.ext e.symm))

/-- The greedy search: the first set of the second list that can be attached to the sets of the
first list is moved to it, until the second list is empty. -/
def greedyTest (n : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | k + 1, T, F :: L =>
    match (F :: L).find? (attachTest n T) with
    | none => false
    | some G => greedyTest n k (G :: T) ((F :: L).erase G)

theorem shellableFamily_of_greedyTest {n k : ℕ} {T L : List ℕ}
    (hT : ShellableFamily (T.map (bitSet n)).toFinset) (h : greedyTest n k T L = true) :
    ShellableFamily ((T ++ L).map (bitSet n)).toFinset := by
  induction k generalizing T L with
  | zero =>
    cases L with
    | nil => simpa using hT
    | cons F L => simp [greedyTest] at h
  | succ k ih =>
    cases L with
    | nil => simpa using hT
    | cons F L =>
      rw [greedyTest] at h
      split at h
      · simp at h
      · rename_i G hG
        have hT' : ShellableFamily ((G :: T).map (bitSet n)).toFinset := by
          rw [List.map_cons, List.toFinset_cons]
          exact hT.insert (attachable_of_attachTest (List.find?_some hG))
        convert ih hT' h using 1
        have hp := (List.perm_cons_erase (List.mem_of_find?_eq_some hG)).map (bitSet n)
        ext σ
        have h1 := hp.mem_iff (a := σ)
        simp only [List.map_cons, List.mem_cons] at h1
        simp only [List.mem_toFinset, List.map_append, List.mem_append, List.map_cons,
          List.mem_cons, h1]
        tauto

/-- The triangle `{i, i + 1, i + 2}` modulo `n`, encoded by binary digits. -/
def bandTriangle (n i : ℕ) : ℕ := 2 ^ i ||| 2 ^ ((i + 1) % n) ||| 2 ^ ((i + 2) % n)

/-- The maximal nonempty sets among the intersections of the triangles of the band with the set
encoded by `w`. The larger sets come first. -/
def bandTraces (n w : ℕ) : List ℕ :=
  let L := ((List.range n).map fun i => bandTriangle n i &&& w).dedup.filter (· ≠ 0)
  let M := L.filter fun a => !L.any fun b => a &&& b == a && a != b
  [3, 2, 1].flatMap fun k => M.filter fun a => (List.range n).countP (a.testBit ·) == k

/-- The test for the shellability of the induced subcomplex of the band on the set encoded by `w`:
the sets of `bandTraces n w` are traces of triangles, they contain all traces, and they can be
shelled. -/
def bandTest (n w : ℕ) : Bool :=
  (bandTraces n w).all (fun a => (List.range n).any fun i => bandTriangle n i &&& w == a) &&
    ((List.range n).all fun i => bandTriangle n i &&& w == 0 ||
      (bandTraces n w).any fun a => bandTriangle n i &&& w &&& a == bandTriangle n i &&& w) &&
    greedyTest n n [] (bandTraces n w)

theorem isNonpureShellable_of_bandTest {n : ℕ} [NeZero n]
    (htri : ∀ i x : Fin n, (bandTriangle n i).testBit x =
      decide (x ∈ ({i, i + 1, i + 2} : Finset _)))
    {w : ℕ} (h : bandTest n w = true) :
    IsNonpureShellable (subcomplexOn (bandComplex n) (bitSet n w)) := by
  simp only [bandTest, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hfam := shellableFamily_of_greedyTest (T := []) (by simpa using .empty) h3
  rw [List.nil_append] at hfam
  -- the trace of a triangle
  have htr : ∀ i : Fin n, bitSet n (bandTriangle n i &&& w) = {i, i + 1, i + 2} ∩ bitSet n w := by
    intro i
    ext x
    rw [mem_bitSet, Nat.testBit_and, Bool.and_eq_true, htri, decide_eq_true_eq, mem_inter,
      mem_bitSet]
  refine isNonpureShellable_iff_exists_family.mpr ⟨_, hfam, fun σ => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hne, i, hi⟩, hw⟩
    refine ⟨hne, ?_⟩
    have hσ : σ ⊆ bitSet n (bandTriangle n i &&& w) := by
      rw [htr]
      exact subset_inter hi (coe_subset.mp hw)
    rcases h2 i i.2 with h0 | ⟨a, ha, he⟩
    · obtain ⟨x, hx⟩ := hne
      have := mem_bitSet.mp (hσ hx)
      simp [h0] at this
    · refine ⟨bitSet n a, List.mem_toFinset.mpr (List.mem_map_of_mem ha), hσ.trans fun x hx => ?_⟩
      rw [mem_bitSet, ← he, Nat.testBit_and, Bool.and_eq_true] at hx
      exact mem_bitSet.mpr hx.2
  · rintro ⟨hne, F, hF, hsub⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hF)
    obtain ⟨i, hi, rfl⟩ := h1 a ha
    rw [htr ⟨i, hi⟩] at hsub
    exact ⟨⟨hne, ⟨i, hi⟩, hsub.trans inter_subset_left⟩,
      coe_subset.mpr (hsub.trans inter_subset_right)⟩

/-- Each set of vertices is encoded by a number below `2 ^ n`. -/
theorem exists_bitSet_eq {n : ℕ} (S : Set (Fin n)) (hS : S ≠ Set.univ) :
    ∃ w < 2 ^ n - 1, (bitSet n w : Set (Fin n)) = S := by
  classical
  let w := Nat.ofBits fun i : Fin n => decide (i ∈ S)
  have hw : ∀ i : Fin n, w.testBit i = decide (i ∈ S) := fun i => Nat.testBit_ofBits_lt _ _ i.2
  have hset : (bitSet n w : Set (Fin n)) = S := by
    ext i
    rw [mem_coe, mem_bitSet, hw, decide_eq_true_eq]
  refine ⟨w, lt_of_le_of_ne (Nat.le_sub_one_of_lt (Nat.ofBits_lt_two_pow _)) fun he => hS ?_, hset⟩
  refine Set.eq_univ_of_forall fun i => ?_
  have := hw i
  rw [he, Nat.testBit_two_pow_sub_one] at this
  simpa using this

/-- A criterion for a band to be an obstruction to shellability. -/
theorem isObstruction_bandComplex_of_test {n : ℕ} [NeZero n]
    (h : ¬ IsNonpureShellable (bandComplex n))
    (htri : ∀ i x : Fin n, (bandTriangle n i).testBit x =
      decide (x ∈ ({i, i + 1, i + 2} : Finset _)))
    (htest : (List.range (2 ^ n - 1)).all (bandTest n) = true) : IsObstruction (bandComplex n) := by
  refine isObstruction_iff.mpr ⟨h, fun S hS => ?_⟩
  rw [vertices_bandComplex, Set.univ_subset_iff] at hS
  obtain ⟨w, hw, rfl⟩ := exists_bitSet_eq S hS
  exact isNonpureShellable_of_bandTest htri (List.all_eq_true.mp htest w (List.mem_range.mpr hw))

theorem dimension_bandComplex {n : ℕ} [NeZero n]
    (hcard : ∀ i : Fin n, ({i, i + 1, i + 2} : Finset (Fin n)).card = 3) :
    dimension (bandComplex n) = 2 := by
  refine Eq.trans (dimension_eq_iff (d := 2).mpr ⟨fun σ ⟨_, i, hi⟩ =>
    (card_le_card hi).trans (hcard i).le, _, ⟨insert_nonempty _ _, 0, Subset.rfl⟩, hcard 0⟩) ?_
  norm_cast

/-- The Möbius strip with five vertices is an obstruction to shellability. -/
theorem isObstruction_bandComplex_five : IsObstruction (bandComplex 5) :=
  isObstruction_bandComplex_of_test (not_isNonpureShellable_bandComplex (by decide) (by decide)
    (by decide) (by decide)) (by decide) (by decide)

/-- The cylinder with six vertices is an obstruction to shellability. -/
theorem isObstruction_bandComplex_six : IsObstruction (bandComplex 6) :=
  isObstruction_bandComplex_of_test (not_isNonpureShellable_bandComplex (by decide) (by decide)
    (by decide) (by decide)) (by decide) (by decide)

/-- The Möbius strip with seven vertices is an obstruction to shellability. -/
theorem isObstruction_bandComplex_seven : IsObstruction (bandComplex 7) :=
  isObstruction_bandComplex_of_test (not_isNonpureShellable_bandComplex (by decide) (by decide)
    (by decide) (by decide)) (by decide) (by decide)

/-- **Theorem 5 of arXiv:math/9707216** (M. L. Wachs). For `n = 5, 6, 7` there is an obstruction to
shellability of dimension two with `n` vertices. -/
theorem exists_isObstruction_dimension_two {n : ℕ} (hn : n = 5 ∨ n = 6 ∨ n = 7) :
    ∃ K : PreAbstractSimplicialComplex (Fin n), IsObstruction K ∧ dimension K = 2 ∧
      K.vertices.ncard = n := by
  rcases hn with rfl | rfl | rfl
  · exact ⟨_, isObstruction_bandComplex_five, dimension_bandComplex (by decide), by
      rw [vertices_bandComplex, Set.ncard_univ, Nat.card_fin]⟩
  · exact ⟨_, isObstruction_bandComplex_six, dimension_bandComplex (by decide), by
      rw [vertices_bandComplex, Set.ncard_univ, Nat.card_fin]⟩
  · exact ⟨_, isObstruction_bandComplex_seven, dimension_bandComplex (by decide), by
      rw [vertices_bandComplex, Set.ncard_univ, Nat.card_fin]⟩

end TopComb.ShellabilityObstructions
