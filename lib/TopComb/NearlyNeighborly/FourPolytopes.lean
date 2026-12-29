module

public import TopComb.NearlyNeighborly.EdgeSewingPolytopes
public import TopComb.Polytopes.IntegralFacetLists
public import TopComb.StrictImplications.MaskChains

/-!
# Four neighborly 5-polytopes with eight or nine vertices

There are points with small integral coordinates in `ℝ^5` whose convex hulls are simplicial
polytopes with eight or nine vertices any two of which are joined by an edge. In each of them there
are two edges for the sewing in `TopComb.NearlyNeighborly.HasEdgePair`.

* `TopComb.NearlyNeighborly.hasEdgePair_of_check`: the conditions for a list of facets.
* `TopComb.NearlyNeighborly.hasPair_firstPoints`, `TopComb.NearlyNeighborly.hasPair_secondPoints`,
  `TopComb.NearlyNeighborly.hasPair_thirdPoints`, `TopComb.NearlyNeighborly.hasPair_fourthPoints`:
  the polytopes, with `3, 6, 1, 1` missing faces with four vertices.

## References

* I. Novik, H. Zheng, *Missing faces of neighborly and nearly neighborly polytopes and spheres*,
  arXiv:2505.20699, Section 6.
-/

@[expose] public section

open Finset TopComb.Leray TopComb.Polytopes TopComb.StrictImplications
  TauCeti.PreAbstractSimplicialComplex

namespace TopComb.NearlyNeighborly

/-! ### Tests for explicit lists of facets -/

section Check

variable {n : ℕ} {L : List (ℕ × ℤ × List ℤ)} {a b c d p q e f r s : Fin n} {m T k : ℕ}

instance decidableMemFacesOf {𝓕 : Finset (Finset (Fin n))} (t : Finset (Fin n)) :
    Decidable (t ∈ facesOf (𝓕 : Set (Finset (Fin n)))) :=
  decidable_of_iff (∃ W ∈ 𝓕, t ⊆ W) Iff.rfl

/-- The test that a mask belongs to a face. -/
def faceTest (L : List (ℕ × ℤ × List ℤ)) (x : ℕ) : Bool := L.any fun r => x &&& r.1 == x

/-- The test that a mask belongs to a missing face with four vertices. -/
def fourTest (n : ℕ) (L : List (ℕ × ℤ × List ℤ)) (x : ℕ) : Bool :=
  digitCount n x == 4 && !faceTest L x &&
    (List.range n).all fun i => !x.testBit i || faceTest L (x ^^^ 2 ^ i)

/-- The test that a mask belongs to an open triangle for the edge with the mask `y`. -/
def openTest (n : ℕ) (L : List (ℕ × ℤ × List ℤ)) (y x : ℕ) : Bool :=
  digitCount n x == 3 && faceTest L x && !faceTest L (x ||| y) &&
    (List.range n).all fun i => !x.testBit i || faceTest L ((x ^^^ 2 ^ i) ||| y)

theorem faceTest_iff {x : ℕ} (hx : x < 2 ^ n) :
    faceTest L x = true ↔ maskFace n x ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) := by
  have h (y : ℕ) : maskSet n y = maskFace n y := by
    ext i
    rw [mem_maskSet, mem_maskFace]
  rw [faceTest, List.any_eq_true]
  constructor
  · rintro ⟨r, hr, h1⟩
    exact ⟨_, mem_maskFamily.2 ⟨r, hr, h r.1⟩,
      (maskFace_subset_maskFace_iff hx).2 (by simpa using h1)⟩
  · rintro ⟨W, hW, h1⟩
    obtain ⟨r, hr, rfl⟩ := mem_maskFamily.1 hW
    rw [h] at h1
    exact ⟨r, hr, by simpa using (maskFace_subset_maskFace_iff hx).1 h1⟩

theorem maskFace_or (x y : ℕ) : maskFace n (x ||| y) = maskFace n x ∪ maskFace n y := by
  ext i
  simp

private theorem forall_erase_iff {x : ℕ} {P : Finset (Fin n) → Prop} {t : ℕ → Bool}
    (h : ∀ i : Fin n, x.testBit i = true → (t i = true ↔ P ((maskFace n x).erase i))) :
    ((List.range n).all fun i => !x.testBit i || t i) = true ↔
      ∀ i ∈ maskFace n x, P ((maskFace n x).erase i) := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h1 i hi
    rw [mem_maskFace] at hi
    exact (h i hi).1 ((h1 i i.2).resolve_left (by simp [hi]))
  · intro h1 i hi
    by_cases h2 : x.testBit i = true
    · exact Or.inr ((h ⟨i, hi⟩ h2).2 (h1 ⟨i, hi⟩ (mem_maskFace.2 h2)))
    · exact Or.inl (by simpa using h2)

theorem fourTest_iff {x : ℕ} (hx : x < 2 ^ n) : fourTest n L x = true ↔
    IsMissingFour (facesOf (maskFamily n L : Set (Finset (Fin n)))) (maskFace n x) := by
  have h1 := forall_erase_iff (x := x) (t := fun i => faceTest L (x ^^^ 2 ^ i))
    (P := fun s => s ∈ facesOf (maskFamily n L : Set (Finset (Fin n)))) fun i hi => by
      rw [faceTest_iff (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right one_lt_two i.2)),
        maskFace_xor_two_pow i hi]
  rw [fourTest, Bool.and_eq_true, Bool.and_eq_true, h1, IsMissingFour, card_maskFace, beq_iff_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, faceTest_iff hx, and_assoc]

theorem openTest_iff {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (hab : maskFace n y = {a, b}) :
    openTest n L y x = true ↔
      IsOpenTriangle (facesOf (maskFamily n L : Set (Finset (Fin n)))) a b (maskFace n x) := by
  have h1 := forall_erase_iff (x := x) (t := fun i => faceTest L ((x ^^^ 2 ^ i) ||| y))
    (P := fun s => s ∪ {a, b} ∈ facesOf (maskFamily n L : Set (Finset (Fin n)))) fun i hi => by
      rw [faceTest_iff (Nat.or_lt_two_pow
        (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right one_lt_two i.2)) hy), maskFace_or,
        maskFace_xor_two_pow i hi, hab]
  rw [openTest, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, h1, IsOpenTriangle,
    card_maskFace, beq_iff_eq, Bool.not_eq_true', ← Bool.not_eq_true, faceTest_iff hx,
    faceTest_iff (Nat.or_lt_two_pow hx hy), maskFace_or, hab, and_assoc, and_assoc]

/-- Counting sets by their masks. -/
theorem ncard_eq_countP {P : Finset (Fin n) → Prop} {t : ℕ → Bool}
    (h : ∀ x < 2 ^ n, t x = true ↔ P (maskFace n x)) :
    {u | P u}.ncard = (List.range (2 ^ n)).countP t := by
  have h1 : {u | P u} =
      maskFace n '' ((Finset.range (2 ^ n)).filter fun x => t x = true : Set ℕ) := by
    ext u
    obtain ⟨x, hx, rfl⟩ := exists_maskFace_eq u
    constructor
    · exact fun hu => ⟨x, by simpa using ⟨hx, (h x hx).2 hu⟩, rfl⟩
    · rintro ⟨y, hy, h2⟩
      simp only [coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hy
      rw [← h2]
      exact (h y hy.1).1 hy.2
  rw [h1, Set.InjOn.ncard_image, Set.ncard_coe_finset, List.countP_eq_length_filter]
  · rfl
  · intro x hx y hy hxy
    simp only [coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    exact maskFace_injOn hx.1 hy.1 hxy

/-- **The tests for `HasEdgePair`.** The masks of `{a, b}`, `{c, d}` and `{e, f}` are `x, y, z`. -/
theorem hasEdgePair_of_check {x y z : ℕ} (hx : x < 2 ^ n ∧ maskFace n x = {a, b})
    (hy : y < 2 ^ n ∧ maskFace n y = {c, d}) (hz : z < 2 ^ n ∧ maskFace n z = {e, f})
    (hc : ∀ W ∈ maskFamily n L, #W ≤ 5) (hab : a ≠ b)
    (h0 : ∀ x y, {x, y} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) ∧
      {a, b, x} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))))
    (h1 : [a, b, c, d, p, q].Nodup ∧ {a, b, c, d, p} ∈ facesOf (maskFamily n L : Set _) ∧
      {a, b, c, d, q} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) ∧
      ∀ x, {a, b, c, d, x} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) →
        x ∈ ({a, b, c, d, p, q} : Finset (Fin n)))
    (h2 : [a, b, e, f, r, s].Nodup ∧ {a, b, e, f, r} ∈ facesOf (maskFamily n L : Set _) ∧
      {a, b, e, f, s} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) ∧
      ∀ x, {a, b, e, f, x} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) →
        x ∈ ({a, b, e, f, r, s} : Finset (Fin n)))
    (h3 : {a, b, p, q} ∈ facesOf (maskFamily n L : Set (Finset (Fin n))) ∧
      {a, b, r, s} ∉ facesOf (maskFamily n L : Set (Finset (Fin n))) ∧
      (¬{c, d} ⊆ ({e, f, r} : Finset (Fin n)) ∧ ¬{c, d} ⊆ ({e, f, s} : Finset (Fin n))) ∧
      ¬{e, f} ⊆ ({c, d, p} : Finset (Fin n)) ∧ ¬{e, f} ⊆ ({c, d, q} : Finset (Fin n)) ∧
        ¬{e, f} ⊆ ({p, q} : Finset (Fin n)))
    (h4 : ((List.range (2 ^ n)).all fun w => !fourTest n L w || !(x &&& w == x)) = true)
    (h5 : ((List.range (2 ^ n)).all fun w => !openTest n L x w || !(y &&& w == y)) = true)
    (h6 : (List.range (2 ^ n)).countP (fourTest n L) = m)
    (h7 : (List.range (2 ^ n)).countP (openTest n L x) = T)
    (h8 : (List.range (2 ^ n)).countP (fun w => openTest n L x w && z &&& w == z) = k) :
    HasEdgePair (facesOf (maskFamily n L : Set (Finset (Fin n)))) a b c d p q e f r s m T k := by
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne] at h4 h5
  refine ⟨⟨isLowerSet_facesOf _, ?_, hab, fun x y => (h0 x y).1, fun x => (h0 x x).2,
      fun u h h' h'' => ?_⟩, ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2,
    fun t ht => ?_, ?_, ?_, ?_⟩
  · rintro t ⟨W, hW, htW⟩
    exact (card_le_card htW).trans (hc W hW)
  · obtain ⟨w, hw, rfl⟩ := exists_maskFace_eq u
    rw [← hx.2, maskFace_subset_maskFace_iff hx.1]
    exact (h4 w hw).resolve_left (by simp [(fourTest_iff hw).2 ⟨h, h', h''⟩])
  · obtain ⟨w, hw, rfl⟩ := exists_maskFace_eq t
    rw [← hy.2, maskFace_subset_maskFace_iff hy.1]
    exact (h5 w hw).resolve_left (by simp [(openTest_iff hw hx.1 hx.2).2 ht])
  · rw [← h6]
    exact ncard_eq_countP fun w hw => fourTest_iff hw
  · rw [← h7]
    exact ncard_eq_countP fun w hw => openTest_iff hw hx.1 hx.2
  · rw [← h8]
    refine ncard_eq_countP (P := fun t => IsOpenTriangle _ a b t ∧ {e, f} ⊆ t) fun w hw => ?_
    rw [Bool.and_eq_true, openTest_iff hw hx.1 hx.2, ← hz.2, maskFace_subset_maskFace_iff hz.1,
      beq_iff_eq]

end Check

/-! ### Four polytopes -/

/-- Eight points in `ℝ^5`: the vertices of a polytope with
eight vertices and three missing faces with four vertices. -/
def firstPoints : Fin 8 → Fin 5 → ℤ :=
  ![![1, 0, 1, 0, 1],
    ![3, 1, 1, 0, 1],
    ![1, 4, 2, 0, 0],
    ![2, 0, 4, 0, 1],
    ![1, 0, 1, 3, 1],
    ![1, 0, 0, 1, 4],
    ![0, 1, 3, 1, 0],
    ![0, 1, 3, 0, 3]]

/-- The facets of the hull, as binary numbers, with supporting functions. -/
def firstPointsFacetList : List (ℕ × ℤ × List ℤ) :=
  [(55, -17, [1, -2, 12, 0, 4]), (59, 5, [-9, 18, 3, 0, 1]), (62, 415, [-81, -60, -47, -74, -65]),
    (79, -23, [-3, 6, 1, 14, 25]), (87, -17, [-1, 2, 5, 0, 13]), (91, -9, [-3, 6, 1, 0, 11]),
    (94, 5, [-3, 0, -1, -2, 5]), (117, -17, [9, -1, 6, 0, 2]), (143, 0, [0, 0, 0, 1, 0]),
    (167, -10, [4, -8, 19, 58, -13]), (171, 15, [-6, 12, 2, 35, -11]),
    (174, 116, [-22, -17, -13, -14, -20]), (185, -5, [9, 17, -3, 0, -1]),
    (188, 365, [-63, -53, -45, -66, -59]), (205, -37, [27, 7, -9, 57, 19]),
    (217, -2, [3, 5, -1, 0, 0]), (220, 253, [-9, -34, -54, -57, -19]),
    (229, -79, [51, -5, 24, 12, 4]), (241, -1, [1, 1, 0, 0, 0]), (244, -11, [39, -13, 12, -12, -4])]

theorem checkFacetList_firstPoints : checkFacetList firstPoints firstPointsFacetList = true := by
  decide +kernel

/-- The conditions for the two edges `{2, 6}` and `{2, 5}` in the link of `{0, 1}`. -/
theorem hasEdgePair_firstPoints : HasEdgePair
    (facesOf (maskFamily 8 firstPointsFacetList : Set (Finset (Fin 8))))
    0 1 2 6 4 3 2 5 7 4 3 2 1 :=
  hasEdgePair_of_check (x := 3) (y := 68) (z := 36) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem hasPair_firstPoints : HasPair 8 3 2 1 :=
  ⟨Fin 8, inferInstance, inferInstance, _, _, _, _, _, _, _, _, _, _, _, _, by simp,
    isSimplicialFacetSystem_of_check checkFacetList_firstPoints, hasEdgePair_firstPoints⟩

/-- Nine points in `ℝ^5`: the vertices of a polytope with
nine vertices and six missing faces with four vertices. -/
def secondPoints : Fin 9 → Fin 5 → ℤ :=
  ![![1, 2, 0, 0, 3],
    ![5, 0, 1, 3, 1],
    ![1, 10, 1, 2, 1],
    ![3, 1, 7, 4, 4],
    ![1, 2, 1, 10, 1],
    ![1, 2, 2, 3, 8],
    ![0, 6, 2, 7, 0],
    ![1, 1, 0, 6, 6],
    ![0, 8, 1, 5, 1]]

/-- The facets of the hull, as binary numbers, with supporting functions. -/
def secondPointsFacetList : List (ℕ × ℤ × List ℤ) :=
  [(47, 3051, [-1023, -318, -208, 912, -464]), (79, -4756, [427, 237, -650, 662, 1285]),
    (91, -916, [137, 127, -70, 42, 175]), (94, 518, [-81, -36, -25, -36, 20]),
    (121, -413, [208, 77, -56, 9, 17]), (151, -9, [-27, -12, 160, -12, 20]),
    (155, -363, [66, 111, -10, 6, 25]), (158, 2001, [-297, -132, 10, -132, -130]),
    (167, 2229, [-609, -228, 736, 156, -388]), (171, -993, [147, 510, -26, 114, -58]),
    (174, 8523, [-1275, -564, 46, -540, -574]), (185, -483, [222, 105, -56, 9, 17]),
    (188, 15, [-2, -1, 0, -1, -1]), (241, -581, [320, 105, -56, 9, 17]), (279, -3, [0, 0, 2, 0, 1]),
    (301, -306, [323, -7, -152, 103, -1]), (316, 558, [-39, -39, -14, -39, -37]),
    (327, -444, [28, 13, 120, 18, 130]), (333, -387, [259, 4, -130, 89, 40]),
    (339, -796, [52, 27, 240, 22, 230]), (342, -2, [0, 0, 1, 0, 1]),
    (348, 127, [-9, -9, -5, -9, -5]), (361, -783, [700, 22, -301, 179, 13]),
    (376, 2230, [-28, -143, -105, -166, -151]), (405, -6, [-3, -3, 40, -3, 5]),
    (421, 174, [231, -57, 184, 39, -97]), (436, 14, [-1, -1, 0, -1, -1]),
    (465, -65, [41, 6, 18, -1, 4]), (481, -461, [440, 45, 29, 19, -23]),
    (496, 358, [40, -20, -7, -32, -31])]

theorem checkFacetList_secondPoints : checkFacetList secondPoints secondPointsFacetList = true := by
  decide +kernel

/-- The conditions for the two edges `{2, 5}` and `{2, 4}` in the link of `{0, 1}`. -/
theorem hasEdgePair_secondPoints : HasEdgePair
    (facesOf (maskFamily 9 secondPointsFacetList : Set (Finset (Fin 9))))
    0 1 2 5 7 3 2 4 8 7 6 3 2 :=
  hasEdgePair_of_check (x := 3) (y := 36) (z := 20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem hasPair_secondPoints : HasPair 9 6 3 2 :=
  ⟨Fin 9, inferInstance, inferInstance, _, _, _, _, _, _, _, _, _, _, _, _, by simp,
    isSimplicialFacetSystem_of_check checkFacetList_secondPoints, hasEdgePair_secondPoints⟩

/-- Eight points in `ℝ^5`: the vertices of a polytope with
eight vertices and one missing face with four vertices. -/
def thirdPoints : Fin 8 → Fin 5 → ℤ :=
  ![![1, 0, 0, 0, 1],
    ![3, 1, 0, 1, 1],
    ![0, 2, 1, 1, 0],
    ![1, 1, 2, 1, 0],
    ![0, 0, 0, 3, 0],
    ![1, 1, 0, 1, 3],
    ![1, 2, 0, 3, 1],
    ![0, 0, 2, 1, 2]]

/-- The facets of the hull, as binary numbers, with supporting functions. -/
def thirdPointsFacetList : List (ℕ × ℤ × List ℤ) :=
  [(31, -21, [-5, 3, 8, 7, 26]), (47, 4, [-2, -5, -3, 9, -2]), (87, -12, [1, -6, 20, 4, 11]),
    (94, 15, [-8, -6, 2, -5, 20]), (103, -2, [1, -6, 10, 4, 1]), (110, 25, [-4, -10, -6, 1, -4]),
    (115, 0, [0, 0, 1, 0, 0]), (117, -12, [11, -6, 20, 4, 1]), (155, 3, [-7, 15, -5, -1, 4]),
    (157, -15, [8, 6, -2, 5, 7]), (171, 4, [-2, -2, -3, 6, -2]), (173, 5, [-1, -7, -6, 15, -4]),
    (179, 6, [-3, 8, 1, -2, -3]), (181, -15, [18, 1, 8, 5, -3]), (218, 39, [-10, 6, -11, -13, -2]),
    (220, 21, [5, -3, -8, -7, 1]), (234, 11, [-2, -2, -3, -1, -2]),
    (236, 41, [-2, -14, -12, -1, -8]), (242, 9, [-2, 2, -1, -3, -2]), (244, 9, [13, -4, 2, -3, -5])]

theorem checkFacetList_thirdPoints : checkFacetList thirdPoints thirdPointsFacetList = true := by
  decide +kernel

/-- The conditions for the two edges `{2, 6}` and `{3, 4}` in the link of `{0, 1}`. -/
theorem hasEdgePair_thirdPoints : HasEdgePair
    (facesOf (maskFamily 8 thirdPointsFacetList : Set (Finset (Fin 8))))
    0 1 2 6 4 5 3 4 2 7 1 1 0 :=
  hasEdgePair_of_check (x := 3) (y := 68) (z := 24) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem hasPair_thirdPoints : HasPair 8 1 1 0 :=
  ⟨Fin 8, inferInstance, inferInstance, _, _, _, _, _, _, _, _, _, _, _, _, by simp,
    isSimplicialFacetSystem_of_check checkFacetList_thirdPoints, hasEdgePair_thirdPoints⟩

/-- Nine points in `ℝ^5`: the vertices of a polytope with
nine vertices and one missing face with four vertices. -/
def fourthPoints : Fin 9 → Fin 5 → ℤ :=
  ![![2, 0, 0, 1, 2],
    ![3, 1, 2, 2, 4],
    ![0, 3, 2, 2, 0],
    ![0, 2, 4, 2, 1],
    ![2, 0, 1, 4, 1],
    ![1, 2, 1, 0, 4],
    ![1, 3, 2, 3, 3],
    ![0, 1, 3, 2, 4],
    ![0, 1, 4, 1, 3]]

/-- The facets of the hull, as binary numbers, with supporting functions. -/
def fourthPointsFacetList : List (ℕ × ℤ × List ℤ) :=
  [(31, 11, [-62, -3, -24, 23, 45]), (47, -11, [-46, -15, -21, 49, 27]),
    (87, 19, [-14, -11, 8, -1, 5]), (94, 163, [-46, -27, -24, -17, 21]),
    (103, 43, [-34, -33, 21, 7, 9]), (110, 39, [-10, -13, -7, 7, 1]), (115, 23, [1, 0, 12, -7, -9]),
    (117, -6, [5, 0, 5, -2, -1]), (179, 6, [1, 1, 3, -2, -3]), (181, -59, [47, 3, 42, -17, -9]),
    (218, 307, [-16, 3, -48, -53, -15]), (220, 2, [1, 0, 0, -1, 0]),
    (242, 34, [5, 3, 15, -11, -15]), (244, -85, [73, 3, 66, -28, -15]),
    (283, 3, [-36, 31, -32, 19, 25]), (285, -33, [11, 9, 2, 1, 5]),
    (299, -13, [-38, -5, -23, 47, 21]), (301, -6, [-1, 0, -1, 4, 2]),
    (362, 127, [-18, -29, -23, 15, -7]), (364, 9, [2, -3, -1, 1, -1]),
    (403, 8, [-1, 13, -3, 0, -3]), (405, -38, [15, 10, 4, 0, 4]), (410, 121, [-8, 9, -24, -19, -5]),
    (412, -23, [11, 7, 2, -1, 3]), (419, 26, [-1, 31, -3, 18, -21]),
    (421, -141, [57, 21, 22, 17, 5]), (458, 73, [-4, -3, -12, -7, -5]),
    (460, 23, [8, -7, -2, 1, -3]), (482, 156, [-6, -20, -18, 5, -23]),
    (484, 58, [22, -20, -4, 5, -9])]

theorem checkFacetList_fourthPoints : checkFacetList fourthPoints fourthPointsFacetList = true := by
  decide +kernel

/-- The conditions for the two edges `{4, 7}` and `{2, 4}` in the link of `{1, 3}`. -/
theorem hasEdgePair_fourthPoints : HasEdgePair
    (facesOf (maskFamily 9 fourthPointsFacetList : Set (Finset (Fin 9))))
    1 3 4 7 6 8 2 4 6 0 1 0 0 :=
  hasEdgePair_of_check (x := 10) (y := 144) (z := 20) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem hasPair_fourthPoints : HasPair 9 1 0 0 :=
  ⟨Fin 9, inferInstance, inferInstance, _, _, _, _, _, _, _, _, _, _, _, _, by simp,
    isSimplicialFacetSystem_of_check checkFacetList_fourthPoints, hasEdgePair_fourthPoints⟩

end TopComb.NearlyNeighborly
