module

public import TopComb.OrientedMatroid.DualLists
public import TopComb.OrientedMatroid.Realizable
public import TopComb.PseudosphereArrangements.LinearArrangements
public import TopComb.PseudosphereArrangements.SphereRepresentation

/-!
# The non-Pappus oriented matroids

The theorem of Pappus concerns nine lines with eight points in which three of the lines meet. For
nine vectors of a three-dimensional space it states that if eight given triples of the vectors are
linearly dependent, then so is a ninth triple. The non-Pappus oriented matroid has rank three; the
eight triples are dependent in it and the ninth is not. Hence it is not realizable.

The oriented matroid on ten elements is given by lists of circuits and cocircuits, which are checked
by the kernel. It arises from a realization of the configuration of Pappus and a further vector in
general position, by changing the sign of the basis `{6, 7, 8}`. The last element plays the role of
the line at infinity.

## Main definitions

* `OrientedMatroid.pappusTriples`: the eight triples of the configuration.
* `OrientedMatroid.nonPappus`: the oriented matroid on ten elements.
* `OrientedMatroid.nonPappusDelete`: the oriented matroid on the first nine elements.

## Main results

* `OrientedMatroid.not_isRealizable_of_pappusTriples`: **the theorem of Pappus**, as a statement on
  oriented matroids of rank three over any ordered field.
* `OrientedMatroid.not_isRealizable_nonPappus`, `OrientedMatroid.not_isRealizable_nonPappusDelete`.
* `OrientedMatroid.exists_not_isStretchable_nonPappus`: arrangements of pseudocircles in the sphere
  with these oriented matroids, which are not stretchable.

## References

* F. Levi, *Die Teilung der projektiven Ebene durch Gerade oder Pseudogerade*, Ber. Math.-Phys. Kl.
  Sächs. Akad. Wiss. 78 (1926), 256–267.
* G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics 152, Springer, 1995,
  Example 7.28.
-/

@[expose] public section

open Set TopComb.SignVector TopComb.PseudosphereArrangements

namespace TopComb.OrientedMatroid

/-! ### The theorem of Pappus -/

/-- The eight triples of the configuration of Pappus. The two lines `{0, 1, 2}` and `{3, 4, 5}` and
the points `6`, `7`, `8`, which are the intersections of the joins `04`, `13`, of `05`, `23` and of
`15`, `24`. -/
def pappusTriples : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0, 1, 2), (0, 4, 6), (0, 5, 7), (1, 3, 6), (1, 5, 8), (2, 3, 7), (2, 4, 8), (3, 4, 5)]

section Pappus

variable {K : Type*} [Field K]

/-- The determinant of three vectors. -/
private def bracket (a b c : Fin 3 → K) : K :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

private theorem bracket_ne_zero_iff {a b c : Fin 3 → K} :
    bracket a b c ≠ 0 ↔ LinearIndependent K ![a, b, c] := by
  have h : bracket a b c = (Matrix.of ![a, b, c]).det := by
    simp only [bracket, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    ring
  rw [h, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_row_iff_isUnit]
  rfl

private theorem bracket_678_eq_zero {v : Fin 9 → Fin 3 → K}
    (h0 : ∀ t ∈ pappusTriples, bracket (v t.1) (v t.2.1) (v t.2.2) = 0)
    (h1 : ∀ a b c : Fin 9, a < b → b < c → (a, b, c) ∉ pappusTriples →
      bracket (v a) (v b) (v c) ≠ 0) : False := by
  let d : Fin 9 → Fin 9 → Fin 9 → K := fun a b c => bracket (v a) (v b) (v c)
  have z0 : d 0 1 2 = 0 := h0 (0, 1, 2) (by decide)
  have z1 : d 0 4 6 = 0 := h0 (0, 4, 6) (by decide)
  have z2 : d 0 5 7 = 0 := h0 (0, 5, 7) (by decide)
  have z3 : d 1 3 6 = 0 := h0 (1, 3, 6) (by decide)
  have z4 : d 1 5 8 = 0 := h0 (1, 5, 8) (by decide)
  have z5 : d 2 3 7 = 0 := h0 (2, 3, 7) (by decide)
  have z6 : d 2 4 8 = 0 := h0 (2, 4, 8) (by decide)
  have z7 : d 3 4 5 = 0 := h0 (3, 4, 5) (by decide)
  have n135 : d 1 3 5 ≠ 0 := h1 1 3 5 (by decide) (by decide) (by decide)
  have n045 : d 0 4 5 ≠ 0 := h1 0 4 5 (by decide) (by decide) (by decide)
  have n056 : d 0 5 6 ≠ 0 := h1 0 5 6 (by decide) (by decide) (by decide)
  have n037 : d 0 3 7 ≠ 0 := h1 0 3 7 (by decide) (by decide) (by decide)
  have n156 : d 1 5 6 ≠ 0 := h1 1 5 6 (by decide) (by decide) (by decide)
  have n148 : d 1 4 8 ≠ 0 := h1 1 4 8 (by decide) (by decide) (by decide)
  have n023 : d 0 2 3 ≠ 0 := h1 0 2 3 (by decide) (by decide) (by decide)
  have n137 : d 1 3 7 ≠ 0 := h1 1 3 7 (by decide) (by decide) (by decide)
  have n124 : d 1 2 4 ≠ 0 := h1 1 2 4 (by decide) (by decide) (by decide)
  have n048 : d 0 4 8 ≠ 0 := h1 0 4 8 (by decide) (by decide) (by decide)
  have n035 : d 0 3 5 ≠ 0 := h1 0 3 5 (by decide) (by decide) (by decide)
  have n145 : d 1 4 5 ≠ 0 := h1 1 4 5 (by decide) (by decide) (by decide)
  have n024 : d 0 2 4 ≠ 0 := h1 0 2 4 (by decide) (by decide) (by decide)
  have n123 : d 1 2 3 ≠ 0 := h1 1 2 3 (by decide) (by decide) (by decide)
  have n016 : d 0 1 6 ≠ 0 := h1 0 1 6 (by decide) (by decide) (by decide)
  have n678 : d 6 7 8 ≠ 0 := h1 6 7 8 (by decide) (by decide) (by decide)
  have e0 : d 1 3 5 * d 1 6 7 = -(d 1 3 7 * d 1 5 6) := by
    have h : d 1 3 5 * d 1 6 7 + d 1 3 7 * d 1 5 6 = (d 1 5 7 * d 1 3 6) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 1 5 7 * z3
  have e1 : d 0 4 5 * d 0 6 8 = -(d 0 4 8 * d 0 5 6) := by
    have h : d 0 4 5 * d 0 6 8 + d 0 4 8 * d 0 5 6 = (d 0 5 8 * d 0 4 6) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 0 5 8 * z1
  have e2 : d 0 5 6 * d 0 3 7 = -(d 0 3 5 * d 0 6 7) := by
    have h : d 0 5 6 * d 0 3 7 + d 0 3 5 * d 0 6 7 = (d 0 3 6 * d 0 5 7) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 0 3 6 * z2
  have e3 : d 1 5 6 * d 1 4 8 = -(d 1 4 5 * d 1 6 8) := by
    have h : d 1 5 6 * d 1 4 8 + d 1 4 5 * d 1 6 8 = (d 1 4 6 * d 1 5 8) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 1 4 6 * z4
  have e4 : d 0 2 3 * d 1 3 7 = d 1 2 3 * d 0 3 7 := by
    have h : d 0 2 3 * d 1 3 7 - d 1 2 3 * d 0 3 7 = (d 0 1 3 * d 2 3 7) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 0 1 3 * z5
  have e5 : d 1 2 4 * d 0 4 8 = d 0 2 4 * d 1 4 8 := by
    have h : d 1 2 4 * d 0 4 8 - d 0 2 4 * d 1 4 8 = -(d 0 1 4 * d 2 4 8) := by
      simp only [d, bracket]
      ring
    linear_combination h - d 0 1 4 * z6
  have e6 : d 0 3 5 * d 1 4 5 = d 1 3 5 * d 0 4 5 := by
    have h : d 0 3 5 * d 1 4 5 - d 1 3 5 * d 0 4 5 = (d 0 1 5 * d 3 4 5) := by
      simp only [d, bracket]
      ring
    linear_combination h + d 0 1 5 * z7
  have e7 : d 0 2 4 * d 1 2 3 = d 0 2 3 * d 1 2 4 := by
    have h : d 0 2 4 * d 1 2 3 - d 0 2 3 * d 1 2 4 = -(d 2 3 4 * d 0 1 2) := by
      simp only [d, bracket]
      ring
    linear_combination h - d 2 3 4 * z0
  have hprod := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) e0 e1)
    (congrArg₂ (· * ·) e2 e3)) (congrArg₂ (· * ·) (congrArg₂ (· * ·) e4 e5)
    (congrArg₂ (· * ·) e6 e7))
  have hC : d 1 3 5 * d 0 4 5 * d 0 5 6 * d 0 3 7 * d 1 5 6 * d 1 4 8 * d 0 2 3 * d 1 3 7 *
      d 1 2 4 * d 0 4 8 * d 0 3 5 * d 1 4 5 * d 0 2 4 * d 1 2 3 ≠ 0 := by
    simp only [ne_eq, mul_eq_zero, not_or]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n135, n045⟩, n056⟩, n037⟩, n156⟩, n148⟩, n023⟩,
      n137⟩, n124⟩, n048⟩, n035⟩, n145⟩, n024⟩, n123⟩
  have h2 : d 1 6 7 * d 0 6 8 = d 0 6 7 * d 1 6 8 := by
    refine mul_right_cancel₀ hC ?_
    linear_combination hprod
  have h3 : d 1 6 7 * d 0 6 8 - d 0 6 7 * d 1 6 8 = -(d 0 1 6 * d 6 7 8) := by
    simp only [d, bracket]
    ring
  refine mul_ne_zero n016 n678 ?_
  linear_combination h3 - h2

end Pappus

/-- **The theorem of Pappus for oriented matroids.** Let `M` be an oriented matroid of rank three
with nine different elements `p 0, …, p 8` such that the eight triples of the configuration of
Pappus are dependent and all other triples, among them `p 6, p 7, p 8`, are independent. Then `M` is
not realizable over any ordered field (G. M. Ziegler, *Lectures on Polytopes*, Example 7.28). -/
theorem not_isRealizable_of_pappusTriples {E : Type*} [Finite E] {M : OrientedMatroid E}
    (hr : M.rank = 3) {p : Fin 9 → E} (hp : Function.Injective p)
    (h0 : ∀ t ∈ pappusTriples, ¬M.Indep {p t.1, p t.2.1, p t.2.2})
    (h1 : ∀ a b c : Fin 9, a < b → b < c → (a, b, c) ∉ pappusTriples → M.Indep {p a, p b, p c})
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : ¬M.IsRealizable K := by
  intro h
  have h2 : ∃ v : E → Fin 3 → K, M = ofVectors K v := by
    rw [← hr]
    exact h.exists_span_eq_top.imp fun v hv => hv.2
  obtain ⟨v, rfl⟩ := h2
  have h3 : ∀ a b c : Fin 9, {p a, p b, p c} = range ![p a, p b, p c] := fun a b c => by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, singleton_union]
  have h4 : ∀ a b c : Fin 9, v ∘ ![p a, p b, p c] = ![v (p a), v (p b), v (p c)] := fun a b c =>
    funext fun i => by fin_cases i <;> rfl
  refine bracket_678_eq_zero (v := v ∘ p) (fun t ht => ?_) fun a b c hab hbc ht => ?_
  · by_contra hne
    have h5 := bracket_ne_zero_iff.1 hne
    refine h0 t ht (indep_toMatroid.1 (indep_toMatroid_ofVectors.2 ?_))
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, ← h4] at h5
    rw [h3, linearIndepOn_range_iff (Function.Injective.of_comp h5.injective)]
    exact h5
  · have h5 := indep_toMatroid_ofVectors.1 (indep_toMatroid.2 (h1 a b c hab hbc ht))
    have hinj : Function.Injective ![p a, p b, p c] := by
      have hac := hab.trans hbc
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd (hp hij) (by first | exact hab.ne | exact hbc.ne | exact hac.ne
                                          | exact hab.ne' | exact hbc.ne' | exact hac.ne')
    rw [h3, linearIndepOn_range_iff hinj, h4] at h5
    exact bracket_ne_zero_iff.2 h5

/-! ### The oriented matroids -/

/-- The circuits of the non-Pappus oriented matroid on ten elements, one of each pair `±X`. -/
def nonPappusCircuits : List (List SignType) :=
  (
    [31347, 54918, 11907, 46899, 42525, 24624, 34344, 16848, 37260, 24867, 33129, 15633, 20736,
    7614, 3240, 675, 15498, 41742, 20601, 7479, 3105, 24570, 33318, 16794, 35019, 24813, 33561,
    15579, 20682, 7560, 3186, 32913, 39591, 14643, 40887, 4437, 13428, 39672, 5031, 40023,
    13293, 41724, 5274, 40266, 24552, 34272, 16776, 37188, 24795, 33057, 15561, 5355, 14103,
    40347, 1062, 927, 32841, 1008, 156, 1965, 4881, 39873, 41574, 588, 19785, 2289, 831, 534,
    4917, 39909, 45984, 41610, 4512, 13260, 39504, 5025, 40017, 41718, 24546, 13611, 5592,
    40584, 54678, 11667, 46659, 42285, 32889, 15393, 5187, 13935, 40179, 1056, 15339, 759,
    13188, 39432, 32817, 15321, 5115, 13863, 40107, 142, 1951, 39859, 21148, 8026, 3652, 10942,
    45934, 41560, 574, 19771, 6649, 2275, 520, 19717, 6595, 2221, 16, 154, 1963, 39871, 41572,
    586, 19783, 2287, 532, 39907, 45982, 41608, 4510, 13258, 39502, 40015, 41716, 15067, 4861,
    52975, 40582, 54676, 11665, 46657, 42283, 13690, 32887, 15391, 811, 13636, 1243, 15337,
    20440, 7318, 2944, 13186, 39430, 13618, 32815, 15319, 5113, 13861, 40105, 766] :
    List ℕ).map (signsOfCode 10)

/-- The cocircuits of the non-Pappus oriented matroid on ten elements, one of each pair `±X`. -/
def nonPappusCocircuits : List (List SignType) :=
  (
    [58671, 28983, 30468, 10812, 47505, 45561, 22834, 18703, 34012, 57286, 58609, 21622, 17977,
    33286, 22351, 19381, 25942, 6286, 29380, 28894, 28111, 12829, 45472, 28660, 29902, 12676,
    27985, 10327, 8383] :
    List ℕ).map (signsOfCode 10)

theorem dualCheck_nonPappus : dualCheck 10 nonPappusCircuits nonPappusCocircuits = true := by
  decide +kernel

/-- **The non-Pappus oriented matroid** of rank three on ten elements (G. M. Ziegler, *Lectures on
Polytopes*, Example 7.28). The first nine elements carry the configuration of Pappus without its
last collinearity; the last element, in general position, is the line at infinity. -/
def nonPappus : OrientedMatroid (Fin 10) :=
  (isDualPair_of_dualCheck dualCheck_nonPappus).toOrientedMatroid

/-- The non-Pappus oriented matroid on nine elements, obtained by deleting the line at infinity
(G. M. Ziegler, *Lectures on Polytopes*, Example 7.28). -/
def nonPappusDelete : OrientedMatroid (Fin 9) :=
  nonPappus.restrict (Fin.castLE (by decide))

theorem rank_nonPappusDelete : nonPappusDelete.rank = 3 :=
  rank_restrict_of_check dualCheck_nonPappus (m := 9) (by decide) (I := [0, 1, 3])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem rank_nonPappus : nonPappus.rank = 3 := by
  have h := rank_restrict_of_check dualCheck_nonPappus (m := 10) le_rfl (I := [0, 1, 3])
    (by decide +kernel) (by decide) (by decide) (by decide +kernel)
  rwa [Fin.castLE_rfl, restrict_id] at h

private theorem setOf_mem_eq (a b c : Fin 9) :
    {i : Fin 9 | i.1 ∈ [a.1, b.1, c.1]} = {a, b, c} := by
  ext i
  simp [Fin.ext_iff]

/-- The dependent triples of the non-Pappus oriented matroid on nine elements are the eight triples
of the configuration of Pappus. In particular `{6, 7, 8}` is independent. -/
theorem indep_nonPappusDelete_iff {a b c : Fin 9} (hab : a < b) (hbc : b < c) :
    nonPappusDelete.Indep {a, b, c} ↔ (a, b, c) ∉ pappusTriples := by
  have h0 : ∀ a b c : Fin 9, (a, b, c) ∈ pappusTriples →
      [a.1, b.1, c.1].any (fun e => decide (e < 9) &&
        supportCheck 10 nonPappusCircuits [a.1, b.1, c.1] e) = true := by
    decide +kernel
  have h1 : ∀ a b c : Fin 9, a < b ∧ b < c ∧ (a, b, c) ∉ pappusTriples →
      [a.1, b.1, c.1].all (separateCheck nonPappusCocircuits [a.1, b.1, c.1]) = true := by
    decide +kernel
  rw [← setOf_mem_eq]
  refine ⟨fun h ht => ?_, fun ht =>
    indep_restrict_of_check dualCheck_nonPappus (by decide) (h1 a b c ⟨hab, hbc, ht⟩)⟩
  exact not_indep_restrict_of_check dualCheck_nonPappus (by decide) (h0 a b c ht) (by simp) h

/-- **The non-Pappus oriented matroid on nine elements is not realizable** over any ordered field
(G. M. Ziegler, *Lectures on Polytopes*, Example 7.28). -/
theorem not_isRealizable_nonPappusDelete (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬nonPappusDelete.IsRealizable K := by
  refine not_isRealizable_of_pappusTriples rank_nonPappusDelete Function.injective_id
    (fun t ht => ?_) (fun a b c hab hbc ht => (indep_nonPappusDelete_iff hab hbc).2 ht) K
  have h : ∀ t ∈ pappusTriples, t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by decide +kernel
  exact fun hi => (indep_nonPappusDelete_iff (h t ht).1 (h t ht).2).1 hi ht

/-- **The non-Pappus oriented matroid on ten elements is not realizable** over any ordered field
(G. M. Ziegler, *Lectures on Polytopes*, Example 7.28). -/
theorem not_isRealizable_nonPappus (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬nonPappus.IsRealizable K :=
  fun h => not_isRealizable_nonPappusDelete K (h.restrict _)

theorem isSimple_nonPappus : nonPappus.IsSimple := by
  have h : ∀ e f : Fin 10, e ≠ f → ∃ d ∈ nonPappusCocircuits,
      listSign 10 d e = 0 ∧ listSign 10 d f ≠ 0 := by
    decide +kernel
  intro e f hef
  obtain ⟨d, hd, h1⟩ := h e f hef
  exact ⟨_, (isDualPair_of_dualCheck dualCheck_nonPappus).right_subset_covectors
    ⟨d, hd, Or.inl rfl⟩, h1⟩

theorem isSimple_nonPappusDelete : nonPappusDelete.IsSimple := by
  intro e f hef
  obtain ⟨X, hX, h⟩ := isSimple_nonPappus ((Fin.castLE_injective (by decide : 9 ≤ 10)).ne hef)
  exact ⟨_, ⟨X, hX, rfl⟩, h⟩

private theorem exists_arrangement {m : ℕ} {M : OrientedMatroid (Fin (m + 2))} (hr : M.rank = 3)
    (hM : M.IsSimple) (h : ¬M.IsRealizable ℝ) :
    ∃ 𝒜 : PseudosphereArrangement (Fin (m + 2)) (UnitSphere 2), 𝒜.IsEssential ∧
      𝒜.toOrientedMatroid = M ∧ ¬𝒜.IsStretchable := by
  obtain ⟨𝒜, h1, h2⟩ := exists_pseudosphereArrangement M (n := 2) hr (fun i => by
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨X, hX, -, h0⟩ := hM hj
    exact ⟨X, hX, h0⟩) hM
  exact ⟨𝒜, h1, h2, fun hs => h (h2 ▸ 𝒜.isStretchable_iff_isRealizable.1 hs)⟩

/-- **The non-Pappus arrangements are not stretchable.** There are arrangements of ten and of nine
pseudocircles in the sphere whose oriented matroids are the non-Pappus oriented matroids, and no
homeomorphism of the sphere carries one of them to an arrangement of great circles (G. M. Ziegler,
*Lectures on Polytopes*, Example 7.28). -/
theorem exists_not_isStretchable_nonPappus :
    (∃ 𝒜 : PseudosphereArrangement (Fin 10) (UnitSphere 2), 𝒜.IsEssential ∧
      𝒜.toOrientedMatroid = nonPappus ∧ ¬𝒜.IsStretchable) ∧
    ∃ 𝒜 : PseudosphereArrangement (Fin 9) (UnitSphere 2), 𝒜.IsEssential ∧
      𝒜.toOrientedMatroid = nonPappusDelete ∧ ¬𝒜.IsStretchable :=
  ⟨exists_arrangement rank_nonPappus isSimple_nonPappus (not_isRealizable_nonPappus ℝ),
    exists_arrangement rank_nonPappusDelete isSimple_nonPappusDelete
      (not_isRealizable_nonPappusDelete ℝ)⟩

end TopComb.OrientedMatroid
