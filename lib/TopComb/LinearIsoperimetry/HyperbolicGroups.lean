module

public import TopComb.GromovHyperbolic.HyperbolicGroups
public import TopComb.LinearIsoperimetry.SimpleModifications
import Mathlib.Data.Set.Finite.List

/-!
# The linear isoperimetric inequality for hyperbolic groups

Let `G` be a group with a finite family `P` of generators, and let the word metric be
`δ`-hyperbolic.

* `exists_subword_of_four_point`: **Dehn's algorithm.** Let `r > 2δ`. Every nonempty word with the
  value `1` contains a subword of length at most `2r` that is longer than the word length of its
  value. The proof looks at a vertex of the closed path at the maximal distance from the starting
  point, and at the two vertices at the distance `r` from it on the path.
* `satisfiesLinearIsoperimetricInequality_of_isGromovHyperbolic`: every presentation with these
  generators satisfies the linear isoperimetric inequality.
* `exists_finite_isPresentation`: a hyperbolic group is finitely presented.
* `IsHyperbolicGroup.satisfiesLinearIsoperimetricInequality`: the inequality for all finite families
  of generators of a hyperbolic group.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS (2001), Section 8.4.
* M. Gromov, *Hyperbolic groups*, Essays in Group Theory, Springer (1987).
-/

public section

open FreeGroup Group Metric Set TopComb.GromovHyperbolic

namespace TopComb.LinearIsoperimetry

variable {G ι : Type*} [Group G] (P : Group.Generators G ι)

/-- **Dehn's algorithm**: let the word lengths satisfy the four point condition for `g₀ = 1`, and
let `r > 2δ`. Then every nonempty word with the value `1` contains a subword `s` of length at most
`2r` whose value has a word length smaller than the length of `s`. -/
theorem exists_subword_of_four_point {δ : ℝ} {r : ℕ} (hr : 2 * δ < r)
    (h : ∀ x y z : G, (P.wordLength x + P.wordLength (y⁻¹ * z) : ℝ) ≤
      max (P.wordLength y + P.wordLength (x⁻¹ * z) : ℝ)
        (P.wordLength z + P.wordLength (x⁻¹ * y) : ℝ) + 2 * δ)
    {w : List (ι × Bool)} (hw : P.wordProd w = 1) (hw0 : w ≠ []) :
    ∃ u s v, w = u ++ s ++ v ∧ s.length ≤ 2 * r ∧ P.wordLength (P.wordProd s) < s.length := by
  by_contra! hcon
  have hgeo (u s v) (h1 : w = u ++ s ++ v) (h2 : s.length ≤ 2 * r) :
      P.wordLength (P.wordProd s) = s.length :=
    le_antisymm (P.wordLength_wordProd_le s) (hcon u s v h1 h2)
  have hn0 : 0 < w.length := List.length_pos_iff.2 hw0
  have hn : 2 * r < w.length := by
    by_contra! hle
    have := hgeo [] w [] (by simp) hle
    rw [hw, P.wordLength_one] at this
    omega
  -- the vertices of the closed path
  let g (i : ℕ) : G := P.wordProd (w.take i)
  have hg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ w.length) (h2 : j - i ≤ 2 * r) :
      P.wordLength ((g i)⁻¹ * g j) = j - i := by
    have h3 : w.take j = w.take i ++ (w.take j).drop i := by
      have h4 := List.take_append_drop i (w.take j)
      rw [List.take_take, min_eq_left hij] at h4
      exact h4.symm
    have h4 : (g i)⁻¹ * g j = P.wordProd ((w.take j).drop i) := by
      rw [inv_mul_eq_iff_eq_mul, ← P.wordProd_append, ← h3]
    have h5 : ((w.take j).drop i).length = j - i := by
      rw [List.length_drop, List.length_take, min_eq_left hj]
    rw [h4, hgeo (w.take i) _ (w.drop j) (by rw [← h3, List.take_append_drop]) (h5 ▸ h2), h5]
  -- a vertex at the maximal distance from the starting point
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image (Finset.range (w.length + 1))
    (fun i ↦ P.wordLength (g i)) ⟨0, by simp⟩
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  have hmax (j : ℕ) (hj : j ≤ w.length) : P.wordLength (g j) ≤ P.wordLength (g i) :=
    himax j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have h0 : g 0 = 1 := by simp [g]
  have h1 : r ≤ P.wordLength (g i) := by
    refine le_trans (le_of_eq ?_) (hmax r (by omega))
    have := hg 0 r (Nat.zero_le _) (by omega) (by omega)
    rw [h0, inv_one, one_mul] at this
    rw [this, Nat.sub_zero]
  have h2 : r ≤ i := h1.trans ((P.wordLength_wordProd_le _).trans (by simp))
  have h3 : i + r ≤ w.length := by
    have h4 : g i = (P.wordProd (w.drop i))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← P.wordProd_append, List.take_append_drop, hw]
    have h5 := P.wordLength_wordProd_le (w.drop i)
    rw [← P.wordLength_inv, ← h4, List.length_drop] at h5
    omega
  have h4 := h (g i) (g (i - r)) (g (i + r))
  rw [hg (i - r) (i + r) (by omega) h3 (by omega), hg i (i + r) (by omega) h3 (by omega),
    ← P.wordLength_inv ((g i)⁻¹ * g (i - r)), mul_inv_rev, inv_inv,
    hg (i - r) i (by omega) hi (by omega), show i + r - (i - r) = 2 * r by omega,
    show i + r - i = r by omega, show i - (i - r) = r by omega] at h4
  have h5 : (P.wordLength (g (i - r)) : ℝ) ≤ P.wordLength (g i) := by
    exact_mod_cast hmax (i - r) (by omega)
  have h6 : (P.wordLength (g (i + r)) : ℝ) ≤ P.wordLength (g i) := by
    exact_mod_cast hmax (i + r) h3
  have h7 := max_le (add_le_add_left h5 (r : ℝ)) (add_le_add_left h6 (r : ℝ))
  push_cast at h4
  linarith

/-- If every nonempty word with the value `1` contains a subword of length at most `2r` that is not
geodesic, and if `K` simple modifications transform every word with the value `1` of length at most
`4r` into the empty word, then `(K + 2r) n` simple modifications are sufficient for the words of
length `n` with the value `1`. -/
theorem transformsIn_of_exists_subword {R : Set (List (ι × Bool))} {r K : ℕ}
    (hs : ∀ w : List (ι × Bool), P.wordProd w = 1 → w ≠ [] → ∃ u s v, w = u ++ s ++ v ∧
      s.length ≤ 2 * r ∧ P.wordLength (P.wordProd s) < s.length)
    (hK : ∀ w : List (ι × Bool), P.wordProd w = 1 → w.length ≤ 4 * r → TransformsIn R K w [])
    (w : List (ι × Bool)) (hw : P.wordProd w = 1) :
    TransformsIn R ((K + 2 * r) * w.length) w [] := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases eq_or_ne w [] with rfl | hw0
    · exact .refl _ _
    obtain ⟨u, s, v, rfl, h1, h2⟩ := hs w hw hw0
    obtain ⟨t, ht, hts⟩ := P.exists_isGeodesic (P.wordProd s)
    have h3 : t.length < s.length := by rwa [← ht.eq, hts]
    have h4 : TransformsIn R (K + s.length) s t := by
      refine .of_invRev_append (hK _ ?_ ?_)
      · rw [P.wordProd_append, P.wordProd_invRev, hts, inv_mul_cancel]
      · rw [List.length_append, invRev_length]
        omega
    have h5 : P.wordProd (u ++ t ++ v) = 1 := by
      rw [← hw, P.wordProd_append, P.wordProd_append, hts, P.wordProd_append, P.wordProd_append]
    have h6 : (u ++ t ++ v).length + 1 ≤ n := by
      rw [← hn]
      simp only [List.length_append]
      omega
    refine ((h4.context u v).trans (ih _ h6 _ h5 rfl)).mono ?_
    calc K + s.length + (K + 2 * r) * (u ++ t ++ v).length
        ≤ (K + 2 * r) * ((u ++ t ++ v).length + 1) := by
          rw [Nat.mul_succ]
          omega
      _ ≤ (K + 2 * r) * n := Nat.mul_le_mul_left _ h6

/-- The four point condition for word lengths. -/
theorem four_point_wordLength [Fact (Subgroup.closure (range P.val) = ⊤)] {δ : ℝ}
    (h : IsGromovHyperbolicWith δ (WithWordDist (range P.val))) (x y z : G) :
    (P.wordLength x + P.wordLength (y⁻¹ * z) : ℝ) ≤
      max (P.wordLength y + P.wordLength (x⁻¹ * z) : ℝ)
        (P.wordLength z + P.wordLength (x⁻¹ * y) : ℝ) + 2 * δ := by
  have h1 := h.dist_add_dist_le (.ofGroup 1) (.ofGroup x) (.ofGroup y) (.ofGroup z)
  simpa only [dist_withWordDist, wordDist_def, WithWordDist.toGroup_ofGroup, inv_one, one_mul,
    ← P.wordLength_eq_groupWordLength] using h1

/-- **Hyperbolic groups are finitely presented and satisfy a linear isoperimetric inequality**: the
words with the value `1` whose length is bounded by a suitable constant are the relators of a
presentation with a linear isoperimetric inequality. -/
theorem exists_finite_relators [Finite ι] [Fact (Subgroup.closure (range P.val) = ⊤)]
    [h : IsGromovHyperbolic (WithWordDist (range P.val))] :
    ∃ R : Set (List (ι × Bool)), R.Finite ∧ (∀ r ∈ R, P.wordProd r = 1) ∧
      SatisfiesLinearIsoperimetricInequality P R := by
  obtain ⟨δ, hδ⟩ := h.exists_isGromovHyperbolicWith
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * δ)
  let R : Set (List (ι × Bool)) := {w | w.length ≤ 4 * r ∧ P.wordProd w = 1}
  refine ⟨R, (List.finite_length_le _ _).subset fun w hw ↦ hw.1, fun w hw ↦ hw.2, 1 + 2 * r, ?_⟩
  refine transformsIn_of_exists_subword P
    (fun w ↦ exists_subword_of_four_point P hr (four_point_wordLength P hδ)) fun w hw hl ↦ ?_
  exact .single (by simpa using SimpleModification.deleteRelator [] [] (R := R) ⟨hl, hw⟩)

/-- **A hyperbolic group is finitely presented**, with every finite family of generators. -/
theorem exists_finite_isPresentation [Finite ι] (h : IsHyperbolicGroup G) :
    ∃ R : Set (List (ι × Bool)), R.Finite ∧ IsPresentation P R := by
  have : Fact (Subgroup.closure (range P.val) = ⊤) := ⟨P.closure_eq_top⟩
  have := (isHyperbolicGroup_iff_isGromovHyperbolic (finite_range P.val)).1 h
  obtain ⟨R, h1, h2, C, hC⟩ := exists_finite_relators P
  exact ⟨R, h1, h2, fun w hw ↦ ⟨_, hC w hw⟩⟩

variable {P}

/-- **Every hyperbolic group satisfies a linear isoperimetric inequality**, for every presentation
with finitely many generators. -/
theorem IsPresentation.satisfiesLinearIsoperimetricInequality_of_isHyperbolicGroup [Finite ι]
    {R : Set (List (ι × Bool))} (hR : IsPresentation P R) (h : IsHyperbolicGroup G) :
    SatisfiesLinearIsoperimetricInequality P R := by
  have : Fact (Subgroup.closure (range P.val) = ⊤) := ⟨P.closure_eq_top⟩
  have := (isHyperbolicGroup_iff_isGromovHyperbolic (finite_range P.val)).1 h
  obtain ⟨R', h1, h2, h3⟩ := exists_finite_relators P
  exact hR.satisfiesLinearIsoperimetricInequality h1 h2 h3

end TopComb.LinearIsoperimetry
