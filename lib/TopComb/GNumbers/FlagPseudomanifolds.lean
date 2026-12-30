module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import TopComb.BannerComplexes.PseudomanifoldGraphs
public import TopComb.GNumbers.DegreeTwo
public import TopComb.GNumbers.FlagSpheres
public import TopComb.GNumbers.StressDimension
public import TopComb.Rigidity.StackedEquality

/-!
# The number `g_2` of flag normal pseudomanifolds

* `TopComb.GNumbers.exists_isMissingFace_of_isStacked`: a stacked complex of dimension `n` has a
  missing face with at least `n + 1` vertices.
* `TopComb.GNumbers.stressPiece_two_ne_bot`: a finite normal pseudomanifold of dimension `d ≥ 3`
  that is not stacked has nonzero affine `2`-stresses.
* `TopComb.GNumbers.mul_card_le_gNumber_two`, `TopComb.GNumbers.mul_indepNum_le_gNumber_two`:
  **`g_2 ≥ (d - 3) α`** for the finite flag normal pseudomanifolds of dimension `d ≥ 4`, where `α`
  is the independence number of the graph.
* `TopComb.GNumbers.sqrt_mul_faceCount_zero_le_gNumber_two`: the resulting lower bound for `g_2` in
  terms of the number of vertices.
* `TopComb.GNumbers.half_sub_mul_faceCount_zero_le_gNumber_two`: `g_2 ≥ (1/2 - 5/D) f_0` in
  dimension `D - 1`, so the factor of `f_0` tends to `1/2`.

## References

* I. Novik, H. Zheng, *Lower bounds on the g-numbers of spheres without large missing faces*,
  arXiv:2604.16905.
-/

@[expose] public section

open PreAbstractSimplicialComplex TopComb.GTheorem TopComb.Pseudomanifold Module

namespace TopComb.GNumbers

variable {ι : Type*} [DecidableEq ι] {L : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- **Missing faces of stacked complexes**: a stacked complex of dimension `n` has a missing face
with at least `n + 1` vertices. -/
theorem exists_isMissingFace_of_isStacked {n : ℕ} (h : IsStacked n L) :
    ∃ t, Leray.IsMissingFace (augFaces L) t ∧ n + 1 ≤ t.card := by
  cases h with
  | simplexBoundary hV =>
    rename_i V
    refine ⟨V, ⟨?_, fun s hs => ?_⟩, by omega⟩
    · rintro (h | h)
      · rw [h, Finset.card_empty] at hV
        omega
      · exact (PreAbstractSimplicialComplex.mem_simplexBoundary.mp h).2.ne rfl
    · rcases s.eq_empty_or_nonempty with h0 | h0
      · exact .inl h0
      · exact .inr (PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨h0, hs⟩)
  | stack hB hσ hσc hv =>
    rename_i B σ v
    have hvσ : v ∉ σ := fun h => hv ((B.isRelLowerSet_faces hσ).2
      (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty v))
    refine ⟨σ, ⟨?_, fun s hs => ?_⟩, hσc.ge⟩
    · rintro (h | h)
      · rw [h, Finset.card_empty] at hσc
        omega
      · exact ((mem_stellarSubdivision_iff_of_notMem hvσ).mp h).2 subset_rfl
    · rcases s.eq_empty_or_nonempty with h0 | h0
      · exact .inl h0
      · exact .inr ((mem_stellarSubdivision_iff_of_notMem fun h => hvσ (hs.subset h)).mpr
          ⟨(B.isRelLowerSet_faces hσ).2 hs.subset h0, hs.not_subset⟩)

/-- A finite normal pseudomanifold of dimension `d ≥ 3` that is not stacked has nonzero affine
`2`-stresses for `d + 2` generic linear forms over an infinite field. -/
theorem stressPiece_two_ne_bot {k : Type*} [Field k] [Infinite k] [Fintype ι] (hd : 3 ≤ d)
    (hL : IsNormalPseudomanifold L d) (hs : ¬ IsStacked d L) : stressPiece k L d 2 ≠ ⊥ := by
  intro h
  have h1 := finrank_stressPiece_two_add (k := k) (by omega) hL
  rw [h, finrank_bot, zero_add] at h1
  exact hs ((Rigidity.isStacked_iff_faceCount_one_eq hd (Set.toFinite _) hL).mpr h1.symm)

/-- The links of the faces with at most `d - 3` vertices of a finite flag normal pseudomanifold of
dimension `d` have nonzero affine `2`-stresses. -/
theorem stressPiece_two_link_ne_bot {k : Type*} [Field k] [Infinite k] [Fintype ι]
    (hL : IsNormalPseudomanifold L d)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) {G : Finset ι} (hG : G ∈ L)
    (hc : G.card + 3 ≤ d) : stressPiece k (link L G) (d - G.card) 2 ≠ ⊥ := by
  refine stressPiece_two_ne_bot (by omega)
    (BannerComplexes.isNormalPseudomanifold_link hL (.inr hG) (by omega)) fun hs => ?_
  obtain ⟨t, ht, htc⟩ := exists_isMissingFace_of_isStacked hs
  have := card_le_of_isMissingFace_link (j := 1) (.inr hG) hflag ht
  omega

/-- **Independent sets in flag normal pseudomanifolds**, Theorem 5.1 (1) of arXiv:2604.16905: a
finite flag normal pseudomanifold `L` of dimension `d ≥ 4` satisfies `g_2 ≥ (d - 3) |I|` for every
set `I` of pairwise nonadjacent vertices. The complex is flag if its missing faces have at most two
vertices. -/
theorem mul_card_le_gNumber_two [Finite ι] (hd : 4 ≤ d) (hL : IsNormalPseudomanifold L d)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) {I : Finset ι}
    (hI : ∀ v ∈ I, {v} ∈ L) (hind : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → {v, w} ∉ L) :
    ((d : ℤ) - 3) * I.card ≤ gNumber L (d + 1) 2 := by
  have := Fintype.ofFinite ι
  obtain ⟨hp, h2⟩ := TriangulatedSurfaces.isClosedWeakPseudomanifold_iff_encard.mp
    hL.isClosedWeakPseudomanifold
  have h := mul_card_le_finrank_stressPiece (k := ℚ) hp
    (fun ρ hρ hc => h2 ρ (isRidge_iff.mpr ⟨hρ, hc⟩)) hflag le_rfl (by omega)
    (fun G hG hc => stressPiece_two_link_ne_bot hL hflag hG (by omega)) hI hind
  rw [← finrank_stressPiece_two (k := ℚ) (by omega) hL]
  have h3 : (d : ℤ) - 3 = ((d + 1 - 2 * 2 : ℕ) : ℤ) := by omega
  rw [h3]
  exact_mod_cast h

/-- **The number `g_2` and the independence number**, Theorem 5.1 (1) of arXiv:2604.16905: a finite
flag normal pseudomanifold of dimension `d ≥ 4` satisfies `g_2 ≥ (d - 3) α`, where `α` is the
independence number of its graph. The dimension is `d - 1` in the source. -/
theorem mul_indepNum_le_gNumber_two [Finite ι] (hd : 4 ≤ d) (hL : IsNormalPseudomanifold L d)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) :
    ((d : ℤ) - 3) * ((Expansion.skeletonGraph L.faces).induce {v | {v} ∈ L}).indepNum ≤
      gNumber L (d + 1) 2 := by
  obtain ⟨I, hI, hind, hc⟩ := exists_card_eq_indepNum L
  rw [← hc]
  exact mul_card_le_gNumber_two hd hL hflag hI hind

/-- **The number `g_2` and the number of vertices**, Theorem 5.1 (1) of arXiv:2604.16905: a finite
flag normal pseudomanifold of dimension `D - 1 ≥ 4` satisfies
`g_2 ≥ (√(4 D ^ 2 + 12 D - 31) - (2 D + 1)) / 4 · f_0`. Here `D = d + 1`. -/
theorem sqrt_mul_faceCount_zero_le_gNumber_two [Finite ι] (hd : 4 ≤ d)
    (hL : IsNormalPseudomanifold L d)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) :
    (√(4 * ((d : ℝ) + 1) ^ 2 + 12 * ((d : ℝ) + 1) - 31) - (2 * ((d : ℝ) + 1) + 1)) / 4 *
      L.faceCount 0 ≤ (gNumber L (d + 1) 2 : ℝ) := by
  have h1 : ((d : ℝ) - 3) * (vertexGraph L).indepNum ≤ (gNumber L (d + 1) 2 : ℝ) := by
    exact_mod_cast mul_indepNum_le_gNumber_two hd hL hflag
  have h2 : (L.faceCount 0 : ℝ) ^ 2 ≤
      (vertexGraph L).indepNum * (L.faceCount 0 + 2 * L.faceCount 1) := by
    exact_mod_cast sq_faceCount_zero_le (L := L)
  have h3 : (gNumber L (d + 1) 2 : ℝ) + ((d : ℝ) + 1) * L.faceCount 0 =
      L.faceCount 1 + ((d + 2).choose 2 : ℕ) := by
    have := Fintype.ofFinite ι
    have h := finrank_stressPiece_two_add (k := ℚ) (by omega) hL
    have h' := finrank_stressPiece_two (k := ℚ) (by omega) hL
    rw [← h']
    exact_mod_cast h
  have hd' : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : (0 : ℝ) ≤ ((d + 2).choose 2 : ℕ) := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ (vertexGraph L).indepNum := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ L.faceCount 0 := Nat.cast_nonneg _
  generalize (gNumber L (d + 1) 2 : ℝ) = g at *
  generalize ((vertexGraph L).indepNum : ℝ) = a at *
  generalize (L.faceCount 0 : ℝ) = n at *
  generalize (L.faceCount 1 : ℝ) = m at *
  generalize (((d + 2).choose 2 : ℕ) : ℝ) = c at *
  have hs := Real.sq_sqrt (show 0 ≤ 4 * ((d : ℝ) + 1) ^ 2 + 12 * ((d : ℝ) + 1) - 31 by nlinarith)
  have hs0 := Real.sqrt_nonneg (4 * ((d : ℝ) + 1) ^ 2 + 12 * ((d : ℝ) + 1) - 31)
  generalize √(4 * ((d : ℝ) + 1) ^ 2 + 12 * ((d : ℝ) + 1) - 31) = s at *
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (s - (2 * ((d : ℝ) + 1) + 1)) / 4 := ⟨_, rfl⟩
  rw [← hε]
  have hε1 : ε * (1 + 2 * ((d : ℝ) + 1 + ε)) = d - 3 := by
    rw [hε]
    linear_combination hs / 8
  have hε2 : 0 < 1 + 2 * ((d : ℝ) + 1 + ε) := by
    rw [hε]
    linarith
  by_contra! hg
  have hn0 : 0 < n := by
    refine hn.lt_of_ne fun h => ?_
    rw [← h, mul_zero] at hg
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d - 3) ha]
  have h4 : n + 2 * m ≤ n * (1 + 2 * ((d : ℝ) + 1 + ε)) := by nlinarith
  have h5 : n ≤ a * (1 + 2 * ((d : ℝ) + 1 + ε)) := by
    refine le_of_mul_le_mul_left ?_ hn0
    calc n * n = n ^ 2 := by ring
      _ ≤ a * (n + 2 * m) := h2
      _ ≤ a * (n * (1 + 2 * ((d : ℝ) + 1 + ε))) := mul_le_mul_of_nonneg_left h4 ha
      _ = n * (a * (1 + 2 * ((d : ℝ) + 1 + ε))) := by ring
  have h6 : ((d : ℝ) - 3) * n < (d - 3) * n := by
    calc ((d : ℝ) - 3) * n ≤ (d - 3) * (a * (1 + 2 * ((d : ℝ) + 1 + ε))) :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = (d - 3) * a * (1 + 2 * ((d : ℝ) + 1 + ε)) := by ring
      _ ≤ g * (1 + 2 * ((d : ℝ) + 1 + ε)) := mul_le_mul_of_nonneg_right h1 hε2.le
      _ < ε * n * (1 + 2 * ((d : ℝ) + 1 + ε)) := mul_lt_mul_of_pos_right hg hε2
      _ = (d - 3) * n := by rw [← hε1]; ring
  exact lt_irrefl _ h6

/-- **The factor `1/2 - 5/D`**: a finite flag normal pseudomanifold of dimension `D - 1 ≥ 4`
satisfies `g_2 ≥ (1/2 - 5/D) f_0`. Here `D = d + 1`. This is an explicit form of Remark 5.2 of
arXiv:2604.16905. -/
theorem half_sub_mul_faceCount_zero_le_gNumber_two [Finite ι] (hd : 4 ≤ d)
    (hL : IsNormalPseudomanifold L d)
    (hflag : ∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) :
    (1 / 2 - 5 / ((d : ℝ) + 1)) * L.faceCount 0 ≤ (gNumber L (d + 1) 2 : ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (sqrt_mul_faceCount_zero_le_gNumber_two hd hL hflag)
  have hD : (5 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd
  generalize (d : ℝ) + 1 = D at *
  obtain ⟨x, hx⟩ : ∃ x, x = 5 / D := ⟨_, rfl⟩
  have hxD : x * D = 5 := by rw [hx, div_mul_cancel₀ _ (by linarith)]
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (by norm_num) (by linarith)
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by linarith)]; exact hD
  have h : 2 * D + 3 - 4 * x ≤ √(4 * D ^ 2 + 12 * D - 31) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  rw [← hx]
  linarith

/-- **Flag normal pseudomanifolds of large dimension**, Remark 5.2 of arXiv:2604.16905: there are
numbers `δ(D)` that tend to zero as `D → ∞` such that every finite flag normal pseudomanifold of
dimension `D - 1 ≥ 4` satisfies `g_2 ≥ (1/2 - δ(D)) f_0`. -/
theorem exists_tendsto_half_sub_mul_faceCount_zero_le_gNumber_two :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ {ι : Type*} [DecidableEq ι] [Finite ι] (L : PreAbstractSimplicialComplex ι) (d : ℕ),
        4 ≤ d → IsNormalPseudomanifold L d →
        (∀ t, Leray.IsMissingFace (augFaces L) t → t.card ≤ 2) →
        (1 / 2 - δ (d + 1)) * L.faceCount 0 ≤ (gNumber L (d + 1) 2 : ℝ) := by
  refine ⟨fun D => 5 / (D : ℝ), tendsto_const_div_atTop_nhds_zero_nat 5, ?_⟩
  intro ι _ _ L d hd hL hflag
  simpa using half_sub_mul_faceCount_zero_le_gNumber_two hd hL hflag

end TopComb.GNumbers
