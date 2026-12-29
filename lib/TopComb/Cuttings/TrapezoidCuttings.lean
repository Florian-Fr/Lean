module

public import TopComb.Cuttings.SimplifiedLevels
public import TopComb.Cuttings.TrapezoidScheme

@[expose] public section

/-!
# Cuttings from trapezoids

If the plane is divided into generalized trapezoids each of which meets at most `n / r` lines in its
interior, then each trapezoid with four sides is divided by a diagonal, and the result is a
`1/r`-cutting. For lines in general position the trapezoids are those of the vertical decomposition
for simplified levels.

## Main results

* `exists_isCutting_of_trapezoids`: trapezoids give a cutting with at most twice as many members.
* `exists_trapezoids_of_linesInGeneralPosition`: **at most `256 r²` trapezoids** for lines in
  general position.
* `exists_isCutting_of_linesInGeneralPosition`: **the cutting lemma in general position** with at
  most `512 r²` generalized triangles.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  pp. 74–75.
-/

noncomputable section

open Module Set Filter Topology TopComb.KSets

namespace TopComb.Cuttings

/-- **Trapezoids give a cutting**: if finitely many generalized trapezoids with disjoint interiors
cover the plane and the interior of each of them meets at most `|V| / r` of the sets `H i`, then
there is a `1/r`-cutting with at most twice as many generalized triangles, whose interiors are
disjoint. -/
theorem exists_isCutting_of_trapezoids {ι : Type*} {H : ι → Set (ℝ × ℝ)} {V : Finset ι} {r : ℝ}
    {𝒯 : Set (Set (ℝ × ℝ))} (hf : 𝒯.Finite)
    (ht : ∀ Δ ∈ 𝒯, ∃ L R g h, Δ = trapezoid L R g h ∧ (openTrapezoid L R g h).Nonempty)
    (hcov : ∀ p, ∃ Δ ∈ 𝒯, p ∈ Δ) (hd : 𝒯.PairwiseDisjoint interior)
    (hcard : ∀ Δ ∈ 𝒯, ((meetingInterior H V Δ).card : ℝ) ≤ V.card / r) :
    ∃ 𝒞 : Finset (Set (ℝ × ℝ)), IsCutting H V r 𝒞 ∧ 𝒞.card ≤ 2 * 𝒯.ncard ∧
      (𝒞 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
  classical
  have h1 : ∀ Δ, ∃ 𝒟 : Finset (Set (ℝ × ℝ)), Δ ∈ 𝒯 → 𝒟.card ≤ 2 ∧
      (∀ Γ ∈ 𝒟, IsGeneralizedSimplex Γ ∧ (interior Γ).Nonempty ∧ Γ ⊆ Δ) ∧
      Δ ⊆ ⋃ Γ ∈ 𝒟, Γ ∧ (𝒟 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
    intro Δ
    by_cases hΔ : Δ ∈ 𝒯
    · obtain ⟨L, R, g, h, rfl, hne⟩ := ht Δ hΔ
      obtain ⟨𝒟, h𝒟⟩ := exists_triangles_trapezoid hne
      exact ⟨𝒟, fun _ => h𝒟⟩
    · exact ⟨∅, fun h => absurd h hΔ⟩
  choose 𝒟 h𝒟 using h1
  have hmem : ∀ Γ ∈ hf.toFinset.biUnion 𝒟, ∃ Δ ∈ 𝒯, Γ ∈ 𝒟 Δ := fun Γ hΓ => by
    obtain ⟨Δ, hΔ, h2⟩ := Finset.mem_biUnion.1 hΓ
    exact ⟨Δ, hf.mem_toFinset.1 hΔ, h2⟩
  refine ⟨hf.toFinset.biUnion 𝒟, ⟨fun Γ hΓ => ?_, fun Γ hΓ => ?_, fun p => ?_, fun Γ hΓ => ?_⟩,
    ?_, ?_⟩
  · obtain ⟨Δ, hΔ, h2⟩ := hmem Γ hΓ
    exact ((h𝒟 Δ hΔ).2.1 Γ h2).1
  · obtain ⟨Δ, hΔ, h2⟩ := hmem Γ hΓ
    exact ((h𝒟 Δ hΔ).2.1 Γ h2).2.1
  · obtain ⟨Δ, hΔ, hp⟩ := hcov p
    obtain ⟨Γ, hΓ, hpΓ⟩ := Set.mem_iUnion₂.1 ((h𝒟 Δ hΔ).2.2.1 hp)
    exact ⟨Γ, Finset.mem_biUnion.2 ⟨Δ, hf.mem_toFinset.2 hΔ, hΓ⟩, hpΓ⟩
  · obtain ⟨Δ, hΔ, h2⟩ := hmem Γ hΓ
    exact (Nat.cast_le.2 (Finset.card_le_card (meetingInterior_mono H V
      ((h𝒟 Δ hΔ).2.1 Γ h2).2.2))).trans (hcard Δ hΔ)
  · rw [Set.ncard_eq_toFinset_card _ hf, mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun Δ hΔ => (h𝒟 Δ (hf.mem_toFinset.1 hΔ)).1
  · intro Γ hΓ Γ' hΓ' hne
    obtain ⟨Δ, hΔ, h2⟩ := hmem Γ hΓ
    obtain ⟨Δ', hΔ', h2'⟩ := hmem Γ' hΓ'
    by_cases h3 : Δ = Δ'
    · subst h3
      exact (h𝒟 Δ hΔ).2.2.2 h2 h2' hne
    · exact (hd hΔ hΔ' h3).mono (interior_mono ((h𝒟 Δ hΔ).2.1 Γ h2).2.2)
        (interior_mono ((h𝒟 Δ' hΔ').2.1 Γ' h2').2.2)

variable {ι : Type*} [Fintype ι] {l : ι → ℝ × ℝ}

theorem coe_lineConflicts (l : ι → ℝ × ℝ) (Δ : Set (ℝ × ℝ)) :
    (lineConflicts l Δ : Set ι) = {i | ∃ p ∈ interior Δ, lineHeight (l i) p.1 = p.2} := by
  ext i
  exact mem_lineConflicts

/-- **The trapezoids for lines in general position** (J. Matoušek, *Lectures on Discrete Geometry*,
pp. 74–75): for `n` lines in general position and `r ≥ 1` the plane is divided into at most `256 r²`
generalized trapezoids whose interiors meet at most `n / r` lines.

For `n > 10 r` the trapezoids come from simplified levels with `q = ⌈n / (10 r)⌉`, and at most
`4 q + 2 ≤ n / r` lines meet the interior of one of them. For `n ≤ 10 r` the vertical decomposition
of the arrangement is taken. -/
theorem exists_trapezoids_of_linesInGeneralPosition (hl : LinesInGeneralPosition l) {r : ℝ}
    (hr : 1 ≤ r) : ∃ 𝒯 : Set (Set (ℝ × ℝ)), 𝒯.Finite ∧ (𝒯.ncard : ℝ) ≤ 256 * r ^ 2 ∧
      (∀ Δ ∈ 𝒯, ∃ L R g h, Δ = trapezoid L R g h ∧ (openTrapezoid L R g h).Nonempty) ∧
      (∀ p, ∃ Δ ∈ 𝒯, p ∈ Δ) ∧ 𝒯.PairwiseDisjoint interior ∧
      ∀ Δ ∈ 𝒯, ((lineConflicts l Δ).card : ℝ) ≤ Fintype.card ι / r := by
  have hr0 : 0 < r := by linarith
  have hinj : Function.Injective l := fun i j h => hl.1 (congrArg Prod.fst h)
  have hr2 : r ≤ r ^ 2 := by nlinarith
  rcases le_or_gt (Fintype.card ι : ℝ) (10 * r) with hn | hn
  · refine ⟨lineDecomposition l Finset.univ, finite_lineDecomposition _ _, ?_, fun Δ hΔ => ?_,
      exists_mem_lineDecomposition _ _, pairwiseDisjoint_lineDecomposition _ _, fun Δ hΔ => ?_⟩
    · have h1 : ((lineDecomposition l Finset.univ).ncard : ℝ) ≤
          3 * ((Fintype.card ι).choose 2 : ℕ) + Fintype.card ι + 1 := by
        exact_mod_cast ncard_lineDecomposition_le (S := Finset.univ) hinj.injOn
      rw [Nat.cast_choose_two] at h1
      have h2 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨L, R, g, h, T⟩ := exists_eq_trapezoid_of_mem_lineDecomposition hΔ
      exact ⟨L, R, _, _, T.eq_trapezoid, T.nonempty⟩
    · have h1 := disjoint_lineConflicts hΔ
      rw [Finset.disjoint_left] at h1
      rw [Finset.eq_empty_of_forall_notMem fun i hi => h1 hi (Finset.mem_univ i),
        Finset.card_empty, Nat.cast_zero]
      positivity
  · set n := Fintype.card ι
    have hx : 1 < (n : ℝ) / (10 * r) := (one_lt_div (by positivity)).2 hn
    set q := ⌈(n : ℝ) / (10 * r)⌉₊ with hqdef
    have hq : 2 ≤ q := Nat.lt_ceil.2 (by exact_mod_cast hx)
    have hq1 : (n : ℝ) / (10 * r) ≤ q := Nat.le_ceil _
    have hq2 : (q : ℝ) < n / (10 * r) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    obtain ⟨i₀, hi, hres⟩ := exists_residue hinj (q := q) (by omega)
    choose c hc using fun k => exists_isEdgePoints (turns l k)
    have hN : ∀ k < Fintype.card ι, IsNodeSet (turns l k)
        (simplificationNodes (c k) (turns l k).card q) q := fun k _ => (hc k).isNodeSet (by omega)
    refine ⟨(simplifiedChains hl hq hi hN).decomposition, ChainSystem.finite_decomposition _, ?_,
      fun Δ hΔ => ?_, ChainSystem.exists_mem_decomposition _,
      ChainSystem.pairwiseDisjoint_decomposition _, fun Δ hΔ => ?_⟩
    · have h1 := ncard_simplifiedChains_le hl hq hi hN
        (fun k _ => card_simplificationNodes_le (c k) _ (by omega)) hres
      have h2 : (n : ℝ) / q ≤ 10 * r := by
        rw [div_le_iff₀ (by positivity)] at hq1 ⊢
        linarith
      have h3 : (0 : ℝ) ≤ n / q := by positivity
      have h4 : ((n : ℝ) / q) ^ 2 ≤ (10 * r) ^ 2 := pow_le_pow_left₀ h3 h2 2
      nlinarith
    · obtain ⟨-, -, L, R, g, h, h1, -, h2, -⟩ := ChainSystem.exists_eq_trapezoid hΔ
      exact ⟨L, R, g, h, h1, h2⟩
    · have h1 := card_meeting_le hl hq hi hN hΔ
      rw [← coe_lineConflicts, Set.ncard_coe_finset] at h1
      have h2 : ((lineConflicts l Δ).card : ℝ) ≤ 4 * q + 2 := by exact_mod_cast h1
      have h3 : (n : ℝ) / (10 * r) = n / r / 10 := by
        rw [div_div, mul_comm]
      rw [h3] at hq2 hx
      linarith

/-- **The cutting lemma in general position** (J. Matoušek, *Lectures on Discrete Geometry*,
pp. 74–75): for `n` lines in general position and `r ≥ 1` there is a `1/r`-cutting with at most
`512 r²` generalized triangles, whose interiors are disjoint. -/
theorem exists_isCutting_of_linesInGeneralPosition (hl : LinesInGeneralPosition l) {r : ℝ}
    (hr : 1 ≤ r) : ∃ 𝒞 : Finset (Set (ℝ × ℝ)), IsCutting (lineSet l) Finset.univ r 𝒞 ∧
      (𝒞.card : ℝ) ≤ 512 * r ^ 2 ∧ (𝒞 : Set (Set (ℝ × ℝ))).PairwiseDisjoint interior := by
  obtain ⟨𝒯, hf, h1, h2, h3, h4, h5⟩ := exists_trapezoids_of_linesInGeneralPosition hl hr
  obtain ⟨𝒞, h6, h7, h8⟩ := exists_isCutting_of_trapezoids (H := lineSet l) (V := Finset.univ)
    (r := r) hf h2 h3 h4 h5
  have h9 : (𝒞.card : ℝ) ≤ 2 * 𝒯.ncard := by exact_mod_cast h7
  exact ⟨𝒞, h6, by linarith, h8⟩

end TopComb.Cuttings
