module

public import TopComb.Convex.GeneralPositionBisection
public import TopComb.Convex.HyperplaneTransversal
public import TopComb.Convex.RainbowPartition
public import TopComb.Convex.TransversalCompact
public import TopComb.MassPartition.Masses
public import TopComb.Necklace.BeadRounding
public import TopComb.Necklace.Measures
public import TopComb.Kneser.Product
public import TopComb.Kneser.GaleHemisphere

/-!
# Chapter 3: Direct applications of Borsuk–Ulam

Statements of Chapter 3 of J. Matoušek, *Using the Borsuk–Ulam Theorem* (Universitext, 2003;
corrected 2nd printing 2008). Chromatic numbers are `SimpleGraph.chromaticNumber : ℕ∞`; the
Kneser graph `KG_{n,k}` is `SimpleGraph.kneserGraph (Fin n) k`, the stable Kneser graph `SG_{n,k}`
is `SimpleGraph.schrijverGraph n k`, and the Kneser graph `KG(F)` of a set system is
`TopComb.kneserGraph F`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory TopComb TopComb.Examples
open scoped RealInnerProductSpace ENNReal

namespace UsingBorsukUlam

/-- **Theorem 3.1.1** (ham sandwich theorem for measures), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 47. Let `μ₁, …, μ_d` be finite Borel measures on `ℝ^d` (`d ≥ 1`) for which every
hyperplane has measure `0`. Then there is a hyperplane `⟪u, y⟫ = a` (`u ≠ 0`) whose open half-space
`{y | ⟪u, y⟫ > a}` has measure `μᵢ(ℝ^d) / 2` for every `i`. -/
theorem theorem_3_1_1 {d : ℕ} (hd : 1 ≤ d) (μ : Fin d → Measure (EuclideanSpace ℝ (Fin d)))
    [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 → μ i {y | ⟪u, y⟫ = a} = 0) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (a : ℝ), u ≠ 0 ∧
      ∀ i, μ i {y | a < ⟪u, y⟫} = μ i univ / 2 := by
  obtain ⟨u, a, h⟩ := MassPartition.massEquipartPropK_ham_sandwich hd μ fun l =>
    ⟨inferInstance, fun u hu a => hμ l u a hu⟩
  refine ⟨u 0, a 0, (h ⟨0, by omega⟩).1 0, fun i => ?_⟩
  have heq := (h i).2 (fun _ => 0) (fun _ => 1)
  have hpos : MassPartition.affineOrthant u a (fun _ => 0) = {y | a 0 < ⟪u 0, y⟫} := by
    ext y
    simp [MassPartition.affineOrthant, Fin.forall_fin_one, Products.walshSign]
  have hneg : MassPartition.affineOrthant u a (fun _ => 1) = {y | ⟪u 0, y⟫ < a 0} := by
    ext y
    simp [MassPartition.affineOrthant, Fin.forall_fin_one, Products.walshSign]
  rw [hpos, hneg] at heq
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin d) => ⟪u 0, y⟫ := by fun_prop
  have hle : μ i {y | ⟪u 0, y⟫ ≤ a 0} = μ i {y | ⟪u 0, y⟫ < a 0} := by
    refine le_antisymm ?_ (measure_mono fun y (hy : _ < _) => le_of_lt hy)
    calc μ i {y | ⟪u 0, y⟫ ≤ a 0}
        ≤ μ i ({y | ⟪u 0, y⟫ < a 0} ∪ {y | ⟪u 0, y⟫ = a 0}) :=
          measure_mono fun y (hy : _ ≤ _) => hy.lt_or_eq
      _ ≤ μ i {y | ⟪u 0, y⟫ < a 0} + μ i {y | ⟪u 0, y⟫ = a 0} := measure_union_le _ _
      _ = μ i {y | ⟪u 0, y⟫ < a 0} := by rw [hμ i _ _ ((h i).1 0), add_zero]
  have htot : μ i univ = μ i {y | a 0 < ⟪u 0, y⟫} + μ i {y | ⟪u 0, y⟫ ≤ a 0} := by
    rw [← measure_add_measure_compl (measurableSet_lt measurable_const hc.measurable)]
    congr 2
    ext y
    simp
  rw [htot, hle, ← heq, ← two_mul, mul_comm, ENNReal.mul_div_cancel_right two_ne_zero
    ENNReal.ofNat_ne_top]

/-- **Theorem 3.1.2** (ham sandwich theorem for point sets), J. Matoušek, *Using the Borsuk–Ulam
Theorem*, p. 48. Finite sets `A₁, …, A_d ⊆ ℝ^d` (`d ≥ 1`) are simultaneously bisected by a
hyperplane `⟪u, y⟫ = c` (`u ≠ 0`): each of the two open half-spaces contains at most `|Aᵢ| / 2`
points of each `Aᵢ`. -/
theorem theorem_3_1_2 {d : ℕ} (hd : 1 ≤ d) (A : Fin d → Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ i,
      2 * ((A i).filter fun x => c < ⟪u, x⟫).card ≤ (A i).card ∧
        2 * ((A i).filter fun x => ⟪u, x⟫ < c).card ≤ (A i).card :=
  Transversal.exists_bisecting_hyperplane hd A

/-- **Corollary 3.1.3** (ham sandwich theorem, general position version), J. Matoušek, *Using the
Borsuk–Ulam Theorem*, p. 49. Let `A₁, …, A_d ⊆ ℝ^d` (`d ≥ 1`) be disjoint finite sets whose union is
in general position: any `d + 1` or fewer of its points are affinely independent. Then some
hyperplane `⟪u, y⟫ = c` (`u ≠ 0`) bisects each `Aᵢ` exactly: each open half-space contains exactly
`⌊|Aᵢ| / 2⌋` points of `Aᵢ`, and the hyperplane contains at most one point of `Aᵢ`. -/
theorem corollary_3_1_3 {d : ℕ} (hd : 1 ≤ d) (A : Fin d → Finset (EuclideanSpace ℝ (Fin d)))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hgp : ∀ S ⊆ Finset.univ.biUnion A, S.card ≤ d + 1 →
      AffineIndependent ℝ ((↑) : S → EuclideanSpace ℝ (Fin d))) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ i,
      ((A i).filter fun x => c < ⟪u, x⟫).card = (A i).card / 2 ∧
      ((A i).filter fun x => ⟪u, x⟫ < c).card = (A i).card / 2 ∧
      ((A i).filter fun x => ⟪u, x⟫ = c).card ≤ 1 :=
  Transversal.exists_bisecting_hyperplane_of_generalPosition hd A hdisj hgp

/-- **Theorem 3.2.1** (Akiyama and Alon), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 53. Let
`A₁, …, A_d ⊆ ℝ^d` be sets of `n` points each, in general position (no hyperplane contains more than
`d` points of their union), each `Aᵢ` with its own color (so the sets are disjoint). Then the union
can be partitioned into `n` rainbow `d`-tuples `t` (with `t i ∈ Aᵢ`, every point in exactly one
tuple) whose convex hulls are pairwise disjoint. -/
theorem theorem_3_2_1 {d n : ℕ} (A : Fin d → Finset (EuclideanSpace ℝ (Fin d)))
    (hcard : ∀ i, (A i).card = n) (hdisj : Pairwise fun i j => Disjoint (A i) (A j))
    (hgp : ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c,
      ((Finset.univ.biUnion A).filter fun x => ⟪u, x⟫ = c).card ≤ d) :
    ∃ P : Finset (Fin d → EuclideanSpace ℝ (Fin d)), (∀ t ∈ P, ∀ i, t i ∈ A i) ∧
      (∀ i, ∀ x ∈ A i, ∃! t, t ∈ P ∧ t i = x) ∧
      (P : Set (Fin d → EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
        fun t => convexHull ℝ (Set.range t) :=
  Transversal.exists_rainbowPartition A hcard hdisj hgp

/-- **Theorem 3.2.2** (necklace theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 54. An
open necklace with `N` stones of `d` kinds (`b m` is the kind of the `m`-th stone), with an even
number of stones of each kind, can be divided between two thieves using at most `d` cuts: there are
cut positions `0 = c₀ ≤ c₁ ≤ ⋯ ≤ c_d ≤ c_{d+1} = N` between the stones (repeated cuts allowed) and
an assignment `T` of the `d + 1` pieces to the two thieves such that both thieves receive the same
number of stones of each kind. -/
theorem theorem_3_2_2 {N d : ℕ} (b : Fin N → Fin d) (hb : ∀ i, Even (Necklace.beadCount b i)) :
    ∃ c : Fin (d + 2) → ℕ, ∃ T : Fin (d + 1) → Fin 2, Necklace.IsSplitting b c T := by
  have h := Necklace.exists_isSplitting (k := 2) one_le_two b fun i => even_iff_two_dvd.mp (hb i)
  rwa [show (2 - 1) * d = d by omega] at h

/-- **Theorem 3.2.3** (Hobby–Rice theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 55. For
continuous probability measures `μ₁, …, μ_d` on `[0, 1]` (every point has measure `0`), there are
`d` cut points `0 = t₀ ≤ t₁ ≤ ⋯ ≤ t_d ≤ t_{d+1} = 1`, dividing `[0, 1]` into the intervals
`I_j = [t_j, t_{j+1}]`, and signs `ε_j ∈ {-1, +1}` with `∑_j ε_j μᵢ(I_j) = 0` for every `i`. -/
theorem theorem_3_2_3 {d : ℕ} (μ : Fin d → Measure unitInterval)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∃ t : Fin (d + 2) → unitInterval, Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      ∃ ε : Fin (d + 1) → ℤˣ,
        ∀ i, ∑ j, (ε j : ℝ) * (μ i).real (Icc (t j.castSucc) (t j.succ)) = 0 :=
  Necklace.hobby_rice_unitInterval μ

/-- **Theorem 3.3.2** (Lovász–Kneser theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 59.
For `k > 0` and `n ≥ 2k - 1`, the Kneser graph `KG_{n,k}` has chromatic number `n - 2k + 2`
(computed as `n + 2 - 2k`, which is exact here). -/
theorem theorem_3_3_2 {n k : ℕ} (hk : 0 < k) (hn : 2 * k - 1 ≤ n) :
    (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber = (n + 2 - 2 * k : ℕ) := by
  rcases Nat.lt_or_ge n (2 * k) with h | h
  · have hbot := SimpleGraph.kneserGraph_eq_bot_of_card_lt_two_mul (V := Fin n) (r := k)
      (by simpa using h)
    have : Nonempty {s : Finset (Fin n) // s.card = k} :=
      ⟨⟨(Finset.univ : Finset (Fin k)).map (Fin.castLEEmb (by omega)), by simp⟩⟩
    rw [hbot, SimpleGraph.chromaticNumber_bot, show n + 2 - 2 * k = 1 by omega]
    rfl
  · rw [SimpleGraph.chromaticNumber_kneserGraph_fin hk h, show n + 2 - 2 * k = n - 2 * k + 2 by
      omega]

/-- **Theorem 3.4.1** (Dol'nikov's theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 62.
For a set system `F` on `[n]` whose members are nonempty, `χ(KG(F)) ≥ cd₂(F)`. The `2`-colorability
defect `cd₂(F)` is `colorabilityDefect 2 F`: `n` minus the largest size of a union `A ∪ B` of
disjoint sets `A, B` (red and blue) neither of which contains a member of `F`, that is, the least
number of white points. -/
theorem theorem_3_4_1 {n : ℕ} (F : Set (Finset (Fin n))) (hF : ∅ ∉ F) :
    (colorabilityDefect 2 F : ℕ∞) ≤ (kneserGraph F).chromaticNumber := by
  refine le_iInf₂ fun k (hk : (kneserGraph F).Colorable k) => ?_
  have h1 := familyChromatic_le ((familyColorable_two_iff hF).mpr hk)
  have h2 := colorabilityDefect_le_familyChromatic le_rfl hF
  exact_mod_cast (h2.trans (by omega) : colorabilityDefect 2 F ≤ k)

/-- **Proposition 3.4.2**, J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 62. Let `C₁, …, C_d` be
families of compact convex sets in `ℝ^d` (`d ≥ 1`), each intersecting: any two members of `Cᵢ` meet
(so the members are nonempty). Then some hyperplane `⟪u, x⟫ = c` (`u ≠ 0`) meets all sets of
`C₁ ∪ ⋯ ∪ C_d`. -/
theorem proposition_3_4_2 {d : ℕ} (hd : 1 ≤ d) (C : Fin d → Set (Set (EuclideanSpace ℝ (Fin d))))
    (hcpt : ∀ i, ∀ K ∈ C i, IsCompact K) (hconv : ∀ i, ∀ K ∈ C i, Convex ℝ K)
    (hint : ∀ i, ∀ K ∈ C i, ∀ K' ∈ C i, (K ∩ K').Nonempty) :
    ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ), u ≠ 0 ∧ ∀ i, ∀ K ∈ C i, ∃ z ∈ K, ⟪u, z⟫ = c :=
  Transversal.exists_common_transversal_compact hd C hcpt hconv hint

/-- **Lemma 3.5.1** (Gale's lemma), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 64. For every
`d ≥ 0` and `k ≥ 1` there are `2k + d` points of `S^d` such that every open hemisphere
`{x ∈ S^d | ⟪u, x⟫ > 0}` (`u ≠ 0`) contains at least `k` of them. For `d ≥ 1` the points are
distinct; for `d = 0` they form a family with repetitions. -/
theorem lemma_3_5_1 (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ x : Fin (2 * k + d) → Sphere d, (1 ≤ d → Function.Injective x) ∧
      ∀ u : EuclideanSpace ℝ (Fin (d + 1)), u ≠ 0 →
        k ≤ (Finset.univ.filter fun i => 0 < ⟪u, (x i : EuclideanSpace ℝ (Fin (d + 1)))⟫).card :=
  exists_gale_configuration d hk

/-- **Theorem 3.5.3** (Schrijver's theorem), J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 66.
For `k ≥ 1` and `n ≥ 2k`, `χ(SG_{n,k}) = χ(KG_{n,k}) = n - 2k + 2`. -/
theorem theorem_3_5_3 {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (SimpleGraph.schrijverGraph n k).chromaticNumber = (n - 2 * k + 2 : ℕ) ∧
      (SimpleGraph.kneserGraph (Fin n) k).chromaticNumber = (n - 2 * k + 2 : ℕ) :=
  ⟨SimpleGraph.chromaticNumber_schrijverGraph hk hn,
    SimpleGraph.chromaticNumber_kneserGraph_fin hk hn⟩

end UsingBorsukUlam
