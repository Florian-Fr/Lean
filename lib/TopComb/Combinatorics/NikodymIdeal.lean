module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Ideal
public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Tactic

/-!
# Ideals of sets with the Nikodým property

An ideal `I` of subsets of a set has the *Nikodým property* if every family of bounded finitely
additive scalar measures on `I` that is bounded at each member of `I` is uniformly bounded. The
definitions are those of N. Alon, L. Drewnowski and T. Łuczak, *Stable Kneser hypergraphs and ideals
in ℕ with the Nikodým property* (2009).

* `exists_bound_of_pointwise_bound`: Nikodým's boundedness theorem for the ideal of all subsets of a
  set, for real measures.
* `densityIdeal F`: for a family `F` of finite sets, the ideal of the sets `A` with
  `|A ∩ F i| / |F i| → 0`.
* `hasNikodymProperty_densityIdeal`: a criterion for the Nikodým property of these ideals. Outside a
  finite set, for all nonnegative weights, there have to be sets that carry a fixed proportion of
  the weight and contain only a small proportion of each member of `F`.
* `HasNikodymProperty.hasPositiveSummability`: the Nikodým property implies that every divergent
  series of positive numbers diverges along a member of the ideal.
* `IsNonatomicIdeal`: nonatomic ideals.
* `not_isNonatomicIdeal_densityIdeal`: if for every finite coloring infinitely many members of `F`
  are monochromatic, the density ideal of `F` is not nonatomic.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace TopComb

universe u

variable {α ι : Type*}

/-! ### Definitions -/

/-- `μ` is a finitely additive measure on the ideal `I`. -/
def IsAdditiveOn {E : Type*} [Add E] (I : Order.Ideal (Set α)) (μ : Set α → E) : Prop :=
  ∀ A ∈ I, ∀ B ∈ I, Disjoint A B → μ (A ∪ B) = μ A + μ B

/-- **The Nikodým property** of an ideal `I` of sets: a family `M` of bounded finitely additive
scalar measures on `I` with `sup_{μ ∈ M} |μ A| < ∞` for every `A ∈ I` is uniformly bounded
(N. Alon, L. Drewnowski and T. Łuczak, *Stable Kneser hypergraphs and ideals in ℕ with the Nikodým
property* (2009), Section 2). -/
def HasNikodymProperty (𝕜 : Type*) [RCLike 𝕜] (I : Order.Ideal (Set α)) : Prop :=
  ∀ M : Set (Set α → 𝕜), (∀ μ ∈ M, IsAdditiveOn I μ ∧ ∃ C : ℝ, ∀ A ∈ I, ‖μ A‖ ≤ C) →
    (∀ A ∈ I, ∃ C : ℝ, ∀ μ ∈ M, ‖μ A‖ ≤ C) → ∃ C : ℝ, ∀ μ ∈ M, ∀ A ∈ I, ‖μ A‖ ≤ C

/-- The positive summability property of an ideal `I` of subsets of `ℕ`: for every divergent series
`∑ x n` of positive numbers there is `A ∈ I` such that `∑_{n ∈ A} x n` diverges
(N. Alon, L. Drewnowski and T. Łuczak (2009), Section 1). -/
def HasPositiveSummability (I : Order.Ideal (Set ℕ)) : Prop :=
  ∀ x : ℕ → ℝ, (∀ n, 0 < x n) → ¬ Summable x → ∃ A ∈ I, ¬ Summable (A.indicator x)

/-- An ideal `I` of sets is *nonatomic* if there are finite partitions `P n`, each refined by the
next one, such that `Z ∈ I` whenever `Z \ A n` is finite for all `n`, for a decreasing sequence of
sets `A n ∈ P n` (N. Alon, L. Drewnowski and T. Łuczak (2009), Section 2). -/
def IsNonatomicIdeal (I : Order.Ideal (Set α)) : Prop :=
  ∃ P : ℕ → Set (Set α), (∀ n, (P n).Finite ∧ Setoid.IsPartition (P n)) ∧
    (∀ n, ∀ B ∈ P (n + 1), ∃ A ∈ P n, B ⊆ A) ∧
    ∀ A : ℕ → Set α, Antitone A → (∀ n, A n ∈ P n) → ∀ Z : Set α, (∀ n, (Z \ A n).Finite) → Z ∈ I

/-- For a family `F` of finite sets, the ideal `Z(F)` of the sets `A` whose relative densities
`|A ∩ F i| / |F i|` tend to `0` (N. Alon, L. Drewnowski and T. Łuczak (2009), Section 2). For a
sequence `F` this is convergence for `i → ∞`, see `mem_densityIdeal_nat`. -/
def densityIdeal (F : ι → Finset α) : Order.Ideal (Set α) where
  carrier := {A | Tendsto (fun i => ((A ∩ F i).ncard : ℝ) / (F i).card) cofinite (𝓝 0)}
  lower' := by
    intro A B hBA hA
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hA
    gcongr
    exact (F i).finite_toSet.inter_of_right _
  nonempty' := ⟨∅, by simpa using tendsto_const_nhds⟩
  directed' := by
    intro A hA B hB
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    have h := Tendsto.add hA hB
    rw [add_zero] at h
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) h
    rw [← add_div]
    gcongr
    rw [Set.union_inter_distrib_right]
    exact_mod_cast Set.ncard_union_le _ _

theorem mem_densityIdeal {F : ι → Finset α} {A : Set α} : A ∈ densityIdeal F ↔
    Tendsto (fun i => ((A ∩ F i).ncard : ℝ) / (F i).card) cofinite (𝓝 0) := Iff.rfl

theorem mem_densityIdeal_nat {F : ℕ → Finset α} {A : Set α} : A ∈ densityIdeal F ↔
    Tendsto (fun i => ((A ∩ F i).ncard : ℝ) / (F i).card) atTop (𝓝 0) := by
  rw [mem_densityIdeal, Nat.cofinite_eq_atTop]

/-! ### Nikodým's boundedness theorem for the power set -/

section PowerSet

variable {μ : Set α → ℝ}

theorem additive_empty (hadd : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) : μ ∅ = 0 := by
  have h := hadd ∅ ∅ (Set.disjoint_empty _)
  rw [Set.union_empty] at h
  linarith

theorem additive_biUnion (hadd : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) {κ : Type*}
    (s : Finset κ) (E : κ → Set α) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (E i) (E j)) :
    μ (⋃ i ∈ s, E i) = ∑ i ∈ s, μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using additive_empty hadd
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, hadd, ih, Finset.sum_insert ha]
    · exact fun i hi j hj => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    · rw [Set.disjoint_iUnion₂_right]
      exact fun i hi => hd a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi)
        fun h => ha (h ▸ hi)

/-- For a bounded finitely additive measure and disjoint sets `D 0, D 1, …`, the measure is at most
`1` in absolute value on all subsets of some `D n`. -/
theorem exists_forall_subset_abs_le_one (hadd : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    {C : ℝ} (hC : ∀ A, |μ A| ≤ C) {D : ℕ → Set α} (hD : Pairwise (Function.onFun Disjoint D)) :
    ∃ n, ∀ B ⊆ D n, |μ B| ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  choose B hB hB1 using hcon
  have hBd : ∀ i j, i ≠ j → Disjoint (B i) (B j) := fun i j hij =>
    Set.disjoint_of_subset (hB i) (hB j) (hD hij)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C)
  let S := Finset.range N
  have hsum : (N : ℝ) ≤ ∑ i ∈ S, |μ (B i)| := by
    have := Finset.card_nsmul_le_sum S (fun i => |μ (B i)|) 1 fun i _ => (hB1 i).le
    simpa [S] using this
  have hpos := additive_biUnion hadd (S.filter fun i => 0 ≤ μ (B i)) B fun i _ j _ h => hBd i j h
  have hneg := additive_biUnion hadd (S.filter fun i => ¬ 0 ≤ μ (B i)) B fun i _ j _ h => hBd i j h
  have h1 : ∑ i ∈ S, |μ (B i)| = ∑ i ∈ S.filter (fun i => 0 ≤ μ (B i)), μ (B i) -
      ∑ i ∈ S.filter (fun i => ¬ 0 ≤ μ (B i)), μ (B i) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => 0 ≤ μ (B i)), sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2
    · exact Finset.sum_congr rfl fun i hi => abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)
  rw [← hpos, ← hneg] at h1
  have h2 := abs_le.mp (hC (⋃ i ∈ S.filter (fun i => 0 ≤ μ (B i)), B i))
  have h3 := abs_le.mp (hC (⋃ i ∈ S.filter (fun i => ¬ 0 ≤ μ (B i)), B i))
  linarith [h2.2, h3.1]

/-- A sequence of sets that is thinned out: from a bounded finitely additive measure and an infinite
set `J` of indices of disjoint sets one gets an infinite subset of `J` whose union has only subsets
of measure at most `1`. -/
theorem exists_infinite_subset_abs_le_one (hadd : ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    {C : ℝ} (hC : ∀ A, |μ A| ≤ C) {E : ℕ → Set α} (hE : Pairwise (Function.onFun Disjoint E))
    {J : Set ℕ} (hJ : J.Infinite) :
    ∃ J' ⊆ J, J'.Infinite ∧ ∀ B ⊆ ⋃ j ∈ J', E j, |μ B| ≤ 1 := by
  -- divide `J` into infinitely many infinite sets
  let e : ℕ ≃ J := by
    have := hJ.to_subtype
    exact (Nat.Subtype.orderIsoOfNat J).toEquiv
  let K : ℕ → Set ℕ := fun n => Set.range fun m => (e (Nat.pair n m) : ℕ)
  have hKinj : ∀ n, Function.Injective fun m => (e (Nat.pair n m) : ℕ) := fun n a b h =>
    (Nat.pair_eq_pair.mp (e.injective (Subtype.ext h))).2
  obtain ⟨n, hn⟩ := exists_forall_subset_abs_le_one hadd hC (D := fun n => ⋃ j ∈ K n, E j) (by
    intro a b hab
    rw [Function.onFun, Set.disjoint_iUnion₂_left]
    rintro _ ⟨m, rfl⟩
    rw [Set.disjoint_iUnion₂_right]
    rintro _ ⟨m', rfl⟩
    exact hE fun h => hab (Nat.pair_eq_pair.mp (e.injective (Subtype.ext h))).1)
  exact ⟨K n, by rintro _ ⟨m, rfl⟩; exact (e _).2, Set.infinite_range_of_injective (hKinj n), hn⟩

/-- **Nikodým's boundedness theorem** for real finitely additive measures on the power set: a family
of bounded finitely additive measures that is bounded at each set is uniformly bounded. -/
theorem exists_bound_of_pointwise_bound {M : Set (Set α → ℝ)}
    (hadd : ∀ μ ∈ M, ∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B)
    (hbdd : ∀ μ ∈ M, ∃ C, ∀ A, |μ A| ≤ C) (hpt : ∀ A, ∃ C, ∀ μ ∈ M, |μ A| ≤ C) :
    ∃ C, ∀ μ ∈ M, ∀ A, |μ A| ≤ C := by
  classical
  by_contra hcon
  -- `U E`: the measures are not uniformly bounded on the subsets of `E`
  let U : Set α → Prop := fun E => ∀ C, ∃ μ ∈ M, ∃ A ⊆ E, C < |μ A|
  have hU : U Set.univ := by
    intro C
    by_contra h
    push Not at h
    exact hcon ⟨C, fun μ hμ A => h μ hμ A (Set.subset_univ _)⟩
  choose c hc using hpt
  -- split off a set of large measure
  have hstep : ∀ (E : {E // U E}) (p : ℝ), ∃ (E' : {E // U E}) (μ : Set α → ℝ), μ ∈ M ∧
      E'.1 ⊆ E.1 ∧ p < |μ (E.1 \ E'.1)| := by
    rintro ⟨E, hE⟩ p
    obtain ⟨μ, hμ, A, hA, hAp⟩ := hE (|p| + c E)
    have hsplit : μ E = μ A + μ (E \ A) := by
      rw [← hadd μ hμ A (E \ A) Set.disjoint_sdiff_right, Set.union_sdiff_cancel hA]
    have hE1 := hc E μ hμ
    have hc0 : 0 ≤ c E := (abs_nonneg _).trans hE1
    have hAp' : p < |μ A| := lt_of_le_of_lt ((le_abs_self p).trans (by linarith)) hAp
    have hBp : p < |μ (E \ A)| := by
      have h1 : μ A = μ E - μ (E \ A) := by linarith
      have h2 : |μ A| ≤ |μ E| + |μ (E \ A)| := by rw [h1]; exact abs_sub _ _
      linarith [le_abs_self p]
    by_cases hUA : U A
    · exact ⟨⟨A, hUA⟩, μ, hμ, hA, hBp⟩
    · refine ⟨⟨E \ A, fun C => ?_⟩, μ, hμ, Set.sdiff_subset, ?_⟩
      · simp only [U] at hUA
        push Not at hUA
        obtain ⟨C', hC'⟩ := hUA
        obtain ⟨ν, hν, B, hB, hBC⟩ := hE (|C| + |C'|)
        refine ⟨ν, hν, B \ A, Set.sdiff_subset_sdiff_left hB, ?_⟩
        have h1 : ν B = ν (B ∩ A) + ν (B \ A) := by
          rw [← hadd ν hν _ _ Set.disjoint_sdiff_inter.symm, Set.inter_union_sdiff]
        have h2 := hC' ν hν (B ∩ A) Set.inter_subset_right
        have h3 : |ν B| ≤ |ν (B ∩ A)| + |ν (B \ A)| := by rw [h1]; exact abs_add_le _ _
        linarith [le_abs_self C, le_abs_self C']
      · rwa [Set.sdiff_sdiff_cancel_left hA]
  choose next ν hν hnext hνp using hstep
  -- the sequence of sets; `T n` bounds the measures of the first `n` differences
  let step : {E // U E} × ℝ → {E // U E} × ℝ := fun q =>
    (next q.1 (q.2 + 2), q.2 + 1 + c (q.1.1 \ (next q.1 (q.2 + 2)).1))
  let q : ℕ → {E // U E} × ℝ := fun n => step^[n] (⟨Set.univ, hU⟩, 0)
  have hq : ∀ n, q (n + 1) = step (q n) := fun n => Function.iterate_succ_apply' _ _ _
  let S : ℕ → Set α := fun n => (q n).1.1
  let E : ℕ → Set α := fun n => S n \ S (n + 1)
  let μ : ℕ → Set α → ℝ := fun n => ν (q n).1 ((q n).2 + 2)
  have hμM : ∀ n, μ n ∈ M := fun n => hν _ _
  have hSS : ∀ n, S (n + 1) = (next (q n).1 ((q n).2 + 2)).1 := fun n => by
    simp only [S, hq, step]
  have hSanti : Antitone S := antitone_nat_of_succ_le fun n => by
    rw [hSS]
    exact hnext _ _
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    have key : ∀ a b, a < b → Disjoint (E a) (E b) := fun a b hab =>
      Set.disjoint_left.mpr fun x hx hx' => hx.2 (hSanti hab hx'.1)
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    exacts [key a b h, (key b a h).symm]
  have hμE : ∀ n, (q n).2 + 2 < |μ n (E n)| := fun n => by
    have := hνp (q n).1 ((q n).2 + 2)
    simpa only [E, S, hSS, μ] using this
  have hT : ∀ n, (q (n + 1)).2 = (q n).2 + 1 + c (E n) := fun n => by
    simp only [hq, step, E, S]
  have hc0 : ∀ A, 0 ≤ c A := fun A => by
    obtain ⟨m, hm, -⟩ := hU 0
    exact (abs_nonneg _).trans (hc A m hm)
  have hTsum : ∀ n, (q n).2 = n + ∑ i ∈ Finset.range n, c (E i) := by
    intro n
    induction n with
    | zero => simp [q]
    | succ n ih => rw [hT, ih, Finset.sum_range_succ]; push_cast; ring
  -- thin out the sequence
  choose bd hbd using hbdd
  have hthin : ∀ J : {J : Set ℕ // J.Infinite}, ∃ J' : {J : Set ℕ // J.Infinite},
      J'.1 ⊆ J.1 ∧ (∀ j ∈ J'.1, sInf J.1 < j) ∧
        ∀ B ⊆ ⋃ j ∈ J'.1, E j, |μ (sInf J.1) B| ≤ 1 := by
    rintro ⟨J, hJ⟩
    have hJ' : (J \ Set.Iic (sInf J)).Infinite := hJ.sdiff (Set.finite_Iic _)
    obtain ⟨J', h1, h2, h3⟩ := exists_infinite_subset_abs_le_one (hadd _ (hμM (sInf J)))
      (hbd _ (hμM (sInf J))) hEd hJ'
    exact ⟨⟨J', h2⟩, h1.trans Set.sdiff_subset, fun j hj => not_le.mp (h1 hj).2, h3⟩
  choose th hth1 hth2 hth3 using hthin
  let J : ℕ → {J : Set ℕ // J.Infinite} := fun n => th^[n] ⟨Set.univ, Set.infinite_univ⟩
  have hJs : ∀ n, J (n + 1) = th (J n) := fun n => Function.iterate_succ_apply' _ _ _
  have hJanti : Antitone fun n => (J n).1 := antitone_nat_of_succ_le fun n => by
    simp only [hJs]
    exact hth1 _
  let m : ℕ → ℕ := fun n => sInf (J n).1
  have hmJ : ∀ n, m n ∈ (J n).1 := fun n => Nat.sInf_mem (J n).2.nonempty
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun n => by
    refine hth2 (J n) _ ?_
    rw [← hJs]
    exact hmJ (n + 1)
  -- the union of the selected sets
  let A : Set α := ⋃ n, E (m n)
  obtain ⟨n, hn⟩ := exists_nat_gt (c A)
  have hA : A = ((⋃ i ∈ Finset.range n, E (m i)) ∪ E (m n)) ∪ ⋃ i ∈ Set.Ioi n, E (m i) := by
    ext x
    simp only [A, Set.mem_iUnion, Set.mem_union, Finset.mem_range, Set.mem_Ioi, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      rcases lt_trichotomy i n with h | rfl | h
      exacts [Or.inl (Or.inl ⟨i, h, hi⟩), Or.inl (Or.inr hi), Or.inr ⟨i, h, hi⟩]
    · rintro ((⟨i, -, hi⟩ | hi) | ⟨i, -, hi⟩)
      exacts [⟨i, hi⟩, ⟨n, hi⟩, ⟨i, hi⟩]
  have hEm : ∀ i j, i ≠ j → Disjoint (E (m i)) (E (m j)) := fun i j hij => hEd (hm.injective.ne hij)
  have hadd' := hadd _ (hμM (m n))
  have h1 : μ (m n) A = ∑ i ∈ Finset.range n, μ (m n) (E (m i)) + μ (m n) (E (m n)) +
      μ (m n) (⋃ i ∈ Set.Ioi n, E (m i)) := by
    rw [hA, hadd', hadd', additive_biUnion hadd' _ _ fun i _ j _ h => hEm i j h]
    · rw [Set.disjoint_iUnion₂_left]
      exact fun i hi => hEm i n (Finset.mem_range.mp hi).ne
    · rw [Set.disjoint_union_left, Set.disjoint_iUnion₂_left]
      refine ⟨fun i hi => ?_, ?_⟩ <;> rw [Set.disjoint_iUnion₂_right] <;> intro j hj
      · exact hEm i j ((Finset.mem_range.mp hi).trans hj).ne
      · exact hEm n j (ne_of_lt hj)
  have h2 : |μ (m n) (⋃ i ∈ Set.Ioi n, E (m i))| ≤ 1 := by
    refine hth3 (J n) _ (Set.iUnion₂_subset fun i hi => ?_)
    rw [← hJs]
    exact Set.subset_biUnion_of_mem (u := E) (hJanti (Nat.succ_le_of_lt hi) (hmJ i))
  have h3 : |∑ i ∈ Finset.range n, μ (m n) (E (m i))| ≤ ∑ i ∈ Finset.range (m n), c (E i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => hc (E (m i)) _ (hμM (m n))).trans ?_)
    rw [← Finset.sum_image (f := fun i => c (E i)) (s := Finset.range n) (g := m)
      fun i _ j _ h => hm.injective h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => hc0 _
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hm (Finset.mem_range.mp hj))
  have h4 := hμE (m n)
  rw [hTsum] at h4
  have h5 := hc A _ (hμM (m n))
  have h6 : (n : ℝ) ≤ m n := by exact_mod_cast hm.id_le n
  have h7 : |μ (m n) (E (m n))| ≤ |μ (m n) A| + |∑ i ∈ Finset.range n, μ (m n) (E (m i))| +
      |μ (m n) (⋃ i ∈ Set.Ioi n, E (m i))| := by
    have h8 : μ (m n) (E (m n)) = μ (m n) A - ∑ i ∈ Finset.range n, μ (m n) (E (m i)) -
        μ (m n) (⋃ i ∈ Set.Ioi n, E (m i)) := by linarith
    rw [h8]
    exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
  linarith

end PowerSet

/-! ### Density ideals -/

/-- If every point lies in finitely many members of `F`, the density ideal contains the finite
sets. -/
theorem finite_mem_densityIdeal {F : ι → Finset α} (hF : ∀ v, {i | v ∈ F i}.Finite) {A : Set α}
    (hA : A.Finite) : A ∈ densityIdeal F := by
  rw [mem_densityIdeal]
  refine tendsto_const_nhds.congr' ?_
  have h : (⋃ v ∈ A, {i | v ∈ F i}).Finite := hA.biUnion fun v _ => hF v
  filter_upwards [h.compl_mem_cofinite] with i hi
  have h0 : A ∩ F i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv =>
    hi (Set.mem_biUnion hv.1 hv.2)
  simp [h0]

/-- Countably many members of a density ideal with relative densities at most `2 ^ (-k)` have their
union in the ideal. -/
theorem iUnion_mem_densityIdeal {F : ι → Finset α} {D : ℕ → Set α}
    (hD : ∀ k, D k ∈ densityIdeal F)
    (hd : ∀ k i, ((D k ∩ F i).ncard : ℝ) ≤ (1 / 2) ^ k * (F i).card) :
    ⋃ k, D k ∈ densityIdeal F := by
  classical
  have hhead : ∀ N, ⋃ k ∈ Finset.range N, D k ∈ densityIdeal F := by
    intro N
    induction N with
    | zero => simpa using (densityIdeal F).bot_mem
    | succ N ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert]
      exact (densityIdeal F).sup_mem (hD N) ih
  have htail : ∀ N i, (((⋃ k ∈ Set.Ici N, D k) ∩ F i).ncard : ℝ) ≤
      2 * (1 / 2) ^ N * (F i).card := by
    intro N i
    let T := (F i).filter fun v => ∃ k, N ≤ k ∧ v ∈ D k
    have hT : ((⋃ k ∈ Set.Ici N, D k) ∩ F i) = (T : Set α) := by
      ext v
      simp [T, and_comm]
    have hex : ∃ m, ∀ v ∈ T, ∃ k, N ≤ k ∧ k < N + m ∧ v ∈ D k := by
      have h1 : ∀ v ∈ T, ∃ k, N ≤ k ∧ v ∈ D k := fun v hv => (Finset.mem_filter.mp hv).2
      choose! κ hκ using h1
      exact ⟨T.sup κ + 1, fun v hv => ⟨κ v, (hκ v hv).1,
        by have := Finset.le_sup (f := κ) hv; omega, (hκ v hv).2⟩⟩
    obtain ⟨m, hm⟩ := hex
    have hsub : T ⊆ (Finset.range m).biUnion fun j => (F i).filter (· ∈ D (N + j)) := by
      intro v hv
      obtain ⟨k, hk, hkm, hvk⟩ := hm v hv
      refine Finset.mem_biUnion.mpr ⟨k - N, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, ?_⟩⟩
      rwa [Nat.add_sub_cancel' hk]
    have hcard : ∀ k, ((F i).filter (· ∈ D k)).card = (D k ∩ F i).ncard := fun k => by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext v
      simp [and_comm]
    rw [hT, Set.ncard_coe_finset]
    calc (T.card : ℝ) ≤ ∑ j ∈ Finset.range m, (((F i).filter (· ∈ D (N + j))).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ N * ((F i).card : ℝ) * (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hcard]
          refine (hd _ i).trans (le_of_eq ?_)
          rw [pow_add]
          ring
      _ = (1 / 2) ^ N * (F i).card * ∑ j ∈ Finset.range m, (1 / 2) ^ j := by rw [Finset.mul_sum]
      _ ≤ (1 / 2) ^ N * (F i).card * 2 := by
          gcongr
          exact sum_geometric_two_le m
      _ = _ := by ring
  rw [mem_densityIdeal, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 4 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have h1 := Metric.tendsto_nhds.mp (mem_densityIdeal.mp (hhead N)) (ε / 2) (by positivity)
  filter_upwards [h1] with i hi
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hi ⊢
  have hU : (⋃ k, D k) ∩ F i = ((⋃ k ∈ Finset.range N, D k) ∩ F i) ∪
      ((⋃ k ∈ Set.Ici N, D k) ∩ F i) := by
    rw [← Set.union_inter_distrib_right]
    congr 1
    ext v
    simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, Set.mem_Ici, exists_prop]
    constructor
    · rintro ⟨k, hk⟩
      rcases lt_or_ge k N with h | h
      exacts [Or.inl ⟨k, h, hk⟩, Or.inr ⟨k, h, hk⟩]
    · rintro (⟨k, -, hk⟩ | ⟨k, -, hk⟩) <;> exact ⟨k, hk⟩
  rw [hU]
  have h2 : (((⋃ k ∈ Set.Ici N, D k) ∩ F i).ncard : ℝ) / (F i).card ≤ 2 * (1 / 2) ^ N :=
    div_le_of_le_mul₀ (by positivity) (by positivity) (htail N i)
  calc _ ≤ (((⋃ k ∈ Finset.range N, D k) ∩ F i).ncard +
        ((⋃ k ∈ Set.Ici N, D k) ∩ F i).ncard : ℝ) / (F i).card := by
        gcongr
        exact_mod_cast Set.ncard_union_le _ _
    _ < ε := by rw [add_div]; linarith

/-- The hypothesis of the criterion for the Nikodým property: every point lies in finitely many
members of `F`, and for every `a > 0`, outside a finite set, for all nonnegative weights every
finite set contains a set of relative densities at most `a` with a fixed proportion of the
weight. -/
def HasSparseHeavySets (F : ι → Finset α) : Prop :=
  (∀ v, {i | v ∈ F i}.Finite) ∧ ∀ a : ℝ, 0 < a → ∃ K : Finset α, ∃ c : ℝ, 0 < c ∧
    ∀ x : α → ℝ, (∀ v, 0 ≤ x v) → ∀ E : Finset α, Disjoint E K → ∃ W ⊆ E,
      (∀ i, (((W : Set α) ∩ F i).ncard : ℝ) ≤ a * (F i).card) ∧ c * ∑ v ∈ E, x v ≤ ∑ v ∈ W, x v

/-- The value of a finitely additive measure on a finite set is the sum over its points. -/
theorem IsAdditiveOn.apply_finset {I : Order.Ideal (Set α)} {μ : Set α → ℝ} (hμ : IsAdditiveOn I μ)
    (hfin : ∀ A : Set α, A.Finite → A ∈ I) (E : Finset α) : μ E = ∑ v ∈ E, μ {v} := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    have h := hμ ∅ I.bot_mem ∅ I.bot_mem (Set.disjoint_empty _)
    rw [Set.union_empty] at h
    simpa using h
  | insert v E hv ih =>
    rw [Finset.sum_insert hv, ← ih, ← hμ _ (hfin _ (Set.finite_singleton v)) _
      (hfin _ E.finite_toSet) (by simpa using hv), Finset.coe_insert, Set.insert_eq]

theorem exists_bound_densityIdeal {F : ι → Finset α} (hF : HasSparseHeavySets F)
    {M : Set (Set α → ℝ)} (hadd : ∀ μ ∈ M, IsAdditiveOn (densityIdeal F) μ)
    (hbdd : ∀ μ ∈ M, ∃ C, ∀ A ∈ densityIdeal F, |μ A| ≤ C)
    (hpt : ∀ A ∈ densityIdeal F, ∃ C, ∀ μ ∈ M, |μ A| ≤ C) :
    ∃ C, ∀ μ ∈ M, ∀ A ∈ densityIdeal F, |μ A| ≤ C := by
  classical
  have hfin : ∀ A : Set α, A.Finite → A ∈ densityIdeal F := fun A hA =>
    finite_mem_densityIdeal hF.1 hA
  by_contra hcon
  push Not at hcon
  -- sets of small relative density and large measure
  have hD : ∀ k : ℕ, ∃ D ∈ densityIdeal F,
      (∀ i, ((D ∩ F i).ncard : ℝ) ≤ (1 / 2) ^ k * (F i).card) ∧ ∃ μ ∈ M, (k : ℝ) < |μ D| := by
    intro k
    by_cases hf : ∃ C₀, ∀ μ ∈ M, ∀ E : Finset α, |μ E| ≤ C₀
    · obtain ⟨C₀, hC₀⟩ := hf
      obtain ⟨μ, hμ, A, hA, hAk⟩ := hcon (k + C₀)
      have hev := Metric.tendsto_nhds.mp (mem_densityIdeal.mp hA) ((1 / 2) ^ k) (by positivity)
      rw [eventually_cofinite] at hev
      let K : Finset α := hev.toFinset.biUnion F
      refine ⟨A \ K, (densityIdeal F).lower Set.sdiff_subset hA, fun i => ?_, μ, hμ, ?_⟩
      · by_cases hi : dist (((A ∩ F i).ncard : ℝ) / (F i).card) 0 < (1 / 2) ^ k
        · rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hi
          rcases Nat.eq_zero_or_pos (F i).card with h0 | h0
          · rw [Finset.card_eq_zero.mp h0]
            simp
          · rw [div_lt_iff₀ (by exact_mod_cast h0)] at hi
            refine le_trans ?_ hi.le
            exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ Set.sdiff_subset)
              ((F i).finite_toSet.inter_of_right _)
        · have h0 : (A \ K) ∩ F i = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun v hv =>
            hv.1.2 (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
              ⟨i, hev.mem_toFinset.mpr hi, hv.2⟩))
          rw [h0]
          simp
      · have h1 : μ A = μ (A ∩ K) + μ (A \ K) := by
          rw [← hadd μ hμ _ ((densityIdeal F).lower Set.inter_subset_left hA) _
            ((densityIdeal F).lower Set.sdiff_subset hA) Set.disjoint_sdiff_inter.symm,
            Set.inter_union_sdiff]
        have h2 : |μ (A ∩ K)| ≤ C₀ := by
          have h3 := hC₀ μ hμ (K.filter (· ∈ A))
          rwa [show ((K.filter (· ∈ A) : Finset α) : Set α) = A ∩ K by
            ext v; simp [and_comm]] at h3
        have h3 : |μ A| ≤ |μ (A ∩ K)| + |μ (A \ K)| := by rw [h1]; exact abs_add_le _ _
        linarith
    · push Not at hf
      obtain ⟨K, c, hc, hW⟩ := hF.2 ((1 / 2) ^ k) (by positivity)
      choose! b hb using hpt
      obtain ⟨μ, hμ, E, hE⟩ := hf (∑ B ∈ K.powerset, |b B| + k / c)
      have hsum : ∀ E : Finset α, μ E = ∑ v ∈ E, μ {v} := (hadd μ hμ).apply_finset hfin
      have h1 : |μ (E ∩ K : Finset α)| ≤ ∑ B ∈ K.powerset, |b B| := by
        refine ((hb _ (hfin _ (E ∩ K).finite_toSet) μ hμ).trans (le_abs_self _)).trans ?_
        exact Finset.single_le_sum (f := fun B : Finset α => |b B|) (fun _ _ => abs_nonneg _)
          (Finset.mem_powerset.mpr Finset.inter_subset_right)
      have h2 : k / c < |μ (E \ K : Finset α)| := by
        have h3 : μ E = μ (E ∩ K : Finset α) + μ (E \ K : Finset α) := by
          rw [hsum, hsum, hsum, Finset.sum_inter_add_sum_sdiff]
        have h4 : |μ E| ≤ |μ (E ∩ K : Finset α)| + |μ (E \ K : Finset α)| := by
          rw [h3]
          exact abs_add_le _ _
        linarith
      obtain ⟨s, hs, hsE⟩ : ∃ s : ℝ, |s| = 1 ∧
          s * μ (E \ K : Finset α) = |μ (E \ K : Finset α)| := by
        rcases le_total 0 (μ (E \ K : Finset α)) with h | h
        · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
        · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
      obtain ⟨W, hWE, hWd, hWc⟩ := hW (fun v => max (s * μ {v}) 0) (fun v => le_max_right _ _)
        (E \ K) Finset.sdiff_disjoint
      refine ⟨(W.filter fun v => 0 < s * μ {v} : Finset α), hfin _ (Finset.finite_toSet _),
        fun i => ?_, μ, hμ, ?_⟩
      · refine le_trans ?_ (hWd i)
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _
          (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
          ((F i).finite_toSet.inter_of_right _)
      · have h3 : s * μ (W.filter fun v => 0 < s * μ {v} : Finset α) =
            ∑ v ∈ W, max (s * μ {v}) 0 := by
          rw [hsum, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with h
          · exact (max_eq_left h.le).symm
          · exact (max_eq_right (not_lt.mp h)).symm
        have h4 : |μ (E \ K : Finset α)| ≤ ∑ v ∈ E \ K, max (s * μ {v}) 0 := by
          rw [← hsE, hsum, Finset.mul_sum]
          exact Finset.sum_le_sum fun v _ => le_max_left _ _
        have h5 : (k : ℝ) < c * |μ (E \ K : Finset α)| := by
          rwa [div_lt_iff₀ hc, mul_comm] at h2
        have h6 : |μ (W.filter fun v => 0 < s * μ {v} : Finset α)| =
            |s * μ (W.filter fun v => 0 < s * μ {v} : Finset α)| := by rw [abs_mul, hs, one_mul]
        rw [h6, h3]
        refine lt_of_lt_of_le (h5.trans_le ?_) (le_abs_self _)
        exact (mul_le_mul_of_nonneg_left h4 hc.le).trans hWc
  choose D hDI hDd μ hμ hμD using hD
  -- all subsets of the union of these sets belong to the ideal
  have hU : ⋃ k, D k ∈ densityIdeal F := iUnion_mem_densityIdeal hDI hDd
  have hsub : ∀ B, B ∩ ⋃ k, D k ∈ densityIdeal F := fun B =>
    (densityIdeal F).lower Set.inter_subset_right hU
  obtain ⟨C, hC⟩ := exists_bound_of_pointwise_bound
    (M := (fun μ B => μ (B ∩ ⋃ k, D k)) '' M) (by
      rintro _ ⟨ν, hν, rfl⟩ A B hAB
      change ν _ = ν _ + ν _
      rw [Set.union_inter_distrib_right]
      exact hadd ν hν _ (hsub A) _ (hsub B)
        (Set.disjoint_of_subset Set.inter_subset_left Set.inter_subset_left hAB)) (by
      rintro _ ⟨ν, hν, rfl⟩
      obtain ⟨C, hC⟩ := hbdd ν hν
      exact ⟨C, fun A => hC _ (hsub A)⟩) (by
      intro A
      obtain ⟨C, hC⟩ := hpt _ (hsub A)
      exact ⟨C, by rintro _ ⟨ν, hν, rfl⟩; exact hC ν hν⟩)
  obtain ⟨k, hk⟩ := exists_nat_gt C
  have h := hC _ ⟨μ k, hμ k, rfl⟩ (D k)
  change |μ k (D k ∩ _)| ≤ C at h
  rw [Set.inter_eq_left.mpr (Set.subset_iUnion D k)] at h
  linarith [hμD k]

/-- **A criterion for the Nikodým property** of density ideals. It is satisfied by the ideals of
N. Alon, L. Drewnowski and T. Łuczak (2009). They obtain the Nikodým property from the positive
summability property with a theorem of L. Drewnowski and P. J. Paúl (2000). -/
theorem hasNikodymProperty_densityIdeal (𝕜 : Type*) [RCLike 𝕜] {F : ι → Finset α}
    (hF : HasSparseHeavySets F) : HasNikodymProperty 𝕜 (densityIdeal F) := by
  intro M hM hpt
  have key : ∀ f : 𝕜 →+ ℝ, (∀ z, |f z| ≤ ‖z‖) →
      ∃ C, ∀ μ ∈ M, ∀ A ∈ densityIdeal F, |f (μ A)| ≤ C := by
    intro f hf
    obtain ⟨C, hC⟩ := exists_bound_densityIdeal hF (M := (fun μ A => f (μ A)) '' M) (by
        rintro _ ⟨μ, hμ, rfl⟩ A hA B hB hAB
        change f _ = f _ + f _
        rw [(hM μ hμ).1 A hA B hB hAB, map_add]) (by
        rintro _ ⟨μ, hμ, rfl⟩
        obtain ⟨C, hC⟩ := (hM μ hμ).2
        exact ⟨C, fun A hA => (hf _).trans (hC A hA)⟩) (by
        intro A hA
        obtain ⟨C, hC⟩ := hpt A hA
        exact ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact (hf _).trans (hC μ hμ)⟩)
    exact ⟨C, fun μ hμ A hA => hC _ ⟨μ, hμ, rfl⟩ A hA⟩
  obtain ⟨C₁, h₁⟩ := key RCLike.re RCLike.abs_re_le_norm
  obtain ⟨C₂, h₂⟩ := key RCLike.im RCLike.abs_im_le_norm
  refine ⟨C₁ + C₂, fun μ hμ A hA => ?_⟩
  have h : ‖μ A‖ ≤ |RCLike.re (μ A)| + |RCLike.im (μ A)| := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [RCLike.norm_sq_eq_def, add_sq, sq_abs, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (RCLike.re (μ A))) (abs_nonneg (RCLike.im (μ A)))]
  exact h.trans (add_le_add (h₁ μ hμ A hA) (h₂ μ hμ A hA))

/-- An ideal of subsets of `ℕ` that contains the finite sets and has the Nikodým property has the
positive summability property (N. Alon, L. Drewnowski and T. Łuczak (2009), Section 2). -/
theorem HasNikodymProperty.hasPositiveSummability {I : Order.Ideal (Set ℕ)}
    (h : HasNikodymProperty ℝ I) (hfin : ∀ A : Set ℕ, A.Finite → A ∈ I) :
    HasPositiveSummability I := by
  classical
  intro x hx hsum
  by_contra hcon
  push Not at hcon
  have hind : ∀ (A : Set ℕ) (i : ℕ), 0 ≤ A.indicator x i := fun A i => by
    rw [Set.indicator_apply]
    split_ifs
    exacts [(hx i).le, le_rfl]
  have hnn : ∀ (A : Set ℕ) (n : ℕ), 0 ≤ ∑ i ∈ Finset.range n, A.indicator x i := fun A n =>
    Finset.sum_nonneg fun i _ => hind A i
  obtain ⟨C, hC⟩ := h (Set.range fun (n : ℕ) (A : Set ℕ) => ∑ i ∈ Finset.range n, A.indicator x i)
    (by
      rintro _ ⟨n, rfl⟩
      refine ⟨fun A _ B _ hAB => ?_, ∑ i ∈ Finset.range n, x i, fun A _ => ?_⟩
      · change ∑ i ∈ Finset.range n, (A ∪ B).indicator x i = _
        rw [Set.indicator_union_of_disjoint hAB, ← Finset.sum_add_distrib]
      · rw [Real.norm_of_nonneg (hnn A n)]
        exact Finset.sum_le_sum fun i _ => by
          rw [Set.indicator_apply]
          split_ifs
          exacts [le_rfl, (hx i).le])
    (by
      intro A hA
      refine ⟨∑' i, A.indicator x i, ?_⟩
      rintro _ ⟨n, rfl⟩
      rw [Real.norm_of_nonneg (hnn A n)]
      exact (hcon A hA).sum_le_tsum _ fun i _ => hind A i)
  refine hsum (summable_of_sum_range_le (fun n => (hx n).le) (c := C) fun n => ?_)
  have h1 := hC _ ⟨n, rfl⟩ _ (hfin _ (Finset.range n).finite_toSet)
  rw [Real.norm_of_nonneg (hnn _ n)] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) h1
  rw [Set.indicator_of_mem (Finset.mem_coe.mpr hi)]

/-! ### Ideals that are not nonatomic -/

/-- For every coloring with finitely many colors, infinitely many members of `F` are contained in
`A` and monochromatic. -/
def IsRamseyFor {α : Type u} (F : ι → Finset α) (A : Set α) : Prop :=
  ∀ (κ : Type u) [Finite κ] (c : α → κ), {i | (F i : Set α) ⊆ A ∧ ∃ b, ∀ v ∈ F i, c v = b}.Infinite

/-- If `A` is covered by finitely many sets, one of them inherits the property `IsRamseyFor F`. -/
theorem IsRamseyFor.exists_mem {α : Type u} {F : ι → Finset α} (hF : ∀ i, (F i).Nonempty)
    {A : Set α} (hA : IsRamseyFor F A) {Q : Set (Set α)} (hQ : Q.Finite) (hAQ : A ⊆ ⋃₀ Q) :
    ∃ B ∈ Q, IsRamseyFor F B := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ B : Q, ∃ (κ : Type u) (_ : Finite κ) (c : α → κ),
      {i | (F i : Set α) ⊆ B.1 ∧ ∃ b, ∀ v ∈ F i, c v = b}.Finite := by
    intro B
    have := hcon B.1 B.2
    unfold IsRamseyFor at this
    push Not at this
    obtain ⟨κ, h, c, hc⟩ := this
    exact ⟨κ, h, c, hc⟩
  choose κ hκ c hc using h1
  have hcov : ∀ x ∈ A, ∃ B : Q, x ∈ B.1 := fun x hx => by
    obtain ⟨B, hB, hxB⟩ := hAQ hx
    exact ⟨⟨B, hB⟩, hxB⟩
  have : Nonempty Q := by
    obtain ⟨i, hi, -⟩ := (hA PUnit fun _ => PUnit.unit).nonempty
    obtain ⟨x, hx⟩ := hF i
    exact ⟨(hcov x (hi hx)).choose⟩
  choose! part hpart using hcov
  have : Finite Q := hQ
  let d : α → Option (Σ B : Q, κ B) := fun x =>
    if x ∈ A then some ⟨part x, c (part x) x⟩ else none
  refine hA _ d ((Set.finite_iUnion hc).subset ?_)
  rintro i ⟨hiA, b, hb⟩
  obtain ⟨x, hx⟩ := hF i
  have hval : ∀ v ∈ F i, d v = some ⟨part v, c (part v) v⟩ := fun v hv => by
    simp only [d, ite_eq_left (hiA hv)]
  have hsame : ∀ v ∈ F i, (⟨part v, c (part v) v⟩ : Σ B : Q, κ B) = ⟨part x, c (part x) x⟩ :=
    fun v hv => Option.some_injective _
      ((hval v hv).symm.trans ((hb v hv).trans ((hb x hx).symm.trans (hval x hx))))
  refine Set.mem_iUnion.mpr ⟨part x, fun v hv => ?_, c (part x) x, fun v hv => ?_⟩
  · have h2 := congrArg Sigma.fst (hsame v hv)
    change part v = part x at h2
    rw [← h2]
    exact hpart v (hiA hv)
  · have h2 := hsame v hv
    have h3 := congrArg Sigma.fst h2
    change part v = part x at h3
    rw [h3] at h2
    exact eq_of_heq (Sigma.mk.inj h2).2

/-- If for every finite coloring infinitely many members of `F` are monochromatic, the density ideal
of `F` is not nonatomic. For every sequence of finite partitions, each refined by the next one,
there are a decreasing sequence of parts `A n` and distinct members `F (i n) ⊆ A n`, and the union
of these members does not belong to the ideal. -/
theorem not_isNonatomicIdeal_densityIdeal {α : Type u} {F : ι → Finset α}
    (hF : ∀ i, (F i).Nonempty) (h : IsRamseyFor F Set.univ) :
    ¬ IsNonatomicIdeal (densityIdeal F) := by
  rintro ⟨P, hP, hPP, hZ⟩
  have h0 : ∃ A : {A // A ∈ P 0 ∧ IsRamseyFor F A}, True := by
    obtain ⟨B, hB, hB'⟩ := h.exists_mem hF (hP 0).1 (by rw [(hP 0).2.sUnion_eq_univ])
    exact ⟨⟨B, hB, hB'⟩, trivial⟩
  have hstep : ∀ n, ∀ A : {A // A ∈ P n ∧ IsRamseyFor F A},
      ∃ B : {B // B ∈ P (n + 1) ∧ IsRamseyFor F B}, B.1 ⊆ A.1 := by
    rintro n ⟨A, hA, hA'⟩
    obtain ⟨B, hB, hB'⟩ := hA'.exists_mem hF (Q := {B | B ∈ P (n + 1) ∧ B ⊆ A})
      ((hP (n + 1)).1.subset fun B hB => hB.1) (by
        intro x hx
        obtain ⟨B, hB, -⟩ := (hP (n + 1)).2.2 x
        obtain ⟨A', hA', hBA'⟩ := hPP n B hB.1
        have h1 : A' = A := ((hP n).2.2 x).unique ⟨hA', hBA' hB.2⟩ ⟨hA, hx⟩
        exact ⟨B, ⟨hB.1, h1 ▸ hBA'⟩, hB.2⟩)
    exact ⟨⟨B, hB.1, hB'⟩, hB.2⟩
  obtain ⟨A₀, -⟩ := h0
  choose next hnext using hstep
  let A : ∀ n, {A // A ∈ P n ∧ IsRamseyFor F A} := fun n => Nat.rec A₀ next n
  have hA : Antitone fun n => (A n).1 := antitone_nat_of_succ_le fun n => hnext n (A n)
  have hinf : ∀ n, {i | (F i : Set α) ⊆ (A n).1}.Infinite := fun n => by
    refine ((A n).2.2 PUnit fun _ => PUnit.unit).mono ?_
    intro i hi
    exact hi.1
  -- distinct members of `F` in the sets of the sequence
  obtain ⟨f, hf, hff⟩ := exists_seq_of_forall_finset_exists
    (fun p : ℕ × ι => (F p.2 : Set α) ⊆ (A p.1).1) (fun p q => p.1 < q.1 ∧ p.2 ≠ q.2) (by
      classical
      intro s _
      obtain ⟨i, hi, his⟩ := (hinf (s.sup Prod.fst + 1)).exists_notMem_finset (s.image Prod.snd)
      refine ⟨(s.sup Prod.fst + 1, i), hi, fun p hp => ⟨?_, fun hpi => ?_⟩⟩
      · exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp)
      · exact his (Finset.mem_image.mpr ⟨p, hp, hpi⟩))
  have hmono : StrictMono fun n => (f n).1 := fun a b hab => (hff a b hab).1
  have hinj : Function.Injective fun n => (f n).2 := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hlt
    exacts [absurd hab (hff a b hlt).2, heq, absurd hab.symm (hff b a hlt).2]
  have hmem := hZ (fun n => (A n).1) hA (fun n => (A n).2.1) (⋃ n, (F (f n).2 : Set α)) (by
    intro n
    refine ((Finset.range n).finite_toSet.biUnion fun k _ => (F (f k).2).finite_toSet).subset ?_
    rintro x ⟨hx, hxA⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_biUnion (x := k) (Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)) hk
    by_contra hkn
    exact hxA (hA ((not_lt.mp hkn).trans (hmono.id_le k)) (hf k hk)))
  have hev := (Metric.tendsto_nhds.mp (mem_densityIdeal.mp hmem)) 1 one_pos
  rw [eventually_cofinite] at hev
  refine Set.infinite_range_of_injective hinj (hev.subset ?_)
  rintro _ ⟨n, rfl⟩
  have hsub : (⋃ n, (F (f n).2 : Set α)) ∩ F (f n).2 = F (f n).2 :=
    Set.inter_eq_right.mpr (Set.subset_iUnion (fun n => (F (f n).2 : Set α)) n)
  have hpos : (0 : ℝ) < (F (f n).2).card := by exact_mod_cast (hF _).card_pos
  change ¬ dist _ _ < _
  rw [hsub, Set.ncard_coe_finset, div_self hpos.ne']
  simp

/-! ### Change of the ground set -/

/-- The criterion for the Nikodým property is invariant under bijections. -/
theorem HasSparseHeavySets.map {β κ : Type*} {F : ι → Finset α} (hF : HasSparseHeavySets F)
    (f : α ≃ β) (g : κ ≃ ι) : HasSparseHeavySets fun j => (F (g j)).map f.toEmbedding := by
  classical
  refine ⟨fun v => ?_, fun a ha => ?_⟩
  · refine ((hF.1 (f.symm v)).preimage (g.injective.injOn)).subset fun j hj => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hj
    simpa using hw
  · obtain ⟨K, c, hc, h⟩ := hF.2 a ha
    refine ⟨K.map f.toEmbedding, c, hc, fun x hx E hE => ?_⟩
    obtain ⟨W, hWE, hWd, hWc⟩ := h (fun v => x (f v)) (fun v => hx _) (E.map f.symm.toEmbedding) (by
      rw [Finset.disjoint_left] at hE ⊢
      intro v hv hvK
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact hE hw (Finset.mem_map.mpr ⟨_, hvK, by simp⟩))
    refine ⟨W.map f.toEmbedding, fun v hv => ?_, fun j => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (hWE hw)
      simpa using hu
    · rw [Finset.card_map, ← Finset.coe_inter, ← Finset.map_inter, Finset.coe_map,
        Set.ncard_image_of_injective _ f.toEmbedding.injective, Finset.coe_inter]
      exact hWd (g j)
    · rw [Finset.sum_map] at hWc ⊢
      simpa using hWc

/-- The Ramsey property of a family is invariant under bijections. -/
theorem IsRamseyFor.map {α β : Type u} {κ : Type*} {F : ι → Finset α}
    (hF : IsRamseyFor F Set.univ) (f : α ≃ β) (g : κ ≃ ι) :
    IsRamseyFor (fun j => (F (g j)).map f.toEmbedding) Set.univ := by
  intro C _ c
  refine ((hF C (c ∘ f)).preimage (f := g) fun i _ => ⟨g.symm i, by simp⟩).mono ?_
  rintro j ⟨-, b, hb⟩
  refine ⟨Set.subset_univ _, b, fun v hv => ?_⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
  exact hb w hw

end TopComb
