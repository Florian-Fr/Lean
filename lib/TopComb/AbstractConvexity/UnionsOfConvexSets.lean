module

public import Mathlib.Analysis.Convex.StoneSeparation
public import TopComb.AbstractConvexity.Euclidean
public import TopComb.VCDimension.PartitionShattering

/-!
# Theorems of Radon and Tverberg for unions of convex sets

For positive integers `s_1, …, s_r` consider the least number `f` such that every set `P` of at
least `f` points of `ℝ^d` can be divided into `r` parts `P_1, …, P_r` with the following property:
if each `A_i` is a union of `s_i` convex sets and contains `P_i`, then `A_1, …, A_r` have a common
point. For `s_1 = ⋯ = s_r = 1` this is the number in Tverberg's theorem. The question for the size
of `f` for `r = 2` is due to G. Kalai.

## Main results

* `TopComb.AbstractConvexity.unionPartitionNumber_two_le`: `f ≤ 50 d s t log (s t + 1)` for `r = 2`
  and the numbers `s, t`.
* `TopComb.AbstractConvexity.unionPartitionNumber_le`:
  `f ≤ 27 d r² log r ∏ s_i log (1 + ∏ s_i)` for `r ≥ 2`.
* `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_two`,
  `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition_of_radonNumber_le`: the same
  bounds, with other constants, for convexity spaces of Radon number at most `d` in which any two
  disjoint convex sets are separated by a halfspace.
* `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition`: the bound
  `3 D r² ∏ s_i log (r² ∏ s_i)`, where `D` is the Vapnik–Chervonenkis dimension of the halfspaces.

## The proof

Let `A_i` be the union of the convex sets `K_{i, j}`, `j < s_i`, and let the `A_i` have no common
point. For each of the `∏ s_i` sequences `J` with `J_i < s_i` the sets `K_{i, J_i}` have no common
point, and they can be enlarged to halfspaces `H_{J, i}` without a common point. The sets `B_i = ⋃_j
⋂_{J_i = j} H_{J, i}` contain the `A_i` and have no common point. The traces of the `B_i` on `P` are
determined by the traces of the `r ∏ s_i` halfspaces. So there are at most `φ ^ (r ∏ s_i)` sequences
of traces, where `φ` is the number of the traces of halfspaces on `P`, and for each of them at most
`(r - 1) ^ |P|` partitions of `P` satisfy `P_i ⊆ B_i` for all `i`. If all partitions are of this
kind, then `r ^ |P| ≤ φ ^ (r ∏ s_i) (r - 1) ^ |P|`.

## References

* N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions
  of convex sets*, arXiv:2506.17777.
* I. Bárány, G. Kalai, *Helly-type problems*, Bull. Amer. Math. Soc. 59 (2022), 471–502, Problem
  6.6.
-/

@[expose] public section

open Finset Module TopComb.VCDimension

namespace TopComb.AbstractConvexity

variable {X : Type*} {C : Convex.ClosureSpace X} {r d : ℕ}

/-! ### Unions of convex sets -/

variable (C) in
/-- The set `A` is a union of `s` convex sets, which may be empty and may coincide. -/
def IsUnionOfConvex (s : ℕ) (A : Set X) : Prop :=
  ∃ K : Fin s → Set X, (∀ j, K j ∈ C.sets) ∧ A = ⋃ j, K j

/-- The unions of one convex set are the convex sets. -/
theorem isUnionOfConvex_one_iff {A : Set X} : IsUnionOfConvex C 1 A ↔ A ∈ C.sets := by
  constructor
  · rintro ⟨K, hK, rfl⟩
    rw [show ⋃ j, K j = K default from iSup_unique K]
    exact hK _
  · exact fun h => ⟨fun _ => A, fun _ => h, by rw [Set.iUnion_const]⟩

variable (C) in
/-- The finite set `P` *has a partition for unions of convex sets* with the numbers `s_1, …, s_r`:
it can be divided into `r` parts, the parts with the values `c x = i`, such that unions `A i` of
`s i` convex sets that contain the parts always have a common point. -/
def HasUnionPartition (s : Fin r → ℕ) (P : Finset X) : Prop :=
  ∃ c : X → Fin r, ∀ A : Fin r → Set X, (∀ i, IsUnionOfConvex C (s i) (A i)) →
    (∀ i, {x | x ∈ P ∧ c x = i} ⊆ A i) → (⋂ i, A i).Nonempty

/-- For `s_1 = ⋯ = s_r = 1` a partition for unions of convex sets is a partition into parts whose
hulls have a common point, as in Tverberg's theorem. -/
theorem hasUnionPartition_one_iff {P : Finset X} : HasUnionPartition C (fun _ : Fin r => 1) P ↔
    ∃ c : X → Fin r, (⋂ i, C.hull {x | x ∈ P ∧ c x = i}).Nonempty := by
  simp only [HasUnionPartition, isUnionOfConvex_one_iff]
  refine exists_congr fun c => ⟨fun h => h _ (fun i => C.hull_mem _) fun i => C.subset_hull _,
    fun h A hA hP => h.mono (Set.iInter_mono fun i => C.hull_min (hP i) (hA i))⟩

/-- Larger sets also have a partition for unions of convex sets. -/
theorem HasUnionPartition.mono {s : Fin r → ℕ} {P Q : Finset X} (h : HasUnionPartition C s P)
    (hPQ : P ⊆ Q) : HasUnionPartition C s Q :=
  h.imp fun _ hc A hA hQ => hc A hA fun i _ hx => hQ i ⟨hPQ hx.1, hx.2⟩

variable (C) in
/-- The least number `n` such that every set of at least `n` points has a partition for unions of
convex sets with the numbers `s_1, …, s_r`. The value is `0` if there is no such number. -/
noncomputable def unionPartitionNumber (s : Fin r → ℕ) : ℕ :=
  sInf {n | ∀ P : Finset X, n ≤ #P → HasUnionPartition C s P}

/-- In the definition of the least number it is sufficient to consider sets of exactly `n` points.
-/
theorem forall_le_card_hasUnionPartition_iff {s : Fin r → ℕ} {n : ℕ} :
    (∀ P : Finset X, n ≤ #P → HasUnionPartition C s P) ↔
      ∀ P : Finset X, #P = n → HasUnionPartition C s P := by
  refine ⟨fun h P hP => h P hP.ge, fun h P hP => ?_⟩
  obtain ⟨Q, hQP, hQ⟩ := exists_subset_card_eq hP
  exact (h Q hQ).mono hQP

/-! ### Separation -/

variable (C) in
/-- Any two disjoint convex sets are separated by a halfspace: one of the sets lies in the halfspace
and the other one in the complement. This is the separation axiom `S₄` for convexity spaces. -/
def SeparatesConvexSets : Prop :=
  ∀ ⦃A B : Set X⦄, A ∈ C.sets → B ∈ C.sets → Disjoint A B →
    ∃ γ ∈ halfspaces C, A ⊆ γ ∧ B ⊆ γᶜ

/-- The convexity of a real vector space separates disjoint convex sets. This is a theorem of
S. Kakutani and M. H. Stone. -/
theorem separatesConvexSets_ofModule (E : Type*) [AddCommGroup E] [Module ℝ E] :
    SeparatesConvexSets (Convex.ConvexStructure.ofModule E).toClosureSpace := by
  intro A B hA hB hAB
  obtain ⟨γ, h1, h2, h3, h4⟩ := exists_convex_convex_compl_subset (𝕜 := ℝ) hA hB hAB
  exact ⟨γ, ⟨h1, h2⟩, h3, h4⟩

/-- Finitely many convex sets without a common point are contained in halfspaces without a common
point. -/
theorem SeparatesConvexSets.exists_halfspaces (hC : SeparatesConvexSets C) {K : Fin r → Set X}
    (hK : ∀ i, K i ∈ C.sets) (h0 : ⋂ i, K i = ∅) :
    ∃ H : Fin r → Set X, (∀ i, H i ∈ halfspaces C) ∧ (∀ i, K i ⊆ H i) ∧ ⋂ i, H i = ∅ := by
  classical
  -- the sets with index in `T` are replaced by halfspaces
  have key : ∀ T : Finset (Fin r), ∃ H : Fin r → Set X, (∀ i ∈ T, H i ∈ halfspaces C) ∧
      (∀ i, H i ∈ C.sets) ∧ (∀ i, K i ⊆ H i) ∧ ⋂ i, H i = ∅ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨K, by simp, hK, fun _ => Set.Subset.rfl, h0⟩
    | insert i T hi ih =>
      obtain ⟨H, hT, hH, hKH, hH0⟩ := ih
      obtain ⟨γ, hγ, h1, h2⟩ := hC (hH i) (C.iInter_mem fun j : {j // j ≠ i} => hH j)
        (Set.disjoint_left.2 fun x hx hx' => by
          refine Set.eq_empty_iff_forall_notMem.1 hH0 x (Set.mem_iInter.2 fun j => ?_)
          by_cases hj : j = i
          exacts [hj ▸ hx, Set.mem_iInter.1 hx' ⟨j, hj⟩])
      refine ⟨Function.update H i γ, fun j hj => ?_, fun j => ?_, fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact hγ
        · rw [Function.update_of_ne hji]
          exact hT j ((mem_insert.1 hj).resolve_left hji)
      · by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact hγ.1
        · rw [Function.update_of_ne hji]
          exact hH j
      · by_cases hji : j = i
        · rw [hji, Function.update_self]
          exact (hKH i).trans h1
        · rw [Function.update_of_ne hji]
          exact hKH j
      · refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
        rw [Set.mem_iInter] at hx
        have h3 := hx i
        rw [Function.update_self] at h3
        refine h2 (Set.mem_iInter.2 fun j => ?_) h3
        have h4 := hx j
        rwa [Function.update_of_ne j.2] at h4
  obtain ⟨H, h1, -, h2, h3⟩ := key univ
  exact ⟨H, fun i => h1 i (mem_univ i), h2, h3⟩

/-- **Separation of unions of convex sets.** Let `A i` be unions of `s i` convex sets without a
common point. For the sequences `J` with `J i < s i` there are halfspaces `H J i` such that the sets
`⋃_j ⋂_{J i = j} H J i` contain the sets `A i` and have no common point. These are unions of `s i`
intersections of `∏_{k ≠ i} s k` halfspaces. This is Lemma 4.1 of N. Alon, S. Smorodinsky, *Extended
VC-dimension, and Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777, and
Lemma 3.1 for `r = 2`. -/
theorem SeparatesConvexSets.exists_unions_of_polytopes (hC : SeparatesConvexSets C)
    {s : Fin r → ℕ} {A : Fin r → Set X} (hA : ∀ i, IsUnionOfConvex C (s i) (A i))
    (h0 : ⋂ i, A i = ∅) :
    ∃ H : (∀ i, Fin (s i)) → Fin r → Set X, (∀ J i, H J i ∈ halfspaces C) ∧
      (∀ i, A i ⊆ ⋃ j, ⋂ (J) (_ : J i = j), H J i) ∧
      ⋂ i, ⋃ j, ⋂ (J : ∀ i, Fin (s i)) (_ : J i = j), H J i = ∅ := by
  choose K hK hAK using hA
  have h1 : ∀ J : ∀ i, Fin (s i), ⋂ i, K i (J i) = ∅ := fun J =>
    Set.eq_empty_iff_forall_notMem.2 fun x hx =>
      Set.eq_empty_iff_forall_notMem.1 h0 x (Set.mem_iInter.2 fun i => by
        rw [hAK]
        exact Set.mem_iUnion.2 ⟨J i, Set.mem_iInter.1 hx i⟩)
  choose H hH hKH hH0 using fun J => hC.exists_halfspaces (fun i => hK i (J i)) (h1 J)
  refine ⟨H, hH, fun i x hx => ?_, Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_⟩
  · rw [hAK] at hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iInter₂.2 fun J hJ => hKH J i ?_⟩
    rwa [hJ]
  · choose J hJ using fun i => Set.mem_iUnion.1 (Set.mem_iInter.1 hx i)
    exact Set.eq_empty_iff_forall_notMem.1 (hH0 J) x
      (Set.mem_iInter.2 fun i => Set.mem_iInter₂.1 (hJ i) J rfl)

/-! ### The partitions -/

/-- **Partitions for unions of convex sets.** Let disjoint convex sets of a convexity space be
separated by halfspaces, let the halfspaces have Vapnik–Chervonenkis dimension at most `D`, let `r ≥
2` and `s_1, …, s_r ≥ 1`, and let `M = r² ∏ s_i`. Every set of more than `3 D M log M` points can be
divided into `r` parts such that unions `A i` of `s i` convex sets that contain the parts always
have a common point. -/
theorem SeparatesConvexSets.hasUnionPartition (hC : SeparatesConvexSets C) {D : ℕ}
    (hD : VCDimLE (halfspaces C) D) (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) {P : Finset X}
    (hP : 3 * D * (r ^ 2 * ∏ i, (s i : ℝ)) * Real.log (r ^ 2 * ∏ i, (s i : ℝ)) < #P) :
    HasUnionPartition C s P := by
  classical
  by_contra hno
  simp only [HasUnionPartition, not_exists, not_forall, Set.not_nonempty_iff_eq_empty] at hno
  let z : P → X := (↑)
  let 𝒯 : Finset (Finset P) := indexTraces (halfspaces C) z
  -- the sequences of the traces of the unions of polytopes
  let g : ((∀ i, Fin (s i)) × Fin r → Finset P) → Fin r → Finset P := fun φ i =>
    {b | ∃ j, ∀ J : ∀ i, Fin (s i), J i = j → b ∈ φ (J, i)}
  let 𝓔 : Finset (Fin r → Finset P) :=
    {e ∈ (Fintype.piFinset fun _ => 𝒯).image g | ∀ b, ∃ i, b ∉ e i}
  have h1 : r ^ #P ≤ #𝓔 * (r - 1) ^ #P := by
    have h2 := pow_card_le_card_mul_pow 𝓔 (fun e he => (mem_filter.1 he).2) fun c => by
      obtain ⟨A, hA, hcA, hA0⟩ := hno fun x => if h : x ∈ P then c ⟨x, h⟩ else ⟨0, by omega⟩
      obtain ⟨H, hH, hAH, hH0⟩ := hC.exists_unions_of_polytopes hA hA0
      have h3 : ∀ i (b : P), b ∈ g (fun q => {b | (b : X) ∈ H q.1 q.2}) i ↔
          (b : X) ∈ ⋃ j, ⋂ (J : ∀ i, Fin (s i)) (_ : J i = j), H J i := fun i b => by
        simp [g]
      refine ⟨g fun q => {b | (b : X) ∈ H q.1 q.2}, mem_filter.2 ⟨mem_image_of_mem _
        (Fintype.mem_piFinset.2 fun q => mem_indexTraces.2 ⟨_, hH q.1 q.2, fun b => by simp [z]⟩),
        fun b => ?_⟩, fun b => ?_⟩
      · by_contra! hb
        exact Set.eq_empty_iff_forall_notMem.1 hH0 b
          (Set.mem_iInter.2 fun i => (h3 i b).1 (hb i))
      · exact (h3 _ b).2 (hAH _ (hcA _ ⟨b.2, by simp⟩))
    rwa [Fintype.card_coe] at h2
  have h2 : #𝓔 ≤ (∑ j ∈ range (D + 1), (#P).choose j) ^ ((∏ i, s i) * r) := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_prod, Fintype.card_pi]
    simp only [Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have h3 := card_indexTraces_le hD z
    rwa [Fintype.card_coe] at h3
  have h3 : 2 ≤ (∏ i, s i) * r :=
    hr.trans (Nat.le_mul_of_pos_left _ (prod_pos fun i _ => hs i))
  have h4 := le_mul_log_of_pow_le_mul_pow hr h3 (h1.trans (Nat.mul_le_mul_right _ h2))
  have h5 : (r : ℝ) * (((∏ i, s i) * r : ℕ) : ℝ) = r ^ 2 * ∏ i, (s i : ℝ) := by
    push_cast
    ring
  rw [h5] at h4
  exact absurd h4 (not_le.2 hP)

/-- For `x ≥ 1` the logarithm of `4 x` is at most `2 log (x + 1)`. -/
theorem log_four_mul_le {x : ℝ} (hx : 1 ≤ x) : Real.log (4 * x) ≤ 2 * Real.log (x + 1) := by
  have h1 : 2 * Real.log (x + 1) = Real.log ((x + 1) ^ 2) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [h1]
  exact Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (x - 1)])

/-- A bound for the logarithm in `TopComb.AbstractConvexity.SeparatesConvexSets.hasUnionPartition`.
-/
theorem three_mul_log_sq_mul_le (hr : 2 ≤ r) {x : ℝ} (hx : 1 ≤ x) :
    3 * Real.log (r ^ 2 * x) ≤ 13 * (Real.log r * Real.log (1 + x)) := by
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log 2 ≤ Real.log r := Real.log_le_log two_pos hr2
  have h3 : Real.log 2 ≤ Real.log (1 + x) := Real.log_le_log two_pos (by linarith)
  have h4 : Real.log x ≤ Real.log (1 + x) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  push_cast
  nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log r) (by linarith : 0 ≤ Real.log (1 + x) - 0.693),
    mul_nonneg (by linarith : 0 ≤ Real.log (1 + x)) (by linarith : 0 ≤ Real.log r - 0.693)]

/-- **Partitions into two parts for unions of convex sets**, in terms of the dimension `D` of the
halfspaces: more than `24 D s t log (s t + 1)` points are sufficient. -/
theorem SeparatesConvexSets.hasUnionPartition_two_of_vcDimLE (hC : SeparatesConvexSets C) {D : ℕ}
    (hD : VCDimLE (halfspaces C) D) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {P : Finset X}
    (hP : 24 * D * (s * t : ℝ) * Real.log (s * t + 1) < #P) : HasUnionPartition C ![s, t] P := by
  have h1 : (1 : ℝ) ≤ s * t := by exact_mod_cast Nat.mul_le_mul hs ht
  refine hC.hasUnionPartition hD le_rfl (fun i => by fin_cases i <;> assumption)
    (lt_of_le_of_lt ?_ hP)
  have h2 : ∏ i, ((![s, t] i : ℕ) : ℝ) = s * t := by simp [Fin.prod_univ_two]
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left (log_four_mul_le h1)
    (by positivity : (0 : ℝ) ≤ 12 * D * (s * t))
  have h4 : ((2 : ℕ) : ℝ) ^ 2 * (s * t) = 4 * (s * t) := by norm_num
  rw [h4]
  linarith

/-- **Partitions into `r` parts for unions of convex sets**, in terms of the dimension `D` of the
halfspaces: more than `13 D r² log r ∏ s_i log (1 + ∏ s_i)` points are sufficient. -/
theorem SeparatesConvexSets.hasUnionPartition_of_vcDimLE (hC : SeparatesConvexSets C) {D : ℕ}
    (hD : VCDimLE (halfspaces C) D) (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) {P : Finset X}
    (hP : 13 * D * r ^ 2 * Real.log r * (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) < #P) :
    HasUnionPartition C s P := by
  have h1 : (1 : ℝ) ≤ ∏ i, (s i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (prod_pos fun i _ => hs i).ne'
  refine hC.hasUnionPartition hD hr hs (lt_of_le_of_lt ?_ hP)
  have h2 := mul_le_mul_of_nonneg_left (three_mul_log_sq_mul_le hr h1)
    (by positivity : (0 : ℝ) ≤ D * (r ^ 2 * ∏ i, (s i : ℝ)))
  linarith

/-- **Radon partitions for unions of convex sets in separable spaces.** Let a convexity space have
Radon number at most `d` and let disjoint convex sets be separated by halfspaces. For `s, t ≥ 1`
every set of at least `24 d s t log (s t + 1)` points can be divided into two parts such that every
union of `s` convex sets that contains the first part meets every union of `t` convex sets that
contains the second part. This is Theorem 1.9 of N. Alon, S. Smorodinsky, *Extended VC-dimension,
and Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777, with an explicit
constant. -/
theorem SeparatesConvexSets.hasUnionPartition_two (hC : SeparatesConvexSets C)
    (hd : C.radonNumber 2 ≤ d) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {P : Finset X}
    (hP : 24 * d * (s * t : ℝ) * Real.log (s * t + 1) ≤ #P) : HasUnionPartition C ![s, t] P := by
  have hd1 : 1 ≤ d := by exact_mod_cast (C.one_le_radonNumber (k := 2) one_le_two).trans hd
  refine hC.hasUnionPartition_two_of_vcDimLE (vcDimLE_halfspaces hd) hs ht (lt_of_lt_of_le ?_ hP)
  have h1 : (1 : ℝ) ≤ s * t := by exact_mod_cast Nat.mul_le_mul hs ht
  have h2 : 0 < (s * t : ℝ) * Real.log (s * t + 1) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  rw [Nat.cast_sub hd1, Nat.cast_one]
  linarith

/-- **Tverberg partitions for unions of convex sets in separable spaces.** Let a convexity space
have Radon number at most `d` and let disjoint convex sets be separated by halfspaces. For `r ≥ 2`
and `s_1, …, s_r ≥ 1` every set of at least `13 d r² log r ∏ s_i log (1 + ∏ s_i)` points can be
divided into `r` parts such that unions `A i` of `s i` convex sets that contain the parts always
have a common point. This is Theorem 1.10 of N. Alon, S. Smorodinsky, *Extended VC-dimension, and
Radon and Tverberg type theorems for unions of convex sets*, arXiv:2506.17777, with an explicit
constant. -/
theorem SeparatesConvexSets.hasUnionPartition_of_radonNumber_le (hC : SeparatesConvexSets C)
    (hd : C.radonNumber 2 ≤ d) (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) {P : Finset X}
    (hP : 13 * d * r ^ 2 * Real.log r * (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) ≤ #P) :
    HasUnionPartition C s P := by
  have hd1 : 1 ≤ d := by exact_mod_cast (C.one_le_radonNumber (k := 2) one_le_two).trans hd
  refine hC.hasUnionPartition_of_vcDimLE (vcDimLE_halfspaces hd) hr hs (lt_of_lt_of_le ?_ hP)
  have h1 : (1 : ℝ) ≤ ∏ i, (s i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (prod_pos fun i _ => hs i).ne'
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 0 < (r : ℝ) ^ 2 * Real.log r * (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) :=
    mul_pos (mul_pos (mul_pos (by positivity) (Real.log_pos (by linarith))) (by linarith))
      (Real.log_pos (by linarith))
  rw [Nat.cast_sub hd1, Nat.cast_one]
  linarith

/-! ### Euclidean spaces -/

section Euclidean

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- The halfspaces of a real vector space of dimension `d`, that is, the convex sets with a convex
complement, have Vapnik–Chervonenkis dimension at most `d + 1`. -/
theorem vcDimLE_halfspaces_ofModule :
    VCDimLE (halfspaces (Convex.ConvexStructure.ofModule E).toClosureSpace) (finrank ℝ E + 1) :=
  vcDimLE_halfspaces (radonNumber_two_ofModule E).le

/-- **Radon's theorem for unions of convex sets.** For `s, t ≥ 1` and `d ≥ 1` every set `P` of more
than `48 d s t log (s t + 1)` points of a real vector space of dimension `d` can be divided into two
parts such that every union of `s` convex sets that contains the first part meets every union of `t`
convex sets that contains the second part. -/
theorem hasUnionPartition_two_ofModule (hd : 1 ≤ finrank ℝ E) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    {P : Finset E} (hP : 48 * finrank ℝ E * (s * t : ℝ) * Real.log (s * t + 1) < #P) :
    HasUnionPartition (Convex.ConvexStructure.ofModule E).toClosureSpace ![s, t] P := by
  refine (separatesConvexSets_ofModule E).hasUnionPartition_two_of_vcDimLE
    vcDimLE_halfspaces_ofModule hs ht (lt_of_le_of_lt ?_ hP)
  have h1 : (1 : ℝ) ≤ s * t := by exact_mod_cast Nat.mul_le_mul hs ht
  have h2 : 0 ≤ (s * t : ℝ) * Real.log (s * t + 1) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
  have h3 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  push_cast
  nlinarith

/-- **Tverberg's theorem for unions of convex sets.** For `r ≥ 2`, `s_1, …, s_r ≥ 1` and `d ≥ 1`
every set `P` of more than `26 d r² log r ∏ s_i log (1 + ∏ s_i)` points of a real vector space of
dimension `d` can be divided into `r` parts such that unions `A i` of `s i` convex sets that contain
the parts always have a common point. -/
theorem hasUnionPartition_ofModule (hd : 1 ≤ finrank ℝ E) (hr : 2 ≤ r) {s : Fin r → ℕ}
    (hs : ∀ i, 1 ≤ s i) {P : Finset E} (hP : 26 * finrank ℝ E * r ^ 2 * Real.log r *
      (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) < #P) :
    HasUnionPartition (Convex.ConvexStructure.ofModule E).toClosureSpace s P := by
  refine (separatesConvexSets_ofModule E).hasUnionPartition_of_vcDimLE
    vcDimLE_halfspaces_ofModule hr hs (lt_of_le_of_lt ?_ hP)
  have h1 : (1 : ℝ) ≤ ∏ i, (s i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (prod_pos fun i _ => hs i).ne'
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 0 ≤ (r : ℝ) ^ 2 * Real.log r * (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      (by linarith)) (Real.log_nonneg (by linarith))
  have h3 : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  push_cast
  nlinarith

/-- **Radon's theorem for unions of convex sets, the least number.** For `d, s, t ≥ 1` the least
number `f(d, s, t)` such that every set of `f(d, s, t)` points of `ℝ^d` can be divided into two
parts `P` and `Q`, so that every union of `s` convex sets that contains `P` meets every union of `t`
convex sets that contains `Q`, is at most `50 d s t log (s t + 1)`. This is Theorem 1.5 of N. Alon,
S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions of convex
sets*, arXiv:2506.17777, with an explicit constant. -/
theorem unionPartitionNumber_two_le (hd : 1 ≤ d) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    (unionPartitionNumber (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace
      ![s, t] : ℝ) ≤
      50 * d * s * t * Real.log (s * t + 1) := by
  have h1 : (1 : ℝ) ≤ s * t := by exact_mod_cast Nat.mul_le_mul hs ht
  have h2 : (0.69 : ℝ) < Real.log (s * t + 1) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ s * t + 1)]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x : ℝ := d * (s * t) * Real.log (s * t + 1) with hx
  have h3 : (0.69 : ℝ) ≤ x := by
    have h4 : (1 : ℝ) ≤ d * (s * t) := by nlinarith
    nlinarith
  have h4 : unionPartitionNumber (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace
      ![s, t] ≤ ⌊48 * x⌋₊ + 1 := Nat.sInf_le fun P hP => by
    refine hasUnionPartition_two_ofModule (by rwa [finrank_fin_fun]) hs ht
      (lt_of_lt_of_le ?_ (Nat.cast_le.2 hP))
    rw [finrank_fin_fun]
    refine lt_of_le_of_lt (le_of_eq ?_) (by exact_mod_cast Nat.lt_floor_add_one (48 * x))
    rw [hx]
    ring
  refine (Nat.cast_le.2 h4).trans ?_
  push_cast
  have h5 := Nat.floor_le (by linarith : 0 ≤ 48 * x)
  have h6 : 50 * d * s * t * Real.log (s * t + 1) = 50 * x := by
    rw [hx]
    ring
  rw [h6]
  linarith

/-- **Tverberg's theorem for unions of convex sets, the least number.** For `d ≥ 1`, `r ≥ 2` and
`s_1, …, s_r ≥ 1` the least number `f_r(d, s_1, …, s_r)` such that every set of that many points of
`ℝ^d` can be divided into `r` parts, so that unions of `s_i` convex sets that contain the parts
always have a common point, is at most `27 d r² log r ∏ s_i log (1 + ∏ s_i)`. This is Theorem 1.6 of
N. Alon, S. Smorodinsky, *Extended VC-dimension, and Radon and Tverberg type theorems for unions of
convex sets*, arXiv:2506.17777, with an explicit constant. -/
theorem unionPartitionNumber_le (hd : 1 ≤ d) (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i) :
    (unionPartitionNumber (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace s : ℝ) ≤
      27 * d * r ^ 2 * Real.log r * (∏ i, (s i : ℝ)) * Real.log (1 + ∏ i, (s i : ℝ)) := by
  have h1 : (1 : ℝ) ≤ ∏ i, (s i : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (prod_pos fun i _ => hs i).ne'
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (0.69 : ℝ) < Real.log (1 + ∏ i, (s i : ℝ)) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos
      (by linarith : (2 : ℝ) ≤ 1 + ∏ i, (s i : ℝ))]
  have h2' : (0.69 : ℝ) < Real.log r := by
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos hr2]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set π : ℝ := ∏ i, (s i : ℝ)
  set x : ℝ := d * π * (r ^ 2 * (Real.log r * Real.log (1 + π))) with hx
  have h3 : (1 : ℝ) ≤ x := by
    have h4 : (1 : ℝ) ≤ d * π := by nlinarith
    have h5 : (0.47 : ℝ) ≤ Real.log r * Real.log (1 + π) := by nlinarith
    have h6 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
    have h7 : (1 : ℝ) ≤ r ^ 2 * (Real.log r * Real.log (1 + π)) := by nlinarith
    nlinarith
  have h4 : unionPartitionNumber (Convex.ConvexStructure.ofModule (Fin d → ℝ)).toClosureSpace s ≤
      ⌊26 * x⌋₊ + 1 := Nat.sInf_le fun P hP => by
    refine hasUnionPartition_ofModule (by rwa [finrank_fin_fun]) hr hs
      (lt_of_lt_of_le ?_ (Nat.cast_le.2 hP))
    rw [finrank_fin_fun]
    refine lt_of_le_of_lt (le_of_eq ?_) (by exact_mod_cast Nat.lt_floor_add_one (26 * x))
    rw [hx]
    ring
  refine (Nat.cast_le.2 h4).trans ?_
  push_cast
  have h5 := Nat.floor_le (by linarith : 0 ≤ 26 * x)
  have h6 : 27 * d * r ^ 2 * Real.log r * π * Real.log (1 + π) = 27 * x := by
    rw [hx]
    ring
  rw [h6]
  linarith

end Euclidean

end TopComb.AbstractConvexity
