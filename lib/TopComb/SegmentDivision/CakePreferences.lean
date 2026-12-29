module

public import TopComb.SegmentDivision.EnvyFree
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Envy-free divisions of a cake, with preferences on the pieces

F. Meunier and S. Zerbib, *Envy-free cake division without assuming the players prefer nonempty
pieces*, arXiv:1804.00449. A *division* of the cake `[0, 1]` is a partition into finitely many
intervals of positive length (`TopComb.SegmentDivision.CakeDivision`). A *preference function*
assigns to every division `D` a set of pieces with which the player is happy; a piece is a member of
`D` or the empty set. The assumptions on a preference function are collected in
`TopComb.SegmentDivision.IsCakePreference`:

* *closed preferences*: if the divisions `Dₖ`, all with the same number of pieces, converge to `D`,
  the pieces `Pₖ` converge to the piece `P`, and the player is happy with `Pₖ` in `Dₖ` for all `k`,
  then the player is happy with `P` in `D`. The distance of two pieces is the length of their
  symmetric difference (`pieceDist`), and the distance of two divisions is the Hausdorff distance,
  where the empty piece is added to both divisions (`divisionDist`);
* *full division*: the player is not happy with the empty piece if `D` has `n` pieces.

`TopComb.SegmentDivision.exists_isEnvyFree_of_prime_or_eq_four`: if `n` is a prime number or
`n = 4`, then for `n` players with such preference functions there is an envy-free division.
The more general `exists_isEnvyFree_of_isPrimePow` is the statement for prime powers, which is due
to S. Avvakumov and R. Karasev (arXiv:1907.11183); it is derived from their theorem on divisions
given by points of the simplex (`hasEnvyFreeDivision_of_isPrimePow`). A point `x` of the simplex
gives the division into the intervals of lengths `xᵢ > 0` (`cakeDivision`), and the preferences for
part `i` are the points `x` such that the player is happy with the interval `pieceAt x i`.

`isCakePreference_longest` shows that the preference for the longest pieces satisfies the
assumptions.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

namespace TopComb.SegmentDivision

/-! ### The model -/

/-- A *division* of the cake `[0, 1]`: a partition into finitely many intervals of positive
length. -/
structure CakeDivision where
  /-- The set of the pieces. -/
  pieces : Set (Set ℝ)
  finite : pieces.Finite
  ordConnected : ∀ I ∈ pieces, I.OrdConnected
  volume_pos : ∀ I ∈ pieces, 0 < volume I
  pairwiseDisjoint : pieces.PairwiseDisjoint id
  sUnion_eq : ⋃₀ pieces = Icc 0 1

/-- The symmetric difference metric: the length of `P ∆ Q`. -/
def pieceDist (P Q : Set ℝ) : ℝ≥0∞ := volume (P ∆ Q)

/-- The distance of two divisions: the Hausdorff distance of the sets of pieces for the symmetric
difference metric, where the empty piece is added to both sets. -/
def divisionDist (D E : CakeDivision) : ℝ≥0∞ :=
  max (⨆ P ∈ insert ∅ D.pieces, ⨅ Q ∈ insert ∅ E.pieces, pieceDist P Q)
    (⨆ Q ∈ insert ∅ E.pieces, ⨅ P ∈ insert ∅ D.pieces, pieceDist P Q)

/-- The assumptions on the preference function `p` of one of `n` players: `p D` is the set of the
pieces of the division `D`, possibly with the empty piece `∅`, with which the player is happy. The
player is happy with at least one piece, the preferences are closed, and in a division into `n`
pieces the player is not happy with the empty piece. -/
structure IsCakePreference (n : ℕ) (p : CakeDivision → Set (Set ℝ)) : Prop where
  subset : ∀ D, p D ⊆ insert ∅ D.pieces
  nonempty : ∀ D, (p D).Nonempty
  closed : ∀ (D : ℕ → CakeDivision) (E : CakeDivision) (P : ℕ → Set ℝ) (Q : Set ℝ) (c : ℕ),
    (∀ k, (D k).pieces.ncard = c) → Tendsto (fun k => divisionDist (D k) E) atTop (𝓝 0) →
    (∀ k, P k ∈ p (D k)) → Q ∈ insert ∅ E.pieces →
    Tendsto (fun k => pieceDist (P k) Q) atTop (𝓝 0) → Q ∈ p E
  full : ∀ D, D.pieces.ncard = n → ∅ ∉ p D

/-- The division `D` is *envy-free* for the preference functions `p₁, …, pₙ`: there is an assignment
`a` of pieces, possibly empty, to the players such that (i) everybody is happy with the assigned
piece, (ii) every piece of `D` is assigned, and (iii) no piece of `D` is assigned to two players. -/
def IsEnvyFree {n : ℕ} (p : Fin n → CakeDivision → Set (Set ℝ)) (D : CakeDivision) : Prop :=
  ∃ a : Fin n → Set ℝ, (∀ i, a i ∈ insert ∅ D.pieces) ∧ (∀ i, a i ∈ p i D) ∧
    D.pieces ⊆ range a ∧ ∀ i j, a i = a j → i = j ∨ a i = ∅

/-! ### The division given by a point of the simplex -/

variable {n : ℕ}

/-- The left end of the part `i` of the division `x`. -/
def leftEnd (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j with j < i, x j

/-- The right end of the part `i` of the division `x`. -/
def rightEnd (x : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j with j ≤ i, x j

/-- The part `i` of the division `x`, an interval of length `xᵢ`. The intervals contain their right
ends, and `0` belongs to the first interval of positive length. The part is empty if `xᵢ = 0`. -/
def pieceAt (x : Fin n → ℝ) (i : Fin n) : Set ℝ :=
  {t | (leftEnd x i < t ∨ t = 0 ∧ leftEnd x i = 0 ∧ 0 < rightEnd x i) ∧ t ≤ rightEnd x i}

theorem rightEnd_eq (x : Fin n → ℝ) (i : Fin n) : rightEnd x i = leftEnd x i + x i := by
  have h : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp [le_iff_eq_or_lt]
  rw [rightEnd, leftEnd, h, Finset.sum_insert (by simp), add_comm]

theorem continuous_leftEnd (i : Fin n) : Continuous fun x : Fin n → ℝ => leftEnd x i :=
  continuous_finsetSum _ fun j _ => continuous_apply j

theorem continuous_rightEnd (i : Fin n) : Continuous fun x : Fin n → ℝ => rightEnd x i :=
  continuous_finsetSum _ fun j _ => continuous_apply j

section Simplex

variable {x : Fin n → ℝ} (hx : x ∈ simplex (Fin n))

include hx

theorem leftEnd_nonneg (i : Fin n) : 0 ≤ leftEnd x i := Finset.sum_nonneg fun j _ => hx.1 j

theorem rightEnd_le_one (i : Fin n) : rightEnd x i ≤ 1 :=
  hx.2 ▸ Finset.sum_le_univ_sum_of_nonneg hx.1

theorem rightEnd_le_leftEnd {i j : Fin n} (h : i < j) : rightEnd x i ≤ leftEnd x j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.trans_lt h) fun k _ _ => hx.1 k

theorem pieceAt_eq_empty_iff (i : Fin n) : pieceAt x i = ∅ ↔ x i = 0 := by
  have h := rightEnd_eq x i
  constructor
  · intro he
    by_contra hne
    have hpos := lt_of_le_of_ne (hx.1 i) (Ne.symm hne)
    have : rightEnd x i ∈ pieceAt x i := ⟨Or.inl (by linarith), le_rfl⟩
    rw [he] at this
    exact this
  · intro h0
    ext t
    simp only [pieceAt, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨h1 | ⟨-, h1, h2⟩, h3⟩ <;> linarith

theorem pieceAt_subset (i : Fin n) : pieceAt x i ⊆ Icc 0 1 := by
  rintro t ⟨h | ⟨rfl, -, -⟩, ht⟩
  · exact ⟨(leftEnd_nonneg hx i).trans h.le, ht.trans (rightEnd_le_one hx i)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem disjoint_pieceAt {i j : Fin n} (hij : i < j) : Disjoint (pieceAt x i) (pieceAt x j) := by
  rw [Set.disjoint_left]
  have h1 := rightEnd_le_leftEnd hx hij
  rintro t ⟨h2, h3⟩ ⟨h4 | ⟨h4, h5, h6⟩, h7⟩
  · linarith
  · rcases h2 with h2 | ⟨-, -, h2⟩
    · linarith [leftEnd_nonneg hx i]
    · linarith

theorem eq_or_eq_empty_of_pieceAt_eq {i j : Fin n} (h : pieceAt x i = pieceAt x j) :
    i = j ∨ pieceAt x i = ∅ := by
  rcases lt_trichotomy i j with hij | hij | hij
  · have h1 := disjoint_pieceAt hx hij
    rw [← h] at h1
    exact Or.inr (disjoint_self.1 h1)
  · exact Or.inl hij
  · have h1 := disjoint_pieceAt hx hij
    rw [h] at h1
    exact Or.inr (h.trans (disjoint_self.1 h1))

omit hx in
theorem ordConnected_pieceAt (i : Fin n) : (pieceAt x i).OrdConnected := by
  refine ⟨fun s hs t ht u hu => ⟨?_, hu.2.trans ht.2⟩⟩
  rcases hs.1 with h | ⟨h1, h2, h3⟩
  · exact Or.inl (h.trans_le hu.1)
  · rcases hu.1.eq_or_lt with h | h
    · exact Or.inr ⟨h ▸ h1, h2, h3⟩
    · exact Or.inl (by linarith)

omit hx in
theorem Ioc_subset_pieceAt (i : Fin n) : Ioc (leftEnd x i) (rightEnd x i) ⊆ pieceAt x i :=
  fun _ ht => ⟨Or.inl ht.1, ht.2⟩

theorem iUnion_pieceAt : ⋃ i, pieceAt x i = Icc 0 1 := by
  refine (iUnion_subset fun i => pieceAt_subset hx i).antisymm fun t ht => ?_
  rw [mem_iUnion]
  rcases ht.1.eq_or_lt with rfl | hpos
  · -- the first interval of positive length contains `0`
    have hne : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have h2 := hx.2
      rw [Finset.sum_eq_zero fun i hi => not_not.1 (h hi)] at h2
      exact zero_ne_one h2
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hne
    have hi0 : x i ≠ 0 := (Finset.mem_filter.1 hi).2
    have hl : leftEnd x i = 0 := Finset.sum_eq_zero fun j hj => by
      by_contra h
      exact ((Finset.mem_filter.1 hj).2).not_ge
        (hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩))
    have hr : 0 < rightEnd x i := by
      rw [rightEnd_eq, hl, zero_add]
      exact lt_of_le_of_ne (hx.1 i) hi0.symm
    exact ⟨i, Or.inr ⟨rfl, hl, hr⟩, hr.le⟩
  · have hne : (Finset.univ.filter fun i => t ≤ rightEnd x i).Nonempty := by
      have h0 : (Finset.univ : Finset (Fin n)).Nonempty := by
        by_contra h
        have h2 := hx.2
        rw [Finset.not_nonempty_iff_eq_empty.1 h] at h2
        simp at h2
      obtain ⟨m, -, hm⟩ := Finset.exists_max_image _ id h0
      refine ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, ?_⟩⟩
      have h1 : rightEnd x m = 1 := by
        rw [rightEnd, Finset.filter_true_of_mem (p := (· ≤ m)) fun j hj => hm j hj]
        exact hx.2
      rw [h1]
      exact ht.2
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ id hne
    refine ⟨i, Or.inl ?_, (Finset.mem_filter.1 hi).2⟩
    by_contra! hle
    have hne' : (Finset.univ.filter fun j => j < i).Nonempty := by
      by_contra h
      rw [leftEnd, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at hle
      linarith
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hne'
    have hmi : m < i := (Finset.mem_filter.1 hm).2
    have h1 : rightEnd x m = leftEnd x i := by
      unfold rightEnd leftEnd
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans_lt hmi, fun h => hmax j (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)⟩
    exact hmi.not_ge (hmin m (Finset.mem_filter.2 ⟨Finset.mem_univ m, hle.trans_eq h1.symm⟩))

end Simplex

/-- **The division of the cake given by a point `x` of the simplex**, into the intervals of lengths
`xᵢ > 0`. -/
def cakeDivision (x : Fin n → ℝ) (hx : x ∈ simplex (Fin n)) : CakeDivision where
  pieces := {I | I ≠ ∅ ∧ ∃ i, pieceAt x i = I}
  finite := (finite_range (pieceAt x)).subset fun _ h => h.2
  ordConnected := by
    rintro _ ⟨-, i, rfl⟩
    exact ordConnected_pieceAt i
  volume_pos := by
    rintro _ ⟨h, i, rfl⟩
    rw [ne_eq, pieceAt_eq_empty_iff hx] at h
    refine lt_of_lt_of_le ?_ (measure_mono (Ioc_subset_pieceAt i))
    rw [Real.volume_Ioc, ENNReal.ofReal_pos, rightEnd_eq]
    linarith [lt_of_le_of_ne (hx.1 i) (Ne.symm h)]
  pairwiseDisjoint := by
    rintro _ ⟨-, i, rfl⟩ _ ⟨-, j, rfl⟩ hij
    rcases lt_trichotomy i j with h | h | h
    · exact disjoint_pieceAt hx h
    · exact (hij (h ▸ rfl)).elim
    · exact (disjoint_pieceAt hx h).symm
  sUnion_eq := by
    rw [← iUnion_pieceAt hx]
    ext t
    simp only [mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨-, i, rfl⟩, ht⟩
      exact ⟨i, ht⟩
    · rintro ⟨i, ht⟩
      exact ⟨_, ⟨Set.Nonempty.ne_empty ⟨t, ht⟩, i, rfl⟩, ht⟩

section Division

variable {x y : Fin n → ℝ} (hx : x ∈ simplex (Fin n)) (hy : y ∈ simplex (Fin n))

theorem insert_pieces_subset : insert ∅ (cakeDivision x hx).pieces ⊆ insert ∅ (range (pieceAt x)) :=
  insert_subset_insert fun _ h => h.2

theorem pieceAt_mem (i : Fin n) : pieceAt x i ∈ insert ∅ (cakeDivision x hx).pieces := by
  by_cases h : pieceAt x i = ∅
  · exact Or.inl h
  · exact Or.inr ⟨h, i, rfl⟩

/-- The number of pieces is the number of nonzero coordinates. -/
theorem ncard_pieces : (cakeDivision x hx).pieces.ncard = (Finset.univ.filter (x · ≠ 0)).card := by
  classical
  have h : (cakeDivision x hx).pieces = ↑((Finset.univ.filter (x · ≠ 0)).image (pieceAt x)) := by
    ext I
    simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨h, i, rfl⟩
      exact ⟨i, fun h0 => h ((pieceAt_eq_empty_iff hx i).2 h0), rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨fun h0 => h ((pieceAt_eq_empty_iff hx i).1 h0), i, rfl⟩
  rw [h, ncard_coe_finset, Finset.card_image_of_injOn]
  intro i hi j _ hij
  refine (eq_or_eq_empty_of_pieceAt_eq hx hij).resolve_right fun h0 => ?_
  exact (Finset.mem_filter.1 hi).2 ((pieceAt_eq_empty_iff hx i).1 h0)

/-- The distance of the parts `i` of two divisions is at most the sum of the distances of the ends.
-/
theorem pieceDist_pieceAt_le (x y : Fin n → ℝ) (i : Fin n) :
    pieceDist (pieceAt x i) (pieceAt y i) ≤ ENNReal.ofReal |leftEnd y i - leftEnd x i| +
      ENNReal.ofReal |rightEnd y i - rightEnd x i| := by
  have h : pieceAt x i ∆ pieceAt y i ⊆
      ({0} ∪ uIcc (leftEnd x i) (leftEnd y i)) ∪ uIcc (rightEnd x i) (rightEnd y i) := by
    intro t ht
    by_cases h0 : t = 0
    · exact Or.inl (Or.inl h0)
    simp only [mem_symmDiff, pieceAt, mem_ofPred_eq, h0, false_and, or_false, not_and_or, not_lt,
      not_le] at ht
    rcases ht with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
    · exact Or.inl (Or.inr (mem_uIcc.2 (Or.inl ⟨h1.le, h3⟩)))
    · exact Or.inr (mem_uIcc.2 (Or.inr ⟨h3.le, h2⟩))
    · exact Or.inl (Or.inr (mem_uIcc.2 (Or.inr ⟨h1.le, h3⟩)))
    · exact Or.inr (mem_uIcc.2 (Or.inl ⟨h3.le, h2⟩))
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_interval]
  refine add_le_add_left ((measure_union_le _ _).trans ?_) _
  rw [Real.volume_interval, measure_singleton, zero_add]

theorem divisionDist_cakeDivision_le :
    divisionDist (cakeDivision x hx) (cakeDivision y hy) ≤
      ∑ i, pieceDist (pieceAt x i) (pieceAt y i) := by
  refine max_le (iSup₂_le fun P hP => ?_) (iSup₂_le fun Q hQ => ?_)
  · rcases insert_pieces_subset hx hP with rfl | ⟨i, rfl⟩
    · exact (iInf₂_le ∅ (mem_insert _ _)).trans (by simp [pieceDist])
    · exact (iInf₂_le _ (pieceAt_mem hy i)).trans
        (Finset.single_le_sum (f := fun i => pieceDist (pieceAt x i) (pieceAt y i))
          (fun _ _ => zero_le) (Finset.mem_univ i))
  · rcases insert_pieces_subset hy hQ with rfl | ⟨i, rfl⟩
    · exact (iInf₂_le ∅ (mem_insert _ _)).trans (by simp [pieceDist])
    · exact (iInf₂_le _ (pieceAt_mem hx i)).trans
        (Finset.single_le_sum (f := fun i => pieceDist (pieceAt x i) (pieceAt y i))
          (fun _ _ => zero_le) (Finset.mem_univ i))

theorem tendsto_pieceDist_pieceAt {u : ℕ → Fin n → ℝ} (hu : Tendsto u atTop (𝓝 x)) (i : Fin n) :
    Tendsto (fun k => pieceDist (pieceAt (u k) i) (pieceAt x i)) atTop (𝓝 0) := by
  have h (g : (Fin n → ℝ) → ℝ) (hg : Continuous g) :
      Tendsto (fun k => ENNReal.ofReal |g x - g (u k)|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => |g x - g (u k)|) atTop (𝓝 |g x - g x|) :=
      (tendsto_const_nhds.sub ((hg.tendsto x).comp hu)).abs
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h _ (continuous_leftEnd i)).add (h _ (continuous_rightEnd i)))
    (fun _ => zero_le) fun k => pieceDist_pieceAt_le (u k) x i

include hx in
/-- Moving coordinates that are zero does not change the parts. -/
theorem pieceAt_comp_symm {π : Equiv.Perm (Fin n)} (hπ : StrictMonoOn π {i | x i ≠ 0})
    (hπx : x ∘ π.symm ∈ simplex (Fin n)) (i : Fin n) :
    pieceAt (x ∘ π.symm) (π i) = pieceAt x i := by
  by_cases h0 : x i = 0
  · rw [(pieceAt_eq_empty_iff hx i).2 h0, pieceAt_eq_empty_iff hπx]
    simpa using h0
  have hr : rightEnd (x ∘ π.symm) (π i) = rightEnd x i := by
    unfold rightEnd
    rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : x j = 0
    · simp [hj]
    · simp [hπ.le_iff_le hj h0]
  have hl : leftEnd (x ∘ π.symm) (π i) = leftEnd x i := by
    have h1 := rightEnd_eq x i
    have h2 := rightEnd_eq (x ∘ π.symm) (π i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h2
    linarith
  unfold pieceAt
  rw [hr, hl]

theorem cakeDivision_comp_symm {π : Equiv.Perm (Fin n)} (hπ : StrictMonoOn π {i | x i ≠ 0})
    (hπx : x ∘ π.symm ∈ simplex (Fin n)) : cakeDivision (x ∘ π.symm) hπx = cakeDivision x hx := by
  have h : (cakeDivision (x ∘ π.symm) hπx).pieces = (cakeDivision x hx).pieces := by
    ext I
    refine and_congr_right fun _ => ?_
    rw [← π.exists_congr_right]
    exact exists_congr fun i => by rw [pieceAt_comp_symm hx hπ hπx]
  cases h1 : cakeDivision (x ∘ π.symm) hπx
  cases h2 : cakeDivision x hx
  simp only [h1, h2] at h
  subst h
  rfl

end Division

/-! ### The theorem -/

/-- The divisions, as points of the simplex, for which the player is happy with the part `i`. -/
def preferenceSet (p : CakeDivision → Set (Set ℝ)) (i : Fin n) : Set (Fin n → ℝ) :=
  {x | ∃ hx : x ∈ simplex (Fin n), pieceAt x i ∈ p (cakeDivision x hx)}

/-- The preferences on pieces give preferences on the parts of the divisions by points of the
simplex. -/
theorem IsCakePreference.isSegmentPreference {p : CakeDivision → Set (Set ℝ)}
    (hp : IsCakePreference n p) : IsSegmentPreference (preferenceSet (n := n) p) where
  isClosed i := by
    refine isSeqClosed_iff_isClosed.1 fun u x hu hlim => ?_
    choose hus hup using hu
    have hx : x ∈ simplex (Fin n) := (closed_simplex _).mem_of_tendsto hlim (.of_forall hus)
    -- a subsequence of divisions with the same number of pieces
    obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1), ∃ᶠ k in atTop,
        ((Finset.univ.filter (u k · ≠ 0)).card) = c := by
      by_contra! h
      have h1 : ∀ᶠ k in atTop, ∀ c : Fin (n + 1),
          ((Finset.univ.filter (u k · ≠ 0)).card) ≠ c :=
        eventually_all.2 h
      obtain ⟨k, hk⟩ := h1.exists
      exact hk ⟨(Finset.univ.filter (u k · ≠ 0)).card,
        Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ rfl
    obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop hc
    have hlim' : Tendsto (u ∘ φ) atTop (𝓝 x) := hlim.comp hφ.tendsto_atTop
    refine ⟨hx, hp.closed (fun k => cakeDivision (u (φ k)) (hus _)) _
      (fun k => pieceAt (u (φ k)) i) _ c (fun k => by rw [ncard_pieces, hφc k]) ?_
      (fun k => hup _) (pieceAt_mem hx i) (tendsto_pieceDist_pieceAt hlim' i)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_finsetSum _ fun i _ => tendsto_pieceDist_pieceAt hlim' i)
      (fun _ => zero_le) fun k => divisionDist_cakeDivision_le (hus (φ k)) hx
  exists_mem x hx := by
    obtain ⟨P, hP⟩ := hp.nonempty (cakeDivision x hx)
    rcases hp.subset _ hP with rfl | ⟨-, i, rfl⟩
    · by_contra! h
      refine hp.full (cakeDivision x hx) ?_ hP
      rw [ncard_pieces, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
      exact fun i _ h0 => h i ⟨hx, by rwa [(pieceAt_eq_empty_iff hx i).2 h0]⟩
    · exact ⟨i, hx, hP⟩
  mem_of_strictMonoOn π x hx hπ i := by
    rintro ⟨hx, h⟩
    have hπx : x ∘ π.symm ∈ simplex (Fin n) :=
      ⟨fun j => hx.1 _, (Equiv.sum_comp π.symm x).trans hx.2⟩
    exact ⟨hπx, by rwa [pieceAt_comp_symm hx hπ hπx, cakeDivision_comp_symm hx hπ hπx]⟩

/-- **Envy-free cake divisions for prime powers.** If `n` is a prime power, then for `n` players
with closed preferences that satisfy the full division assumption there is an envy-free division of
the cake, although the players may prefer empty pieces. The theorem in this generality is due to
S. Avvakumov and R. Karasev, arXiv:1907.11183; the model is that of F. Meunier and S. Zerbib,
arXiv:1804.00449. -/
theorem exists_isEnvyFree_of_isPrimePow (hn : IsPrimePow n)
    {p : Fin n → CakeDivision → Set (Set ℝ)} (hp : ∀ i, IsCakePreference n (p i)) :
    ∃ D : CakeDivision, IsEnvyFree p D := by
  obtain ⟨x, -, σ, hσ⟩ := hasEnvyFreeDivision_of_isPrimePow hn
    (A := fun j => preferenceSet (p j)) fun j => (hp j).isSegmentPreference
  have hx : x ∈ simplex (Fin n) := by
    obtain ⟨hx, -⟩ := hσ ⟨0, hn.pos⟩
    exact hx
  refine ⟨cakeDivision x hx, fun j => pieceAt x (σ j), fun j => pieceAt_mem hx _,
    fun j => (hσ j).2, ?_, fun i j hij => ?_⟩
  · rintro _ ⟨-, i, rfl⟩
    exact ⟨σ.symm i, by simp⟩
  · exact (eq_or_eq_empty_of_pieceAt_eq hx hij).imp_left fun h => σ.injective h

/-- **Envy-free cake division when empty pieces may be preferred** (Theorem 1 of F. Meunier and
S. Zerbib, arXiv:1804.00449): let the number `n` of players be a prime number or `4`. If the
preference function of every player satisfies the closed preferences assumption and the full
division assumption, then there is an envy-free division. -/
theorem exists_isEnvyFree_of_prime_or_eq_four (hn : n.Prime ∨ n = 4)
    {p : Fin n → CakeDivision → Set (Set ℝ)} (hp : ∀ i, IsCakePreference n (p i)) :
    ∃ D : CakeDivision, IsEnvyFree p D := by
  refine exists_isEnvyFree_of_isPrimePow ?_ hp
  rcases hn with h | rfl
  · exact h.isPrimePow
  · exact ⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩

/-! ### An example -/

theorem CakeDivision.volume_le_one (D : CakeDivision) {I : Set ℝ} (hI : I ∈ insert ∅ D.pieces) :
    volume I ≤ 1 := by
  rcases hI with rfl | hI
  · simp
  · refine (measure_mono (subset_sUnion_of_mem hI)).trans ?_
    rw [D.sUnion_eq, Real.volume_Icc]
    norm_num

theorem CakeDivision.nonempty_pieces (D : CakeDivision) : D.pieces.Nonempty := by
  by_contra h
  have h1 := D.sUnion_eq
  rw [not_nonempty_iff_eq_empty.1 h, sUnion_empty] at h1
  exact (h1 ▸ (left_mem_Icc.2 zero_le_one : (0 : ℝ) ∈ Icc 0 1) : (0 : ℝ) ∈ (∅ : Set ℝ))

theorem volume_le_add_pieceDist (P Q : Set ℝ) : volume P ≤ volume Q + pieceDist P Q := by
  refine (measure_mono fun t ht => ?_).trans (measure_union_le Q (P ∆ Q))
  by_cases h : t ∈ Q
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨ht, h⟩)

/-- An example of a preference function that satisfies the assumptions, for every `n`: the player is
happy with the longest pieces of a division. -/
theorem isCakePreference_longest (n : ℕ) :
    IsCakePreference n fun D => {I | I ∈ D.pieces ∧ ∀ J ∈ D.pieces, volume J ≤ volume I} where
  subset _ _ h := Or.inr h.1
  nonempty D := D.finite.exists_maximalFor volume _ D.nonempty_pieces |>.imp fun I hI =>
    ⟨hI.1, fun J hJ => (le_total (volume J) (volume I)).elim id fun h => hI.2 hJ h⟩
  closed D E P Q c _ hD hP hQ hPQ := by
    have key : ∀ J ∈ E.pieces, volume J ≤ volume Q := fun J hJ => by
      have h1 : ∀ k, volume J ≤ volume Q + pieceDist (P k) Q + divisionDist (D k) E := fun k => by
        have h2 : ⨅ I ∈ insert ∅ (D k).pieces, pieceDist I J ≤ divisionDist (D k) E :=
          (le_iSup₂ (f := fun J (_ : J ∈ insert ∅ E.pieces) =>
            ⨅ I ∈ insert ∅ (D k).pieces, pieceDist I J) J (Or.inr hJ)).trans (le_max_right _ _)
        refine le_trans ?_ (add_le_add_right h2 _)
        simp only [ENNReal.add_iInf]
        refine le_iInf₂ fun I hI => ?_
        have h3 := volume_le_add_pieceDist J I
        have h4 : volume I ≤ volume (P k) := by
          rcases hI with rfl | hI
          · simp
          · exact (hP k).2 I hI
        have h5 := volume_le_add_pieceDist (P k) Q
        rw [pieceDist, symmDiff_comm] at h3
        exact h3.trans (add_le_add_left (h4.trans h5) _)
      have h2 : Tendsto (fun k => volume Q + pieceDist (P k) Q + divisionDist (D k) E) atTop
          (𝓝 (volume Q + 0 + 0)) := (tendsto_const_nhds.add hPQ).add hD
      simpa using ge_of_tendsto' h2 h1
    refine ⟨hQ.resolve_left ?_, key⟩
    rintro rfl
    obtain ⟨J, hJ⟩ := E.nonempty_pieces
    simpa using (E.volume_pos J hJ).trans_le (key J hJ)
  full D _ h := by simpa using D.volume_pos _ h.1

end TopComb.SegmentDivision
