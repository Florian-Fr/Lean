module

public import TopComb.TverbergNumbers.CocycleSubdivision
public import TopComb.TverbergNumbers.CarryCocycle
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Labeled simplices and label cycles

A labeling `ν : Fin (n + 1) → ZMod p` of the vertices of a simplex is a facet of the join of `n + 1`
copies of `ZMod p`. The points of the join are the vectors `x : Fin (n + 1) → ZMod p → ℝ` with
nonnegative entries of sum one such that for every `i` at most one entry `x i g` is not zero.

* `labelSimplex ν`: the facet of `ν`; `labelShift g`: the translation of all labels by `g`;
* `labelComplex N`: the union of the facets of the labelings in a set `N`;
* `rootedLabeling c`: the labeling with the values `0, c 0, …, c (n - 1)`, and `vertexSeq c`, the
  sequence of the vertices of its facet;
* `sum_mul_alternatingSum_vertexSeq`: a label cycle `z` pairs to zero with the coboundaries of the
  cochains that are invariant under translation on the facets on which `z` is supported.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset

variable {n p : ℕ}

/-- The facet of the labeling `ν`: the vectors `x` with nonnegative entries of sum one that are zero
outside the entries `(i, ν i)`. -/
def labelSimplex [NeZero p] (ν : Fin (n + 1) → ZMod p) : Set (Fin (n + 1) → ZMod p → ℝ) :=
  {x | (∀ i g, 0 ≤ x i g) ∧ (∀ i g, x i g ≠ 0 → g = ν i) ∧ ∑ i, ∑ g, x i g = 1}

/-- The translation of all labels by `g`. -/
def labelShift (g : ZMod p) :
    (Fin (n + 1) → ZMod p → ℝ) →ₗ[ℝ] (Fin (n + 1) → ZMod p → ℝ) where
  toFun x i h := x i (h - g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem labelShift_apply (g : ZMod p) (x : Fin (n + 1) → ZMod p → ℝ) (i : Fin (n + 1))
    (h : ZMod p) : labelShift g x i h = x i (h - g) := rfl

theorem labelShift_zero (x : Fin (n + 1) → ZMod p → ℝ) : labelShift 0 x = x := by
  funext i h
  rw [labelShift_apply, sub_zero]

theorem labelShift_add (g h : ZMod p) (x : Fin (n + 1) → ZMod p → ℝ) :
    labelShift (g + h) x = labelShift g (labelShift h x) := by
  funext i a
  simp only [labelShift_apply]
  congr 1
  ring

theorem continuous_labelShift (g : ZMod p) :
    Continuous (labelShift g : (Fin (n + 1) → ZMod p → ℝ) → _) :=
  continuous_pi fun i => continuous_pi fun h =>
    (continuous_apply (h - g)).comp (continuous_apply i)

section NeZero

variable [NeZero p]

theorem labelShift_mem {ν : Fin (n + 1) → ZMod p} {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelSimplex ν) (g : ZMod p) : labelShift g x ∈ labelSimplex fun i => ν i + g := by
  refine ⟨fun i h => hx.1 i _, fun i h hh => ?_, ?_⟩
  · exact sub_eq_iff_eq_add.mp (hx.2.1 i _ hh)
  · rw [← hx.2.2]
    exact sum_congr rfl fun i _ => (Equiv.subRight g).sum_comp (x i)

theorem convex_labelSimplex (ν : Fin (n + 1) → ZMod p) : Convex ℝ (labelSimplex ν) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i g => ?_, fun i g h => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i g)) (mul_nonneg hb (hy.1 i g))
  · by_contra hne
    have h1 : x i g = 0 := by_contra fun h' => hne (hx.2.1 i g h')
    have h2 : y i g = 0 := by_contra fun h' => hne (hy.2.1 i g h')
    exact h (by simp [h1, h2])
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2.2,
      hy.2.2, mul_one, hab]

theorem apply_le_one {ν : Fin (n + 1) → ZMod p} {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelSimplex ν) (i : Fin (n + 1)) (g : ZMod p) : x i g ≤ 1 := by
  rw [← hx.2.2]
  exact (single_le_sum (fun h _ => hx.1 i h) (mem_univ g)).trans
    (single_le_sum (f := fun i => ∑ g, x i g) (fun j _ => sum_nonneg fun h _ => hx.1 j h)
      (mem_univ i))

theorem isClosed_labelSimplex (ν : Fin (n + 1) → ZMod p) : IsClosed (labelSimplex ν) := by
  have h (i : Fin (n + 1)) (g : ZMod p) :
      Continuous fun x : Fin (n + 1) → ZMod p → ℝ => x i g :=
    (continuous_apply g).comp (continuous_apply i)
  have h2 : {x : Fin (n + 1) → ZMod p → ℝ | ∀ i g, x i g ≠ 0 → g = ν i} =
      {x | ∀ i g, g ≠ ν i → x i g = 0} :=
    Set.ext fun x => forall₂_congr fun i g => not_imp_comm
  simp only [labelSimplex, Set.ofPred_and]
  refine .inter ?_ (.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun g => isClosed_le continuous_const (h i g)
  · rw [h2]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (h i g) continuous_const
  · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun g _ => h i g)
      continuous_const

theorem isCompact_labelSimplex (ν : Fin (n + 1) → ZMod p) : IsCompact (labelSimplex ν) := by
  refine (isCompact_univ_pi fun _ : Fin (n + 1) => isCompact_univ_pi fun _ : ZMod p =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_labelSimplex ν) ?_
  exact fun x hx i _ g _ => ⟨hx.1 i g, apply_le_one hx i g⟩

/-- The mutual distances in a facet are at most one. -/
theorem dist_le_one {ν : Fin (n + 1) → ZMod p} {x y : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelSimplex ν) (hy : y ∈ labelSimplex ν) : dist x y ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr fun i => (dist_pi_le_iff zero_le_one).mpr fun g => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1 i g, hy.1 i g, apply_le_one hx i g, apply_le_one hy i g]

/-- The union of the facets of the labelings in `N`. -/
def labelComplex (N : Set (Fin (n + 1) → ZMod p)) : Set (Fin (n + 1) → ZMod p → ℝ) :=
  ⋃ ν ∈ N, labelSimplex ν

theorem isCompact_labelComplex (N : Set (Fin (n + 1) → ZMod p)) : IsCompact (labelComplex N) :=
  N.toFinite.isCompact_biUnion fun ν _ => isCompact_labelSimplex ν

theorem labelSimplex_subset {N : Set (Fin (n + 1) → ZMod p)} {ν : Fin (n + 1) → ZMod p}
    (hν : ν ∈ N) : labelSimplex ν ⊆ labelComplex N :=
  Set.subset_biUnion_of_mem hν

theorem labelShift_mem_labelComplex {N : Set (Fin (n + 1) → ZMod p)}
    (hN : ∀ ν ∈ N, ∀ g, (fun i => ν i + g) ∈ N) {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelComplex N) (g : ZMod p) : labelShift g x ∈ labelComplex N := by
  obtain ⟨ν, hν, hx⟩ := Set.mem_iUnion₂.mp hx
  exact labelSimplex_subset (hN ν hν g) (labelShift_mem hx g)

end NeZero

/-! ### The vertices of a facet -/

/-- The vertex `(i, g)`, for `i ≤ n`, and `0` for larger `i`. -/
def labelVertex (n i : ℕ) (g : ZMod p) : Fin (n + 1) → ZMod p → ℝ :=
  fun j h => if (j : ℕ) = i ∧ h = g then 1 else 0

/-- The labeling of the vertices `0, …, n` with the values `0, c 0, …, c (n - 1)`. -/
def rootedLabeling (c : Fin n → ZMod p) : Fin (n + 1) → ZMod p := fun i => rootedLabel c i

/-- The sequence of the vertices of the facet of `rootedLabeling c`. -/
def vertexSeq (c : Fin n → ZMod p) (i : ℕ) : Fin (n + 1) → ZMod p → ℝ :=
  labelVertex n i (rootedLabel c i)

theorem rootedLabel_zero (c : Fin n → ZMod p) : rootedLabel c 0 = 0 := rfl

theorem rootedLabel_succ (c : Fin n → ZMod p) {i : ℕ} (h : i < n) :
    rootedLabel c (i + 1) = c ⟨i, h⟩ := by simp [rootedLabel, h]

theorem labelShift_labelVertex (i : ℕ) (g h : ZMod p) :
    labelShift h (labelVertex n i g) = labelVertex n i (g + h) := by
  funext j a
  simp only [labelShift_apply, labelVertex, sub_eq_iff_eq_add]

theorem labelVertex_mem [NeZero p] {ν : Fin (n + 1) → ZMod p} (i : Fin (n + 1)) :
    labelVertex n i (ν i) ∈ labelSimplex ν := by
  refine ⟨fun j h => ?_, fun j h hh => ?_, ?_⟩
  · unfold labelVertex
    split_ifs <;> norm_num
  · have : (j : ℕ) = i ∧ h = ν i := by
      by_contra hne
      exact hh (by simp only [labelVertex, hne, ite_false])
    rw [this.2, Fin.ext this.1]
  · simp only [labelVertex, ← Fin.ext_iff, ite_and]
    simp

theorem vertexSeq_mem [NeZero p] (c : Fin n → ZMod p) {i : ℕ} (hi : i ≤ n) :
    vertexSeq c i ∈ labelSimplex (rootedLabeling c) :=
  labelVertex_mem (ν := rootedLabeling c) ⟨i, Nat.lt_succ_of_le hi⟩

/-! ### The pairing with label cycles -/

/-- The sum over all functions `c`, sorted by the translates in a direction `w` with
`w i₀ = 1`. -/
theorem sum_eq_sum_translates [NeZero p] (F : (Fin n → ZMod p) → ZMod p) (w : Fin n → ZMod p)
    {i₀ : Fin n} (hw : w i₀ = 1) :
    ∑ c, F c = ∑ c : Fin n → ZMod p, if c i₀ = 0 then ∑ j : ZMod p, F (c + j • w) else 0 := by
  calc ∑ c, F c = ∑ c : Fin n → ZMod p, ∑ j, if c i₀ = j then F c else 0 := by simp
    _ = ∑ j, ∑ c : Fin n → ZMod p, if c i₀ = j then F c else 0 := sum_comm
    _ = ∑ j, ∑ c : Fin n → ZMod p, if c i₀ = 0 then F (c + j • w) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← Equiv.sum_comp (Equiv.addRight (j • w))]
      refine sum_congr rfl fun c _ => ?_
      simp [hw]
    _ = ∑ c : Fin n → ZMod p, ∑ j, if c i₀ = 0 then F (c + j • w) else 0 := sum_comm
    _ = _ := sum_congr rfl fun c _ => by split_ifs <;> simp

/-- A product with a function that is constant on the translates in the direction `w`. -/
theorem sum_mul_eq_zero [NeZero p] {z B : (Fin n → ZMod p) → ZMod p} (w : Fin n → ZMod p)
    {i₀ : Fin n} (hw : w i₀ = 1) (hz : ∀ c, ∑ j : ZMod p, z (c + j • w) = 0)
    (hB : ∀ c, z c ≠ 0 → ∀ j : ZMod p, B (c + j • w) = B c) : ∑ c, z c * B c = 0 := by
  rw [sum_eq_sum_translates _ w hw]
  refine sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · by_cases h : ∃ j : ZMod p, z (c + j • w) ≠ 0
    · obtain ⟨j₀, hj₀⟩ := h
      have hall (j : ZMod p) : B (c + j • w) = B (c + j₀ • w) := by
        rw [← hB _ hj₀ (j - j₀), add_assoc, ← add_smul, add_sub_cancel]
      rw [sum_congr rfl fun j _ => by rw [hall j], ← sum_mul, hz, zero_mul]
    · push Not at h
      exact sum_eq_zero fun j _ => by rw [h j, zero_mul]
  · rfl

/-- **Coboundaries and label cycles.** Let `z` be a label cycle that is zero at `c` unless the
labeling `0, c 0, …, c k` lies in `N`. If the cochain `β` of degree `k` is invariant under
translation of the labels on the facets of `N`, then the pairing of `z` with the coboundary of `β`
is zero. -/
theorem sum_mul_alternatingSum_vertexSeq [NeZero p] {k : ℕ}
    {N : Set (Fin (k + 1 + 1) → ZMod p)} {z : (Fin (k + 1) → ZMod p) → ZMod p}
    (hz : IsLabelCycle z) (hzN : ∀ c, z c ≠ 0 → rootedLabeling c ∈ N)
    {β : (ℕ → Fin (k + 1 + 1) → ZMod p → ℝ) → ZMod p}
    (hβ : ∀ ν ∈ N, ∀ g y y', MapsOn (labelShift g) (labelSimplex ν) k y y' → β y' = β y) :
    ∑ c, z c * alternatingSum (k + 2) β (vertexSeq c) = 0 := by
  simp only [alternatingSum, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  have hcomm : ∀ c, z c * ((-1) ^ i * β (skip i (vertexSeq c))) =
      (-1) ^ i * (z c * β (skip i (vertexSeq c))) := fun c => by ring
  simp only [hcomm]
  rw [← mul_sum]
  refine mul_eq_zero_of_right _ ?_
  cases i with
  | zero =>
    refine sum_mul_eq_zero (fun _ => 1) (i₀ := 0) rfl (fun c => ?_) fun c hc g => ?_
    · rw [← hz.sum_translate c]
      exact sum_congr rfl fun j _ => congrArg z (funext fun i => by simp)
    · refine hβ _ (hzN c hc) g _ _ fun m hm => ?_
      rw [skip_of_le (Nat.zero_le m), skip_of_le (Nat.zero_le m)]
      refine ⟨vertexSeq_mem c (by omega), ?_⟩
      rw [vertexSeq, vertexSeq, labelShift_labelVertex, rootedLabel_succ _ (by omega),
        rootedLabel_succ _ (by omega)]
      simp
  | succ i =>
    have hik : i < k + 1 := by omega
    refine sum_mul_eq_zero (Pi.single ⟨i, hik⟩ 1) (i₀ := ⟨i, hik⟩) (by simp) (fun c => ?_)
      fun c _ g => ?_
    · rw [← hz.sum_update c ⟨i, hik⟩]
      refine Fintype.sum_equiv (Equiv.addLeft (c ⟨i, hik⟩)) _ _
        fun j => congrArg z (funext fun a => ?_)
      by_cases ha : a = ⟨i, hik⟩
      · subst ha
        simp
      · simp [ha]
    · congr 1
      funext m
      have hne (m : ℕ) (hm : m ≠ i + 1) :
          vertexSeq (c + g • Pi.single ⟨i, hik⟩ 1) m = vertexSeq c m := by
        rw [vertexSeq, vertexSeq]
        congr 1
        cases m with
        | zero => rfl
        | succ m =>
          simp only [rootedLabel]
          split_ifs with h
          · have : (⟨m, h⟩ : Fin (k + 1)) ≠ ⟨i, hik⟩ := fun h' => hm (by
              rw [Fin.mk.injEq] at h'
              omega)
            simp [this]
          · rfl
      by_cases hm : m < i + 1
      · rw [skip_of_lt hm, skip_of_lt hm, hne m (by omega)]
      · rw [skip_of_le (by omega), skip_of_le (by omega), hne (m + 1) (by omega)]

end TopComb.TverbergNumbers
