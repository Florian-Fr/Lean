module

public import TopComb.TverbergNumbers.CocycleCover
public import TopComb.TverbergNumbers.DegreeComplex
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Label cycles and equivariant maps to joins of smaller dimension

Let `N` be a set of labelings `Fin (n + 1) → ZMod p`, `n = 2 (M + 1)`, that is closed under
translation of the labels, and let `|N|` be the union of the facets of its labelings.

* `sum_carryProduct_mul_eq_zero`: if there is an equivariant map from `|N|` to a join of `n` copies
  of `ZMod p`, given by coordinates as in `LabelCover`, then the pairing of `carryProduct` with
  every label cycle supported on `N` is zero.

The proof compares two cocycles on sequences of `n + 1` points of `|N|`. The first one is the cup
power of the carry cocycle; the second one uses for its factor with the index `j` the lifts of the
label differences given by the coordinates `2 j`, `2 j + 1` of the map. They are cohomologous, and
the second one is zero on simplices of small diameter. An iterated barycentric subdivision of the
cycle has only such simplices.
-/

@[expose] public section

noncomputable section

namespace TopComb.TverbergNumbers

open Finset Classical

variable {n p : ℕ} [NeZero p]

/-! ### An equivariant labeling of the points -/

/-- The entry `(i, g)` of `x` is not zero, and the entries with a smaller first index are zero. -/
def IsFirstEntry (x : Fin (n + 1) → ZMod p → ℝ) (q : Fin (n + 1) × ZMod p) : Prop :=
  x q.1 q.2 ≠ 0 ∧ ∀ i < q.1, ∀ g, x i g = 0

/-- The label of the first vertex of the support of `x`. -/
def pointLabel (x : Fin (n + 1) → ZMod p → ℝ) : ZMod p :=
  if h : ∃ q, IsFirstEntry x q then h.choose.2 else 0

theorem pointLabel_eq {ν : Fin (n + 1) → ZMod p} {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelSimplex ν) {q : Fin (n + 1) × ZMod p} (hq : IsFirstEntry x q) :
    pointLabel x = q.2 := by
  have h : ∃ q, IsFirstEntry x q := ⟨q, hq⟩
  rw [pointLabel, dite_eq_left h]
  have h' := h.choose_spec
  have hi : h.choose.1 = q.1 := by
    rcases lt_trichotomy h.choose.1 q.1 with hlt | heq | hgt
    · exact (h'.1 (hq.2 _ hlt _)).elim
    · exact heq
    · exact (hq.1 (h'.2 _ hgt _)).elim
  rw [hx.2.1 _ _ h'.1, hx.2.1 _ _ hq.1, hi]

theorem exists_isFirstEntry {ν : Fin (n + 1) → ZMod p} {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelSimplex ν) : ∃ q, IsFirstEntry x q := by
  have hne : {i | ∃ g, x i g ≠ 0}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at h
    have h0 : ∀ i g, x i g = 0 := fun i g => by_contra fun h' => h i ⟨g, h'⟩
    have := hx.2.2
    simp [h0] at this
  obtain ⟨i, ⟨g, hg⟩, hmin⟩ := wellFounded_lt.has_min _ hne
  exact ⟨(i, g), hg, fun j hj h => by_contra fun h' => hmin j ⟨h, h'⟩ hj⟩

theorem pointLabel_labelShift {N : Set (Fin (n + 1) → ZMod p)} {x : Fin (n + 1) → ZMod p → ℝ}
    (hx : x ∈ labelComplex N) (g : ZMod p) : pointLabel (labelShift g x) = pointLabel x + g := by
  obtain ⟨ν, -, hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨q, hq⟩ := exists_isFirstEntry hx
  rw [pointLabel_eq hx hq]
  refine pointLabel_eq (labelShift_mem hx g) (q := (q.1, q.2 + g)) ⟨?_, fun i hi h => ?_⟩
  · rw [labelShift_apply, add_sub_cancel_right]
    exact hq.1
  · exact hq.2 i hi _

theorem pointLabel_vertexSeq (c : Fin n → ZMod p) {i : ℕ} (hi : i ≤ n) :
    pointLabel (vertexSeq c i) = rootedLabel c i := by
  refine pointLabel_eq (vertexSeq_mem c hi) (q := (⟨i, Nat.lt_succ_of_le hi⟩, rootedLabel c i))
    ⟨by simp [vertexSeq, labelVertex], fun j hj h => ?_⟩
  have : (j : ℕ) ≠ i := (Fin.lt_def.mp hj).ne
  simp [vertexSeq, labelVertex, this]

/-! ### Cocycles and their subdivisions -/

/-- The cochain `β` of degree `k` is invariant under translation of the labels on the facets of the
labelings in `N`. -/
def IsShiftInvariant (N : Set (Fin (n + 1) → ZMod p)) (k : ℕ)
    (β : (ℕ → Fin (n + 1) → ZMod p → ℝ) → ZMod p) : Prop :=
  ∀ ν ∈ N, ∀ g y y', MapsOn (labelShift g) (labelSimplex ν) k y y' → β y' = β y

variable {k : ℕ} {N : Set (Fin (k + 1 + 1) → ZMod p)} {z : (Fin (k + 1) → ZMod p) → ZMod p}
  {β : (ℕ → Fin (k + 1 + 1) → ZMod p → ℝ) → ZMod p}

theorem IsShiftInvariant.subdivide (hβ : IsShiftInvariant N (k + 1) β) :
    IsShiftInvariant N (k + 1) (subdivide (k + 1) β) := fun ν hν g _ _ hy =>
  subdivide_congr (convex_labelSimplex ν) (k + 1) (hβ ν hν g) hy

/-- The pairing of a label cycle with an invariant cocycle and with its subdivision. -/
theorem sum_mul_subdivide (hz : IsLabelCycle z) (hzN : ∀ c, z c ≠ 0 → rootedLabeling c ∈ N)
    (hβ : IsShiftInvariant N (k + 1) β) (hcoc : alternatingSum (k + 3) β = fun _ => 0) :
    ∑ c, z c * subdivide (k + 1) β (vertexSeq c) = ∑ c, z c * β (vertexSeq c) := by
  have h := sum_mul_alternatingSum_vertexSeq hz hzN (β := subdivideHomotopy k β)
    fun ν hν g y y' hy => subdivideHomotopy_congr (convex_labelSimplex ν) k (hβ ν hν g) hy
  simp only [← sub_subdivide_eq k β hcoc, mul_sub, sum_sub_distrib] at h
  exact (sub_eq_zero.mp h).symm

theorem sum_mul_iterate_subdivide (hz : IsLabelCycle z)
    (hzN : ∀ c, z c ≠ 0 → rootedLabeling c ∈ N) (hβ : IsShiftInvariant N (k + 1) β)
    (hcoc : alternatingSum (k + 3) β = fun _ => 0) (m : ℕ) :
    ∑ c, z c * (subdivide (k + 1))^[m] β (vertexSeq c) = ∑ c, z c * β (vertexSeq c) := by
  induction m generalizing β with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih hβ.subdivide, sum_mul_subdivide hz hzN hβ hcoc]
    rw [show k + 3 = k + 1 + 2 from rfl, ← show k + 1 + 1 + 1 = k + 1 + 2 from rfl]
    have h := subdivide_alternatingSum (k + 1) β
    have h0 : TverbergNumbers.subdivide (k + 1 + 1)
        (fun _ : ℕ → Fin (k + 1 + 1) → ZMod p → ℝ => (0 : ZMod p)) = fun _ => 0 := by
      have := subdivide_sub (k + 1 + 1)
        (fun _ : ℕ → Fin (k + 1 + 1) → ZMod p → ℝ => (0 : ZMod p)) fun _ => 0
      simpa using this
    rw [← h, show k + 1 + 2 = k + 3 from rfl, hcoc, h0]

/-- An invariant cocycle that is zero on the sequences of close points of the facets pairs to zero
with every label cycle. -/
theorem sum_mul_eq_zero_of_small (hz : IsLabelCycle z)
    (hzN : ∀ c, z c ≠ 0 → rootedLabeling c ∈ N) (hβ : IsShiftInvariant N (k + 1) β)
    (hcoc : alternatingSum (k + 3) β = fun _ => 0) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : ∀ y : ℕ → Fin (k + 1 + 1) → ZMod p → ℝ, (∀ i ≤ k + 1, y i ∈ labelComplex N) →
      (∀ i ≤ k + 1, ∀ j ≤ k + 1, dist (y i) (y j) < δ) → β y = 0) :
    ∑ c, z c * β (vertexSeq c) = 0 := by
  have hr0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1) := by positivity
  have hr1 : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hr1
  rw [← sum_mul_iterate_subdivide hz hzN hβ hcoc m]
  refine sum_eq_zero fun c _ => ?_
  by_cases hc : z c = 0
  · rw [hc, zero_mul]
  refine mul_eq_zero_of_right _ (iterate_subdivide_eq_zero (k + 1) m (D := 1)
    (fun i hi j hj => dist_le_one (vertexSeq_mem c hi) (vertexSeq_mem c hj)) fun y hy hyD =>
    hsmall y (fun i hi => ?_) fun i hi j hj => ?_)
  · exact labelSimplex_subset (hzN c hc) (hull_subset (convex_labelSimplex _)
      (fun i hi => vertexSeq_mem c hi) (hy i hi))
  · have := hyD i hi j hj
    rw [mul_one] at this
    exact this.trans_lt hm

/-! ### The vanishing theorem -/

/-- **Label cycles and equivariant maps.** Let `N` be a set of labelings of the vertices
`0, …, 2 (M + 1)` that is closed under translation, such that the union of its facets has an
equivariant map to a join of `2 (M + 1)` copies of `ZMod p`, given by the coordinates `φ`. Then the
pairing of the cup power of the carry cocycle with every label cycle supported on `N` is zero. -/
theorem sum_carryProduct_mul_eq_zero {M : ℕ} {N : Set (Fin (2 * (M + 1) + 1) → ZMod p)}
    (hN : ∀ ν ∈ N, ∀ g, (fun i => ν i + g) ∈ N) {φ : ℕ → ZMod p → _ → ℝ} {t : ℝ}
    (hφ : LabelCover (labelComplex N) (fun g => labelShift g) (M + 1) t φ)
    (hcont : ∀ i < 2 * (M + 1), ∀ g, ContinuousOn (φ i g) (labelComplex N))
    {z : (Fin (2 * (M + 1)) → ZMod p) → ZMod p} (hz : IsLabelCycle z)
    (hzN : ∀ c, z c ≠ 0 → rootedLabeling c ∈ N) :
    ∑ c, carryProduct c * z c = 0 := by
  have hact : ∀ x ∈ labelComplex N, ∀ g, labelShift g x ∈ labelComplex N := fun x hx g =>
    labelShift_mem_labelComplex hN hx g
  have hℓ : ∀ x ∈ labelComplex N, ∀ g, pointLabel (labelShift g x) = pointLabel x + g :=
    fun x hx g => pointLabel_labelShift hx g
  set b₀ := carryCup p (fun _ => valLift (pointLabel (n := 2 * (M + 1)) (p := p))) (M + 1)
  set b := carryCup p (coverLift φ (pointLabel (n := 2 * (M + 1)) (p := p)) t) (M + 1)
  -- the lifts are preserved by translations
  have hP₀ (ν) (hν : ν ∈ N) (g : ZMod p) (j : ℕ) (u u' x x')
      (hu : u ∈ labelSimplex ν ∧ u' = labelShift g u)
      (hx : x ∈ labelSimplex ν ∧ x' = labelShift g x) :
      valLift pointLabel u' x' = valLift pointLabel u x := by
    rw [hu.2, hx.2, valLift, valLift, hℓ _ (labelSimplex_subset hν hu.1),
      hℓ _ (labelSimplex_subset hν hx.1), add_sub_add_right_eq_sub]
  have hP (ν) (hν : ν ∈ N) (g : ZMod p) (j : ℕ) (u u' x x')
      (hu : u ∈ labelSimplex ν ∧ u' = labelShift g u)
      (hx : x ∈ labelSimplex ν ∧ x' = labelShift g x) :
      coverLift φ pointLabel t j u' x' = coverLift φ pointLabel t j u x := by
    rw [hu.2, hx.2]
    exact hφ.coverLift_act hact hℓ (labelSimplex_subset hν hu.1) (labelSimplex_subset hν hx.1) g j
  -- the two cocycles are cohomologous
  obtain ⟨κ, hκ, hκP⟩ := exists_carryCup_sub_eq (M := M + 1) (by omega)
    (F := fun _ => valLift (pointLabel (n := 2 * (M + 1)) (p := p)))
    (fun _ => isLift_valLift _) fun j => isLift_coverLift φ pointLabel t j
  have h1 : ∑ c, z c * (b₀ (vertexSeq c) - b (vertexSeq c)) = 0 := by
    simp only [b₀, b, hκ]
    exact sum_mul_alternatingSum_vertexSeq (k := 2 * M + 1) hz hzN fun ν hν g y y' hy =>
      hκP (fun u u' => u ∈ labelSimplex ν ∧ u' = labelShift g u) (hP₀ ν hν g) (hP ν hν g) y y'
        fun i hi => hy i (by omega)
  -- the second cocycle is zero on small simplices
  let Φ : (Fin (2 * (M + 1) + 1) → ZMod p → ℝ) → Fin (2 * (M + 1)) → ZMod p → ℝ :=
    fun x i g => φ i g x
  have hΦ : ContinuousOn Φ (labelComplex N) :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun g => hcont i i.2 g
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_labelComplex N).uniformContinuousOn_of_continuous hΦ) t hφ.pos
  have hb : IsShiftInvariant (n := 2 * (M + 1)) N (2 * M + 1 + 1) b := fun ν hν g y y' hy => by
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    simp only [carryOf]
    rw [hP ν hν g j _ _ _ _ (hy (2 * j) (by omega)) (hy (2 * j + 1) (by omega)),
      hP ν hν g j _ _ _ _ (hy (2 * j + 1) (by omega)) (hy (2 * j + 2) (by omega)),
      hP ν hν g j _ _ _ _ (hy (2 * j) (by omega)) (hy (2 * j + 2) (by omega))]
  have h2 : ∑ c, z c * b (vertexSeq c) = 0 := by
    refine sum_mul_eq_zero_of_small (k := 2 * M + 1) hz hzN hb
      (alternatingSum_carryCup (fun j => isLift_coverLift φ pointLabel t j) (M + 1)) hδ
      fun y hy hyδ => hφ.carryCup_coverLift_eq_zero (fun i hi => hy i (by omega))
        fun a ha a' ha' i hi g => ?_
    have h := hΦδ _ (hy a (by omega)) _ (hy a' (by omega)) (hyδ a (by omega) a' (by omega))
    have h' := (dist_le_pi_dist (Φ (y a) ⟨i, hi⟩) (Φ (y a') ⟨i, hi⟩) g).trans
      (dist_le_pi_dist (Φ (y a)) (Φ (y a')) ⟨i, hi⟩)
    exact (le_abs_self _).trans_lt (h'.trans_lt h)
  -- the first cocycle is the product of carries
  simp only [mul_sub, sum_sub_distrib, h2, sub_zero] at h1
  rw [← h1]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm]
  congr 1
  have h := carryCup_eq_carryProduct (pointLabel (n := 2 * (M + 1)) (p := p)) c (vertexSeq c)
    fun i hi => pointLabel_vertexSeq c hi
  rw [Nat.mul_div_cancel_left _ two_pos] at h
  exact h.symm

end TopComb.TverbergNumbers
