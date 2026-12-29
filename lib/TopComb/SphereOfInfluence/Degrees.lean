module

public import TopComb.SphereOfInfluence.RadialProjection
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import TopComb.TriangulatedSurfaces.Coloring
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Degrees in sphere-of-influence graphs

Source: M. Naszódi, J. Pach, K. Swanepoel, *Sphere-of-influence graphs in normed spaces*,
arXiv:1605.01872.

Let `c : ι → X` be a finite family of points in a metric space. The `k`-th radius of `i` is the
smallest `r` such that at least `k` indices `j ≠ i` satisfy `dist (c i) (c j) ≤ r`. In the `k`-th
closed sphere-of-influence graph two indices are adjacent if the closed balls around the two points
with these radii meet. Let `E` be a normed space of dimension `d`, and let `ϑ(E) ≤ 5 ^ d` be the
number `centeredPackingNumber E`.

* `exists_two_degree_lt`: the graph of at least two distinct points of `E` has two vertices of
  degree smaller than `ϑ(E) k ≤ 5 ^ d k`.
* `card_edgeFinset_le`: the graph of `n` distinct points of `E` has at most
  `(ϑ(E) k - 1) n ≤ (5 ^ d k - 1) n` edges.
* `exists_degree_lt_five_pow_mul`: the graph has a vertex of degree smaller than `5 ^ d k`.
* `exists_degree_lt_centeredPackingNumber`: the theorem of Füredi and Loeb, the case `k = 1`.

The theorems hold for families in which every point occurs at most `k` times
(`exists_two_degree_lt_of_multiplicity_le`, `card_edgeFinset_le_of_multiplicity_le`). Without such a
condition the graph can be complete, as for a constant family (`sphereOfInfluenceGraph_const`).

If there are at most `k` points, no radius has the defining property, and the infimum in the
definition of `kthRadius` is `0`. In this case every graph on the points has degrees smaller than
`k`, and the theorems hold for every choice of the radii.
-/

@[expose] public section

noncomputable section

open Metric Module Set Finset

namespace TopComb.SphereOfInfluence

variable {ι : Type*}

/-! ### The radii -/

private theorem multiplicity_le_of_injective {Y : Type*} {c : ι → Y} {k : ℕ} (hk : 1 ≤ k)
    (hc : Function.Injective c) (i : ι) : {j | c j = c i}.ncard ≤ k := by
  have : {j | c j = c i} = {i} := by
    ext j
    exact hc.eq_iff
  rwa [this, Set.ncard_singleton]

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- The `k`-th radius of the point `c i` in the family `c`: the smallest `r` such that at least `k`
indices `j ≠ i` satisfy `dist (c i) (c j) ≤ r`. See `isLeast_kthRadius`. -/
def kthRadius (c : ι → X) (k : ℕ) (i : ι) : ℝ :=
  sInf {r | k ≤ {j | j ≠ i ∧ dist (c i) (c j) ≤ r}.ncard}

/-- The **`k`-th closed sphere-of-influence graph** of a family `c` of points, Definition 1 of
arXiv:1605.01872: `i` and `j` are adjacent if the closed balls around `c i` and `c j` whose radii
are the `k`-th radii have a common point. -/
def sphereOfInfluenceGraph (c : ι → X) (k : ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧
    (closedBall (c i) (kthRadius c k i) ∩ closedBall (c j) (kthRadius c k j)).Nonempty
  symm := ⟨fun _ _ h => ⟨h.1.symm, inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem sphereOfInfluenceGraph_adj {c : ι → X} {k : ℕ} {i j : ι} :
    (sphereOfInfluenceGraph c k).Adj i j ↔ i ≠ j ∧
      (closedBall (c i) (kthRadius c k i) ∩ closedBall (c j) (kthRadius c k j)).Nonempty :=
  Iff.rfl

variable [Finite ι] {k : ℕ}

/-- If `k ≥ 1` indices `j ≠ i` satisfy a condition, one of them, at distance `d` of `c i`, has
largest distance, and then `d` is one of the numbers in the definition of the `k`-th radius. -/
private theorem exists_dist_mem (c : ι → X) (hk : 1 ≤ k) (i : ι) {p : ι → Prop}
    (h : k ≤ {j | j ≠ i ∧ p j}.ncard) : ∃ j, j ≠ i ∧ p j ∧
      k ≤ {l | l ≠ i ∧ dist (c i) (c l) ≤ dist (c i) (c j)}.ncard := by
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image {j | j ≠ i ∧ p j} (fun j => dist (c i) (c j))
    (Set.toFinite _) (Set.nonempty_of_ncard_ne_zero (by omega))
  exact ⟨j, hj.1, hj.2, h.trans (Set.ncard_le_ncard (fun l hl => ⟨hl.1, hmax l hl⟩)
    (Set.toFinite _))⟩

private theorem nonneg_of_mem (c : ι → X) (hk : 1 ≤ k) (i : ι) {r : ℝ}
    (h : k ≤ {j | j ≠ i ∧ dist (c i) (c j) ≤ r}.ncard) : 0 ≤ r := by
  obtain ⟨j, -, hj, -⟩ := exists_dist_mem c hk i h
  exact dist_nonneg.trans hj

/-- For `k ≥ 1` and a family of more than `k` points, the `k`-th radius is the smallest number `r`
such that at least `k` other points have distance at most `r`. -/
theorem isLeast_kthRadius (c : ι → X) (hk : 1 ≤ k) (hn : k < Nat.card ι) (i : ι) :
    IsLeast {r | k ≤ {j | j ≠ i ∧ dist (c i) (c j) ≤ r}.ncard} (kthRadius c k i) := by
  let S : Set ℝ := {r | k ≤ {j | j ≠ i ∧ dist (c i) (c j) ≤ r}.ncard}
  let T : Set ℝ := Set.range (fun j => dist (c i) (c j)) ∩ S
  have hST : ∀ {p : ι → Prop}, k ≤ {j | j ≠ i ∧ p j}.ncard → ∃ j, p j ∧ dist (c i) (c j) ∈ T := by
    intro p hp
    obtain ⟨j, -, hj, hjk⟩ := exists_dist_mem c hk i hp
    exact ⟨j, hj, ⟨j, rfl⟩, hjk⟩
  have hall : k ≤ {j | j ≠ i ∧ True}.ncard := by
    have h1 : {j | j ≠ i ∧ True} = ({i}ᶜ : Set ι) := by ext; simp
    have h2 := Set.ncard_add_ncard_compl ({i} : Set ι)
    rw [Set.ncard_singleton] at h2
    rw [h1]
    omega
  obtain ⟨j₀, -, hj₀⟩ := hST hall
  obtain ⟨t, ht, hmin⟩ := Set.exists_min_image T id ((Set.finite_range _).inter_of_left _)
    ⟨_, hj₀⟩
  have hleast : IsLeast S t := by
    refine ⟨ht.2, fun r hr => ?_⟩
    obtain ⟨j, hj, hjT⟩ := hST hr
    exact (hmin _ hjT).trans hj
  have : kthRadius c k i = t := hleast.csInf_eq
  rwa [this]

theorem kthRadius_nonneg (c : ι → X) (hk : 1 ≤ k) (i : ι) : 0 ≤ kthRadius c k i :=
  Real.sInf_nonneg fun _ hr => nonneg_of_mem c hk i hr

/-- Fewer than `k` other points lie in the interior of the ball with the `k`-th radius. -/
theorem ncard_dist_lt_kthRadius_lt (c : ι → X) (hk : 1 ≤ k) (i : ι) :
    {j | j ≠ i ∧ dist (c i) (c j) < kthRadius c k i}.ncard < k := by
  by_contra! h
  obtain ⟨j, -, hj, hjk⟩ := exists_dist_mem c hk i h
  exact hj.not_ge (csInf_le ⟨0, fun r hr => nonneg_of_mem c hk i hr⟩ hjk)

/-- The `k`-th radius of a point is positive if there are more than `k` points and at most `k`
indices, including `i`, belong to points at distance `0` of `c i`. -/
theorem kthRadius_pos (c : ι → X) (hk : 1 ≤ k) (hn : k < Nat.card ι) (i : ι)
    (hi : {j | dist (c i) (c j) = 0}.ncard ≤ k) : 0 < kthRadius c k i := by
  by_contra! h
  have h1 : k ≤ {j | j ≠ i ∧ dist (c i) (c j) ≤ kthRadius c k i}.ncard :=
    (isLeast_kthRadius c hk hn i).1
  have h2 : {j | j ≠ i ∧ dist (c i) (c j) ≤ kthRadius c k i} ⊂ {j | dist (c i) (c j) = 0} := by
    refine (Set.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, by simp, fun hj => hj.1 rfl⟩
    exact le_antisymm (hj.2.trans h) dist_nonneg
  exact absurd (Set.ncard_lt_ncard h2 (Set.toFinite _)) (by omega)

/-- For a constant family every two vertices of the closed sphere-of-influence graph are adjacent.
All degrees are then one less than the number of points. -/
theorem sphereOfInfluenceGraph_const (x : X) (hk : 1 ≤ k) :
    sphereOfInfluenceGraph (fun _ : ι => x) k = ⊤ := by
  ext i j
  rw [sphereOfInfluenceGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h => h.1, fun h => ⟨h, x, mem_closedBall_self (kthRadius_nonneg _ hk i),
    mem_closedBall_self (kthRadius_nonneg _ hk j)⟩⟩

/-! ### The auxiliary graph -/

/-- The auxiliary graph `H` of arXiv:1605.01872: `i` and `j` are adjacent if one of the points lies
in the interior of the ball around the other one. -/
def centerInBallGraph (c : ι → X) (k : ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ dist (c i) (c j) < max (kthRadius c k i) (kthRadius c k j)
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [dist_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Lemma 5 of arXiv:1605.01872: the auxiliary graph has a proper coloring with `k` colors. -/
theorem colorable_centerInBallGraph (c : ι → X) (hk : 1 ≤ k) :
    (centerInBallGraph c k).Colorable k := by
  classical
  have := Fintype.ofFinite ι
  refine TriangulatedSurfaces.colorable_of_forall_exists_degree _ hk (V := Finset.univ)
    (fun x _ _ => Finset.mem_univ x) fun W _ hW => ?_
  obtain ⟨v, hv, hmax⟩ := W.exists_max_image (kthRadius c k) hW
  refine ⟨v, hv, (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans_lt
    (ncard_dist_lt_kthRadius_lt c hk v)⟩
  rintro w ⟨hw, hvw⟩
  exact ⟨hvw.1.symm, hvw.2.trans_eq (max_eq_left (hmax w hw))⟩

theorem chromaticNumber_centerInBallGraph_le (c : ι → X) (hk : 1 ≤ k) :
    (centerInBallGraph c k).chromaticNumber ≤ k :=
  (colorable_centerInBallGraph c hk).chromaticNumber_le

end Metric

/-! ### Neighbors with larger radii -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a normed space two points are adjacent in the closed sphere-of-influence graph if and only if
their distance is at most the sum of the radii. -/
theorem sphereOfInfluenceGraph_adj_iff_norm [Finite ι] {c : ι → E} {k : ℕ} (hk : 1 ≤ k) {i j : ι} :
    (sphereOfInfluenceGraph c k).Adj i j ↔
      i ≠ j ∧ ‖c i - c j‖ ≤ kthRadius c k i + kthRadius c k j := by
  rw [sphereOfInfluenceGraph_adj, ← Set.not_disjoint_iff_nonempty_inter,
    disjoint_closedBall_closedBall_iff (kthRadius_nonneg c hk i) (kthRadius_nonneg c hk j),
    not_lt, dist_eq_norm]

variable [FiniteDimensional ℝ E]

/-- The packing estimate: let `s` be a set of neighbors of `i` such that all points of `s` have
distance at least `r = kthRadius c k i > 0` from `c i`, and such that any two of them have distance
at least the maximum of the radii, and this maximum is at least `r`. Then `s` has fewer than `ϑ(E)`
elements. -/
theorem card_lt_centeredPackingNumber {c : ι → E} {k : ℕ} {i : ι}
    (hr : 0 < kthRadius c k i) {s : Finset ι}
    (hadj : ∀ j ∈ s, (sphereOfInfluenceGraph c k).Adj i j)
    (hdist : ∀ j ∈ s, kthRadius c k i ≤ dist (c i) (c j))
    (hmax : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → kthRadius c k i ≤ max (kthRadius c k j) (kthRadius c k l))
    (hsep : ∀ j ∈ s, ∀ l ∈ s, j ≠ l →
      max (kthRadius c k j) (kthRadius c k l) ≤ dist (c j) (c l)) :
    s.card < centeredPackingNumber E := by
  classical
  set r := kthRadius c k i with hrdef
  let v : ι → E := fun j => r⁻¹ • (c j - c i)
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  have hv : ∀ j, ‖v j‖ = r⁻¹ * dist (c i) (c j) := fun j => by
    rw [norm_smul, Real.norm_of_nonneg hr'.le, dist_comm, dist_eq_norm]
  have hvv : ∀ j l, ‖v j - v l‖ = r⁻¹ * dist (c j) (c l) := fun j l => by
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr'.le, dist_eq_norm]
  have hone : r⁻¹ * r = 1 := inv_mul_cancel₀ hr.ne'
  have h0 : ∀ j ∈ s, 1 ≤ ‖radialProjection (v j)‖ := fun j hj => by
    refine one_le_norm_radialProjection ?_
    rw [hv, ← hone]
    exact mul_le_mul_of_nonneg_left (hdist j hj) hr'.le
  have hup : ∀ j ∈ s, ‖v j‖ ≤ r⁻¹ * kthRadius c k j + 1 := fun j hj => by
    have h1 := norm_le_add_of_closedBall_inter_nonempty (hadj j hj).2
    rw [← dist_eq_norm] at h1
    rw [hv, ← hone, ← mul_add, add_comm]
    exact mul_le_mul_of_nonneg_left h1 hr'.le
  have h1 : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → 1 ≤ ‖radialProjection (v j) - radialProjection (v l)‖ := by
    intro j hj l hl hjl
    refine one_le_norm_radialProjection_sub_of_le (l₁ := r⁻¹ * kthRadius c k j)
      (l₂ := r⁻¹ * kthRadius c k l) ?_ ?_ (hup j hj) (hup l hl)
    · rw [← mul_max_of_nonneg _ _ hr'.le, ← hone]
      exact mul_le_mul_of_nonneg_left (hmax j hj l hl hjl) hr'.le
    · rw [← mul_max_of_nonneg _ _ hr'.le, hvv]
      exact mul_le_mul_of_nonneg_left (hsep j hj l hl hjl) hr'.le
  have hinj : Set.InjOn (fun j => radialProjection (v j)) s := fun j hj l hl hjl => by
    by_contra hne
    have h2 := h1 j hj l hl hne
    rw [show radialProjection (v j) = radialProjection (v l) from hjl, sub_self, norm_zero] at h2
    exact absurd h2 (by norm_num)
  have hnot : (0 : E) ∉ s.image fun j => radialProjection (v j) := fun h => by
    obtain ⟨j, hj, hj0⟩ := Finset.mem_image.1 h
    have h2 := h0 j hj
    rw [show radialProjection (v j) = 0 from hj0, norm_zero] at h2
    exact absurd h2 (by norm_num)
  have hcard := card_le_centeredPackingNumber (E := E)
    (s := insert 0 (s.image fun j => radialProjection (v j))) (Finset.mem_insert_self _ _) ?_ ?_
  · rwa [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj] at hcard
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact norm_radialProjection_le _
  · intro x hx y hy hxy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd rfl hxy
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      rw [zero_sub, norm_neg]
      exact h0 j hj
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      rw [sub_zero]
      exact h0 j hj
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
      exact h1 j hj l hl fun h => hxy (by rw [h])

/-- The estimate behind the theorems on degrees and on edges. Let every point of the family `c`
occur at most `k` times. A set `s` of neighbors of `i`, at most one of which has a smaller radius
than `i`, has fewer than `ϑ(E) k` elements. -/
theorem card_neighbors_lt [Finite ι] {c : ι → E} {k : ℕ} (hk : 1 ≤ k)
    (hc : ∀ i, {j | c j = c i}.ncard ≤ k) {i : ι} {s : Finset ι}
    (hadj : ∀ j ∈ s, (sphereOfInfluenceGraph c k).Adj i j)
    (hmax : ∀ j ∈ s, ∀ l ∈ s, j ≠ l → kthRadius c k i ≤ max (kthRadius c k j) (kthRadius c k l)) :
    s.card < centeredPackingNumber E * k := by
  classical
  have := Fintype.ofFinite ι
  have hϑ := one_le_centeredPackingNumber E
  rcases le_or_gt (Nat.card ι) k with hn | hn
  · have h1 : s.card < Nat.card ι := by
      rw [Nat.card_eq_fintype_card]
      exact Finset.card_lt_univ_of_notMem (x := i) fun hi => (hadj i hi).1 rfl
    exact h1.trans_le (hn.trans (Nat.le_mul_of_pos_left k hϑ))
  have hr : 0 < kthRadius c k i := by
    refine kthRadius_pos c hk hn i ?_
    simpa only [dist_eq_zero, eq_comm] using hc i
  obtain ⟨C⟩ := colorable_centerInBallGraph c hk
  let r := kthRadius c k i
  have hin : (s.filter fun j => dist (c i) (c j) < r).card < k := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)).trans_lt
      (ncard_dist_lt_kthRadius_lt c hk i)
    obtain ⟨hj, hjr⟩ := Finset.mem_filter.1 hj
    exact ⟨(hadj j hj).1.symm, hjr⟩
  have hout : (s.filter fun j => ¬ dist (c i) (c j) < r).card ≤
      (centeredPackingNumber E - 1) * k := by
    have h1 := Finset.card_le_mul_card_image_of_maps_to
      (s := s.filter fun j => ¬ dist (c i) (c j) < r) (t := Finset.univ) (f := C)
      (fun _ _ => Finset.mem_univ _) (centeredPackingNumber E - 1) fun a _ => ?_
    · rwa [Finset.card_univ, Fintype.card_fin] at h1
    · refine Nat.le_sub_one_of_lt (card_lt_centeredPackingNumber hr ?_ ?_ ?_ ?_)
      · intro j hj
        exact hadj j (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1
      · intro j hj
        exact not_lt.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).2
      · intro j hj l hl
        exact hmax j (Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1 l
          (Finset.mem_filter.1 (Finset.mem_filter.1 hl).1).1
      · intro j hj l hl hjl
        by_contra! hlt
        exact C.valid (show (centerInBallGraph c k).Adj j l from ⟨hjl, hlt⟩)
          ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hl).2.symm)
  have hsum := Finset.card_filter_add_card_filter_not (s := s) fun j => dist (c i) (c j) < r
  have hmul : (centeredPackingNumber E - 1) * k + k = centeredPackingNumber E * k := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hϑ]
  omega

/-! ### Vertices of small degree -/

section Degrees

variable [Fintype ι] {c : ι → E} {k : ℕ} [DecidableRel (sphereOfInfluenceGraph c k).Adj]

variable (E) in
/-- The second inequality in Theorem 3 of arXiv:1605.01872: `ϑ(E) k ≤ 5 ^ d k`. -/
theorem centeredPackingNumber_mul_le (k : ℕ) :
    centeredPackingNumber E * k ≤ 5 ^ finrank ℝ E * k :=
  Nat.mul_le_mul_right k (centeredPackingNumber_le_five_pow E)

/-- A vertex such that at most one other vertex has a smaller radius has degree less than
`ϑ(E) k`. -/
private theorem degree_lt (hk : 1 ≤ k) (hc : ∀ i, {j | c j = c i}.ncard ≤ k) {i : ι}
    (h : ∀ j l, j ≠ i → l ≠ i → j ≠ l →
      kthRadius c k i ≤ max (kthRadius c k j) (kthRadius c k l)) :
    (sphereOfInfluenceGraph c k).degree i < centeredPackingNumber E * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_neighbors_lt hk hc (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).1 hj)
    fun j hj l hl => h j l ?_ ?_
  · exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hj).1.symm
  · exact ((SimpleGraph.mem_neighborFinset _ _ _).1 hl).1.symm

/-- Theorem 3 of arXiv:1605.01872 for families with repetitions: if every point occurs at most `k`
times in a family of at least two points, then the `k`-th closed sphere-of-influence graph has two
vertices of degree smaller than `ϑ(E) k`. -/
theorem exists_two_degree_lt_of_multiplicity_le [Nontrivial ι] (hk : 1 ≤ k)
    (hc : ∀ i, {j | c j = c i}.ncard ≤ k) :
    ∃ i j, i ≠ j ∧ (sphereOfInfluenceGraph c k).degree i < centeredPackingNumber E * k ∧
      (sphereOfInfluenceGraph c k).degree j < centeredPackingNumber E * k := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (kthRadius c k) Finset.univ_nonempty
  have hne : (Finset.univ.erase i).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
  obtain ⟨j, hj, hj'⟩ := (Finset.univ.erase i).exists_min_image (kthRadius c k) hne
  refine ⟨i, j, (Finset.ne_of_mem_erase hj).symm, degree_lt hk hc fun a b _ _ _ => ?_,
    degree_lt hk hc fun a b _ _ hab => ?_⟩
  · exact (hi a (Finset.mem_univ a)).trans (le_max_left _ _)
  · rcases eq_or_ne a i with rfl | ha
    · exact (hj' b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)).trans (le_max_right _ _)
    · exact (hj' a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)).trans (le_max_left _ _)

/-- **Theorem 3 of arXiv:1605.01872** (Naszódi, Pach and Swanepoel): the `k`-th closed
sphere-of-influence graph of at least two distinct points in a normed space `E` of dimension `d` has
two vertices of degree smaller than `ϑ(E) k`, and `ϑ(E) k ≤ 5 ^ d k`. -/
theorem exists_two_degree_lt [Nontrivial ι] (hk : 1 ≤ k) (hc : Function.Injective c) :
    (∃ i j, i ≠ j ∧ (sphereOfInfluenceGraph c k).degree i < centeredPackingNumber E * k ∧
      (sphereOfInfluenceGraph c k).degree j < centeredPackingNumber E * k) ∧
      centeredPackingNumber E * k ≤ 5 ^ finrank ℝ E * k :=
  ⟨exists_two_degree_lt_of_multiplicity_le hk (multiplicity_le_of_injective hk hc),
    centeredPackingNumber_mul_le E k⟩

/-- The `k`-th closed sphere-of-influence graph of a nonempty finite set of points in a normed space
`E` has a vertex of degree smaller than `ϑ(E) k`. -/
theorem exists_degree_lt [Nonempty ι] (hk : 1 ≤ k) (hc : Function.Injective c) :
    ∃ i, (sphereOfInfluenceGraph c k).degree i < centeredPackingNumber E * k := by
  obtain ⟨i, -, hi⟩ := Finset.univ.exists_min_image (kthRadius c k) Finset.univ_nonempty
  exact ⟨i, degree_lt hk (multiplicity_le_of_injective hk hc) fun a b _ _ _ =>
    (hi a (Finset.mem_univ a)).trans (le_max_left _ _)⟩

/-- The main result of arXiv:1605.01872 as stated in the abstract: the `k`-th closed
sphere-of-influence graph of a nonempty finite set of points in a normed space of dimension `d` has
a vertex of degree smaller than `5 ^ d k`. -/
theorem exists_degree_lt_five_pow_mul [Nonempty ι] (hk : 1 ≤ k) (hc : Function.Injective c) :
    ∃ i, (sphereOfInfluenceGraph c k).degree i < 5 ^ finrank ℝ E * k := by
  obtain ⟨i, hi⟩ := exists_degree_lt (c := c) hk hc
  exact ⟨i, hi.trans_le (centeredPackingNumber_mul_le E k)⟩

/-- The theorem of **Füredi and Loeb**, the case `k = 1`: the closed sphere-of-influence graph of a
nonempty finite set of points in a normed space `E` of dimension `d` has a vertex of degree smaller
than `ϑ(E)`, and `ϑ(E) ≤ 5 ^ d`. -/
theorem exists_degree_lt_centeredPackingNumber [Nonempty ι]
    [DecidableRel (sphereOfInfluenceGraph c 1).Adj] (hc : Function.Injective c) :
    (∃ i, (sphereOfInfluenceGraph c 1).degree i < centeredPackingNumber E) ∧
      centeredPackingNumber E ≤ 5 ^ finrank ℝ E := by
  refine ⟨?_, centeredPackingNumber_le_five_pow E⟩
  simpa only [mul_one] using exists_degree_lt (c := c) le_rfl hc

/-! ### The number of edges -/

/-- Corollary 4 of arXiv:1605.01872 for families with repetitions: if every point occurs at most `k`
times in a family of `n` points, then the `k`-th closed sphere-of-influence graph has at most
`(ϑ(E) k - 1) n` edges. Every edge is counted at an end point with the smaller radius. -/
theorem card_edgeFinset_le_of_multiplicity_le (hk : 1 ≤ k)
    (hc : ∀ i, {j | c j = c i}.ncard ≤ k) :
    (sphereOfInfluenceGraph c k).edgeFinset.card ≤
      (centeredPackingNumber E * k - 1) * Fintype.card ι := by
  classical
  let N : ι → Finset ι := fun i => Finset.univ.filter fun j =>
    (sphereOfInfluenceGraph c k).Adj i j ∧ kthRadius c k i ≤ kthRadius c k j
  have hN : ∀ i, (N i).card ≤ centeredPackingNumber E * k - 1 := fun i => by
    refine Nat.le_sub_one_of_lt (card_neighbors_lt hk hc (i := i) (fun j hj => ?_)
      fun j hj l _ _ => ?_)
    · exact (Finset.mem_filter.1 hj).2.1
    · exact (Finset.mem_filter.1 hj).2.2.trans (le_max_left _ _)
  have hsub : (sphereOfInfluenceGraph c k).edgeFinset ⊆
      Finset.univ.biUnion fun i => (N i).image fun j => s(i, j) := by
    intro e he
    induction e with
    | _ i j =>
      have hij : (sphereOfInfluenceGraph c k).Adj i j := by simpa using he
      rcases le_total (kthRadius c k i) (kthRadius c k j) with h | h
      · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hij, h⟩, rfl⟩⟩
      · exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image.2
          ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hij.symm, h⟩, Sym2.eq_swap⟩⟩
  calc (sphereOfInfluenceGraph c k).edgeFinset.card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ Finset.univ.card * (centeredPackingNumber E * k - 1) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ => Finset.card_image_le.trans (hN i)
    _ = _ := by rw [Finset.card_univ, mul_comm]

/-- **Corollary 4 of arXiv:1605.01872**: the `k`-th closed sphere-of-influence graph of `n` distinct
points in a normed space `E` of dimension `d` has at most `(ϑ(E) k - 1) n` edges, and
`(ϑ(E) k - 1) n ≤ (5 ^ d k - 1) n`. -/
theorem card_edgeFinset_le (hk : 1 ≤ k) (hc : Function.Injective c) :
    (sphereOfInfluenceGraph c k).edgeFinset.card ≤
        (centeredPackingNumber E * k - 1) * Fintype.card ι ∧
      (centeredPackingNumber E * k - 1) * Fintype.card ι ≤
        (5 ^ finrank ℝ E * k - 1) * Fintype.card ι :=
  ⟨card_edgeFinset_le_of_multiplicity_le hk (multiplicity_le_of_injective hk hc),
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (centeredPackingNumber_mul_le E k) 1)⟩

end Degrees

end TopComb.SphereOfInfluence
