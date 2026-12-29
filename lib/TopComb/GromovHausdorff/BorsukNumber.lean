module

public import TopComb.BorsukPartition.Number
public import TopComb.GromovHausdorff.Simplex
public import Mathlib.Order.Setoid.Partition
import TopComb.MetricConvergence.GromovHausdorffDistance

/-!
# The Gromov–Hausdorff distance and Borsuk numbers

The *Borsuk number* of a bounded metric space `X` is the smallest cardinal number `m` such that `X`
can be partitioned into `m` nonempty sets of strictly smaller diameter. Here the diameters of the
parts are at most `diam X - ε` for one `ε > 0`.

* `TopComb.HasSmallerPartition X m`: there is a partition of `X` into `m` nonempty sets of strictly
  smaller diameter.
* `TopComb.borsukCardinal X`: the Borsuk number of `X`, a cardinal number.
  `TopComb.hasSmallerPartition_iff_borsukCardinal_le` describes all numbers of parts, and
  `TopComb.borsukNumber_univ` compares it with `TopComb.BorsukPartition.borsukNumber`.
* `TopComb.hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt`: for `2 ≤ m ≤ #X` and
  `0 < l < diam X`, the space `X` has a partition into `m` sets of strictly smaller diameter if and
  only if `2 d_GH(lΔ_m, X) < diam X`, where `lΔ_m` has `m` points at distance `l`; otherwise
  `2 d_GH(lΔ_m, X) = diam X` (`TopComb.two_mul_correspondenceEGHDist_simplex_eq_diam`).
* `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal`: if `#X` is smaller than
  the Borsuk number of `Y` and `diam X ≤ diam Y`, then `2 d_GH(X, Y) = diam Y`.
* `TopComb.IsMetricSimplex.borsukCardinal_eq`: the Borsuk number of a simplex is its cardinality.
* `TopComb.two_mul_correspondenceEGHDist_eq_of_card_lt_simplex`,
  `TopComb.two_mul_correspondenceEGHDist_eq_diam_of_simplex`: two consequences.

The spaces are bounded metric spaces, not necessarily compact, and the distance is
`Metric.correspondenceEGHDist`, half the infimum of the distortions of the correspondences. On
nonempty compact spaces it is `GromovHausdorff.ghDist`, and
`TopComb.two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal` is the main theorem for this distance.

## References

* A. O. Ivanov, A. A. Tuzhilin, *Calculating Gromov-Hausdorff Distance by means of Borsuk Number*,
  arXiv:2203.04030.
-/

@[expose] public section

open Metric Set Cardinal ENNReal

namespace TopComb

universe u v w

section BorsukCardinal

variable (X : Type u) [MetricSpace X]

/-- The space `X` can be partitioned into `m` nonempty sets of *strictly smaller diameter*: there is
`ε > 0` such that every part has diameter at most `diam X - ε` (arXiv:2203.04030, Section 3). -/
def HasSmallerPartition (m : Cardinal.{u}) : Prop :=
  ∃ D : PartitionsInto X m, ∃ ε > 0, ∀ s ∈ D.1.classes, diam s ≤ diam (univ : Set X) - ε

/-- The **Borsuk number** of a bounded metric space `X` with at least two points: the smallest
cardinal number `m` such that `X` can be partitioned into `m` sets of strictly smaller diameter
(arXiv:2203.04030, Section 3). For a one-point space there is no such partition, and the value
is `0`. -/
noncomputable def borsukCardinal : Cardinal.{u} := sInf {m | HasSmallerPartition X m}

variable {X} [BoundedSpace X] {m n : Cardinal.{u}}

theorem dist_le_diam_univ (x x' : X) : dist x x' ≤ diam (univ : Set X) :=
  dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)

theorem diam_univ_pos [Nontrivial X] : 0 < diam (univ : Set X) := by
  obtain ⟨x, x', h⟩ := exists_pair_ne X
  exact (dist_pos.2 h).trans_le (dist_le_diam_univ x x')

/-- The parts have strictly smaller diameter if and only if the supremum of their diameters is
smaller than the diameter of the space. -/
theorem hasSmallerPartition_iff_exists_partitionDiam_lt [Nonempty X] :
    HasSmallerPartition X m ↔
      ∃ D : PartitionsInto X m, partitionDiam D.1 < diam (univ : Set X) := by
  refine exists_congr fun D ↦ ⟨fun ⟨ε, hε, h⟩ ↦ ?_, fun h ↦ ⟨_, sub_pos.2 h, ?_⟩⟩
  · have hnn : 0 ≤ diam (univ : Set X) - ε :=
      diam_nonneg.trans (h _ (D.1.mem_classes (Classical.arbitrary X)))
    refine (partitionDiam_le hnn fun x x' hx ↦ ?_).trans_lt (sub_lt_self _ hε)
    exact (dist_le_diam_of_mem (Bornology.IsBounded.all _) (s := {y | D.1 y x'}) hx
      (D.1.refl' x')).trans (h _ (D.1.mem_classes x'))
  · rintro _ ⟨y, rfl⟩
    exact (diam_le_of_forall_dist_le (partitionDiam_nonneg _) fun x hx x' hx' ↦
      dist_le_partitionDiam _ (D.1.trans' hx (D.1.symm' hx'))).trans_eq
        (_root_.sub_sub_cancel _ _).symm

/-- A map to a set with `m` elements, with distances of points with equal images bounded by a number
smaller than the diameter, gives a partition into at most `m` sets of strictly smaller diameter. -/
theorem lift_borsukCardinal_le_of_forall_dist_le [Nonempty X] {S : Type v} (f : X → S) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδX : δ < diam (univ : Set X)) (hf : ∀ x x', f x = f x' → dist x x' ≤ δ) :
    lift.{v} (borsukCardinal X) ≤ lift.{u} #S := by
  have h : HasSmallerPartition X #(Quotient (Setoid.ker f)) :=
    hasSmallerPartition_iff_exists_partitionDiam_lt.2
      ⟨⟨_, rfl⟩, (partitionDiam_le hδ hf).trans_lt hδX⟩
  exact (lift_le.2 (csInf_le' h)).trans
    (lift_mk_le_lift_mk_of_injective (Setoid.kerLift_injective f))

/-- The Borsuk number is at most the number of points. -/
theorem borsukCardinal_le_mk [Nontrivial X] : borsukCardinal X ≤ #X := by
  simpa using lift_borsukCardinal_le_of_forall_dist_le (X := X) id le_rfl diam_univ_pos
    fun x x' h ↦ (dist_eq_zero.2 h).le

/-- A space with at least two points has a partition with the smallest number of parts. -/
theorem hasSmallerPartition_borsukCardinal [Nontrivial X] :
    HasSmallerPartition X (borsukCardinal X) := by
  refine csInf_mem (s := {m | HasSmallerPartition X m}) ⟨#X,
    hasSmallerPartition_iff_exists_partitionDiam_lt.2 ⟨⟨Setoid.ker id, mk_congr
      (Setoid.quotientKerEquivOfSurjective _ Function.surjective_id)⟩, ?_⟩⟩
  exact (partitionDiam_le le_rfl fun x x' h ↦ (dist_eq_zero.2 h).le).trans_lt diam_univ_pos

/-- A partition into sets of strictly smaller diameter can be refined to one with any larger
number of parts, up to the number of points. -/
theorem HasSmallerPartition.mono [Nonempty X] (h : HasSmallerPartition X m) (hmn : m ≤ n)
    (hn : n ≤ #X) : HasSmallerPartition X n := by
  rw [hasSmallerPartition_iff_exists_partitionDiam_lt] at h ⊢
  obtain ⟨⟨D, rfl⟩, hD⟩ := h
  induction n using Cardinal.inductionOn with | _ S
  obtain ⟨⟨i, hi⟩⟩ := hmn
  obtain ⟨φ, hφ, hφf⟩ := exists_surjective_refining hn fun x ↦ i (Quotient.mk D x)
  refine ⟨⟨Setoid.ker φ, mk_congr (Setoid.quotientKerEquivOfSurjective φ hφ)⟩,
    (partitionDiam_le (partitionDiam_nonneg D) fun x x' hx ↦ ?_).trans_lt hD⟩
  exact dist_le_partitionDiam D (Quotient.exact (hi (hφf x x' hx)))

/-- A space `X` with at least two points can be partitioned into `m ≤ #X` sets of strictly smaller
diameter if and only if `m` is at least the Borsuk number. -/
theorem hasSmallerPartition_iff_borsukCardinal_le [Nontrivial X] (hm : m ≤ #X) :
    HasSmallerPartition X m ↔ borsukCardinal X ≤ m :=
  ⟨fun h ↦ csInf_le' h, fun h ↦ hasSmallerPartition_borsukCardinal.mono h hm⟩

/-- Comparison with the partitions of `TopComb.BorsukPartition`, in which parts can be empty. -/
theorem isPartitionedIntoSmaller_univ_iff [Nontrivial X] {k : ℕ} :
    BorsukPartition.IsPartitionedIntoSmaller (univ : Set X) k ↔ borsukCardinal X ≤ k := by
  constructor
  · rintro ⟨P, hP, -, hd⟩
    have : ∀ x, ∃ i, x ∈ P i := fun x ↦ mem_iUnion.1 (hP ▸ mem_univ x)
    choose f hf using this
    have : Nonempty (Fin k) := ⟨f (Classical.arbitrary X)⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ diam (P i)
    have := lift_borsukCardinal_le_of_forall_dist_le f diam_nonneg (hd i) fun x x' h ↦
      (dist_le_diam_of_mem (Bornology.IsBounded.all _) (hf x) (h ▸ hf x')).trans (hi (f x))
    simpa using this
  · intro h
    obtain ⟨⟨D, hD⟩, hlt⟩ := hasSmallerPartition_iff_exists_partitionDiam_lt.1
      (hasSmallerPartition_borsukCardinal (X := X))
    have h' : lift.{0} #(Quotient D) ≤ lift.{u} #(Fin k) := by simpa [hD] using h
    obtain ⟨⟨e, he⟩⟩ := lift_mk_le'.1 h'
    refine ⟨fun i ↦ {x | e (Quotient.mk D x) = i}, ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · exact eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨_, rfl⟩
    · exact disjoint_left.2 fun x hx hx' ↦ hij (hx.symm.trans hx')
    · refine (diam_le_of_forall_dist_le (partitionDiam_nonneg D) fun x hx x' hx' ↦ ?_).trans_lt hlt
      exact dist_le_partitionDiam D (Quotient.exact (he (hx.trans hx'.symm)))

/-- The natural number `TopComb.BorsukPartition.borsukNumber` of a bounded space with at least two
points is the Borsuk number, with the value `0` for infinite Borsuk numbers. -/
theorem borsukNumber_univ [Nontrivial X] :
    BorsukPartition.borsukNumber (univ : Set X) = toNat (borsukCardinal X) := by
  simp only [BorsukPartition.borsukNumber, isPartitionedIntoSmaller_univ_iff]
  rcases lt_or_ge (borsukCardinal X) ℵ₀ with h | h
  · obtain ⟨k, hk⟩ := lt_aleph0.1 h
    simp only [hk, Nat.cast_le, toNat_natCast]
    exact le_antisymm (Nat.sInf_le (le_refl k)) (le_csInf ⟨k, le_refl k⟩ fun _ h ↦ h)
  · rw [toNat_apply_of_aleph0_le h, Nat.sInf_eq_zero]
    exact .inr (eq_empty_of_forall_notMem fun k hk ↦ (h.trans hk).not_gt (natCast_lt_aleph0))

end BorsukCardinal

section Simplex

/-- For every set and every `l > 0` there is a simplex with distance `l` on this set. -/
theorem exists_isMetricSimplex (S : Type*) {l : ℝ} (hl : 0 < l) :
    ∃ _ : MetricSpace S, IsMetricSimplex l S := by
  classical
  refine ⟨{ dist := fun x y ↦ if x = y then 0 else l
            dist_self := fun x ↦ ite_eq_left rfl
            dist_comm := fun x y ↦ by simp only [eq_comm]
            dist_triangle := fun x y z ↦ ?_
            eq_of_dist_eq_zero := fun {x y} h ↦ by_contra fun hne ↦ ?_ },
    fun x y h ↦ ite_eq_right h⟩
  · by_cases hxy : x = y
    · simp [hxy]
    · have : (if x = z then 0 else l) ≤ l := by split_ifs <;> linarith
      have : 0 ≤ if y = z then 0 else l := by split_ifs <;> linarith
      simp only [ite_eq_right hxy]
      linarith
  · change (if x = y then 0 else l) = 0 at h
    rw [ite_eq_right hne] at h
    exact hl.ne' h

variable {Y : Type v} [MetricSpace Y] {l : ℝ}

theorem IsMetricSimplex.pos [Nontrivial Y] (hY : IsMetricSimplex l Y) : 0 < l := by
  obtain ⟨y, y', h⟩ := exists_pair_ne Y
  exact hY h ▸ dist_pos.2 h

theorem IsMetricSimplex.boundedSpace (hY : IsMetricSimplex l Y) : BoundedSpace Y :=
  ⟨isBounded_iff.2 ⟨max l 0, fun y _ y' _ ↦ by
    rcases eq_or_ne y y' with rfl | h
    · simp
    · simp [hY h]⟩⟩

theorem IsMetricSimplex.diam_univ [Nontrivial Y] (hY : IsMetricSimplex l Y) :
    diam (univ : Set Y) = l := by
  have := hY.boundedSpace
  obtain ⟨y, y', h⟩ := exists_pair_ne Y
  exact le_antisymm (diam_le_of_forall_dist_le hY.pos.le fun _ _ _ _ ↦ hY.dist_le hY.pos.le _ _)
    (hY h ▸ dist_le_diam_univ y y')

/-- The Borsuk number of a simplex is the number of its points (arXiv:2203.04030, Section 4). -/
theorem IsMetricSimplex.borsukCardinal_eq [Nontrivial Y] (hY : IsMetricSimplex l Y) :
    borsukCardinal Y = #Y := by
  have := hY.boundedSpace
  refine borsukCardinal_le_mk.antisymm ?_
  obtain ⟨⟨D, hD⟩, hlt⟩ :=
    hasSmallerPartition_iff_exists_partitionDiam_lt.1 (hasSmallerPartition_borsukCardinal (X := Y))
  rw [← hD]
  refine mk_le_of_injective (f := Quotient.mk D) fun y y' h ↦ by_contra fun hne ↦ ?_
  have := dist_le_partitionDiam D (Quotient.exact h)
  rw [hY hne] at this
  exact (this.trans_lt hlt).ne hY.diam_univ.symm

end Simplex

section Distance

/-- `2 d_GH(X, Y) ≤ diam Y` for bounded spaces with `diam X ≤ diam Y`. -/
theorem two_mul_correspondenceEGHDist_le_diam {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] [BoundedSpace X] [BoundedSpace Y] [Nonempty X] [Nonempty Y]
    (h : diam (univ : Set X) ≤ diam (univ : Set Y)) :
    2 * correspondenceEGHDist X Y ≤ ENNReal.ofReal (diam (univ : Set Y)) := by
  refine (mul_le_mul_right MetricConvergence.correspondenceEGHDist_le_max_diam 2).trans_eq ?_
  rw [max_eq_right h, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    mul_div_cancel₀ _ two_ne_zero]

section Simplex

variable {X Δ : Type u} [MetricSpace X] [MetricSpace Δ] [BoundedSpace X] {l : ℝ}

/-- **Partitions into parts of smaller diameter and distances to simplexes** (arXiv:2203.04030,
Theorem 3.1). Let `X` be a bounded metric space, `m` a cardinal number with `2 ≤ m ≤ #X`, and
`0 < l < diam X`. Then `X` can be partitioned into `m` subsets of strictly smaller diameter if and
only if `2 d_GH(lΔ_m, X) < diam X`. Here `lΔ_m` is any metric space with `m` points and all nonzero
distances equal to `l`. -/
theorem hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt {m : Cardinal.{u}} (hm : 2 ≤ m)
    (hmX : m ≤ #X) (hl : 0 < l) (hlX : l < diam (univ : Set X)) (hΔ : IsMetricSimplex l Δ)
    (hmΔ : #Δ = m) :
    HasSmallerPartition X m ↔
      2 * correspondenceEGHDist Δ X < ENNReal.ofReal (diam (univ : Set X)) := by
  subst hmΔ
  have : Nontrivial Δ := one_lt_iff_nontrivial.1 (Cardinal.one_lt_two.trans_le hm)
  have : Nonempty X := mk_ne_zero_iff.1 ((zero_lt_two.trans_le (hm.trans hmX)).ne')
  have hpos := hl.trans hlX
  rw [hasSmallerPartition_iff_exists_partitionDiam_lt, two_mul_correspondenceEGHDist_simplex hl hΔ
    hmX, ENNReal.ofReal_lt_ofReal_iff hpos]
  constructor
  · rintro ⟨D, hD⟩
    refine (ciInf_le ⟨0, forall_mem_range.2 fun D ↦ ?_⟩ D).trans_lt
      (max_lt (max_lt hD ?_) (sub_lt_self _ hl))
    · exact (partitionDiam_nonneg D.1).trans ((le_max_left _ _).trans (le_max_left _ _))
    · linarith [partitionGap_nonneg D.1]
  · intro h
    by_contra! hD
    rcases isEmpty_or_nonempty (PartitionsInto X #Δ) with he | he
    · obtain ⟨⟨i, hi⟩⟩ := hmX
      exact he.false ⟨_, mk_congr (Setoid.quotientKerEquivOfSurjective _
        (Function.invFun_surjective hi))⟩
    · exact h.not_ge (le_ciInf fun D ↦
        (hD D).trans ((le_max_left _ _).trans (le_max_left _ _)))

/-- The second part of Theorem 3.1 of arXiv:2203.04030: if `X` can not be partitioned into `m`
subsets of strictly smaller diameter, where `2 ≤ m ≤ #X` and `0 < l < diam X`, then
`2 d_GH(lΔ_m, X) = diam X`. -/
theorem two_mul_correspondenceEGHDist_simplex_eq_diam {m : Cardinal.{u}} (hm : 2 ≤ m)
    (hmX : m ≤ #X) (hl : 0 < l) (hlX : l < diam (univ : Set X)) (hΔ : IsMetricSimplex l Δ)
    (hmΔ : #Δ = m) (h : ¬HasSmallerPartition X m) :
    2 * correspondenceEGHDist Δ X = ENNReal.ofReal (diam (univ : Set X)) := by
  have hge := not_lt.1 (h ∘ (hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt hm hmX hl hlX
    hΔ hmΔ).2)
  subst hmΔ
  have : Nontrivial Δ := one_lt_iff_nontrivial.1 (Cardinal.one_lt_two.trans_le hm)
  have : Nonempty X := mk_ne_zero_iff.1 ((zero_lt_two.trans_le (hm.trans hmX)).ne')
  have := hΔ.boundedSpace
  exact (two_mul_correspondenceEGHDist_le_diam (hΔ.diam_univ.trans_le hlX.le)).antisymm hge

end Simplex

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

/-- **The Gromov–Hausdorff distance to a space with a large Borsuk number** (arXiv:2203.04030,
Theorem 4.1): if `X` and `Y` are bounded, `#X < β(Y)` and `diam X ≤ diam Y`, then
`2 d_GH(X, Y) = diam Y`. -/
theorem two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal [BoundedSpace X]
    [BoundedSpace Y] [Nonempty X] (hXY : lift.{v} #X < lift.{u} (borsukCardinal Y))
    (hdiam : diam (univ : Set X) ≤ diam (univ : Set Y)) :
    2 * correspondenceEGHDist X Y = ENNReal.ofReal (diam (univ : Set Y)) := by
  rcases subsingleton_or_nontrivial Y with hY | hY
  · -- A space with at most one point has no partition into sets of smaller diameter, except for
    -- the empty partition of the empty space.
    refine absurd hXY (not_lt.2 ?_)
    suffices borsukCardinal Y = 0 by simp [this]
    rcases isEmpty_or_nonempty Y with hY' | hY'
    · refine le_antisymm (csInf_le' ⟨⟨⊥, by simp⟩, 1, one_pos, ?_⟩) zero_le
      rintro _ ⟨y, -⟩
      exact hY'.elim y
    · refine sInf_eq_zero_iff.2 (.inl (eq_empty_of_forall_notMem fun m hm ↦ ?_))
      obtain ⟨D, hD⟩ := hasSmallerPartition_iff_exists_partitionDiam_lt.1 hm
      rw [diam_subsingleton subsingleton_univ] at hD
      exact hD.not_ge (partitionDiam_nonneg _)
  refine (two_mul_correspondenceEGHDist_le_diam hdiam).antisymm (not_lt.1 fun h ↦ ?_)
  rw [correspondenceEGHDist_def, ENNReal.mul_div_cancel two_ne_zero ofNat_ne_top] at h
  simp only [iInf_lt_iff] at h
  obtain ⟨R, hR, h⟩ := h
  have hfin := edistortion_ne_top_of_boundedSpace R
  rw [← ofReal_distortion hfin, ENNReal.ofReal_lt_ofReal_iff diam_univ_pos] at h
  choose f hf using hR.2
  refine hXY.not_ge (lift_borsukCardinal_le_of_forall_dist_le f (distortion_nonneg R) h
    fun y y' hy ↦ ?_)
  have := abs_dist_sub_le_distortion hfin (hf y) (hf y')
  rwa [hy, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at this

/-- Theorem 4.1 of arXiv:2203.04030 for compact spaces, with the distance
`GromovHausdorff.ghDist`. -/
theorem two_mul_ghDist_eq_diam_of_card_lt_borsukCardinal [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] (hXY : lift.{v} #X < lift.{u} (borsukCardinal Y))
    (hdiam : diam (univ : Set X) ≤ diam (univ : Set Y)) :
    2 * GromovHausdorff.ghDist X Y = diam (univ : Set Y) := by
  have := two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal hXY hdiam
  rw [GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]
  simpa [ENNReal.toReal_ofReal diam_nonneg] using congrArg ENNReal.toReal this

/-- The distance of a bounded metric space `X` to a simplex with more points and with distance
`l ≥ diam X` is `l / 2` (arXiv:2203.04030, Corollary 4.2, with the factor `2` of the definition of
the distance). The space `Y` is the simplex `lΔ_m` with `m > #X`. -/
theorem two_mul_correspondenceEGHDist_eq_of_card_lt_simplex [BoundedSpace X] [Nonempty X] {l : ℝ}
    (hY : IsMetricSimplex l Y) (hl : diam (univ : Set X) ≤ l) (hXY : lift.{v} #X < lift.{u} #Y) :
    2 * correspondenceEGHDist X Y = ENNReal.ofReal l := by
  have : Nontrivial Y := by
    rw [← one_lt_iff_nontrivial, ← lift_lt.{v, u}, lift_one]
    exact (Cardinal.one_le_iff_ne_zero.2 (by simp)).trans_lt hXY
  have := hY.boundedSpace
  rw [← hY.diam_univ] at hl ⊢
  exact two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal
    (by rwa [hY.borsukCardinal_eq]) hl

/-- Corollary 4.6 of arXiv:2203.04030. Let `X` and `Y` be bounded metric spaces with
`diam X ≤ diam Y`. If `2 d_GH(lΔ_m, Y) = diam Y` for some `0 < l < diam Y` and some cardinal number
`m` with `#X < m ≤ #Y`, then `2 d_GH(X, Y) = diam Y`. -/
theorem two_mul_correspondenceEGHDist_eq_diam_of_simplex {Δ : Type v} [MetricSpace Δ]
    [BoundedSpace X] [BoundedSpace Y] [Nonempty X]
    (hdiam : diam (univ : Set X) ≤ diam (univ : Set Y)) {l : ℝ} (hl : 0 < l)
    (hlY : l < diam (univ : Set Y)) (hΔ : IsMetricSimplex l Δ) {m : Cardinal.{v}} (hmΔ : #Δ = m)
    (hXm : lift.{v} #X < lift.{u} m) (hmY : m ≤ #Y)
    (h : 2 * correspondenceEGHDist Δ Y = ENNReal.ofReal (diam (univ : Set Y))) :
    2 * correspondenceEGHDist X Y = ENNReal.ofReal (diam (univ : Set Y)) := by
  have h1 : 1 < m := by
    rw [← lift_lt.{v, u}, lift_one]
    exact (Cardinal.one_le_iff_ne_zero.2 (by simp)).trans_lt hXm
  have : Nontrivial Y := one_lt_iff_nontrivial.1 (h1.trans_le hmY)
  refine two_mul_correspondenceEGHDist_eq_diam_of_card_lt_borsukCardinal
    (hXm.trans_le (lift_le.2 ?_)) hdiam
  refine le_of_not_ge fun hle ↦ h.not_lt ?_
  exact (hasSmallerPartition_iff_two_mul_correspondenceEGHDist_lt (two_le_iff_one_lt.2 h1) hmY hl
    hlY hΔ hmΔ).1 ((hasSmallerPartition_iff_borsukCardinal_le hmY).2 hle)

end Distance

end TopComb
