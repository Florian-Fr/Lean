module

public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The Gromov–Hausdorff distance to a simplex

A *simplex* is a metric space all of whose nonzero distances are equal. This module computes the
distance of a bounded metric space `X` to a simplex `Y` with distances `l > 0`, for every
cardinality of `Y`.

* `TopComb.IsMetricSimplex`: all nonzero distances of `Y` are equal to `l`.
* `TopComb.PartitionsInto X m`: the partitions of `X` into `m` nonempty sets, as equivalence
  relations with `m` classes; `TopComb.partitionDiam D` is the supremum of the diameters of the
  classes of `D`, and `TopComb.partitionGap D` the infimum of the distances between points of
  different classes.
* `TopComb.two_mul_correspondenceEGHDist_simplex`: if `2 ≤ #Y ≤ #X`, then
  `2 d_GH(Y, X) = inf_D max {diam D, l - α(D), diam X - l}` over the partitions `D` of `X` into `#Y`
  sets, with `α(D)` the gap.
* `TopComb.two_mul_correspondenceEGHDist_simplex_of_card_lt`: if `#X < #Y`, then
  `2 d_GH(Y, X) = max {l, diam X - l}`.
* `TopComb.two_mul_correspondenceEGHDist_of_unique`: `2 d_GH(Y, X) = diam X` for a one-point space.
* `TopComb.two_mul_correspondenceEGHDist_simplex_extreme`: the first formula with the infimum over
  the extreme points of the closure of the set of pairs `(α(D), diam D)`.

The first three formulas are due to D. S. Grigor'ev, A. O. Ivanov and A. A. Tuzhilin
(arXiv:1906.09644), the last one is Theorem 2.5 of A. O. Ivanov and A. A. Tuzhilin
(arXiv:1907.03828). In the first formula `Y` has at least two points, because the gap of the
partition into one set is an infimum over the empty set.
-/

@[expose] public section

open Metric Set Cardinal ENNReal

namespace TopComb

universe u

/-- A metric space is a *simplex* with distance `l` if all its nonzero distances are equal to `l`
(arXiv:1907.03828, Section 1.1). -/
def IsMetricSimplex (l : ℝ) (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ ⦃y y' : Y⦄, y ≠ y' → dist y y' = l

/-- The partitions of `X` into `m` nonempty sets, as equivalence relations with `m` classes. -/
def PartitionsInto (X : Type u) (m : Cardinal.{u}) : Type u := {D : Setoid X // #(Quotient D) = m}

section Partition

variable {X : Type u} [MetricSpace X]

/-- The supremum of the diameters of the classes of a partition: the supremum of the distances
between points of the same class. -/
noncomputable def partitionDiam (D : Setoid X) : ℝ :=
  ⨆ p : {p : X × X // D p.1 p.2}, dist p.1.1 p.1.2

/-- The infimum of the distances between points of different classes of a partition. -/
noncomputable def partitionGap (D : Setoid X) : ℝ :=
  ⨅ p : {p : X × X // ¬D p.1 p.2}, dist p.1.1 p.1.2

theorem partitionDiam_nonneg (D : Setoid X) : 0 ≤ partitionDiam D :=
  Real.iSup_nonneg fun _ ↦ dist_nonneg

theorem partitionGap_nonneg (D : Setoid X) : 0 ≤ partitionGap D :=
  Real.iInf_nonneg fun _ ↦ dist_nonneg

theorem partitionGap_le (D : Setoid X) {x x' : X} (h : ¬D x x') : partitionGap D ≤ dist x x' :=
  ciInf_le (f := fun p : {p : X × X // ¬D p.1 p.2} ↦ dist p.1.1 p.1.2)
    ⟨0, forall_mem_range.2 fun _ ↦ dist_nonneg⟩ ⟨(x, x'), h⟩

theorem partitionDiam_le {D : Setoid X} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x x', D x x' → dist x x' ≤ c) :
    partitionDiam D ≤ c :=
  Real.iSup_le (fun p ↦ h _ _ p.2) hc

theorem le_partitionGap {D : Setoid X} {c : ℝ} (hD : ∃ x x', ¬D x x')
    (h : ∀ x x', ¬D x x' → c ≤ dist x x') : c ≤ partitionGap D := by
  obtain ⟨x, x', hx⟩ := hD
  have : Nonempty {p : X × X // ¬D p.1 p.2} := ⟨⟨(x, x'), hx⟩⟩
  exact le_ciInf fun p ↦ h _ _ p.2

theorem dist_le_partitionDiam [BoundedSpace X] (D : Setoid X) {x x' : X} (h : D x x') :
    dist x x' ≤ partitionDiam D :=
  le_ciSup (f := fun p : {p : X × X // D p.1 p.2} ↦ dist p.1.1 p.1.2)
    ⟨diam (univ : Set X), forall_mem_range.2 fun _ ↦
      dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)⟩ ⟨(x, x'), h⟩

end Partition

/-- A map `f : X → Y` into a set with at most as many elements as `X` can be refined to a surjective
map: a partition into at most `#Y` sets has a refinement into exactly `#Y` sets. -/
theorem exists_surjective_refining {X Y : Type u} (hXY : #Y ≤ #X) (f : X → Y) :
    ∃ φ : X → Y, Function.Surjective φ ∧ ∀ x x', φ x = φ x' → f x = f x' := by
  classical
  -- `S` contains one point of each fibre of `f`, and `T ⊇ S` has the cardinality of `Y`.
  let s : range f → X := fun y ↦ y.2.choose
  have hs (y : range f) : f (s y) = y := y.2.choose_spec
  have hinj : Function.Injective s := fun y y' h ↦ Subtype.ext (by rw [← hs y, ← hs y', h])
  have hS : #(range s) ≤ #Y := (mk_range_eq s hinj).trans_le (mk_set_le _)
  obtain ⟨T, hST, hT⟩ : ∃ T : Set X, range s ⊆ T ∧ #T = #Y := by
    rcases finite_or_infinite Y with hY | hY
    · have hSf : (range s).Finite :=
        finite_coe_iff.1 (mk_lt_aleph0_iff.1 (hS.trans_lt mk_lt_aleph0))
      obtain ⟨T, h1, -, h3⟩ := Set.exists_superset_subset_encard_eq (s := range s) (t := univ)
        (k := ENat.card Y) (subset_univ _) (OrderHomClass.mono toENat hS)
        (by rw [encard_univ]; exact OrderHomClass.mono toENat hXY)
      refine ⟨T, h1, ?_⟩
      have hTf : T.Finite := by
        rw [← encard_lt_top_iff, h3]
        exact ENat.card_lt_top_of_finite
      have := hTf.to_subtype
      exact toENat_strictMonoOn.injOn (mk_lt_aleph0 (α := T)).le (mk_lt_aleph0 (α := Y)).le h3
    · rcases hS.lt_or_eq with hS | hS
      · have : Infinite X := infinite_iff.2 ((infinite_iff.1 hY).trans hXY)
        obtain ⟨P, -, hP⟩ := le_mk_iff_exists_subset.1
          ((mk_compl_of_infinite _ (hS.trans_le hXY)).symm ▸ hXY :
            #Y ≤ #((range s)ᶜ : Set X))
        refine ⟨range s ∪ P, subset_union_left, le_antisymm ?_ ?_⟩
        · exact (mk_union_le _ _).trans (by rw [hP, add_eq_right (infinite_iff.1 hY) hS.le])
        · exact hP ▸ mk_le_mk_of_subset subset_union_right
      · exact ⟨_, subset_rfl, hS⟩
  obtain ⟨e⟩ := Cardinal.eq.1 hT
  let ρ : X → T := fun x ↦ if h : x ∈ T then ⟨x, h⟩ else ⟨s ⟨f x, x, rfl⟩, hST ⟨_, rfl⟩⟩
  have hρ (x : X) : f (ρ x) = f x := by
    by_cases h : x ∈ T
    · simp [ρ, h]
    · simp only [ρ, h, dite_false]
      exact hs _
  refine ⟨e ∘ ρ, e.surjective.comp fun t ↦ ⟨t, by simp [ρ]⟩, fun x x' h ↦ ?_⟩
  rw [← hρ x, ← hρ x', e.injective h]

section Distance

variable {X Y : Type u} [MetricSpace X] [MetricSpace Y] {l : ℝ}

/-- The Gromov–Hausdorff distance in real terms: a number `c` is twice the distance if it bounds the
distortion of every correspondence from below and is an infimum of such distortions. -/
private theorem two_mul_eq_ofReal_iInf {ι : Type*} [Nonempty ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hle : ∀ i, ∃ R : Set (Y × X), IsCorrespondence R ∧ edistortion R ≤ ENNReal.ofReal (c i))
    (hge : ∀ R : Set (Y × X), IsCorrespondence R → ∀ δ : ℝ, 0 ≤ δ →
      edistortion R ≤ ENNReal.ofReal δ → ∃ i, c i ≤ δ) :
    2 * correspondenceEGHDist Y X = ENNReal.ofReal (⨅ i, c i) := by
  rw [correspondenceEGHDist_def, ENNReal.mul_div_cancel two_ne_zero ofNat_ne_top]
  have hb : BddBelow (range c) := ⟨0, forall_mem_range.2 hc⟩
  apply le_antisymm
  · rw [ENNReal.ofReal_iInf]
    refine le_iInf fun i ↦ ?_
    obtain ⟨R, hR, h⟩ := hle i
    exact (iInf₂_le R hR).trans h
  · refine le_iInf₂ fun R hR ↦ ?_
    by_cases h : edistortion R = ⊤
    · exact h ▸ le_top
    obtain ⟨i, hi⟩ := hge R hR (distortion R) (distortion_nonneg R) (ofReal_distortion h).ge
    exact (ENNReal.ofReal_le_ofReal ((ciInf_le hb i).trans hi)).trans (ofReal_distortion h).le

private theorem abs_sub_le_of_edistortion_le {R : Set (Y × X)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : edistortion R ≤ ENNReal.ofReal δ) {y y' : Y} {x x' : X} (hx : (y, x) ∈ R)
    (hx' : (y', x') ∈ R) : |dist y y' - dist x x'| ≤ δ := by
  have := edistortion_le_iff.1 h _ hx _ hx'
  rwa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hδ] at this

private theorem edistortion_le_ofReal {R : Set (Y × X)} {δ : ℝ}
    (h : ∀ p ∈ R, ∀ q ∈ R, |dist p.1 q.1 - dist p.2 q.2| ≤ δ) :
    edistortion R ≤ ENNReal.ofReal δ := by
  refine edistortion_le_iff.2 fun p hp q hq ↦ ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (h p hp q hq)

theorem IsMetricSimplex.dist_le (hY : IsMetricSimplex l Y) (hl : 0 ≤ l) (y y' : Y) :
    dist y y' ≤ l := by
  rcases eq_or_ne y y' with rfl | h
  · simpa using hl
  · exact (hY h).le

/-- The distance between a one-point space and a bounded metric space is half the diameter
(arXiv:1907.03828, Proposition 1.1). -/
theorem two_mul_correspondenceEGHDist_of_unique [Unique Y] [BoundedSpace X] [Nonempty X] :
    2 * correspondenceEGHDist Y X = ENNReal.ofReal (diam (univ : Set X)) := by
  have h := two_mul_eq_ofReal_iInf (X := X) (Y := Y) (fun _ : Unit ↦ diam (univ : Set X))
    (fun _ ↦ diam_nonneg) (fun _ ↦ ⟨univ, ⟨fun _ ↦ ⟨Classical.arbitrary X, trivial⟩,
      fun _ ↦ ⟨default, trivial⟩⟩, edistortion_le_ofReal fun p _ q _ ↦ ?_⟩)
    (fun R hR δ hδ h ↦ ⟨(), diam_le_of_forall_dist_le hδ fun x _ x' _ ↦ ?_⟩)
  · simpa using h
  · rw [Subsingleton.elim p.1 q.1, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    exact dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)
  · obtain ⟨y, hy⟩ := hR.2 x
    obtain ⟨y', hy'⟩ := hR.2 x'
    have := abs_sub_le_of_edistortion_le hδ h hy hy'
    rwa [Subsingleton.elim y y', dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at this

/-- The distance between a bounded metric space and a simplex with more points
(arXiv:1907.03828, Theorem 1.2). -/
theorem two_mul_correspondenceEGHDist_simplex_of_card_lt [BoundedSpace X] [Nonempty X] (hl : 0 < l)
    (hY : IsMetricSimplex l Y) (hXY : #X < #Y) :
    2 * correspondenceEGHDist Y X = ENNReal.ofReal (max l (diam (univ : Set X) - l)) := by
  have hdiam (x x' : X) : dist x x' ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)
  have h := two_mul_eq_ofReal_iInf (X := X) (Y := Y)
    (fun _ : Unit ↦ max l (diam (univ : Set X) - l)) (fun _ ↦ hl.le.trans (le_max_left _ _)) ?_ ?_
  · simpa using h
  · intro _
    obtain ⟨⟨i, hi⟩⟩ := hXY.le
    have hs : Function.Surjective (Function.invFun i) := Function.invFun_surjective hi
    refine ⟨{p | Function.invFun i p.1 = p.2}, ⟨fun y ↦ ⟨Function.invFun i y, rfl⟩, fun x ↦ hs x⟩,
      edistortion_le_ofReal ?_⟩
    rintro ⟨y, x⟩ (rfl : Function.invFun i y = x) ⟨y', x'⟩ (rfl : Function.invFun i y' = x')
    rw [abs_le]
    dsimp only
    rcases eq_or_ne y y' with rfl | hne
    · simp [hl.le]
    · rw [hY hne]
      constructor
      · linarith [le_max_right l (diam (univ : Set X) - l),
          hdiam (Function.invFun i y) (Function.invFun i y')]
      · linarith [le_max_left l (diam (univ : Set X) - l),
          dist_nonneg (x := Function.invFun i y) (y := Function.invFun i y')]
  · intro R hR δ hδ h
    refine ⟨(), max_le ?_ (sub_le_iff_le_add.2 (diam_le_of_forall_dist_le (by positivity)
      fun x _ x' _ ↦ ?_))⟩
    · -- Two points of `Y` correspond to the same point of `X`.
      choose g hg using hR.1
      have hg' : ¬Function.Injective g := fun hi ↦ hXY.not_ge (mk_le_of_injective hi)
      simp only [Function.Injective, not_forall] at hg'
      obtain ⟨y, y', he, hne⟩ := hg'
      have := abs_sub_le_of_edistortion_le hδ h (hg y) (hg y')
      rwa [he, dist_self, sub_zero, hY hne, abs_of_pos hl] at this
    · obtain ⟨y, hy⟩ := hR.2 x
      obtain ⟨y', hy'⟩ := hR.2 x'
      linarith [(abs_le.1 (abs_sub_le_of_edistortion_le hδ h hy hy')).1, hY.dist_le hl.le y y']

/-- The distance between a simplex `Y` and a bounded metric space `X` with at least as many points:
`2 d_GH(Y, X)` is the infimum of `max {diam D, l - α(D), diam X - l}` over the partitions `D` of `X`
into `#Y` nonempty sets (arXiv:1907.03828, Proposition 1.3). -/
theorem two_mul_correspondenceEGHDist_simplex [BoundedSpace X] [Nontrivial Y] (hl : 0 < l)
    (hY : IsMetricSimplex l Y) (hXY : #Y ≤ #X) :
    2 * correspondenceEGHDist Y X = ENNReal.ofReal (⨅ D : PartitionsInto X #Y,
      max (max (partitionDiam D.1) (l - partitionGap D.1)) (diam (univ : Set X) - l)) := by
  have hdiam (x x' : X) : dist x x' ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)
  obtain ⟨⟨i, hi⟩⟩ := hXY
  have hsurj (φ : X → Y) (hφ : Function.Surjective φ) : #(Quotient (Setoid.ker φ)) = #Y :=
    mk_congr (Setoid.quotientKerEquivOfSurjective φ hφ)
  have : Nonempty (PartitionsInto X #Y) :=
    ⟨⟨_, hsurj _ (Function.invFun_surjective hi)⟩⟩
  have hXY : #Y ≤ #X := mk_le_of_injective hi
  refine two_mul_eq_ofReal_iInf _
    (fun D ↦ (partitionDiam_nonneg D.1).trans ((le_max_left _ _).trans (le_max_left _ _))) ?_ ?_
  · rintro ⟨D, hD⟩
    obtain ⟨e⟩ := Cardinal.eq.1 hD
    refine ⟨{p | e (Quotient.mk D p.2) = p.1}, ⟨fun y ↦ ?_, fun x ↦ ⟨e (Quotient.mk D x), rfl⟩⟩,
      edistortion_le_ofReal ?_⟩
    · obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm y)
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨y, x⟩ (rfl : e (Quotient.mk D x) = y) ⟨y', x'⟩ (rfl : e (Quotient.mk D x') = y')
      dsimp only
      set a := max (partitionDiam D) (l - partitionGap D)
      have h1 := le_max_left a (diam (univ : Set X) - l)
      have h2 := le_max_right a (diam (univ : Set X) - l)
      have h3 := le_max_left (partitionDiam D) (l - partitionGap D)
      have h4 := le_max_right (partitionDiam D) (l - partitionGap D)
      by_cases h : D x x'
      · rw [Quotient.sound h, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        exact (dist_le_partitionDiam D h).trans (h3.trans h1)
      · rw [hY (e.injective.ne fun he ↦ h (Quotient.exact he)), abs_le]
        constructor
        · linarith [hdiam x x']
        · linarith [partitionGap_le D h]
  · intro R hR δ hδ h
    choose f hf using hR.2
    have hdiam' : diam (univ : Set X) - l ≤ δ :=
      sub_le_iff_le_add.2 (diam_le_of_forall_dist_le (by positivity) fun x _ x' _ ↦ by
        linarith [(abs_le.1 (abs_sub_le_of_edistortion_le hδ h (hf x) (hf x'))).1,
          hY.dist_le hl.le (f x) (f x')])
    have hfib (x x' : X) (hx : f x = f x') : dist x x' ≤ δ := by
      have := abs_sub_le_of_edistortion_le hδ h (hf x) (hf x')
      rwa [hx, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at this
    rcases lt_or_ge δ l with hδl | hδl
    · -- The correspondence is the graph of `f`, and `f` is surjective.
      have hs : Function.Surjective f := fun y ↦ by
        obtain ⟨x, hx⟩ := hR.1 y
        refine ⟨x, by_contra fun hne ↦ hδl.not_ge ?_⟩
        have := abs_sub_le_of_edistortion_le hδ h (hf x) hx
        rwa [dist_self, sub_zero, hY hne, abs_of_pos hl] at this
      refine ⟨⟨Setoid.ker f, hsurj f hs⟩, max_le (max_le (partitionDiam_le hδ hfib) ?_) hdiam'⟩
      rw [sub_le_comm]
      obtain ⟨y, y', hne⟩ := exists_pair_ne Y
      obtain ⟨x, rfl⟩ := hs y
      obtain ⟨x', rfl⟩ := hs y'
      refine le_partitionGap ⟨x, x', hne⟩ fun a a' ha ↦ ?_
      have := (abs_le.1 (abs_sub_le_of_edistortion_le hδ h (hf a) (hf a'))).2
      rw [hY ha] at this
      linarith
    · -- The partition by `f` has at most `#Y` classes; refine it to one with `#Y` classes.
      obtain ⟨φ, hφ, hφf⟩ := exists_surjective_refining hXY f
      refine ⟨⟨Setoid.ker φ, hsurj φ hφ⟩,
        max_le (max_le (partitionDiam_le hδ fun x x' hx ↦ hfib x x' (hφf x x' hx)) ?_) hdiam'⟩
      linarith [partitionGap_nonneg (Setoid.ker φ)]

end Distance

section Extreme

variable (X : Type u) [MetricSpace X]

/-- The set `AD_m(X)` of the pairs `(α(D), diam D)` for the partitions `D` of `X` into `m` sets
(arXiv:1907.03828, Section 2). -/
noncomputable def partitionPairs (m : Cardinal.{u}) : Set (ℝ × ℝ) :=
  range fun D : PartitionsInto X m ↦ (partitionGap D.1, partitionDiam D.1)

/-- The extreme points of a set `K` of pairs `(α, d)`: no other pair `(α', d')` of `K` satisfies
`α' ≥ α` and `d' ≤ d` (arXiv:1907.03828, Section 2). -/
def extremePairs (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p ∈ K | ∀ q ∈ K, p.1 ≤ q.1 → q.2 ≤ p.2 → q = p}

/-- Every point of a compact set of pairs is dominated by an extreme point. -/
theorem exists_mem_extremePairs {K : Set (ℝ × ℝ)} (hK : IsCompact K) {p : ℝ × ℝ} (hp : p ∈ K) :
    ∃ e ∈ extremePairs K, p.1 ≤ e.1 ∧ e.2 ≤ p.2 := by
  have hc : IsCompact (K ∩ {q | p.1 ≤ q.1 ∧ q.2 ≤ p.2}) :=
    hK.inter_right ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_snd continuous_const))
  obtain ⟨e, ⟨heK, he1, he2⟩, hmin⟩ := hc.exists_isMinOn ⟨p, hp, le_rfl, le_rfl⟩
    (f := fun q : ℝ × ℝ ↦ q.2 - q.1) (by fun_prop)
  refine ⟨e, ⟨heK, fun q hq h1 h2 ↦ ?_⟩, he1, he2⟩
  have := hmin (show q ∈ K ∩ {q | p.1 ≤ q.1 ∧ q.2 ≤ p.2} from ⟨hq, he1.trans h1, h2.trans he2⟩)
  simp only [mem_ofPred_eq] at this
  exact Prod.ext (by linarith) (by linarith)

variable {X}

/-- The closure of the set of pairs `(α(D), diam D)` of a bounded space is compact. -/
theorem isCompact_closure_partitionPairs [BoundedSpace X] (m : Cardinal.{u}) :
    IsCompact (closure (partitionPairs X m)) := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := diam (univ : Set X))).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := diam (univ : Set X)))).closure_of_subset ?_
  have hdiam (x x' : X) : dist x x' ≤ diam (univ : Set X) :=
    dist_le_diam_of_mem (Bornology.IsBounded.all _) (mem_univ _) (mem_univ _)
  rintro _ ⟨D, rfl⟩
  refine ⟨⟨partitionGap_nonneg _, ?_⟩, partitionDiam_nonneg _,
    partitionDiam_le diam_nonneg fun x x' _ ↦ hdiam x x'⟩
  by_cases h : ∃ x x', ¬D.1 x x'
  · obtain ⟨x, x', h⟩ := h
    exact (partitionGap_le _ h).trans (hdiam x x')
  · push Not at h
    have : IsEmpty {p : X × X // ¬D.1 p.1 p.2} := ⟨fun p ↦ p.2 (h _ _)⟩
    simp only [partitionGap, Real.iInf_of_isEmpty]
    exact diam_nonneg

/-- Theorem 2.5 of A. O. Ivanov and A. A. Tuzhilin, *The Gromov–Hausdorff distances between
simplexes and ultrametric spaces* (arXiv:1907.03828): for a bounded metric space `X` and a simplex
`Y` with at least two and at most `#X` points and with distances `l`, the number `2 d_GH(Y, X)` is
the maximum of `diam X - l` and the infimum of `max {d, l - α}` over the extreme points `(α, d)` of
the closure of the set of pairs `(α(D), diam D)`, where `D` runs through the partitions of `X` into
`#Y` sets. -/
theorem two_mul_correspondenceEGHDist_simplex_extreme {Y : Type u} [MetricSpace Y] {l : ℝ}
    [BoundedSpace X] [Nontrivial Y] (hl : 0 < l) (hY : IsMetricSimplex l Y) (hXY : #Y ≤ #X) :
    2 * correspondenceEGHDist Y X = ENNReal.ofReal (max (diam (univ : Set X) - l)
      (⨅ p : extremePairs (closure (partitionPairs X #Y)), max p.1.2 (l - p.1.1))) := by
  rw [two_mul_correspondenceEGHDist_simplex hl hY hXY]
  obtain ⟨⟨i, hi⟩⟩ := hXY
  have : Nonempty (PartitionsInto X #Y) :=
    ⟨⟨_, mk_congr (Setoid.quotientKerEquivOfSurjective _ (Function.invFun_surjective hi))⟩⟩
  set K := closure (partitionPairs X #Y)
  have hK : IsCompact K := isCompact_closure_partitionPairs _
  have hmem (D : PartitionsInto X #Y) : (partitionGap D.1, partitionDiam D.1) ∈ K :=
    subset_closure ⟨D, rfl⟩
  have : Nonempty (extremePairs K) := by
    obtain ⟨e, he, -⟩ := exists_mem_extremePairs hK (hmem (Classical.arbitrary _))
    exact ⟨e, he⟩
  have hK0 : ∀ p ∈ K, 0 ≤ p.2 := fun p hp ↦ by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_snd) hp
    rintro _ ⟨D, rfl⟩
    exact partitionDiam_nonneg _
  have hbE : BddBelow (range fun p : extremePairs K ↦ max p.1.2 (l - p.1.1)) :=
    ⟨0, forall_mem_range.2 fun p ↦ (hK0 _ p.2.1).trans (le_max_left _ _)⟩
  congr 1
  apply le_antisymm
  · refine le_max_iff.2 (or_iff_not_imp_left.2 fun h ↦ le_ciInf fun e ↦ ?_)
    -- The left-hand side bounds `max {diam D, l - α(D), diam X - l}`, hence also its limits.
    set I := ⨅ D : PartitionsInto X #Y,
      max (max (partitionDiam D.1) (l - partitionGap D.1)) (diam (univ : Set X) - l) with hI
    have hcl : IsClosed {p : ℝ × ℝ | I ≤ max (max p.2 (l - p.1)) (diam (univ : Set X) - l)} :=
      isClosed_le continuous_const (by fun_prop)
    have := closure_minimal (s := partitionPairs X #Y) ?_ hcl e.2.1
    · exact (le_max_iff.1 this).resolve_right h
    · rintro _ ⟨D, rfl⟩
      exact ciInf_le (f := fun D : PartitionsInto X #Y ↦
        max (max (partitionDiam D.1) (l - partitionGap D.1)) (diam (univ : Set X) - l))
        ⟨0, forall_mem_range.2 fun D ↦
          (partitionDiam_nonneg D.1).trans ((le_max_left _ _).trans (le_max_left _ _))⟩ D
  · refine le_ciInf fun D ↦ max_le (le_max_right _ _) ?_
    obtain ⟨e, he, h1, h2⟩ := exists_mem_extremePairs hK (hmem D)
    refine (ciInf_le hbE ⟨e, he⟩).trans (le_max_of_le_left (max_le_max h2 ?_))
    dsimp only at h1 ⊢
    linarith

end Extreme

end TopComb
