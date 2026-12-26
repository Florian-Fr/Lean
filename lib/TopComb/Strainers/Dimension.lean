module

public import TopComb.Strainers.Charts
public import TopComb.AlexandrovVolume.Doubling
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The dimension of an Alexandrov space is its strainer number

* `IsStrained.le_dimH`: a neighbourhood of an `(m, ε)`-strained point has Hausdorff dimension at
  least `m`, if `ε ≤ 1 / (24 m)`.
* `IsAlexandrov.strainerNumber_eq_dimH`, `IsAlexandrov.localStrainerNumber_eq_dimH`: **the Hausdorff
  dimension of an Alexandrov space is its strainer number, and the strainer number at every point**.
  In particular it is a natural number or infinite (`IsAlexandrov.exists_dimH_eq`). No compactness
  is assumed.
* `IsAlexandrov.isOpen_and_dense_isStrained`: in an `n`-dimensional Alexandrov space the
  `(n, ε)`-strained points form an open dense set for every `ε > 0`, and
  `IsAlexandrov.exists_chartedSpace`: the `n`-strained points form an `n`-dimensional manifold with
  bi-Lipschitz charts.
* `IsAlexandrov.measure_ball_pos`, `IsAlexandrov.measure_ball_lt_top`: **the `n`-dimensional volume
  of balls in an `n`-dimensional Alexandrov space is positive and finite**. So the results of
  `TopComb.AlexandrovVolume` on doubling, packing and nets apply to all finite-dimensional
  Alexandrov spaces.
* `IsAlexandrov.properSpace_of_dimH_ne_top`: **finite-dimensional Alexandrov spaces are proper**, in
  particular locally compact.

These are 10.8.16 and 10.8.20-10.8.24 of D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001.
-/

@[expose] public section

open Real Set Filter TauCeti TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovVolume
  MeasureTheory Measure
open scoped Topology ENNReal NNReal

namespace TopComb.Strainers

/-- An extended natural number is at most `d` if all natural numbers below it are. -/
theorem toENNReal_le_of_forall_nat_le {N : ℕ∞} {d : ℝ≥0∞}
    (h : ∀ m : ℕ, (m : ℕ∞) ≤ N → (m : ℝ≥0∞) ≤ d) : (N : ℝ≥0∞) ≤ d := by
  induction N using ENat.recTopCoe with
  | top =>
    rw [ENat.toENNReal_top, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge r
    exact le_trans (by exact_mod_cast hm) (h m le_top)
  | coe n => simpa using h n le_rfl

section Defs

variable {X : Type*} [MetricSpace X] {κ : ℝ}

private theorem exists_of_le_iSup {P : ℕ → Prop} (h0 : P 0) (hP : ∀ m n, m ≤ n → P n → P m) {m : ℕ}
    (h : (m : ℕ∞) ≤ ⨆ (k : ℕ) (_ : P k), (k : ℕ∞)) : P m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact h0
  have h1 : ((m - 1 : ℕ) : ℕ∞) < ⨆ (k : ℕ) (_ : P k), (k : ℕ∞) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_one_lt hm.ne') h
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 h1
  obtain ⟨hk, hk'⟩ := lt_iSup_iff.1 hk
  exact hP m k (by have := Nat.cast_lt.1 hk'; omega) hk

/-- There are `m`-strained points for all `m` up to the strainer number. -/
theorem exists_isStrainedPoint_of_le [Nonempty X] {m : ℕ} (h : (m : ℕ∞) ≤ strainerNumber κ X) :
    ∃ p : X, IsStrainedPoint κ m p :=
  exists_of_le_iSup (P := fun m => ∃ p : X, IsStrainedPoint κ m p)
    ⟨Classical.arbitrary X, isStrained_zero _ _ _⟩ (fun _ _ hmn ⟨p, hp⟩ => ⟨p, hp.of_le hmn⟩) h

/-- Every neighbourhood of `x` contains `m`-strained points for all `m` up to the strainer number at
`x`. -/
theorem exists_isStrainedPoint_of_le_local {x : X} {m : ℕ}
    (h : (m : ℕ∞) ≤ localStrainerNumber κ x) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ p ∈ U, IsStrainedPoint κ m p :=
  exists_of_le_iSup (P := fun m => ∀ U ∈ 𝓝 x, ∃ p ∈ U, IsStrainedPoint κ m p)
    (fun _ hU => ⟨x, mem_of_mem_nhds hU, isStrained_zero _ _ _⟩)
    (fun _ _ hmn h U hU => let ⟨p, hp, hp'⟩ := h U hU; ⟨p, hp, hp'.of_le hmn⟩) h U hU

end Defs

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ ε : ℝ} [H : IsAlexandrov κ X] {p : X} {m n : ℕ}

/-- **The dimension at strained points**: every neighbourhood of an `(m, ε)`-strained point has
Hausdorff dimension at least `m`, if `ε ≤ 1 / (24 m)`. (D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, Corollary 10.8.16.) -/
theorem IsStrained.le_dimH (h : IsStrained κ m ε p) (hε0 : 0 < ε) (hε : 24 * m * ε ≤ 1) {U : Set X}
    (hU : U ∈ 𝓝 p) : (m : ℝ≥0∞) ≤ dimH U := by
  obtain ⟨a, b, h⟩ := h
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨r, h1, hr⟩ := ((h.eventually_isOpen hε0 (by rwa [Fintype.card_fin])).and
    (Ioo_mem_nhdsGT hρ)).exists
  have h2 := h1 _ subset_rfl Metric.isOpen_ball
  have h3 := Real.dimH_of_mem_nhds (h2.mem_nhds
    (mem_image_of_mem (distCoord a) (Metric.mem_ball_self hr.1)))
  rw [finrank_euclideanSpace_fin] at h3
  rw [← h3]
  exact ((lipschitzWith_distCoord a).dimH_image_le _).trans
    (dimH_mono ((Metric.ball_subset_ball hr.2.le).trans hρU))

theorem IsStrainedPoint.le_dimH (h : IsStrainedPoint κ m p) {U : Set X} (hU : U ∈ 𝓝 p) :
    (m : ℝ≥0∞) ≤ dimH U := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact IsStrained.le_dimH h (by positivity) (by field_simp; norm_num) hU

include H in
variable (κ X) in
/-- **The strainer number is at most the Hausdorff dimension** (D. Burago, Y. Burago, S. Ivanov, *A
Course in Metric Geometry*, 2001, Corollary 10.8.16). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.strainerNumber_le_dimH :
    (strainerNumber κ X : ℝ≥0∞) ≤ dimH (univ : Set X) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [strainerNumber]
  · exact toENNReal_le_of_forall_nat_le fun m hm =>
      let ⟨_, hp⟩ := exists_isStrainedPoint_of_le hm
      hp.le_dimH univ_mem

include H in
/-- If there is an `m`-strained point near which there are no `(m + 1)`-strained points, then the
space has dimension `m`. -/
theorem IsStrainedPoint.dimH_eq (h : IsStrainedPoint κ m p)
    (hmax : ∀ᶠ q in 𝓝 p, ¬ IsStrainedPoint κ (m + 1) q) : dimH (univ : Set X) = m := by
  obtain ⟨φ, hp, -, hφ⟩ := h.exists_chart hmax univ_mem
  have hU := φ.open_source.mem_nhds hp
  rw [← H.dimH_eq κ φ.open_source ⟨p, hp⟩]
  refine le_antisymm ?_ (h.le_dimH hU)
  have h1 := dimH_le_of_dist_le (s := φ.source) (t := univ) (f := φ) (K := 50 * m + 1)
    (by positivity) (mapsTo_univ _ _) fun x hx y hy =>
      ((biLipschitzOnWith_iff_dist.1 hφ x hx y hy).1).trans (by
        push_cast
        gcongr
        linarith)
  rwa [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at h1

include H in
/-- **The Hausdorff dimension of an Alexandrov space is the strainer number at every point.** No
compactness is assumed. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, proof
of Corollary 10.8.23.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.localStrainerNumber_eq_dimH (x : X) :
    (localStrainerNumber κ x : ℝ≥0∞) = dimH (univ : Set X) := by
  have hle := (ENat.toENNReal_le.2 (localStrainerNumber_le κ x)).trans H.strainerNumber_le_dimH
  generalize hN : localStrainerNumber κ x = N at hle ⊢
  induction N using ENat.recTopCoe with
  | top => exact (top_le_iff.1 (by simpa using hle)).symm
  | coe m =>
    have h1 : ∀ᶠ q in 𝓝 x, ¬ IsStrainedPoint κ (m + 1) q :=
      eventually_not_isStrainedPoint (by rw [hN]; exact_mod_cast Nat.lt_succ_self m)
    obtain ⟨q, hq, hq'⟩ := exists_isStrainedPoint_of_localStrainerNumber_eq hN
      (eventually_eventually_nhds.2 h1)
    rw [hq'.dimH_eq hq, ENat.toENNReal_coe]

include H in
variable (κ X) in
/-- **The Hausdorff dimension of an Alexandrov space is its strainer number** (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.8.21 and Exercise 10.8.22). No
compactness is assumed. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.strainerNumber_eq_dimH :
    (strainerNumber κ X : ℝ≥0∞) = dimH (univ : Set X) := by
  refine H.strainerNumber_le_dimH.antisymm ?_
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · rw [univ_eq_empty_iff.2 hX, dimH_empty]; exact zero_le
  · rw [← H.localStrainerNumber_eq_dimH (κ := κ) x]
    exact ENat.toENNReal_le.2 (localStrainerNumber_le κ x)

include H in
variable (κ X) in
/-- **The Hausdorff dimension of an Alexandrov space is a natural number or infinite** (D. Burago,
Y. Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.8.2). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_dimH_eq :
    dimH (univ : Set X) = ⊤ ∨ ∃ n : ℕ, dimH (univ : Set X) = n := by
  rw [← H.strainerNumber_eq_dimH]
  generalize strainerNumber κ X = N
  induction N using ENat.recTopCoe with
  | top => exact .inl ENat.toENNReal_top
  | coe m => exact .inr ⟨m, ENat.toENNReal_coe m⟩

/-! ### Spaces of finite dimension -/

section Finite

include H

/-- The strainer number at every point of an `n`-dimensional Alexandrov space is `n`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.localStrainerNumber_eq
    (hn : dimH (univ : Set X) = n) (x : X) : localStrainerNumber κ x = n := by
  have h := H.localStrainerNumber_eq_dimH x
  rw [hn] at h
  exact_mod_cast h

/-- An `n`-dimensional Alexandrov space has no `(n + 1)`-strained points. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.not_isStrainedPoint
    (hn : dimH (univ : Set X) = n) (hm : n < m) (p : X) : ¬ IsStrainedPoint κ m p := fun hp => by
  have h := hp.le_dimH univ_mem
  rw [hn, Nat.cast_le] at h
  omega

/-- **Strained points are open and dense** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollaries 10.8.23 and 10.8.24): in an `n`-dimensional Alexandrov space the
`(n, ε)`-strained points form an open dense set, for every `ε > 0`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isOpen_and_dense_isStrained
    (hn : dimH (univ : Set X) = n) (hε : 0 < ε) :
    IsOpen {p : X | IsStrained κ n ε p} ∧ Dense {p : X | IsStrained κ n ε p} := by
  refine ⟨isOpen_setOf_isStrained κ n ε, dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_⟩
  obtain ⟨p, hp, hp'⟩ := exists_isStrainedPoint_of_localStrainerNumber_eq
    (H.localStrainerNumber_eq hn x) (hU.mem_nhds hx)
  obtain ⟨q, hq, hq'⟩ := hp'.improve hε (hU.mem_nhds hp)
  exact ⟨q, hq, hq'⟩

/-- **Bi-Lipschitz charts at `n`-strained points** of an `n`-dimensional Alexandrov space, in every
neighbourhood of the point. The constants `50 n` and `√n` depend only on the dimension. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_chart (hn : dimH (univ : Set X) = n)
    (hp : IsStrainedPoint κ n p) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), p ∈ φ.source ∧ φ.source ⊆ U ∧
      BiLipschitzOnWith (50 * n) (NNReal.sqrt n) φ φ.source :=
  hp.exists_chart (.of_forall (H.not_isStrainedPoint hn (Nat.lt_succ_self n))) hU

variable (κ) in
/-- **The `n`-strained points form a manifold** (D. Burago, Y. Burago, S. Ivanov, *A Course in
Metric Geometry*, 2001, Corollary 10.8.23): in an `n`-dimensional Alexandrov space the set of
`n`-strained points has an atlas of charts with values in `ℝ^n`, all of which are bi-Lipschitz with
constants that depend only on `n`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.exists_chartedSpace
    (hn : dimH (univ : Set X) = n) :
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n)) {p : X // IsStrainedPoint κ n p},
      ∀ φ ∈ c.atlas, BiLipschitzOnWith (50 * n) (NNReal.sqrt n) φ φ.source := by
  set S : TopologicalSpace.Opens X := ⟨{p | IsStrainedPoint κ n p}, isOpen_setOf_isStrained _ _ _⟩
  choose φ h1 _ h3 using fun p : S => H.exists_chart hn p.2 univ_mem
  set ψ : S → OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin n)) := fun p => (φ p).subtypeRestr ⟨p⟩
  have hψ (p : S) : (ψ p).source = (↑) ⁻¹' (φ p).source :=
    OpenPartialHomeomorph.subtypeRestr_source _ _
  refine ⟨⟨range ψ, ψ, fun p => by rw [hψ]; exact h1 p, mem_range_self⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  refine biLipschitzOnWith_iff_dist.2 fun x hx y hy => ?_
  rw [hψ] at hx hy
  exact biLipschitzOnWith_iff_dist.1 (h3 p) x hx y hy

/-! ### Volume -/

section Volume

variable [MeasurableSpace X] [BorelSpace X]

/-- A small ball about an `n`-strained point has positive and finite volume. -/
private theorem exists_measure_ball_ne (hn : dimH (univ : Set X) = n)
    (hp : IsStrainedPoint κ n p) :
    ∃ r > 0, μHE[n] (Metric.ball p r) ≠ 0 ∧ μHE[n] (Metric.ball p r) ≠ ∞ := by
  obtain ⟨φ, hpφ, -, hφ⟩ := H.exists_chart hn hp univ_mem
  rw [biLipschitzOnWith_iff_dist] at hφ
  obtain ⟨r, hr, hrφ⟩ := Metric.isOpen_iff.1 φ.open_source p hpφ
  have ho : IsOpen (φ '' Metric.ball p r) :=
    φ.isOpen_image_of_subset_source Metric.isOpen_ball hrφ
  have hne : (φ '' Metric.ball p r).Nonempty := ⟨_, mem_image_of_mem _ (Metric.mem_ball_self hr)⟩
  refine ⟨r, hr, fun h0 => ?_, ?_⟩
  · -- the inverse chart
    have h1 := euclideanHausdorffMeasure_le_of_locally_dist_le n (f := φ.symm)
      (s := φ '' Metric.ball p r) (t := Metric.ball p r) (K := √n + 1) (δ := 1) (by positivity)
      one_pos (by
        rintro _ ⟨x, hx, rfl⟩
        rwa [φ.left_inv (hrφ hx)]) (by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
        rw [φ.left_inv (hrφ hx), φ.left_inv (hrφ hy)]
        refine (hφ x (hrφ hx) y (hrφ hy)).2.trans ?_
        rw [Real.coe_sqrt, NNReal.coe_natCast]
        gcongr
        linarith)
    rw [h0, mul_zero, EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at h1
    exact (ho.measure_pos volume hne).ne' (le_zero_iff.1 h1)
  · have h1 := euclideanHausdorffMeasure_le_of_locally_dist_le n (f := φ)
      (s := Metric.ball p r) (t := φ '' Metric.ball p r) (K := 50 * n + 1) (δ := 1) (by positivity)
      one_pos (mapsTo_image _ _) fun x hx y hy _ => (hφ x (hrφ hx) y (hrφ hy)).1.trans (by
        push_cast
        gcongr
        linarith)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) h1
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    have hb : Bornology.IsBounded (φ '' Metric.ball p r) := by
      refine Metric.isBounded_iff.2 ⟨√n * (r + r), ?_⟩
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      refine (hφ x (hrφ hx) y (hrφ hy)).2.trans ?_
      rw [Real.coe_sqrt, NNReal.coe_natCast]
      rw [Metric.mem_ball] at hx hy
      gcongr
      linarith [dist_triangle_right x y p]
    exact hb.measure_lt_top.ne

variable (κ) in
/-- **Balls of an `n`-dimensional Alexandrov space have positive `n`-dimensional volume.** -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_pos
    (hn : dimH (univ : Set X) = n) (p : X) {r : ℝ} (hr : 0 < r) : 0 < μHE[n] (Metric.ball p r) := by
  obtain ⟨q, -, hq⟩ := exists_isStrainedPoint_of_localStrainerNumber_eq
    (H.localStrainerNumber_eq hn p) univ_mem
  obtain ⟨s, hs, h0, -⟩ := exists_measure_ball_ne hn hq
  exact pos_iff_ne_zero.2 fun h1 => h0 ((H.measure_ball_eq_zero_iff κ hr hs).1 h1)

variable (κ) in
/-- **Bounded subsets of an `n`-dimensional Alexandrov space have finite `n`-dimensional
volume.** -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_lt_top_of_isBounded
    (hn : dimH (univ : Set X) = n) {s : Set X} (hs : Bornology.IsBounded s) : μHE[n] s < ∞ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p, -⟩
  · simp
  obtain ⟨q, -, hq⟩ := exists_isStrainedPoint_of_localStrainerNumber_eq
    (H.localStrainerNumber_eq hn p) univ_mem
  obtain ⟨r, hr, -, htop⟩ := exists_measure_ball_ne hn hq
  exact (H.measure_ne_top κ hr htop hs).lt_top

variable (κ) in
/-- **Balls of an `n`-dimensional Alexandrov space have finite `n`-dimensional volume.** -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.measure_ball_lt_top
    (hn : dimH (univ : Set X) = n) (p : X) (r : ℝ) : μHE[n] (Metric.ball p r) < ∞ :=
  H.measure_lt_top_of_isBounded κ hn Metric.isBounded_ball

/-- **The dimension in terms of the volume**: a nonempty Alexandrov space has dimension `n` if and
only if its balls have positive and finite `n`-dimensional volume. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dimH_eq_iff_measure_ball {r : ℝ} (hr : 0 < r)
    (p : X) : dimH (univ : Set X) = n ↔
      μHE[n] (Metric.ball p r) ≠ 0 ∧ μHE[n] (Metric.ball p r) ≠ ∞ :=
  ⟨fun hn => ⟨(H.measure_ball_pos κ hn p hr).ne', (H.measure_ball_lt_top κ hn p r).ne⟩,
    fun h => H.dimH_eq_of_measure_ball κ hr h.1 h.2⟩

end Volume

/-- An Alexandrov space of dimension `0` has at most one point. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.subsingleton_of_dimH_eq_zero
    (h0 : dimH (univ : Set X) = 0) : Subsingleton X := by
  by_contra hX
  rw [not_subsingleton_iff_nontrivial] at hX
  obtain ⟨p⟩ : Nonempty X := inferInstance
  obtain ⟨q, -, hq⟩ := exists_isStrained_one (κ := κ) p (ε := 1 / (100 * (1 : ℕ))) (by norm_num)
    univ_mem
  exact H.not_isStrainedPoint (κ := κ) (n := 0) (by simpa using h0) one_pos q hq

variable (κ X) in
/-- **Finite-dimensional Alexandrov spaces are proper**: bounded closed sets are compact. In
particular the space is locally compact. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollary 10.8.20.) -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.properSpace_of_dimH_ne_top
    (h : dimH (univ : Set X) ≠ ⊤) : ProperSpace X := by
  obtain ⟨n, hn⟩ := (H.exists_dimH_eq).resolve_left h
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p⟩⟩
  · exact ⟨fun x => isEmptyElim x⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have := H.subsingleton_of_dimH_eq_zero (by simpa using hn)
    exact ⟨fun x r => (Set.toFinite _).isCompact⟩
  borelize X
  exact H.properSpace_of_measure_ball κ hn0 one_pos (H.measure_ball_pos κ hn p one_pos).ne'
    (H.measure_ball_lt_top κ hn p 1).ne

end Finite

end Alexandrov

end TopComb.Strainers
