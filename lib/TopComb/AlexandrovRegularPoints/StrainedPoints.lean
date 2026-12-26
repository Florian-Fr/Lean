module

public import TopComb.AlexandrovRegularPoints.OrthogonalPairs
public import TopComb.Strainers.Overview
public import TopComb.MetricConvergence.Overview

/-!
# Regular points are the points with arbitrarily good strainers

Let `X` be an Alexandrov space of curvature at least `κ`. A point `p` is `(m, ε)`-strained if and
only if the space of directions at `p` contains `m` pairs of points `(ξ i, ζ i)` with distances
greater than `π - ε`, such that the distances of points of different pairs are greater than
`π / 2 - 10 ε` (`IsAlexandrov.isStrained_iff_exists_directions`).

In an Alexandrov space of dimension `n` a point is regular, that is, the space of directions is
isometric to the unit sphere of `ℝⁿ`, if and only if it is `(n, ε)`-strained for all `ε > 0`
(`IsAlexandrov.isRegularPoint_iff_forall_isStrained`). Hence the regular points are the
intersection of countably many open dense sets, and they are dense
(`IsAlexandrov.setOf_isRegularPoint_eq_iInter`, `IsAlexandrov.dense_isRegularPoint`,
`IsAlexandrov.isGδ_isRegularPoint`).

If the Gromov-Hausdorff distance of the space of directions at `p` and the unit sphere of `ℝⁿ` is
smaller than `ε`, then `p` is `(n, 2 ε)`-strained
(`IsAlexandrov.isStrained_of_correspondenceEGHDist_lt`).

See D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Theorem 10.8.5,
Corollaries 10.9.12 and 10.9.13, and Remark 10.9.18.
-/

@[expose] public section

open Real Set Metric Filter TopComb.LengthSpaces TopComb.AlexandrovSpaces TopComb.AlexandrovCones
open TopComb.Discontinuity TopComb.MetricAngles TopComb.AlexandrovDirections TopComb.Strainers
open TopComb.MetricConvergence Metric
open scoped ENNReal Topology

namespace TopComb.AlexandrovRegularPoints

/-- Pairs of points `(x i, y i)` at distance almost `π`, where points of different pairs have at
least almost the distance `π / 2`. The numbers `ε` and `δ` bound the errors. -/
structure IsAlmostOrthogonal {Y ι : Type*} [MetricSpace Y] (ε δ : ℝ) (x y : ι → Y) : Prop where
  pair : ∀ i, π - ε < dist (x i) (y i)
  cross : ∀ i j, i ≠ j → π / 2 - δ < dist (x i) (x j) ∧ π / 2 - δ < dist (x i) (y j) ∧
    π / 2 - δ < dist (y i) (y j)

/-- A map that changes distances at most by `c` preserves almost orthogonal pairs. -/
theorem IsAlmostOrthogonal.map {Y Z ι : Type*} [MetricSpace Y] [MetricSpace Z] {ε δ c : ℝ}
    {x y : ι → Y} (h : IsAlmostOrthogonal ε δ x y) {f : Y → Z}
    (hf : ∀ a b, |dist (f a) (f b) - dist a b| ≤ c) :
    IsAlmostOrthogonal (ε + c) (δ + c) (f ∘ x) (f ∘ y) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 := (abs_le.1 (hf (x i) (y i))).1
    have := h.pair i
    simp only [Function.comp_apply]
    linarith
  · obtain ⟨h1, h2, h3⟩ := h.cross i j hij
    simp only [Function.comp_apply]
    exact ⟨by linarith [(abs_le.1 (hf (x i) (x j))).1], by linarith [(abs_le.1 (hf (x i) (y j))).1],
      by linarith [(abs_le.1 (hf (y i) (y j))).1]⟩

theorem IsAlmostOrthogonal.mono {Y ι : Type*} [MetricSpace Y] {ε ε' δ δ' : ℝ} {x y : ι → Y}
    (h : IsAlmostOrthogonal ε δ x y) (hε : ε ≤ ε') (hδ : δ ≤ δ') : IsAlmostOrthogonal ε' δ' x y :=
  ⟨fun i => by linarith [h.pair i], fun i j hij => by
    obtain ⟨h1, h2, h3⟩ := h.cross i j hij
    exact ⟨by linarith, by linarith, by linarith⟩⟩

/-- The unit vectors of the standard basis as points of the sphere. -/
noncomputable def basisPoint {n : ℕ} (i : Fin n) : AngSphere (EuclideanSpace ℝ (Fin n)) :=
  AngSphere.ofSphere ⟨EuclideanSpace.single i 1, by simp⟩

theorem dist_basisPoint {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    dist (basisPoint i) (basisPoint j) = π / 2 := by
  rw [AngSphere.dist_eq_angle]
  refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).1 ?_
  change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0
  rw [EuclideanSpace.inner_single_left]
  simp [hij]

/-- The standard basis and its negatives are orthogonal pairs. -/
theorem isAlmostOrthogonal_basisPoint {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    IsAlmostOrthogonal ε δ (fun i : Fin n => basisPoint i) fun i => -basisPoint i := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [AngSphere.dist_neg_right, dist_self]
    linarith
  · rw [AngSphere.dist_neg_neg, AngSphere.dist_neg_right, dist_basisPoint hij]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- If the errors tend to zero, then the limit is an orthogonal family of pairs. -/
theorem dist_eq_of_tendsto {Y ι : Type*} [MetricSpace Y] (hY : IsAlexandrov 1 Y ∨ IsAntipodalPair Y)
    {x y : ℕ → ι → Y} {ε δ : ℕ → ℝ} (h : ∀ k, IsAlmostOrthogonal (ε k) (δ k) (x k) (y k))
    (hε : Tendsto ε atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0)) {a b : ι → Y}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    (∀ i, dist (a i) (b i) = π) ∧ ∀ i j, i ≠ j → dist (a i) (a j) = π / 2 ∧
      dist (a i) (b j) = π / 2 ∧ dist (b i) (b j) = π / 2 := by
  have hx' := tendsto_pi_nhds.1 hx
  have hy' := tendsto_pi_nhds.1 hy
  have h1 : ∀ i, dist (a i) (b i) = π := fun i =>
    (dist_le_pi_of_isAlexandrov_or hY _ _).antisymm (by
      have h2 : Tendsto (fun k => π - ε k) atTop (𝓝 (π - 0)) := tendsto_const_nhds.sub hε
      rw [sub_zero] at h2
      exact le_of_tendsto_of_tendsto' h2 ((hx' i).dist (hy' i)) fun k => ((h k).pair i).le)
  have h2 : Tendsto (fun k => π / 2 - δ k) atTop (𝓝 (π / 2)) := by
    simpa using (tendsto_const_nhds (x := π / 2)).sub hδ
  have h3 : ∀ i j, i ≠ j → π / 2 ≤ dist (a i) (a j) ∧ π / 2 ≤ dist (a i) (b j) ∧
      π / 2 ≤ dist (b i) (b j) := fun i j hij =>
    ⟨le_of_tendsto_of_tendsto' h2 ((hx' i).dist (hx' j)) fun k => ((h k).cross i j hij).1.le,
      le_of_tendsto_of_tendsto' h2 ((hx' i).dist (hy' j)) fun k => ((h k).cross i j hij).2.1.le,
      le_of_tendsto_of_tendsto' h2 ((hy' i).dist (hy' j)) fun k => ((h k).cross i j hij).2.2.le⟩
  refine ⟨h1, fun i j hij => ?_⟩
  have h4 := h3 i j hij
  have h5 := (h3 j i hij.symm).2.1
  have h6 := dist_add_dist_eq_pi_of_or hY (h1 i) (a j)
  have h7 := dist_add_dist_eq_pi_of_or hY (h1 i) (b j)
  rw [dist_comm (a j)] at h5
  exact ⟨by linarith, by linarith, by linarith⟩

section Alexandrov

variable {X : Type*} [MetricSpace X] {κ ε : ℝ} {p : X} {n m : ℕ}

variable (κ) in
/-- **Strainers from directions**: if the space of directions at `p` contains `m` pairs of points at
distances greater than `π - ε`, and the distances of points of different pairs are greater than
`π / 2 - 10 ε`, then `p` is `(m, ε)`-strained. The strainers can be found arbitrarily near `p`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isStrained_of_directions
    [H : IsAlexandrov κ X] {ξ ζ : Fin m → SpaceOfDirections p}
    (h : IsAlmostOrthogonal ε (10 * ε) ξ ζ) : IsStrained κ m ε p := by
  let s : Set ((Fin m → SpaceOfDirections p) × (Fin m → SpaceOfDirections p)) :=
    {z | (∀ i, π - ε < dist (z.1 i) (z.2 i)) ∧ ∀ i j, i ≠ j →
      π / 2 - 10 * ε < dist (z.1 i) (z.1 j) ∧ π / 2 - 10 * ε < dist (z.1 i) (z.2 j) ∧
        π / 2 - 10 * ε < dist (z.2 i) (z.2 j)}
  have hs : IsOpen s := by
    simp only [s, ofPred_and, ofPred_forall]
    refine .inter (isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) (by fun_prop))
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => .inter (isOpen_lt (by fun_prop) (by fun_prop))
          (.inter (isOpen_lt (by fun_prop) (by fun_prop))
            (isOpen_lt (by fun_prop) (by fun_prop))))
  have hd : DenseRange (Pi.map fun _ : Fin m => (direction : ShortestFrom p → _)) :=
    DenseRange.piMap fun _ => denseRange_direction
  obtain ⟨⟨α, β⟩, h1, h2⟩ := (hd.prodMap hd).exists_mem_open hs ⟨(ξ, ζ), h.pair, h.cross⟩
  choose A hA hαA using fun i => (α i).exists_isShortestOn
  choose B hB hβB using fun i => (β i).exists_isShortestOn
  simp only [Prod.map, Pi.map, dist_direction] at h1 h2
  obtain ⟨t, ht⟩ := (eventually_isStrainer_of_lt_upperAngle (κ := κ) hA hB hαA hβB
    (fun i => (α i).source) (fun i => (β i).source) h1 h2).exists
  exact ⟨_, _, ht⟩

variable (κ) in
/-- **Strained points and directions**: a point `p` of an Alexandrov space is `(m, ε)`-strained if
and only if the space of directions at `p` contains `m` pairs of points at distances greater than
`π - ε` such that the distances of points of different pairs are greater than `π / 2 - 10 ε`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isStrained_iff_exists_directions
    [H : IsAlexandrov κ X] (hε : ε ≤ π) : IsStrained κ m ε p ↔
      ∃ ξ ζ : Fin m → SpaceOfDirections p, IsAlmostOrthogonal ε (10 * ε) ξ ζ := by
  refine ⟨fun h => ?_, fun ⟨ξ, ζ, h⟩ => H.isStrained_of_directions κ h⟩
  obtain ⟨α, β, r, hr, h1, h2, h3, h4, h5, h6⟩ := (isStrained_iff_exists_upperAngle hε).1 h
  refine ⟨fun i => direction ⟨α i, h3 i, r, hr, h1 i⟩, fun i => direction ⟨β i, h4 i, r, hr, h2 i⟩,
    fun i => ?_, fun i j hij => ?_⟩
  · simpa only [dist_direction] using h5 i
  · simpa only [dist_direction] using h6 i j hij

variable (κ) in
/-- If the Gromov-Hausdorff distance of the space of directions at `p` and the unit sphere of `ℝⁿ`
is smaller than `ε`, then the point `p` is `(n, 2 ε)`-strained (compare D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Remark 10.9.18). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isStrained_of_correspondenceEGHDist_lt
    [H : IsAlexandrov κ X] (hε : 0 < ε)
    (h : correspondenceEGHDist (SpaceOfDirections p) (AngSphere (EuclideanSpace ℝ (Fin n))) <
      ENNReal.ofReal ε) : IsStrained κ n (2 * ε) p := by
  obtain ⟨R, hR, c, -, hc, hRc⟩ := exists_isCorrespondence_of_lt h
  choose g hg using hR.2
  have h0 := (isAlmostOrthogonal_basisPoint (n := n) (ε := 2 * ε - c) (δ := 2 * ε - c)
    (by linarith) (by linarith)).map fun a b => hRc _ (hg a) _ (hg b)
  exact H.isStrained_of_directions κ (h0.mono (by linarith) (by linarith))

variable (κ) in
/-- The space of directions at a point of an Alexandrov space of dimension `n` has a dimension
smaller than `n`, if it is nonempty. -/
theorem dimH_spaceOfDirections_lt [H : IsAlexandrov κ X] [Nontrivial X]
    (hn : dimH (univ : Set X) = n) (p : X) :
    dimH (univ : Set (SpaceOfDirections p)) < n := by
  have hX : dimH (univ : Set X) ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top n
  have h := H.dimH_spaceOfDirections_add_one κ hX p
  rw [← hn, ← h]
  exact ENNReal.lt_add_right (fun h' => hX (by rw [← h, h', top_add])) one_ne_zero

variable (κ) in
/-- In an Alexandrov space of dimension `n` with at most one point, `n = 0` and the point is
regular. -/
private theorem isRegularPoint_of_subsingleton [H : IsAlexandrov κ X] [Subsingleton X]
    (hn : dimH (univ : Set X) = n) (p : X) : IsRegularPoint n p := by
  obtain rfl : n = 0 := by
    rw [subsingleton_univ.dimH_zero] at hn
    exact_mod_cast hn.symm
  have h1 : IsEmpty (SpaceOfDirections p) := by
    rwa [← not_nonempty_iff, H.nonempty_spaceOfDirections_iff κ p, not_nontrivial_iff_subsingleton]
  have h2 : IsEmpty (AngSphere (EuclideanSpace ℝ (Fin 0))) :=
    ⟨fun x => x.coe_ne_zero (Subsingleton.elim _ _)⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x⟩⟩

variable (κ) in
/-- **Regular points and orthogonal directions** (compare D. Burago, Y. Burago, S. Ivanov, *A Course
in Metric Geometry*, 2001, p. 394): a point of an Alexandrov space of dimension `n` is regular if
and only if there are `n` pairs of directions at distance `π` such that all distances of directions
of different pairs are `π / 2`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isRegularPoint_iff_exists_orthogonal
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) (p : X) : IsRegularPoint n p ↔
      ∃ ξ ζ : Fin n → SpaceOfDirections p, (∀ i, dist (ξ i) (ζ i) = π) ∧ ∀ i j, i ≠ j →
        dist (ξ i) (ξ j) = π / 2 ∧ dist (ξ i) (ζ j) = π / 2 ∧ dist (ζ i) (ζ j) = π / 2 := by
  constructor
  · rintro ⟨e⟩
    refine ⟨fun i => e.symm (basisPoint i), fun i => e.symm (-basisPoint i), fun i => ?_,
      fun i j hij => ?_⟩
    · rw [e.symm.dist_eq, AngSphere.dist_neg_right, dist_self, sub_zero]
    · rw [e.symm.dist_eq, e.symm.dist_eq, e.symm.dist_eq, AngSphere.dist_neg_neg,
        AngSphere.dist_neg_right, dist_basisPoint hij]
      exact ⟨rfl, by ring, rfl⟩
  · rintro ⟨ξ, ζ, h1, h2⟩
    rcases subsingleton_or_nontrivial X with hX' | hX'
    · exact isRegularPoint_of_subsingleton κ hn p
    · exact nonempty_isometryEquiv_of_orthogonal
        (H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ
          (hn ▸ ENNReal.natCast_ne_top n) p) (dimH_spaceOfDirections_lt κ hn p) h1
        fun i j hij => (h2 i j hij).1

variable (κ) in
/-- **Regular points and strainers** (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric
Geometry*, 2001, Corollary 10.9.12): a point of an Alexandrov space of dimension `n` is regular if
and only if it is `(n, ε)`-strained for every `ε > 0`. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isRegularPoint_iff_forall_isStrained
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) (p : X) :
    IsRegularPoint n p ↔ ∀ ε > 0, IsStrained κ n ε p := by
  constructor
  · rintro ⟨e⟩ ε hε
    have h := (isAlmostOrthogonal_basisPoint (n := n) hε (by positivity : 0 < 10 * ε)).map
      (f := e.symm) (c := 0) fun a b => by simp [e.symm.dist_eq]
    exact H.isStrained_of_directions κ (h.mono (by linarith) (by linarith))
  · intro h
    have hX : dimH (univ : Set X) ≠ ⊤ := hn ▸ ENNReal.natCast_ne_top n
    rcases subsingleton_or_nontrivial X with hX' | hX'
    · exact isRegularPoint_of_subsingleton κ hn p
    · have := H.compactSpace_spaceOfDirections κ hX p
      have hY := H.isAlexandrov_or_isAntipodalPair_spaceOfDirections κ hX p
      have h1 : ∀ k : ℕ, ∃ z : (Fin n → SpaceOfDirections p) × (Fin n → SpaceOfDirections p),
          IsAlmostOrthogonal (1 / ((k : ℝ) + 1)) (10 * (1 / ((k : ℝ) + 1))) z.1 z.2 := fun k => by
        have h2 : 1 / ((k : ℝ) + 1) ≤ π := ((div_le_one (by positivity)).2 (by simp)).trans
          (by linarith [pi_gt_three])
        obtain ⟨ξ, ζ, h3⟩ := (H.isStrained_iff_exists_directions κ h2).1 (h _ (by positivity))
        exact ⟨(ξ, ζ), h3⟩
      choose z hz using h1
      obtain ⟨⟨a, b⟩, φ, hφ, hab⟩ := CompactSpace.tendsto_subseq z
      have h2 : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      obtain ⟨h3, h4⟩ := dist_eq_of_tendsto hY (fun k => hz (φ k)) h2
        (by simpa using h2.const_mul 10) ((continuous_fst.tendsto _).comp hab)
        ((continuous_snd.tendsto _).comp hab)
      exact (H.isRegularPoint_iff_exists_orthogonal κ hn p).2 ⟨a, b, h3, h4⟩

variable (κ) in
/-- The set of regular points of an Alexandrov space of dimension `n` is the intersection of a
sequence of open dense sets, the sets of `(n, 1 / (k + 1))`-strained points (D. Burago, Y. Burago,
S. Ivanov, *A Course in Metric Geometry*, 2001, Corollary 10.9.13). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.setOf_isRegularPoint_eq_iInter
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) :
    {p : X | IsRegularPoint n p} = ⋂ k : ℕ, {p | IsStrained κ n (1 / ((k : ℝ) + 1)) p} ∧
      ∀ k : ℕ, IsOpen {p : X | IsStrained κ n (1 / ((k : ℝ) + 1)) p} ∧
        Dense {p : X | IsStrained κ n (1 / ((k : ℝ) + 1)) p} := by
  refine ⟨?_, fun k => H.isOpen_and_dense_isStrained hn (by positivity)⟩
  ext p
  rw [mem_ofPred_eq, H.isRegularPoint_iff_forall_isStrained κ hn, mem_iInter]
  refine ⟨fun h k => h _ (by positivity), fun h ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (h k).mono hk.le

variable (κ) in
/-- The regular points of an Alexandrov space of dimension `n` form a `G_δ`-set. -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.isGδ_isRegularPoint
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) : IsGδ {p : X | IsRegularPoint n p} := by
  obtain ⟨h1, h2⟩ := H.setOf_isRegularPoint_eq_iInter κ hn
  rw [h1]
  exact .iInter_of_isOpen fun k => (h2 k).1

variable (κ) in
/-- **Regular points are dense** in every Alexandrov space of finite dimension `n` (D. Burago, Y.
Burago, S. Ivanov, *A Course in Metric Geometry*, 2001, Theorem 10.8.5 and Corollary 10.9.13). -/
theorem _root_.TopComb.AlexandrovSpaces.IsAlexandrov.dense_isRegularPoint
    [H : IsAlexandrov κ X] (hn : dimH (univ : Set X) = n) : Dense {p : X | IsRegularPoint n p} := by
  have := H.completeSpace
  obtain ⟨h1, h2⟩ := H.setOf_isRegularPoint_eq_iInter κ hn
  rw [h1]
  exact dense_iInter_of_isOpen (fun k => (h2 k).1) fun k => (h2 k).2

end Alexandrov

end TopComb.AlexandrovRegularPoints
