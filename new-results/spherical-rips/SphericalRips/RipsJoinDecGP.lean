import SphericalRips.RipsJoinDecMap
import SphericalRips.RipsJoinDecDenseVR
import SphericalRips.RipsJoinPent
import TopComb.Rips.Critical.RegularSimplex

/-!
# The dense vertex set in general position and the zero slice `Z_r` (Theorem `thm:join`)

Manuscript, §`subsec:join`: *choose a countable dense subset `D ⊂ S^n` in which every set of at
most `d = n + 1` distinct points is linearly independent.*

* `IsGenPos D`: `D` is dense in `S^n` and every set of at most `n + 1` points of `D` is linearly
  independent.
* `exists_isGenPos`: such a set exists, by choosing one point in each ball of a
  sequence of shrinking balls around a dense sequence, avoiding the finitely many proper
  subspaces spanned by at most `n` previously chosen points.
* `genFaces_vrD`: for such `D`, the faces of `VR(D; r)` are in general position (no balanced
  vector on at most `n + 1` of their points), which makes the tilt of `thm:join` well defined.
* `zSlice D r`: the zero slice `Z_r`, the points of `|VR(D; r)|` with mean zero;
  `nonempty_zSlice`: it is nonempty for `r > ζ_n` (perturb a regular simplex into `D`).
-/

noncomputable section

open Set Topology Filter Real AbstractSimplicialComplex TopComb TopComb.Rips
open scoped RealInnerProductSpace

namespace SphericalRips.JoinDec

open Law

variable {n : ℕ}

/-- The unit vector of a point of the geodesic sphere `S^n`. -/
def Eg (y : GeoSphere n) : Eu (n + 1) := (y.toSphere : Eu (n + 1))

theorem norm_Eg (y : GeoSphere n) : ‖Eg y‖ = 1 := by
  simp [Eg]

theorem Eg_injective : Function.Injective (Eg (n := n)) := fun _ _ h => Subtype.ext h

theorem dist_eq_arccos_Eg (y z : GeoSphere n) : dist y z = arccos ⟪Eg y, Eg z⟫ :=
  geo_dist_eq_arccos y z

/-- Chord and geodesic distance: `‖y - z‖ ≤ d(y, z)`. -/
theorem norm_Eg_sub_le (y z : GeoSphere n) : ‖Eg y - Eg z‖ ≤ dist y z := by
  rw [GeoSphere.dist_eq_theta]
  exact GeoSphere.chord_le_theta y.toSphere z.toSphere

/-- The geodesic distance is at most `π/2` times the chord. -/
theorem dist_le_norm_Eg_sub (y z : GeoSphere n) : dist y z ≤ π / 2 * ‖Eg y - Eg z‖ := by
  rw [GeoSphere.dist_eq_theta]
  exact GeoSphere.theta_le_mul_chord y.toSphere z.toSphere

/-- **General position** of a subset of `S^n`: dense, and every set of at most `n + 1` of its
points is linearly independent (manuscript, §`subsec:join`). -/
structure IsGenPos (D : Set (GeoSphere n)) : Prop where
  dense : Dense D
  indep : ∀ s : Finset (GeoSphere n), (s : Set (GeoSphere n)) ⊆ D → s.card ≤ n + 1 →
    LinearIndepOn ℝ Eg (s : Set (GeoSphere n))

/-- The vertex vectors of `VR(D; r)`. -/
def ED (D : Set (GeoSphere n)) : D → Eu (n + 1) := fun d => Eg d.1

/-! ## General position on the faces -/

/-- **The faces of `VR(D; r)` are in general position**: a balanced probability vector on the
points of a face uses at least `n + 2` of them. -/
theorem genFaces_vrD {D : Set (GeoSphere n)} (hD : IsGenPos D) (r : ℝ) (hr : 0 < r) :
    GenFaces (ED D) (vrD D r hr) := by
  classical
  intro τ _ p hp
  by_contra hlt
  push Not at hlt
  set S := spt Finset.univ p
  let s : Finset (GeoSphere n) := S.image fun i => (i.1 : GeoSphere n)
  have hinj : Function.Injective fun i : τ => (i.1 : GeoSphere n) :=
    fun a b h => Subtype.ext (Subtype.ext h)
  have hcard : s.card = S.card := Finset.card_image_of_injective _ hinj
  have hsD : (s : Set (GeoSphere n)) ⊆ D := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact i.1.2
  have hli := hD.indep s hsD (by omega)
  have hli' : LinearIndependent ℝ (fun i : S => fx (ED D) τ i) := by
    have := hli.comp (fun i : S => (⟨(i.1.1 : GeoSphere n), Finset.mem_image_of_mem _ i.2⟩ :
      (s : Set (GeoSphere n)))) fun a b h => Subtype.ext (hinj
        (congrArg (fun z : (s : Set (GeoSphere n)) => (z : GeoSphere n)) h))
    exact this
  rw [Fintype.linearIndependent_iff] at hli'
  have hsum : ∑ i : S, p i • fx (ED D) τ i = 0 := by
    rw [Finset.sum_coe_sort S fun i => p i • fx (ED D) τ i]
    rw [← hp.2.2.2]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have : p i = 0 := by
      by_contra h0
      exact hi (mem_spt.2 ⟨Finset.mem_univ _, h0⟩)
    rw [this, zero_smul]
  have h0 := hli' (fun i => p i) hsum
  have h1 : ∑ i ∈ (Finset.univ : Finset τ), p i = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by
      by_contra h0; exact hi (mem_spt.2 ⟨Finset.mem_univ _, h0⟩)]
    rw [← Finset.sum_coe_sort S p]
    exact Finset.sum_eq_zero fun i _ => h0 i
  rw [hp.2.2.1] at h1
  exact one_ne_zero h1

/-! ## Existence of a dense set in general position -/

/-- In every ball of `S^n` there is a point outside the span of every set of at most `n` points
of a given finite set. -/
theorem exists_avoid (F : Finset (GeoSphere n)) (c : GeoSphere n) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : GeoSphere n, dist p c < ε ∧ ∀ s ⊆ F, s.card ≤ n →
      Eg p ∉ Submodule.span ℝ (Eg '' (s : Set (GeoSphere n))) := by
  classical
  let T : Finset (Finset (GeoSphere n)) := F.powerset.filter fun s => s.card ≤ n
  let A : Set (Eu (n + 1)) := ⋃ s ∈ (T : Set (Finset (GeoSphere n))),
    (Submodule.span ℝ (Eg '' (s : Set (GeoSphere n))) : Set (Eu (n + 1)))
  have hA : interior A = ∅ := by
    refine interior_biUnion_of_isClosed (fun s _ => Submodule.isClosed_of_finiteDimensional _)
      (Set.Finite.countable (Finset.finite_toSet _)) fun s hs => ?_
    have hs' := (Finset.mem_filter.1 hs).2
    rw [(Submodule.isClosed_of_finiteDimensional _).isNowhereDense_iff]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' _
      (Set.nonempty_iff_ne_empty.2 hne)
    have h1 := finrank_span_le_card (R := ℝ) (Eg '' (s : Set (GeoSphere n)))
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 : (Eg '' (s : Set (GeoSphere n))).toFinset.card ≤ s.card := by
      rw [Set.toFinset_image, Finset.toFinset_coe]
      exact Finset.card_image_le
    omega
  set δ := min (1 / 2) (ε / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨v, hv, hvA⟩ : ∃ v ∈ Metric.ball (Eg c) δ, v ∉ A := by
    by_contra h
    push Not at h
    have : Eg c ∈ interior A :=
      mem_interior.2 ⟨_, h, Metric.isOpen_ball, Metric.mem_ball_self hδ0⟩
    rw [hA] at this
    exact this
  rw [Metric.mem_ball] at hv
  have hc1 : ‖Eg c‖ = 1 := norm_Eg c
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [dist_zero_left, hc1] at hv
    linarith [min_le_left (1 / 2 : ℝ) (ε / 4)]
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  let p : GeoSphere n := toGeo (‖v‖⁻¹ • v) hu
  have hp : Eg p = ‖v‖⁻¹ • v := toGeo_val _ hu
  refine ⟨p, ?_, fun s hs hcard hmem => hvA ?_⟩
  · have hchord : ‖Eg p - Eg c‖ ≤ 2 * ‖v - Eg c‖ := by
      rw [hp]
      have h1 : ‖‖v‖⁻¹ • v - v‖ = |1 - ‖v‖| := by
        rw [show ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - 1) • v by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, ← abs_norm v, ← abs_mul, abs_norm, sub_mul, inv_mul_cancel₀ hvn,
          one_mul, abs_sub_comm]
      have h2 : |1 - ‖v‖| ≤ ‖v - Eg c‖ := by
        have := abs_norm_sub_norm_le v (Eg c)
        rw [hc1, abs_sub_comm] at this
        exact this
      calc ‖‖v‖⁻¹ • v - Eg c‖ ≤ ‖‖v‖⁻¹ • v - v‖ + ‖v - Eg c‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * ‖v - Eg c‖ := by rw [h1]; linarith
    have hd := dist_le_norm_Eg_sub p c
    have h3 : ‖v - Eg c‖ < ε / 4 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le hv (min_le_right _ _)
    calc dist p c ≤ π / 2 * ‖Eg p - Eg c‖ := hd
      _ ≤ π / 2 * (2 * ‖v - Eg c‖) := mul_le_mul_of_nonneg_left hchord (by positivity)
      _ ≤ 4 / 2 * (2 * ‖v - Eg c‖) := by gcongr; exact pi_le_four
      _ < ε := by linarith
  · refine mem_iUnion₂.2 ⟨s, ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hs, hcard⟩)
    · have : v = ‖v‖ • Eg p := by rw [hp, smul_smul, mul_inv_cancel₀ hvn, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ hmem

/-- **A dense set in general position exists** (manuscript, §`subsec:join`). -/
theorem exists_isGenPos : ∃ D : Set (GeoSphere n), IsGenPos D := by
  classical
  have : TopologicalSpace.SeparableSpace (GeoSphere n) :=
    (GeoSphere.homeomorph n).symm.isEmbedding.separableSpace
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (GeoSphere n)
  let pick : ℕ → Finset (GeoSphere n) → GeoSphere n := fun k F =>
    (exists_avoid F (q k.unpair.1) (ε := 1 / ((k.unpair.2 : ℝ) + 1)) (by positivity)).choose
  have hpick : ∀ k F, dist (pick k F) (q k.unpair.1) < 1 / ((k.unpair.2 : ℝ) + 1) ∧
      ∀ s ⊆ F, s.card ≤ n → Eg (pick k F) ∉ Submodule.span ℝ (Eg '' (s : Set (GeoSphere n))) :=
    fun k F => (exists_avoid F (q k.unpair.1) (ε := 1 / ((k.unpair.2 : ℝ) + 1))
      (by positivity)).choose_spec
  let S : ℕ → Finset (GeoSphere n) := fun k => Nat.rec ∅ (fun k F => insert (pick k F) F) k
  have hS : ∀ k, S (k + 1) = insert (pick k (S k)) (S k) := fun k => rfl
  have hmono : Monotone S := monotone_nat_of_le_succ fun k => by
    rw [hS]; exact Finset.subset_insert _ _
  have hind : ∀ k, ∀ s ⊆ S k, s.card ≤ n + 1 →
      LinearIndepOn ℝ Eg (s : Set (GeoSphere n)) := by
    intro k
    induction k with
    | zero =>
      intro s hs _
      have : s = ∅ := Finset.subset_empty.1 hs
      subst this
      simp
    | succ k ih =>
      intro s hs hcard
      rw [hS] at hs
      by_cases hp : pick k (S k) ∈ s
      · have hs' : s.erase (pick k (S k)) ⊆ S k := by
          intro y hy
          obtain ⟨hne, hy⟩ := Finset.mem_erase.1 hy
          exact (Finset.mem_insert.1 (hs hy)).resolve_left hne
        have hcard' : (s.erase (pick k (S k))).card ≤ n := by
          rw [Finset.card_erase_of_mem hp]; omega
        have hli := ih _ hs' (by omega)
        have hnot := (hpick k (S k)).2 _ hs' hcard'
        rw [← Finset.insert_erase hp, Finset.coe_insert]
        exact (linearIndepOn_insert (by simp)).2 ⟨hli, hnot⟩
      · exact ih s (fun y hy => (Finset.mem_insert.1 (hs hy)).resolve_left
          fun h => hp (h ▸ hy)) hcard
  refine ⟨{y | ∃ k, y ∈ S k}, ⟨?_, ?_⟩⟩
  · rw [Metric.dense_iff]
    intro y ε hε
    obtain ⟨a, ha⟩ := hq.exists_dist_lt y (half_pos hε)
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt (half_pos hε)
    set k := Nat.pair a b
    have hk : k.unpair = (a, b) := Nat.unpair_pair a b
    refine ⟨pick k (S k), ?_, ⟨k + 1, by rw [hS]; exact Finset.mem_insert_self _ _⟩⟩
    have h1 := (hpick k (S k)).1
    rw [hk] at h1
    rw [Metric.mem_ball]
    calc dist (pick k (S k)) y ≤ dist (pick k (S k)) (q a) + dist (q a) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          refine add_lt_add (h1.trans ?_) (by rw [dist_comm]; exact ha)
          simpa using hb
      _ = ε := by ring
  · intro s hsD hcard
    have : ∀ y ∈ s, ∃ k, y ∈ S k := fun y hy => hsD hy
    choose! kf hkf using this
    refine hind (s.sup kf) s (fun y hy => hmono (Finset.le_sup hy) (hkf y hy)) hcard

/-! ## The zero slice -/

/-- **The zero slice** `Z_r`: the points of `|VR(D; r)|` with Euclidean mean zero. -/
abbrev zSlice (D : Set (GeoSphere n)) (r : ℝ) (hr : 0 < r) := ZSl (ED D) (vrD D r hr)

/-- The vertices of the regular simplex form a positive basis. -/
theorem isPosBasis_regularSimplex :
    IsPosBasis (fun i : Fin (n + 2) => (RegularSimplex.vertex n i : Eu (n + 1)))
      Finset.univ := by
  classical
  set x := fun i : Fin (n + 2) => (RegularSimplex.vertex n i : Eu (n + 1))
  have hnorm : ∀ i, ⟪x i, x i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq]
    simp [x]
  refine ⟨by simp, ?_, ⟨fun _ => 1 / ((n : ℝ) + 2), ⟨fun _ => by positivity,
    fun i hi => absurd (Finset.mem_univ i) hi, ?_, ?_⟩, fun i _ => by positivity⟩⟩
  · rw [eq_bot_iff]
    rintro δ ⟨-, hsum, hlin⟩
    ext j
    have hj := congrArg (fun v => ⟪v, x j⟫) hlin
    simp only [sum_inner, inner_smul_left, inner_zero_left, RCLike.conj_to_real] at hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hnorm] at hj
    have hne : ∀ i ∈ Finset.univ.erase j, δ i * ⟪x i, x j⟫ = δ i * (-1 / ((n : ℝ) + 1)) :=
      fun i hi => by rw [RegularSimplex.inner_vertex_ne (Finset.ne_of_mem_erase hi)]
    rw [Finset.sum_congr rfl hne, ← Finset.sum_mul] at hj
    have hs : ∑ i ∈ Finset.univ.erase j, δ i = -δ j := by
      have := Finset.add_sum_erase _ δ (Finset.mem_univ j)
      linarith
    rw [hs] at hj
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp at hj
    simp only [Pi.zero_apply]
    nlinarith
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  · rw [← Finset.smul_sum]
    simp only [x]
    rw [RegularSimplex.sum_vertex, smul_zero]

end SphericalRips.JoinDec
