module

public import NormedGH.Jung
public import NormedGH.Webster
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TopComb.GromovHausdorff.Hausdorff

/-!
# The weak estimate: Lemmas 3.2, 3.3, Theorem 3.1 and Corollary 3.5

Section 3 of arXiv:2607.18447, for a finite-dimensional real normed space `V`.

* `lemma_3_2`, `lemma_3_3`: the estimates of the paper for a map `f : V → V` with `dis f < C`
  and any map `f* : V → V` such that `f*(v) ∈ conv f(S_v)` for a finite set `S_v` with
  `diam S_v < ε` and `|v y| < ε` for `y ∈ S_v`. The paper's piecewise affine map on a
  triangulation is of this form (`S_v` the vertices of a simplex containing `v`).
* `exists_continuous_map_near`: from `f` with `dis f < C`, a continuous map `g : V → V` of finite
  distortion each of whose values lies within `J_s(V)(C + 6ε) + δ` of a point `f(y)`. It is
  `g(v) = ∑ φ_i(v) z_i` for a partition of unity `φ` subordinate to the `ε`-balls `B(i; ε)`,
  `i ∈ V`, where `z_i` is a relative Chebyshev center of `f(N_i)` in `conv f(N_i)` for the finite
  set `N_i` of indices whose supports meet `B̄(i; 2ε)`. If `φ_i(v), φ_{i₀}(v) ≠ 0`, then
  `i₀ ∈ N_i`, so every `z_i` with `φ_i(v) ≠ 0` lies in the ball around `f(i₀)` of radius
  `J_s(V) diam f(N_i) + δ`; the ball is convex. In place of Gulevich's theorem (Theorem 2.6) this
  uses only the definition of `J_s(V)` (`relChebyshevRadius_convexHull_le`).
* `theorem_3_1`: `d_H(V, X) ≤ 2 J_s(V) d_GH(V, X)` for nonempty `X ⊆ V`; with Lemma 3.3 and
  Lemma 3.4 the map `g` is onto, so `d_H(V, X) ≤ J_s(V)(C + 6ε) + δ`.
* `corollary_3_5`: the three finiteness conditions are equivalent.
-/

@[expose] public section

open Metric Set Module TopComb

namespace NormedGH

/-- The pointwise form of `dis f < C`. -/
theorem abs_dist_sub_dist_lt_of_mapEDistortion_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {C : ℝ} (hf : mapEDistortion f < ENNReal.ofReal C)
    (x x' : X) : |dist x x' - dist (f x) (f x')| < C := by
  have h := (edist_dist_le_mapEDistortion f x x').trans_lt hf
  rwa [edist_lt_ofReal, Real.dist_eq] at h

theorem pos_of_mapEDistortion_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {C : ℝ} (hf : mapEDistortion f < ENNReal.ofReal C) : 0 < C :=
  ENNReal.ofReal_pos.1 (bot_le.trans_lt hf)

/-- A finite set whose pairwise distances are `< r` has diameter `< r`. -/
theorem diam_lt_of_forall_dist_lt {E : Type*} [PseudoMetricSpace E] {S : Finset E} {r : ℝ}
    (hr : 0 < r) (h : ∀ a ∈ S, ∀ b ∈ S, dist a b < r) : diam (S : Set E) < r := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using hr
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image (S ×ˢ S) (fun p : E × E ↦ dist p.1 p.2) (hS.product hS)
  have hp' := Finset.mem_product.1 hp
  refine lt_of_le_of_lt (diam_le_of_forall_dist_le dist_nonneg fun a ha b hb ↦ ?_)
    (h _ hp'.1 _ hp'.2)
  exact hmax (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Lemma 3.2 of arXiv:2607.18447**, for the convex hull of the image of a finite set: if
`dis f < C` and `diam S < ε`, then `diam conv f(S) < C + ε`. In the paper `S` is the vertex set
of a simplex `Δ` and `conv f(S) = f*(Δ)`. -/
theorem lemma_3_2 {f : V → V} {C ε : ℝ} (hf : mapEDistortion f < ENNReal.ofReal C)
    {S : Finset V} (hS : diam (S : Set V) < ε) :
    diam (convexHull ℝ (f '' S)) < C + ε := by
  classical
  have hC := pos_of_mapEDistortion_lt hf
  have hε : 0 < ε := diam_nonneg.trans_lt hS
  have hb : Bornology.IsBounded (S : Set V) := S.finite_toSet.isBounded
  rw [convexHull_diam, ← Finset.coe_image]
  refine diam_lt_of_forall_dist_lt (by linarith) fun a ha b hb' ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb'
  have h1 := (abs_lt.1 (abs_dist_sub_dist_lt_of_mapEDistortion_lt hf x y)).1
  have h2 := dist_le_diam_of_mem hb hx hy
  linarith

/-- **Lemma 3.3 of arXiv:2607.18447**, for every map `f*` with `f*(v) ∈ conv f(S_v)`: if
`dis f < C` and every `v` has a nonempty finite set `S_v` with `diam S_v < ε`, `|v y| < ε` for
`y ∈ S_v`, and `f*(v) ∈ conv f(S_v)`, then `dis f* ≤ 3C + 4ε`. -/
theorem lemma_3_3 {f fstar : V → V} {C ε : ℝ} (hf : mapEDistortion f < ENNReal.ofReal C)
    (S : V → Finset V) (hSne : ∀ v, (S v).Nonempty) (hSdiam : ∀ v, diam (S v : Set V) < ε)
    (hSv : ∀ v, ∀ y ∈ S v, dist v y < ε) (hmem : ∀ v, fstar v ∈ convexHull ℝ (f '' S v)) :
    mapEDistortion fstar ≤ ENNReal.ofReal (3 * C + 4 * ε) := by
  -- `|f*(v) f(y)| < C + ε` for `y ∈ S_v`, by Lemma 3.2.
  have hnear : ∀ v, ∀ y ∈ S v, dist (fstar v) (f y) < C + ε := fun v y hy ↦
    lt_of_le_of_lt (dist_le_diam_of_mem
      (isBounded_convexHull.2 ((S v).finite_toSet.image f).isBounded) (hmem v)
      (subset_convexHull ℝ _ (mem_image_of_mem f hy))) (lemma_3_2 hf (hSdiam v))
  refine mapEDistortion_le_iff.2 fun v₁ v₂ ↦ ?_
  obtain ⟨y₁, hy₁⟩ := hSne v₁
  obtain ⟨y₂, hy₂⟩ := hSne v₂
  have h₁ := hnear v₁ y₁ hy₁
  have h₂ := hnear v₂ y₂ hy₂
  have e₁ := hSv v₁ y₁ hy₁
  have e₂ := hSv v₂ y₂ hy₂
  have hfy := abs_lt.1 (abs_dist_sub_dist_lt_of_mapEDistortion_lt hf y₁ y₂)
  rw [edist_dist, Real.dist_eq]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ⟨?_, ?_⟩)
  · linarith [dist_triangle4 (fstar v₁) (f y₁) (f y₂) (fstar v₂), dist_triangle4 y₁ v₁ v₂ y₂,
      dist_comm v₁ y₁, dist_comm (fstar v₂) (f y₂)]
  · linarith [dist_triangle4 v₁ y₁ y₂ v₂, dist_triangle4 (f y₁) (fstar v₁) (fstar v₂) (f y₂),
      dist_comm v₂ y₂, dist_comm (fstar v₁) (f y₁)]

variable [FiniteDimensional ℝ V]

/-- The map of the proof of Theorem 3.1 of arXiv:2607.18447: from `f : V → V` with `dis f < C`
and `ε, δ > 0`, a continuous map `g : V → V` of finite distortion such that every `g(v)` is
within `J_s(V)(C + 6ε) + δ` of a point of the image of `f`. -/
theorem exists_continuous_map_near {f : V → V} {C : ℝ} (hf : mapEDistortion f < ENNReal.ofReal C)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ g : V → V, Continuous g ∧ mapEDistortion g ≠ ⊤ ∧
      ∀ v, ∃ y, dist (g v) (f y) ≤ relJungConst V * (C + 6 * ε) + δ := by
  classical
  have hC := pos_of_mapEDistortion_lt hf
  have hJ : 0 ≤ relJungConst V := relJungConst_nonneg
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : V ↦ ball i ε) (fun _ ↦ isOpen_ball)
    (fun v _ ↦ mem_iUnion.2 ⟨v, mem_ball_self hε⟩)
  -- `N i`: the indices whose supports meet `B̄(i; 2ε)`.
  set N : V → Set V := fun i ↦ {j | (tsupport (φ j) ∩ closedBall i (2 * ε)).Nonempty}
  have hNfin : ∀ i, (N i).Finite := fun i ↦
    φ.locallyFinite_tsupport.finite_nonempty_inter_compact (isCompact_closedBall i (2 * ε))
  have hsupp : ∀ j v, φ j v ≠ 0 → v ∈ tsupport (φ j) := fun j v h ↦ subset_tsupport _ h
  have hball : ∀ j v, v ∈ tsupport (φ j) → dist v j < ε := fun j v h ↦ hφ j h
  have hN3 : ∀ i, ∀ j ∈ N i, dist j i < 3 * ε := by
    rintro i j ⟨p, hp, hpi⟩
    have := hball j p hp
    rw [mem_closedBall] at hpi
    linarith [dist_triangle j p i, dist_comm j p]
  have hself : ∀ i v, φ i v ≠ 0 → i ∈ N i := fun i v h ↦
    ⟨v, hsupp i v h, by rw [mem_closedBall]; linarith [hball i v (hsupp i v h)]⟩
  -- the diameter of `f(N i)`
  have hdiamN : ∀ i, diam (f '' N i) ≤ 6 * ε + C := by
    intro i
    refine diam_le_of_forall_dist_le (by linarith) ?_
    rintro _ ⟨j, hj, rfl⟩ _ ⟨j', hj', rfl⟩
    have h1 := (abs_lt.1 (abs_dist_sub_dist_lt_of_mapEDistortion_lt hf j j')).1
    linarith [hN3 i j hj, hN3 i j' hj', dist_triangle_right j j' i]
  have hex : ∀ v, ∃ i, φ i v ≠ 0 := by
    intro v
    by_contra! h
    have := φ.sum_eq_one (mem_univ v)
    rw [finsum_eq_zero_of_forall_eq_zero h] at this
    exact zero_ne_one this
  -- relative Chebyshev centers
  have hcenter : ∀ i, ∃ z ∈ convexHull ℝ (f '' N i),
      ∀ j ∈ N i, dist (f j) z < relJungConst V * (6 * ε + C) + δ := by
    intro i
    have hNe : (N i).Nonempty := by
      obtain ⟨j, hj⟩ := hex i
      exact ⟨j, i, hsupp j i hj, mem_closedBall_self (by linarith)⟩
    have hb : Bornology.IsBounded (f '' N i) := ((hNfin i).image f).isBounded
    have hR := relChebyshevRadius_convexHull_le hb (hNe.image f)
    have hlt : relChebyshevRadius (convexHull ℝ (f '' N i)) (f '' N i) <
        ENNReal.ofReal (relJungConst V * (6 * ε + C) + δ) := by
      refine hR.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
      nlinarith [hdiamN i]
    obtain ⟨z, hz, hzd⟩ := exists_forall_dist_lt_of_relChebyshevRadius_lt hlt
    exact ⟨z, hz, fun j hj ↦ hzd _ (mem_image_of_mem f hj)⟩
  choose z hzconv hzdist using hcenter
  set g : V → V := fun v ↦ ∑ᶠ i, φ i v • z i
  have hg : Continuous g := φ.continuous_finsum_smul fun i x _ ↦ continuousAt_const
  -- the sets `S v`
  have hIfin : ∀ v, {i | φ i v ≠ 0}.Finite := fun v ↦ φ.locallyFinite.point_finite v
  set S : V → Finset V := fun v ↦
    ((hIfin v).biUnion fun i _ ↦ hNfin i).toFinset
  have hmemS : ∀ v y, y ∈ S v ↔ ∃ i, φ i v ≠ 0 ∧ y ∈ N i := fun v y ↦ by
    simp [S]
  have hSv : ∀ v, ∀ y ∈ S v, dist v y < 4 * ε := by
    intro v y hy
    obtain ⟨i, hi, hyi⟩ := (hmemS v y).1 hy
    linarith [hball i v (hsupp i v hi), hN3 i y hyi, dist_triangle_right v y i]
  have hSne : ∀ v, (S v).Nonempty := fun v ↦ by
    obtain ⟨i, hi⟩ := hex v
    exact ⟨i, (hmemS v i).2 ⟨i, hi, hself i v hi⟩⟩
  have hSdiam : ∀ v, diam (S v : Set V) < 8 * ε := fun v ↦
    diam_lt_of_forall_dist_lt (by linarith) fun a ha b hb ↦ by
      linarith [hSv v a ha, hSv v b hb, dist_triangle_left a b v]
  have hgmem : ∀ v, g v ∈ convexHull ℝ (f '' S v) := fun v ↦
    φ.finsum_smul_mem_convex (g := fun i _ ↦ z i) (mem_univ v) (fun i hi ↦ convexHull_mono
      (image_mono fun y hy ↦ (hmemS v y).2 ⟨i, hi, hy⟩) (hzconv i)) (convex_convexHull ℝ _)
  have hdis := lemma_3_3 hf S hSne hSdiam (fun v y hy ↦ (hSv v y hy).trans (by linarith)) hgmem
  refine ⟨g, hg, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdis, fun v ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hex v
  refine ⟨i₀, ?_⟩
  have : g v ∈ closedBall (f i₀) (relJungConst V * (C + 6 * ε) + δ) := by
    refine φ.finsum_smul_mem_convex (g := fun i _ ↦ z i) (mem_univ v) (fun i hi ↦ ?_)
      (convex_closedBall _ _)
    have hi₀N : i₀ ∈ N i := ⟨v, hsupp i₀ v hi₀, by
      rw [mem_closedBall]; linarith [hball i v (hsupp i v hi)]⟩
    rw [mem_closedBall, dist_comm]
    linarith [hzdist i i₀ hi₀N]
  exact this

/-- **Theorem 3.1 of arXiv:2607.18447.** For a nonempty subset `X` of a finite-dimensional normed
space `V`, `d_GH(V, X) ≥ d_H(V, X) / (2 J_s(V))`, in the form
`d_H(V, X) ≤ 2 J_s(V) d_GH(V, X)`. -/
theorem theorem_3_1 (X : Set V) (hX : X.Nonempty) :
    hausdorffEDist (univ : Set V) X ≤
      2 * ENNReal.ofReal (relJungConst V) * correspondenceEGHDist V X := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [hX.eq_univ, hausdorffEDist_self]; exact bot_le
  set J := relJungConst V
  have hJ1 : J ≤ 1 := relJungConst_le_one
  have hJ0 : 0 < J := lt_of_lt_of_le (by norm_num) half_le_relJungConst
  set d := correspondenceEGHDist V X
  rcases eq_or_ne d ⊤ with hd | hd
  · rw [hd, ENNReal.mul_top (by simp [hJ0])]; exact le_top
  set d' := d.toReal
  have hdd : d = ENNReal.ofReal d' := (ENNReal.ofReal_toReal hd).symm
  -- The estimate for one `C > 2 d_GH(V, X)` and `ε, δ > 0`.
  have key : ∀ C : ℝ, 2 * d < ENNReal.ofReal C → ∀ ε > 0, ∀ δ > 0,
      hausdorffEDist (univ : Set V) X ≤ ENNReal.ofReal (J * (C + 6 * ε) + δ) := by
    intro C hC ε hε δ hδ
    have hinf : (⨅ (R : Set (V × X)) (_ : IsCorrespondence R), edistortion R) <
        ENNReal.ofReal C := by
      rwa [show d = _ from correspondenceEGHDist_def V X, mul_comm,
        ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top] at hC
    obtain ⟨R, hR'⟩ := iInf_lt_iff.1 hinf
    obtain ⟨hR, hRC⟩ := iInf_lt_iff.1 hR'
    let f : V → V := fun v ↦ ((hR.exists_right v).choose : V)
    have hfR : ∀ v, (v, (hR.exists_right v).choose) ∈ R := fun v ↦
      (hR.exists_right v).choose_spec
    have hfX : ∀ v, f v ∈ X := fun v ↦ ((hR.exists_right v).choose).2
    have hf : mapEDistortion f < ENNReal.ofReal C :=
      lt_of_le_of_lt (mapEDistortion_le_iff.2 fun v v' ↦
        edist_dist_le_edistortion (hfR v) (hfR v')) hRC
    obtain ⟨g, hg, hgdis, hgnear⟩ := exists_continuous_map_near hf hε hδ
    have hsurj := (lemma_3_4 g hg le_rfl hgdis).2
    refine hausdorffEDist_le_of_mem_edist (fun p _ ↦ ?_) fun x hx ↦ ⟨x, mem_univ x, by simp⟩
    obtain ⟨v, rfl⟩ := hsurj p
    obtain ⟨y, hy⟩ := hgnear v
    exact ⟨f y, hfX y, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hy⟩
  rw [hdd, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη' : (0 : ℝ) < η := hη
  have h := key (2 * d' + η / 2) (by
      rw [hdd, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
    (η / 24) (by positivity) (η / 4) (by positivity)
  refine h.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have hd0 : 0 ≤ d' := ENNReal.toReal_nonneg
  nlinarith

/-- A nonempty pseudometric space and an empty one are at correspondence Gromov–Hausdorff
distance `∞`: there is no correspondence between them. -/
theorem correspondenceEGHDist_eq_top_of_isEmpty (Z Y : Type*) [PseudoMetricSpace Z]
    [PseudoMetricSpace Y] [IsEmpty Z] [Nonempty Y] : correspondenceEGHDist Z Y = ⊤ := by
  have h : (⨅ (C : Set (Z × Y)) (_ : IsCorrespondence C), edistortion C) = ⊤ := by simp
  rw [correspondenceEGHDist_def, h, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]

/-- `d_GH(X, V) ≤ d_H(X, V)` for a subset `X` of a pseudometric space `V`. -/
theorem correspondenceEGHDist_le_hausdorffEDist_univ {E : Type*} [PseudoMetricSpace E]
    (X : Set E) : correspondenceEGHDist X E ≤ hausdorffEDist X univ := by
  have h := TopComb.correspondenceEGHDist_le_hausdorffEDist_range
    (isometry_subtype_coe (s := X)) (isometry_id (α := E))
  rwa [Subtype.range_coe, range_id] at h

/-- **Corollary 3.5 of arXiv:2607.18447.** For `X ⊆ V` the following are equivalent: `X` is an
`ε`-net in `V` for some `ε > 0`; `d_H(X, V) < ∞`; `d_GH(X, V) < ∞`. -/
theorem corollary_3_5 (X : Set V) :
    ((∃ ε > 0, ∀ v : V, ∃ x ∈ X, dist v x ≤ ε) ↔ hausdorffEDist X univ ≠ ⊤) ∧
      (hausdorffEDist X univ ≠ ⊤ ↔ correspondenceEGHDist X V ≠ ⊤) := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · have : IsEmpty (∅ : Set V) := isEmpty_coe_sort.mpr rfl
    have hGH : correspondenceEGHDist (∅ : Set V) V = ⊤ :=
      correspondenceEGHDist_eq_top_of_isEmpty _ _
    simp only [hausdorffEDist_comm (s := ∅), hausdorffEDist_empty univ_nonempty, hGH, ne_eq,
      not_true_eq_false, iff_false, mem_empty_iff_false, false_and, exists_false, not_exists,
      not_and, iff_self, and_true]
    exact fun ε _ h ↦ by simpa using h 0
  have h12 : (∃ ε > 0, ∀ v : V, ∃ x ∈ X, dist v x ≤ ε) ↔ hausdorffEDist X univ ≠ ⊤ := by
    constructor
    · rintro ⟨ε, -, hε⟩
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ε)) ?_
      rw [hausdorffEDist_comm]
      refine hausdorffEDist_le_of_mem_edist (fun v _ ↦ ?_) fun x hx ↦ ⟨x, mem_univ x, by simp⟩
      obtain ⟨x, hx, hvx⟩ := hε v
      exact ⟨x, hx, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hvx⟩
    · intro h
      have hH : hausdorffEDist (univ : Set V) X ≠ ⊤ := by rwa [hausdorffEDist_comm]
      set H := hausdorffEDist (univ : Set V) X
      refine ⟨(H + 1).toReal, ENNReal.toReal_pos (by simp) (by simp [hH]), fun v ↦ ?_⟩
      obtain ⟨x, hx, hvx⟩ := exists_edist_lt_of_hausdorffEDist_lt (mem_univ v)
        (ENNReal.lt_add_right hH one_ne_zero)
      refine ⟨x, hx, ?_⟩
      rw [edist_dist] at hvx
      exact (ENNReal.ofReal_le_iff_le_toReal (by simp [hH])).1 hvx.le
  refine ⟨h12, ⟨fun h ↦ ne_top_of_le_ne_top h ?_, fun h ↦ ?_⟩⟩
  · exact correspondenceEGHDist_le_hausdorffEDist_univ X
  · have h31 := theorem_3_1 X hX
    rw [correspondenceEGHDist_comm] at h31
    rw [hausdorffEDist_comm]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h) h31

end NormedGH
