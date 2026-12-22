module

public import GHSpheres.KatzCluster
public import GHSpheres.KatzPacking
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.PartitionOfUnity

@[expose] public section

/-!
# The space of admissible vertices opposite a family of triangles

For Remark 5.7 of arXiv:2301.00246, consider three nonempty finite clusters of points on
the two-sphere. A fourth vertex must respect the strict diameter bound and span a
tetrahedron about zero with every transverse triangle. Among these triangles take the
one farthest from the origin. The negative of its closest point gives a direction
towards which all admissible vertices can move by normalized straight segments.
-/

noncomputable section
namespace GHSpheres.Katz

open Finset
open scoped Classical RealInnerProductSpace

local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- The transverse triangles of three clusters satisfy this exchange condition.
A given vertex can replace the member of its own cluster in any triangle. -/
structure Facets (B : Finset E) (F : Finset (Finset E)) : Prop where
  nonempty : F.Nonempty
  sub : ∀ T ∈ F, T ⊆ B
  card : ∀ T ∈ F, T.card = 3
  swap : ∀ T ∈ F, ∀ v ∈ B, ∃ a ∈ T, insert v (T.erase a) ∈ F

/-- The possible positions of a fourth vertex for the prescribed triangles. -/
def region (q : ℝ) (B : Finset E) (F : Finset (Finset E)) : Set E :=
  {x | ‖x‖ = 1 ∧ (∀ v ∈ B, -q < ⟪x, v⟫) ∧
    ∀ T ∈ F, Base (insert x B) (insert x T)}

namespace Facets

variable {B : Finset E} {F : Finset (Finset E)} {q : ℝ} {x m : E} {T : Finset E}

private theorem insert_small (h : Small B) (hx : ‖x‖ = 1)
    (hd : ∀ v ∈ B, -cutoff < ⟪x, v⟫) : Small (insert x B) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hx
    exact h.unit _ ha
  intro a ha b hb
  rcases mem_insert.mp ha with rfl | haB
  · rcases mem_insert.mp hb with rfl | hb
    · rw [real_inner_self_eq_norm_sq, hx, one_pow, cutoff]
      linarith [show 0 < 1 / Real.sqrt 5 by positivity]
    exact hd _ hb
  rcases mem_insert.mp hb with rfl | hb
  · rw [real_inner_comm]
    exact hd _ haB
  exact h.dot _ haB _ hb

/-- The nearest point to the origin in a triangle supports the triangle. -/
private theorem support (h : Facets B F) (hT : T ∈ F) :
    ∃ m ∈ convexHull ℝ (T : Set E), ∀ v ∈ T, ‖m‖ ^ 2 ≤ ⟪m, v⟫ := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < T.card by rw [h.card T hT]; decide)
  have hc := convex_convexHull ℝ (T : Set E)
  obtain ⟨m, hm, he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨a, subset_convexHull ℝ (T : Set E) ha⟩
    ((T.finite_toSet.isCompact_convexHull ℝ).isComplete) hc 0
  refine ⟨m, hm, fun v hv => ?_⟩
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc hm).mp he v
    (subset_convexHull ℝ (T : Set E) hv)
  rwa [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, neg_nonpos,
    sub_nonneg] at hs

private theorem norm_pos (h : Facets B F) (hs : Small B) (hT : T ∈ F)
    (hm : m ∈ convexHull ℝ (T : Set E)) : 0 < ‖m‖ := by
  apply norm_pos_iff.mpr
  rintro rfl
  have ht := hs.of_subset (h.sub _ hT)
  have := four_le_card ht.unit ht.half hm
  rw [h.card _ hT] at this
  contradiction

private theorem outside (h : Facets B F) (hT : T ∈ F) (hx : x ∈ region q B F) :
    x ∉ T := by
  intro ha
  have hh := (hx.2.2 _ hT).card
  rw [insert_eq_of_mem ha, h.card _ hT] at hh
  contradiction

private theorem inward (h : Facets B F) (hs : Small B) (hT : T ∈ F)
    (hm : m ∈ convexHull ℝ (T : Set E)) (hd : ∀ v ∈ T, ‖m‖ ^ 2 ≤ ⟪m, v⟫)
    (hq : 0 < q) (hcut : q ≤ cutoff) (hx : x ∈ region q B F) :
    ‖m‖ ^ 2 < q * ⟪x, -m⟫ := by
  have ht := (insert_small hs hx.1
    (fun v hv => (neg_le_neg hcut).trans_lt (hx.2.1 v hv))).of_subset (hx.2.2 _ hT).sub
  have hp : ∀ a ∈ insert x T, -q < ⟪x, a⟫ := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · rw [real_inner_self_eq_norm_sq, hx.1, one_pow]
      linarith
    exact hx.2.1 _ (h.sub _ hT ha)
  obtain ⟨w, hw, -, hw0⟩ := tetra_weights ht.unit ht.half (hx.2.2 _ hT).zero
    (hx.2.2 _ hT).card
  have hwt (v : E) (hv : v ∈ T) := hw v (mem_insert_of_mem hv)
  have hne : T.Nonempty := card_pos.mp (by rw [h.card _ hT]; decide)
  have hw2 := sum_lt_sum_of_nonempty hne fun v hv =>
    mul_lt_mul_of_pos_left (hp v (mem_insert_of_mem hv)) (hwt v hv)
  have hw3 := sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hd v hv) (hwt v hv).le
  rw [← sum_mul] at hw2 hw3
  rw [sum_insert (h.outside hT hx)] at hw0
  have hu := congrArg (fun y => ⟪x, y⟫) hw0
  have hv := congrArg (fun y => ⟪m, y⟫) hw0
  simp only [inner_add_right, inner_sum, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx.1, one_pow, inner_zero_right] at hu hv
  have hs₁ : w x < q * ∑ y ∈ T, w y := by linarith only [hw2, hu]
  have hs₂ : ‖m‖ ^ 2 * (∑ y ∈ T, w y) ≤ w x * ⟪x, -m⟫ := by
    rw [inner_neg_right, real_inner_comm m x]
    linarith only [hw3, hv]
  apply lt_of_mul_lt_mul_left _ (hw x (mem_insert_self _ _)).le
  have ht₁ := mul_lt_mul_of_pos_left hs₁ (pow_pos (h.norm_pos hs hT hm) 2)
  have ht₂ := mul_le_mul_of_nonneg_left hs₂ hq.le
  linarith only [ht₁, ht₂]


private theorem two_norm (hs : Small B) (he : T ⊆ B) (hc : T.card = 2)
    (hm : m ∈ convexHull ℝ (T : Set E)) : 1 / 2 ≤ ‖m‖ := by
  obtain ⟨v, u, hne, rfl⟩ := card_eq_two.mp hc
  have hv := he (mem_insert_self v {u})
  have hu := he (mem_insert_of_mem (mem_singleton_self u))
  obtain ⟨w, -, hsum, hw⟩ := Finset.mem_convexHull'.mp hm
  rw [sum_pair hne] at hsum hw
  have hi : ⟪v + u, m⟫ = 1 + ⟪v, u⟫ := by
    rw [← hw]
    simp only [inner_add_right, real_inner_smul_right, inner_add_left,
      real_inner_self_eq_norm_sq, hs.unit v hv, hs.unit u hu, one_pow, real_inner_comm v u]
    linear_combination (1 + ⟪v, u⟫) * hsum
  have he : ‖v + u‖ ^ 2 = 2 * ⟪v + u, m⟫ := by
    rw [hi, norm_add_sq_real, hs.unit v hv, hs.unit u hu]
    ring
  have hp : 1 ≤ ‖v + u‖ := by nlinarith [hs.half v hv u hu, norm_nonneg (v + u)]
  have hle := (le_abs_self _).trans (abs_real_inner_le_norm (v + u) m)
  apply le_of_mul_le_mul_left _ (show 0 < ‖v + u‖ by linarith)
  nlinarith

private theorem projection_lt (h : Facets B F) (hs : Small B) (hT : T ∈ F)
    (hm : m ∈ convexHull ℝ (T : Set E)) (hd : ∀ v ∈ T, ‖m‖ ^ 2 ≤ ⟪m, v⟫)
    (hq : 0 < q) (hcut : q ≤ cutoff) (hx : x ∈ region q B F) : ‖m‖ < q := by
  have hin := h.inward hs hT hm hd hq hcut hx
  have he := (le_abs_self _).trans (abs_real_inner_le_norm x (-m))
  rw [hx.1, one_mul, norm_neg] at he
  apply lt_of_mul_lt_mul_right _ (norm_nonneg m)
  rw [← sq]
  exact hin.trans_le (mul_le_mul_of_nonneg_left he hq.le)

private theorem strict_support (h : Facets B F) (hs : Small B) (hT : T ∈ F)
    (hm : m ∈ convexHull ℝ (T : Set E)) (hl : ‖m‖ < 1 / 2)
    {u : E} (hd : ∀ v ∈ T, ‖u‖ ^ 2 ≤ ⟪u, v⟫)
    (he : ∃ v ∈ T, ‖u‖ ^ 2 < ⟪u, v⟫) : ‖u‖ < ‖m‖ := by
  obtain ⟨v, hv, hv'⟩ := he
  obtain ⟨w, hw, hw1, hw0⟩ := Finset.mem_convexHull'.mp hm
  have hwv : 0 < w v := by
    refine (hw v hv).lt_of_ne ?_
    intro hz
    apply hl.not_ge
    apply two_norm hs ((erase_subset v T).trans (h.sub T hT))
      (by rw [card_erase_of_mem hv, h.card _ hT])
    exact Finset.mem_convexHull'.mpr ⟨w, fun z h => hw z (mem_of_mem_erase h),
      (sum_erase T hz.symm).trans hw1,
      (sum_erase T (f := fun z => w z • z) (by rw [← hz, zero_smul])).trans hw0⟩
  have hs' := sum_lt_sum
    (fun z hz => mul_le_mul_of_nonneg_left (hd z hz) (hw z hz))
    ⟨v, hv, mul_lt_mul_of_pos_left hv' hwv⟩
  have hi : ‖u‖ ^ 2 < ⟪u, m⟫ := by
    rw [← hw0, inner_sum]
    simp only [real_inner_smul_right]
    simpa only [← sum_mul, hw1, one_mul] using hs'
  apply lt_of_mul_lt_mul_left _ (norm_nonneg u)
  rw [← sq]
  exact hi.trans_le ((le_abs_self _).trans (abs_real_inner_le_norm u m))

/-- A triangle maximizing the distance from the origin provides a common direction.
Its closest point has small inner product with each fixed vertex, while every
admissible vertex makes a sufficiently small angle with its negative. -/
theorem max_center (h : Facets B F) (hs : Small B) (hq : 0 < q) (hcut : q ≤ cutoff)
    (hne : (region q B F).Nonempty) :
    ∃ T ∈ F, ∃ m ∈ convexHull ℝ (T : Set E), 0 < ‖m‖ ∧ ‖m‖ < q ∧
      (∀ v ∈ B, ⟪m, v⟫ ≤ ‖m‖ ^ 2) ∧
      ∀ x ∈ region q B F, ‖m‖ ^ 2 < q * ⟪x, -m⟫ := by
  obtain ⟨x, hx⟩ := hne
  choose! p hm hd using fun T (hT : T ∈ F) => h.support hT
  obtain ⟨T, hT, hmax⟩ := F.exists_max_image (fun T => ‖p T‖) h.nonempty
  refine ⟨T, hT, p T, hm T hT, h.norm_pos hs hT (hm T hT),
    h.projection_lt hs hT (hm T hT) (hd T hT) hq hcut hx, ?_,
    fun z hz => h.inward hs hT (hm T hT) (hd T hT) hq hcut hz⟩
  intro v hv
  by_contra! he
  obtain ⟨a, -, ha⟩ := h.swap T hT v hv
  apply (hmax _ ha).not_gt
  exact h.strict_support hs ha (hm _ ha)
    ((h.projection_lt hs ha (hm _ ha) (hd _ ha) hq hcut hx).trans_le
      (hcut.trans cutoff_lt_half.le))
    (fun y hy => (mem_insert.mp hy).elim (fun e => e.symm ▸ he.le)
      (fun e => hd T hT y (mem_of_mem_erase e)))
    ⟨v, mem_insert_self _ _, he⟩


/-- Along a path of compatible points acute to the starting point, the choice
of the missing vertex is locally constant. -/
private theorem stay (h : Facets B F) (hs : Small B) (hcut : q ≤ cutoff)
    (hx : x ∈ region q B F) (f : unitInterval → E) (hf : Continuous f)
    (hf₀ : f 0 = x) (hu : ∀ t, ‖f t‖ = 1) (hd : ∀ t, ∀ v ∈ B, -q < ⟪f t, v⟫)
    (ha : ∀ t, 0 < ⟪x, f t⟫) (t : unitInterval) : f t ∈ region q B F := by
  refine ⟨hu t, hd t, ?_⟩
  intro T hT
  have sx := insert_small hs hx.1 (fun v hv => (neg_le_neg hcut).trans_lt (hx.2.1 v hv))
  have s (u) : Small (insert (f u) (insert x B)) := by
    apply insert_small sx (hu u)
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [real_inner_comm]
      exact (neg_neg_of_pos (show 0 < cutoff by unfold cutoff; positivity)).trans (ha u)
    exact (neg_le_neg hcut).trans_lt (hd u v hv)
  have b (u) : Base (insert (f u) (insert x B)) (insert x T) :=
    ⟨(hx.2.2 T hT).sub.trans (subset_insert _ _), (hx.2.2 T hT).card, (hx.2.2 T hT).zero⟩
  let C (v : E) := {u : unitInterval | Close v (f u)}
  have hc (v) : IsClosed (C v) := isClosed_le continuous_const (continuous_const.inner hf)
  have he : (C x)ᶜ = ⋃ v ∈ T, C v := by
    ext u
    have hr := close_unique pack (s u) (b u) (f u) (mem_insert_self _ _)
    simp only [Set.mem_compl_iff, Set.mem_iUnion, C, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hn
      obtain ⟨v, ⟨hv, hvu⟩, -⟩ := hr
      rcases mem_insert.mp hv with rfl | hv
      · exact (hn hvu).elim
      exact ⟨v, hv, hvu⟩
    rintro ⟨v, hv, hvu⟩ hxu
    have hm : v = x := hr.unique ⟨mem_insert_of_mem hv, hvu⟩ ⟨mem_insert_self _ _, hxu⟩
    exact h.outside hT hx (hm ▸ hv)
  have ho : IsClopen (C x) :=
    ⟨hc x, isClosed_compl_iff.mp (by rw [he]; exact isClosed_biUnion_finset fun v _ => hc v)⟩
  have hall := ho.eq_univ ⟨0, show Close x (f 0) by
    rw [hf₀]
    exact sx.close_self _ (mem_insert_self _ _)⟩
  have hx' : Close x (f t) := show t ∈ C x by rw [hall]; trivial
  have he' := base_replace (s t) (b t) x (f t) (mem_insert_self _ _)
    (mem_insert_self _ _) hx'
  rw [erase_insert (h.outside hT hx)] at he'
  exact ⟨insert_subset (mem_insert_self _ _) ((h.sub _ hT).trans (subset_insert _ _)),
    he'.card, he'.zero⟩


private def segment (m : E) (x : E) (t : unitInterval) : E :=
  (1 - t.val) • x + t.val • (-m)

private def radial (m : E) (x : E) (t : unitInterval) : E :=
  ‖segment m x t‖⁻¹ • segment m x t

private theorem segment_acute (hx : ‖x‖ = 1) (hm : 0 < ⟪x, -m⟫)
    (t : unitInterval) : 0 < ⟪x, segment m x t⟫ := by
  rw [segment, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  rcases t.property.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos h hm)

private theorem segment_pos (hx : ‖x‖ = 1) (hi : 0 < ⟪x, -m⟫)
    (t : unitInterval) : 0 < ‖segment m x t‖ := by
  have hh := (segment_acute hx hi t).trans_le
    ((le_abs_self _).trans (abs_real_inner_le_norm x (segment m x t)))
  rwa [hx, one_mul] at hh

private theorem radial_dot (hx : ‖x‖ = 1) (hq : 0 < q) (hi : 0 < ⟪x, -m⟫)
    {v : E} (hd : -q < ⟪x, v⟫) (hm : ⟪m, v⟫ < q * ⟪x, -m⟫)
    (t : unitInterval) : -q < ⟪radial m x t, v⟫ := by
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm x (segment m x t))
  rw [hx, one_mul] at hc
  rw [radial, real_inner_smul_left, lt_inv_mul_iff₀ (segment_pos hx hi t)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonpos_right hc (neg_nonpos.mpr hq.le))
  simp only [segment, inner_add_left, real_inner_smul_left, inner_neg_left, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow]
  rcases t.property.1.eq_or_lt with h | h
  · simpa [← h] using hd
  have h₁ := mul_lt_mul_of_pos_left hm h
  have h₂ := mul_le_mul_of_nonneg_left hd.le (sub_nonneg.mpr t.property.2)
  linarith only [h₁, h₂]

private theorem radial_start (m : E) (hx : ‖x‖ = 1) : radial m x 0 = x := by
  simp [radial, segment, hx]

private theorem radial_end (m x : E) : radial m x 1 = ‖m‖⁻¹ • (-m) := by
  simp [radial, segment]

private def direction (q : ℝ) (B : Finset E) (x : E) : Set E :=
  {m | 0 < ⟪x, -m⟫ ∧ ∀ v ∈ B, ⟪m, v⟫ < q * ⟪x, -m⟫}

private theorem common_direction (h : Facets B F) (hs : Small B)
    (hq : 0 < q) (hcut : q ≤ cutoff) (hne : (region q B F).Nonempty) :
    ∃ m, ∀ x ∈ region q B F, m ∈ direction q B x := by
  obtain ⟨-, -, m, -, -, -, hd, hi⟩ := h.max_center hs hq hcut hne
  exact ⟨m, fun x hx => ⟨pos_of_mul_pos_right ((sq_nonneg _).trans_lt (hi x hx)) hq.le,
    fun v hv => (hd v hv).trans_lt (hi x hx)⟩⟩

private theorem radial_mem (h : Facets B F) (hs : Small B) (hq : 0 < q)
    (hcut : q ≤ cutoff) (hx : x ∈ region q B F) (hd : m ∈ direction q B x)
    (t : unitInterval) : radial m x t ∈ region q B F := by
  have hn := segment_pos hx.1 hd.1
  have hh : Continuous (segment m x) := by unfold segment; fun_prop
  have hr : Continuous (radial m x) :=
    (hh.norm.inv₀ fun u => (hn u).ne').smul hh
  refine h.stay hs hcut hx (radial m x) hr (radial_start m hx.1) ?_ ?_ ?_ t
  · intro u
    rw [radial, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hn u).ne']
  · intro u v hv
    exact radial_dot hx.1 hq hd.1 (hx.2.1 _ hv) (hd.2 _ hv) u
  · intro u
    rw [radial, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr (hn u)) (segment_acute hx.1 hd.1 u)

private theorem radial_continuous {X : Type*} [TopologicalSpace X] {u g : X → E}
    (hu : Continuous u) (hg : Continuous g) (hun : ∀ x, ‖u x‖ = 1)
    (ha : ∀ x, 0 < ⟪u x, -g x⟫) :
    Continuous fun p : unitInterval × X => radial (g p.2) (u p.2) p.1 := by
  have hh : Continuous fun p : unitInterval × X => segment (g p.2) (u p.2) p.1 := by
    unfold segment
    fun_prop
  exact (hh.norm.inv₀ fun p => (segment_pos (hun p.2) (ha p.2) p.1).ne').smul hh

/-- For three finite clusters, if there is any compatible fourth vertex, the
space of all compatible choices is contractible. -/
theorem contractible_region (h : Facets B F) (hs : Small B)
    (hq : 0 < q) (hcut : q ≤ cutoff) (hne : (region q B F).Nonempty) :
    ContractibleSpace (region q B F) := by
  obtain ⟨m, hm⟩ := h.common_direction hs hq hcut hne
  have hc : Continuous fun p : unitInterval × region q B F => radial m p.2.val p.1 :=
    radial_continuous (g := fun _ => m) continuous_subtype_val continuous_const
      (fun x => x.property.1) (fun x => (hm x x.property).1)
  have he (x : region q B F) (t : unitInterval) : radial m x t ∈ region q B F :=
    h.radial_mem hs hq hcut x.property (hm _ x.property) t
  obtain ⟨z, hz⟩ := hne
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨_, he ⟨z, hz⟩ 1⟩, ⟨⟨⟨fun p => ⟨_, he p.2 p.1⟩, hc.subtype_mk _⟩, ?_, ?_⟩⟩⟩
  · exact fun x => Subtype.ext (radial_start m x.property.1)
  · exact fun x => Subtype.ext ((radial_end m x).trans (radial_end m z).symm)

private theorem close_of_nonneg {y : E} (h : Facets B F) (hs : Small B)
    (hcut : q ≤ cutoff) (hx : x ∈ region q B F) (hy : y ∈ region q B F)
    (hn : 0 ≤ ⟪x, y⟫) : Close x y := by
  obtain ⟨T, hT⟩ := h.nonempty
  have sx := insert_small hs hx.1 (fun v hv => (neg_le_neg hcut).trans_lt (hx.2.1 v hv))
  have sy := insert_small hs hy.1 (fun v hv => (neg_le_neg hcut).trans_lt (hy.2.1 v hv))
  have sxy : Small (insert y (insert x B)) := by
    apply insert_small sx hy.1
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · rw [real_inner_comm]
      exact (neg_neg_of_pos (show 0 < cutoff by unfold cutoff; positivity)).trans_le hn
    exact (neg_le_neg hcut).trans_lt (hy.2.1 v hv)
  have b : Base (insert y (insert x B)) (insert x T) :=
    ⟨(hx.2.2 T hT).sub.trans (subset_insert _ _), (hx.2.2 T hT).card, (hx.2.2 T hT).zero⟩
  obtain ⟨v, ⟨hv, he⟩, -⟩ := close_unique pack sxy b y (mem_insert_self _ _)
  rcases mem_insert.mp hv with rfl | hv
  · exact he
  have e := (hy.2.2 T hT).eq_of_close sy (mem_insert_of_mem hv) (mem_insert_self _ _) he
  exact (h.outside hT hy (e ▸ hv)).elim

/-- Any two possible choices for the fourth vertex belong to one cluster. -/
theorem close_region {y : E} (h : Facets B F) (hs : Small B)
    (hq : 0 < q) (hcut : q ≤ cutoff) (hx : x ∈ region q B F) (hy : y ∈ region q B F) :
    Close x y := by
  have := h.contractible_region hs hq hcut ⟨x, hx⟩
  let D := {z : region q B F | Close x z.val}
  have hc : IsClosed D :=
    isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  have ho : IsOpen D := by
    have he : D = {z : region q B F | 0 < ⟪x, z.val⟫} := by
      ext z
      exact ⟨fun hz => (hq.trans_le hcut).trans_le hz,
        fun hz => h.close_of_nonneg hs hcut hx z.property hz.le⟩
    rw [he]
    exact isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have he := (show IsClopen D from ⟨hc, ho⟩).eq_univ ⟨⟨x, hx⟩, by
    change Close x x
    rw [Close, real_inner_self_eq_norm_sq, hx.1, one_pow]
    linarith [cutoff_lt_half]⟩
  exact show (⟨y, hy⟩ : region q B F) ∈ D by rw [he]; trivial


private theorem convex_direction (q : ℝ) (B : Finset E) (x : E) :
    Convex ℝ (direction q B x) := by
  refine convex_iff_forall_pos.mpr ?_
  intro m hm n hn a b ha hb _
  constructor
  · rw [neg_add, ← smul_neg, ← smul_neg, inner_add_right,
      real_inner_smul_right, real_inner_smul_right]
    exact add_pos (mul_pos ha hm.1) (mul_pos hb hn.1)
  intro v hv
  rw [neg_add, ← smul_neg, ← smul_neg, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_lt_mul_of_pos_left (hm.2 _ hv) ha,
    mul_lt_mul_of_pos_left (hn.2 _ hv) hb]

open Filter Topology

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Fintype ι]
    {points : X → Finset E} {faces : X → Finset (Finset E)}

private theorem nearby_direction (v : ι → C(X, E))
    (hv : ∀ z, points z = univ.image (fun i => v i z)) (u : C(X, E))
    (z : X) (hm : m ∈ direction q (points z) (u z)) :
    ∀ᶠ y in 𝓝 z, m ∈ direction q (points y) (u y) := by
  have hh : Continuous fun y => ⟪u y, -m⟫ := u.continuous.inner continuous_const
  have hp := hh.continuousAt.eventually_const_lt hm.1
  have hi : ∀ᶠ y in 𝓝 z, ∀ i, ⟪m, v i y⟫ < q * ⟪u y, -m⟫ := by
    refine eventually_all.mpr fun i => ?_
    have hl : Continuous fun y => ⟪m, v i y⟫ := continuous_const.inner (v i).continuous
    have hr : Continuous fun y => q * ⟪u y, -m⟫ := continuous_const.mul hh
    exact hl.continuousAt.eventually_lt hr.continuousAt
      (hm.2 (v i z) (by rw [hv]; exact mem_image_of_mem _ (mem_univ i)))
  filter_upwards [hp, hi] with y h₁ h₂
  refine ⟨h₁, fun a ha => ?_⟩
  rw [hv] at ha
  obtain ⟨i, -, rfl⟩ := mem_image.mp ha
  exact h₂ i

private theorem common_homotopy (h : ∀ z, Facets (points z) (faces z))
    (hs : ∀ z, Small (points z)) (hq : 0 < q) (hcut : q ≤ cutoff)
    (g u : C(X, E)) (hu : ∀ z, u z ∈ region q (points z) (faces z))
    (hg : ∀ z, g z ∈ direction q (points z) (u z))
    (w : C(X, E)) (hw : ∀ z, w z = ‖g z‖⁻¹ • -g z) :
    ∃ H : u.Homotopy w, ∀ t z, H (t, z) ∈ region q (points z) (faces z) := by
  have hc := radial_continuous u.continuous g.continuous (fun z => (hu z).1)
    (fun z => (hg z).1)
  refine ⟨⟨⟨_, hc⟩, fun z => radial_start _ (hu z).1,
    fun z => (radial_end _ _).trans (hw z).symm⟩, ?_⟩
  exact fun t z => (h z).radial_mem (hs z) hq hcut (hu z) (hg z) t

/-- Any two continuous choices of a fourth vertex can be deformed into each
other through choices while the three finite clusters vary continuously.
No continuous choice of a maximizing triangle is needed. A partition of unity
selects a common direction using strict linear inequalities. -/
theorem parametric [NormalSpace X] [ParacompactSpace X] (v : ι → C(X, E))
    (hv : ∀ z, points z = univ.image (fun i => v i z))
    (h : ∀ z, Facets (points z) (faces z)) (hs : ∀ z, Small (points z))
    (hq : 0 < q) (hcut : q ≤ cutoff) (u w : C(X, E))
    (hu : ∀ z, u z ∈ region q (points z) (faces z))
    (hw : ∀ z, w z ∈ region q (points z) (faces z)) :
    ∃ H : u.Homotopy w, ∀ t z, H (t, z) ∈ region q (points z) (faces z) := by
  have he (z : X) : ∃ m : E,
      ∀ᶠ y in 𝓝 z, m ∈ direction q (points y) (u y) ∩ direction q (points y) (w y) := by
    obtain ⟨m, hm⟩ := (h z).common_direction (hs z) hq hcut ⟨_, hu z⟩
    exact ⟨m, (nearby_direction v hv u z (hm _ (hu z))).and
      (nearby_direction v hv w z (hm _ (hw z)))⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun z => direction q (points z) (u z) ∩ direction q (points z) (w z))
    (fun z => (convex_direction _ _ _).inter (convex_direction _ _ _)) he
  have hn (z : X) : ‖g z‖ ≠ 0 := by
    intro he
    have hp := (hg z).1.1
    rw [norm_eq_zero.mp he, neg_zero, inner_zero_right] at hp
    exact lt_irrefl _ hp
  let c : C(X, E) := ⟨_, (g.continuous.norm.inv₀ hn).smul g.continuous.neg⟩
  obtain ⟨H, hH⟩ := common_homotopy h hs hq hcut g u hu (fun z => (hg z).1) c (fun _ => rfl)
  obtain ⟨K, hK⟩ := common_homotopy h hs hq hcut g w hw (fun z => (hg z).2) c (fun _ => rfl)
  refine ⟨H.trans K.symm, fun t z => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact hH _ _
  · rw [ContinuousMap.Homotopy.symm_apply]
    exact hK _ _

end Facets

end GHSpheres.Katz
