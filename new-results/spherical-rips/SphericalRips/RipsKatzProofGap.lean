import SphericalRips.RipsKatzCount
import SphericalRips.RipsKatzProofLocal
import SphericalRips.RipsKatzProofXI21
import SphericalRips.RipsMWGordan
import TopComb.Polytopes.InteriorPoints

/-!
# Gap faces and a maximal convex gap region (proof of Katz's tiling lemma)

Katz, *Diameter-extremal subsets of spheres*, Discrete Comput. Geom. **4** (1989), Lemma 3.2.
Let `S ⊂ S²` be positively stressed at pair bound `-a`, `0 < a < 1/2`, and `P = conv S`.

* The faces of `P` with at least three vertices are described by their *normals* `m`
  (`⟪m, ·⟫ ≤ 1` on `S`, `= 1` at three points of `S`); `faceOf m = P ∩ {⟪m, ·⟫ = 1}`. There
  are finitely many normals (`normals`), and the cones over their faces cover `ℝ³`
  (`exists_mem_coneOf_faceOf`, via the library's description of `∂P` as the union of the
  facets). A normal `m` is a *gap normal* if `m ≠ (-a)⁻¹ y` for every `y ∈ S`, i.e. its face is
  not one of the `F_y`.
* If a gap normal exists, a maximal set of gap normals whose cones have a convex union gives a
  convex cone `D` (Katz's component `C` of the uncovered set). `exists_gapBoundary`: `D` is
  pointed, its vertices `V ⊆ S` form a strictly convex polygon under a successor map `succ`,
  and every boundary edge `[p, succ p]` is an edge of a face `F_{y(p)}` lying on the other side;
  the `y(p)` are distinct.
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace
open TopComb.Polytopes

namespace SphericalRips

variable {S : Finset (Eu 3)} {a : ℝ}

/-! ## Three points on a plane -/

/-- Three distinct unit vectors on a plane `⟪m, ·⟫ = 1` are linearly independent. -/
theorem det3_ne_zero_of_plane {m x₁ x₂ x₃ : Eu 3} (h₁ : ‖x₁‖ = 1) (h₂ : ‖x₂‖ = 1)
    (h₃ : ‖x₃‖ = 1) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) (hm₁ : ⟪m, x₁⟫ = 1)
    (hm₂ : ⟪m, x₂⟫ = 1) (hm₃ : ⟪m, x₃⟫ = 1) : det3 x₁ x₂ x₃ ≠ 0 := by
  intro h
  have hx₁ : x₁ ≠ 0 := fun e => by rw [e, norm_zero] at h₁; exact zero_ne_one h₁
  have hc : cross3 x₁ x₂ ≠ 0 := by
    intro hc
    obtain ⟨t, rfl⟩ := (cross3_eq_zero_iff_parallel hx₁).1 hc
    rw [inner_smul_right, hm₁, mul_one] at hm₂
    rw [hm₂, one_smul] at h12
    exact h12 rfl
  have e := eq_of_det3_eq_zero (det3_cross3_pos hc).ne' h
  set α := det3 x₃ x₂ (cross3 x₁ x₂) / det3 x₁ x₂ (cross3 x₁ x₂)
  set β := det3 x₁ x₃ (cross3 x₁ x₂) / det3 x₁ x₂ (cross3 x₁ x₂)
  have hs : α + β = 1 := by
    have := congrArg (fun z => ⟪m, z⟫) e
    simp only [inner_add_right, inner_smul_right, hm₁, hm₂, hm₃, mul_one] at this
    linarith
  have : x₃ - x₁ = β • (x₂ - x₁) := by
    rw [e, show α = 1 - β by linarith]; module
  rcases eq_or_eq_of_sub_eq_smul h₁ h₂ h₃ h12 this with h | h
  · exact h13 h.symm
  · exact h23 h.symm

/-- The normal of the plane through three points. -/
def solve3 (x₁ x₂ x₃ : Eu 3) : Eu 3 :=
  (det3 x₁ x₂ x₃)⁻¹ • (cross3 x₂ x₃ + cross3 x₃ x₁ + cross3 x₁ x₂)

theorem eq_solve3 {m x₁ x₂ x₃ : Eu 3} (h : det3 x₁ x₂ x₃ ≠ 0) (hm₁ : ⟪m, x₁⟫ = 1)
    (hm₂ : ⟪m, x₂⟫ = 1) (hm₃ : ⟪m, x₃⟫ = 1) : m = solve3 x₁ x₂ x₃ := by
  have hs (x : Eu 3) : ⟪solve3 x₁ x₂ x₃, x⟫ = (det3 x₁ x₂ x₃)⁻¹ *
      (det3 x₂ x₃ x + det3 x₃ x₁ x + det3 x₁ x₂ x) := by
    simp only [solve3, inner_smul_left, inner_add_left, inner_cross3, RCLike.conj_to_real]
  have h1 : ⟪solve3 x₁ x₂ x₃, x₁⟫ = 1 := by
    rw [hs, det3_cycle x₁ x₂ x₃, det3_self23, det3_self13, add_zero, add_zero,
      inv_mul_cancel₀ h]
  have h2 : ⟪solve3 x₁ x₂ x₃, x₂⟫ = 1 := by
    rw [hs, det3_self13, ← det3_cycle x₃ x₁ x₂, det3_self23, zero_add, add_zero,
      inv_mul_cancel₀ h]
  have h3 : ⟪solve3 x₁ x₂ x₃, x₃⟫ = 1 := by
    rw [hs, det3_self23, det3_self13, zero_add, zero_add, inv_mul_cancel₀ h]
  have := eq_zero_of_orthogonal3 (w := m - solve3 x₁ x₂ x₃) h
    (by rw [inner_sub_left, hm₁, h1, sub_self]) (by rw [inner_sub_left, hm₂, h2, sub_self])
    (by rw [inner_sub_left, hm₃, h3, sub_self])
  exact sub_eq_zero.1 this

/-! ## Normals of the faces of `conv S` -/

/-- The face of `conv S` cut out by `⟪m, ·⟫ = 1`. -/
def faceOf (S : Finset (Eu 3)) (m : Eu 3) : Set (Eu 3) :=
  {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪m, w⟫ = 1}

open Classical in
/-- `m` is the normal of a face of `conv S` with at least three vertices. -/
def IsNormal (S : Finset (Eu 3)) (m : Eu 3) : Prop :=
  (∀ x ∈ S, ⟪m, x⟫ ≤ 1) ∧ 3 ≤ (S.filter fun x => ⟪m, x⟫ = 1).card

open Classical in
/-- The finitely many normals of faces of `conv S` with at least three vertices. -/
def normals (S : Finset (Eu 3)) : Finset (Eu 3) :=
  ((S ×ˢ S ×ˢ S).image fun t => solve3 t.1 t.2.1 t.2.2).filter (IsNormal S)

theorem mem_normals (hunit : ∀ v ∈ S, ‖v‖ = 1) {m : Eu 3} :
    m ∈ normals S ↔ IsNormal S m := by
  classical
  unfold normals
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩ := Finset.two_lt_card_iff.1 h.2
  obtain ⟨hx₁, hm₁⟩ := mem_filter.1 h1
  obtain ⟨hx₂, hm₂⟩ := mem_filter.1 h2
  obtain ⟨hx₃, hm₃⟩ := mem_filter.1 h3
  refine mem_image.2 ⟨(x₁, x₂, x₃), by simp [hx₁, hx₂, hx₃], ?_⟩
  exact (eq_solve3 (det3_ne_zero_of_plane (hunit _ hx₁) (hunit _ hx₂) (hunit _ hx₃) h12 h13 h23
    hm₁ hm₂ hm₃) hm₁ hm₂ hm₃).symm

theorem convex_faceOf (S : Finset (Eu 3)) (m : Eu 3) : Convex ℝ (faceOf S m) := by
  have : faceOf S m = convexHull ℝ (S : Set (Eu 3)) ∩ {w | ⟪m, w⟫ = 1} := rfl
  rw [this]
  refine (convex_convexHull ℝ _).inter ?_
  have : {w : Eu 3 | ⟪m, w⟫ = 1} = (innerₗ (Eu 3) m) ⁻¹' {1} := by ext; simp
  rw [this]
  exact (convex_singleton _).linear_preimage _

theorem isCone3_coneOf_faceOf (S : Finset (Eu 3)) (m : Eu 3) : IsCone3 (coneOf (faceOf S m)) :=
  isCone3_coneOf (convex_faceOf S m)

theorem inner_le_of_mem_convexHull_normal {m : Eu 3} (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1) {w : Eu 3}
    (hw : w ∈ convexHull ℝ (S : Set (Eu 3))) : ⟪m, w⟫ ≤ 1 :=
  inner_le_of_mem_convexHull hm hw

/-- The points of `S` on a face are its vertices: `faceOf m = conv (S ∩ {⟪m, ·⟫ = 1})`. -/
theorem faceOf_eq {m : Eu 3} (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1) : faceOf S m =
    convexHull ℝ (((S.filter fun x => ⟪m, x⟫ = 1 : Finset (Eu 3))) : Set (Eu 3)) := by
  classical
  have := convexHull_inter_plane (T := S) (n := -m) (c := -1) fun u hu => by
    rw [inner_neg_left]; linarith [hm u hu]
  have e1 : faceOf S m = {w | w ∈ convexHull ℝ (S : Set (Eu 3)) ∧ ⟪-m, w⟫ = -1} := by
    ext w; simp only [faceOf, Set.mem_ofPred_eq, inner_neg_left, neg_inj]
  rw [e1, this]
  congr 2
  ext x
  simp only [mem_filter, inner_neg_left, neg_inj]

/-- A linear functional nonnegative on the vertices of a face is nonnegative on its cone. -/
theorem nonneg_of_mem_coneOf_faceOf {m n : Eu 3} (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1)
    (hn : ∀ x ∈ S, ⟪m, x⟫ = 1 → 0 ≤ ⟪n, x⟫) {z : Eu 3} (hz : z ∈ coneOf (faceOf S m)) :
    0 ≤ ⟪n, z⟫ := by
  classical
  obtain ⟨t, ht, f, hf, rfl⟩ := hz
  rw [faceOf_eq hm] at hf
  have := le_inner_of_mem_convexHull (T := S.filter fun x => ⟪m, x⟫ = 1) (n := n) (c := 0)
    (fun u hu => hn u (mem_filter.1 hu).1 (mem_filter.1 hu).2) hf
  rw [inner_smul_right]; positivity

/-! ## `0` is an interior point of `conv S` -/

/-- A vector orthogonal to three distinct tight neighbours of a point is zero. -/
theorem IsStressedSet.eq_zero_of_orthogonal_tight (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {x n : Eu 3} (hx : x ∈ S) (h : ∀ y ∈ tightNbrs S a x, ⟪n, y⟫ = 0) : n = 0 := by
  obtain ⟨y₁, h1, y₂, h2, y₃, h3, h12, h13, h23⟩ := hS.exists_three_tightNbrs ha hx
  have ha0 := hS.alpha_pos
  have hu (y) (hy : y ∈ tightNbrs S a x) : ‖y‖ = 1 := hS.2.1 y (mem_tightNbrs.1 hy).1
  have hm (y) (hy : y ∈ tightNbrs S a x) : ⟪(-a)⁻¹ • x, y⟫ = 1 := by
    rw [inner_smul_left, (mem_tightNbrs.1 hy).2.2]; simp; field_simp
  have hd := det3_ne_zero_of_plane (hu _ h1) (hu _ h2) (hu _ h3) h12 h13 h23 (hm _ h1) (hm _ h2)
    (hm _ h3)
  exact eq_zero_of_orthogonal3 hd (h _ h1) (h _ h2) (h _ h3)

/-- A linear functional `≤ 0` on `S` vanishes. -/
theorem IsStressedSet.eq_zero_of_inner_nonpos (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {n : Eu 3} (h : ∀ x ∈ S, ⟪n, x⟫ ≤ 0) : n = 0 := by
  have ha0 := hS.alpha_pos
  obtain ⟨hw, hpos, hsum⟩ := hS.exists_pos_dependence (by linarith)
  have h1 : ∑ v ∈ S, hw v * ⟪n, v⟫ = 0 := by
    have := congrArg (fun z => ⟪n, z⟫) hsum
    simpa [inner_sum, inner_smul_right] using this
  have h2 : ∀ v ∈ S, ⟪n, v⟫ = 0 := by
    have hnn : ∀ v ∈ S, 0 ≤ -(hw v * ⟪n, v⟫) := fun v hv => by
      have := mul_nonpos_of_nonneg_of_nonpos (hpos v hv).le (h v hv); linarith
    have h3 : ∑ v ∈ S, -(hw v * ⟪n, v⟫) = 0 := by rw [sum_neg_distrib, h1, neg_zero]
    intro v hv
    have := (sum_eq_zero_iff_of_nonneg hnn).1 h3 v hv
    have h4 : hw v * ⟪n, v⟫ = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 (hpos v hv).ne'
    · exact h5
  obtain ⟨x, hx⟩ := hS.1
  exact hS.eq_zero_of_orthogonal_tight ha hx fun y hy => h2 y (mem_tightNbrs.1 hy).1

/-- **`0` is an interior point of `conv S`** (Katz's stress balances every direction). -/
theorem IsStressedSet.zero_mem_interior (hS : IsStressedSet S a) (ha : a < 1 / 2) :
    (0 : Eu 3) ∈ interior (convexHull ℝ (S : Set (Eu 3))) := by
  have ha0 := hS.alpha_pos
  have h0 := hS.zero_mem_convexHull (show a ≠ -1 from fun h => by linarith)
  have htfae := tfae_mem_interior (isPolytope_convexHull S) h0 (d := 3)
    finrank_euclideanSpace_fin
  refine (htfae.out 1 3).2 ?_
  intro l c hc hl hle
  apply hl
  set n := (InnerProductSpace.toDual ℝ (Eu 3)).symm l
  have hn : ∀ z, ⟪n, z⟫ = l z := fun z => InnerProductSpace.toDual_symm_apply
  rw [map_zero] at hc
  have : n = 0 := hS.eq_zero_of_inner_nonpos ha fun x hx => by
    rw [hn, hc]; exact hle x (subset_convexHull ℝ _ (by exact_mod_cast hx))
  ext z
  rw [← hn, this, inner_zero_left]; rfl

/-! ## The cones over the faces cover `ℝ³` -/

theorem convexHull_subset_closedBall (hunit : ∀ v ∈ S, ‖v‖ = 1) :
    convexHull ℝ (S : Set (Eu 3)) ⊆ Metric.closedBall 0 1 :=
  convexHull_min (fun v hv => by simp [hunit v hv]) (convex_closedBall _ _)

/-- Every direction meets the boundary of `conv S`. -/
theorem IsStressedSet.exists_frontier (hS : IsStressedSet S a) (ha : a < 1 / 2) {z : Eu 3}
    (hz : z ≠ 0) : ∃ t : ℝ, 0 < t ∧ t • z ∈ frontier (convexHull ℝ (S : Set (Eu 3))) := by
  set P := convexHull ℝ (S : Set (Eu 3))
  have hPc : IsClosed P := (S.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hball := convexHull_subset_closedBall hS.2.1
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set T := {t : ℝ | 0 ≤ t ∧ t • z ∈ P}
  have hbdd : BddAbove T := ⟨‖z‖⁻¹, fun t ⟨ht, htP⟩ => by
    have := hball htP
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht] at this
    rw [← one_div, le_div_iff₀ hz0]; linarith⟩
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by
    rw [zero_smul]; exact hS.zero_mem_convexHull (show a ≠ -1 from fun h => by
      linarith [hS.alpha_pos])⟩
  have hTc : IsClosed T := by
    have : T = Set.Ici 0 ∩ (fun t : ℝ => t • z) ⁻¹' P := rfl
    rw [this]
    exact isClosed_Ici.inter (hPc.preimage (continuous_id.smul continuous_const))
  set t₀ := sSup T
  have ht₀ : t₀ ∈ T := hTc.csSup_mem ⟨0, hT0⟩ hbdd
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.1 isOpen_interior 0 (hS.zero_mem_interior ha)
  have hpos : 0 < t₀ := by
    have hmem : r / (2 * ‖z‖) ∈ T := by
      refine ⟨by positivity, interior_subset (hrP ?_)⟩
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp; linarith
    exact lt_of_lt_of_le (by positivity) (le_csSup hbdd hmem)
  refine ⟨t₀, hpos, ?_⟩
  rw [frontier, hPc.closure_eq]
  refine ⟨ht₀.2, fun hint => ?_⟩
  obtain ⟨δ, hδ, hδP⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have hmem : t₀ + δ / (2 * ‖z‖) ∈ T := by
    refine ⟨by positivity, interior_subset (hδP ?_)⟩
    rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    field_simp; linarith
  have := le_csSup hbdd hmem
  have : 0 < δ / (2 * ‖z‖) := by positivity
  linarith

/-- **The cones over the faces of `conv S` with normals cover `ℝ³`.** -/
theorem IsStressedSet.exists_mem_coneOf_faceOf (hS : IsStressedSet S a) (ha : a < 1 / 2)
    {z : Eu 3} (hz : z ≠ 0) : ∃ m ∈ normals S, z ∈ coneOf (faceOf S m) := by
  classical
  set P := convexHull ℝ (S : Set (Eu 3))
  obtain ⟨t, ht, hb⟩ := hS.exists_frontier ha hz
  have hint : (interior P).Nonempty := ⟨0, hS.zero_mem_interior ha⟩
  rw [frontier_eq_sUnion_facets (isPolytope_convexHull S) hint] at hb
  obtain ⟨H, hH, hbH⟩ := hb
  obtain ⟨l, hl⟩ := hH.1 ⟨_, hbH⟩
  set n := (InnerProductSpace.toDual ℝ (Eu 3)).symm l
  have hn : ∀ z, ⟪n, z⟫ = l z := fun z => InnerProductSpace.toDual_symm_apply
  have hbP : t • z ∈ P := (hl ▸ hbH : t • z ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x}).1
  have hmax : ∀ y ∈ P, l y ≤ l (t • z) :=
    (hl ▸ hbH : t • z ∈ {x ∈ P | ∀ y ∈ P, l y ≤ l x}).2
  set M := l (t • z)
  have hM : 0 < M := by
    by_contra hM
    push Not at hM
    have : n = 0 := by
      have h0 := hS.eq_zero_of_inner_nonpos ha (n := n) fun x hx => by
        rw [hn]; exact (hmax x (subset_convexHull ℝ _ (by exact_mod_cast hx))).trans hM
      exact h0
    have hl0 : l = 0 := by ext w; rw [← hn, this, inner_zero_left]; rfl
    apply hH.2.2.1
    rw [hl, hl0]
    ext x
    simp
  set m := M⁻¹ • n
  have hmx : ∀ w, ⟪m, w⟫ = M⁻¹ * l w := fun w => by rw [inner_smul_left, hn]; simp
  have hnorm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1 := fun x hx => by
    rw [hmx, inv_mul_le_iff₀ hM, mul_one]
    exact hmax x (subset_convexHull ℝ _ (by exact_mod_cast hx))
  have hHeq : H = faceOf S m := by
    rw [hl]
    ext x
    simp only [faceOf, Set.mem_ofPred_eq, hmx]
    constructor
    · rintro ⟨hx, hxm⟩
      refine ⟨hx, ?_⟩
      have := le_antisymm (hmax x hx) (hxm _ hbP)
      rw [this, inv_mul_cancel₀ hM.ne']
    · rintro ⟨hx, hxm⟩
      refine ⟨hx, fun y hy => ?_⟩
      have : l x = M := by
        field_simp at hxm; linarith
      rw [this]; exact hmax y hy
  have h3 := hS.three_le_card_filter_facet ha hH
  have hfilt : (S.filter fun v => v ∈ H) = S.filter fun x => ⟪m, x⟫ = 1 := by
    refine filter_congr fun x hx => ?_
    rw [hHeq]
    exact ⟨fun h => h.2, fun h => ⟨subset_convexHull ℝ _ (by exact_mod_cast hx), h⟩⟩
  refine ⟨m, (mem_normals hS.2.1).2 ⟨hnorm, hfilt ▸ h3⟩, t⁻¹, inv_nonneg.2 ht.le, t • z,
    hHeq ▸ hbH, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-! ## Vertices of a convex cone avoiding its vertices -/

/-- Two distinct points of `S` are not parallel. -/
theorem IsStressedSet.cross3_ne_zero (hS : IsStressedSet S a) (ha : a < 1 / 2) {p q : Eu 3}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q) : cross3 p q ≠ 0 := by
  have hunit := hS.2.1
  have hp0 : p ≠ 0 := fun h => by have := hunit p hp; rw [h, norm_zero] at this; simp at this
  intro h
  obtain ⟨t, rfl⟩ := (cross3_eq_zero_iff_parallel hp0).1 h
  have h1 := hunit _ hq
  rw [norm_smul, hunit p hp, mul_one, Real.norm_eq_abs] at h1
  rcases abs_eq (zero_le_one) |>.1 h1 with ht | ht
  · rw [ht, one_smul] at hpq; exact hpq rfl
  · have := hS.2.2.1 p hp _ hq hpq
    rw [ht, inner_smul_right, inner_self_eq_one_of_mem hunit hp] at this
    linarith

theorem exists_det3_ne_of_span {V : Finset (Eu 3)}
    (hspan : ∃ x₁ ∈ V, ∃ x₂ ∈ V, ∃ x₃ ∈ V, det3 x₁ x₂ x₃ ≠ 0) {u v : Eu 3}
    (huv : cross3 u v ≠ 0) : ∃ k ∈ V, det3 u v k ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨x₁, h1, x₂, h2, x₃, h3, hd⟩ := hspan
  exact huv (eq_zero_of_orthogonal3 hd (by rw [inner_cross3, h x₁ h1])
    (by rw [inner_cross3, h x₂ h2]) (by rw [inner_cross3, h x₃ h3]))

section Polygon

variable (hS : IsStressedSet S a) (ha : a < 1 / 2) {D : Set (Eu 3)} {V : Finset (Eu 3)}
  (hD : IsCone3 D) (hVS : V ⊆ S) (hVD : ∀ p ∈ V, p ∈ D) (hav : ∀ u ∈ S, Avoids S a u D)
  (hspan : ∃ x₁ ∈ V, ∃ x₂ ∈ V, ∃ x₃ ∈ V, det3 x₁ x₂ x₃ ≠ 0)
include hS ha hD hVS hVD hav hspan

/-- At every vertex `p` the other vertices lie in an open half-space through `p`. -/
theorem exists_sep {p : Eu 3} (hp : p ∈ V) :
    ∃ n : Eu 3, ⟪n, p⟫ = 0 ∧ ∀ q ∈ V, q ≠ p → 0 < ⟪n, q⟫ := by
  classical
  have hpS := hVS hp
  have hpp := inner_self_eq_one_of_mem hS.2.1 hpS
  set κ := {q // q ∈ V.erase p}
  let f : κ → (Eu 3 →ₗ[ℝ] ℝ) := fun q => innerₗ (Eu 3) (q : Eu 3) - ⟪p, (q : Eu 3)⟫ •
    innerₗ (Eu 3) p
  have hf (q : κ) (v : Eu 3) : f q v = ⟪(q : Eu 3), v⟫ - ⟪p, (q : Eu 3)⟫ * ⟪p, v⟫ := by
    simp [f]
  rcases gordan_alternative f with ⟨v, hv⟩ | ⟨l, hl0, hl, hlv⟩
  · refine ⟨v - ⟪p, v⟫ • p, ?_, fun q hq hqp => ?_⟩
    · rw [inner_sub_left, inner_smul_left, hpp, real_inner_comm]; simp
    · have := hv ⟨q, mem_erase.2 ⟨hqp, hq⟩⟩
      rw [hf] at this
      rw [inner_sub_left, inner_smul_left, real_inner_comm q v]
      simp only [RCLike.conj_to_real]
      nlinarith [mul_comm ⟪p, v⟫ ⟪p, q⟫]
  · exfalso
    set w := ∑ k : κ, l k • ((k : Eu 3) - ⟪p, (k : Eu 3)⟫ • p)
    have hw : w = 0 := by
      have := hlv w
      have e : ∑ k, l k * f k w = ⟪w, w⟫ := by
        have : ⟪w, w⟫ = ⟪∑ k : κ, l k • ((k : Eu 3) - ⟪p, (k : Eu 3)⟫ • p), w⟫ := rfl
        rw [this, sum_inner]
        refine sum_congr rfl fun k _ => ?_
        rw [hf, inner_smul_left, inner_sub_left, inner_smul_left]
        simp
      rw [e] at this
      exact inner_self_eq_zero.1 this
    obtain ⟨q₀, hq₀⟩ : ∃ q₀, l q₀ ≠ 0 := by
      by_contra h; push Not at h; exact hl (funext h)
    have hq₀pos : 0 < l q₀ := lt_of_le_of_ne (hl0 q₀) (Ne.symm hq₀)
    have hq₀V : (q₀ : Eu 3) ∈ V := mem_of_mem_erase q₀.2
    have hq₀p : (q₀ : Eu 3) ≠ p := ne_of_mem_erase q₀.2
    have hsum : ∑ k : κ, l k • (k : Eu 3) = (∑ k : κ, l k * ⟪p, (k : Eu 3)⟫) • p := by
      have : w = ∑ k : κ, l k • (k : Eu 3) - (∑ k : κ, l k * ⟪p, (k : Eu 3)⟫) • p := by
        simp only [w, smul_sub, sum_sub_distrib, sum_smul, smul_smul]
      rw [hw] at this
      exact (sub_eq_zero.1 this.symm)
    set k₂ := ∑ k ∈ univ.erase q₀, l k • (k : Eu 3)
    have hk₂ : k₂ ∈ D := hD.sum_mem (hD.zero_mem (hVD p hp)) _ _ _ fun k _ =>
      ⟨hl0 k, hVD _ (mem_of_mem_erase k.2)⟩
    have hk₁ : l q₀ • (q₀ : Eu 3) ∈ D := hD.2 _ (hVD _ hq₀V) _ hq₀pos.le
    have e : l q₀ • (q₀ : Eu 3) + k₂ = (∑ k : κ, l k * ⟪p, (k : Eu 3)⟫) • p := by
      rw [← hsum]; exact add_sum_erase _ _ (mem_univ _)
    have hc := hS.cross3_ne_zero ha hpS (hVS hq₀V) (Ne.symm hq₀p)
    obtain ⟨k₃, hk₃, hd⟩ := exists_det3_ne_of_span hspan hc
    refine no_line hS hD hpS (hVD p hp) hk₁ hk₂ (hVD _ hk₃) e ?_ (hav p hpS)
    rw [det3_smul2]
    exact mul_ne_zero hq₀.symm.symm hd |> fun h => by simpa using h

/-- No three vertices are coplanar with `0`. -/
theorem det3_ne_zero_of_vertices {p q q' : Eu 3} (hp : p ∈ V) (hq : q ∈ V) (hq' : q' ∈ V)
    (hpq : p ≠ q) (hpq' : p ≠ q') (hqq' : q ≠ q') : det3 p q q' ≠ 0 := by
  intro h
  obtain ⟨n, hnp, hn⟩ := exists_sep hS ha hD hVS hVD hav hspan hp
  have hc := hS.cross3_ne_zero ha (hVS hp) (hVS hq) hpq
  have e := eq_of_det3_eq_zero (det3_cross3_pos hc).ne' h
  set α := det3 q' q (cross3 p q) / det3 p q (cross3 p q)
  set β := det3 p q' (cross3 p q) / det3 p q (cross3 p q)
  clear_value α β
  have hβ : 0 < β := by
    have h1 := hn q' hq' (Ne.symm hpq')
    rw [e, inner_add_right, inner_smul_right, inner_smul_right, hnp, mul_zero, zero_add] at h1
    exact pos_of_mul_pos_left h1 (hn q hq (Ne.symm hpq)).le
  rcases lt_trichotomy α 0 with hα | hα | hα
  · -- `q` is a positive combination of `q'` and `p`
    have hc' := hS.cross3_ne_zero ha (hVS hq) (hVS hq') hqq'
    obtain ⟨k₃, hk₃, hd⟩ := exists_det3_ne_of_span hspan hc'
    refine no_line hS hD (hVS hq) (hVD q hq) (hD.2 _ (hVD q' hq') β⁻¹ (inv_pos.2 hβ).le)
      (hD.2 _ (hVD p hp) (-α / β) (div_nonneg (by linarith) hβ.le)) (hVD _ hk₃)
      (κ := 1) ?_ ?_ (hav q (hVS hq))
    · rw [e, one_smul, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]
      have : β⁻¹ * α + -α / β = 0 := by field_simp; ring
      rw [add_comm, ← add_assoc, ← add_smul, add_comm (-α / β), this, zero_smul, zero_add]
    · rw [det3_smul2]; exact mul_ne_zero (inv_ne_zero hβ.ne') hd
  · rw [hα, zero_smul, zero_add] at e
    have hq0 : q ≠ 0 := fun h => by
      have := hS.2.1 q (hVS hq); rw [h, norm_zero] at this; simp at this
    exact hS.cross3_ne_zero ha (hVS hq) (hVS hq') hqq'
      ((cross3_eq_zero_iff_parallel hq0).2 ⟨β, e⟩)
  · -- `q'` is a positive combination of `p` and `q`
    have hc' := hS.cross3_ne_zero ha (hVS hq') (hVS hp) (Ne.symm hpq')
    obtain ⟨k₃, hk₃, hd⟩ := exists_det3_ne_of_span hspan hc'
    refine no_line hS hD (hVS hq') (hVD q' hq') (hD.2 _ (hVD p hp) α hα.le)
      (hD.2 _ (hVD q hq) β hβ.le) (hVD _ hk₃) (κ := 1) (by rw [e, one_smul]) ?_
      (hav q' (hVS hq'))
    rw [det3_smul2]; exact mul_ne_zero hα.ne' hd

/-- Transitivity of the angular order at a vertex. -/
theorem det3_pos_trans {p q r w : Eu 3} (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hw : w ∈ V)
    (hqp : q ≠ p) (hrp : r ≠ p) (hwp : w ≠ p) (h1 : 0 < det3 p q r) (h2 : 0 < det3 p r w) :
    0 < det3 p q w := by
  obtain ⟨n, hnp, hn⟩ := exists_sep hS ha hD hVS hVD hav hspan hp
  have e := congrArg (fun z => ⟪n, z⟫) (cramer p q r w)
  simp only [inner_sub_right, inner_add_right, inner_smul_right, hnp, inner_zero_right,
    mul_zero, zero_sub] at e
  have := hn q hq hqp
  have := hn r hr hrp
  have := hn w hw hwp
  nlinarith

/-- **The successor of a vertex**: the next vertex in the angular order at `p`. -/
theorem exists_succ {p : Eu 3} (hp : p ∈ V) :
    ∃ q ∈ V, q ≠ p ∧ ∀ w ∈ V, w ≠ p → w ≠ q → 0 < det3 p q w := by
  classical
  have key : ∀ T : Finset (Eu 3), T ⊆ V.erase p → T.Nonempty →
      ∃ q ∈ T, ∀ w ∈ T, w ≠ q → 0 < det3 p q w := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
    | insert x T hx ih =>
      intro hT _
      have hxV := mem_of_mem_erase (hT (mem_insert_self x T))
      have hxp := ne_of_mem_erase (hT (mem_insert_self x T))
      rcases T.eq_empty_or_nonempty with hT0 | hTne
      · refine ⟨x, mem_insert_self x T, fun w hw hwx => ?_⟩
        rw [hT0] at hw; simp at hw; exact absurd hw hwx
      obtain ⟨q, hq, hqT⟩ := ih (fun y hy => hT (mem_insert_of_mem hy)) hTne
      have hqV := mem_of_mem_erase (hT (mem_insert_of_mem hq))
      have hqp := ne_of_mem_erase (hT (mem_insert_of_mem hq))
      have hxq : x ≠ q := fun h => hx (h ▸ hq)
      rcases lt_or_gt_of_ne (det3_ne_zero_of_vertices hS ha hD hVS hVD hav hspan hp hxV hqV
        (Ne.symm hxp) (Ne.symm hqp) hxq) with hlt | hgt
      · refine ⟨q, mem_insert_of_mem hq, fun w hw hwq => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · rw [det3_swap23]; linarith
        · exact hqT w hw hwq
      · refine ⟨x, mem_insert_self x T, fun w hw hwx => ?_⟩
        rcases mem_insert.1 hw with rfl | hw
        · exact absurd rfl hwx
        · by_cases hwq : w = q
          · rw [hwq]; exact hgt
          · have hwV := mem_of_mem_erase (hT (mem_insert_of_mem hw))
            have hwp := ne_of_mem_erase (hT (mem_insert_of_mem hw))
            exact det3_pos_trans hS ha hD hVS hVD hav hspan hp hxV hqV hwV hxp hqp hwp hgt
              (hqT w hw hwq)
  obtain ⟨x₁, h1, x₂, h2, x₃, h3, hd⟩ := hspan
  have hne : (V.erase p).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, erase_eq_empty_iff] at h
    rcases h with h | h
    · rw [h] at h1; simp at h1
    · have e1 : x₁ = p := by rw [h] at h1; simpa using h1
      have e2 : x₂ = p := by rw [h] at h2; simpa using h2
      rw [e1, e2, det3_self12] at hd; exact hd rfl
  obtain ⟨q, hq, hqT⟩ := key (V.erase p) (subset_refl _) hne
  refine ⟨q, mem_of_mem_erase hq, ne_of_mem_erase hq, fun w hw hwp hwq => ?_⟩
  exact hqT w (mem_erase.2 ⟨hwp, hw⟩) hwq

end Polygon

/-- The centre `-a y` of the tight circle of `y` is not on the line through two points of it
at pair bound `-a` (`a < 1/2`). -/
theorem center_not_on_chord (hunit : ∀ v ∈ S, ‖v‖ = 1) {p q y : Eu 3} (hp : p ∈ S) (hq : q ∈ S)
    (hy : y ∈ S) (ha0 : 0 < a) (ha : a < 1 / 2) (hpq : -a ≤ ⟪p, q⟫) (hyp : ⟪y, p⟫ = -a)
    (hyq : ⟪y, q⟫ = -a) {α β : ℝ} (e : (-a) • y = α • p + β • q) : False := by
  have hyy := inner_self_eq_one_of_mem hunit hy
  have hpp := inner_self_eq_one_of_mem hunit hp
  have hqq := inner_self_eq_one_of_mem hunit hq
  have hs : α + β = 1 := by
    have := congrArg (fun z => ⟪y, z⟫) e
    simp only [inner_smul_right, inner_add_right, hyy, hyp, hyq] at this
    have h2 : a * (α + β - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  have hnorm := congrArg (fun z => ⟪z, z⟫) e
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hyy, hpp, hqq,
    RCLike.conj_to_real, real_inner_comm p q] at hnorm
  have hpq1 : ⟪p, q⟫ ≤ 1 := by
    have := real_inner_le_norm p q
    rw [hunit p hp, hunit q hq] at this; linarith
  have hβ : β = 1 - α := by linarith
  subst hβ
  have hn' : a ^ 2 = 1 - 2 * (α * (1 - α)) * (1 - ⟪p, q⟫) := by
    have : a ^ 2 = -a * (-a * 1) := by ring
    rw [this, hnorm]; ring
  have k1 : 2 * (α * (1 - α)) ≤ 1 / 2 := by nlinarith [sq_nonneg (2 * α - 1)]
  have k2 : 2 * (α * (1 - α)) * (1 - ⟪p, q⟫) ≤ 1 / 2 * (1 - ⟪p, q⟫) :=
    mul_le_mul_of_nonneg_right k1 (by linarith)
  have k3 : 0 < (1 - 2 * a) * (1 + a) := mul_pos (by linarith) (by linarith)
  nlinarith

/-! ## The maximal convex gap region -/

/-- The union of the cones over the faces with normals in `𝒟`. -/
def gapRegion (S : Finset (Eu 3)) (𝒟 : Finset (Eu 3)) : Set (Eu 3) :=
  ⋃ m ∈ 𝒟, coneOf (faceOf S m)

/-- The boundary structure of a maximal convex gap region `D` (Katz's component `C` with its
convex boundary curve): the vertices `V` of `D` form a strictly convex polygon under `succ`, and
the edge `[p, succ p]` is an edge of the face `F_{y p}`, which lies on the other side. -/
structure GapBoundary (S : Finset (Eu 3)) (a : ℝ) (D : Set (Eu 3)) (V : Finset (Eu 3))
    (succ yf : Eu 3 → Eu 3) : Prop where
  cone : IsCone3 D
  sub : V ⊆ S
  memD : ∀ p ∈ V, p ∈ D
  card : 3 ≤ V.card
  avoids : ∀ u ∈ S, Avoids S a u D
  poly : IsConvexPolygon V succ id
  half : ∀ p ∈ V, ∀ z ∈ D, 0 ≤ det3 p (succ p) z
  yS : ∀ p ∈ V, yf p ∈ S
  tight₁ : ∀ p ∈ V, p ∈ tightNbrs S a (yf p)
  tight₂ : ∀ p ∈ V, succ p ∈ tightNbrs S a (yf p)
  neg : ∀ p ∈ V, det3 p (succ p) ((-a) • yf p) < 0
  inj : Set.InjOn yf V

theorem inner_le_of_mem_coneOf {m₁ m : Eu 3} (hm : ∀ x ∈ S, ⟪m, x⟫ ≤ 1) {z : Eu 3}
    (hz : z ∈ coneOf (faceOf S m₁)) : ⟪m, z⟫ ≤ ⟪m₁, z⟫ := by
  obtain ⟨t, ht, g, ⟨hgP, hg⟩, rfl⟩ := hz
  rw [inner_smul_right, inner_smul_right, hg, mul_one]
  exact mul_le_of_le_one_right ht (inner_le_of_mem_convexHull hm hgP)

theorem mem_coneOf_faceOf_of_mem {m x : Eu 3} (hx : x ∈ S) (hmx : ⟪m, x⟫ = 1) :
    x ∈ coneOf (faceOf S m) :=
  subset_coneOf _ ⟨subset_convexHull ℝ _ (by exact_mod_cast hx), hmx⟩

/-- **A maximal convex gap region and its boundary** (Katz, proof of Lemma 3.2). If some face of
`conv S` with at least three vertices is not one of the `F_y`, there is a convex cone `D` with
the structure `GapBoundary`. -/
theorem IsStressedSet.exists_gapBoundary (hS : IsStressedSet S a) (ha : a < 1 / 2) {m₀ : Eu 3}
    (hm₀ : m₀ ∈ normals S) (hgap₀ : ∀ y ∈ S, m₀ ≠ (-a)⁻¹ • y) :
    ∃ D V succ yf, GapBoundary S a D V succ yf := by
  classical
  have ha0 := hS.alpha_pos
  have hunit := hS.2.1
  set 𝓖 := (normals S).filter fun m => ∀ y ∈ S, m ≠ (-a)⁻¹ • y
  set 𝓕 := 𝓖.powerset.filter fun 𝒟 => m₀ ∈ 𝒟 ∧ Convex ℝ (gapRegion S 𝒟)
  have hsingle : gapRegion S {m₀} = coneOf (faceOf S m₀) := by simp [gapRegion]
  have h𝓕 : {m₀} ∈ 𝓕 := by
    refine mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 (mem_filter.2 ⟨hm₀, hgap₀⟩)),
      mem_singleton_self _, ?_⟩
    rw [hsingle]; exact (isCone3_coneOf_faceOf S m₀).1
  obtain ⟨𝒟, h𝒟, hmax⟩ := exists_max_image 𝓕 card ⟨_, h𝓕⟩
  obtain ⟨h𝒟𝓖, hm₀𝒟, hconv⟩ := mem_filter.1 h𝒟
  rw [mem_powerset] at h𝒟𝓖
  have hN : ∀ m ∈ 𝒟, IsNormal S m ∧ ∀ y ∈ S, m ≠ (-a)⁻¹ • y := fun m hm => by
    obtain ⟨h1, h2⟩ := mem_filter.1 (h𝒟𝓖 hm)
    exact ⟨(mem_normals hunit).1 h1, h2⟩
  set D := gapRegion S 𝒟
  have hDmem : ∀ z, z ∈ D ↔ ∃ m ∈ 𝒟, z ∈ coneOf (faceOf S m) := fun z => by
    simp [D, gapRegion]
  have hDcone : IsCone3 D := by
    refine ⟨hconv, fun k hk t ht => ?_⟩
    obtain ⟨m, hm, hkm⟩ := (hDmem k).1 hk
    exact (hDmem _).2 ⟨m, hm, (isCone3_coneOf_faceOf S m).2 k hkm t ht⟩
  set V := S.filter fun x => x ∈ D
  have hVS : V ⊆ S := filter_subset _ _
  have hVD : ∀ p ∈ V, p ∈ D := fun p hp => (mem_filter.1 hp).2
  have hav : ∀ u ∈ S, Avoids S a u D := by
    intro u hu y hy M hM hz
    obtain ⟨m, hm, hzm⟩ := (hDmem _).1 hz
    exact avoids_coneOf_normal hS ha (hN m hm).1.1 (hN m hm).2 hu y hy M hM hzm
  have hnonneg : ∀ n : Eu 3, (∀ x ∈ V, 0 ≤ ⟪n, x⟫) → ∀ z ∈ D, 0 ≤ ⟪n, z⟫ := by
    intro n hn z hz
    obtain ⟨m, hm, hzm⟩ := (hDmem z).1 hz
    exact nonneg_of_mem_coneOf_faceOf (hN m hm).1.1 (fun x hx hmx => hn x (mem_filter.2
      ⟨hx, (hDmem x).2 ⟨m, hm, mem_coneOf_faceOf_of_mem hx hmx⟩⟩)) hzm
  -- three vertices of the initial gap face
  obtain ⟨x₁, x₂, x₃, h1, h2, h3, h12, h13, h23⟩ :=
    Finset.two_lt_card_iff.1 ((mem_normals hunit).1 hm₀).2
  have hxV : ∀ x ∈ S.filter (fun x => ⟪m₀, x⟫ = 1), x ∈ V := fun x hx => by
    obtain ⟨hxS, hxm⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨hxS, (hDmem x).2 ⟨m₀, hm₀𝒟, mem_coneOf_faceOf_of_mem hxS hxm⟩⟩
  have hspan : ∃ x₁ ∈ V, ∃ x₂ ∈ V, ∃ x₃ ∈ V, det3 x₁ x₂ x₃ ≠ 0 :=
    ⟨x₁, hxV x₁ h1, x₂, hxV x₂ h2, x₃, hxV x₃ h3, det3_ne_zero_of_plane
      (hunit _ (mem_filter.1 h1).1) (hunit _ (mem_filter.1 h2).1) (hunit _ (mem_filter.1 h3).1)
      h12 h13 h23 (mem_filter.1 h1).2 (mem_filter.1 h2).2 (mem_filter.1 h3).2⟩
  have hcard : 3 ≤ V.card := by
    have : ({x₁, x₂, x₃} : Finset (Eu 3)) ⊆ V := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hxV _ h1
      · exact hxV _ h2
      · exact hxV _ h3
    have := card_le_card this
    rwa [card_insert_of_notMem (by simp [h12, h13]), card_insert_of_notMem (by simp [h23]),
      card_singleton] at this
  -- the successor map
  have hsucc := fun p (hp : p ∈ V) => exists_succ hS ha hDcone hVS hVD hav hspan hp
  let succ : Eu 3 → Eu 3 := fun p => if h : p ∈ V then Classical.choose (hsucc p h) else p
  have hsuccV : ∀ p ∈ V, succ p ∈ V := fun p hp => by
    simp only [succ, hp, dite_true]; exact (Classical.choose_spec (hsucc p hp)).1
  have hsuccne : ∀ p ∈ V, succ p ≠ p := fun p hp => by
    simp only [succ, hp, dite_true]; exact (Classical.choose_spec (hsucc p hp)).2.1
  have hsuccleft : ∀ p ∈ V, ∀ w ∈ V, w ≠ p → w ≠ succ p → 0 < det3 p (succ p) w :=
    fun p hp => by
      simp only [succ, hp, dite_true]; exact (Classical.choose_spec (hsucc p hp)).2.2
  have hpoly : IsConvexPolygon V succ id := by
    refine ⟨hsuccV, fun p hp p' hp' e => ?_, fun p hp w hw h1 h2 => hsuccleft p hp w hw h1 h2⟩
    by_contra hne
    have e1 := hsuccleft p hp p' hp' (Ne.symm hne) (by rw [e]; exact (hsuccne p' hp').symm)
    have e2 := hsuccleft p' hp' p hp hne (by rw [← e]; exact (hsuccne p hp).symm)
    rw [e] at e1
    rw [det3_swap13] at e2
    linarith
  have hhalf : ∀ p ∈ V, ∀ z ∈ D, 0 ≤ det3 p (succ p) z := by
    intro p hp z hz
    rw [← inner_cross3]
    refine hnonneg _ (fun x hx => ?_) z hz
    rw [inner_cross3]; exact hpoly.det_nonneg hp hx
  -- the edge `[p, succ p]` lies on a face `F_y`
  have hedge : ∀ p ∈ V, ∃ y ∈ S, p ∈ tightNbrs S a y ∧ succ p ∈ tightNbrs S a y ∧
      (∀ x ∈ tightNbrs S a y, det3 p (succ p) x ≤ 0) ∧ det3 p (succ p) ((-a) • y) < 0 := by
    intro p hp
    set q := succ p
    have hq := hsuccV p hp
    have hpS := hVS hp
    have hqS := hVS hq
    have hpq : p ≠ q := (hsuccne p hp).symm
    have hc := hS.cross3_ne_zero ha hpS hqS hpq
    have hcc : 0 < det3 p q (cross3 p q) := det3_cross3_pos hc
    -- the face of `D` through `p + q`
    obtain ⟨m, hm, t, ht, g, ⟨hgP, hmg⟩, hz⟩ := (hDmem (p + q)).1 (hDcone.add_mem (hVD p hp)
      (hVD q hq))
    have hmN := (hN m hm).1
    have hdg : det3 p q g = 0 := by
      have : det3 p q (p + q) = 0 := by rw [det3_add3, det3_self13, det3_self23, add_zero]
      rw [hz, det3_smul3] at this
      rcases mul_eq_zero.1 this with h | h
      · rw [h, zero_smul] at hz
        exact absurd (eq_neg_of_add_eq_zero_left hz) (fun e => by
          have := hS.2.2.1 p hpS q hqS hpq
          rw [e, inner_neg_left, inner_self_eq_one_of_mem hunit hqS] at this; linarith)
      · exact h
    have hgpq : g ∈ convexHull ℝ ({p, q} : Set (Eu 3)) := by
      have hgf : g ∈ convexHull ℝ ((S.filter fun x => ⟪m, x⟫ = 1 : Finset (Eu 3)) :
          Set (Eu 3)) := by rw [← faceOf_eq hmN.1]; exact ⟨hgP, hmg⟩
      have := convexHull_inter_plane (T := S.filter fun x => ⟪m, x⟫ = 1) (n := cross3 p q)
        (c := 0) fun u hu => by
          rw [inner_cross3]
          refine hpoly.det_nonneg hp (mem_filter.2 ⟨(mem_filter.1 hu).1, (hDmem u).2 ⟨m, hm,
            mem_coneOf_faceOf_of_mem (mem_filter.1 hu).1 (mem_filter.1 hu).2⟩⟩)
      have hg' : g ∈ convexHull ℝ (((S.filter fun x => ⟪m, x⟫ = 1).filter fun u =>
          ⟪cross3 p q, u⟫ = 0 : Finset (Eu 3)) : Set (Eu 3)) := by
        rw [← this]; exact ⟨hgf, by rw [inner_cross3, hdg]⟩
      refine convexHull_mono (fun u hu => ?_) hg'
      obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      obtain ⟨huS, humm⟩ := mem_filter.1 hu1
      have huV : u ∈ V := mem_filter.2 ⟨huS, (hDmem u).2 ⟨m, hm,
        mem_coneOf_faceOf_of_mem huS humm⟩⟩
      rw [inner_cross3] at hu2
      by_contra hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
      have := hpoly.left p hp u huV hne.1 hne.2
      simp only [id] at this
      linarith
    rw [convexHull_pair] at hgpq
    obtain ⟨l₁, l₂, hl₁, hl₂, hl₁₂, hg⟩ := hgpq
    -- both `p` and `q` lie on the face of `m`
    have hcoef : t * l₁ = 1 ∧ t * l₂ = 1 := by
      have e : (t * l₁ - 1) • p + (t * l₂ - 1) • q = 0 := by
        have : (t * l₁ - 1) • p + (t * l₂ - 1) • q = t • (l₁ • p + l₂ • q) - (p + q) := by
          module
        rw [this, hg, ← hz, sub_self]
      have d1 := congrArg (fun z => det3 z q (cross3 p q)) e
      have d2 := congrArg (fun z => det3 p z (cross3 p q)) e
      simp only [det3_add1, det3_smul1, det3_self12, det3_add2, det3_smul2] at d1 d2
      simp only [show det3 0 q (cross3 p q) = 0 by simp [det3],
        show det3 p 0 (cross3 p q) = 0 by simp [det3], mul_zero, add_zero, zero_add] at d1 d2
      constructor
      · rcases mul_eq_zero.1 d1 with h | h
        · linarith
        · exact absurd h hcc.ne'
      · rcases mul_eq_zero.1 d2 with h | h
        · linarith
        · exact absurd h hcc.ne'
    have hmp : ⟪m, p⟫ = 1 ∧ ⟪m, q⟫ = 1 := by
      have e1 : l₁ * ⟪m, p⟫ + l₂ * ⟪m, q⟫ = 1 := by
        rw [← hmg, ← hg, inner_add_right, inner_smul_right, inner_smul_right]
      have hp1 := hmN.1 p hpS
      have hq1 := hmN.1 q hqS
      have hl1 : 0 < l₁ := by
        by_contra h; push Not at h
        have : l₁ = 0 := le_antisymm h hl₁
        rw [this, mul_zero] at hcoef; linarith [hcoef.1]
      have hl2 : 0 < l₂ := by
        by_contra h; push Not at h
        have : l₂ = 0 := le_antisymm h hl₂
        rw [this, mul_zero] at hcoef; linarith [hcoef.2]
      constructor <;> nlinarith
    -- a point just across the edge lies on the cone over another face `m₁`
    set mid := p + q
    set w := -cross3 p q
    have hmmid : ⟪m, mid⟫ = 2 := by rw [inner_add_right, hmp.1, hmp.2]; norm_num
    obtain ⟨ε₀, hε₀, hε⟩ := exists_pos_forall_finset (normals S)
      (fun m'' ε => ⟪m'', mid⟫ = 2 ∨ ⟪m'', mid + ε • w⟫ < ⟪m, mid + ε • w⟫) fun m'' hm'' => by
        have hN'' := ((mem_normals hunit).1 hm'').1
        by_cases h2 : ⟪m'', mid⟫ = 2
        · exact ⟨1, one_pos, fun _ _ _ => Or.inl h2⟩
        · have hlt : ⟪m'', mid⟫ < 2 := lt_of_le_of_ne (by
            rw [inner_add_right]; linarith [hN'' p hpS, hN'' q hqS]) h2
          refine ⟨(2 - ⟪m'', mid⟫) / (|⟪m - m'', w⟫| + 1), div_pos (by linarith) (by positivity),
            fun ε hε hlt' => Or.inr ?_⟩
          have hb : ε * (|⟪m - m'', w⟫| + 1) < 2 - ⟪m'', mid⟫ := by
            rwa [lt_div_iff₀ (by positivity)] at hlt'
          have : ⟪m - m'', mid + ε • w⟫ > 0 := by
            rw [inner_add_right, inner_smul_right, inner_sub_left, hmmid]
            nlinarith [neg_abs_le ⟪m - m'', w⟫, abs_nonneg ⟪m - m'', w⟫,
              show ⟪m - m'', w⟫ = ⟪m, w⟫ - ⟪m'', w⟫ from inner_sub_left _ _ _]
          rw [inner_sub_left] at this; linarith
    set z := mid + (ε₀ / 2) • w
    have hdz : det3 p q z < 0 := by
      simp only [z, mid, w, det3_add3, det3_smul3, det3_self13, det3_self23, det3_neg3]
      nlinarith
    have hz0 : z ≠ 0 := fun h => by rw [h, det3_zero3] at hdz; exact lt_irrefl _ hdz
    obtain ⟨m₁, hm₁, hzm₁⟩ := hS.exists_mem_coneOf_faceOf ha hz0
    have hm₁N := (mem_normals hunit).1 hm₁
    have hm₁mid : ⟪m₁, mid⟫ = 2 := by
      rcases hε (ε₀ / 2) (by positivity) (by linarith) m₁ hm₁ with h | h
      · exact h
      · exact absurd (inner_le_of_mem_coneOf hmN.1 hzm₁) (not_le.2 h)
    have hm₁p : ⟪m₁, p⟫ = 1 ∧ ⟪m₁, q⟫ = 1 := by
      rw [inner_add_right] at hm₁mid
      have := hm₁N.1 p hpS; have := hm₁N.1 q hqS
      constructor <;> linarith
    -- the cone over the face of `m₁` lies on the other side of the edge
    obtain ⟨κ, hκ⟩ := inner_eq_smul_det3 (m := m - m₁) hc
      (by rw [inner_sub_left, hmp.1, hm₁p.1, sub_self])
      (by rw [inner_sub_left, hmp.2, hm₁p.2, sub_self])
    have hside0 : ∀ x ∈ coneOf (faceOf S m₁), ⟪m - m₁, x⟫ ≤ 0 := fun x hx => by
      rw [inner_sub_left]; linarith [inner_le_of_mem_coneOf hmN.1 hx]
    have hκpos : 0 < κ := by
      have := hside0 z hzm₁
      rw [hκ] at this
      rcases lt_trichotomy κ 0 with h | h | h
      · nlinarith
      · exfalso
        have hm1 : m = m₁ := by
          have : m - m₁ = 0 := by
            have h' : ∀ x, ⟪m - m₁, x⟫ = 0 := fun x => by rw [hκ, h, zero_mul]
            exact inner_self_eq_zero.1 (h' _)
          exact sub_eq_zero.1 this
        have := hhalf p hp z ((hDmem z).2 ⟨m, hm, hm1 ▸ hzm₁⟩)
        linarith
      · exact h
    have hside : ∀ x ∈ coneOf (faceOf S m₁), det3 p q x ≤ 0 := fun x hx => by
      have := hside0 x hx
      rw [hκ] at this
      by_contra h; push Not at h
      nlinarith
    -- `m₁` is not a gap normal, by maximality of `𝒟`
    have hnotgap : ¬ ∀ y ∈ S, m₁ ≠ (-a)⁻¹ • y := by
      intro hg
      have hm₁𝒟 : m₁ ∉ 𝒟 := fun h => by
        have := hhalf p hp z ((hDmem z).2 ⟨m₁, h, hzm₁⟩); linarith
      obtain ⟨w', hw', hw'1, hw'2⟩ := exists_mem_ne2 hcard p q
      have hconv' : Convex ℝ (D ∪ coneOf (faceOf S m₁)) :=
        convex_union hS ha hDcone (isCone3_coneOf_faceOf S m₁) hpS hqS hc (hVD p hp)
          (hVD q hq) (mem_coneOf_faceOf_of_mem hpS hm₁p.1) (mem_coneOf_faceOf_of_mem hqS hm₁p.2)
          (hhalf p hp) hside (hVD w' hw') hzm₁ (hpoly.left p hp w' hw' hw'1 hw'2) hdz (hav p hpS)
          (avoids_coneOf_normal hS ha hm₁N.1 hg hpS) (hav q hqS)
          (avoids_coneOf_normal hS ha hm₁N.1 hg hqS)
      have hin : insert m₁ 𝒟 ∈ 𝓕 := by
        refine mem_filter.2 ⟨mem_powerset.2 (insert_subset (mem_filter.2 ⟨hm₁, hg⟩) h𝒟𝓖),
          mem_insert_of_mem hm₀𝒟, ?_⟩
        have : gapRegion S (insert m₁ 𝒟) = D ∪ coneOf (faceOf S m₁) := by
          simp only [gapRegion, D, Finset.set_biUnion_insert]; rw [Set.union_comm]
        rw [this]; exact hconv'
      have := hmax _ hin
      rw [card_insert_of_notMem hm₁𝒟] at this
      omega
    push Not at hnotgap
    obtain ⟨y, hyS, hy⟩ := hnotgap
    have hmy (x : Eu 3) : ⟪m₁, x⟫ = 1 ↔ ⟪y, x⟫ = -a := by
      rw [hy, inner_smul_left]
      simp only [RCLike.conj_to_real]
      constructor
      · intro h; field_simp at h; linarith
      · intro h; rw [h]; field_simp
    have htight (x : Eu 3) (hx : x ∈ S) (h : ⟪m₁, x⟫ = 1) : x ∈ tightNbrs S a y := by
      refine mem_tightNbrs.2 ⟨hx, fun e => ?_, (hmy x).1 h⟩
      have := (hmy x).1 h
      rw [e, inner_self_eq_one_of_mem hunit hyS] at this; linarith
    refine ⟨y, hyS, htight p hpS hm₁p.1, htight q hqS hm₁p.2, fun x hx => ?_, ?_⟩
    · obtain ⟨hxS, -, hyx⟩ := mem_tightNbrs.1 hx
      exact hside x (mem_coneOf_faceOf_of_mem hxS ((hmy x).2 hyx))
    · have hcy : (-a) • y ∈ coneOf (faceOf S m₁) := subset_coneOf _
        ⟨tightFace_subset_convexHull (hS.neg_smul_mem_tightFace hyS), by
          rw [hmy, inner_smul_right, inner_self_eq_one_of_mem hunit hyS, mul_one]⟩
      have hle := hside _ hcy
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso
        have e := eq_of_det3_eq_zero hcc.ne' h
        set α := det3 ((-a) • y) q (cross3 p q) / det3 p q (cross3 p q)
        set β := det3 p ((-a) • y) (cross3 p q) / det3 p q (cross3 p q)
        clear_value α β
        exact center_not_on_chord hunit hpS hqS hyS ha0 ha (hS.2.2.1 p hpS q hqS hpq)
          ((hmy p).1 hm₁p.1) ((hmy q).1 hm₁p.2) e
  choose! yf hyfS hyf₁ hyf₂ hyfside hyfneg using hedge
  refine ⟨D, V, succ, yf, ⟨hDcone, hVS, hVD, hcard, hav, hpoly, hhalf, hyfS, hyf₁, hyf₂,
    hyfneg, ?_⟩⟩
  intro p hp p' hp' e
  by_contra hne
  have hV3 := hcard
  have h1 : det3 p (succ p) p' = 0 := le_antisymm
    (hyfside p hp p' (e ▸ hyf₁ p' hp')) (hpoly.det_nonneg hp hp')
  have hp'q : p' = succ p := by
    by_contra h
    have := hpoly.left p hp p' hp' (Ne.symm hne) h
    simp only [id] at this; linarith
  have h2 : det3 p (succ p) (succ p') = 0 := le_antisymm
    (hyfside p hp _ (e ▸ hyf₂ p' hp')) (hpoly.det_nonneg hp (hsuccV p' hp'))
  have hq'p : succ p' = p := by
    by_contra h
    have hne2 : succ p' ≠ succ p := by rw [← hp'q]; exact hsuccne p' hp'
    have := hpoly.left p hp _ (hsuccV p' hp') h hne2
    simp only [id] at this; linarith
  rw [hp'q] at hq'p
  exact hpoly.ne_two hV3 hp hq'p

end SphericalRips
