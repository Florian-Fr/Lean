module

public import ColorfulKomiya.Defs
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Gauge

/-!
# Bárány's colorful Carathéodory theorem: the polytope and the covering

Ingredients of the derivation of Theorem 3.1 of arXiv:1710.07722 from Theorem 1.1, in any
finite-dimensional real inner product space `V`.

* `Barany.IsBaranyPolytope S P` collects the properties of the polytope `P` used in the proof,
  for a finite set `S` of nonzero vectors: `P` is a full-dimensional polytope containing `0`; two
  points of one proper face have positive inner product (the stricter choice of Remark 3.2); the
  cone (positive hull, `cone`) of a proper face contains at most one direction of `S`; every
  nonzero vector lies in the cone of a nonempty proper face.
* `Barany.exists_isBaranyPolytope`: such a polytope exists, the convex hull of a finite `δ`-net of
  the unit sphere for `δ` small.
* `Barany.baranyPoint`, `Barany.baranySet`: the points `y_σ^{(i)}` and the sets `A_σ^{(i)}` of the
  proof of Theorem 3.1.
* `Barany.subset_baranySet`, `Barany.exists_mem_baranySet`: the covering condition.
* `Barany.exists_of_mem_baranySet`: the conclusion from the output of Theorem 1.1.
-/

@[expose] public section

open Set Metric Convex
open scoped RealInnerProductSpace

namespace ColorfulKomiya
namespace Barany

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem subset_cone (σ : Set V) : σ ⊆ cone σ :=
  fun x hx => ⟨1, zero_le_one, x, hx, (one_smul _ _).symm⟩

theorem smul_mem_cone {σ : Set V} {z : V} (hz : z ∈ cone σ) {s : ℝ} (hs : 0 ≤ s) :
    s • z ∈ cone σ := by
  obtain ⟨t, ht, x, hx, rfl⟩ := hz
  exact ⟨s * t, mul_nonneg hs ht, x, hx, by rw [smul_smul]⟩

/-! ### Estimates near the unit sphere -/

/-- Two points within `δ ≤ 1/4` of a unit vector have positive inner product. -/
theorem inner_pos_of_norm_sub_lt {u p q : V} {δ : ℝ} (hu : ‖u‖ = 1) (hδ : δ ≤ 1 / 4)
    (hp : ‖p - u‖ < δ) (hq : ‖q - u‖ < δ) : 0 < ⟪p, q⟫ := by
  have e : ⟪p, q⟫ = ⟪u, u⟫ + ⟪u, q - u⟫ + ⟪p - u, u⟫ + ⟪p - u, q - u⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  rw [real_inner_self_eq_norm_sq, hu] at e
  have h1 := abs_real_inner_le_norm u (q - u)
  have h2 := abs_real_inner_le_norm (p - u) u
  have h3 := abs_real_inner_le_norm (p - u) (q - u)
  rw [hu] at h1 h2
  have h1' := neg_abs_le ⟪u, q - u⟫
  have h2' := neg_abs_le ⟪p - u, u⟫
  have h3' := neg_abs_le ⟪p - u, q - u⟫
  have hp0 := norm_nonneg (p - u)
  have hq0 := norm_nonneg (q - u)
  nlinarith [mul_le_mul hp.le hq.le hq0 (hp0.trans hp.le)]

/-- A unit vector `t • p` on the ray through a point `p` of the unit ball within `δ` of a unit
vector `u` is within `2δ` of `u`. -/
theorem norm_smul_sub_lt {u p : V} {t δ : ℝ} (hu : ‖u‖ = 1) (hp1 : ‖p‖ ≤ 1)
    (hp : ‖p - u‖ < δ) (ht : 0 ≤ t) (hv : ‖t • p‖ = 1) : ‖t • p - u‖ < 2 * δ := by
  rw [norm_smul, Real.norm_of_nonneg ht] at hv
  have hp0 : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hv; exact absurd hv zero_ne_one
  have ht1 : 1 ≤ t := by nlinarith
  have h1 : ‖t • p - p‖ = 1 - ‖p‖ := by
    have : t • p - p = (t - 1) • p := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2 : 1 - ‖p‖ ≤ ‖p - u‖ := by
    have := norm_sub_norm_le u p
    rw [hu, norm_sub_rev] at this
    linarith
  calc ‖t • p - u‖ ≤ ‖t • p - p‖ + ‖p - u‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 2 * δ := by linarith

/-- Two unit vectors within `δ` of each other have inner product greater than `1 - δ ^ 2 / 2`. -/
theorem inner_gt_of_norm_sub_lt {u n : V} {δ : ℝ} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    (h : ‖u - n‖ < δ) : 1 - δ ^ 2 / 2 < ⟪u, n⟫ := by
  have e := norm_sub_sq_real u n
  rw [hu, hn] at e
  have h0 := norm_nonneg (u - n)
  nlinarith

/-! ### The polytope -/

/-- The properties of the polytope `P` used in the proof of Theorem 3.1, for a finite set `S` of
nonzero vectors: `P` is a full-dimensional polytope containing `0`; two points of one proper face
have positive inner product; two vectors of `S` in the positive hull of one proper face have the
same direction; every nonzero vector lies in the positive hull of a nonempty proper face. -/
structure IsBaranyPolytope (S : Finset V) (P : Set V) : Prop where
  isPolytope : IsPolytope P
  affineDim_eq : affineDim P = Module.finrank ℝ V
  zero_mem : (0 : V) ∈ P
  inner_pos : ∀ σ, IsFace P σ → σ ≠ P → ∀ p ∈ σ, ∀ q ∈ σ, 0 < ⟪p, q⟫
  dir_eq : ∀ σ, IsFace P σ → σ ≠ P → ∀ x ∈ S, ∀ x' ∈ S, x ∈ cone σ → x' ∈ cone σ →
    ‖x‖⁻¹ • x = ‖x'‖⁻¹ • x'
  exists_face : ∀ x : V, x ≠ 0 → ∃ σ, IsFace P σ ∧ σ.Nonempty ∧ σ ≠ P ∧ x ∈ cone σ

section Net

variable {N : Set V} {δ : ℝ}

/-- The convex hull of a set of unit vectors lies in the closed unit ball. -/
theorem convexHull_subset_closedBall (hN : N ⊆ sphere 0 1) :
    convexHull ℝ N ⊆ closedBall 0 1 :=
  convexHull_min (hN.trans sphere_subset_closedBall) (convex_closedBall 0 1)

/-- For a `δ`-net `N` of the unit sphere and a unit vector `u`, some point of `N` has inner
product greater than `1 - δ ^ 2 / 2` with `u`. -/
theorem exists_net_inner_gt (hN : N ⊆ sphere 0 1) (hcov : sphere 0 1 ⊆ ⋃ y ∈ N, ball y δ)
    {u : V} (hu : ‖u‖ = 1) : ∃ n ∈ N, 1 - δ ^ 2 / 2 < ⟪u, n⟫ := by
  have hu' : u ∈ sphere (0 : V) 1 := by simpa using hu
  obtain ⟨n, hn, hun⟩ := mem_iUnion₂.1 (hcov hu')
  refine ⟨n, hn, inner_gt_of_norm_sub_lt hu (by simpa using hN hn) ?_⟩
  rwa [mem_ball, dist_eq_norm] at hun

/-- The unit vector of a nonzero continuous linear functional. -/
theorem exists_unit_of_strongDual [FiniteDimensional ℝ V] (l : StrongDual ℝ V) (hl : l ≠ 0) :
    ∃ u : V, ‖u‖ = 1 ∧ ∃ c > (0 : ℝ), ∀ x, l x = c * ⟪u, x⟫ := by
  set w := (InnerProductSpace.toDual ℝ V).symm l
  have hw : ∀ x, ⟪w, x⟫ = l x := fun x => InnerProductSpace.toDual_symm_apply
  have hw0 : w ≠ 0 := by
    rintro h
    apply hl
    ext x
    rw [← hw, h, inner_zero_left, zero_apply]
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw0, ‖w‖, norm_pos_iff.2 hw0, fun x => ?_⟩
  rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw0), one_mul, hw]

variable (hN : N ⊆ sphere 0 1) (hcov : sphere 0 1 ⊆ ⋃ y ∈ N, ball y δ)
include hN hcov

/-- For `δ ≤ 1/2`, the convex hull of a `δ`-net of the unit sphere contains the closed ball of
radius `1/2`. -/
theorem closedBall_subset_convexHull [FiniteDimensional ℝ V] [Nontrivial V] (hNf : N.Finite)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    closedBall 0 (1 / 2) ⊆ convexHull ℝ N := by
  intro z hz
  by_contra hzP
  have hclosed : IsClosed (convexHull ℝ N) := (hNf.isCompact_convexHull ℝ).isClosed
  obtain ⟨f, a, hfz, hfb⟩ :=
    _root_.geometric_hahn_banach_point_closed (convex_convexHull ℝ N) hclosed hzP
  obtain ⟨e, he⟩ := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (E := V) zero_le_one
  have he1 : ‖e‖ = 1 := by simpa using he
  obtain ⟨b, hbN, -⟩ := exists_net_inner_gt hN hcov he1
  have hb : b ∈ convexHull ℝ N := subset_convexHull ℝ N hbN
  have hf0 : -f ≠ 0 := by
    intro h
    have h' : f = 0 := neg_eq_zero.1 h
    have := hfb b hb
    rw [h'] at hfz this
    simp at hfz this
    linarith
  obtain ⟨u, hu, c, hc, hl⟩ := exists_unit_of_strongDual (-f) hf0
  obtain ⟨n, hn, hun⟩ := exists_net_inner_gt hN hcov hu
  have h1 := hfb n (subset_convexHull ℝ N hn)
  have h2 : -f n = c * ⟪u, n⟫ := by simpa using hl n
  have h3 : -f z = c * ⟪u, z⟫ := by simpa using hl z
  have h4 : ⟪u, z⟫ ≤ 1 / 2 := by
    have := real_inner_le_norm u z
    rw [hu, one_mul] at this
    have : ‖z‖ ≤ 1 / 2 := by simpa using hz
    linarith
  have h5 : ⟪u, n⟫ ≤ ⟪u, z⟫ := by
    by_contra h
    push Not at h
    nlinarith
  have : δ ^ 2 ≤ 1 / 4 := by nlinarith
  linarith

/-- Every nonempty proper face of the convex hull of a `δ`-net of the unit sphere lies within `δ`
of a unit vector (the direction of a functional exposing it). -/
theorem exists_unit_of_isFace [FiniteDimensional ℝ V] (hδ0 : 0 < δ) {σ : Set V}
    (hσ : IsFace (convexHull ℝ N) σ) (hne : σ.Nonempty) (hσP : σ ≠ convexHull ℝ N) :
    ∃ u : V, ‖u‖ = 1 ∧ ∀ p ∈ σ, ‖p - u‖ < δ := by
  obtain ⟨l, hl⟩ := hσ hne
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hσP
    rw [hl]
    ext x
    simp
  obtain ⟨u, hu, c, hc, hlu⟩ := exists_unit_of_strongDual l hl0
  refine ⟨u, hu, fun p hp => ?_⟩
  rw [hl] at hp
  obtain ⟨hpP, hpmax⟩ := hp
  obtain ⟨n, hn, hun⟩ := exists_net_inner_gt hN hcov hu
  have h1 : ⟪u, n⟫ ≤ ⟪u, p⟫ := by
    have := hpmax n (subset_convexHull ℝ N hn)
    rw [hlu, hlu] at this
    exact le_of_mul_le_mul_left this hc
  have hp1 : ‖p‖ ≤ 1 := by
    simpa using convexHull_subset_closedBall hN hpP
  have e := norm_sub_sq_real p u
  rw [hu, real_inner_comm] at e
  have hsq : ‖p - u‖ ^ 2 < δ ^ 2 := by nlinarith [norm_nonneg p]
  exact lt_of_pow_lt_pow_left₀ 2 hδ0.le hsq

end Net

section Polytope

/-- A nonzero vector lies in the positive hull of a nonempty proper face of a compact convex set
`P` with `closedBall 0 r ⊆ P ⊆ closedBall 0 1`, `r > 0`: the boundary point `x / gauge P x` lies
in an exposed face, which does not contain `0`. -/
theorem exists_face_mem_cone [FiniteDimensional ℝ V] {P : Set V} (hPc : Convex ℝ P)
    (hPcl : IsClosed P) (hP1 : P ⊆ closedBall 0 1) {r : ℝ} (hr : 0 < r)
    (hPr : closedBall 0 r ⊆ P) {x : V} (hx : x ≠ 0) :
    ∃ σ, IsFace P σ ∧ σ.Nonempty ∧ σ ≠ P ∧ x ∈ cone σ := by
  have hP0 : P ∈ nhds (0 : V) := Filter.mem_of_superset (closedBall_mem_nhds 0 hr) hPr
  set g := gauge P x with hg
  have hg0 : 0 < g := by
    have := le_gauge_of_subset_closedBall (absorbent_nhds_zero hP0) zero_le_one hP1 (x := x)
    rw [div_one] at this
    exact (norm_pos_iff.2 hx).trans_le this
  set y := g⁻¹ • x with hy
  have hgy : gauge P y = 1 := by
    rw [hy, gauge_smul_of_nonneg (inv_nonneg.2 hg0.le), smul_eq_mul, inv_mul_cancel₀ hg0.ne']
  have hyP : y ∈ P := by
    have := (gauge_le_one_iff_mem_closure hPc hP0).1 hgy.le
    rwa [hPcl.closure_eq] at this
  have hyi : y ∉ interior P := by
    rw [← gauge_lt_one_iff_mem_interior hPc hP0, hgy]
    exact lt_irrefl 1
  obtain ⟨f, hf⟩ := _root_.geometric_hahn_banach_open_point hPc.interior isOpen_interior hyi
  have h0i : (0 : V) ∈ interior P := mem_interior_iff_mem_nhds.2 hP0
  have hcl : closure (interior P) = P := by
    rw [hPc.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0i⟩, hPcl.closure_eq]
  have hle : ∀ p ∈ P, f p ≤ f y := by
    intro p hp
    rw [← hcl] at hp
    exact le_on_closure (fun a ha => (hf a ha).le) f.continuous.continuousOn
      continuousOn_const hp
  refine ⟨{p ∈ P | ∀ q ∈ P, f q ≤ f p}, fun _ => ⟨f, rfl⟩, ⟨y, hyP, hle⟩, ?_, ?_⟩
  · intro h
    have h0 : (0 : V) ∈ {p ∈ P | ∀ q ∈ P, f q ≤ f p} := by
      rw [h]; exact interior_subset h0i
    exact absurd (h0.2 y hyP) (not_le.2 (hf 0 h0i))
  · refine ⟨g, hg0.le, y, ⟨hyP, hle⟩, ?_⟩
    rw [hy, smul_smul, mul_inv_cancel₀ hg0.ne', one_smul]

/-- A positive number below every positive element of a finite set of reals. -/
theorem exists_pos_le_of_finset (T : Finset ℝ) (hT : ∀ t ∈ T, 0 < t) :
    ∃ ε > 0, ∀ t ∈ T, ε ≤ t := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨T.min' hne, hT _ (T.min'_mem hne), fun t ht => T.min'_le t ht⟩

/-- **The polytope of the proof of Theorem 3.1.** For a finite set `S` of nonzero vectors there is
a polytope with the properties `IsBaranyPolytope S`: the convex hull of a finite `δ`-net of the unit
sphere, with `δ ≤ 1/4` and `4δ` at most the distance between distinct directions of `S`. -/
theorem exists_isBaranyPolytope [FiniteDimensional ℝ V] [Nontrivial V] (S : Finset V)
    (hS : ∀ x ∈ S, x ≠ 0) : ∃ P : Set V, IsBaranyPolytope S P := by
  classical
  set ν : V → V := fun x => ‖x‖⁻¹ • x with hν
  obtain ⟨ε, hε, hεT⟩ := exists_pos_le_of_finset
    (((S ×ˢ S).filter fun pr => ν pr.1 ≠ ν pr.2).image fun pr => ‖ν pr.1 - ν pr.2‖) (by
      simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
      rintro t ⟨a, b, ⟨-, hab⟩, rfl⟩
      exact norm_pos_iff.2 (sub_ne_zero.2 hab))
  have hsep : ∀ x ∈ S, ∀ x' ∈ S, ν x ≠ ν x' → ε ≤ ‖ν x - ν x'‖ := fun x hx x' hx' h =>
    hεT _ (Finset.mem_image.2 ⟨(x, x'), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx'⟩, h⟩,
      rfl⟩)
  set δ := min (1 / 4) (ε / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδε : 4 * δ ≤ ε := by have := min_le_right (1 / 4 : ℝ) (ε / 4); linarith
  obtain ⟨N, hNs, hNf, hcov⟩ :=
    finite_approx_of_totallyBounded (isCompact_sphere (0 : V) 1).totallyBounded δ hδ0
  set P := convexHull ℝ N with hP
  have hP1 : P ⊆ closedBall 0 1 := convexHull_subset_closedBall hNs
  have hPr : closedBall 0 (1 / 2) ⊆ P :=
    closedBall_subset_convexHull hNs hcov hNf hδ0 (by linarith)
  have hPpoly : IsPolytope P := ⟨hNf.toFinset, by simp [hP]⟩
  have hball : ∀ σ, IsFace P σ → σ ≠ P → σ.Nonempty → ∃ u : V, ‖u‖ = 1 ∧ ∀ p ∈ σ, ‖p - u‖ < δ :=
    fun σ hσ hσP hne => exists_unit_of_isFace hNs hcov hδ0 hσ hne hσP
  refine ⟨P, hPpoly, ?_, hPr (mem_closedBall_self (by norm_num)), ?_, ?_, ?_⟩
  · refine le_antisymm (Submodule.finrank_le _) ?_
    rw [← affineDim_closedBall_eq_finrank (0 : V) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact affineDim_mono hPr
  · intro σ hσ hσP p hp q hq
    obtain ⟨u, hu, hσu⟩ := hball σ hσ hσP ⟨p, hp⟩
    exact inner_pos_of_norm_sub_lt hu hδ4 (hσu p hp) (hσu q hq)
  · intro σ hσ hσP x hx x' hx' hxσ hx'σ
    obtain ⟨t, ht, p, hp, rfl⟩ := hxσ
    obtain ⟨u, hu, hσu⟩ := hball σ hσ hσP ⟨p, hp⟩
    have hσ1 : ∀ q ∈ σ, ‖q‖ ≤ 1 := fun q hq => by
      simpa using hP1 ((hσ : IsExposed ℝ P σ).subset hq)
    -- the direction of a nonzero vector of the positive hull is within `2δ` of `u`
    have hdir : ∀ z ∈ cone σ, z ≠ 0 → ‖ν z - u‖ < 2 * δ := by
      rintro _ ⟨s, hs, q, hq, rfl⟩ hz
      have hz' : ‖(s • q)‖ ≠ 0 := norm_ne_zero_iff.2 hz
      have hv : ν (s • q) = (‖s • q‖⁻¹ * s) • q := by rw [hν]; simp only [smul_smul]
      rw [hv]
      refine norm_smul_sub_lt hu (hσ1 q hq) (hσu q hq) (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
        hs) ?_
      rw [← smul_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz']
    have h1 := hdir _ ⟨t, ht, p, hp, rfl⟩ (hS _ hx)
    have h2 := hdir x' hx'σ (hS _ hx')
    by_contra hne
    have := hsep _ hx _ hx' hne
    have h3 : ‖ν (t • p) - ν x'‖ < 4 * δ := by
      calc ‖ν (t • p) - ν x'‖ ≤ ‖ν (t • p) - u‖ + ‖ν x' - u‖ := by
            rw [← norm_neg (ν x' - u), neg_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < 4 * δ := by linarith
    linarith
  · intro x hx
    exact exists_face_mem_cone (convex_convexHull ℝ N)
      (hNf.isCompact_convexHull ℝ).isClosed hP1 (by norm_num) hPr hx

end Polytope

/-! ### The points `y_σ^{(i)}` and the sets `A_σ^{(i)}` -/

section Construction

variable {ι : Type*}

open Classical in
/-- The point `y_σ^{(i)}` of the proof of Theorem 3.1: a point of `X i` in the positive hull of
`σ` if there is one, otherwise a point of `σ` (and `0` if `σ` is empty). -/
noncomputable def baranyPoint (X : ι → Finset V) (i : ι) (σ : Set V) : V :=
  if h : ∃ x ∈ X i, x ∈ cone σ then h.choose
  else if hσ : σ.Nonempty then hσ.some else 0

open Classical in
/-- The set `A_σ^{(i)}` of the proof of Theorem 3.1: empty for `σ = P`; the half of `P` on the side
of `y_σ^{(i)}` (the set `P ∩ H⁺(y_σ^{(i)})`) if `X i` meets the positive hull of `σ`; otherwise
`σ` itself. -/
noncomputable def baranySet (X : ι → Finset V) (P : Set V) (i : ι) (σ : Set V) : Set V :=
  if σ = P then ∅
  else if ∃ x ∈ X i, x ∈ cone σ then {z ∈ P | 0 ≤ ⟪baranyPoint X i σ, z⟫} else σ

variable {X : ι → Finset V} {P : Set V} {i : ι} {σ : Set V}

theorem baranyPoint_of_exists (h : ∃ x ∈ X i, x ∈ cone σ) :
    baranyPoint X i σ ∈ X i ∧ baranyPoint X i σ ∈ cone σ := by
  rw [baranyPoint, dite_eq_left h]
  exact h.choose_spec

theorem baranyPoint_of_not_exists (h : ¬ ∃ x ∈ X i, x ∈ cone σ) (hσ : σ.Nonempty) :
    baranyPoint X i σ ∈ σ := by
  rw [baranyPoint, dite_eq_right h, dite_eq_left hσ]
  exact hσ.some_mem

/-- `y_σ^{(i)}` lies in the positive hull of `σ`. -/
theorem baranyPoint_mem_cone (hσ : σ.Nonempty) : baranyPoint X i σ ∈ cone σ := by
  by_cases h : ∃ x ∈ X i, x ∈ cone σ
  · exact (baranyPoint_of_exists h).2
  · exact subset_cone σ (baranyPoint_of_not_exists h hσ)

theorem baranySet_of_exists (hσP : σ ≠ P) (h : ∃ x ∈ X i, x ∈ cone σ) :
    baranySet X P i σ = {z ∈ P | 0 ≤ ⟪baranyPoint X i σ, z⟫} := by
  rw [baranySet, ite_eq_right hσP, ite_eq_left h]

theorem baranySet_of_not_exists (hσP : σ ≠ P) (h : ¬ ∃ x ∈ X i, x ∈ cone σ) :
    baranySet X P i σ = σ := by
  rw [baranySet, ite_eq_right hσP, ite_eq_right h]

/-- `A_P^{(i)} = ∅`. -/
@[simp] theorem baranySet_self : baranySet X P i P = ∅ := by
  rw [baranySet, ite_eq_left rfl]

/-- `A_σ^{(i)} ⊆ P` for a face `σ` of `P`. -/
theorem baranySet_subset (hσ : IsFace P σ) : baranySet X P i σ ⊆ P := by
  unfold baranySet
  split_ifs
  · exact empty_subset _
  · exact sep_subset _ _
  · exact (hσ : IsExposed ℝ P σ).subset

/-- `A_σ^{(i)}` is closed for a face `σ` of a closed set `P`. -/
theorem isClosed_baranySet (hPcl : IsClosed P) (hσ : IsFace P σ) :
    IsClosed (baranySet X P i σ) := by
  unfold baranySet
  split_ifs
  · exact isClosed_empty
  · exact hPcl.inter (isClosed_le (f := fun _ : V => (0 : ℝ))
      (g := fun z => ⟪baranyPoint X i σ, z⟫) continuous_const
      (continuous_const.inner continuous_id))
  · exact (hσ : IsExposed ℝ P σ).isClosed hPcl

/-- The covering condition at a proper face: `σ ⊆ A_σ^{(i)}`. -/
theorem subset_baranySet {S : Finset V} (hB : IsBaranyPolytope S P) (hσ : IsFace P σ)
    (hσP : σ ≠ P) : σ ⊆ baranySet X P i σ := by
  intro p hp
  by_cases h : ∃ x ∈ X i, x ∈ cone σ
  · rw [baranySet_of_exists hσP h]
    refine ⟨(hσ : IsExposed ℝ P σ).subset hp, ?_⟩
    obtain ⟨t, ht, q, hq, hyq⟩ := (baranyPoint_of_exists h).2
    rw [hyq, real_inner_smul_left]
    exact mul_nonneg ht (hB.inner_pos σ hσ hσP q hq p hp).le
  · rwa [baranySet_of_not_exists hσP h]

/-- If `0 ∈ conv X`, then every vector `p` has inner product at least `0` with some point of
`X`. -/
theorem exists_inner_nonneg_of_zero_mem {X : Finset V} (hX : (0 : V) ∈ convexHull ℝ (X : Set V))
    (p : V) : ∃ x ∈ X, 0 ≤ ⟪x, p⟫ := by
  by_contra h
  push Not at h
  have hconv : Convex ℝ {z : V | ⟪z, p⟫ < 0} := by
    have := convex_halfSpace_lt (innerSL ℝ p : V →L[ℝ] ℝ).toLinearMap.isLinear (0 : ℝ)
    simpa [real_inner_comm] using this
  have := convexHull_min (fun x hx => h x hx) hconv hX
  simp at this

/-- The covering condition at `P`: every point of `P` lies in some `A_τ^{(i)}`, `τ` a nonempty
proper face. -/
theorem exists_mem_baranySet {S : Finset V} (hB : IsBaranyPolytope S P) (hXS : ∀ x ∈ X i, x ∈ S)
    (hX0 : (0 : V) ∉ X i) (hXc : (0 : V) ∈ convexHull ℝ (X i : Set V)) {p : V} (hp : p ∈ P) :
    ∃ τ, IsFace P τ ∧ τ.Nonempty ∧ τ ≠ P ∧ p ∈ baranySet X P i τ := by
  obtain ⟨x, hx, hxp⟩ := exists_inner_nonneg_of_zero_mem hXc p
  have hx0 : x ≠ 0 := fun h => hX0 (h ▸ hx)
  obtain ⟨τ, hτ, hτne, hτP, hxτ⟩ := hB.exists_face x hx0
  have h : ∃ x ∈ X i, x ∈ cone τ := ⟨x, hx, hxτ⟩
  refine ⟨τ, hτ, hτne, hτP, ?_⟩
  rw [baranySet_of_exists hτP h]
  refine ⟨hp, ?_⟩
  obtain ⟨hyX, hyτ⟩ := baranyPoint_of_exists h
  set y := baranyPoint X i τ
  have hdir := hB.dir_eq τ hτ hτP y (hXS y hyX) x (hXS x hx) hyτ hxτ
  have hy0 : y ≠ 0 := fun h => hX0 (h ▸ hyX)
  have hy : y = (‖y‖ * ‖x‖⁻¹) • x := by
    rw [mul_smul, ← hdir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul]
  rw [hy, real_inner_smul_left]
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))) hxp

/-- The covering condition of Theorem 1.1 for the sets `A_σ^{(i)}`: every point of a face `σ` of
`P` lies in `A_τ^{(i)}` for a nonempty face `τ ⊆ σ` (`τ = σ` if `σ` is proper). -/
theorem exists_subset_mem_baranySet {S : Finset V} (hB : IsBaranyPolytope S P)
    (hXS : ∀ x ∈ X i, x ∈ S) (hX0 : (0 : V) ∉ X i)
    (hXc : (0 : V) ∈ convexHull ℝ (X i : Set V)) (hσ : IsFace P σ) {p : V} (hp : p ∈ σ) :
    ∃ τ, IsFace P τ ∧ τ.Nonempty ∧ τ ⊆ σ ∧ p ∈ baranySet X P i τ := by
  by_cases hσP : σ = P
  · subst hσP
    obtain ⟨τ, hτ, hτne, -, hpτ⟩ := exists_mem_baranySet hB hXS hX0 hXc hp
    exact ⟨τ, hτ, hτne, (hτ : IsExposed ℝ σ τ).subset, hpτ⟩
  · exact ⟨σ, hσ, ⟨p, hp⟩, subset_rfl, subset_baranySet hB hσ hσP hp⟩

/-- The final step: if `0` is a convex combination of points `y i`, each of which is either a
point of `X i` with `⟪y i, z⟫ ≥ 0` or a point with `⟪y i, z⟫ > 0`, then `0` is a convex
combination of a choice of points of the `X i`. -/
theorem exists_of_inner_nonneg [Fintype ι] (X : ι → Finset V) (hX : ∀ i, (X i).Nonempty)
    (G : ι → Prop) (y : ι → V) (z : V) (hG : ∀ i, G i → y i ∈ X i ∧ 0 ≤ ⟪y i, z⟫)
    (hB : ∀ i, ¬ G i → 0 < ⟪y i, z⟫) (h0 : (0 : V) ∈ convexHull ℝ (range y)) :
    ∃ x : ι → V, (∀ i, x i ∈ X i) ∧ (0 : V) ∈ convexHull ℝ (range x) := by
  classical
  obtain ⟨κ, _, w, zz, hw0, hw1, hzz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h0
  choose c hc using hzz
  have hinner : ∑ j, w j * ⟪y (c j), z⟫ = 0 := by
    have : ⟪∑ j, w j • zz j, z⟫ = 0 := by rw [hsum, inner_zero_left]
    rw [sum_inner] at this
    simpa [real_inner_smul_left, hc] using this
  have hnn : ∀ j, 0 ≤ w j * ⟪y (c j), z⟫ := fun j => by
    refine mul_nonneg (hw0 j) ?_
    by_cases h : G (c j)
    · exact (hG _ h).2
    · exact (hB _ h).le
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).1 hinner
  let x : ι → V := fun i => if G i then y i else (hX i).choose
  refine ⟨x, fun i => ?_, ?_⟩
  · by_cases h : G i
    · simp only [x, ite_eq_left h]; exact (hG i h).1
    · simp only [x, ite_eq_right h]; exact (hX i).choose_spec
  · refine mem_convexHull_of_exists_fintype w (fun j => x (c j)) hw0 hw1
      (fun j => mem_range_self _) ?_
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : G (c j)
    · simp only [x, ite_eq_left h, hc]
    · have hw : w j = 0 := by
        rcases mul_eq_zero.1 (hzero j (Finset.mem_univ _)) with h' | h'
        · exact h'
        · exact absurd h' (hB _ h).ne'
      simp [hw]

/-- The conclusion of Theorem 3.1 from the output of Theorem 1.1: nonempty proper faces `σ i`
with `0 ∈ conv {y_{σ i}^{(i)}}` and a common point `z` of the sets `A_{σ i}^{(i)}`. -/
theorem exists_of_mem_baranySet [Fintype ι] {S : Finset V} (hB : IsBaranyPolytope S P)
    (hX : ∀ i, (X i).Nonempty) (σ : ι → Set V) (hσ : ∀ i, IsFace P (σ i))
    (hσP : ∀ i, σ i ≠ P) (z : V) (hz : ∀ i, z ∈ baranySet X P i (σ i))
    (h0 : (0 : V) ∈ convexHull ℝ (range fun i => baranyPoint X i (σ i))) :
    ∃ x : ι → V, (∀ i, x i ∈ X i) ∧ (0 : V) ∈ convexHull ℝ (range x) := by
  refine exists_of_inner_nonneg X hX (fun i => ∃ x ∈ X i, x ∈ cone (σ i)) _ z
    (fun i h => ⟨(baranyPoint_of_exists h).1, ?_⟩) (fun i h => ?_) h0
  · have := hz i
    rw [baranySet_of_exists (hσP i) h] at this
    exact this.2
  · have hzi := hz i
    rw [baranySet_of_not_exists (hσP i) h] at hzi
    exact hB.inner_pos _ (hσ i) (hσP i) _ (baranyPoint_of_not_exists h ⟨z, hzi⟩) z hzi

/-- The case where some `X i` contains `0`. -/
theorem exists_of_zero_mem (X : ι → Finset V) (hX : ∀ i, (X i).Nonempty) {i₀ : ι}
    (h : (0 : V) ∈ X i₀) : ∃ x : ι → V, (∀ i, x i ∈ X i) ∧ (0 : V) ∈ convexHull ℝ (range x) := by
  classical
  refine ⟨fun i => if i = i₀ then 0 else (hX i).choose, fun i => ?_,
    subset_convexHull ℝ _ ⟨i₀, by simp⟩⟩
  by_cases hi : i = i₀
  · subst hi; simpa using h
  · simpa [hi] using (hX i).choose_spec

end Construction

end Barany
end ColorfulKomiya
