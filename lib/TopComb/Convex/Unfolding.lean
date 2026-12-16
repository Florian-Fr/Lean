module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Unfolding two adjacent faces into the plane

The step of the unfolding of face walks of convex polyhedra (Lemma 2.2 of arXiv:2508.19362).

Let `A` and `B` be two different exposed subsets of a compact convex set `X` in a real inner
product space, each spanning an affine plane, with at least two common points (two faces of a
convex polyhedron that share an edge). Given an isometric embedding `f` of `A` into a
two-dimensional real inner product space `P`, there is exactly one isometric embedding `g` of `B`
into `P` such that `f` and `g` together give a homeomorphism of `A ∪ B` onto its image
(`TopComb.existsUnique_hingeEmbedding`): `B` is unfolded about the common edge onto the other
side of its image.

The proof works with orthonormal frames. For points `u ≠ v` and `a` off the line `uv`, the frame
`frame₁ (v - u)`, `frame₂ (v - u) (a - u)` (Gram–Schmidt) depends only on the inner products of
`v - u` and `a - u`; an isometric embedding of a set preserves the inner products of differences,
so it maps the frame coordinates of a set to the frame coordinates of its image
(`TopComb.Unfolding.isometry_coords`). In the plane `P` the image frame is an orthonormal basis.

## Main results

* `TopComb.HingeEmbedding`: two maps on `A` and `B` glue to a homeomorphism of `A ∪ B` onto its
  image.
* `TopComb.existsUnique_hingeEmbedding`: the unique unfolding of `B` along `A`.
* `TopComb.isometry_lineMap`: an isometric embedding of a set into a strictly convex space maps
  points of segments in the set to the corresponding points of the image segments.
-/

@[expose] public section

namespace TopComb

open Module Set
open scoped RealInnerProductSpace

/-- Two maps `f : A → P` and `g : B → P` glue to a homeomorphism of `A ∪ B` onto its image: there
is a topological embedding of `A ∪ B` into `P` that restricts to `f` on `A` and to `g` on `B`. -/
def HingeEmbedding {E P : Type*} [TopologicalSpace E] [TopologicalSpace P] (A B : Set E)
    (f : A → P) (g : B → P) : Prop :=
  ∃ h : ↥(A ∪ B) → P, Topology.IsEmbedding h ∧
    (∀ x : A, h (inclusion subset_union_left x) = f x) ∧
      ∀ x : B, h (inclusion subset_union_right x) = g x

theorem HingeEmbedding.symm {E P : Type*} [TopologicalSpace E] [TopologicalSpace P]
    {A B : Set E} {f : A → P} {g : B → P} (h : HingeEmbedding A B f g) :
    HingeEmbedding B A g f := by
  obtain ⟨h, hh, hf, hg⟩ := h
  let e : ↥(B ∪ A) ≃ₜ ↥(A ∪ B) := Homeomorph.setCongr (union_comm B A)
  exact ⟨h ∘ e, hh.comp e.isEmbedding, fun x => hg x, fun x => hf x⟩

namespace Unfolding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit vector in the direction of `V` (the first vector of a Gram–Schmidt frame). -/
noncomputable def frame₁ (V : E) : E := ‖V‖⁻¹ • V

/-- The component of `A` orthogonal to `V`. -/
noncomputable def frameW (V A : E) : E := A - ⟪A, frame₁ V⟫ • frame₁ V

/-- The second vector of the Gram–Schmidt frame of `V`, `A`. -/
noncomputable def frame₂ (V A : E) : E := ‖frameW V A‖⁻¹ • frameW V A

theorem norm_frame₁ {V : E} (hV : V ≠ 0) : ‖frame₁ V‖ = 1 := by
  rw [frame₁, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hV)]

theorem norm_frame₂ {V A : E} (hW : frameW V A ≠ 0) : ‖frame₂ V A‖ = 1 := by
  rw [frame₂, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hW)]

theorem inner_frame₁_frame₂ {V A : E} (hV : V ≠ 0) : ⟪frame₁ V, frame₂ V A⟫ = 0 := by
  have h1 : ⟪frame₁ V, frame₁ V⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_frame₁ hV, one_pow]
  rw [frame₂, frameW, real_inner_smul_right, inner_sub_right, real_inner_smul_right, h1,
    real_inner_comm, mul_one, sub_self, mul_zero]

/-- A continuous linear functional that vanishes on `V` sees `A` and `frameW V A` alike. -/
theorem map_frameW (l : E →L[ℝ] ℝ) {V A : E} (hl : l V = 0) : l (frameW V A) = l A := by
  simp [frameW, frame₁, hl]

/-- The frame coordinates depend only on the inner products. -/
theorem frame_congr {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {V A X : E}
    {V' A' X' : P} (hVV : ⟪V', V'⟫ = ⟪V, V⟫) (hAV : ⟪A', V'⟫ = ⟪A, V⟫) (hAA : ⟪A', A'⟫ = ⟪A, A⟫)
    (hXV : ⟪X', V'⟫ = ⟪X, V⟫) (hXA : ⟪X', A'⟫ = ⟪X, A⟫) :
    ⟪X', frame₁ V'⟫ = ⟪X, frame₁ V⟫ ∧ ⟪X', frame₂ V' A'⟫ = ⟪X, frame₂ V A⟫ ∧
      ‖frameW V' A'‖ = ‖frameW V A‖ := by
  have hnV : ‖V'‖ = ‖V‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hVV]
  have hf : ∀ {Y : E} {Y' : P}, ⟪Y', V'⟫ = ⟪Y, V⟫ → ⟪Y', frame₁ V'⟫ = ⟪Y, frame₁ V⟫ := by
    intro Y Y' h
    rw [frame₁, frame₁, real_inner_smul_right, real_inner_smul_right, hnV, h]
  have hff : ⟪frame₁ V', frame₁ V'⟫ = ⟪frame₁ V, frame₁ V⟫ := by
    rw [frame₁, frame₁, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hnV, hVV]
  have hA1 := hf hAV
  have hX1 := hf hXV
  have hXW : ⟪X', frameW V' A'⟫ = ⟪X, frameW V A⟫ := by
    rw [frameW, frameW, inner_sub_right, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, hA1, hX1, hXA]
  have hWW : ⟪frameW V' A', frameW V' A'⟫ = ⟪frameW V A, frameW V A⟫ := by
    simp only [frameW, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [real_inner_comm A' (frame₁ V'), real_inner_comm A (frame₁ V), hA1, hff, hAA]
  have hnW : ‖frameW V' A'‖ = ‖frameW V A‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hWW]
  refine ⟨hX1, ?_, hnW⟩
  rw [frame₂, frame₂, real_inner_smul_right, real_inner_smul_right, hnW, hXW]

/-- An isometry of a set preserves the inner products of differences. -/
theorem isometry_inner {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {s : Set E}
    {h : s → P} (hh : Isometry h) (u x y : s) :
    ⟪h x - h u, h y - h u⟫ = ⟪(x : E) - u, (y : E) - u⟫ := by
  have hd : ∀ p q : s, ‖h p - h q‖ = ‖(p : E) - q‖ := by
    intro p q
    rw [← dist_eq_norm, ← dist_eq_norm, hh.dist_eq, Subtype.dist_eq]
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, hd, hd, hd]

/-- An isometric embedding of a set maps frame coordinates to frame coordinates. -/
theorem isometry_coords {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] {s : Set E}
    {h : s → P} (hh : Isometry h) (u v a x : s) :
    ⟪h x - h u, frame₁ (h v - h u)⟫ = ⟪(x : E) - u, frame₁ ((v : E) - u)⟫ ∧
      ⟪h x - h u, frame₂ (h v - h u) (h a - h u)⟫ =
        ⟪(x : E) - u, frame₂ ((v : E) - u) ((a : E) - u)⟫ ∧
      ‖frameW (h v - h u) (h a - h u)‖ = ‖frameW ((v : E) - u) ((a : E) - u)‖ :=
  frame_congr (isometry_inner hh u v v) (isometry_inner hh u a v) (isometry_inner hh u a a)
    (isometry_inner hh u x v) (isometry_inner hh u x a)

/-- In a two-dimensional subspace `W` containing two orthonormal vectors, every vector of `W` is
the sum of its components along them. -/
private theorem eq_add_of_mem {W : Submodule ℝ E} (hW : finrank ℝ W = 2) {e₁ e₂ z : E}
    (h₁ : e₁ ∈ W) (h₂ : e₂ ∈ W) (hn₁ : ‖e₁‖ = 1) (hn₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    (hz : z ∈ W) : z = ⟪z, e₁⟫ • e₁ + ⟪z, e₂⟫ • e₂ := by
  have i₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁, one_pow]
  have i₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂, one_pow]
  have i₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  have hli : LinearIndependent ℝ ![e₁, e₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have a₁ := congrArg (fun w => ⟪w, e₁⟫) hst
    have a₂ := congrArg (fun w => ⟪w, e₂⟫) hst
    simp only [inner_add_left, real_inner_smul_left, i₁, i₂, i₂₁, h₁₂, inner_zero_left] at a₁ a₂
    constructor <;> linarith
  have hfin : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by rw [hW]; norm_num)
  have hspan : Submodule.span ℝ (range ![e₁, e₂]) = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Matrix.range_cons_cons_empty]
      rintro x (rfl | rfl)
      exacts [h₁, h₂]
    · rw [finrank_span_eq_card hli, hW, Fintype.card_fin]
  rw [← hspan, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hz
  obtain ⟨s, t, rfl⟩ := hz
  simp only [inner_add_left, real_inner_smul_left, i₁, i₂, i₂₁, h₁₂]
  simp

private theorem norm_smul_add_smul {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (c d : ℝ) : ‖c • e₁ + d • e₂‖ = √(c ^ 2 + d ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, h₁₂, h₁, h₂, Real.norm_eq_abs, Real.norm_eq_abs]
  congr 1
  simp only [mul_one, mul_zero, sq_abs]
  ring

/-- A continuous linear functional that is constant on a set is constant on its affine span. -/
private theorem eq_of_mem_affineSpan {s : Set E} {l : E →L[ℝ] ℝ} {c : ℝ} (h : ∀ x ∈ s, l x = c)
    {x : E} (hx : x ∈ affineSpan ℝ s) : l x = c := by
  refine affineSpan_induction (p := fun x => l x = c) hx h fun t p q r hp hq hr => ?_
  simp only [vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hp, hq, hr, sub_self,
    smul_eq_mul, mul_zero, zero_add]

/-- If `A ≠ B` are exposed subsets of `X` spanning planes and `u ∈ A ∩ B`, then a functional that
exposes `B` is not constant on `A`. -/
private theorem exists_lt_of_ne {X A B : Set E} {l : E →L[ℝ] ℝ}
    (hB : B = {x ∈ X | ∀ y ∈ X, l y ≤ l x}) (hAX : A ⊆ X) (hA : IsExposed ℝ X A)
    (hA2 : finrank ℝ (affineSpan ℝ A).direction = 2)
    (hB2 : finrank ℝ (affineSpan ℝ B).direction = 2) (hAB : A ≠ B) {u : E} (hu : u ∈ A ∩ B) :
    ∃ a ∈ A, l a < l u := by
  by_contra! h
  have huB : u ∈ X ∧ ∀ y ∈ X, l y ≤ l u := by rw [hB] at hu; exact hu.2
  have hsub : A ⊆ B := by
    intro a ha
    rw [hB]
    exact ⟨hAX ha, fun y hy => (huB.2 y hy).trans (h a ha)⟩
  have hfin : FiniteDimensional ℝ (affineSpan ℝ B).direction :=
    Module.finite_of_finrank_pos (by rw [hB2]; norm_num)
  have hspan : affineSpan ℝ A = affineSpan ℝ B := by
    have hle : affineSpan ℝ A ≤ affineSpan ℝ B := affineSpan_mono ℝ hsub
    refine AffineSubspace.ext_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hA2, hB2]))
      ⟨u, subset_affineSpan ℝ A hu.1, subset_affineSpan ℝ B hu.2⟩
  obtain ⟨y, hyB, hyA⟩ : ∃ y ∈ B, y ∉ A := by
    by_contra! h'
    exact hAB (hsub.antisymm h')
  obtain ⟨lA, hlA⟩ := hA ⟨u, hu.1⟩
  have hyX : y ∈ X := by rw [hB] at hyB; exact hyB.1
  have huA : ∀ z ∈ X, lA z ≤ lA u := by
    have := hu.1; rw [hlA] at this; exact this.2
  have hy : lA y = lA u := by
    refine eq_of_mem_affineSpan (s := A) (fun z hz => ?_) ?_
    · have hz' := hz; rw [hlA] at hz'
      exact le_antisymm (huA z hz'.1) (hz'.2 u (hAX hu.1))
    · rw [hspan]; exact subset_affineSpan ℝ B hyB
  apply hyA
  rw [hlA]
  exact ⟨hyX, fun z hz => hy ▸ huA z hz⟩

/-- The frame of a face `A` along a common edge `uv` with `B`, with its third point `a` on the
side where the functional `l` exposing `B` is smaller: `A` lies in the plane of the frame, on the
nonnegative side of the second frame vector, and meets `B` exactly on the edge line. -/
private theorem side {X A B : Set E} {l : E →L[ℝ] ℝ} (hB : B = {x ∈ X | ∀ y ∈ X, l y ≤ l x})
    (hAX : A ⊆ X) (hA2 : finrank ℝ (affineSpan ℝ A).direction = 2) {u v a : E}
    (hu : u ∈ A ∩ B) (hv : v ∈ A ∩ B) (huv : u ≠ v) (ha : a ∈ A) (hla : l a < l u) :
    frameW (v - u) (a - u) ≠ 0 ∧
      (∀ x ∈ A, x - u = ⟪x - u, frame₁ (v - u)⟫ • frame₁ (v - u) +
        ⟪x - u, frame₂ (v - u) (a - u)⟫ • frame₂ (v - u) (a - u)) ∧
      (∀ x ∈ A, 0 ≤ ⟪x - u, frame₂ (v - u) (a - u)⟫) ∧
      ∀ x ∈ A, x ∈ B ↔ ⟪x - u, frame₂ (v - u) (a - u)⟫ = 0 := by
  have huB : u ∈ X ∧ ∀ y ∈ X, l y ≤ l u := by have := hu.2; rw [hB] at this; exact this
  have hvB : v ∈ X ∧ ∀ y ∈ X, l y ≤ l v := by have := hv.2; rw [hB] at this; exact this
  have hluv : l v = l u := le_antisymm (huB.2 v hvB.1) (hvB.2 u huB.1)
  have hVu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have hl₁ : l (frame₁ (v - u)) = 0 := by simp [frame₁, hluv]
  have hlV : l (v - u) = 0 := by simp [hluv]
  have hlW : l (frameW (v - u) (a - u)) = l a - l u := by
    rw [map_frameW l hlV, map_sub]
  have hW : frameW (v - u) (a - u) ≠ 0 := by
    intro h; rw [h, map_zero] at hlW; linarith
  have hl₂ : l (frame₂ (v - u) (a - u)) < 0 := by
    rw [frame₂, map_smul, hlW, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hW)) (by linarith)
  have hdir : ∀ {x y : E}, x ∈ A → y ∈ A → x - y ∈ (affineSpan ℝ A).direction := fun hx hy =>
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ A hx) (subset_affineSpan ℝ A hy)
  have h₁ : frame₁ (v - u) ∈ (affineSpan ℝ A).direction :=
    Submodule.smul_mem _ _ (hdir hv.1 hu.1)
  have h₂ : frame₂ (v - u) (a - u) ∈ (affineSpan ℝ A).direction :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (hdir ha hu.1) (Submodule.smul_mem _ _ h₁))
  have hexp : ∀ x ∈ A, x - u = ⟪x - u, frame₁ (v - u)⟫ • frame₁ (v - u) +
      ⟪x - u, frame₂ (v - u) (a - u)⟫ • frame₂ (v - u) (a - u) := fun x hx =>
    eq_add_of_mem hA2 h₁ h₂ (norm_frame₁ hVu) (norm_frame₂ hW) (inner_frame₁_frame₂ hVu)
      (hdir hx hu.1)
  have hlx : ∀ x ∈ A, l x - l u = ⟪x - u, frame₂ (v - u) (a - u)⟫ * l (frame₂ (v - u) (a - u)) := by
    intro x hx
    have e := congrArg l (hexp x hx)
    simp only [map_add, map_smul, map_sub, hl₁, smul_eq_mul, mul_zero, zero_add] at e
    exact e
  refine ⟨hW, hexp, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 := hlx x hx
    have h2 := huB.2 x (hAX hx)
    by_contra! h3
    nlinarith
  · constructor
    · intro hxB
      rw [hB] at hxB
      have h1 := hlx x hx
      have h2 : l x = l u := le_antisymm (huB.2 x hxB.1) (hxB.2 u huB.1)
      rw [h2, sub_self] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_right hl₂.ne
    · intro h0
      have h1 := hlx x hx
      rw [h0, zero_mul, sub_eq_zero] at h1
      rw [hB]
      exact ⟨hAX hx, fun y hy => h1 ▸ huB.2 y hy⟩

/-- Small parameters for the overlap of two triangles on the same side of their common base. -/
private theorem exists_small (L κ p q : ℝ) (hL : 0 < L) :
    ∃ ε τ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ τ ∧ τ ≤ 1 ∧ ε * κ ≤ 1 ∧
      τ * L + ε * κ * (q - τ * L) = L / 2 + ε * (p - L / 2) := by
  let τ : ℝ → ℝ := fun ε => (L / 2 + ε * (p - L / 2) - ε * κ * q) / ((1 - ε * κ) * L)
  have hτ : ContinuousAt τ 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    simp [hL.ne']
  have hτ0 : τ 0 = 1 / 2 := by
    simp only [τ]
    field_simp
    ring
  have h1 : ∀ᶠ ε in nhds (0 : ℝ), τ ε ∈ Ioo 0 1 :=
    hτ.eventually_mem (Ioo_mem_nhds (by rw [hτ0]; norm_num) (by rw [hτ0]; norm_num))
  have h2 : ∀ᶠ ε in nhds (0 : ℝ), ε * κ < 1 := by
    have hc : ContinuousAt (fun ε : ℝ => ε * κ) 0 := by fun_prop
    exact hc.eventually_mem (Iio_mem_nhds (by simp))
  have h3 : ∀ᶠ ε in nhds (0 : ℝ), ε < 1 := Iio_mem_nhds one_pos
  obtain ⟨ε, ⟨hτ1, hεκ, hε1⟩, hε0⟩ :=
    (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  refine ⟨ε, τ ε, hε0, hε1.le, hτ1.1.le, hτ1.2.le, hεκ.le, ?_⟩
  have hD : (1 - ε * κ) * L ≠ 0 := mul_ne_zero (by linarith) hL.ne'
  have hτe : τ ε * ((1 - ε * κ) * L) = L / 2 + ε * (p - L / 2) - ε * κ * q :=
    div_mul_cancel₀ _ hD
  linear_combination hτe

/-- In a two-dimensional space, every vector is the sum of its components along two orthonormal
vectors. -/
private theorem eq_add_of_finrank_eq_two {P : Type*} [NormedAddCommGroup P]
    [InnerProductSpace ℝ P] (hP : finrank ℝ P = 2) {e₁ e₂ : P} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : ⟪e₁, e₂⟫ = 0) (z : P) : z = ⟪z, e₁⟫ • e₁ + ⟪z, e₂⟫ • e₂ := by
  have hon : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [h₁, h₂, h₁₂, real_inner_comm e₁ e₂]
  let b := OrthonormalBasis.mk hon
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hP])).ge
  have e := b.sum_repr' z
  simp only [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at e
  rw [real_inner_comm z e₁, real_inner_comm z e₂] at e
  exact e.symm

/-- The coefficients along two orthonormal vectors are unique. -/
private theorem coeffs_eq {e₁ e₂ : E} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h₁₂ : ⟪e₁, e₂⟫ = 0)
    {c d c' d' : ℝ} (h : c • e₁ + d • e₂ = c' • e₁ + d' • e₂) : c = c' ∧ d = d' := by
  have i₁ : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₁, one_pow]
  have i₂ : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h₂, one_pow]
  have i₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h₁₂]
  have a₁ := congrArg (fun w => ⟪w, e₁⟫) h
  have a₂ := congrArg (fun w => ⟪w, e₂⟫) h
  simp only [inner_add_left, real_inner_smul_left, i₁, i₂, i₂₁, h₁₂] at a₁ a₂
  constructor <;> linarith

/-- An isometric embedding of a set into a plane, written in the frames of three points. -/
theorem isometry_expansion {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    (hP : finrank ℝ P = 2) {s : Set E} {h : s → P} (hh : Isometry h) (u v a : s)
    (huv : (u : E) ≠ v) (hW : frameW ((v : E) - u) ((a : E) - u) ≠ 0) :
    ‖frame₁ (h v - h u)‖ = 1 ∧ ‖frame₂ (h v - h u) (h a - h u)‖ = 1 ∧
      ⟪frame₁ (h v - h u), frame₂ (h v - h u) (h a - h u)⟫ = 0 ∧
      ∀ x : s, h x = h u + (⟪(x : E) - u, frame₁ ((v : E) - u)⟫ • frame₁ (h v - h u) +
        ⟪(x : E) - u, frame₂ ((v : E) - u) ((a : E) - u)⟫ • frame₂ (h v - h u) (h a - h u)) := by
  have hVU : h v - h u ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    exact huv (congrArg Subtype.val (hh.injective e)).symm
  have hW' : frameW (h v - h u) (h a - h u) ≠ 0 := by
    rw [← norm_ne_zero_iff, (isometry_coords hh u v a u).2.2, norm_ne_zero_iff]
    exact hW
  have h1 := norm_frame₁ hVU
  have h2 := norm_frame₂ hW'
  have h12 := inner_frame₁_frame₂ (A := h a - h u) hVU
  refine ⟨h1, h2, h12, fun x => ?_⟩
  have e := eq_add_of_finrank_eq_two hP h1 h2 h12 (h x - h u)
  rw [(isometry_coords hh u v a x).1, (isometry_coords hh u v a x).2.1] at e
  rw [← e]
  abel

end Unfolding

/-- An isometric embedding of a set `s` into a strictly convex space maps a point of a segment of
`s` to the corresponding point of the image segment (used for Lemma 2.5 of arXiv:2508.19362). -/
theorem isometry_lineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [StrictConvexSpace ℝ F] {s : Set E} {h : s → F}
    (hh : Isometry h) (x y z : s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : (z : E) = AffineMap.lineMap (x : E) y t) : h z = AffineMap.lineMap (h x) (h y) t := by
  apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
  · rw [hh.dist_eq, hh.dist_eq, Subtype.dist_eq, Subtype.dist_eq, hz, dist_left_lineMap,
      Real.norm_of_nonneg ht.1]
  · rw [hh.dist_eq, hh.dist_eq, Subtype.dist_eq, Subtype.dist_eq, hz, dist_comm,
      dist_right_lineMap, Real.norm_of_nonneg (sub_nonneg.2 ht.2), dist_comm (x : E)]

open Unfolding in
/-- **Unfolding a face along a common edge** (the step of Lemma 2.2 of arXiv:2508.19362). Let
`A ≠ B` be exposed subsets of a compact convex set `X` in a real inner product space, each spanning
a plane (two faces of a convex polyhedron), with at least two common points (a common edge). For
every isometric embedding `f` of `A` into a two-dimensional real inner product space `P` there is
exactly one isometric embedding `g` of `B` into `P` such that `f` and `g` glue to a homeomorphism
of `A ∪ B` onto its image. -/
theorem existsUnique_hingeEmbedding {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (hP : finrank ℝ P = 2) {X A B : Set E}
    (hXc : IsCompact X) (hX : Convex ℝ X) (hA : IsExposed ℝ X A) (hB : IsExposed ℝ X B)
    (hA2 : finrank ℝ (affineSpan ℝ A).direction = 2)
    (hB2 : finrank ℝ (affineSpan ℝ B).direction = 2) (hAB : A ≠ B) (hAB2 : (A ∩ B).Nontrivial)
    (f : A → P) (hf : Isometry f) :
    ∃! g : B → P, Isometry g ∧ HingeEmbedding A B f g := by
  classical
  obtain ⟨u, ⟨huA, huB⟩, v, ⟨hvA, hvB⟩, huv⟩ := hAB2
  obtain ⟨lA, hlA⟩ := hA ⟨u, huA⟩
  obtain ⟨lB, hlB⟩ := hB ⟨u, huB⟩
  have hAX : A ⊆ X := hA.subset
  have hBX : B ⊆ X := hB.subset
  have hAc : IsCompact A := hA.isCompact hXc
  have hBc : IsCompact B := hB.isCompact hXc
  have hAconv : Convex ℝ A := hA.convex hX
  have hBconv : Convex ℝ B := hB.convex hX
  obtain ⟨a, ha, hla⟩ := exists_lt_of_ne hlB hAX hA hA2 hB2 hAB ⟨huA, huB⟩
  obtain ⟨b, hb, hlb⟩ := exists_lt_of_ne hlA hBX hB hB2 hA2 hAB.symm ⟨huB, huA⟩
  obtain ⟨hWA, hexpA, hβA, hiffA⟩ := side hlB hAX hA2 ⟨huA, huB⟩ ⟨hvA, hvB⟩ huv ha hla
  obtain ⟨hWB, hexpB, hβB, hiffB⟩ := side hlA hBX hB2 ⟨huB, huA⟩ ⟨hvB, hvA⟩ huv hb hlb
  obtain ⟨hE₁, hE₂, hE₁₂, hfx⟩ := isometry_expansion hP hf ⟨u, huA⟩ ⟨v, hvA⟩ ⟨a, ha⟩ huv hWA
  dsimp only at hfx
  have hVu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have hf₁ : ‖frame₁ (v - u)‖ = 1 := norm_frame₁ hVu
  have hfb : ‖frame₂ (v - u) (b - u)‖ = 1 := norm_frame₂ hWB
  have hf₁b : ⟪frame₁ (v - u), frame₂ (v - u) (b - u)⟫ = 0 := inner_frame₁_frame₂ hVu
  set U := f ⟨u, huA⟩ with hU
  set E₁ := frame₁ (f ⟨v, hvA⟩ - U) with hE₁def
  set E₂ := frame₂ (f ⟨v, hvA⟩ - U) (f ⟨a, ha⟩ - U) with hE₂def
  set f₁ := frame₁ (v - u) with hf₁def
  set fa := frame₂ (v - u) (a - u) with hfadef
  set fb := frame₂ (v - u) (b - u) with hfbdef
  -- points of a face are determined by their frame coordinates
  have hinjA : ∀ x ∈ A, ∀ y ∈ A, ⟪x - u, f₁⟫ = ⟪y - u, f₁⟫ → ⟪x - u, fa⟫ = ⟪y - u, fa⟫ →
      x = y := by
    intro x hx y hy h1 h2
    have e1 := hexpA x hx
    have e2 := hexpA y hy
    rw [h1, h2, ← e2] at e1
    exact sub_left_injective e1
  have hinjB : ∀ x ∈ B, ∀ y ∈ B, ⟪x - u, f₁⟫ = ⟪y - u, f₁⟫ → ⟪x - u, fb⟫ = ⟪y - u, fb⟫ →
      x = y := by
    intro x hx y hy h1 h2
    have e1 := hexpB x hx
    have e2 := hexpB y hy
    rw [h1, h2, ← e2] at e1
    exact sub_left_injective e1
  let F₁ : E → P := fun x => U + (⟪x - u, f₁⟫ • E₁ + ⟪x - u, fa⟫ • E₂)
  let F₂ : E → P := fun x => U + (⟪x - u, f₁⟫ • E₁ + (-⟪x - u, fb⟫) • E₂)
  let g : B → P := fun y => F₂ y
  have hcoef : ∀ {c d c' d' : ℝ}, U + (c • E₁ + d • E₂) = U + (c' • E₁ + d' • E₂) →
      c = c' ∧ d = d' := fun h => coeffs_eq hE₁ hE₂ hE₁₂ (add_left_cancel h)
  -- `g` is an isometric embedding
  have hgiso : Isometry g := by
    refine Isometry.of_dist_eq fun y y' => ?_
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have e1 : g y - g y' = (⟪(y : E) - u, f₁⟫ - ⟪(y' : E) - u, f₁⟫) • E₁ +
        (-(⟪(y : E) - u, fb⟫ - ⟪(y' : E) - u, fb⟫)) • E₂ := by
      simp only [g, F₂]
      module
    have e2 : (y : E) - y' = (⟪(y : E) - u, f₁⟫ - ⟪(y' : E) - u, f₁⟫) • f₁ +
        (⟪(y : E) - u, fb⟫ - ⟪(y' : E) - u, fb⟫) • fb := by
      have h1 := hexpB y y.2
      have h2 := hexpB y' y'.2
      linear_combination (norm := module) h1 - h2
    rw [e1, e2, norm_smul_add_smul hE₁ hE₂ hE₁₂, norm_smul_add_smul hf₁ hfb hf₁b, neg_sq]
  -- the glued map
  have hF₁ : Continuous F₁ := by fun_prop
  have hF₂ : Continuous F₂ := by fun_prop
  have hF₁₂ : ∀ x ∈ A, x ∈ B → F₁ x = F₂ x := by
    intro x hxA hxB
    simp only [F₁, F₂, (hiffA x hxA).1 hxB, (hiffB x hxB).1 hxA, neg_zero]
  let H : E → P := A.piecewise F₁ F₂
  have hHA : ∀ x ∈ A, H x = F₁ x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hHB : ∀ x ∈ B, H x = F₂ x := by
    intro x hx
    by_cases hxA : x ∈ A
    · rw [hHA x hxA, hF₁₂ x hxA hx]
    · exact piecewise_eq_of_notMem _ _ _ hxA
  have hHcont : ContinuousOn H (A ∪ B) :=
    (hF₁.continuousOn.congr hHA).union_of_isClosed (hF₂.continuousOn.congr hHB) hAc.isClosed
      hBc.isClosed
  have hHinj : InjOn H (A ∪ B) := by
    have hBB : ∀ x ∈ B, ∀ y ∈ B, F₂ x = F₂ y → x = y := by
      intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := hcoef hxy
      exact hinjB x hx y hy h1 (neg_inj.1 h2)
    have hAB' : ∀ x ∈ A, ∀ y ∈ B, F₁ x = F₂ y → x = y := by
      intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := hcoef hxy
      have hxa := hβA x hx
      have hyb := hβB y hy
      have hx0 : ⟪x - u, fa⟫ = 0 := by linarith
      have hxB : x ∈ B := (hiffA x hx).2 hx0
      refine hBB x hxB y hy ?_
      rw [← hF₁₂ x hx hxB, hxy]
    intro x hx y hy hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · rw [hHA x hxA, hHA y hyA] at hxy
      obtain ⟨h1, h2⟩ := hcoef hxy
      exact hinjA x hxA y hyA h1 h2
    · have hyB : y ∈ B := hy.resolve_left hyA
      rw [hHA x hxA, hHB y hyB] at hxy
      exact hAB' x hxA y hyB hxy
    · have hxB : x ∈ B := hx.resolve_left hxA
      rw [hHB x hxB, hHA y hyA] at hxy
      exact (hAB' y hyA x hxB hxy.symm).symm
    · have hxB : x ∈ B := hx.resolve_left hxA
      have hyB : y ∈ B := hy.resolve_left hyA
      rw [hHB x hxB, hHB y hyB] at hxy
      exact hBB x hxB y hyB hxy
  have hcpt : CompactSpace ↥(A ∪ B) := isCompact_iff_compactSpace.1 (hAc.union hBc)
  have hemb : Topology.IsEmbedding ((A ∪ B).domRestrict H) :=
    ((continuousOn_iff_continuous_domRestrict.1 hHcont).isClosedEmbedding
      (injOn_iff_injective.1 hHinj)).isEmbedding
  refine ⟨g, ⟨hgiso, (A ∪ B).domRestrict H, hemb, fun x => ?_, fun y => ?_⟩, ?_⟩
  · show H x = f x
    rw [hHA x x.2, hfx x]
  · exact hHB y y.2
  -- uniqueness
  rintro g' ⟨hg', h', hh', hf', hg''⟩
  have hg'u : g' ⟨u, huB⟩ = U := (hg'' ⟨u, huB⟩).symm.trans (hf' ⟨u, huA⟩)
  have hg'v : g' ⟨v, hvB⟩ = f ⟨v, hvA⟩ := (hg'' ⟨v, hvB⟩).symm.trans (hf' ⟨v, hvA⟩)
  obtain ⟨-, hE₂', hE₁₂', hg'x⟩ := isometry_expansion hP hg' ⟨u, huB⟩ ⟨v, hvB⟩ ⟨b, hb⟩ huv hWB
  dsimp only at hg'x
  rw [hg'u, hg'v] at hE₂' hE₁₂' hg'x
  set E₂' := frame₂ (f ⟨v, hvA⟩ - U) (g' ⟨b, hb⟩ - U) with hE₂'def
  have hE₂'eq : E₂' = ⟪E₂', E₂⟫ • E₂ := by
    have e := eq_add_of_finrank_eq_two hP hE₁ hE₂ hE₁₂ E₂'
    rw [real_inner_comm, hE₁₂', zero_smul, zero_add] at e
    exact e
  have hc : |⟪E₂', E₂⟫| = 1 := by
    have := congrArg norm hE₂'eq
    rwa [norm_smul, hE₂, mul_one, hE₂', Real.norm_eq_abs, eq_comm] at this
  rcases abs_eq (zero_le_one' ℝ) |>.1 hc with hc1 | hc1
  · -- `g'` puts `B` on the same side as `A`: the glued map is not injective
    exfalso
    rw [hc1, one_smul] at hE₂'eq
    have hL : 0 < ‖v - u‖ := norm_pos_iff.2 hVu
    have hαv : ⟪v - u, f₁⟫ = ‖v - u‖ := by
      rw [hf₁def, frame₁, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hav : ⟪v - u, fa⟫ = 0 := (hiffA v hvA).1 hvB
    have hbv : ⟪v - u, fb⟫ = 0 := (hiffB v hvB).1 hvA
    have haB : a ∉ B := by
      intro haB
      rw [hlB] at haB
      have := haB.2 u (hAX huA)
      linarith
    have hbA : b ∉ A := by
      intro hbA
      rw [hlA] at hbA
      have := hbA.2 u (hBX huB)
      linarith
    have hpa : 0 < ⟪a - u, fa⟫ :=
      lt_of_le_of_ne (hβA a ha) (fun h => haB ((hiffA a ha).2 h.symm))
    have hpb : 0 < ⟪b - u, fb⟫ :=
      lt_of_le_of_ne (hβB b hb) (fun h => hbA ((hiffB b hb).2 h.symm))
    obtain ⟨ε, τ, hε0, hε1, hτ0, hτ1, hδ1, heq⟩ :=
      exists_small ‖v - u‖ (⟪a - u, fa⟫ / ⟪b - u, fb⟫) ⟪a - u, f₁⟫ ⟪b - u, f₁⟫ hL
    set δ := ε * (⟪a - u, fa⟫ / ⟪b - u, fb⟫) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    set m := u + (1 / 2 : ℝ) • (v - u) with hm
    have hmA : m ∈ A := hAconv.add_smul_sub_mem huA hvA ⟨by norm_num, by norm_num⟩
    set x := m + ε • (a - m) with hx
    have hxA : x ∈ A := hAconv.add_smul_sub_mem hmA ha ⟨hε0.le, hε1⟩
    set q := u + τ • (v - u) with hq
    have hqB : q ∈ B := hBconv.add_smul_sub_mem huB hvB ⟨hτ0, hτ1⟩
    set y := q + δ • (b - q) with hy
    have hyB : y ∈ B := hBconv.add_smul_sub_mem hqB hb ⟨hδ0, hδ1⟩
    have hxu : x - u = (1 / 2 : ℝ) • (v - u) + ε • ((a - u) - (1 / 2 : ℝ) • (v - u)) := by
      simp only [hx, hm]
      module
    have hyu : y - u = τ • (v - u) + δ • ((b - u) - τ • (v - u)) := by
      simp only [hy, hq]
      module
    have hx1 : ⟪x - u, f₁⟫ = ‖v - u‖ / 2 + ε * (⟪a - u, f₁⟫ - ‖v - u‖ / 2) := by
      rw [hxu]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hαv]
      ring
    have hxa : ⟪x - u, fa⟫ = ε * ⟪a - u, fa⟫ := by
      rw [hxu]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hav]
      ring
    have hy1 : ⟪y - u, f₁⟫ = τ * ‖v - u‖ + δ * (⟪b - u, f₁⟫ - τ * ‖v - u‖) := by
      rw [hyu]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hαv]
    have hyb : ⟪y - u, fb⟫ = δ * ⟪b - u, fb⟫ := by
      rw [hyu]
      simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hbv]
      ring
    have hfg : f ⟨x, hxA⟩ = g' ⟨y, hyB⟩ := by
      rw [hfx ⟨x, hxA⟩, hg'x ⟨y, hyB⟩, ← hE₂'eq]
      dsimp only
      rw [hx1, hxa, hy1, hyb, heq, hδ]
      congr 3
      field_simp
    have hxy : x = y := by
      have := hh'.injective ((hf' ⟨x, hxA⟩).trans (hfg.trans (hg'' ⟨y, hyB⟩).symm))
      exact congrArg Subtype.val this
    have hxB : x ∈ B := hxy ▸ hyB
    have := (hiffA x hxA).1 hxB
    rw [hxa] at this
    exact (mul_pos hε0 hpa).ne' this
  · -- `g'` puts `B` on the other side: it is the map `g`
    funext y
    rw [hg'x y, hE₂'eq, hc1]
    simp only [g, F₂]
    module

end TopComb
