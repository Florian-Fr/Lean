module

public import TopComb.MW.GenPos.PushOneLocal
public import TopComb.MW.GenPos.PushOneData

@[expose] public section

/-!
# The geometry of the sectors (for `PushOffStmt 1`)

The sector of a vertex `w` of `K` is the cone from `w` over the halved link polygon
`h (γ (t 0)), …, h (γ (t (R + 1)))`, `h v = lineMap w v (1/2)`, where `γ` is an injective PL path
in the link of `w`, affine with image in a link face on each `[t r, t (r + 1)]`.

* `TopComb.MW.PushOne.Sector.mem`: a point of the sector triangle `r` is `lineMap w (γ τ) β` with
  `τ ∈ [t r, t (r + 1)]` and `β ≤ 1/2`.
* `TopComb.MW.PushOne.Sector.lam_eq`: its barycentric coordinate at `w` is `1 - β`.
* `TopComb.MW.PushOne.Sector.cone_inj`: these cone coordinates are unique (the cone from a vertex over
  its link is injective, `TopComb.isConeInjective_faceLink`).
* `TopComb.MW.PushOne.Sector.inter`: two triangles of one sector meet in the apex or along their
  common edge (fact `P1`).
-/

noncomputable section

open Set Metric Module Geometry TopComb

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lineMap_lineMap_half (w v : E) (β : ℝ) :
    AffineMap.lineMap w (AffineMap.lineMap w v (1 / 2 : ℝ)) β = AffineMap.lineMap w v (β / 2) := by
  simp only [AffineMap.lineMap_apply_module]; module

/-- A point of a triangle is on a segment from the first vertex to the opposite side. -/
theorem mem_triangle_cone {a b c x : E} (hx : x ∈ convexHull ℝ ({a, b, c} : Set E)) :
    ∃ y ∈ segment ℝ b c, ∃ α ∈ Icc (0 : ℝ) 1, x = AffineMap.lineMap a y α := by
  rw [convexHull_insert (by simp), convexHull_pair] at hx
  obtain ⟨a', ha', y, hy, hxs⟩ := mem_convexJoin.1 hx
  rw [mem_singleton_iff] at ha'
  subst ha'
  rw [segment_eq_image_lineMap] at hxs
  obtain ⟨α, hα, rfl⟩ := hxs
  exact ⟨y, hy, α, hα, rfl⟩

/-- Three-point convex coordinates. -/
theorem exists_coeffs3 {a b c x : E} (hx : x ∈ convexHull ℝ ({a, b, c} : Set E)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ x = α • a + β • b + γ • c := by
  obtain ⟨y, hy, s, hs, rfl⟩ := mem_triangle_cone hx
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨r, hr, rfl⟩ := hy
  refine ⟨1 - s, s * (1 - r), s * r, by linarith [hs.2], mul_nonneg hs.1 (by linarith [hr.2]),
    mul_nonneg hs.1 hr.1, by ring, ?_⟩
  simp only [AffineMap.lineMap_apply_module]; module

/-- An affine function on a three-point convex combination. -/
theorem affine_coeffs3 (g : E →ᴬ[ℝ] ℝ) {a b c : E} {α β γ : ℝ} (h : α + β + γ = 1) :
    g (α • a + β • b + γ • c) = α * g a + β * g b + γ * g c := by
  have key : α • a + β • b + γ • c = (β • (b -ᵥ a) + γ • (c -ᵥ a)) +ᵥ a := by
    have hα : α = 1 - β - γ := by linarith
    subst hα
    simp only [vsub_eq_sub, vadd_eq_add]; module
  rw [key]
  change g.toAffineMap _ = _
  rw [AffineMap.map_vadd, map_add, map_smul, map_smul, AffineMap.linear_apply_vsub,
    AffineMap.linear_apply_vsub]
  simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul, ContinuousAffineMap.coe_toAffineMap]
  have hα : α = 1 - β - γ := by linarith
  subst hα
  ring

namespace Sector

variable [DecidableEq E] {K : SimplicialComplex ℝ E} {w : E} {γ : ℝ → E} {t : ℕ → ℝ} {R : ℕ}

/-- The hypotheses on a sector polygon. -/
structure Hyp (K : SimplicialComplex ℝ E) (w : E) (γ : ℝ → E) (t : ℕ → ℝ) (R : ℕ) : Prop where
  mono : StrictMonoOn t (Iic (R + 1))
  t0 : t 0 = 0
  t1 : t (R + 1) = 1
  inj : InjOn γ (Icc 0 1)
  aff : ∀ r ≤ R, ∃ A : ℝ →ᴬ[ℝ] E, EqOn γ A (Icc (t r) (t (r + 1)))
  face : ∀ r ≤ R, ∃ τ ∈ (faceLink K {w}).faces, γ '' Icc (t r) (t (r + 1)) ⊆ convexHull ℝ τ

variable (hS : Hyp K w γ t R)
include hS

theorem Hyp.t_mono {r r' : ℕ} (h : r < r') (h' : r' ≤ R + 1) : t r < t r' :=
  hS.mono (show r ∈ Iic (R + 1) by simp; omega) (show r' ∈ Iic (R + 1) by simp; omega) h

theorem Hyp.t_mem {r : ℕ} (h : r ≤ R + 1) : t r ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [hS.t0]
    · rw [← hS.t0]; exact (hS.t_mono hr h).le
  · rcases eq_or_lt_of_le h with rfl | hr
    · rw [hS.t1]
    · rw [← hS.t1]; exact (hS.t_mono hr le_rfl).le

theorem Hyp.piece_sub {r : ℕ} (h : r ≤ R) : Icc (t r) (t (r + 1)) ⊆ Icc (0 : ℝ) 1 := fun τ hτ =>
  ⟨(hS.t_mem (by omega)).1.trans hτ.1, hτ.2.trans (hS.t_mem (by omega)).2⟩

/-- Every parameter lies in a piece. -/
theorem Hyp.exists_piece {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ∃ r ≤ R, τ ∈ Icc (t r) (t (r + 1)) := by
  classical
  have hex : ∃ r, r ≤ R ∧ τ ≤ t (r + 1) := ⟨R, le_rfl, by rw [hS.t1]; exact hτ.2⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, (Nat.find_spec hex).2⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, hS.t0]; exact hτ.1
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    simp only [not_and, not_le] at this
    have h1 := (this (by have := (Nat.find_spec hex).1; omega)).le
    rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h1

theorem Hyp.mem_link {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : γ τ ∈ (faceLink K {w}).space := by
  obtain ⟨r, hr, hτr⟩ := hS.exists_piece hτ
  obtain ⟨σ, hσ, hσγ⟩ := hS.face r hr
  exact SimplicialComplex.mem_space_iff.2 ⟨σ, hσ, hσγ ⟨τ, hτr, rfl⟩⟩

/-- **Points of a sector triangle.** -/
theorem Hyp.mem {r : ℕ} (hr : r ≤ R) {x : E}
    (hx : x ∈ convexHull ℝ ({w, AffineMap.lineMap w (γ (t r)) (1 / 2 : ℝ),
      AffineMap.lineMap w (γ (t (r + 1))) (1 / 2 : ℝ)} : Set E)) :
    ∃ τ ∈ Icc (t r) (t (r + 1)), ∃ β ∈ Icc (0 : ℝ) (1 / 2), x = AffineMap.lineMap w (γ τ) β := by
  obtain ⟨y, hy, α, hα, rfl⟩ := mem_triangle_cone hx
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  obtain ⟨A, hA⟩ := hS.aff r hr
  have hlt := hS.t_mono (show r < r + 1 by omega) (by omega)
  set τ := AffineMap.lineMap (t r) (t (r + 1)) s
  have hτ : τ ∈ Icc (t r) (t (r + 1)) := by
    simp only [τ, AffineMap.lineMap_apply_module, smul_eq_mul]
    constructor <;> nlinarith [hs.1, hs.2]
  have hγτ : γ τ = AffineMap.lineMap (γ (t r)) (γ (t (r + 1))) s := by
    rw [hA hτ, hA ⟨le_rfl, hlt.le⟩, hA ⟨hlt.le, le_rfl⟩, ContinuousAffineMap.apply_lineMap]
  refine ⟨τ, hτ, α / 2, ⟨by linarith [hα.1], by linarith [hα.2]⟩, ?_⟩
  rw [hγτ]
  simp only [AffineMap.lineMap_apply_module]; module

/-- **The coordinate at the apex.** -/
theorem Hyp.lam_eq [Fintype K.vertices] [DecidableEq K.vertices] {τ β : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    HalfStar.lam K (AffineMap.lineMap w (γ τ) β) w = 1 - β := by
  obtain ⟨r, hr, hτr⟩ := hS.exists_piece hτ
  obtain ⟨σ, ⟨-, hdisj, hσw⟩, hσγ⟩ := hS.face r hr
  rw [Finset.union_singleton] at hσw
  exact HalfStar.lam_lineMap hσw (Finset.disjoint_singleton_right.1 hdisj) (hσγ ⟨τ, hτr, rfl⟩) hβ

/-- **Cone coordinates are unique.** -/
theorem Hyp.cone_inj {τ τ' β β' : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hτ' : τ' ∈ Icc (0 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) (hβ' : β' ∈ Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap w (γ τ) β = AffineMap.lineMap w (γ τ') β') :
    (β = 0 ∧ β' = 0) ∨ (β = β' ∧ τ = τ') := by
  have hc := isConeInjective_faceLink (K := K) (v := w) _ (hS.mem_link hτ) _ (hS.mem_link hτ')
    β hβ β' hβ' (by simpa [AffineMap.lineMap_apply_module, add_comm] using h)
  rcases hc with h0 | ⟨h1, h2⟩
  · exact Or.inl h0
  · exact Or.inr ⟨h1, hS.inj hτ hτ' h2⟩

/-- **Two triangles of a sector** meet in the apex or along their common edge (`P1`). -/
theorem Hyp.inter {r r' : ℕ} (hrr : r < r') (hr' : r' ≤ R) {x : E}
    (hx : x ∈ convexHull ℝ ({w, AffineMap.lineMap w (γ (t r)) (1 / 2 : ℝ),
      AffineMap.lineMap w (γ (t (r + 1))) (1 / 2 : ℝ)} : Set E))
    (hx' : x ∈ convexHull ℝ ({w, AffineMap.lineMap w (γ (t r')) (1 / 2 : ℝ),
      AffineMap.lineMap w (γ (t (r' + 1))) (1 / 2 : ℝ)} : Set E)) :
    x = w ∨ (r' = r + 1 ∧ x ∈ segment ℝ w (AffineMap.lineMap w (γ (t (r + 1))) (1 / 2 : ℝ))) := by
  obtain ⟨τ, hτ, β, hβ, rfl⟩ := hS.mem (by omega) hx
  obtain ⟨τ', hτ', β', hβ', h⟩ := hS.mem hr' hx'
  have hI := hS.piece_sub (show r ≤ R by omega)
  have hI' := hS.piece_sub hr'
  rcases hS.cone_inj (hI hτ) (hI' hτ') ⟨hβ.1, by linarith [hβ.2]⟩ ⟨hβ'.1, by linarith [hβ'.2]⟩ h
    with ⟨h0, -⟩ | ⟨h1, h2⟩
  · left; rw [h0]; simp
  · right
    have hle : t (r + 1) ≤ t r' := by
      rcases eq_or_lt_of_le (show r + 1 ≤ r' by omega) with h3 | h3
      · rw [h3]
      · exact (hS.t_mono h3 (by omega)).le
    have hτeq : τ = t (r + 1) := le_antisymm hτ.2 (h2 ▸ hle.trans hτ'.1)
    have hr1 : r' = r + 1 := by
      by_contra hne
      have h4 := hS.t_mono (show r + 1 < r' by omega) (by omega)
      linarith [hτ'.1, h2 ▸ hτeq]
    refine ⟨hr1, ?_⟩
    rw [hτeq, segment_eq_image_lineMap]
    refine ⟨2 * β, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, ?_⟩
    rw [lineMap_lineMap_half]; ring_nf

end Sector

end PushOne

end TopComb.MW
