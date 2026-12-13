module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# The Kuratowski embedding into `ℓ^∞(M)` and Gromov's filling radius

For a compact metric space `M`, the Kuratowski embedding `ι : M → ℓ^∞(M)`, `m ↦ d(m, ·)`, is an
isometry (`isometry_kuratowskiLinfty`). For `r > 0` let `U_r ⊆ ℓ^∞(M)` be the union of the open
balls of radius `r` around `ι(M)` (`fillingNbhd`). Following Gromov (*Filling Riemannian
manifolds*, 1983), as quoted in Section 6 of arXiv:2309.16648 (H. Adams, F. Frick, S. Majhi,
N. McBride), the filling radius in degree `n` is the infimum of the `r > 0` for which
`ι_* : Hₙ(M; ℤ/2) → Hₙ(U_r; ℤ/2)` is not injective (`fillingRadius`), with values in `[0, ∞]`.
For a closed `n`-manifold, `n` is its dimension.

A finite set of diameter `< 2r` has a common point of the balls of radius `r` around its image
in `ℓ^∞(M)` (`exists_dist_kuratowskiLinfty_lt`): the Vietoris–Rips complex `VR(M; 2r)` is
contained in the Čech complex of `ι(M)` in `ℓ^∞(M)` at scale `r`.

## Main results

* `TopComb.kuratowskiLinfty`, `TopComb.isometry_kuratowskiLinfty`: the Kuratowski embedding.
* `TopComb.fillingNbhd`, `TopComb.fillingNbhdMap`, `TopComb.fillingRadius`: Gromov's filling
  radius with `ℤ/2` coefficients.
* `TopComb.injective_of_lt_fillingRadius`: below the filling radius, `ι_*` is injective.
* `TopComb.exists_dist_kuratowskiLinfty_lt`: the Vietoris–Rips/Čech comparison in `ℓ^∞(M)`.
-/

@[expose] public section

open Metric Set ENNReal CategoryTheory AlgebraicTopology

namespace TopComb

variable (M : Type) [MetricSpace M] [CompactSpace M]

lemma memℓp_infty_dist (m : M) : Memℓp (fun x : M ↦ dist m x) ∞ :=
  memℓp_infty ⟨diam (univ : Set M), by
    rintro _ ⟨x, rfl⟩
    change ‖dist m x‖ ≤ _
    rw [Real.norm_of_nonneg dist_nonneg]
    exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ m) (mem_univ x)⟩

/-- The Kuratowski embedding `ι : M → ℓ^∞(M)`, `m ↦ d(m, ·)`, of a compact metric space. -/
noncomputable def kuratowskiLinfty (m : M) : lp (fun _ : M ↦ ℝ) ∞ :=
  ⟨fun x ↦ dist m x, memℓp_infty_dist M m⟩

variable {M}

@[simp]
lemma kuratowskiLinfty_apply (m x : M) : kuratowskiLinfty M m x = dist m x := rfl

/-- The Kuratowski embedding is an isometry. -/
theorem isometry_kuratowskiLinfty : Isometry (kuratowskiLinfty M) := by
  refine Isometry.of_dist_eq fun a b ↦ le_antisymm ?_ ?_
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun x ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, kuratowskiLinfty_apply, kuratowskiLinfty_apply,
      Real.norm_eq_abs]
    exact abs_dist_sub_le a b x
  · rw [dist_eq_norm]
    have h := lp.norm_apply_le_norm ENNReal.top_ne_zero
      (kuratowskiLinfty M a - kuratowskiLinfty M b) b
    rwa [lp.coeFn_sub, Pi.sub_apply, kuratowskiLinfty_apply, kuratowskiLinfty_apply, dist_self,
      sub_zero, Real.norm_of_nonneg dist_nonneg] at h

lemma continuous_kuratowskiLinfty : Continuous (kuratowskiLinfty M) :=
  isometry_kuratowskiLinfty.continuous

variable (M)

/-- `U_r`: the union of the open balls of radius `r` in `ℓ^∞(M)` around the image of the
Kuratowski embedding. -/
noncomputable def fillingNbhd (r : ℝ) : Set (lp (fun _ : M ↦ ℝ) ∞) :=
  ⋃ m : M, ball (kuratowskiLinfty M m) r

lemma isOpen_fillingNbhd (r : ℝ) : IsOpen (fillingNbhd M r) :=
  isOpen_iUnion fun _ ↦ isOpen_ball

/-- The Kuratowski embedding `M → U_r`, for `r > 0`. -/
noncomputable def fillingNbhdMap {r : ℝ} (hr : 0 < r) : C(M, fillingNbhd M r) where
  toFun m := ⟨kuratowskiLinfty M m, mem_iUnion.mpr ⟨m, mem_ball_self hr⟩⟩
  continuous_toFun := continuous_kuratowskiLinfty.subtype_mk _

/-- **Gromov's filling radius** of a compact metric space `M` in degree `n`, with coefficients
`ℤ/2`: the infimum of the `r > 0` such that the Kuratowski embedding `M → U_r` induces a
non-injective map `Hₙ(M; ℤ/2) → Hₙ(U_r; ℤ/2)`, with values in `[0, ∞]` (`∞` if there is no such
`r`). -/
noncomputable def fillingRadius (n : ℕ) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (hr : 0 < r)
    (_ : ¬ Function.Injective
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom (fillingNbhdMap M hr))).hom),
    ENNReal.ofReal r

variable {M}

/-- Below the filling radius, the Kuratowski embedding `M → U_r` is injective on `Hₙ(·; ℤ/2)`. -/
theorem injective_of_lt_fillingRadius {n : ℕ} {r : ℝ} (hr : 0 < r)
    (h : ENNReal.ofReal r < fillingRadius M n) :
    Function.Injective
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).map (TopCat.ofHom (fillingNbhdMap M hr))).hom := by
  by_contra hni
  exact (not_le.mpr h) (iInf₂_le_of_le r hr (iInf_le_of_le hni le_rfl))

/-- **Vietoris–Rips versus Čech in `ℓ^∞(M)`.** If a finite nonempty set `σ ⊆ M` has all distances
`< R`, the open balls of radius `R/2` around the points `ι(m)`, `m ∈ σ`, have a common point:
`m ↦ max_{m' ∈ σ} d(m', ·) - D/2` with `D` the diameter of `σ`. -/
theorem exists_dist_kuratowskiLinfty_lt (σ : Finset M) (hσ : σ.Nonempty) {R : ℝ}
    (h : ∀ x ∈ σ, ∀ y ∈ σ, dist x y < R) :
    ∃ f : lp (fun _ : M ↦ ℝ) ∞, ∀ m ∈ σ, dist f (kuratowskiLinfty M m) < R / 2 := by
  set D := (σ ×ˢ σ).sup' (hσ.product hσ) (fun p ↦ dist p.1 p.2)
  have hDR : D < R := (Finset.sup'_lt_iff _).mpr fun p hp ↦
    h p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
  have hdD : ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D := fun x hx y hy ↦
    Finset.le_sup' (fun p : M × M ↦ dist p.1 p.2) (b := (x, y)) (Finset.mem_product.mpr ⟨hx, hy⟩)
  obtain ⟨m₀, hm₀⟩ := hσ
  have hD0 : 0 ≤ D := (dist_self m₀).symm.le.trans (hdD m₀ hm₀ m₀ hm₀)
  set S : M → ℝ := fun x ↦ σ.sup' ⟨m₀, hm₀⟩ (fun m ↦ dist m x)
  have hle : ∀ m ∈ σ, ∀ x, dist m x ≤ S x := fun m hm x ↦
    Finset.le_sup' (fun m ↦ dist m x) hm
  have hge : ∀ m ∈ σ, ∀ x, S x ≤ dist m x + D := fun m hm x ↦
    Finset.sup'_le _ _ fun m' hm' ↦ by
      linarith [dist_triangle m' m x, hdD m' hm' m hm]
  have hmem : Memℓp (fun x ↦ S x - D / 2) ∞ := by
    refine memℓp_infty ⟨diam (univ : Set M) + D + D / 2, ?_⟩
    rintro _ ⟨x, rfl⟩
    have h1 := hle m₀ hm₀ x
    have h2 := hge m₀ hm₀ x
    have h3 : dist m₀ x ≤ diam (univ : Set M) :=
      dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ m₀) (mem_univ x)
    change ‖S x - D / 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [dist_nonneg (x := m₀) (y := x)]
  refine ⟨⟨_, hmem⟩, fun m hm ↦ ?_⟩
  refine lt_of_le_of_lt ?_ (by linarith : D / 2 < R / 2)
  rw [dist_eq_norm]
  refine lp.norm_le_of_forall_le (by positivity) fun x ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, kuratowskiLinfty_apply, Real.norm_eq_abs, abs_le]
  change -(D / 2) ≤ S x - D / 2 - dist m x ∧ S x - D / 2 - dist m x ≤ D / 2
  constructor <;> linarith [hle m hm x, hge m hm x]

end TopComb
