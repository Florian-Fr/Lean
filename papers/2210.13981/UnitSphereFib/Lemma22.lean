module

public import UnitSphereFib.Transversal
public import UnitSphereFib.Unlinked
public import TopComb.BorsukUlam
public import Mathlib.Analysis.Normed.Group.BallSphere

@[expose] public section

/-!
# Lemma 2.2 and Theorem 1.2: a unit `n`-sphere fibration of an open set needs `d ≥ 2n + 1`

The bound `d ≥ 2n + 1` of Lemma 2.2 and Theorem 1.2 of arXiv:2210.13981: if a nonempty open set
`E ⊆ ℝ^d` is fibered by unit `n`-spheres, then `d ≥ 2n + 1`.

The argument is the Borsuk–Ulam argument of the paper, with values in a small transversal disk
at a point `p` of a fiber `C` instead of its boundary. Let `c` be the center of `C`, `W` its
subspace, and `S_ε = c + (1 + ε) (W ∩ unit sphere)` a concentric sphere of radius `1 + ε`. For
small `ε` the fibers through the points of `S_ε` have parameters close to those of `C`
(`IsFibration.exists_thickening_subset`), so each meets the affine normal plane of `C` at `p`
near `p` in exactly one point `g(x)`, which depends continuously on `x`
(`UnitSphere.exists_transversal`). The normal plane has dimension `d − n`. If `d ≤ 2n`, the
Borsuk–Ulam theorem (`TopComb.BorsukUlam.exists_antipodal_eq_finrank`), applied to `g − p` with
values in the normal space, gives antipodal `x, x'` on `S_ε` with `g(x) = g(x')`.
Then the fibers through `x` and `x'` meet, so they coincide, and `‖x − x'‖ = 2 + 2ε` exceeds the
diameter `2` of a unit sphere.

* `lemma_2_2`, `theorem_1_2`.
-/

noncomputable section

open Set Metric
open scoped RealInnerProductSpace

namespace UnitSphereFib

variable {d n : ℕ}

/-- **Lemma 2.2 of arXiv:2210.13981**, the bound `d ≥ 2n + 1`: if a nonempty open set
`E ⊆ ℝ^d` admits a unit `n`-sphere fibration, then `d ≥ 2n + 1`. -/
theorem lemma_2_2 {E : Set (Euc d)} {F : Euc d → UnitSphere d n} (hE : IsOpen E)
    (hne : E.Nonempty) (hF : IsFibration E n F) : 2 * n + 1 ≤ d := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp⟩ := hne
  set S := F p
  have hpS : p ∈ S.carrier := hF.mem p hp
  obtain ⟨V, hVo, hSV, r, -, ψ, -, hψc, hψ⟩ := S.exists_transversal hpS
  obtain ⟨δ, hδ, hsub⟩ := hF.exists_thickening_subset hE hp hVo hSV
  obtain ⟨e, he⟩ := S.exists_isParam
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  let x : TopComb.Examples.Sphere n → Euc d := fun z => S.center + (1 + ε) • e z
  have hez : ∀ z : TopComb.Examples.Sphere n, ‖e z‖ = 1 := fun z => by
    rw [e.norm_map]; exact norm_eq_of_mem_sphere z
  have hx : ∀ z, x z ∈ E ∩ (fun x => (F x).centerProj) ⁻¹' V := fun z => by
    apply hsub
    rw [mem_thickening_iff]
    refine ⟨S.center + e z, ⟨by rw [add_sub_cancel_left]; exact he.mem_plane z,
      by rw [add_sub_cancel_left]; exact hez z⟩, ?_⟩
    rw [dist_eq_norm]
    have : x z - (S.center + e z) = ε • e z := by
      simp only [x, add_smul, one_smul]; abel
    rw [this, norm_smul, hez, Real.norm_of_nonneg hε0.le]
    linarith
  have hxc : Continuous x :=
    by fun_prop
  let g : TopComb.Examples.Sphere n → Euc d := fun z => ψ (F (x z)).centerProj
  have hg : Continuous g :=
    hψc.comp_continuous (hF.continuousOn_centerProj.comp_continuous hxc fun z => (hx z).1)
      fun z => (hx z).2
  have hgK : ∀ z, g z - p ∈ S.normalSpace p := fun z => (hψ (F (x z)) (hx z).2).1.2.1
  have hK : Module.finrank ℝ (S.normalSpace p) ≤ n := by
    have hu0 : p - S.center ≠ 0 := by
      intro h0
      have := hpS.2
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have := finrank_orthogonal_sup_span S.finrank_plane hpS.1 hu0
    unfold UnitSphere.normalSpace
    omega
  obtain ⟨z, hz'⟩ := TopComb.BorsukUlam.exists_antipodal_eq_finrank hK
    (f := fun z => (⟨g z - p, hgK z⟩ : S.normalSpace p)) ((hg.sub continuous_const).subtype_mk _)
  have hz : g z = g (-z) := sub_left_injective (congrArg Subtype.val hz')
  have h1 : g z ∈ (F (x z)).carrier := (hψ _ (hx z).2).1.1
  have h2 : g z ∈ (F (x (-z))).carrier := hz ▸ (hψ _ (hx (-z)).2).1.1
  have hFF : F (x z) = F (x (-z)) := hF.eq_of_mem_of_mem (hx z).1 (hx (-z)).1 h1 h2
  have hd := (F (x z)).dist_le_two (hF.mem _ (hx z).1) (hFF ▸ hF.mem _ (hx (-z)).1)
  have hdist : dist (x z) (x (-z)) = 2 * (1 + ε) := by
    rw [dist_eq_norm]
    have : x z - x (-z) = (2 * (1 + ε)) • e z := by
      simp only [x, coe_neg_sphere, map_neg, smul_neg, mul_smul, two_smul]; abel
    rw [this, norm_smul, hez, Real.norm_of_nonneg (by positivity)]
    ring
  linarith

/-- **Theorem 1.2 of arXiv:2210.13981**, the bound `d ≥ 2n + 1`: if a nonempty open set `E ⊆ ℝ^d`
admits a unit `n`-sphere fibration, then `d ≥ 2n + 1`. -/
theorem theorem_1_2 {E : Set (Euc d)} {F : Euc d → UnitSphere d n} (hE : IsOpen E)
    (hne : E.Nonempty) (hF : IsFibration E n F) : 2 * n + 1 ≤ d :=
  lemma_2_2 hE hne hF

end UnitSphereFib
