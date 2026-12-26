module

public import TopComb.MiddleDimension.LocalValue

@[expose] public section

/-!
# The square of the class of an embedded sphere

Let `X` be a manifold of dimension `2m` with a middle class `w` (`IsMiddlePair`), let `Sᵐ → X × ℝ`
be an embedded sphere with a tube, and let `x ∈ Hₘ(X; ℤ)` be its class. In the homology of the
complement `U` of the core the class `σ` of the parallel sphere is `(iₜ)_* x + c μ`, where `iₜ` is
the map `x ↦ (x, t)` and `μ` is the class of the linking sphere. The difference of the products over
two slices gives `ε β(x, x) = 2 c` with an odd number `ε`. So `β(x, x)` is even, and `c = 0` if
`β(x, x) = 0`.

* `TopComb.MiddleDimension.exists_linkCoefficient`: the coefficient of `μ`;
* `TopComb.MiddleDimension.even_form_and_parallelClass_eq`: the square of `x`.
-/

noncomputable section

open CategoryTheory Limits TauCeti Set Topology TopologicalSpace Metric Module
open TopComb.SimplexCochains TopComb.FramedManifolds TopComb.InvolutionSignature
open TopComb.FramedSurgery

namespace TopComb.MiddleDimension

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [T2Space X]
  [ChartedSpace E (X × ℝ)] {n : ℕ}
  {φ : UnitSphere (n + 2) × EuclideanSpace ℝ (Fin (n + 2 + 1)) → X × ℝ}
  (h : IsSphereTube (E := E) φ) {A : Set X}

/-- The class of the sphere in `Hₘ(X; ℤ)`, the image of the class of the parallel sphere under the
projection. -/
def sphereClass : AbsHomology X (n + 2) := homMap (proj h) (n + 2) (parallelClass h)

/-- The class of the linking sphere has infinite order. -/
theorem eq_zero_of_zsmul_linkClass (hX : Subsingleton (AbsHomology X (n + 2 + 1))) {c : ℤ}
    (hc : c • linkClass h = 0) : c = 0 := by
  have h1 : c • secondSphere n = 0 := by
    refine eq_zero_of_homMap_link h (subsingleton_homology_prod_real hX) _ ?_ ?_
    · rw [map_zsmul]
      exact hc
    · rw [map_zsmul, homMap_fst_secondSphere, zsmul_zero]
  have h2 := congrArg (homMap ContinuousMap.snd (n + 2)) h1
  rw [map_zsmul, homMap_snd_secondSphere, map_zero] at h2
  exact zsmul_sphereGen_eq_zero h2

/-- **The homology of the complement of the core** in the middle degree: if the class of the core is
not a torsion class, every class `u` is the sum of the class of a slice and a multiple of the class
of the linking sphere. -/
theorem exists_sub_slice_eq [Module.IsTorsionFree ℤ (AbsHomology X (n + 2))]
    (hx : sphereClass h ≠ 0) {t : ℝ} (ht : ∀ p, (φ p).2 ≠ t) (u : AbsHomology h.compl (n + 2)) :
    ∃ c : ℤ, u - homMap (slice h t ht) (n + 2) (homMap (proj h) (n + 2) u) = c • linkClass h := by
  have h1 : (h.val.comp ((slice h t ht).comp (proj h))).Homotopic h.val :=
    ⟨{ toFun := fun p ↦ (p.2.1.1, (1 - (p.1 : ℝ)) * t + p.1 * p.2.1.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun x ↦ Prod.ext rfl (by simp; rfl)
       map_one_left := fun x ↦ Prod.ext rfl (by simp; rfl) }⟩
  obtain ⟨y, hy⟩ := exists_homMap_link h
    (u - homMap (slice h t ht) (n + 2) (homMap (proj h) (n + 2) u)) (by
      rw [map_sub, ← homMap_comp, ← homMap_comp, homMap_eq_of_homotopic h1, sub_self])
  obtain ⟨a, c, rfl⟩ := exists_eq_add y
  rw [map_add, map_zsmul, map_zsmul] at hy
  change a • parallelClass h + c • linkClass h = _ at hy
  have h2 := congrArg (homMap (proj h) (n + 2)) hy
  rw [map_add, map_zsmul, map_zsmul, homMap_proj_linkClass, zsmul_zero, add_zero, map_sub,
    ← homMap_comp, proj_slice, homMap_id, sub_self] at h2
  obtain rfl : a = 0 := (smul_eq_zero.1
    ((int_smul_eq_zsmul inferInstance a (sphereClass h)).trans h2)).resolve_right hx
  exact ⟨c, by rw [← hy, zero_zsmul, zero_add]⟩

/-- The coefficient of the class of the linking sphere. -/
theorem exists_linkCoefficient [Module.IsTorsionFree ℤ (AbsHomology X (n + 2))]
    (hX : Subsingleton (AbsHomology X (n + 2 + 1)))
    (hx : sphereClass h ≠ 0) {t : ℝ} (ht : ∀ p, (φ p).2 ≠ t) :
    ∃ l : AbsHomology h.compl (n + 2) →+ ℤ, l (linkClass h) = 1 ∧
      (∀ v, l (homMap (slice h t ht) (n + 2) v) = 0) ∧
      ∀ u, u - homMap (slice h t ht) (n + 2) (homMap (proj h) (n + 2) u) = l u • linkClass h := by
  choose l hl using exists_sub_slice_eq h hx ht
  have key {a b : ℤ} (hab : a • linkClass h = b • linkClass h) : a = b :=
    sub_eq_zero.1 (eq_zero_of_zsmul_linkClass h hX (by rw [sub_zsmul, hab, add_neg_cancel]))
  refine ⟨AddMonoidHom.mk' l fun u v ↦ key ?_, key ((hl _).symm.trans ?_),
    fun v ↦ key ((hl _).symm.trans ?_), hl⟩
  · rw [add_zsmul, ← hl, ← hl, ← hl, map_add, map_add]
    abel
  · rw [homMap_proj_linkClass, map_zero, sub_zero, one_zsmul]
  · have h4 : homMap (proj h) (n + 2) (homMap (slice h t ht) (n + 2) v) = v := by
      rw [← homMap_comp, proj_slice, homMap_id]
    rw [h4, sub_self, zero_zsmul]

/-- **The square of the class of an embedded sphere.** Let `(X, A, w)` be a pair with duality of
dimension `2m`, `m = n + 2`, and let the tube of the sphere in `X × ℝ` be disjoint from `A × ℝ` and
from two slices `X × s` and `X × t` such that `w` has different values mod 2 on the slices. If the
class `x` of the sphere is not zero, `β(x, x)` is even, and `β(x, x) = 0` implies that the parallel
sphere is homologous to the class of `x` in the slice `X × t` in the complement of the core. -/
theorem even_form_and_parallelClass_eq {w : PairHomology X A (n + 1 + 1 + (n + 1) + 1)}
    (hw : IsMiddlePair w) (hA : ∀ p, (φ p).1 ∉ A) {s t : ℝ} (hs : ∀ p, (φ p).2 ≠ s)
    (ht : ∀ p, (φ p).2 ≠ t) (hX : Subsingleton (AbsHomology X (n + 2 + (n + 2))))
    (hx : sphereClass h ≠ 0)
    (he : ∃ e : PairH (ZMod 2) h.compl (over h A) (n + 2 + (n + 1) + 1),
        pairEval w (pairPull (slice h s hs) (mapsTo_slice h hs) (n + 2 + (n + 1) + 1) e) ≠
          pairEval w (pairPull (slice h t ht) (mapsTo_slice h ht) (n + 2 + (n + 1) + 1) e)) :
    Even (hw.form (sphereClass h) (sphereClass h)) ∧
      (hw.form (sphereClass h) (sphereClass h) = 0 →
        parallelClass h = homMap (slice h t ht) (n + 2) (sphereClass h)) := by
  have hn : Even n := by simpa [Nat.even_add_one] using hw.even
  have := hw.isTorsionFree
  have h3 := hw.three_le
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_linkCoefficient h hw.subsingleton_succ hx ht
  obtain ⟨ε, h1, h2⟩ := exists_slice_sub h hn hA hs ht hX w
  have hε := h2 he
  obtain ⟨b, hb⟩ := exists_absEval_eq l
  have hsub : Subsingleton (AbsH ℤ (over h A) (n + 2)) :=
    subsingleton_absH (subsingleton_over h hA (hw.sub (n + 1) (by omega) (by omega)))
      (subsingleton_over h hA (hw.sub (n + 2) (by omega) (by omega)))
  obtain ⟨β, rfl⟩ := (absPull_val_eq_zero_iff (over h A) _ b).1 (Subsingleton.elim _ _)
  have hβ : pairPull (slice h t ht) (mapsTo_slice h ht) (n + 2) β = 0 := by
    have := projective_of_subsingleton (hw.total (n + 1) (by omega) le_rfl)
    refine (injective_iff_map_eq_zero _).1 (hw.bijective_toAbs ℤ).1 _ (eq_zero_of_absEval
      fun v ↦ ?_)
    rw [toAbs_pairPull, ← absEval_homMap, hb]
    exact hl₂ v
  obtain ⟨γ, hγ⟩ := bijective_castClass_int.2 (pairPull (slice h s hs) (mapsTo_slice h hs) _ β)
  obtain ⟨v, rfl⟩ := hw.dual.surjective γ
  replace hγ : hw.dualClass ℤ v = pairPull (slice h s hs) (mapsTo_slice h hs) (n + 2) β := hγ
  have key (c : AbsH ℤ h.compl (n + 2)) : absEval v (absPull (slice h s hs) (n + 2) c) =
      ε * (l (parallelClass h) * absEval (linkClass h) c + absEval (parallelClass h) c) := by
    have h4 := h1 β c
    have h5 (d : AbsH ℤ X (n + 2)) : cupEval w (0 : PairH ℤ X A (n + 2)) d = 0 := by
      rw [cupEval, map_zero, LinearMap.zero_apply, map_zero]
    rw [hβ, h5, sub_zero, hb, hb, hl₁, one_mul, ← hγ] at h4
    exact (hw.absEval_eq_pairEval v _).trans h4
  have h6 (y) : hw.form y v = ε * hw.form y (sphereClass h) := by
    let d : AbsH ℤ X (n + 2) := toAbs A (n + 2) (hw.dualClass ℤ y)
    have h4 := key (absPull (proj h) (n + 2) d)
    have h5 : homMap (proj h) (n + 2) (homMap (slice h s hs) (n + 2) v) = v := by
      rw [← homMap_comp, proj_slice, homMap_id]
    have h7 : absEval (linkClass h) (absPull (proj h) (n + 2) d) = 0 := by
      rw [← absEval_homMap, homMap_proj_linkClass]
      exact map_zero (absEvalHom d)
    have h8 : absEval v (absPull (slice h s hs) (n + 2) (absPull (proj h) (n + 2) d)) =
        absEval v d := by
      refine (absEval_homMap (slice h s hs) v _).symm.trans ?_
      refine (absEval_homMap (proj h) _ d).symm.trans ?_
      rw [h5]
    rw [h7, mul_zero, zero_add, ← absEval_homMap (proj h)] at h4
    exact h8.symm.trans h4
  have h8 : ε * hw.form (sphereClass h) (sphereClass h) = 2 * l (parallelClass h) := by
    have h4 := key (toAbs _ _ β)
    rw [← toAbs_pairPull (slice h s hs) (mapsTo_slice h hs), ← hγ, hb, hb, hl₁] at h4
    have h5 : hw.form v v = ε * (ε * hw.form (sphereClass h) (sphereClass h)) := by
      rw [h6, hw.form_symm, h6]
    have hε₀ : ε ≠ 0 := by
      rintro rfl
      exact absurd hε (by decide)
    refine mul_left_cancel₀ hε₀ (h5.symm.trans (h4.trans ?_))
    ring
  refine ⟨?_, fun h0 ↦ ?_⟩
  · have h9 : Even (ε * hw.form (sphereClass h) (sphereClass h)) := h8 ▸ even_two_mul _
    exact (Int.even_mul.1 h9).resolve_left (Int.not_even_iff_odd.2 hε)
  · have h9 : l (parallelClass h) = 0 := by
      rw [h0] at h8
      omega
    have h10 := hl₃ (parallelClass h)
    rw [h9, zero_zsmul] at h10
    exact sub_eq_zero.1 h10

end TopComb.MiddleDimension
