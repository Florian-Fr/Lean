module

public import TopComb.Cohomology.Flags.RealCut
public import TopComb.Cohomology.ModTwo.CohomologyRing
public import TopComb.Covering.FreeModels
public import TopComb.Index.HomologyTests
public import TopComb.Index.QuotientJoinFree

/-!
# The Stiefel–Whitney height of a join

For free `ℤ/2`-spaces `X` and `Y` the join `X ∗ Y` (`QuotientJoin X Y`) has the diagonal action,
which is free (`QuotientJoin.isCancelSMul`).

* `QuotientJoin.t2Space`: the join of two Hausdorff spaces is a Hausdorff space;
* `Z2.heightLE_quotientJoin`: `ht X ≤ a` and `ht Y ≤ b` give `ht (X ∗ Y) ≤ a + b + 1`;
* `Z2.HeightGE.quotientJoin_succ`: if some equivariant map `X → X'` is homotopic to a constant map,
  then `ht (X ∗ Y) ≥ n` gives `ht (X' ∗ Y) ≥ n + 1`;
* `Z2.heightGE_sphere_quotientJoin_iff`, `Z2.ht_sphere_quotientJoin`:
  `ht (S^m ∗ Y) = m + 1 + ht Y`, and `Z2.ht_quotientJoin_of_equivariantMap` for every model of the
  sphere.

The upper bound is the usual argument with a cover of the join by two invariant open sets, on which
one of the powers of the characteristic class vanishes. For the lower bound the inclusions
`Y ⊆ S⁰ ∗ Y ⊆ S¹ ∗ Y ⊆ ⋯` are homotopic to constant maps, and the height increases along an
equivariant map that is homotopic to an invariant map
(`Z2.HeightGE.succ_of_homotopic_invariant`).

## References

* P. E. Conner, E. E. Floyd, *Fixed point free involutions and equivariant maps*, Bull. Amer. Math.
  Soc. 66 (1960), 416–441.
* E. Fadell, *The relationship between Ljusternik–Schnirelman category and the concept of genus*,
  Pacific J. Math. 89 (1980), 33–42.
* S. Lim, F. Mémoli, Q. Wang, *The First Plateau for the Vietoris–Rips Coindex of Spheres*,
  arXiv:2612.10355, Proposition 5.1.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

/-! ### Separation -/

namespace QuotientJoin

section Hausdorff

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two points are separated by a continuous map to a Hausdorff space on an open set. -/
private theorem separated_on {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] [T2Space W]
    {U : Set Z} (hU : IsOpen U) (f : C(U, W)) {z w : Z} (hz : z ∈ U) (hw : w ∈ U)
    (h : f ⟨z, hz⟩ ≠ f ⟨w, hw⟩) :
    ∃ u v : Set Z, IsOpen u ∧ IsOpen v ∧ z ∈ u ∧ w ∈ v ∧ Disjoint u v := by
  obtain ⟨u, v, hu, hv, hzu, hwv, hd⟩ := t2_separation h
  exact ⟨Subtype.val '' (f ⁻¹' u), Subtype.val '' (f ⁻¹' v),
    hU.isOpenMap_subtype_val _ (hu.preimage f.continuous),
    hU.isOpenMap_subtype_val _ (hv.preimage f.continuous), ⟨⟨z, hz⟩, hzu, rfl⟩,
    ⟨⟨w, hw⟩, hwv, rfl⟩, disjoint_image_of_injective Subtype.val_injective (hd.preimage f)⟩

/-- The join of two Hausdorff spaces is a Hausdorff space. -/
instance t2Space [T2Space X] [T2Space Y] : T2Space (QuotientJoin X Y) := by
  refine ⟨fun z w hzw => ?_⟩
  by_cases hp : param z = param w
  swap
  · exact separated_by_continuous param.continuous hp
  obtain ⟨⟨x, y, t⟩, rfl⟩ := exists_mk z
  obtain ⟨⟨x', y', t'⟩, rfl⟩ := exists_mk w
  obtain rfl : t = t' := hp
  by_cases hy : t ≠ 1 ∧ y ≠ y'
  · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => hy.1 (Subtype.ext h)
    refine separated_on isOpen_nearY toY (mk_mem_nearY.2 ht) (mk_mem_nearY.2 ht) ?_
    rw [toY_mk, toY_mk]
    exact hy.2
  by_cases hx : t ≠ 0 ∧ x ≠ x'
  · have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => hx.1 (Subtype.ext h.symm)
    refine separated_on isOpen_nearX toX (mk_mem_nearX.2 ht) (mk_mem_nearX.2 ht) ?_
    rw [toX_mk, toX_mk]
    exact hx.2
  refine absurd ?_ hzw
  rw [not_and_not_right] at hx hy
  by_cases h1 : t = 1
  · rw [hx (by rw [h1]; exact one_ne_zero)]
    exact mk_eq_of_eq_one h1
  · rw [hy h1]
    by_cases h0 : t = 0
    · exact mk_eq_of_eq_zero h0
    · rw [hx h0]

end Hausdorff

/-! ### Homotopies of joins -/

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- Homotopic maps `X → X'` induce homotopic maps `X ∗ Y → X' ∗ Y`. -/
theorem homotopic_map_left {f g : C(X, X')} (h : f.Homotopic g) :
    (map f (.id Y)).Homotopic (map g (.id Y)) := by
  obtain ⟨H⟩ := h
  have hr (r : I) (z : QuotientJoin X Y) (p) (hp : mk p = z) :
      map (H.curry r) (.id Y) z = mk (H (r, p.1), p.2.1, p.2.2) := by
    subst hp; rfl
  refine ⟨⟨⟨fun q => map (H.curry q.1) (.id Y) q.2, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine (continuous_of_continuous_mk_prod
      (g := fun q : QuotientJoin X Y × I => map (H.curry q.2) (.id Y) q.1) ?_).comp continuous_swap
    exact continuous_mk.comp ((H.continuous.comp (continuous_snd.prodMk
      (continuous_fst.comp continuous_fst))).prodMk ((continuous_fst.comp
        (continuous_snd.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  · obtain ⟨p, rfl⟩ := exists_mk z
    refine (hr 0 _ p rfl).trans ?_
    rw [H.apply_zero]
    rfl
  · obtain ⟨p, rfl⟩ := exists_mk z
    refine (hr 1 _ p rfl).trans ?_
    rw [H.apply_one]
    rfl

/-- The map `[x, y, t] ↦ [x₀, y, t]` is homotopic to a constant map, by
`[x₀, y, t + r (1 - t)]`. -/
theorem homotopic_map_const_left (x₀ : X') (y₀ : Y) :
    (map (.const X x₀) (.id Y)).Homotopic (.const (QuotientJoin X Y) (mk (x₀, y₀, 1))) := by
  let f (r : I) : C(QuotientJoin X Y, QuotientJoin X' Y) :=
    lift ⟨fun p => mk (x₀, p.2.1, Set.Icc.convexComb p.2.2 1 r), by fun_prop⟩ fun p p' h => by
      obtain ⟨ht, -, hy⟩ := eq_of_mk_eq h
      change mk (x₀, p.2.1, Set.Icc.convexComb p.2.2 1 r) =
        mk (x₀, p'.2.1, Set.Icc.convexComb p'.2.2 1 r)
      rw [← ht]
      by_cases h1 : p.2.2 = 1
      · rw [h1, Set.Icc.convexComb_eq]
        exact mk_one _ _ _
      · rw [hy h1]
  refine ⟨⟨⟨fun q => f q.1 q.2, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · refine (continuous_of_continuous_mk_prod
      (g := fun q : QuotientJoin X Y × I => f q.2 q.1) ?_).comp continuous_swap
    change Continuous fun q : (X × Y × I) × I =>
      mk (x₀, q.1.2.1, Set.Icc.convexComb q.1.2.2 1 q.2)
    fun_prop
  · obtain ⟨p, rfl⟩ := exists_mk z
    change mk (x₀, p.2.1, Set.Icc.convexComb p.2.2 1 0) = mk (x₀, p.2.1, p.2.2)
    simp
  · obtain ⟨p, rfl⟩ := exists_mk z
    change mk (x₀, p.2.1, Set.Icc.convexComb p.2.2 1 1) = mk (x₀, y₀, 1)
    simp only [Set.Icc.convexComb_one]
    exact mk_one _ _ _

end QuotientJoin

/-! ### The upper bound -/

namespace Z2

open Height Height.DoubleCover EquivariantMorse
open TopComb.Postnikov (pull)

section Upper

variable {Z X Y : Type} [TopologicalSpace Z] [MulAction ℤˣ Z] [TopologicalSpace X]
  [MulAction ℤˣ X] [TopologicalSpace Y] [MulAction ℤˣ Y]

/-- If an invariant subset `p⁻¹(S)` of a double cover `p : Z → B` has an equivariant map to `X` and
`w₁(X)^{a+1} = 0`, then `w₁(p)^{a+1}` restricts to zero on `S`. -/
theorem pull_power_w₁_eq_zero {B : Type} [TopologicalSpace B] {p : C(Z, B)}
    (hp : IsQuotientCoveringMap p ℤˣ) (hX : IsQuotientCoveringMap (orbitMap X) ℤˣ) (S : Set B)
    (f : C(p ⁻¹' S, X)) (hf : ∀ (z : Z) (hz : z ∈ p ⁻¹' S) (hz' : (-1 : ℤˣ) • z ∈ p ⁻¹' S),
      f ⟨(-1 : ℤˣ) • z, hz'⟩ = (-1 : ℤˣ) • f ⟨z, hz⟩) {a : ℕ} (h : HeightLE X a) :
    pull (ContinuousMap.subtypeVal S) R (a + 1) (power (w₁ hp) a) = 0 := by
  have hS : Stable ℤˣ (p ⁻¹' S) := fun g x hx => by
    rw [mem_preimage, hp.map_smul]
    exact hx
  let := hS.act
  let q : C(p ⁻¹' S, S) := ⟨fun x => ⟨p x.1, x.2⟩, by fun_prop⟩
  have hq : IsQuotientCoveringMap q ℤˣ := restrict_cover hp S hS
  have h1 : pull (ContinuousMap.subtypeVal S) R 1 (w₁ hp) = w₁ hq :=
    w₁_natural hq hp (ContinuousMap.subtypeVal _) (ContinuousMap.subtypeVal S) (fun _ => rfl)
      fun _ => rfl
  have hf' (g : ℤˣ) (z : p ⁻¹' S) : f (g • z) = g • f z := by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · exact hf z.1 z.2 _
  let F : EquivariantMap ℤˣ (p ⁻¹' S) X := ⟨f, hf'⟩
  refine (Geometry.height_map (w₁ hp) (ContinuousMap.subtypeVal S) a).trans ?_
  rw [h1, power_w₁_eq_zero_iff_of_cover hq (isQuotientCoveringMap_orbitMap_of hq)]
  exact power_w₁_eq_zero_of_map F _ hX (h hX)

/-- **The height of a join is at most the sum of the heights plus one**: `ht X ≤ a` and `ht Y ≤ b`
give `ht (X ∗ Y) ≤ a + b + 1`. -/
theorem heightLE_quotientJoin [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]
    [T2Space Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] {a b : ℕ} (hX : HeightLE X a)
    (hY : HeightLE Y b) : HeightLE (QuotientJoin X Y) (a + b + 1) := by
  intro hp
  have hflip (z : QuotientJoin X Y) :
      QuotientJoin.param ((-1 : ℤˣ) • z) = QuotientJoin.param z := by
    obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    rfl
  have hpre {A : Set (QuotientJoin X Y)} (hA : ∀ z, (-1 : ℤˣ) • z ∈ A → z ∈ A) :
      orbitMap (QuotientJoin X Y) ⁻¹' (orbitMap (QuotientJoin X Y) '' A) = A := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨y, hy, hyz⟩
    obtain ⟨g, rfl⟩ := hp.apply_eq_iff_mem_orbit.mp hyz
    rcases Int.units_eq_one_or g with rfl | rfl
    · simpa using hy
    · exact hA z hy
  let U : Set (Orbits (QuotientJoin X Y)) := orbitMap _ '' QuotientJoin.nearX
  let V : Set (Orbits (QuotientJoin X Y)) := orbitMap _ '' QuotientJoin.nearY
  have hUpre : orbitMap _ ⁻¹' U = (QuotientJoin.nearX : Set (QuotientJoin X Y)) :=
    hpre fun z hz => by
    change 0 < ((QuotientJoin.param ((-1 : ℤˣ) • z) : I) : ℝ) at hz
    rwa [hflip] at hz
  have hVpre : orbitMap _ ⁻¹' V = (QuotientJoin.nearY : Set (QuotientJoin X Y)) :=
    hpre fun z hz => by
    change ((QuotientJoin.param ((-1 : ℤˣ) • z) : I) : ℝ) < 1 at hz
    rwa [hflip] at hz
  have hU := hp.isOpenQuotientMap.isOpenMap _ (QuotientJoin.isOpen_nearX (X := X) (Y := Y))
  have hV := hp.isOpenQuotientMap.isOpenMap _ (QuotientJoin.isOpen_nearY (X := X) (Y := Y))
  have hUV : U ∪ V = univ := by
    rw [← image_union, union_comm, QuotientJoin.nearY_union_nearX, image_univ,
      hp.surjective.range_eq]
  have h1 : pull (ContinuousMap.subtypeVal U) R (a + 1) (power (w₁ hp) a) = 0 := by
    refine pull_power_w₁_eq_zero hp isQuotientCoveringMap_orbitMap U
      (QuotientJoin.toX.comp ⟨fun z => ⟨z.1, hUpre ▸ z.2⟩, by fun_prop⟩) (fun z hz hz' => ?_) hX
    obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    refine (QuotientJoin.toX_mk ((-1 : ℤˣ) • p.1, (-1 : ℤˣ) • p.2.1, p.2.2) (hUpre ▸ hz')).trans ?_
    exact congrArg ((-1 : ℤˣ) • ·) (QuotientJoin.toX_mk p (hUpre ▸ hz)).symm
  have h2 : pull (ContinuousMap.subtypeVal V) R (b + 1) (power (w₁ hp) b) = 0 := by
    refine pull_power_w₁_eq_zero hp isQuotientCoveringMap_orbitMap V
      (QuotientJoin.toY.comp ⟨fun z => ⟨z.1, hVpre ▸ z.2⟩, by fun_prop⟩) (fun z hz hz' => ?_) hY
    obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
    refine (QuotientJoin.toY_mk ((-1 : ℤˣ) • p.1, (-1 : ℤˣ) • p.2.1, p.2.2) (hVpre ▸ hz')).trans ?_
    exact congrArg ((-1 : ℤˣ) • ·) (QuotientJoin.toY_mk p (hVpre ▸ hz)).symm
  have h3 := cup_eq_zero_of_cover (show a + 1 + (b + 1) = a + b + 1 + 1 by omega) hU hV hUV _ _ h1
    h2
  refine cls_injective (a + b + 1 + 1) ((cls_mono (w₁ hp) (a + b + 1 + 1)).trans ?_)
  rw [show a + b + 1 + 1 = (a + 1) + (b + 1) by omega, pow_add, ← cls_mono, ← cls_mono, map_zero]
  refine (cls_mul (show a + 1 + (b + 1) = a + b + 1 + 1 by omega) _ _).trans ?_
  exact (congrArg _ h3).trans (map_zero _)

/-- **The height of a join is at most the sum of the heights plus one**, in the additive form
`ht (X ∗ Y) + 1 ≤ (ht X + 1) + (ht Y + 1)` through `WithBot.succ` (`-1 ↦ 0`, `∞ ↦ ∞`), which
includes empty spaces and spaces of infinite height. -/
theorem ht_quotientJoin_succ_le [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X]
    [T2Space Y] [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y] :
    WithBot.succ (ht (QuotientJoin X Y)) ≤ WithBot.succ (ht X) + WithBot.succ (ht Y) := by
  apply withBotSucc_le_add_of_nat_bounds
  · intro hX
    have : IsEmpty X := ht_eq_bot_iff.mp hX
    have : IsEmpty (QuotientJoin X Y) := QuotientJoin.isEmpty_left
    rw [ht_eq_bot_iff.mpr this]
    exact bot_le
  · intro hY
    have : IsEmpty Y := ht_eq_bot_iff.mp hY
    have : IsEmpty (QuotientJoin X Y) := QuotientJoin.isEmpty_right
    rw [ht_eq_bot_iff.mpr this]
    exact bot_le
  · intro a b ha hb
    exact ht_le_iff.mpr (heightLE_quotientJoin (ht_le_iff.mp ha) (ht_le_iff.mp hb))

end Upper

/-! ### The lower bound -/

section Lower

variable {X X' Y : Type} [TopologicalSpace X] [MulAction ℤˣ X] [TopologicalSpace X']
  [MulAction ℤˣ X'] [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space X] [ContinuousConstSMul ℤˣ X]
  [IsCancelSMul ℤˣ X] [T2Space X'] [ContinuousConstSMul ℤˣ X'] [IsCancelSMul ℤˣ X'] [T2Space Y]
  [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]

/-- **The height increases along joins with a null-homotopic map.** If an equivariant map `X → X'`
is homotopic to a constant map, then `ht (X ∗ Y) ≥ n` implies `ht (X' ∗ Y) ≥ n + 1`. -/
theorem HeightGE.quotientJoin_succ {n : ℕ} (h : HeightGE (QuotientJoin X Y) n)
    (f : EquivariantMap ℤˣ X X') (x₀ : X') (hf : f.toContinuousMap.Homotopic (.const X x₀)) :
    HeightGE (QuotientJoin X' Y) (n + 1) := by
  obtain ⟨⟨-, y₀, -⟩, -⟩ := QuotientJoin.exists_mk h.nonempty.some
  let F : EquivariantMap ℤˣ (QuotientJoin X Y) (QuotientJoin X' Y) :=
    ⟨QuotientJoin.map f.toContinuousMap (.id Y), fun g z => by
      obtain ⟨p, rfl⟩ := QuotientJoin.exists_mk z
      exact congrArg (fun x => QuotientJoin.mk (x, g • p.2.1, p.2.2)) (f.map_smul' g p.1)⟩
  exact h.succ_of_homotopic_invariant F (.const _ (QuotientJoin.mk (x₀, y₀, 1))) (fun _ => rfl)
    ((QuotientJoin.homotopic_map_left hf).trans (QuotientJoin.homotopic_map_const_left x₀ y₀))

/-- The height of the join with a nonempty free space is larger than the height. -/
theorem HeightGE.quotientJoin_of_nonempty [Nonempty X'] {n : ℕ} (h : HeightGE Y n) :
    HeightGE (QuotientJoin X' Y) (n + 1) := by
  let x₀ : X' := Classical.arbitrary X'
  let y₀ := h.nonempty.some
  let F : EquivariantMap ℤˣ Y (QuotientJoin X' Y) :=
    ⟨QuotientJoin.inY x₀, fun g y => QuotientJoin.mk_zero x₀ (g • x₀) (g • y)⟩
  exact h.succ_of_homotopic_invariant F (.const _ (QuotientJoin.mk (x₀, y₀, 1))) (fun _ => rfl)
    ⟨QuotientJoin.inYNull x₀ y₀⟩

end Lower

/-! ### Joins with spheres -/

section Sphere

open Examples Real

/-- The inclusion of `S^k` as an equator of `S^{k+1}` is an equivariant map that is homotopic to a
constant map. -/
theorem exists_equator_nullhomotopic (k : ℕ) :
    ∃ (f : EquivariantMap ℤˣ (Sphere k) (Sphere (k + 1))) (x₀ : Sphere (k + 1)),
      f.toContinuousMap.Homotopic (.const _ x₀) := by
  let v (q : ℝ × Sphere k) : EuclideanSpace ℝ (Fin (k + 1 + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i => cos (q.1 * (π / 2)) * q.2.1 i)
      (sin (q.1 * (π / 2))))
  have hc (q) (i : Fin (k + 1)) : v q i.castSucc = cos (q.1 * (π / 2)) * q.2.1 i := by
    simp only [v, Fin.snoc_castSucc]
  have hl (q) : v q (Fin.last _) = sin (q.1 * (π / 2)) := by
    simp only [v, Fin.snoc_last]
  have hv (q) : v q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1 + 1))) 1 := by
    have h1 := q.2.2
    rw [mem_sphere_zero_iff_norm] at h1 ⊢
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq] at h1 ⊢
    rw [Fin.sum_univ_castSucc, hl]
    simp only [hc, mul_pow]
    rw [← Finset.mul_sum, h1, one_pow, mul_one, cos_sq_add_sin_sq]
  have hvc : Continuous v := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      exact (Real.continuous_cos.comp (by fun_prop)).mul
        ((PiLp.continuous_apply 2 _ i).comp (continuous_subtype_val.comp continuous_snd))
  have hneg (x : Sphere k) : v (0, -x) = -v (0, x) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [PiLp.neg_apply, hl, hl]
      simp
    · rw [PiLp.neg_apply, hc, hc]
      simp
  have hone (x y : Sphere k) : v (1, x) = v (1, y) := by
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hl, hl]
    · rw [hc, hc]
      simp
  let H : C(ℝ × Sphere k, Sphere (k + 1)) := ⟨fun q => ⟨v q, hv q⟩, hvc.subtype_mk _⟩
  have x₁ : Sphere k := (coindexGE_sphere k).nonempty.some
  refine ⟨⟨H.comp (.prodMk (.const _ 0) (.id _)), fun g x => ?_⟩, H (1, x₁),
    ⟨⟨H.comp ⟨fun q : I × Sphere k => ((q.1 : ℝ), q.2), by fun_prop⟩, fun _ => rfl,
      fun x => Subtype.ext (hone x x₁)⟩⟩⟩
  rcases Int.units_eq_one_or g with rfl | rfl
  · rw [one_smul, one_smul]
  · rw [TauCeti.Sphere.neg_one_smul, TauCeti.Sphere.neg_one_smul]
    exact Subtype.ext (hneg x)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℤˣ Y] [T2Space Y]
  [ContinuousConstSMul ℤˣ Y] [IsCancelSMul ℤˣ Y]

/-- `ht Y ≥ n` implies `ht (S^m ∗ Y) ≥ m + 1 + n`. -/
theorem HeightGE.sphere_quotientJoin (m : ℕ) {n : ℕ} (h : HeightGE Y n) :
    HeightGE (QuotientJoin (Sphere m) Y) (m + 1 + n) := by
  induction m with
  | zero =>
    have : Nonempty (Sphere 0) := (coindexGE_sphere 0).nonempty
    rw [show 0 + 1 + n = n + 1 by omega]
    exact h.quotientJoin_of_nonempty
  | succ m ih =>
    obtain ⟨f, x₀, hf⟩ := exists_equator_nullhomotopic m
    rw [show m + 1 + 1 + n = m + 1 + n + 1 by omega]
    exact ih.quotientJoin_succ f x₀ hf

/-- **Proposition 5.1 of arXiv:2612.10355, for bounds**: `ht (S^m ∗ Y) ≥ m + 1 + n` if and only if
`ht Y ≥ n`. -/
theorem heightGE_sphere_quotientJoin_iff (m : ℕ) {n : ℕ} :
    HeightGE (QuotientJoin (Sphere m) Y) (m + 1 + n) ↔ HeightGE Y n := by
  refine ⟨fun h => ?_, HeightGE.sphere_quotientJoin m⟩
  cases n with
  | zero =>
    obtain ⟨⟨-, y₀, -⟩, -⟩ := QuotientJoin.exists_mk h.nonempty.some
    exact heightGE_zero_iff.mpr ⟨y₀⟩
  | succ n =>
    by_contra hn
    rw [← heightLE_iff_not_heightGE] at hn
    refine HeightGE.not_heightLE (d := m + 1 + n) h ?_
    rw [show m + 1 + n = m + n + 1 by omega]
    exact heightLE_quotientJoin (indexLE_sphere m).heightLE hn

/-- `ht (S^m ∗ Y) ≤ m + 1 + n` if and only if `ht Y ≤ n`. -/
theorem heightLE_sphere_quotientJoin_iff (m : ℕ) {n : ℕ} :
    HeightLE (QuotientJoin (Sphere m) Y) (m + 1 + n) ↔ HeightLE Y n := by
  rw [heightLE_iff_not_heightGE, heightLE_iff_not_heightGE,
    show m + 1 + n + 1 = m + 1 + (n + 1) by omega, heightGE_sphere_quotientJoin_iff]

/-- **The height of the join with a sphere**: `ht (S^m ∗ Y) = m + 1 + ht Y` for every free
`ℤ/2`-space `Y`. For empty `Y` both sides are `⊥`. This is Proposition 5.1 of arXiv:2612.10355; the
case `m = 0` is due to P. E. Conner and E. E. Floyd. -/
theorem ht_sphere_quotientJoin (m : ℕ) :
    ht (QuotientJoin (Sphere m) Y) = ((m + 1 : ℕ) : WithBot ℕ∞) + ht Y := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · have : IsEmpty (QuotientJoin (Sphere m) Y) := QuotientJoin.isEmpty_right
    rw [ht_eq_bot_iff.mpr hY, ht_eq_bot_iff.mpr this, WithBot.add_bot]
  by_cases hf : ∃ n, HeightLE Y n
  · classical
    have hn := Nat.find_spec hf
    have h1 : ht Y = (Nat.find hf : ℕ) := le_antisymm (ht_le_iff.mpr hn) (le_ht_iff.mpr (by
      cases h : Nat.find hf with
      | zero => exact heightGE_zero_iff.mpr hY
      | succ k =>
        by_contra hk
        exact Nat.find_min hf (show k < Nat.find hf by omega) (heightLE_iff_not_heightGE.mpr hk)))
    have h2 : ht (QuotientJoin (Sphere m) Y) = (m + 1 + Nat.find hf : ℕ) :=
      le_antisymm (ht_le_iff.mpr ((heightLE_sphere_quotientJoin_iff m).mpr hn))
        (le_ht_iff.mpr ((heightGE_sphere_quotientJoin_iff m).mpr (le_ht_iff.mp h1.ge)))
    rw [h1, h2]
    norm_cast
  · have h1 : ∀ n, HeightGE Y n := fun n => by
      by_contra h
      cases n with
      | zero => exact h (heightGE_zero_iff.mpr hY)
      | succ n => exact hf ⟨n, heightLE_iff_not_heightGE.mpr h⟩
    have h2 : ht (QuotientJoin (Sphere m) Y) = ⊤ := ht_eq_top_iff.mpr fun d =>
      ((h1 d).sphere_quotientJoin m).mono (by omega)
    rw [h2, ht_eq_top_iff.mpr h1]
    rfl

/-- **The height of the join with a model of the sphere**: `ht (X ∗ Y) = m + 1 + ht Y` for every
free `ℤ/2`-space `X` with equivariant maps from and to `S^m`. -/
theorem ht_quotientJoin_of_equivariantMap {X : Type} [TopologicalSpace X] [MulAction ℤˣ X]
    [T2Space X] [ContinuousConstSMul ℤˣ X] [IsCancelSMul ℤˣ X] (m : ℕ)
    (f : EquivariantMap ℤˣ (Sphere m) X) (g : EquivariantMap ℤˣ X (Sphere m)) :
    ht (QuotientJoin X Y) = ((m + 1 : ℕ) : WithBot ℕ∞) + ht Y := by
  let F : EquivariantMap ℤˣ (QuotientJoin (Sphere m) Y) (QuotientJoin X Y) :=
    ⟨QuotientJoin.map f.toContinuousMap (.id Y), fun _ =>
      QuotientJoin.map_smul (f.map_smul' _) fun _ => rfl⟩
  let G : EquivariantMap ℤˣ (QuotientJoin X Y) (QuotientJoin (Sphere m) Y) :=
    ⟨QuotientJoin.map g.toContinuousMap (.id Y), fun _ =>
      QuotientJoin.map_smul (g.map_smul' _) fun _ => rfl⟩
  exact (ht_sphere_quotientJoin (Y := Y) m).symm ▸
    le_antisymm (ht_le_of_equivariantMap G) (ht_le_of_equivariantMap F)

end Sphere

end Z2

end TopComb
