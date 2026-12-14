module

public import UnitSphereFib.SkewFamily
public import UnitSphereFib.Instances

@[expose] public section

/-!
# Remark 1.4: skew fibrations of `ℝ^{2n+1}` by `n`-planes

A **skew fibration** of `ℝ^d` by affine `n`-planes assigns to each point `x` an `n`-plane `Q x`
through `x` such that the planes partition `ℝ^d`, distinct planes are skew, and the direction of
`Q x` depends continuously on `x` (`IsSkewFibration`). Remark 1.4 of arXiv:2210.13981 quotes
Ovsienko–Tabachnikov: a skew fibration of `ℝ^{2n+1}` by `n`-planes exists if and only if
`n + 1 = ρ(n + 1)`, that is, `n ∈ {0, 1, 3, 7}` (`remark_1_4_skew`, `remark_1_4_skew_iff`).

* Necessity: at `x₀`, put `K = (Q x₀).directionᗮ`, of dimension `n + 1`. For `s` near `x₀` the
  direction of `Q s` meets `K` only in `0` (the projections onto the directions are close), so
  distinct points `s` of `x₀ + K` near `x₀` lie on distinct, hence skew, planes; the local step of
  Ovsienko–Tabachnikov (`eq_zero_or_one_or_three_or_seven_of_skew`, with `a s = s`) applies.
* Existence: for a Hurwitz–Radon family `J₁, …, J_n` on `ℝ^{n+1}` the planes
  `(y, 0) + P_y = {((1 + ∑ ξ_m J_m) y, ξ) | ξ ∈ ℝⁿ}` of `UnitSphereFib.Construction` (the skew
  planes of the spheres `S_y`) form a skew fibration. The operator `1 + ∑ b_m J_m` is invertible,
  since `⟪(1 + ∑ b_m J_m) v, v⟫ = ‖v‖²`, so the plane through `(a, b)` has
  `y = (1 + ∑ b_m J_m)⁻¹ a`, continuous in `(a, b)`. Two such planes with `y ≠ y'` are disjoint
  (`(1 + ∑ ξ_m J_m)(y − y') ≠ 0`) and their directions meet only in `0`
  (`∑ ξ_m J_m (y − y') = 0` forces `ξ = 0`, since the `J_m (y − y')` are orthogonal). Such
  families exist for `n = 0` (the empty family) and `n = 1, 3, 7` (complex numbers, quaternions,
  octonions).
* The planes of the existence part are the fibers of a trivial bundle: the homeomorphism
  `(y, ξ) ↦ ((1 + ∑ ξ_m J_m) y, ξ)` of `ℝ^{n+1} × ℝⁿ` onto `ℝ^{2n+1}` maps `{y} × ℝⁿ` onto
  `(y, 0) + P_y` (`SkewEx.exists_trivialization`).
-/

noncomputable section

open Set Module Metric TauCeti
open scoped RealInnerProductSpace

namespace UnitSphereFib

/-- A skew fibration of `ℝ^d` by affine `n`-planes: the plane `Q x` through each point `x`,
of dimension `n`, such that the planes partition `ℝ^d`, distinct planes are skew, and the
direction of `Q x` depends continuously on `x`. -/
structure IsSkewFibration (d n : ℕ) (Q : Euc d → AffineSubspace ℝ (Euc d)) : Prop where
  mem : ∀ x, x ∈ Q x
  finrank_direction : ∀ x, Module.finrank ℝ (Q x).direction = n
  eq_of_mem : ∀ x y, y ∈ Q x → Q y = Q x
  areSkew : ∀ x y, Q x ≠ Q y → AreSkew (Q x) (Q y)
  continuous_proj : Continuous fun x => ((Q x).direction.starProjection : Euc d →L[ℝ] Euc d)

/-! ### Necessity -/

/-- Remark 1.4 of arXiv:2210.13981 (Ovsienko–Tabachnikov), necessity: a skew fibration of
`ℝ^{2n+1}` by `n`-planes exists only for `n ∈ {0, 1, 3, 7}`. -/
theorem eq_zero_or_one_or_three_or_seven_of_isSkewFibration {n : ℕ}
    {Q : Euc (2 * n + 1) → AffineSubspace ℝ (Euc (2 * n + 1))}
    (hQ : IsSkewFibration (2 * n + 1) n Q) : n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  set x₀ : Euc (2 * n + 1) := 0
  set D₀ := (Q x₀).direction
  have hK : finrank ℝ D₀ᗮ = n + 1 := by
    have h := D₀.finrank_add_finrank_orthogonal
    rw [hQ.finrank_direction, finrank_euclideanSpace_fin] at h
    omega
  set K := D₀ᗮ
  set P := fun x => ((Q x).direction.starProjection : Euc (2 * n + 1) →L[ℝ] Euc (2 * n + 1))
  obtain ⟨ε, hε, hεP⟩ := Metric.continuous_iff.1 hQ.continuous_proj x₀ 1 one_pos
  have hinf : ∀ s, dist s x₀ < ε → ∀ v ∈ (Q s).direction, v ∈ K → v = 0 := by
    intro s hs v hvs hvK
    by_contra hv
    have h1 : P s v = v := Submodule.starProjection_eq_self_iff.2 hvs
    have h2 : P x₀ v = 0 := (D₀.starProjection_apply_eq_zero_iff).2 hvK
    have h3 : v = (P s - P x₀) v := by
      rw [sub_apply, h1, h2, sub_zero]
    have h4 : ‖v‖ ≤ ‖P s - P x₀‖ * ‖v‖ := by
      conv_lhs => rw [h3]
      exact (P s - P x₀).le_opNorm v
    have h5 : ‖P s - P x₀‖ < 1 := by rw [← dist_eq_norm]; exact hεP s hs
    have h6 := mul_lt_mul_of_pos_right h5 (norm_pos_iff.2 hv)
    linarith
  refine eq_zero_or_one_or_three_or_seven_of_skew K hK x₀ hε Q id
    (fun s _ _ => hQ.finrank_direction s) (fun s _ _ => hQ.mem s) continuousOn_id
    hQ.continuous_proj.continuousOn fun s s' hsK hs hs'K hs' hne => hQ.areSkew s s' fun heq => ?_
  apply hne
  have hd : s' - s ∈ (Q s).direction := by
    have h := AffineSubspace.vsub_mem_direction (heq ▸ hQ.mem s') (hQ.mem s)
    rwa [vsub_eq_sub] at h
  have hdK : s' - s ∈ K := by
    have h := K.sub_mem hs'K hsK
    rwa [sub_sub_sub_cancel_right] at h
  exact (sub_eq_zero.1 (hinf s hs _ hd hdK)).symm

/-! ### Existence -/

namespace SkewEx

open Ex31

variable {n : ℕ} (J : Fin n → Euc (n + 1) →ₗ[ℝ] Euc (n + 1))

theorem pt_sum {ι : Type*} (s : Finset ι) (a : ι → Euc (n + 1)) (b : ι → Euc n) :
    pt (∑ i ∈ s, a i) (∑ i ∈ s, b i) = ∑ i ∈ s, pt (a i) (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pt]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
      pt_add, ih]

theorem sum_smul_single (b : Euc n) : ∑ m, b m • EuclideanSpace.single m (1 : ℝ) = b := by
  simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr b

/-- `∑ b_m u_m(y) = (∑ b_m J_m y, b)`. -/
theorem sum_smul_u (y : Euc (n + 1)) (b : Euc n) :
    ∑ m, b m • u J y m = pt (∑ m, b m • J m y) b := by
  rw [show ∑ m, b m • u J y m = ∑ m, pt (b m • J m y) (b m • EuclideanSpace.single m 1) from
    Finset.sum_congr rfl fun m _ => (pt_smul _ _ _).symm, ← pt_sum, sum_smul_single]

/-- The vectors of `P_y` are the `(∑ b_m J_m y, b)`. -/
theorem mem_P_iff {y : Euc (n + 1)} {w : Euc (2 * n + 1)} :
    w ∈ P J y ↔ ∃ b : Euc n, w = pt (∑ m, b m • J m y) b := by
  rw [P, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨WithLp.toLp 2 c, (sum_smul_u J y _).trans rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fun m => b m, sum_smul_u J y b⟩

/-- The operator `1 + ∑ b_m J_m` on `ℝ^{n+1}`. -/
def op (b : Euc n) : Euc (n + 1) →L[ℝ] Euc (n + 1) :=
  1 + ∑ m, b m • LinearMap.toContinuousLinearMap (J m)

theorem op_apply (b : Euc n) (v : Euc (n + 1)) : op J b v = v + ∑ m, b m • J m v := by
  simp [op]

theorem continuous_op : Continuous (op J) :=
  continuous_const.add (continuous_finsetSum _ fun m _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) m).smul continuous_const)

/-- The points of the plane `(y, 0) + P_y` are the `((1 + ∑ b_m J_m) y, b)`. -/
theorem sub_mem_P_iff {y : Euc (n + 1)} {z : Euc (2 * n + 1)} :
    z - pt y 0 ∈ P J y ↔ ∃ b : Euc n, z = pt (op J b y) b := by
  rw [mem_P_iff]
  refine exists_congr fun b => ?_
  rw [sub_eq_iff_eq_add, op_apply, ← zero_add b, pt_add, zero_add, add_comm (pt y 0)]

variable {J}

theorem op_injective (hJ : IsHurwitzRadonFamily n J) {b : Euc n} {v : Euc (n + 1)}
    (h : op J b v = 0) : v = 0 := by
  have h1 := congrArg (fun w => ⟪w, v⟫) h
  simp only [op_apply, inner_add_left, sum_inner, real_inner_smul_left, inner_apply_self hJ,
    mul_zero, Finset.sum_const_zero, add_zero, inner_zero_left] at h1
  exact inner_self_eq_zero.1 h1

theorem isUnit_op (hJ : IsHurwitzRadonFamily n J) (b : Euc n) : IsUnit (op J b) := by
  have hinj : Function.Injective (op J b) :=
    (injective_iff_map_eq_zero _).2 fun v hv => op_injective hJ hv
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, ?_⟩
  exact LinearMap.injective_iff_surjective (f := (op J b : Euc (n + 1) →ₗ[ℝ] Euc (n + 1))).1 hinj

/-- `∑ b_m J_m v = 0` with `v ≠ 0` forces `b = 0`. -/
theorem eq_zero_of_sum_smul_eq_zero (hJ : IsHurwitzRadonFamily n J) {b : Euc n}
    {v : Euc (n + 1)} (hv : v ≠ 0) (h : ∑ m, b m • J m v = 0) : b = 0 := by
  ext k
  have h1 := congrArg (fun w => ⟪w, J k v⟫) h
  simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h1
  rw [Finset.sum_eq_single k (fun m _ hmk => by rw [hJ.inner_apply_eq_zero hmk, mul_zero])
    (fun h => absurd (Finset.mem_univ k) h), real_inner_self_eq_norm_sq, hJ.norm_apply] at h1
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  simpa [hv2] using h1

variable (J)

/-- The parameter `y = (1 + ∑ b_m J_m)⁻¹ a` of the plane through `(a, b)`. -/
def base (x : Euc (2 * n + 1)) : Euc (n + 1) :=
  Ring.inverse (op J (sndPart (add_eq n) x)) (fstPart (add_eq n) x)

/-- The plane through `x`: the skew plane `(y, 0) + P_y` of the sphere `S_y`, `y = base J x`. -/
def plane (x : Euc (2 * n + 1)) : AffineSubspace ℝ (Euc (2 * n + 1)) :=
  (S J (base J x)).skewPlane

variable {J}

theorem direction_plane (x : Euc (2 * n + 1)) : (plane J x).direction = P J (base J x) := by
  rw [plane, UnitSphere.direction_skewPlane, S_plane, Q, Submodule.orthogonal_orthogonal]

theorem mem_plane_iff {x z : Euc (2 * n + 1)} :
    z ∈ plane J x ↔ ∃ b : Euc n, z = pt (op J b (base J x)) b := by
  rw [plane, UnitSphere.mem_skewPlane, S_center, S_plane, Q, Submodule.orthogonal_orthogonal,
    sub_mem_P_iff]

theorem op_base (hJ : IsHurwitzRadonFamily n J) (x : Euc (2 * n + 1)) :
    op J (sndPart (add_eq n) x) (base J x) = fstPart (add_eq n) x := by
  exact congrArg (fun f : Euc (n + 1) →L[ℝ] Euc (n + 1) => f (fstPart (add_eq n) x))
    (Ring.mul_inverse_cancel _ (isUnit_op hJ (sndPart (add_eq n) x)))

theorem base_pt (hJ : IsHurwitzRadonFamily n J) (b : Euc n) (y : Euc (n + 1)) :
    base J (pt (op J b y) b) = y := by
  rw [base, pt, fstPart_pair, sndPart_pair]
  exact congrArg (fun f : Euc (n + 1) →L[ℝ] Euc (n + 1) => f y)
    (Ring.inverse_mul_cancel _ (isUnit_op hJ b))

theorem continuous_base (hJ : IsHurwitzRadonFamily n J) : Continuous (base J) := by
  have hop : Continuous fun x : Euc (2 * n + 1) => op J (sndPart (add_eq n) x) :=
    (continuous_op J).comp (continuous_sndPart _)
  have hinv : Continuous fun x : Euc (2 * n + 1) =>
      Ring.inverse (op J (sndPart (add_eq n) x)) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h := NormedRing.inverse_continuousAt (isUnit_op hJ (sndPart (add_eq n) x)).unit
    rw [IsUnit.unit_spec] at h
    exact ContinuousAt.comp (g := Ring.inverse) h hop.continuousAt
  unfold base
  exact hinv.clm_apply (continuous_fstPart _)

/-- The planes `(y, 0) + P_y` form a skew fibration of `ℝ^{2n+1}`. -/
theorem isSkewFibration (hJ : IsHurwitzRadonFamily n J) :
    IsSkewFibration (2 * n + 1) n (plane J) where
  mem x := mem_plane_iff.2 ⟨sndPart (add_eq n) x, by
    rw [op_base hJ, pt, pair_fstPart_sndPart]⟩
  finrank_direction x := by
    have h := (Q J (base J x)).finrank_add_finrank_orthogonal
    rw [finrank_Q, finrank_euclideanSpace_fin] at h
    rw [plane, UnitSphere.direction_skewPlane, S_plane]
    omega
  eq_of_mem x z hz := by
    obtain ⟨b, rfl⟩ := mem_plane_iff.1 hz
    rw [plane, plane, base_pt hJ]
  areSkew x x' hne := by
    have hy : base J x - base J x' ≠ 0 := fun h => hne (by rw [plane, plane, sub_eq_zero.1 h])
    refine ⟨Set.disjoint_left.2 fun z hz hz' => ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := mem_plane_iff.1 hz
      obtain ⟨b', hb'⟩ := mem_plane_iff.1 hz'
      obtain ⟨h1, rfl⟩ := pt_inj hb'
      exact hy (op_injective hJ (by rw [map_sub, h1, sub_self]))
    · rw [direction_plane, direction_plane, eq_bot_iff]
      intro w hw
      obtain ⟨b, rfl⟩ := (mem_P_iff J).1 hw.1
      obtain ⟨b', hb'⟩ := (mem_P_iff J).1 hw.2
      obtain ⟨h1, rfl⟩ := pt_inj hb'
      have h2 : ∑ m, b m • J m (base J x - base J x') = 0 := by
        simp only [map_sub, smul_sub, Finset.sum_sub_distrib, h1, sub_self]
      have hb0 := eq_zero_of_sum_smul_eq_zero hJ hy h2
      subst hb0
      simp [pt]
  continuous_proj := by
    simp only [plane, UnitSphere.direction_skewPlane, S_plane,
      Submodule.starProjection_orthogonal]
    exact continuous_const.sub ((continuous_starProjection_Q hJ).comp (continuous_base hJ))

/-! ### The planes are the fibers of a trivial bundle -/

/-- The homeomorphism `(y, ξ) ↦ ((1 + ∑ ξ_m J_m) y, ξ)` from `ℝ^{n+1} × ℝⁿ` onto `ℝ^{2n+1}`, with
inverse `x ↦ (base J x, ξ)` for `x = (a, ξ)`. -/
def homeomorph (hJ : IsHurwitzRadonFamily n J) : Euc (n + 1) × Euc n ≃ₜ Euc (2 * n + 1) where
  toFun p := pt (op J p.2 p.1) p.2
  invFun x := (base J x, sndPart (add_eq n) x)
  left_inv p := by
    change (base J (pt (op J p.2 p.1) p.2), sndPart (add_eq n) (pt (op J p.2 p.1) p.2)) = p
    rw [base_pt hJ, pt, sndPart_pair]
  right_inv x := by
    change pt (op J (sndPart (add_eq n) x) (base J x)) (sndPart (add_eq n) x) = x
    rw [op_base hJ, pt, pair_fstPart_sndPart]
  continuous_toFun := continuous_pt_comp
    (((continuous_op J).comp continuous_snd).clm_apply continuous_fst) continuous_snd
  continuous_invFun := (continuous_base hJ).prodMk (continuous_sndPart _)

theorem homeomorph_apply (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1)) (ξ : Euc n) :
    homeomorph hJ (y, ξ) = pt y 0 + pt (∑ m, ξ m • J m y) ξ := by
  change pt (op J ξ y) ξ = _
  rw [op_apply, ← pt_add, zero_add]

theorem homeomorph_symm_apply_fst (hJ : IsHurwitzRadonFamily n J) (x : Euc (2 * n + 1)) :
    ((homeomorph hJ).symm x).1 = base J x := rfl

theorem mem_skewPlane_S_iff {y : Euc (n + 1)} {z : Euc (2 * n + 1)} :
    z ∈ (S J y).skewPlane ↔ ∃ ξ : Euc n, z = pt (op J ξ y) ξ := by
  rw [UnitSphere.mem_skewPlane, S_center, S_plane, Q, Submodule.orthogonal_orthogonal,
    sub_mem_P_iff]

/-- The homeomorphism maps `{y} × ℝⁿ` onto the plane `(y, 0) + P_y` of the construction. -/
theorem image_homeomorph (hJ : IsHurwitzRadonFamily n J) (y : Euc (n + 1)) :
    homeomorph hJ '' ({y} ×ˢ univ) = ((S J y).skewPlane : Set (Euc (2 * n + 1))) := by
  ext z
  rw [Set.singleton_prod, Set.image_image, Set.image_univ, Set.mem_range, SetLike.mem_coe,
    mem_skewPlane_S_iff]
  exact exists_congr fun ξ => eq_comm

/-- **Remark 1.4, existence, as a vector bundle.** For a Hurwitz–Radon family `J₁, …, J_n` on
`ℝ^{n+1}`, the planes of the skew fibration `plane J` are the fibers of the trivial bundle
`ℝ^{n+1} × ℝⁿ → ℝ^{n+1}`, transported by a homeomorphism `φ : ℝ^{n+1} × ℝⁿ ≃ₜ ℝ^{2n+1}` that is
affine on each fiber: `φ` maps `{y} × ℝⁿ` onto the plane `(y, 0) + P_y`, and the plane through
`x` is the image of the fiber `{y} × ℝⁿ` containing `φ⁻¹ x`. -/
theorem exists_trivialization (hJ : IsHurwitzRadonFamily n J) :
    ∃ φ : Euc (n + 1) × Euc n ≃ₜ Euc (2 * n + 1),
      (∀ y ξ, φ (y, ξ) = pt y 0 + pt (∑ m, ξ m • J m y) ξ) ∧
      (∀ y, φ '' ({y} ×ˢ univ) = ((S J y).skewPlane : Set (Euc (2 * n + 1)))) ∧
      ∀ x, (plane J x : Set (Euc (2 * n + 1))) = φ '' ({(φ.symm x).1} ×ˢ univ) :=
  ⟨homeomorph hJ, homeomorph_apply hJ, image_homeomorph hJ,
    fun x => (image_homeomorph hJ (base J x)).symm⟩

end SkewEx

/-- The empty family is a Hurwitz–Radon family on `ℝ¹`. -/
theorem isHurwitzRadonFamily_zero :
    IsHurwitzRadonFamily 0 (fun i : Fin 0 => i.elim0 : Fin 0 → Euc 1 →ₗ[ℝ] Euc 1) := by
  rw [isHurwitzRadonFamily_iff]
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- **Remark 1.4 of arXiv:2210.13981, skew fibrations.** A skew fibration of `ℝ^{2n+1}` by affine
`n`-planes exists if and only if `n ∈ {0, 1, 3, 7}` (Ovsienko–Tabachnikov). -/
theorem remark_1_4_skew_iff (n : ℕ) :
    (∃ Q, IsSkewFibration (2 * n + 1) n Q) ↔ n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  refine ⟨fun ⟨Q, hQ⟩ => eq_zero_or_one_or_three_or_seven_of_isSkewFibration hQ, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨_, SkewEx.isSkewFibration isHurwitzRadonFamily_zero⟩
  · exact ⟨_, SkewEx.isSkewFibration isHurwitzRadonFamily_complex⟩
  · exact ⟨_, SkewEx.isSkewFibration isHurwitzRadonFamily_quaternion⟩
  · exact ⟨_, SkewEx.isSkewFibration isHurwitzRadonFamily_octonion⟩

/-- **Remark 1.4 of arXiv:2210.13981, skew fibrations.** A skew fibration of `ℝ^{2n+1}` by affine
`n`-planes exists if and only if `n + 1 = ρ(n + 1)` for the Hurwitz–Radon function `ρ`
(Ovsienko–Tabachnikov). -/
theorem remark_1_4_skew (n : ℕ) :
    (∃ Q, IsSkewFibration (2 * n + 1) n Q) ↔ n + 1 = radonHurwitz (n + 1) :=
  (remark_1_4_skew_iff n).trans (remark_1_4 n).symm

end UnitSphereFib
