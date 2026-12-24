module

public import TopComb.CechBorel.CayleyPlane.ReflectionConeActions
public import TopComb.CechBorel.QuaternionicPrime
public import TopComb.CechBorel.CayleyPlane.CayleyPlanePowers
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Cyclic groups acting on the mapping cones `X_n`

For `k ≤ n` with `n - k` even and every `p ≥ 2` the group `ℤ_p` acts orthogonally on `ℝⁿ` with fixed
space `ℝᵏ`, hence on `X_n` with fixed point set `X_k`
(`TopComb.KTheory.exists_cyclic_reflectionAction`). For `n` and `k` even and `p` odd this is an
action on a cohomology projective plane `X_n ∼_p P²(n)` with `F ∼_p P²(k)`. The space `X_4 ∼₃ ℚP²`
gives two examples for the theorems on actions of `ℤ₃` on cohomology quaternionic projective spaces
(Bredon, *Introduction to Compact Transformation Groups*, Section VII.4, pp. 390–391):

* with `F = X_0` the fixed point set has three points, so the operation `P¹` vanishes on
  `Ȟ⁴(X_4; ℤ₃)` (`TopComb.KTheory.ringPower_reflectionCone_four_eq_zero`);
* with `F = X_2 ∼₃ ℂP²` the restriction `Ȟ⁴(X_4) → Ȟ⁴(X_2)` is zero, since it factors through
  `Ȟ⁴(X_3) = 0` (`TopComb.KTheory.groupMap_reflectionHom_two_four`).
-/

@[expose] public section

noncomputable section

open Set Topology Metric Module TopComb.Cech TopComb.CechBorel
open scoped OnePoint RealInnerProductSpace

namespace TopComb.KTheory

/-! ### Rotations -/

/-- **A rotation of order `p` with a given fixed space**: for `p ≥ 2` and `k ≤ n` with `n - k` even
there is a linear isometry `L` of `ℝⁿ` with `Lᵖ = 1` whose fixed space is the image of `ℝᵏ` under a
linear isometry. -/
theorem exists_rotation {p : ℕ} (hp : 2 ≤ p) {n k : ℕ} (hk : k ≤ n) (hnk : Even (n - k)) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), L ^ p = 1 ∧
      ∃ f : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        ∀ a, L a = a ↔ a ∈ range f := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨m, hm⟩ := hnk
  let ζ : Circle := ZMod.toCircle (1 : ZMod p)
  have hζ : ζ ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hζ1 : (ζ : ℂ) ≠ 1 := fun h => by
    have h1 : ζ = 1 := Circle.ext h
    have h2 : (1 : ZMod p) = 0 :=
      ZMod.injective_toCircle (h1.trans (AddChar.map_zero_eq_one _).symm)
    have : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero h2
  let A := EuclideanSpace ℝ (Fin k)
  let C := PiLp 2 fun _ : Fin m => ℂ
  let E := WithLp 2 (A × C)
  let M : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ A)
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ => rotation ζ)
  have hM (j : ℕ) (a : A) (b : C) : (M ^ j) (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (a, WithLp.toLp 2 fun i => (ζ : ℂ) ^ j * b i) := by
    induction j with
    | zero =>
      refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      change b i = (ζ : ℂ) ^ 0 * b i
      rw [pow_zero, one_mul]
    | succ j ih =>
      rw [pow_succ']
      refine (congrArg M ih).trans (WithLp.ofLp_injective 2 (Prod.ext rfl
        (WithLp.ofLp_injective 2 (funext fun i => ?_))))
      change (ζ : ℂ) * ((ζ : ℂ) ^ j * b i) = (ζ : ℂ) ^ (j + 1) * b i
      rw [pow_succ', mul_assoc]
  have hE : finrank ℝ E = n := by
    rw [(WithLp.linearEquiv 2 ℝ (A × C)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      (WithLp.linearEquiv 2 ℝ (Fin m → ℂ)).finrank_eq, finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    omega
  let e := ((stdOrthonormalBasis ℝ E).reindex (finCongr hE)).repr
  let ι : A →ₗᵢ[ℝ] E :=
    { toFun := fun a => WithLp.toLp 2 (a, 0)
      map_add' := fun a b => WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun r a => WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm)
      norm_map' := fun a => by
        change ‖(WithLp.toLp 2 (a, 0) : E)‖ = ‖a‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp }
  let Φ : (E ≃ₗᵢ[ℝ] E) → (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun T => (e.symm.trans T).trans e
  have hΦ (j : ℕ) : Φ M ^ j = Φ (M ^ j) := by
    induction j with
    | zero => exact LinearIsometryEquiv.ext fun x => (e.apply_symm_apply x).symm
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      refine LinearIsometryEquiv.ext fun x => ?_
      change e ((M ^ j) (e.symm (e (M (e.symm x))))) = e ((M ^ j) (M (e.symm x)))
      rw [e.symm_apply_apply]
  refine ⟨Φ M, ?_, e.toLinearIsometry.comp ι, fun a => ?_⟩
  · have hMp : M ^ p = 1 := LinearIsometryEquiv.ext fun x => by
      refine (hM p x.fst x.snd).trans (WithLp.ofLp_injective 2 (Prod.ext rfl
        (WithLp.ofLp_injective 2 (funext fun i => ?_))))
      change (ζ : ℂ) ^ p * x.snd i = x.snd i
      rw [← Circle.coe_pow, hζ, Circle.coe_one, one_mul]
    rw [hΦ, hMp]
    exact LinearIsometryEquiv.ext fun x => e.apply_symm_apply x
  · have h1 : Φ M a = a ↔ M (e.symm a) = e.symm a :=
      ⟨fun h => (e.symm_apply_apply _).symm.trans (congrArg e.symm h),
        fun h => (congrArg e h).trans (e.apply_symm_apply a)⟩
    rw [h1]
    constructor
    · intro h
      refine ⟨(e.symm a).fst, (congrArg e ?_).trans (e.apply_symm_apply a)⟩
      refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      have h2 : (ζ : ℂ) * (e.symm a).snd i = (e.symm a).snd i :=
        congrArg (fun z : E => z.snd i) h
      have h3 : ((ζ : ℂ) - 1) * (e.symm a).snd i = 0 := by rw [sub_mul, h2, one_mul, sub_self]
      exact ((mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hζ1)).symm
    · rintro ⟨b, rfl⟩
      change M (e.symm (e (ι b))) = e.symm (e (ι b))
      rw [e.symm_apply_apply]
      refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      exact mul_zero (ζ : ℂ)

/-- **Actions of `ℤ_p` on `X_n` with `F = X_k`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 390): for `p ≥ 2` and `k ≤ n` with `n - k` even there is an orthogonal
representation of `ℤ_p` on `ℝⁿ` for which the fixed point set in `X_n` is the image of `X_k` under
the embedding given by a linear isometry `f : ℝᵏ → ℝⁿ`. -/
theorem exists_cyclic_reflectionAction {p : ℕ} (hp : 2 ≤ p) {n k : ℕ} (hk : k ≤ n)
    (hnk : Even (n - k)) :
    ∃ (σ : Multiplicative (ZMod p) →*
        (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
      (f : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ a, (∀ g, σ g a = a) ↔ a ∈ range f := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨L, hL, f, hf⟩ := exists_rotation hp hk hnk
  exact ⟨cyclicHom L hL, f, fun a => (cyclicHom_fixed_iff L hL a).trans (hf a)⟩

/-! ### Three fixed points on `X_4` -/

theorem isCohomologyProjectiveSpace_reflectionCone_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    IsCohomologyProjectiveSpace (ZMod p) (ReflectionCone (EuclideanSpace ℝ (Fin n))) 2 n :=
  isCohomologyProjectiveSpace_reflectionCone (isUnit_two_zmod hp) hn hn0

/-- The fixed point set `X_0` consists of three points. -/
theorem card_fixedPoints_reflectionAction {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*} [Group G] (σ : G →* (V ≃ₗᵢ[ℝ] V))
    (hσ : ∀ a, (∀ g, σ g a = a) → a = 0) :
    letI := (reflectionAction σ).mulAction
    Nat.card (MulAction.fixedPoints G (ReflectionCone V)) = 3 ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints G (ReflectionCone V))) = 3 := by
  let := (reflectionAction σ).mulAction
  let z : EuclideanSpace ℝ (Fin 0) →ₗᵢ[ℝ] V := ⟨0, fun x => by
    rw [Subsingleton.elim x 0, map_zero, norm_zero, norm_zero]⟩
  let e := reflectionFixedPoints σ z fun a =>
    ⟨fun h => ⟨0, (map_zero z).trans (hσ a h).symm⟩, by
      rintro ⟨b, rfl⟩ g
      rw [Subsingleton.elim b 0, map_zero, map_zero]⟩
  have h1 : Nat.card (MulAction.fixedPoints G (ReflectionCone V)) = 3 :=
    (Nat.card_congr e.toEquiv).symm.trans card_reflectionCone_of_subsingleton
  have : Finite (MulAction.fixedPoints G (ReflectionCone V)) :=
    Nat.finite_of_card_ne_zero (by rw [h1]; decide)
  refine ⟨h1, Eq.trans (Nat.card_congr (Equiv.ofBijective ConnectedComponents.mk
    ⟨fun x y h => ?_, ConnectedComponents.surjective_coe⟩)).symm h1⟩
  have h2 := ConnectedComponents.coe_eq_coe'.1 h
  rwa [connectedComponent_eq_singleton, mem_singleton_iff] at h2

/-- **`P¹ = 0` on `Ȟ⁴(X_4; ℤ₃)`** (Bredon, *Introduction to Compact Transformation Groups*,
Section VII.4, p. 390). The group `ℤ₃` acts on `X_4 ∼₃ ℚP²` with three fixed points; if `P¹` were
not zero, there would be at most two components. -/
theorem ringPower_reflectionCone_four_eq_zero
    (x : CohomologyGroup (ZMod 3) (ReflectionCone (EuclideanSpace ℝ (Fin 4))) 4) :
    Cech.ringPower 1
      (DirectSum.of (CohomologyGroup (ZMod 3) (ReflectionCone (EuclideanSpace ℝ (Fin 4)))) 4 x) =
        0 := by
  by_contra hx
  have hP : IsCohomologyProjectiveSpace (ZMod 3) (ReflectionCone (EuclideanSpace ℝ (Fin 4))) 2 4 :=
    isCohomologyProjectiveSpace_reflectionCone_zmod (by decide) (by decide) (by decide)
  obtain ⟨σ, f, hσ⟩ := exists_cyclic_reflectionAction (p := 3) (n := 4) (k := 0) (by decide)
    (by decide) (by decide)
  let := (reflectionAction σ).mulAction
  have := (reflectionAction σ).continuousConstSMul
  have h3 := (card_fixedPoints_reflectionAction σ fun a ha => by
    obtain ⟨b, rfl⟩ := (hσ a).1 ha
    rw [Subsingleton.elim b 0, map_zero]).2
  obtain ⟨a, ha⟩ := hP
  have hG : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  have key : ∀ c : ZMod 3, c ≠ 0 → Cech.ringPower 1 (DirectSum.of (CohomologyGroup (ZMod 3)
      (ReflectionCone (EuclideanSpace ℝ (Fin 4)))) 4 a) =
        c • DirectSum.of (CohomologyGroup (ZMod 3)
          (ReflectionCone (EuclideanSpace ℝ (Fin 4)))) 4 a ^ 2 → False := fun c hc H => by
    have h4 := (card_components_le_of_generator (by decide) hG finitistic_of_compactSpace ha hc
      H).2
    rw [h3] at h4
    exact absurd h4 (by decide)
  exact (ringPower_eq_two_smul le_rfl ha ⟨x, hx⟩).elim (key 2 (by decide)) (key (-2) (by decide))

/-! ### The restriction to `X_2` -/

/-- `Ȟ⁴(X_3; R) = 0`. -/
theorem subsingleton_group_reflectionCone_three {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hV : finrank ℝ V = 3) (R : Type) [CommRing R] :
    Subsingleton (CohomologyGroup R (ReflectionCone V) 4) := by
  have h := (hasHopfRing_reflectionCone_odd (R := R) (n := 3) (by decide) (by decide)).2.1 4
    (by decide) (by decide) (by decide)
  let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V :=
    ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr.symm
  exact (bijective_groupMap_homeomorph (R := R) (reflectionConeCongr e) 4).1.subsingleton

/-- A map `X_U → X_W → X_V` with `dim W = 3` induces zero on `Ȟ⁴`. -/
theorem groupMap_reflectionHom_comp {U V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {R : Type} [CommRing R]
    (g : W →ₗᵢ[ℝ] V) (h : U →ₗᵢ[ℝ] W) (hW : finrank ℝ W = 3)
    (x : CohomologyGroup R (ReflectionCone V) 4) :
    groupMap (R := R) (HopfSpace.map (reflectionHom (g.comp h))).continuous 4 x = 0 := by
  have := subsingleton_group_reflectionCone_three hW R
  have hc (x : ReflectionCone U) : HopfSpace.map (reflectionHom g)
      (HopfSpace.map (reflectionHom h) x) = HopfSpace.map (reflectionHom (g.comp h)) x :=
    HopfSpace.ext (Option.map_map _ _ x.1.1) rfl
  refine (relPull_relPull (R := R) (A := ∅) (B := ∅) (C := ∅)
    (HopfSpace.map (reflectionHom h)).continuous (HopfSpace.map (reflectionHom g)).continuous
    (HopfSpace.map (reflectionHom (g.comp h))).continuous hc (empty_subset _) (empty_subset _)
    (empty_subset _) x).symm.trans ?_
  exact (congrArg _ (Subsingleton.elim _ 0)).trans (map_zero _)

/-- **The restriction `Ȟ⁴(X_4) → Ȟ⁴(X_2)` is zero** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 391): for a linear isometry `f : ℝ² → V` with `dim V > 2`, for example
`V = ℝ⁴`, the induced embedding `X_2 → X_V` factors through `X_3`, and `Ȟ⁴(X_3; R) = 0`. -/
theorem groupMap_reflectionHom_two_four {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : 2 < finrank ℝ V) (f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] V)
    (R : Type) [CommRing R] (x : CohomologyGroup R (ReflectionCone V) 4) :
    groupMap (R := R) (HopfSpace.map (reflectionHom f)).continuous 4 x = 0 := by
  let A := EuclideanSpace ℝ (Fin 2)
  let W := LinearMap.range f.toLinearMap
  have hW : finrank ℝ W = 2 :=
    (LinearMap.finrank_range_of_inj f.injective).trans finrank_euclideanSpace_fin
  have hW' : 0 < finrank ℝ Wᗮ := by
    have := W.finrank_add_finrank_orthogonal
    omega
  have : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) hW'
  obtain ⟨v, hv⟩ := exists_norm_eq Wᗮ (zero_le_one (α := ℝ))
  have hv1 : ‖(v : V)‖ = 1 := hv
  have hv2 : ∀ a, ⟪f a, (v : V)⟫ = 0 := fun a => v.2 _ ⟨a, rfl⟩
  let E := WithLp 2 (A × ℝ)
  let g : E →ₗᵢ[ℝ] V :=
    { toFun := fun w => f w.fst + w.snd • (v : V)
      map_add' := fun a b => by
        change f (a.fst + b.fst) + (a.snd + b.snd) • (v : V) = _
        rw [map_add, add_smul]
        abel
      map_smul' := fun r a => by
        change f (r • a.fst) + (r * a.snd) • (v : V) = r • (f a.fst + a.snd • (v : V))
        rw [map_smul, smul_add, smul_smul]
      norm_map' := fun w => by
        change ‖f w.fst + w.snd • (v : V)‖ = ‖w‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
          norm_add_sq_real, inner_smul_right, hv2, f.norm_map, norm_smul, hv1]
        ring }
  let h : A →ₗᵢ[ℝ] E :=
    { toFun := fun a => WithLp.toLp 2 (a, 0)
      map_add' := fun a b => WithLp.ofLp_injective 2 (Prod.ext rfl (add_zero _).symm)
      map_smul' := fun r a => WithLp.ofLp_injective 2 (Prod.ext rfl (smul_zero _).symm)
      norm_map' := fun a => by
        change ‖(WithLp.toLp 2 (a, 0) : E)‖ = ‖a‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        simp }
  have hgh : f = g.comp h := LinearIsometry.ext fun a => by
    change f a = f a + (0 : ℝ) • (v : V)
    rw [zero_smul, add_zero]
  have hE : finrank ℝ E = 3 := by
    rw [(WithLp.linearEquiv 2 ℝ (A × ℝ)).finrank_eq, finrank_prod, finrank_euclideanSpace_fin,
      finrank_self]
  have key : ∀ f' : A →ₗᵢ[ℝ] V, f' = f →
      groupMap (R := R) (HopfSpace.map (reflectionHom f')).continuous 4 x = 0 →
        groupMap (R := R) (HopfSpace.map (reflectionHom f)).continuous 4 x = 0 := by
    rintro _ rfl h
    exact h
  exact key _ hgh.symm (groupMap_reflectionHom_comp g h hE x)

/-- **The restriction `Ȟ⁴(X_4) → Ȟ⁴(F)` for `F = X_2` is zero** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 391): if `G` acts orthogonally on `V`, `dim V > 2`, and
the isometry `f : ℝ² → V` identifies `ℝ²` with the fixed space, then the inclusion of the fixed
point set of `G` in `X_V` induces zero on `Ȟ⁴( - ; R)`. -/
theorem groupMap_fixedPoints_reflectionAction_eq_zero {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : Type*} [Group G] (hV : 2 < finrank ℝ V)
    (σ : G →* (V ≃ₗᵢ[ℝ] V)) (f : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] V)
    (hf : ∀ a, (∀ g, σ g a = a) ↔ a ∈ range f) (R : Type) [CommRing R] :
    letI := (reflectionAction σ).mulAction
    ∀ x : CohomologyGroup R (ReflectionCone V) 4, groupMap (R := R) (continuous_subtype_val :
      Continuous (Subtype.val : MulAction.fixedPoints G (ReflectionCone V) → _)) 4 x = 0 := by
  let := (reflectionAction σ).mulAction
  intro x
  let e := reflectionFixedPoints σ f hf
  refine (bijective_groupMap_homeomorph (R := R) e 4).1 ?_
  rw [map_zero]
  exact (relPull_relPull (R := R) (A := ∅) (B := ∅) (C := ∅) e.continuous continuous_subtype_val
    (HopfSpace.map (reflectionHom f)).continuous (fun _ => rfl) (empty_subset _) (empty_subset _)
    (empty_subset _) x).trans (groupMap_reflectionHom_two_four hV f R x)

/-- **An action of `ℤ₃` on `X_4 ∼₃ ℚP²` with three fixed points** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 390). -/
theorem exists_action_reflectionCone_four_zero :
    ∃ (_ : MulAction (Multiplicative (ZMod 3)) (ReflectionCone (EuclideanSpace ℝ (Fin 4))))
      (_ : ContinuousConstSMul (Multiplicative (ZMod 3))
        (ReflectionCone (EuclideanSpace ℝ (Fin 4)))),
      Nat.card (MulAction.fixedPoints (Multiplicative (ZMod 3))
        (ReflectionCone (EuclideanSpace ℝ (Fin 4)))) = 3 ∧
      Nat.card (ConnectedComponents (MulAction.fixedPoints (Multiplicative (ZMod 3))
        (ReflectionCone (EuclideanSpace ℝ (Fin 4))))) = 3 := by
  obtain ⟨σ, f, hσ⟩ := exists_cyclic_reflectionAction (p := 3) (n := 4) (k := 0) (by decide)
    (by decide) (by decide)
  refine ⟨(reflectionAction σ).mulAction, (reflectionAction σ).continuousConstSMul,
    card_fixedPoints_reflectionAction σ fun a ha => ?_⟩
  obtain ⟨b, rfl⟩ := (hσ a).1 ha
  rw [Subsingleton.elim b 0, map_zero]

/-- Let `Y ⊆ X` be a subspace with `Y ∼₃ ℂP²`, for which the restriction `Ȟ⁴(X; ℤ₃) → Ȟ⁴(Y; ℤ₃)` is
zero. Then `Y` has one component `F₀`, `F₀ ∼₃ ℂP²`, and the restriction `Ȟ⁴(X; ℤ₃) → Ȟ⁴(F₀; ℤ₃)` is
zero and not bijective. -/
theorem restriction_component_eq_zero {X : Type} [TopologicalSpace X] {Y : Set X}
    (hF : IsCohomologyProjectiveSpace (ZMod 3) Y 2 2)
    (h : ∀ x, groupMap (R := ZMod 3) (continuous_subtype_val : Continuous (Subtype.val : Y → X)) 4
      x = 0) (F₀ : ConnectedComponents Y) :
    IsCohomologyProjectiveSpace (ZMod 3) (componentSet F₀) 2 2 ∧
      (∀ x, groupMap (R := ZMod 3) (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : Y → X) ∘ (Subtype.val : componentSet F₀ → Y))) 4 x = 0) ∧
      ¬ Function.Bijective (groupMap (R := ZMod 3)
        (continuous_subtype_val.comp continuous_subtype_val : Continuous
          ((Subtype.val : Y → X) ∘ (Subtype.val : componentSet F₀ → Y))) 4) := by
  have := connectedSpace_of_projective (by decide) hF
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe F₀
  have hu : componentSet (ConnectedComponents.mk y) = univ :=
    componentSet_eq_of_isClopen isClopen_univ isPreconnected_univ (mem_univ y)
  have hF₀ : IsCohomologyProjectiveSpace (ZMod 3) (componentSet (ConnectedComponents.mk y)) 2 2 :=
    hF.of_homeomorph ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))
  have h0 (x : CohomologyGroup (ZMod 3) X 4) :
      groupMap (R := ZMod 3) (continuous_subtype_val.comp continuous_subtype_val : Continuous
        ((Subtype.val : Y → X) ∘
          (Subtype.val : componentSet (ConnectedComponents.mk y) → Y))) 4 x = 0 :=
    (groupMap_comp (R := ZMod 3) continuous_subtype_val continuous_subtype_val _ x).trans
      ((congrArg _ (h x)).trans (map_zero _))
  refine ⟨hF₀, h0, fun hb => ?_⟩
  obtain ⟨a, ha⟩ := hF₀
  obtain ⟨x, hx⟩ := hb.2 (ringCup (rfl : 2 + 2 = 4) a a)
  have h1 : ringCup (rfl : 2 + 2 = 4) a a = 0 := hx.symm.trans (h0 x)
  exact generator_pow_ne_zero ha le_rfl ((pow_two _).trans
    ((of_mul_of_eq (rfl : 2 + 2 = 4) a a).trans ((congrArg _ h1).trans (map_zero _))))

/-- **An action of `ℤ₃` on `X_4 ∼₃ ℚP²` with `F = X_2 ∼₃ ℂP²`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, pp. 390–391): for every component `F₀` of the fixed point set
(there is one) `F₀ ∼₃ ℂP²`, and the restriction `Ȟ⁴(X_4; ℤ₃) → Ȟ⁴(F₀; ℤ₃)` is zero and not
bijective. -/
theorem exists_action_reflectionCone_four_two :
    ∃ (_ : MulAction (Multiplicative (ZMod 3)) (ReflectionCone (EuclideanSpace ℝ (Fin 4))))
      (_ : ContinuousConstSMul (Multiplicative (ZMod 3))
        (ReflectionCone (EuclideanSpace ℝ (Fin 4)))),
      Nonempty (ReflectionCone (EuclideanSpace ℝ (Fin 2)) ≃ₜ
        MulAction.fixedPoints (Multiplicative (ZMod 3))
          (ReflectionCone (EuclideanSpace ℝ (Fin 4)))) ∧
      ∀ F₀ : ConnectedComponents (MulAction.fixedPoints (Multiplicative (ZMod 3))
          (ReflectionCone (EuclideanSpace ℝ (Fin 4)))),
        IsCohomologyProjectiveSpace (ZMod 3) (componentSet F₀) 2 2 ∧
        (∀ x, groupMap (R := ZMod 3)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : MulAction.fixedPoints (Multiplicative (ZMod 3))
              (ReflectionCone (EuclideanSpace ℝ (Fin 4))) → _) ∘
                (Subtype.val : componentSet F₀ → _))) 4 x = 0) ∧
        ¬ Function.Bijective (groupMap (R := ZMod 3)
          (continuous_subtype_val.comp continuous_subtype_val : Continuous
            ((Subtype.val : MulAction.fixedPoints (Multiplicative (ZMod 3))
              (ReflectionCone (EuclideanSpace ℝ (Fin 4))) → _) ∘
                (Subtype.val : componentSet F₀ → _))) 4) := by
  obtain ⟨σ, f, hσ⟩ := exists_cyclic_reflectionAction (p := 3) (n := 4) (k := 2) (by decide)
    (by decide) (by decide)
  let := (reflectionAction σ).mulAction
  refine ⟨(reflectionAction σ).mulAction, (reflectionAction σ).continuousConstSMul,
    ⟨reflectionFixedPoints σ f hσ⟩, fun F₀ => ?_⟩
  have h2 : IsCohomologyProjectiveSpace (ZMod 3)
      (ReflectionCone (EuclideanSpace ℝ (Fin 2))) 2 2 :=
    isCohomologyProjectiveSpace_reflectionCone_zmod (by decide) (by decide) (by decide)
  refine restriction_component_eq_zero
    (h2.of_homeomorph (reflectionFixedPoints σ f hσ).symm) (fun x => ?_) F₀
  refine groupMap_fixedPoints_reflectionAction_eq_zero ?_ σ f hσ _ x
  rw [finrank_euclideanSpace_fin]
  decide

end TopComb.KTheory
