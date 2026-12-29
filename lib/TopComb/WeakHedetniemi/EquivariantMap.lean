module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import TopComb.AKS.Model
public import TopComb.BorsukUlam
public import TopComb.Index.FreeActionJoin
public import TopComb.SegmentDivision.PushMapSphere

/-!
# Maps of free cyclic spaces to the 3-sphere that are almost antipodal

Let `p` be an odd number and let the isometry `g` of `ℝ² × ℝ²` be the product of `-1` and the
rotation by `(p - 1) π / p`. It has order `2 p`, and for large `p` it is close to the antipodal map.

* `twistModel`, `twist`: the isometry `g` on `ℂ × ℂ` and on `ℝ⁴`;
* `norm_twist_add_le`: `‖g y + y‖ ≤ (π / p) ‖y‖`;
* `exists_nullhomotopic_commuting_twist`: the unit sphere of `ℝ⁴` has a null-homotopic self-map that
  commutes with `g`;
* `exists_map_commuting_of_nullhomotopic`: let `γ` be a continuous self-map of a compact Hausdorff
  space `X` such that all orbits have `n` points, and let `a` be a homeomorphism of `Y` with
  `a ^ n = 1`. If some null-homotopic self-map of `Y` commutes with `a`, then there is a continuous
  map `F : X → Y` with `F ∘ γ = a ∘ F`;
* `exists_map_commuting_twist`, `exists_map_dist`: if all orbits of `γ` have `2 p` points, then
  there is a continuous map `F : X → S³` with `F ∘ γ = g ∘ F`, in particular the distance of
  `F (γ x)` and `F x` is at least `2 - π / p`;
* `exists_map_prod_dist`: the case of the product of a free involution and a free map of prime
  order `p`.

The null-homotopic map is a push map (`TopComb.PushData`). The points are the two points `±1` of the
first circle with multiplicity `(p - 1) / 2` and the `p`-th roots of unity in the second circle with
multiplicity `-1`, so the degree is `1 + 2 (p - 1) / 2 - p = 0`. The subspaces are the tangent lines
of the circles.

The maps are used for products of Borsuk graphs in the counterexamples to the weak Hedetniemi
conjecture of S. Raanes, arXiv:2608.07818, with a sphere of dimension `3` as the target.
-/

@[expose] public section

noncomputable section

open Finset Metric Function

namespace TopComb.WeakHedetniemi

open Examples

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-! ## The isometry -/

/-- The space `ℂ × ℂ` with the Euclidean norm. -/
abbrev Model : Type := WithLp 2 (ℂ × ℂ)

theorem model_ext {x y : Model} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

theorem finrank_model : Module.finrank ℝ Model = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod,
    Complex.finrank_real_complex]

/-- The number `(p - 1) / 2` modulo `p`. -/
def halfStep (p : ℕ) : ZMod p := (((p - 1) / 2 : ℕ) : ZMod p)

/-- The isometry of `ℂ × ℂ` that is `-1` on the first factor and, for odd `p`, the rotation by
`(p - 1) π / p` on the second factor. -/
def twistModel (p : ℕ) [NeZero p] : Model ≃ₗᵢ[ℝ] Model :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (rotation (ZMod.toCircle (halfStep p)))

theorem twistModel_apply (p : ℕ) [NeZero p] (x : Model) :
    twistModel p x = WithLp.toLp 2 (-x.fst, (ZMod.toCircle (halfStep p) : ℂ) * x.snd) := rfl

theorem norm_toCircle_halfStep_add_one_le {p : ℕ} [NeZero p] (hp : Odd p) :
    ‖(ZMod.toCircle (halfStep p) : ℂ) + 1‖ ≤ Real.pi / p := by
  obtain ⟨m, rfl⟩ := hp
  have hm : ((2 * m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m))
  have h₁ : (ZMod.toCircle (halfStep (2 * m + 1)) : ℂ) =
      -Complex.exp (Complex.I * ((-(Real.pi / (2 * m + 1 : ℕ)) : ℝ) : ℂ)) := by
    rw [halfStep, ZMod.toCircle_natCast, ← neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add,
      show (2 * m + 1 - 1) / 2 = m by omega]
    congr 1
    push_cast at hm ⊢
    field_simp
    ring
  rw [h₁, show ∀ z : ℂ, -z + 1 = -(z - 1) by intro z; ring, norm_neg]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_neg, Real.norm_of_nonneg (by positivity)]

theorem norm_twistModel_add_le {p : ℕ} [NeZero p] (hp : Odd p) (y : Model) :
    ‖twistModel p y + y‖ ≤ Real.pi / p * ‖y‖ := by
  have h₁ : twistModel p y + y =
      WithLp.toLp 2 (0, ((ZMod.toCircle (halfStep p) : ℂ) + 1) * y.snd) := by
    rw [twistModel_apply]
    refine model_ext ?_ ?_ <;> simp [add_mul]
  rw [h₁, WithLp.norm_toLp_snd, norm_mul]
  exact mul_le_mul (norm_toCircle_halfStep_add_one_le hp) (WithLp.norm_snd_le _ y) (norm_nonneg _)
    (by positivity)

theorem twistModel_iterate (p : ℕ) [NeZero p] (n : ℕ) (x : Model) :
    (twistModel p)^[n] x =
      WithLp.toLp 2 ((-1) ^ n * x.fst, (ZMod.toCircle (n • halfStep p) : ℂ) * x.snd) := by
  induction n with
  | zero => refine model_ext ?_ ?_ <;> simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, twistModel_apply, succ_nsmul', AddChar.map_add_eq_mul]
    refine model_ext ?_ ?_ <;> simp [pow_succ, mul_assoc]

theorem twistModel_iterate_two_mul (p : ℕ) [NeZero p] (x : Model) :
    (twistModel p)^[2 * p] x = x := by
  rw [twistModel_iterate, mul_smul, nsmul_eq_mul p, CharP.cast_eq_zero, zero_mul, smul_zero]
  refine model_ext ?_ ?_ <;> simp

/-! ## The push map -/

/-- The unit vectors: the two points `±1` of the first circle and the `p`-th roots of unity in the
second circle. -/
def twistPt (p : ℕ) [NeZero p] : ℤˣ ⊕ ZMod p → Model
  | .inl ε => WithLp.toLp 2 (((ε : ℤ) : ℂ), 0)
  | .inr k => WithLp.toLp 2 (0, (ZMod.toCircle k : ℂ))

/-- The tangent vectors of the circles at the points `twistPt p i`. -/
def twistTangent (p : ℕ) [NeZero p] : ℤˣ ⊕ ZMod p → Model
  | .inl ε => WithLp.toLp 2 (Complex.I * ((ε : ℤ) : ℂ), 0)
  | .inr k => WithLp.toLp 2 (0, Complex.I * (ZMod.toCircle k : ℂ))

/-- The permutation of the points by the isometry. -/
def twistPerm (p : ℕ) : Equiv.Perm (ℤˣ ⊕ ZMod p) :=
  Equiv.sumCongr (Equiv.mulLeft (-1)) (Equiv.addLeft (halfStep p))

/-- The data of the push map: the multiplicities are `(p - 1) / 2` in the first circle and `-1` in
the second circle. -/
def twistData (p : ℕ) [NeZero p] (L K : ℝ) : PushData Model (ℤˣ ⊕ ZMod p) where
  pt := twistPt p
  space i := ℝ ∙ twistTangent p i
  mult := Sum.elim (fun _ => (((p - 1) / 2 : ℕ) : ℤ)) fun _ => -1
  speed := L
  steep := K

variable {p : ℕ} [NeZero p]

theorem twistPt_perm (i : ℤˣ ⊕ ZMod p) :
    twistPt p (twistPerm p i) = twistModel p (twistPt p i) := by
  rcases i with ε | k
  · simp [twistPerm, twistPt, twistModel_apply]
  · simp [twistPerm, twistPt, twistModel_apply, AddChar.map_add_eq_mul]

theorem twistTangent_perm (i : ℤˣ ⊕ ZMod p) :
    twistTangent p (twistPerm p i) = twistModel p (twistTangent p i) := by
  rcases i with ε | k
  · simp [twistPerm, twistTangent, twistModel_apply]
  · simp [twistPerm, twistTangent, twistModel_apply, AddChar.map_add_eq_mul, mul_left_comm]

theorem norm_twistPt (i : ℤˣ ⊕ ZMod p) : ‖twistPt p i‖ = 1 := by
  rcases i with ε | k
  · rw [twistPt, WithLp.norm_toLp_fst]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rw [twistPt, WithLp.norm_toLp_snd, Circle.norm_coe]

theorem twistTangent_ne_zero (i : ℤˣ ⊕ ZMod p) : twistTangent p i ≠ 0 := by
  rw [← norm_ne_zero_iff]
  rcases i with ε | k
  · rw [twistTangent, WithLp.norm_toLp_fst]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  · rw [twistTangent, WithLp.norm_toLp_snd, norm_mul, Circle.norm_coe]
    simp

theorem inner_twistTangent (i : ℤˣ ⊕ ZMod p) : ⟪twistTangent p i, twistPt p i⟫ = 0 := by
  rcases i with ε | k
  · simp [twistTangent, twistPt, WithLp.prod_inner_apply, Complex.inner]
  · simp [twistTangent, twistPt, WithLp.prod_inner_apply, Complex.inner]
    ring

theorem twistPt_injective : Injective (twistPt p) := by
  have h₀ (ε : ℤˣ) : ((ε : ℤ) : ℂ) ≠ 0 := by exact_mod_cast ε.ne_zero
  rintro (ε | k) (ε' | k') h
  · have h₁ : ((ε : ℤ) : ℂ) = ((ε' : ℤ) : ℂ) := congrArg WithLp.fst h
    exact congrArg _ (Units.ext (by exact_mod_cast h₁))
  · exact (h₀ ε (congrArg WithLp.fst h)).elim
  · exact (h₀ ε' (congrArg WithLp.fst h).symm).elim
  · have h₁ : (ZMod.toCircle k : ℂ) = ZMod.toCircle k' := congrArg WithLp.snd h
    exact congrArg _ (ZMod.injective_toCircle (Circle.coe_injective h₁))

/-- For suitable numbers `L` and `K` the data are admissible. -/
theorem exists_isAdmissible_twistData (p : ℕ) [NeZero p] :
    ∃ L K : ℝ, (twistData p L K).IsAdmissible := by
  obtain ⟨δ, hδ, -, hsep⟩ := AKS.exists_sep (twistPt p) twistPt_injective
  refine ⟨2 * (p + 1), 2 * (2 * (p + 1)) / δ ^ 2, (twistData p _ _).isAdmissible_of_separated
    norm_twistPt (fun i u hu => ?_) (by change (0 : ℝ) < 2 * (p + 1); positivity) (fun i => ?_) hδ
    (le_of_eq (div_mul_cancel₀ _ (pow_pos hδ 2).ne').symm) fun i j hij => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [real_inner_smul_left]
    exact mul_eq_zero_of_right _ (inner_twistTangent i)
  · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h₁ : ((twistData p (2 * (p + 1)) (2 * (2 * (p + 1)) / δ ^ 2)).mult i).natAbs ≤ p + 1 := by
      rcases i with ε | k
      · change ((((p - 1) / 2 : ℕ) : ℤ)).natAbs ≤ p + 1
        omega
      · change (-1 : ℤ).natAbs ≤ p + 1
        simp
    exact_mod_cast h₁
  · rw [← dist_eq_norm]
    exact hsep i j hij

/-- **A null-homotopic map that commutes with the isometry.** For odd `p` the unit sphere of
`ℂ × ℂ` has a null-homotopic self-map that commutes with the product of `-1` and the rotation by
`(p - 1) π / p`. -/
theorem exists_nullhomotopic_commuting_twistModel (hp : Odd p) :
    ∃ φ : C(sphere (0 : Model) 1, sphere (0 : Model) 1), φ.Nullhomotopic ∧
      ∀ x y : sphere (0 : Model) 1, y.1 = twistModel p x.1 → (φ y).1 = twistModel p (φ x).1 := by
  obtain ⟨L, K, hD⟩ := exists_isAdmissible_twistData p
  refine ⟨hD.sphereMap,
    hD.nullhomotopic_sphereMap (by rw [finrank_model]; norm_num) (fun i _ => ?_) ?_,
    fun x y hxy => ?_⟩
  · change Odd (Module.finrank ℝ (ℝ ∙ twistTangent p i))
    rw [finrank_span_singleton (twistTangent_ne_zero i)]
    exact odd_one
  · obtain ⟨m, rfl⟩ := hp
    rw [Fintype.sum_sum_type]
    simp only [twistData, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, ZMod.card,
      Fintype.card_units_int, nsmul_eq_mul]
    push_cast
    omega
  · have key : (twistData p L K).pushMap (twistModel p ((2 : ℝ) • x.1)) =
        twistModel p ((twistData p L K).pushMap ((2 : ℝ) • x.1)) := by
      refine (twistData p L K).pushMap_map (twistModel p) (twistPerm p) twistPt_perm
        (fun i => ?_) fun i _ => ?_
      · rcases i with ε | k <;> rfl
      · change ℝ ∙ twistTangent p (twistPerm p i) = _
        rw [twistTangent_perm]
        exact ((Submodule.map_span _ _).trans (by rw [Set.image_singleton]; rfl)).symm
    rw [PushData.IsAdmissible.coe_sphereMap, PushData.IsAdmissible.coe_sphereMap, hxy,
      normalizedMap, normalizedMap, ← map_smul, key, LinearIsometryEquiv.norm_map, map_smul]

/-! ## The sphere in `ℝ⁴` -/

/-- An isometry of `ℂ × ℂ` and `ℝ⁴`. -/
def modelEquiv : Model ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((stdOrthonormalBasis ℝ Model).reindex (finCongr finrank_model)).repr

/-- The isometry of `ℝ⁴` that is, for odd `p`, the product of `-1` on a plane and the rotation by
`(p - 1) π / p` on the orthogonal plane. -/
def twist (p : ℕ) [NeZero p] : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (modelEquiv.symm.trans (twistModel p)).trans modelEquiv

theorem twist_modelEquiv (x : Model) : twist p (modelEquiv x) = modelEquiv (twistModel p x) := by
  simp [twist]

/-- The isometry is close to the antipodal map. -/
theorem norm_twist_add_le (hp : Odd p) (y : EuclideanSpace ℝ (Fin 4)) :
    ‖twist p y + y‖ ≤ Real.pi / p * ‖y‖ := by
  obtain ⟨x, rfl⟩ := modelEquiv.surjective y
  rw [twist_modelEquiv, ← map_add, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact norm_twistModel_add_le hp x

theorem twist_iterate_two_mul (p : ℕ) [NeZero p] (y : EuclideanSpace ℝ (Fin 4)) :
    (twist p)^[2 * p] y = y := by
  obtain ⟨x, rfl⟩ := modelEquiv.surjective y
  have h : Semiconj modelEquiv (twistModel p) (twist p) := fun x => (twist_modelEquiv x).symm
  rw [← (h.iterate_right (2 * p)).eq, twistModel_iterate_two_mul]

/-- The isometry on the unit sphere of `ℝ⁴`. -/
def sphereTwist (p : ℕ) [NeZero p] : Sphere 3 ≃ₜ Sphere 3 where
  toFun x := ⟨twist p x.1, by simp⟩
  invFun x := ⟨(twist p).symm x.1, by simp⟩
  left_inv x := Subtype.ext ((twist p).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((twist p).apply_symm_apply x.1)
  continuous_toFun := ((twist p).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((twist p).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_sphereTwist (x : Sphere 3) : (sphereTwist p x).1 = twist p x.1 := rfl

theorem dist_sphereTwist_neg_le (hp : Odd p) (y : Sphere 3) :
    dist (sphereTwist p y) (-y) ≤ Real.pi / p := by
  have h := norm_twist_add_le hp y.1
  rw [mem_sphere_zero_iff_norm.1 y.2, mul_one] at h
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖twist p y.1 - -y.1‖ ≤ _
  rwa [sub_neg_eq_add]

/-- The distance of a point and its image is at least `2 - π / p`. -/
theorem le_dist_sphereTwist (hp : Odd p) (y : Sphere 3) :
    2 - Real.pi / p ≤ dist (sphereTwist p y) y := by
  have h₁ := dist_sphereTwist_neg_le hp y
  have h₂ := dist_triangle_left (-y) y (sphereTwist p y)
  have h₃ : dist (-y) y = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖-y.1 - y.1‖ = 2
    rw [show -y.1 - y.1 = (-2 : ℝ) • y.1 by module, norm_smul, mem_sphere_zero_iff_norm.1 y.2]
    norm_num
  linarith

theorem sphereTwist_pow (p : ℕ) [NeZero p] : sphereTwist p ^ (2 * p) = 1 := by
  have h (n : ℕ) (x : Sphere 3) : ((sphereTwist p ^ n) x).1 = (twist p)^[n] x.1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', iterate_succ_apply', ← ih]
      rfl
  ext1 x
  exact Subtype.ext ((h _ x).trans (twist_iterate_two_mul p x.1))

/-- **A null-homotopic self-map of the 3-sphere** that commutes with the product of `-1` on a plane
and the rotation by `(p - 1) π / p` on the orthogonal plane, for odd `p`. -/
theorem exists_nullhomotopic_commuting_twist (hp : Odd p) :
    ∃ f : C(Sphere 3, Sphere 3), f.Nullhomotopic ∧
      ∀ y, f (sphereTwist p y) = sphereTwist p (f y) := by
  obtain ⟨φ, hφ, h⟩ := exists_nullhomotopic_commuting_twistModel hp
  let u : C(sphere (0 : Model) 1, Sphere 3) :=
    ⟨fun x => ⟨modelEquiv x.1, by simp⟩,
      (modelEquiv.continuous.comp continuous_subtype_val).subtype_mk fun x => by simp⟩
  let v : C(Sphere 3, sphere (0 : Model) 1) :=
    ⟨fun x => ⟨modelEquiv.symm x.1, by simp⟩,
      (modelEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by simp⟩
  refine ⟨u.comp (φ.comp v), (hφ.comp_left _).comp_right _, fun y => Subtype.ext ?_⟩
  have h₁ : (v (sphereTwist p y)).1 = twistModel p (v y).1 := by
    change modelEquiv.symm (twist p y.1) = twistModel p (modelEquiv.symm y.1)
    simp [twist]
  change modelEquiv (φ (v (sphereTwist p y))).1 = twist p (modelEquiv (φ (v y)).1)
  rw [h _ _ h₁, twist_modelEquiv]

/-! ## Maps of free spaces -/

/-- Let `γ` be a continuous self-map of a compact Hausdorff space `X` such that all points have the
minimal period `n > 0`, and let `a` be a homeomorphism of `Y` with `a ^ n = 1`. If some
null-homotopic self-map of `Y` commutes with `a`, then there is a continuous map `F : X → Y` with
`F ∘ γ = a ∘ F`. This is `TopComb.exists_equivariant_map_of_free_of_nullhomotopic` for the cyclic
group of order `n`, without a group action in the statement. -/
theorem exists_map_commuting_of_nullhomotopic {n : ℕ} (hn : 0 < n) {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] {γ : X → X}
    (hγ : Continuous γ) (hper : ∀ x, minimalPeriod γ x = n) {a : Y ≃ₜ Y} (ha : a ^ n = 1)
    {f : C(Y, Y)} (hf : ∀ y, f (a y) = a (f y)) (hnull : f.Nullhomotopic) :
    ∃ F : C(X, Y), ∀ x, F (γ x) = a (F x) := by
  have hγn (x : X) : γ^[n] x = x := by
    have := iterate_minimalPeriod (f := γ) (x := x)
    rwa [hper] at this
  have hsucc : ∀ x, γ (γ^[n - 1] x) = x ∧ γ^[n - 1] (γ x) = x := fun x => by
    rw [← iterate_succ_apply' γ, ← iterate_succ_apply γ, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn]
    exact ⟨hγn x, hγn x⟩
  let c : X ≃ₜ X :=
    { toFun := γ
      invFun := γ^[n - 1]
      left_inv := fun x => (hsucc x).2
      right_inv := fun x => (hsucc x).1
      continuous_toFun := hγ
      continuous_invFun := hγ.iterate _ }
  have hc (k : ℕ) (x : X) : (c ^ k) x = γ^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', iterate_succ_apply', ← ih]; rfl
  have hcn : c ^ n = 1 := Homeomorph.ext fun x => (hc n x).trans (hγn x)
  let s : (X ≃ₜ X) × (Y ≃ₜ Y) := (c, a)
  have hs : s ^ n = 1 := Prod.ext hcn ha
  have hsfin : IsOfFinOrder s := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hs⟩
  let G := Subgroup.zpowers s
  have : Finite G := hsfin.finite_zpowers
  let _ : MulAction G X :=
    MulAction.compHom X ((MonoidHom.fst (X ≃ₜ X) (Y ≃ₜ Y)).comp G.subtype)
  let _ : MulAction G Y :=
    MulAction.compHom Y ((MonoidHom.snd (X ≃ₜ X) (Y ≃ₜ Y)).comp G.subtype)
  have : ContinuousConstSMul G X := ⟨fun g => g.1.1.continuous⟩
  have : ContinuousConstSMul G Y := ⟨fun g => g.1.2.continuous⟩
  have hmem (g : G) : ∃ k : ℕ, s ^ k = g.1 := hsfin.mem_powers_iff_mem_zpowers.2 g.2
  have hfree (g : G) (x : X) (h : g • x = x) : g = 1 := by
    obtain ⟨k, hk⟩ := hmem g
    have h₁ : γ^[k] x = x := by
      rw [← hc]
      refine Eq.trans ?_ h
      change _ = g.1.1 x
      rw [← hk]
      rfl
    obtain ⟨l, rfl⟩ : n ∣ k := by rw [← hper x]; exact IsPeriodicPt.minimalPeriod_dvd h₁
    refine Subtype.ext ?_
    rw [← hk, pow_mul, hs, one_pow]
    rfl
  have hfe (g : G) (y : Y) : f (g • y) = g • f y := by
    obtain ⟨k, hk⟩ := hmem g
    change f (g.1.2 y) = g.1.2 (f y)
    rw [← hk]
    change f ((a ^ k) y) = (a ^ k) (f y)
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      have := ih ⟨s ^ k, Subgroup.npow_mem_zpowers s k⟩ rfl
      rw [pow_succ']
      change f (a ((a ^ k) y)) = a ((a ^ k) (f y))
      rw [hf, this]
  obtain ⟨F, hF⟩ := exists_equivariant_map_of_free_of_nullhomotopic hfree f hfe hnull
  exact ⟨F, fun x => hF ⟨s, Subgroup.mem_zpowers s⟩ x⟩

/-- **Maps to the 3-sphere.** Let `p` be odd and let `γ` be a continuous self-map of a compact
Hausdorff space `X` such that all orbits have `2 p` points. Then there is a continuous map
`F : X → S³` such that `F (γ x)` is the image of `F x` under the product of `-1` on a plane and the
rotation by `(p - 1) π / p` on the orthogonal plane. -/
theorem exists_map_commuting_twist (hp : Odd p) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {γ : X → X} (hγ : Continuous γ) (hper : ∀ x, minimalPeriod γ x = 2 * p) :
    ∃ F : C(X, Sphere 3), ∀ x, (F (γ x)).val = twist p (F x).val := by
  obtain ⟨f, hnull, hf⟩ := exists_nullhomotopic_commuting_twist hp
  obtain ⟨F, hF⟩ := exists_map_commuting_of_nullhomotopic (Nat.mul_pos two_pos (NeZero.pos p)) hγ
    hper (sphereTwist_pow p) hf hnull
  exact ⟨F, fun x => congrArg Subtype.val (hF x)⟩

omit [NeZero p] in
/-- Let `p` be odd and let `γ` be a continuous self-map of a compact Hausdorff space `X` such that
all orbits have `2 p` points. Then there is a continuous map `F : X → S³` such that `F (γ x)` and
`F x` have distance at least `2 - π / p` for all `x`. -/
theorem exists_map_dist (hp : Odd p) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {γ : X → X} (hγ : Continuous γ) (hper : ∀ x, minimalPeriod γ x = 2 * p) :
    ∃ F : C(X, Sphere 3), ∀ x, 2 - Real.pi / p ≤ dist (F (γ x)) (F x) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨F, hF⟩ := exists_map_commuting_twist hp hγ hper
  refine ⟨F, fun x => ?_⟩
  have h : F (γ x) = sphereTwist p (F x) := Subtype.ext (hF x)
  rw [h]
  exact le_dist_sphereTwist hp (F x)

omit [NeZero p] in
/-- **Products of free cyclic spaces.** Let `A` and `B` be compact Hausdorff spaces with a free
involution `τ` of `A` and a free map `ω` of `B` of prime order `p ≠ 2`. Then there is a continuous
map `F : A × B → S³` such that `F (τ x, ω y)` and `F (x, y)` have distance at least `2 - π / p`. -/
theorem exists_map_prod_dist (hp : p.Prime) (hp2 : p ≠ 2) {A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace B] [CompactSpace B] [T2Space B]
    {τ : A → A} (hτ : Continuous τ) (hτ2 : ∀ x, τ (τ x) = x) (hτ0 : ∀ x, τ x ≠ x)
    {ω : B → B} (hω : Continuous ω) (hωp : ∀ y, ω^[p] y = y) (hω0 : ∀ y, ω y ≠ y) :
    ∃ F : C(A × B, Sphere 3), ∀ x y, 2 - Real.pi / p ≤ dist (F (τ x, ω y)) (F (x, y)) := by
  have := Fact.mk hp
  obtain ⟨F, hF⟩ := exists_map_dist (hp.odd_of_ne_two hp2) (hτ.prodMap hω) fun x => by
    rw [minimalPeriod_prodMap, minimalPeriod_eq_prime (p := 2) (hτ2 x.1) (hτ0 x.1),
      minimalPeriod_eq_prime (p := p) (hωp x.2) (hω0 x.2)]
    exact ((Nat.coprime_primes Nat.prime_two hp).2 hp2.symm).lcm_eq_mul
  exact ⟨F, fun x y => hF (x, y)⟩

end TopComb.WeakHedetniemi
