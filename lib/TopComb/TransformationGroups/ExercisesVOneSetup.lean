module

public import TopComb.TransformationGroups.SecondClassificationTheoremCircle
public import TopComb.TransformationGroups.HalfTurnExhaust
public import TopComb.TransformationGroups.TrivialPrincipalBundle

/-!
# Exercise V.1: the solid torus `D³ × S¹` and the sections of `η|B₁`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.1
(p. 293). Let `G = O(n)`, `K = O(n - 1)` and `H = O(n - 2)` (`n ≥ 2`,
`TopComb.orthogonalStabilizer`), so that `N = N(H)/H ≈ O(2)` acts on the plane of `e₀, e₁`, and
`S = [N(H) ∩ N(K)]/H ≈ O(1) × O(1)`.

* `TopComb.solidTorusCollar`: the collar `((y, z), t) ↦ ((1 - t/4) y, z)` of the boundary
  `B = S² × S¹` of `X = D³ × S¹`, with `X₁ = {(y, z) : ‖y‖ ≤ 3/4}`;
* `TopComb.solidTorusOrbitType n`: the orbit structure with value `O(n)/O(n - 1)` on `S² × S¹` and
  `O(n)/O(n - 2)` on the interior;
* `TopComb.circleRotation`: the rotation by `w ∈ S¹` in the plane of `e₀, e₁`, an element of
  `N(H)`, and `TopComb.planeLineCoord`: the map `N ⧸ S → S¹`, `[m] ↦ (m e₀)²` (in complex
  coordinates of the plane of `e₀, e₁`);
* `TopComb.infinite_sectionClasses_solidTorus`: for the trivial regular bundle the set
  `π₀Γ(η|B₁)` of Theorem V.6.1 is infinite. By Theorem V.6.1 it is `[B, N ⧸ S] = [S² × S¹, S¹]`;
  the maps `(y, z) ↦ [R(z^d)]` (`R` the rotation) have `planeLineCoord`-degree `2d` along `y₀ × S¹`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### The solid torus and its collar -/

section SolidTorus

/-- **The solid torus `D³ × S¹`.** -/
abbrev SolidTorus : Type := closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

/-- **The boundary `S² × S¹` of the solid torus.** -/
abbrev SolidTorusBoundary : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle

theorem solidCollar_norm_le (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : Icc (0 : ℝ) 2) :
    (1 - (t : ℝ) / 4) • (y : EuclideanSpace ℝ (Fin 3)) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs,
    abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

theorem norm_solidCollar (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : Icc (0 : ℝ) 2) :
    ‖(1 - (t : ℝ) / 4) • (y : EuclideanSpace ℝ (Fin 3))‖ = 1 - (t : ℝ) / 4 := by
  rw [norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs, abs_of_nonneg]
  linarith [t.2.2]

/-- The collar map `((y, z), t) ↦ ((1 - t/4) y, z)`. -/
def solidCollarMap : C(SolidTorusBoundary × Icc (0 : ℝ) 2, SolidTorus) :=
  ⟨fun p => (⟨(1 - (p.2 : ℝ) / 4) • (p.1.1 : EuclideanSpace ℝ (Fin 3)),
      solidCollar_norm_le p.1.1 p.2⟩, p.1.2),
    (((continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const _)).smul
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _).prodMk
      (continuous_snd.comp continuous_fst)⟩

theorem solidCollarMap_apply (p : SolidTorusBoundary × Icc (0 : ℝ) 2) :
    solidCollarMap p = (⟨(1 - (p.2 : ℝ) / 4) • (p.1.1 : EuclideanSpace ℝ (Fin 3)),
      solidCollar_norm_le p.1.1 p.2⟩, p.1.2) :=
  rfl

theorem norm_solidCollarMap (p : SolidTorusBoundary × Icc (0 : ℝ) 2) :
    ‖((solidCollarMap p).1 : EuclideanSpace ℝ (Fin 3))‖ = 1 - (p.2 : ℝ) / 4 :=
  norm_solidCollar p.1.1 p.2

theorem injective_solidCollarMap : Injective solidCollarMap := by
  rintro ⟨⟨y, z⟩, t⟩ ⟨⟨y', z'⟩, t'⟩ h
  have hn := congrArg (fun x : SolidTorus => ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖) h
  simp only [norm_solidCollarMap] at hn
  have ht : t = t' := Subtype.ext (by linarith)
  subst ht
  have h1 := congrArg (fun x : SolidTorus => (x.1 : EuclideanSpace ℝ (Fin 3))) h
  have h2 := congrArg Prod.snd h
  simp only [solidCollarMap_apply] at h1 h2
  have hne : (1 - (t : ℝ) / 4) ≠ 0 := by linarith [t.2.2]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨⟨Subtype.ext (smul_right_injective _ hne h1), h2⟩, rfl⟩

/-- The points of `D³ × S¹` with `‖y‖ > r` are the collar points `((1 - t/4) y', z)` with
`1 - t/4 > r`. -/
theorem exists_solidCollarMap_eq {x : SolidTorus} {r : ℝ} (hr : 1 / 2 ≤ r)
    (hx : r < ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖) :
    ∃ p : SolidTorusBoundary × Icc (0 : ℝ) 2, (p.2 : ℝ) < 4 * (1 - r) ∧ solidCollarMap p = x := by
  set v := (x.1 : EuclideanSpace ℝ (Fin 3))
  have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
  have hv0 : 0 < ‖v‖ := by linarith
  refine ⟨((⟨‖v‖⁻¹ • v, ?_⟩, x.2), ⟨4 * (1 - ‖v‖), by linarith, by linarith⟩), by
    simp only; linarith, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv0.ne']
  · refine Prod.ext (Subtype.ext ?_) rfl
    simp only [solidCollarMap_apply]
    rw [smul_smul]
    have : (1 - 4 * (1 - ‖v‖) / 4) * ‖v‖⁻¹ = 1 := by
      field_simp
      ring
    rw [this, one_smul]

theorem image_solidCollarMap_lt {s : ℝ} (hs : s ≤ 2) :
    solidCollarMap '' {p | (p.2 : ℝ) < s} =
      {x | 1 - s / 4 < ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖} := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    change 1 - s / 4 < ‖((solidCollarMap p).1 : EuclideanSpace ℝ (Fin 3))‖
    rw [norm_solidCollarMap]
    have : (p.2 : ℝ) < s := hp
    linarith
  · intro hx
    obtain ⟨p, hp, rfl⟩ := exists_solidCollarMap_eq (r := 1 - s / 4) (by linarith) hx
    exact ⟨p, by change (p.2 : ℝ) < s; linarith, rfl⟩

/-- **The collar of `S² × S¹` in `D³ × S¹`**: `((y, z), t) ↦ ((1 - t/4) y, z)`. -/
def solidTorusCollar : BoundaryCollar SolidTorusBoundary SolidTorus where
  toFun := solidCollarMap
  isClosedEmbedding := solidCollarMap.continuous.isClosedEmbedding injective_solidCollarMap
  isOpen_image_lt := by
    rw [image_solidCollarMap_lt le_rfl]
    exact isOpen_lt continuous_const
      (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))

theorem solidTorusCollar_onI (b : SolidTorusBoundary) (t : unitInterval) :
    solidTorusCollar.onI (b, t) = (⟨(1 - (t : ℝ) / 4) • (b.1 : EuclideanSpace ℝ (Fin 3)),
      solidCollar_norm_le b.1 ⟨t, t.2.1, t.2.2.trans one_le_two⟩⟩, b.2) :=
  rfl

theorem norm_solidTorusCollar_onI (b : SolidTorusBoundary) (t : unitInterval) :
    ‖((solidTorusCollar.onI (b, t)).1 : EuclideanSpace ℝ (Fin 3))‖ = 1 - (t : ℝ) / 4 :=
  norm_solidCollar b.1 ⟨t, t.2.1, t.2.2.trans one_le_two⟩

/-- **`X₁ = {(y, z) : ‖y‖ ≤ 3/4}`.** -/
theorem mem_solidTorusCollar_regular_iff (x : SolidTorus) :
    x ∈ solidTorusCollar.regular ↔ ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖ ≤ 3 / 4 := by
  rw [BoundaryCollar.regular, BoundaryCollar.image_onI_lt_one, mem_compl_iff, not_iff_comm,
    not_le]
  change _ ↔ x ∈ solidCollarMap '' {p | (p.2 : ℝ) < 1}
  rw [image_solidCollarMap_lt one_le_two]
  change _ ↔ 1 - 1 / 4 < _
  norm_num

instance : ConnectedSpace SolidTorusBoundary := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num)
      0 zero_le_one)
  infer_instance

theorem hereditarilyParacompact_solidTorus : HereditarilyParacompact SolidTorus :=
  HereditarilyParacompact.of_metrizableSpace

end SolidTorus

/-! ### The orbit structure -/

section OrbitType

variable (n : ℕ)

open Classical in
/-- **The orbit structure of Exercise V.1**: `O(n)/O(n - 1)` on `S² × S¹`, `O(n)/O(n - 2)` on the
interior. -/
def solidTorusOrbitType (x : SolidTorus) : OrbitType (orthogonalGroup (Fin n) ℝ) :=
  if ‖(x.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 then OrbitType.mk (orthogonalStabilizer n 1)
  else OrbitType.mk (orthogonalStabilizer n 2)

theorem solidTorusOrbitType_boundary (b : SolidTorusBoundary) :
    solidTorusOrbitType n (solidTorusCollar.onI (b, 0)) =
      OrbitType.mk (orthogonalStabilizer n 1) := by
  simp [solidTorusOrbitType, norm_solidTorusCollar_onI]

theorem solidTorusOrbitType_interior (x : SolidTorus)
    (hx : ∀ b, x ≠ solidTorusCollar.onI (b, 0)) :
    solidTorusOrbitType n x = OrbitType.mk (orthogonalStabilizer n 2) := by
  rw [solidTorusOrbitType, ite_eq_right_iff]
  intro h1
  exfalso
  refine hx ((⟨x.1, mem_sphere_zero_iff_norm.2 h1⟩, x.2)) (Prod.ext (Subtype.ext ?_) rfl)
  rw [solidTorusCollar_onI]
  simp

end OrbitType

/-! ### Rotations and the coordinate of `N ⧸ S` -/

section Rotation

variable {n : ℕ} (hn : 2 ≤ n)

/-- An element of `O(n)` depends continuously on a parameter if its action on each vector does. -/
theorem continuous_orthogonalGroup_of_smul {Z : Type*} [TopologicalSpace Z]
    {F : Z → orthogonalGroup (Fin n) ℝ}
    (hF : ∀ v : EuclideanSpace ℝ (Fin n), Continuous fun z => F z • v) : Continuous F := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  have h := (PiLp.continuous_apply 2 _ i).comp (hF (EuclideanSpace.single j 1))
  refine h.congr fun z => ?_
  change (F z • EuclideanSpace.single j (1 : ℝ)).ofLp i = _
  rw [ofLp_orthogonalGroup_smul]
  simp [Matrix.mulVec, dotProduct]

/-- **The rotation by `w ∈ S¹`** in the plane of `e₀, e₁`. -/
def circleRotation (w : Circle) : orthogonalGroup (Fin n) ℝ :=
  planeRotation hn (Complex.arg (w : ℂ))

theorem cos_arg_circle (w : Circle) : Real.cos (Complex.arg (w : ℂ)) = (w : ℂ).re := by
  rw [Complex.cos_arg (Circle.coe_ne_zero w), Circle.norm_coe, div_one]

theorem sin_arg_circle (w : Circle) : Real.sin (Complex.arg (w : ℂ)) = (w : ℂ).im := by
  rw [Complex.sin_arg, Circle.norm_coe, div_one]

theorem circleRotation_smul (w : Circle) (v : EuclideanSpace ℝ (Fin n)) :
    circleRotation hn w • v = v + (((w : ℂ).re - 1) * ⟪sigmaE0 hn, v⟫ -
      (w : ℂ).im * ⟪sigmaE1 hn, v⟫) • sigmaE0 hn +
      ((w : ℂ).im * ⟪sigmaE0 hn, v⟫ + ((w : ℂ).re - 1) * ⟪sigmaE1 hn, v⟫) • sigmaE1 hn := by
  rw [circleRotation, planeRotation_smul, planeRotFun, cos_arg_circle, sin_arg_circle]

theorem continuous_circleRotation : Continuous (circleRotation hn) := by
  refine continuous_orthogonalGroup_of_smul fun v => ?_
  simp only [circleRotation_smul]
  fun_prop

theorem circleRotation_smul_sigmaE0 (w : Circle) :
    circleRotation hn w • sigmaE0 hn = (w : ℂ).re • sigmaE0 hn + (w : ℂ).im • sigmaE1 hn := by
  rw [circleRotation, planeRotation_smul_sigmaE0, cos_arg_circle, sin_arg_circle]

theorem circleRotation_mem_normalizer (w : Circle) :
    circleRotation hn w ∈
      Subgroup.normalizer (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)) :=
  planeRotation_mem_normalizer hn _

/-- `N(H) ∋ m ↦ m e₀`, fixed by `H`. -/
theorem smul_sigmaE0_fixed (m : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)))
    {L : Subgroup (orthogonalGroup (Fin n) ℝ)} (hL : ∀ A ∈ L, A • sigmaE0 hn = sigmaE0 hn)
    (hmL : (m : orthogonalGroup (Fin n) ℝ) ∈ Subgroup.normalizer (L : Set _))
    (A : orthogonalGroup (Fin n) ℝ) (hA : A ∈ L) :
    A • ((m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn) =
      (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn := by
  set g := (m : orthogonalGroup (Fin n) ℝ)
  have h : g⁻¹ * A * g ∈ L := by
    have := (Subgroup.mem_normalizer_iff.1 hmL (g⁻¹ * A * g)).2
    apply this
    convert hA using 1
    group
  calc A • (g • sigmaE0 hn) = g • ((g⁻¹ * A * g) • sigmaE0 hn) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
    _ = g • sigmaE0 hn := by rw [hL _ h]

theorem mem_two_smul_sigmaE0 {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ orthogonalStabilizer n 2) :
    A • sigmaE0 hn = sigmaE0 hn :=
  ((mem_orthogonalStabilizer_two_iff hn).1 hA).1

theorem mem_one_smul_sigmaE0 {A : orthogonalGroup (Fin n) ℝ} (hA : A ∈ orthogonalStabilizer n 1) :
    A • sigmaE0 hn = sigmaE0 hn :=
  (mem_orthogonalStabilizer_one_iff hn).1 hA

/-- `m e₀ = a e₀ + b e₁` with `a² + b² = 1` for `m ∈ N(H)`. -/
theorem normalizer_smul_sigmaE0 (m : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))) :
    (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn =
      ⟪sigmaE0 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫ • sigmaE0 hn +
        ⟪sigmaE1 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫ • sigmaE1 hn :=
  eq_of_forall_orthogonalStabilizer_two hn fun A hA =>
    smul_sigmaE0_fixed hn m (fun _ h => mem_two_smul_sigmaE0 hn h) m.2 A hA

theorem normSq_normalizer_smul_sigmaE0 (m : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))) :
    ⟪sigmaE0 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫ ^ 2 +
      ⟪sigmaE1 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫ ^ 2 = 1 := by
  rw [← norm_sq_sigmaE hn, ← normalizer_smul_sigmaE0 hn m, norm_orthogonalGroup_smul,
    norm_sigmaE0, one_pow]

/-- The complex coordinate `⟨e₀, m e₀⟩ + i ⟨e₁, m e₀⟩ ∈ S¹` of `m e₀`, `m ∈ N(H)`. -/
def frameCoord (m : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))) : Circle :=
  ⟨⟨⟪sigmaE0 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫,
    ⟪sigmaE1 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫⟩, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, normSq_normalizer_smul_sigmaE0 hn m,
      Real.sqrt_one]⟩

theorem coe_frameCoord (m : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))) :
    (frameCoord hn m : ℂ) = ⟨⟪sigmaE0 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫,
      ⟪sigmaE1 hn, (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn⟫⟩ :=
  rfl

theorem continuous_frameCoord : Continuous (frameCoord hn) := by
  have := continuousSMul_orthogonalGroup_euclideanSpace n
  have hs : Continuous fun m : Subgroup.normalizer
      (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ)) =>
      (m : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn :=
    continuous_subtype_val.smul continuous_const
  refine Continuous.subtype_mk ?_ _
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner hs).prodMk (continuous_const.inner hs))

theorem frameCoord_circleRotation (w : Circle) :
    frameCoord hn ⟨circleRotation hn w, circleRotation_mem_normalizer hn w⟩ = w := by
  apply Circle.ext
  rw [coe_frameCoord]
  change (⟨⟪sigmaE0 hn, circleRotation hn w • sigmaE0 hn⟫,
    ⟪sigmaE1 hn, circleRotation hn w • sigmaE0 hn⟫⟩ : ℂ) = w
  rw [circleRotation_smul_sigmaE0]
  simp only [inner_add_right, real_inner_smul_right, inner_sigmaE0_self, inner_sigmaE1_self,
    inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0]
  apply Complex.ext <;> simp

theorem frameCoord_mul_of_mem {m m' : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))}
    (hm' : (m' : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn = sigmaE0 hn) :
    frameCoord hn (m * m') = frameCoord hn m := by
  apply Circle.ext
  rw [coe_frameCoord, coe_frameCoord, Subgroup.coe_mul, mul_smul, hm']

theorem frameCoord_mul_of_neg {m m' : Subgroup.normalizer
    (orthogonalStabilizer n 2 : Set (orthogonalGroup (Fin n) ℝ))}
    (hm' : (m' : orthogonalGroup (Fin n) ℝ) • sigmaE0 hn = -sigmaE0 hn) :
    frameCoord hn (m * m') = -frameCoord hn m := by
  apply Circle.ext
  rw [coe_frameCoord, Circle.coe_neg, coe_frameCoord, Subgroup.coe_mul, mul_smul, hm', smul_neg]
  apply Complex.ext <;> simp [inner_neg_right]

end Rotation

end TopComb
