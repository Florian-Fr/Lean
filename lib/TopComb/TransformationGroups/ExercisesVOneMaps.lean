module

public import TopComb.TransformationGroups.ExercisesVOneSections
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Exercise V.1: maps `S² × S¹ → S¹` and the circle `N ⧸ S`

Tools for G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972),
Exercise V.1 (p. 293), with `G = O(n)`, `K = O(n - 1)`, `H = O(n - 2)`, `N = N(H)/H`,
`S = [N(H) ∩ N(K)]/H`.

* `TopComb.homotopic_of_circleDegree_eq`: maps `S² × S¹ → S¹` with the same degree along the
  circle `y₀ × S¹` are homotopic (lift to `S² × ℝ → ℝ`, which is simply connected, and descend
  the difference of the lifts, which is periodic);
* `TopComb.exists_rotation_flip_mem`: every `m ∈ N(H)` is `R(w) ε` modulo `H`, `R(w)` a rotation and
  `ε` either `1` or the reflection `e₁ ↦ -e₁` of the plane of `e₀, e₁`;
* `TopComb.lineCoordHomeomorph`: `[m] ↦ (m e₀)²` is a homeomorphism `N ⧸ S ≅ S¹`, and
  `TopComb.planeLineCoord_rotation_smul`: the rotation `R(w)` acts on it by `z ↦ w² z`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Metric Topology Matrix

open scoped RealInnerProductSpace

namespace TopComb

/-! ### Maps `S² × S¹ → S¹` -/

section Lift

local notation "S2" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem simplyConnectedSpace_sphereTwo : SimplyConnectedSpace S2 :=
  TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl

theorem locallyPathConnectedSpace_sphereTwo : LocallyPathConnectedSpace S2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

theorem connectedSpace_sphereTwo : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num)
    0 zero_le_one)

/-- The covering `S² × ℝ → S² × S¹`, `(y, t) ↦ (y, e^{it})`. -/
def boundaryCover : C(S2 × ℝ, SolidTorusBoundary) :=
  ⟨fun p => (p.1, Circle.exp p.2),
    continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)⟩

theorem boundaryCover_apply (p : S2 × ℝ) : boundaryCover p = (p.1, Circle.exp p.2) :=
  rfl

theorem isQuotientMap_boundaryCover : IsQuotientMap boundaryCover :=
  (IsOpenQuotientMap.mk (Prod.map_surjective.2 ⟨surjective_id, Circle.exp_surjective⟩)
    boundaryCover.continuous
      (IsOpenMap.id.prodMap Circle.isCoveringMap_exp.isOpenMap)).isQuotientMap

/-- **Lifting maps `S² × S¹ → S¹`** to `S² × ℝ → ℝ` through `t ↦ e^{it}`. -/
theorem exists_boundaryLift (u : C(SolidTorusBoundary, Circle)) :
    ∃ v : C(S2 × ℝ, ℝ), ∀ p, Circle.exp (v p) = u (boundaryCover p) := by
  have := simplyConnectedSpace_sphereTwo
  have := locallyPathConnectedSpace_sphereTwo
  obtain ⟨F, -, hF⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (u.comp boundaryCover) (sphereBase, 0) (Complex.arg (u (boundaryCover (sphereBase, 0)) : ℂ))
    (Circle.exp_arg _)).exists
  exact ⟨F, fun p => congrFun hF p⟩

/-- **The lift changes by `2π` times the degree** over a full turn. -/
theorem boundaryLift_add_two_pi (u : C(SolidTorusBoundary, Circle)) (v : C(S2 × ℝ, ℝ))
    (hv : ∀ p, Circle.exp (v p) = u (boundaryCover p)) (y : S2) (t : ℝ) :
    v (y, t + 2 * Real.pi) - v (y, t) = (u.comp boundaryCircle).circleDegree * (2 * Real.pi) := by
  have := connectedSpace_sphereTwo
  have hk : ∀ p : S2 × ℝ, ∃ m : ℤ, v (p.1, p.2 + 2 * Real.pi) - v p = m * (2 * Real.pi) := by
    intro p
    have h : Circle.exp (v (p.1, p.2 + 2 * Real.pi)) = Circle.exp (v p) := by
      rw [hv, hv, boundaryCover_apply, boundaryCover_apply, Circle.exp_add, Circle.exp_two_pi,
        mul_one]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    exact ⟨m, by rw [hm]; ring⟩
  choose k hk using hk
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.continuous_iff]
    have : ((↑) : ℤ → ℝ) ∘ k = fun p => (v (p.1, p.2 + 2 * Real.pi) - v p) / (2 * Real.pi) := by
      funext p
      simp only [Function.comp_apply, hk]
      field_simp
    rw [this]
    fun_prop
  have hconst := hkc.isConst_of_preconnectedSpace
  have h0 : v (sphereBase, 0 + 2 * Real.pi) - v (sphereBase, 0) =
      (u.comp boundaryCircle).circleDegree * (2 * Real.pi) := by
    have := (u.comp boundaryCircle).sub_eq_circleDegree_mul
      (θ := fun s : unitInterval => v (sphereBase, 2 * Real.pi * s)) (by fun_prop) fun s => by
        rw [hv, TauCeti.unitToCircle_apply]
        rfl
    simpa using this
  rw [hk (y, t), hconst (y, t) (sphereBase, 0), ← hk (sphereBase, 0)]
  exact h0

/-- **Maps `S² × S¹ → S¹` with the same degree along `y₀ × S¹` are homotopic.** -/
theorem homotopic_of_circleDegree_eq {u u' : C(SolidTorusBoundary, Circle)}
    (h : (u.comp boundaryCircle).circleDegree = (u'.comp boundaryCircle).circleDegree) :
    u.Homotopic u' := by
  obtain ⟨v, hv⟩ := exists_boundaryLift u
  obtain ⟨v', hv'⟩ := exists_boundaryLift u'
  set d : C(S2 × ℝ, ℝ) := v - v'
  have hper : ∀ y t, d (y, t + 2 * Real.pi) = d (y, t) := fun y t => by
    have h1 := boundaryLift_add_two_pi u v hv y t
    have h2 := boundaryLift_add_two_pi u' v' hv' y t
    simp only [d, ContinuousMap.sub_apply]
    rw [h] at h1
    linarith
  have hperz : ∀ (m : ℤ) y t, d (y, t + m * (2 * Real.pi)) = d (y, t) := by
    intro m y
    induction m using Int.induction_on with
    | zero => intro t; simp
    | succ m ih =>
      intro t
      have e : t + ((m : ℤ) + 1 : ℤ) * (2 * Real.pi) = (t + (m : ℤ) * (2 * Real.pi)) +
          2 * Real.pi := by push_cast; ring
      rw [e, hper, ih]
    | pred m ih =>
      intro t
      have e : (t + (-(m : ℤ) - 1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi =
          t + (-(m : ℤ) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [← hper, e, ih]
  have hfac : FactorsThrough d boundaryCover := by
    rintro ⟨y, t⟩ ⟨y', t'⟩ hp
    simp only [boundaryCover_apply, Prod.mk.injEq] at hp
    obtain ⟨hy, ht⟩ := hp
    subst hy
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ht
    rw [hm]
    exact hperz m y t'
  set w := isQuotientMap_boundaryCover.lift d hfac
  have hw : ∀ b, Circle.exp (w b) * u' b = u b := by
    intro b
    obtain ⟨p, rfl⟩ := isQuotientMap_boundaryCover.surjective b
    have hwp : w (boundaryCover p) = d p :=
      ContinuousMap.congr_fun (isQuotientMap_boundaryCover.lift_comp d hfac) p
    rw [hwp]
    simp only [d, ContinuousMap.sub_apply]
    rw [Circle.exp_sub, hv, hv', div_mul_cancel]
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => Circle.exp ((p.1 : ℝ) * w p.2) * u' p.2
    continuous_toFun := by fun_prop
    map_zero_left := fun b => by simp
    map_one_left := fun b => by simp [hw] }⟩

/-- **The degree along `y₀ × S¹` from a lift**: `deg · 2π = v(y₀, 2π) - v(y₀, 0)`. -/
theorem circleDegree_mul_two_pi_of_lift (u : C(SolidTorusBoundary, Circle)) (v : C(S2 × ℝ, ℝ))
    (hv : ∀ p, Circle.exp (v p) = u (boundaryCover p)) :
    ((u.comp boundaryCircle).circleDegree : ℝ) * (2 * Real.pi) =
      v (sphereBase, 2 * Real.pi) - v (sphereBase, 0) := by
  have h := boundaryLift_add_two_pi u v hv sphereBase 0
  rw [zero_add] at h
  exact h.symm

/-- **The degree is additive**: `deg (u u') = deg u + deg u'` along `y₀ × S¹`. -/
theorem circleDegree_comp_boundaryCircle_mul (u u' : C(SolidTorusBoundary, Circle)) :
    ((u * u').comp boundaryCircle).circleDegree =
      (u.comp boundaryCircle).circleDegree + (u'.comp boundaryCircle).circleDegree := by
  obtain ⟨v, hv⟩ := exists_boundaryLift u
  obtain ⟨v', hv'⟩ := exists_boundaryLift u'
  have hvv : ∀ p, Circle.exp ((v + v') p) = (u * u') (boundaryCover p) := fun p => by
    rw [ContinuousMap.add_apply, Circle.exp_add, hv, hv', ContinuousMap.mul_apply]
  have h := circleDegree_mul_two_pi_of_lift (u * u') (v + v') hvv
  have h1 := circleDegree_mul_two_pi_of_lift u v hv
  have h2 := circleDegree_mul_two_pi_of_lift u' v' hv'
  simp only [ContinuousMap.add_apply] at h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have h3 : (((u * u').comp boundaryCircle).circleDegree : ℝ) =
      (u.comp boundaryCircle).circleDegree + (u'.comp boundaryCircle).circleDegree := by
    apply mul_right_cancel₀ hpi
    rw [add_mul, h, h1, h2]
    ring
  exact_mod_cast h3

/-- The map `S² × S¹ → S¹`, `(y, z) ↦ zᵏ`. -/
def boundaryPow (k : ℤ) : C(SolidTorusBoundary, Circle) :=
  ⟨fun b => b.2 ^ k, (continuous_zpow k).comp continuous_snd⟩

theorem boundaryPow_apply (k : ℤ) (b : SolidTorusBoundary) : boundaryPow k b = b.2 ^ k :=
  rfl

theorem circleDegree_boundaryPow (k : ℤ) :
    ((boundaryPow k).comp boundaryCircle).circleDegree = k :=
  ContinuousMap.circleDegree_zpow k

end Lift

/-! ### The structure of `N(H)` -/

section Normalizer

variable {n : ℕ} (hn : 2 ≤ n)

local notation "Gn" => orthogonalGroup (Fin n) ℝ
local notation "Hn" => orthogonalStabilizer n 2
local notation "Kn" => orthogonalStabilizer n 1
local notation "Nn" => NormalizerQuotient (orthogonalStabilizer n 2)
local notation "Sn" => normalizerInfQuotient (orthogonalStabilizer_two_le_one hn)

theorem circleRotation_smul_sigmaE1 (w : Circle) :
    circleRotation hn w • sigmaE1 hn = -(w : ℂ).im • sigmaE0 hn + (w : ℂ).re • sigmaE1 hn := by
  rw [circleRotation, planeRotation_smul_sigmaE1, cos_arg_circle, sin_arg_circle]

/-- A vector fixed by `L` is sent by `m ∈ N(L)` to a vector fixed by `L`. -/
theorem smul_fixed_of_mem_normalizer {L : Subgroup Gn} {m : Gn}
    (hmL : m ∈ Subgroup.normalizer (L : Set Gn)) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ A ∈ L, A • v = v) (A : Gn) (hA : A ∈ L) : A • (m • v) = m • v := by
  have h : m⁻¹ * A * m ∈ L := by
    apply (Subgroup.mem_normalizer_iff.1 hmL (m⁻¹ * A * m)).2
    convert hA using 1
    group
  calc A • (m • v) = m • ((m⁻¹ * A * m) • v) := by
        rw [← mul_smul, ← mul_smul]
        congr 1
        group
    _ = m • v := by rw [hv _ h]

theorem normalizer_smul_sigmaE1 (m : Subgroup.normalizer (Hn : Set Gn)) :
    (m : Gn) • sigmaE1 hn = ⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫ • sigmaE0 hn +
      ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫ • sigmaE1 hn :=
  eq_of_forall_orthogonalStabilizer_two hn fun A hA =>
    smul_fixed_of_mem_normalizer m.2 (fun _ h => ((mem_orthogonalStabilizer_two_iff hn).1 h).2)
      A hA

/-- An element of `O(n)` with `m e₀ = ε₀ e₀`, `m e₁ = ε₁ e₁`, `εᵢ = ± 1`, normalizes
`O(n - 2)`. -/
theorem mem_normalizer_two_of_smul {m : Gn} {ε₀ ε₁ : ℝ} (h₀ : ε₀ * ε₀ = 1) (h₁ : ε₁ * ε₁ = 1)
    (hm₀ : m • sigmaE0 hn = ε₀ • sigmaE0 hn) (hm₁ : m • sigmaE1 hn = ε₁ • sigmaE1 hn) :
    m ∈ Subgroup.normalizer (Hn : Set Gn) := by
  have hinv : ∀ {ε : ℝ} {v : EuclideanSpace ℝ (Fin n)}, ε * ε = 1 → m • v = ε • v →
      m⁻¹ • v = ε • v := fun {ε v} hε hv => by
    rw [inv_smul_eq_iff, smul_comm, hv, smul_smul, hε, one_smul]
  have key : ∀ {ε : ℝ} {v : EuclideanSpace ℝ (Fin n)}, ε * ε = 1 → m • v = ε • v →
      ∀ A : Gn, (A • v = v ↔ (m * A * m⁻¹) • v = v) := fun {ε v} hε hv A => by
    rw [mul_smul, mul_smul, hinv hε hv, smul_comm A, smul_comm m]
    constructor
    · intro h
      rw [h, hv, smul_smul, hε, one_smul]
    · intro h
      have h' : m • A • v = ε • v := by
        calc m • A • v = (ε * ε) • m • A • v := by rw [hε, one_smul]
          _ = ε • v := by rw [mul_smul, h]
      rw [eq_inv_smul_iff.2 h', smul_comm, hinv hε hv, smul_smul, hε, one_smul]
  rw [Subgroup.mem_normalizer_iff]
  intro A
  rw [mem_orthogonalStabilizer_two_iff hn, mem_orthogonalStabilizer_two_iff hn,
    key h₀ hm₀, key h₁ hm₁]

/-- An element of `O(n)` with `m e₀ = ε e₀`, `ε = ± 1`, normalizes `O(n - 1)`. -/
theorem mem_normalizer_one_of_smul {m : Gn} {ε : ℝ} (hε : ε * ε = 1)
    (hm : m • sigmaE0 hn = ε • sigmaE0 hn) : m ∈ Subgroup.normalizer (Kn : Set Gn) := by
  have hmi : m⁻¹ • sigmaE0 hn = ε • sigmaE0 hn := by
    rw [inv_smul_eq_iff, smul_comm, hm, smul_smul, hε, one_smul]
  rw [Subgroup.mem_normalizer_iff]
  intro A
  rw [mem_orthogonalStabilizer_one_iff hn, mem_orthogonalStabilizer_one_iff hn, mul_smul,
    mul_smul, hmi, smul_comm A, smul_comm m]
  constructor
  · intro h
    rw [h, hm, smul_smul, hε, one_smul]
  · intro h
    have h' : m • A • sigmaE0 hn = ε • sigmaE0 hn := by
      calc m • A • sigmaE0 hn = (ε * ε) • m • A • sigmaE0 hn := by rw [hε, one_smul]
        _ = ε • sigmaE0 hn := by rw [mul_smul, h]
    rw [eq_inv_smul_iff.2 h', smul_comm, hmi, smul_smul, hε, one_smul]

theorem mem_normalizer_one_of_or {m : Gn}
    (hm : m • sigmaE0 hn = sigmaE0 hn ∨ m • sigmaE0 hn = -sigmaE0 hn) :
    m ∈ Subgroup.normalizer (Kn : Set Gn) := by
  rcases hm with h | h
  · exact mem_normalizer_one_of_smul hn (ε := 1) (by norm_num) (by rw [h, one_smul])
  · exact mem_normalizer_one_of_smul hn (ε := -1) (by norm_num) (by rw [h, neg_one_smul])

theorem planeFlip_mem_normalizer_two : planeFlip hn ∈ Subgroup.normalizer (Hn : Set Gn) :=
  mem_normalizer_two_of_smul hn (ε₀ := 1) (ε₁ := -1) (by norm_num) (by norm_num)
    (by rw [planeFlip_smul_sigmaE0, one_smul]) (by rw [planeFlip_smul_sigmaE1, neg_one_smul])

theorem planeFlip_mem_normalizer_one : planeFlip hn ∈ Subgroup.normalizer (Kn : Set Gn) :=
  mem_normalizer_one_of_or hn (Or.inl (planeFlip_smul_sigmaE0 hn))

theorem flipPow_mem_normalizer_two (d : Bool) :
    flipPow hn d ∈ Subgroup.normalizer (Hn : Set Gn) := by
  cases d
  · exact Subgroup.one_mem _
  · exact planeFlip_mem_normalizer_two hn

theorem flipPow_mem_normalizer_one (d : Bool) :
    flipPow hn d ∈ Subgroup.normalizer (Kn : Set Gn) := by
  cases d
  · exact Subgroup.one_mem _
  · exact planeFlip_mem_normalizer_one hn

theorem flipPow_smul_sigmaE0 (d : Bool) : flipPow hn d • sigmaE0 hn = sigmaE0 hn := by
  cases d
  · exact one_smul _ _
  · exact planeFlip_smul_sigmaE0 hn

/-- **`N(H) = O(2) · H`**: every `m ∈ N(O(n - 2))` is `R(w) ε` modulo `O(n - 2)`, where `R(w)` is
the rotation by `w ∈ S¹` and `ε` is `1` or the reflection `e₁ ↦ -e₁`. -/
theorem exists_rotation_flip_mem (m : Subgroup.normalizer (Hn : Set Gn)) :
    ∃ (w : Circle) (d : Bool), (circleRotation hn w * flipPow hn d)⁻¹ * (m : Gn) ∈ Hn := by
  set a := ⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫
  set b := ⟪sigmaE1 hn, (m : Gn) • sigmaE0 hn⟫
  set c := ⟪sigmaE0 hn, (m : Gn) • sigmaE1 hn⟫
  set d := ⟪sigmaE1 hn, (m : Gn) • sigmaE1 hn⟫
  have hm0 : (m : Gn) • sigmaE0 hn = a • sigmaE0 hn + b • sigmaE1 hn := normalizer_smul_sigmaE0 hn m
  have hm1 : (m : Gn) • sigmaE1 hn = c • sigmaE0 hn + d • sigmaE1 hn := normalizer_smul_sigmaE1 hn m
  have hab : a ^ 2 + b ^ 2 = 1 := normSq_normalizer_smul_sigmaE0 hn m
  have hcd : c ^ 2 + d ^ 2 = 1 := by
    rw [← norm_sq_sigmaE hn, ← hm1, norm_orthogonalGroup_smul, norm_sigmaE1, one_pow]
  have horth : a * c + b * d = 0 := by
    have h := inner_orthogonalGroup_smul (m : Gn) (sigmaE0 hn) (sigmaE1 hn)
    rw [inner_sigmaE0_sigmaE1, hm0, hm1] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      inner_sigmaE0_self, inner_sigmaE1_self, inner_sigmaE0_sigmaE1, inner_sigmaE1_sigmaE0] at h
    linear_combination h
  set l := a * d - b * c
  have hc : c = -b * l := by linear_combination a * horth - c * hab
  have hd : d = a * l := by linear_combination b * horth - d * hab
  have hl : l * l = 1 := by
    have h : l ^ 2 * (a ^ 2 + b ^ 2) = c ^ 2 + d ^ 2 := by rw [hc, hd]; ring
    rw [hab, hcd, mul_one] at h
    rw [← sq, h]
  have hw0 : circleRotation hn (frameCoord hn m) • sigmaE0 hn = a • sigmaE0 hn + b • sigmaE1 hn :=
    circleRotation_smul_sigmaE0 hn _
  have hw1 : circleRotation hn (frameCoord hn m) • sigmaE1 hn =
      -b • sigmaE0 hn + a • sigmaE1 hn :=
    circleRotation_smul_sigmaE1 hn _
  have key : ∀ dd : Bool, (circleRotation hn (frameCoord hn m) * flipPow hn dd) • sigmaE1 hn =
      (m : Gn) • sigmaE1 hn → ∃ (w : Circle) (d : Bool),
        (circleRotation hn w * flipPow hn d)⁻¹ * (m : Gn) ∈ Hn := fun dd h1 => by
    refine ⟨frameCoord hn m, dd, (mem_orthogonalStabilizer_two_iff hn).2 ⟨?_, ?_⟩⟩
    · rw [mul_smul, inv_smul_eq_iff, mul_smul, flipPow_smul_sigmaE0, hw0, hm0]
    · rw [mul_smul, inv_smul_eq_iff, h1]
  rcases mul_self_eq_one_iff.1 hl with h | h
  · refine key false ?_
    rw [show flipPow hn false = 1 from rfl, mul_one, hw1, hm1, hc, hd, h]
    simp
  · refine key true ?_
    rw [show flipPow hn true = planeFlip hn from rfl, mul_smul, planeFlip_smul_sigmaE1, smul_neg,
      hw1, hm1, hc, hd, h]
    simp only [mul_neg, mul_one, neg_neg, neg_smul]
    abel

theorem frameCoord_circleRotation_mul (w : Circle) (m : Subgroup.normalizer (Hn : Set Gn)) :
    frameCoord hn (⟨circleRotation hn w, circleRotation_mem_normalizer hn w⟩ * m) =
      w * frameCoord hn m := by
  set a := ⟪sigmaE0 hn, (m : Gn) • sigmaE0 hn⟫
  set b := ⟪sigmaE1 hn, (m : Gn) • sigmaE0 hn⟫
  have hm0 : (m : Gn) • sigmaE0 hn = a • sigmaE0 hn + b • sigmaE1 hn := normalizer_smul_sigmaE0 hn m
  have hR : circleRotation hn w • ((m : Gn) • sigmaE0 hn) =
      ((w : ℂ).re * a - (w : ℂ).im * b) • sigmaE0 hn +
        ((w : ℂ).im * a + (w : ℂ).re * b) • sigmaE1 hn := by
    rw [hm0, smul_add, smul_comm _ a, smul_comm _ b, circleRotation_smul_sigmaE0,
      circleRotation_smul_sigmaE1]
    module
  have h0 : ⟪sigmaE0 hn, ((w : ℂ).re * a - (w : ℂ).im * b) • sigmaE0 hn +
      ((w : ℂ).im * a + (w : ℂ).re * b) • sigmaE1 hn⟫ = (w : ℂ).re * a - (w : ℂ).im * b := by
    simp only [inner_add_right, real_inner_smul_right, inner_sigmaE0_self,
      inner_sigmaE0_sigmaE1]
    ring
  have h1 : ⟪sigmaE1 hn, ((w : ℂ).re * a - (w : ℂ).im * b) • sigmaE0 hn +
      ((w : ℂ).im * a + (w : ℂ).re * b) • sigmaE1 hn⟫ = (w : ℂ).im * a + (w : ℂ).re * b := by
    simp only [inner_add_right, real_inner_smul_right, inner_sigmaE1_self,
      inner_sigmaE1_sigmaE0]
    ring
  apply Circle.ext
  rw [coe_frameCoord, Circle.coe_mul, coe_frameCoord, Subgroup.coe_mul, mul_smul, hR, h0, h1]
  apply Complex.ext
  · rw [Complex.mul_re]
  · rw [Complex.mul_im]
    ring

/-- The class `[R(w)] ∈ N`. -/
def rotationClass (w : Circle) : Nn :=
  ((⟨circleRotation hn w, circleRotation_mem_normalizer hn w⟩ :
    Subgroup.normalizer (Hn : Set Gn)) : Nn)

theorem continuous_rotationClass : Continuous (rotationClass hn) :=
  QuotientGroup.continuous_mk.comp ((continuous_circleRotation hn).subtype_mk _)

theorem planeLineCoord_mk_mk (m : Subgroup.normalizer (Hn : Set Gn)) :
    planeLineCoord hn (((m : Nn) : Nn ⧸ Sn)) = frameCoord hn m ^ 2 :=
  rfl

/-- **`R(w)` acts on `N ⧸ S ≅ S¹` by `z ↦ w² z`.** -/
theorem planeLineCoord_rotation_smul (w : Circle) (q : Nn ⧸ Sn) :
    planeLineCoord hn (rotationClass hn w • q) = w ^ 2 * planeLineCoord hn q := by
  induction q using QuotientGroup.induction_on with
  | H k =>
  induction k using QuotientGroup.induction_on with
  | H m =>
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, rotationClass, ← QuotientGroup.mk_mul,
    planeLineCoord_mk_mk, planeLineCoord_mk_mk, frameCoord_circleRotation_mul, mul_pow]

theorem planeLineCoord_rotationClass (w : Circle) :
    planeLineCoord hn (rotationClass hn w : Nn ⧸ Sn) = w ^ 2 := by
  rw [rotationClass, planeLineCoord_mk_mk, frameCoord_circleRotation]

theorem rotationClass_neg (w : Circle) :
    (rotationClass hn (-w) : Nn ⧸ Sn) = (rotationClass hn w : Nn ⧸ Sn) := by
  refine QuotientGroup.eq.2 ((mem_normalizerInfQuotient _).2
    ⟨⟨circleRotation hn (-w), circleRotation_mem_normalizer hn (-w)⟩⁻¹ *
      ⟨circleRotation hn w, circleRotation_mem_normalizer hn w⟩, ?_, ?_⟩)
  · apply mem_normalizer_one_of_or hn
    right
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
    rw [inv_smul_eq_iff, smul_neg, circleRotation_smul_sigmaE0, circleRotation_smul_sigmaE0]
    have e : ((-w : Circle) : ℂ) = -(w : ℂ) := Circle.coe_neg w
    rw [e, Complex.neg_re, Complex.neg_im, neg_smul, neg_smul, neg_add, neg_neg, neg_neg]
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rfl

/-- The square map of the circle. -/
def circleSq : C(Circle, Circle) := ⟨(· ^ 2), continuous_pow 2⟩

theorem surjective_circleSq : Surjective circleSq := fun z =>
  ⟨Circle.exp (Complex.arg (z : ℂ) / 2), by
    change Circle.exp _ ^ 2 = z
    rw [← Circle.exp_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]⟩

theorem isQuotientMap_circleSq : IsQuotientMap circleSq :=
  IsClosedMap.isQuotientMap circleSq.continuous.isClosedMap circleSq.continuous
    surjective_circleSq

theorem eq_or_eq_neg_of_sq_eq {w w' : Circle} (h : w ^ 2 = w' ^ 2) : w = w' ∨ w = -w' := by
  have h' : (w : ℂ) ^ 2 = (w' : ℂ) ^ 2 := by
    rw [← Circle.coe_pow, ← Circle.coe_pow, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with h'' | h''
  · exact Or.inl (Circle.ext h'')
  · exact Or.inr (Circle.ext (by rw [h'', Circle.coe_neg]))

/-- The map `S¹ → N ⧸ S`, `w ↦ [R(w)]`. -/
def rotationCoset : C(Circle, Nn ⧸ Sn) :=
  ⟨fun w => (rotationClass hn w : Nn ⧸ Sn),
    QuotientGroup.continuous_mk.comp (continuous_rotationClass hn)⟩

theorem factorsThrough_rotationCoset : FactorsThrough (rotationCoset hn) circleSq := by
  intro w w' h
  rcases eq_or_eq_neg_of_sq_eq h with rfl | rfl
  · rfl
  · exact rotationClass_neg hn w'

/-- The inverse `S¹ → N ⧸ S` of `planeLineCoord`, `w² ↦ [R(w)]`. -/
def modelLineInv : C(Circle, Nn ⧸ Sn) :=
  isQuotientMap_circleSq.lift (rotationCoset hn) (factorsThrough_rotationCoset hn)

theorem modelLineInv_sq (w : Circle) : modelLineInv hn (w ^ 2) = (rotationClass hn w : Nn ⧸ Sn) :=
  ContinuousMap.congr_fun (isQuotientMap_circleSq.lift_comp (rotationCoset hn)
    (factorsThrough_rotationCoset hn)) w

theorem exists_rotationClass_eq (q : Nn ⧸ Sn) : ∃ w, (rotationClass hn w : Nn ⧸ Sn) = q := by
  induction q using QuotientGroup.induction_on with
  | H k =>
  induction k using QuotientGroup.induction_on with
  | H m =>
  obtain ⟨w, d, hwd⟩ := exists_rotation_flip_mem hn m
  refine ⟨w, QuotientGroup.eq.2 ((mem_normalizerInfQuotient _).2
    ⟨⟨circleRotation hn w, circleRotation_mem_normalizer hn w⟩⁻¹ * m, ?_, ?_⟩)⟩
  · change (circleRotation hn w)⁻¹ * (m : Gn) ∈ _
    have e : (circleRotation hn w)⁻¹ * (m : Gn) =
        flipPow hn d * ((circleRotation hn w * flipPow hn d)⁻¹ * (m : Gn)) := by group
    rw [e]
    exact Subgroup.mul_mem _ (flipPow_mem_normalizer_one hn d)
      (Subgroup.le_normalizer (orthogonalStabilizer_two_le_one hn hwd))
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rfl

theorem modelLineInv_lineCoord (q : Nn ⧸ Sn) : modelLineInv hn (planeLineCoord hn q) = q := by
  obtain ⟨w, hw⟩ := exists_rotationClass_eq hn q
  rw [← hw, planeLineCoord_rotationClass, modelLineInv_sq]

theorem planeLineCoord_lineInv (z : Circle) : planeLineCoord hn (modelLineInv hn z) = z := by
  obtain ⟨w, hw⟩ := surjective_circleSq z
  have hz : z = w ^ 2 := hw.symm
  rw [hz, modelLineInv_sq, planeLineCoord_rotationClass]

/-- **`N ⧸ S` is a circle**: `[m] ↦ (m e₀)²` (in the coordinates `e₀, e₁` of the plane on which
`N(H)` acts) is a homeomorphism `N ⧸ S ≅ S¹`. -/
def lineCoordHomeomorph : Nn ⧸ Sn ≃ₜ Circle where
  toFun := planeLineCoord hn
  invFun := modelLineInv hn
  left_inv := modelLineInv_lineCoord hn
  right_inv := planeLineCoord_lineInv hn
  continuous_toFun := continuous_planeLineCoord hn
  continuous_invFun := (modelLineInv hn).continuous

theorem lineCoordHomeomorph_apply (q : Nn ⧸ Sn) : lineCoordHomeomorph hn q = planeLineCoord hn q :=
  rfl

end Normalizer

end TopComb
