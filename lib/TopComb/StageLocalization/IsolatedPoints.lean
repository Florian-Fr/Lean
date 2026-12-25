module

public import TopComb.StageLocalization.Formula
public import TopComb.StageLocalization.Representations

/-!
# The localization formula at isolated fixed points

Let the circle act on the compact Hausdorff space `Y` with finitely many fixed points `p_j`, such
that near `p_j` the action is the representation `V_{m_{j1}} ⊕ ⋯ ⊕ V_{m_{jq}}` of the circle on
`ℂ^q` with positive weights, and let `H^n(Y; K) = 0` for `n > 2q`. For a linear form `ε` on
`H^{2q}(Y; K)`, for example the evaluation on a fundamental class, let `ε_j` be the value of `ε` on
the image of the local class in `H^{2q}(Y, Y ∖ p_j; K)`; for the evaluation on a fundamental class
it is a sign that compares two orientations at `p_j`.

* `TopComb.StageLocalization.pointTube`, `TopComb.StageLocalization.pointMass`: the tube of a fixed
  point and the number `ε_j`;
* `TopComb.StageLocalization.exists_isolated_eq`: `ε(α|_Y) = ∑_j ε_j a_j / (m_{j1} ⋯ m_{jq})` for a
  class `α` of degree `2q` with `α|_{p_j} = a_j c^q`;
* `TopComb.StageLocalization.exists_isolated_eq_zero`: `∑_j ε_j a_j / (m_{j1} ⋯ m_{jq}) = 0` for a
  class `α` of degree `2i < 2q` with `α|_{p_j} = a_j c^i`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction TauCeti

namespace TopComb.StageLocalization

variable {Y : Type} [TopologicalSpace Y] [MulAction Circle Y] {q : ℕ} {m : Fin q → ℕ}

/-- The scaling `v ↦ s v` of the vectors of a representation by complex numbers. -/
def scaleRep (m : Fin q → ℕ) (s : ℂ) (v : CircleRep m) : CircleRep m :=
  fun i ↦ (s * CirclePowerRep.val (m i) (v i) : ℂ)

/-- Scaling commutes with the action. -/
theorem scaleRep_smul (s : ℂ) (g : Circle) (v : CircleRep m) :
    scaleRep m s (g • v) = g • scaleRep m s v :=
  funext fun _ ↦ mul_left_comm (G := ℂ) s _ _

/-- The contraction of a representation to the zero vector, through equivariant maps. -/
def repContraction (m : Fin q → ℕ) :
    ((ContinuousMap.const PUnit.{1} (0 : CircleRep m)).comp
      (ContinuousMap.const (CircleRep m) PUnit.unit)).HomotopyWith (ContinuousMap.id (CircleRep m))
      fun p ↦ ∀ (g : Circle) x, p (g • x) = g • p x where
  toFun x := scaleRep m ((x.1 : ℝ) : ℂ) x.2
  continuous_toFun := continuous_pi fun i ↦
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)
  map_zero_left v := funext fun i ↦ by
    change (((0 : unitInterval) : ℝ) : ℂ) * CirclePowerRep.val (m i) (v i) = 0
    simp
  map_one_left v := funext fun i ↦ by
    change (((1 : unitInterval) : ℝ) : ℂ) * CirclePowerRep.val (m i) (v i) = v i
    simp
  prop' t g v := scaleRep_smul _ g v

variable [T2Space Y]

/-- **The tube of a fixed point** given by an equivariant open embedding of a representation. -/
def pointTube (φ : C(CircleRep m, Y)) (hφ : ∀ (g : Circle) v, φ (g • v) = g • φ v)
    (ho : IsOpenEmbedding φ) : EquivariantTube Y PUnit.{1} where
  Total := CircleRep m
  proj := ContinuousMap.const _ PUnit.unit
  zero := ContinuousMap.const _ 0
  proj_zero _ := rfl
  homotopic := ⟨(repContraction m).toHomotopy⟩
  embed := φ
  isOpenEmbedding := ho
  isClosed_range := by
    have e : range (φ.comp (ContinuousMap.const PUnit.{1} (0 : CircleRep m))) = {φ 0} := by
      ext y
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨PUnit.unit, h.symm⟩⟩
    rw [e]
    exact isClosed_singleton
  proj_smul _ _ := rfl
  zero_smul g _ := (smul_zero_circleRep m g).symm
  embed_smul := hφ
  homotopicWith := ⟨repContraction m⟩

section Classes

variable {S : Type} [TopologicalSpace S] [MulAction Circle S]
  (l : C(S, MilnorJoin Circle)) (hl : ∀ (g : Circle) s, l (g • s) = g • l s)

/-- The map `S ×_{S¹} X → ES¹ ×_{S¹} X` of an equivariant map `S → ES¹`. -/
def stageBase (X : Type) [TopologicalSpace X] [MulAction Circle X] :
    C(Stage S X, Stage (MilnorJoin Circle) X) :=
  MilnorJoin.onOrbits (l.prodMap (ContinuousMap.id X)) fun g z ↦ Prod.ext (hl g z.1) rfl

variable {K : Type} [CommRing K] {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
  (hc : universalNumeration.IsLineEulerClass 1 c)
  (φ : C(CircleRep m, Y)) (hφ : ∀ (g : Circle) v, φ (g • v) = g • φ v) (ho : IsOpenEmbedding φ)

/-- The local class of a representation as a class of the tube of a fixed point. -/
def pointLocalClass : (pointTube φ hφ ho).toTube.ThomGroup K (2 * q) :=
  supportPull (A := (pointTube φ hφ ho).support) (B := ({0} : Set (CircleRep m)))
    (ContinuousMap.id (CircleRep m))
    (fun v (hv : v = (0 : CircleRep m)) ↦ ⟨PUnit.unit, hv.symm⟩) (2 * q) (localClass m hc)

/-- **The mass of a fixed point**: the value of the linear form `ε` on the image in `H^{2q}(Y; K)`
of the local class in `H^{2q}(Y, Y ∖ p; K)`. -/
def pointMass (ε : CohomologyGroup K (TopCat.of Y) (2 * q) →ₗ[K] K) : K :=
  ε (Tube.push (τ := (pointTube φ hφ ho).toTube) (pointLocalClass hc φ hφ ho) (zero_add (2 * q))
    cohomologyOne)

variable [ContinuousConstSMul Circle S] [ContinuousConstSMul Circle Y]

/-- The map to `ES¹ ×_{S¹} V` respects the zero sections. -/
theorem stageBase_mem_support (w : ((pointTube φ hφ ho).stage S).Total)
    (hw : stageBase l hl (CircleRep m) w ∈
      stageSet (MilnorJoin Circle) ({0} : Set (CircleRep m))) :
    w ∈ ((pointTube φ hφ ho).stage S).support := by
  induction w using Quotient.inductionOn with | _ z
  exact (pointTube φ hφ ho).stageMk_mem_support.2
    ⟨PUnit.unit, ((stageMk_mem_stageSet (smul_mem_zero_circleRep m)).1 hw).symm⟩

/-- The Thom class of the tube of `S ×_{S¹} p` in `S ×_{S¹} Y`. -/
def pointThom : ((pointTube φ hφ ho).stage S).ThomGroup K (2 * q) :=
  supportPull (X := ((pointTube φ hφ ho).stage S).Total)
    (A := ((pointTube φ hφ ho).stage S).support) (stageBase l hl (CircleRep m))
    (stageBase_mem_support l hl φ hφ ho) (2 * q) (universalThom hc m)

/-- **The Euler class at a fixed point** is `m_1 ⋯ m_q c^q`. -/
theorem euler_pointThom : Tube.euler (pointThom l hl hc φ hφ ho) =
    (∏ i, (m i : K)) • pull (stageProj l hl PUnit.{1}) (2 * q) (classPow c q) := by
  have e₁ := forget_supportPull (K := K) (X := ((pointTube φ hφ ho).stage S).Total)
    (A := ((pointTube φ hφ ho).stage S).support) (stageBase l hl (CircleRep m))
    (stageBase_mem_support l hl φ hφ ho) (2 * q) (universalThom hc m)
  rw [forget_universalThom] at e₁
  let Z : C(Stage S PUnit.{1}, Stage S (CircleRep m)) :=
    stageMap S (ContinuousMap.const _ 0) fun g _ ↦ (smul_zero_circleRep m g).symm
  have e₂ : pull Z (2 * q) (pull (stageBase l hl (CircleRep m)) (2 * q)
      ((∏ i, (m i : K)) • pull (universalProj (CircleRep m)) (2 * q) (classPow c q))) =
        (∏ i, (m i : K)) • pull (stageProj l hl PUnit.{1}) (2 * q) (classPow c q) := by
    rw [map_smul, map_smul, ← pull_comp, ← pull_comp]
    refine congrArg _ (congrArg (fun f ↦ pull f (2 * q) (classPow c q)) ?_)
    exact ContinuousMap.ext fun w ↦ Quotient.inductionOn w fun _ ↦ rfl
  exact (congrArg (pull ((pointTube φ hφ ho).stage S).zero (2 * q)) e₁).trans e₂

/-- The restriction of the Thom class to a fibre is the local class. -/
theorem fiberThom_pointThom (z : S) : (pointTube φ hφ ho).fiberThom z (2 * q)
    (pointThom l hl hc φ hφ ho) = pointLocalClass hc φ hφ ho := by
  rw [pointLocalClass, ← supportPull_fiberIncl_universalThom m hc (l z)]
  have hk : ∀ v : CircleRep m, fiberIncl (CircleRep m) (l z) v ∈
      stageSet (MilnorJoin Circle) ({0} : Set (CircleRep m)) → v ∈ (pointTube φ hφ ho).support :=
    fun v hv ↦ ⟨PUnit.unit, (fiberIncl_mem_stageSet m (l z) v hv).symm⟩
  exact (supportPull_comp _ _ _ _ (fiberIncl (CircleRep m) (l z)) hk (fun _ ↦ rfl) _ _).trans
    (supportPull_comp _ _ _ _ (fiberIncl (CircleRep m) (l z)) hk (fun _ ↦ rfl) _ _).symm

/-- The integral over a fixed point of the class `a · 1` is `a` times the mass of the point. -/
theorem integral_pointThom (ε : CohomologyGroup K (TopCat.of Y) (2 * q) →ₗ[K] K) (z : S) (a : K) :
    (pointTube φ hφ ho).integral ε z (pointThom l hl hc φ hφ ho) (zero_add (2 * q))
      (a • cohomologyOne) = a * pointMass hc φ hφ ho ε := by
  rw [map_smul, smul_eq_mul, pointMass, EquivariantTube.integral, fiberThom_pointThom]
  have e : pull (fiberIncl PUnit.{1} z) 0
      (cohomologyOne : CohomologyGroup K (TopCat.of (Stage S PUnit.{1})) 0) =
        cohomologyOne := cohomologyMap_one _
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]

end Classes

/-- The product of powers of `c`. -/
theorem cup_classPow {K : Type} [CommRing K]
    (c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2) (i k : ℕ)
    (h : 2 * i + 2 * k = 2 * (i + k)) :
    cohomologyCup h (classPow c i) (classPow c k) = classPow c (i + k) := by
  induction k with
  | zero => exact cohomologyCup_one_right _ _
  | succ k ih =>
    refine Eq.trans ?_ (congrArg
      (fun x ↦ cohomologyCup (rfl : 2 * (i + k) + 2 = 2 * (i + k + 1)) x c) (ih (by omega)))
    exact (cohomologyCup_assoc _ _ _ _ _ _ _).symm

section Formula

variable [ContinuousSMul Circle Y] [CompactSpace Y] {J : Type} [Fintype J] {m : J → Fin q → ℕ}
  (hm : ∀ j i, m j i ≠ 0) (φ : ∀ j, C(CircleRep (m j), Y))
  (hφ : ∀ j (g : Circle) v, φ j (g • v) = g • φ j v) (ho : ∀ j, IsOpenEmbedding (φ j))
  (hd : Pairwise (Function.onFun Disjoint fun j ↦ range (φ j)))
  (hfix : fixedPoints Circle Y ⊆ ⋃ j, range (φ j))

include hm hd hfix

/-- **The localization formula at isolated fixed points.** Let the circle act continuously on the
compact Hausdorff space `Y`, and let `φ_j` be finitely many equivariant open embeddings of
representations with the positive weights `m_{j1}, …, m_{jq}` in `Y`, with disjoint images that
cover the fixed points. There is an `N₀` such that for every field `K` of characteristic zero with
`H^n(Y; K) = 0` for `n > 2q`, every linear form `ε` on `H^{2q}(Y; K)` and every `N ≥ N₀`: if
`α ∈ H^{2q}(Y_N; K)` restricts to `a_j c^q` at the fixed points `p_j = φ_j(0)`, then
`ε(α|_Y) = ∑_j a_j / (m_{j1} ⋯ m_{jq}) ε_j`. -/
theorem exists_isolated_eq : ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
    (∀ n, 2 * q < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ N, N₀ ≤ N →
    ∀ {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
      (hc : universalNumeration.IsLineEulerClass 1 c)
      (ε : CohomologyGroup K (TopCat.of Y) (2 * q) →ₗ[K] K) (z : ScalarSphere N)
      (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) Y)) (2 * q)) (a : J → K),
      (∀ j, pull ((pointTube (φ j) (hφ j) (ho j)).stage (ScalarSphere N)).core (2 * q) α =
        a j • pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1})
          (2 * q) (classPow c q)) →
      ε (pull (fiberIncl Y z) (2 * q) α) =
        ∑ j, a j / (∏ i, (m j i : K)) * pointMass hc (φ j) (hφ j) (ho j) ε := by
  obtain ⟨N₀, hN₀⟩ := exists_sum_integral_eq (fun j ↦ pointTube (φ j) (hφ j) (ho j)) hd hfix (2 * q)
  refine ⟨N₀, fun K _ _ hY N hN c hc ε z α a hα ↦ ?_⟩
  have key := hN₀ K hY N hN (r := fun _ ↦ 2 * q) (p := fun _ ↦ 0) ε z
    (fun j ↦ pointThom (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) hc (φ j) (hφ j) (ho j))
    (fun _ ↦ zero_add _) α (fun j ↦ (a j / ∏ i, (m j i : K)) • cohomologyOne) fun j ↦ by
      have h0 : (∏ i, (m j i : K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ ↦ Nat.cast_ne_zero.2 (hm j i)
      rw [hα, euler_pointThom, map_smul, map_smul, LinearMap.smul_apply,
        cohomologyCup_one_left, smul_smul, mul_div_cancel₀ _ h0]
  rw [← key]
  exact Finset.sum_congr rfl fun j _ ↦ integral_pointThom _ _ hc (φ j) (hφ j) (ho j) ε z _

/-- **The localization formula at isolated fixed points in lower degrees.** In the situation of
`exists_isolated_eq` let `α ∈ H^{2i}(Y_N; K)`, `i < q`, restrict to `a_j c^i` at the fixed points
`p_j`. Then `∑_j a_j / (m_{j1} ⋯ m_{jq}) ε_j = 0`. -/
theorem exists_isolated_eq_zero : ∃ N₀ : ℕ, ∀ (K : Type) [Field K] [CharZero K],
    (∀ n, 2 * q < n → ∀ a : CohomologyGroup K (TopCat.of Y) n, a = 0) → ∀ N, N₀ ≤ N →
    ∀ {c : CohomologyGroup K (TopCat.of (MilnorJoin.Base Circle)) 2}
      (hc : universalNumeration.IsLineEulerClass 1 c)
      (ε : CohomologyGroup K (TopCat.of Y) (2 * q) →ₗ[K] K) {i : ℕ} (_ : i < q)
      (α : CohomologyGroup K (TopCat.of (Stage (ScalarSphere N) Y)) (2 * i)) (a : J → K),
      (∀ j, pull ((pointTube (φ j) (hφ j) (ho j)).stage (ScalarSphere N)).core (2 * i) α =
        a j • pull (stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) PUnit.{1})
          (2 * i) (classPow c i)) →
      ∑ j, a j / (∏ i, (m j i : K)) * pointMass hc (φ j) (hφ j) (ho j) ε = 0 := by
  obtain ⟨N₀, hN₀⟩ := exists_isolated_eq hm φ hφ ho hd hfix
  refine ⟨N₀, fun K _ _ hY N hN c hc ε i hi α a hα ↦ ?_⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
  have hq : 2 * i + 2 * (k + 1) = 2 * q := by omega
  have hz : Nonempty (ScalarSphere N) := ⟨ScalarSphere.ofVec (EuclideanSpace.single 0 1) (by simp)⟩
  obtain ⟨z⟩ := hz
  let ρ (X : Type) [TopologicalSpace X] [MulAction Circle X] :=
    stageProj (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N) X
  have key := hN₀ K hY N hN hc ε z
    (cohomologyCup hq α (pull (ρ Y) (2 * (k + 1)) (classPow c (k + 1)))) a fun j ↦ by
      have e : pull ((pointTube (φ j) (hφ j) (ho j)).stage (ScalarSphere N)).core (2 * (k + 1))
          (pull (ρ Y) (2 * (k + 1)) (classPow c (k + 1))) =
            pull (ρ PUnit.{1}) (2 * (k + 1)) (classPow c (k + 1)) := by
        rw [← pull_comp, EquivariantTube.stage_core]
        exact congrArg (fun f ↦ pull f (2 * (k + 1)) (classPow c (k + 1)))
          (stageProj_comp_stageMap _ _ _ _)
      rw [pull_cup, hα, e, map_smul, LinearMap.smul_apply, ← pull_cup]
      subst hk
      exact congrArg (fun x ↦ a j • pull (ρ PUnit.{1}) _ x) (cup_classPow c i (k + 1) hq)
  rw [← key, pull_cup, pull_fiberIncl_pull_stageProj _ _ z (by omega), map_zero, map_zero]

end Formula

end TopComb.StageLocalization
