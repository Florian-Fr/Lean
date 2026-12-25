module

public import TopComb.GenusLocalization.FibreComparison

/-!
# The class of the normal bundle of the fixed set of an element

Let `ξ` be the normal bundle of a component `N` of the fixed set of `w = z²` in `M`, over which an
invariant tube is given, and let `B ⊆ N` be a component of the fixed set of the circle. The
splitting of `ξ|_B` by weights gives a class `u_B` of `ξ|_B` over a stage.

* `TopComb.GenusLocalization.restrictClass`: the restriction to `ξ|_B` of a class of `ξ` over a
  stage;
* `TopComb.GenusLocalization.eq_zero_of_supportPull_stageVector`: a class of `ξ|_B` over a stage, of
  the degree of the rank, is determined by its restriction to one fibre of `ξ|_B`. So every such
  class is a multiple of `u_B`.
-/

@[expose] public section

noncomputable section

open Set Function Manifold MulAction TauCeti Module Bundle Topology unitInterval TopologicalSpace

open scoped ContDiff Manifold ComplexConjugate Finset

namespace TopComb.GenusLocalization

open StageLocalization StageTangent CircleSigns ComplexProjectionBundle

section Restriction

variable {M : Type} [TopologicalSpace M] [MulAction Circle M] [ContinuousSMul Circle M] {EM : Type}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [ChartedSpace HM M] {A EA : Type} [TopologicalSpace A]
  [NormedAddCommGroup EA]
  [NormedSpace ℝ EA] {HA : Type} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA A] [MulAction Circle A] {EC : Type} [NormedAddCommGroup EC]
  [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC] {I₁ : ModelWithCorners ℝ EC HC}
  [ChartedSpace HC Circle] (ξ : SmoothGVectorBundle.{0, 0, 0} I₁ IA Circle A) {f : A → M}
  {φ : ξ.Total → M} (hφ : IsInvariantTube Circle IA IM f φ) (hcl : IsClosed (range f)) {B : Type}
  [TopologicalSpace B] [MulAction Circle B] [ContinuousSMul Circle B] {ι : C(B, A)}
  (hι : ∀ (g : Circle) x, ι (g • x) = g • ι x) {N : ℕ} {K : Type} [CommRing K]

/-- The map of the total spaces of `ι^* ξ` and `ξ` over a stage. -/
def stageTotal (N : ℕ) : C(Stage (ScalarSphere N) (restrictedTube ξ hι).Total,
    Stage (ScalarSphere N) (smoothTube ξ hφ hcl).Total) :=
  stageMap (X := (restrictedTube ξ hι).Total) (Y := (smoothTube ξ hφ hcl).Total) (ScalarSphere N)
    (RestrictedTotal.toTotal ξ hι) fun _ _ ↦ rfl

theorem mem_support_stageTotal (y : Stage (ScalarSphere N) (restrictedTube ξ hι).Total)
    (h : stageTotal ξ hφ hcl hι N y ∈ ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).support) :
    y ∈ ((restrictedTube ξ hι).stage (ScalarSphere N)).support := by
  induction y using Quotient.inductionOn with | _ y
  refine (restrictedTube ξ hι).stageMk_mem_support.2 ?_
  obtain ⟨x, hx⟩ := (smoothTube ξ hφ hcl).stageMk_mem_support.1 h
  obtain ⟨y, ⟨⟨x', ⟨y', v⟩⟩, h'⟩⟩ := y
  obtain rfl : y' = ι x' := h'
  obtain rfl : x = ι x' := congrArg TotalSpace.proj hx
  exact ⟨x', RestrictedTotal.ext rfl hx⟩

/-- **The restriction of a class** of `ξ` over a stage to `ι^* ξ`. -/
def restrictClass {k : ℕ} (s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup K k) :
    ((restrictedTube ξ hι).stage (ScalarSphere N)).ThomGroup K k :=
  supportPull (stageTotal ξ hφ hcl hι N) (mem_support_stageTotal ξ hφ hcl hι) k s

theorem euler_restrictClass {k : ℕ}
    (s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup K k) :
    Tube.euler (restrictClass ξ hφ hcl hι s) =
      pull (stageMap (ScalarSphere N) ι hι) k (Tube.euler s) :=
  Tube.euler_supportPull (τ := (smoothTube ξ hφ hcl).stage (ScalarSphere N))
    (τ' := (restrictedTube ξ hι).stage (ScalarSphere N))
    (stageMap (ScalarSphere N) ι hι) (stageTotal ξ hφ hcl hι N)
      (mem_support_stageTotal ξ hφ hcl hι) (fun b ↦ Quotient.inductionOn b fun _ ↦ rfl) s

theorem fiberIncl_mem_support {S : Type} [TopologicalSpace S] [MulAction Circle S]
    [ContinuousConstSMul Circle S] {s : S} {x : A} {v : ξ.Fiber x}
    (h : fiberIncl (smoothTube ξ hφ hcl).Total s (⟨x, v⟩ : ξ.Total) ∈
      ((smoothTube ξ hφ hcl).stage S).support) : v = 0 := by
  obtain ⟨y, hy⟩ := (smoothTube ξ hφ hcl).stageMk_mem_support.1 h
  obtain rfl : y = x := congrArg TotalSpace.proj hy
  exact (TotalSpace.mk_injective (F := ξ.Model) _ hy).symm

section Vectors

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (z₀ : ScalarSphere N)
  {x : B} (β : Z ≃ₗ[ℝ] ξ.Fiber (ι x)) (hβ : Continuous fun z ↦ (⟨ι x, β z⟩ : ξ.Total))

/-- The restriction to a fibre of the restricted class. -/
theorem supportPull_restrictClass {k : ℕ}
    (s : ((smoothTube ξ hφ hcl).stage (ScalarSphere N)).ThomGroup K k) :
    supportPull (A := {0}) (stageVector ξ hι z₀ x β hβ)
        (fun _ h ↦ β.map_eq_zero_iff.1 ((stageVector_mem_support ξ hι).1 h)) k
          (restrictClass ξ hφ hcl hι s) =
      supportPull (A := {0}) ((fiberIncl (smoothTube ξ hφ hcl).Total z₀).comp ⟨_, hβ⟩)
        (fun _ h ↦ β.map_eq_zero_iff.1 (fiberIncl_mem_support ξ hφ hcl h)) k s :=
  supportPull_comp (stageTotal ξ hφ hcl hι N) (mem_support_stageTotal ξ hφ hcl hι) _ _ _ _
    (fun _ ↦ rfl) k s

/-- **Uniqueness.** A class of `ι^* ξ` over a stage, of the degree of the rank of `ξ`, is zero if
its restriction to one fibre is, if the base is path connected. -/
theorem eq_zero_of_supportPull_stageVector [PathConnectedSpace B] {k : ℕ} (hk : 0 < k)
    (hrank : finrank ℝ ξ.Model = k)
    (a : ((restrictedTube ξ hι).stage (ScalarSphere N)).ThomGroup K k)
    (h : supportPull (A := {0}) (stageVector ξ hι z₀ x β hβ)
      (fun _ h ↦ β.map_eq_zero_iff.1 ((stageVector_mem_support ξ hι).1 h)) k a = 0) : a = 0 := by
  subst hrank
  have : ContinuousSMul Circle (restrictedTube ξ hι).Total :=
    RestrictedTotal.instContinuousSMulCircle ξ hι
  let e : (restrictedTube ξ hι).Total ≃ₜ TotalSpace ξ.Model (ι *ᵖ ξ.Fiber) :=
    RestrictedTotal.homeomorph ξ hι
  have he : ∀ y, y ∈ (restrictedTube ξ hι).support ↔ (e y).2 = 0 :=
    RestrictedTotal.mem_range_zero ξ hι
  refine (bijective_supportPull_fiberIncl K (ScalarSphere.toJoin N) (ScalarSphere.toJoin_smul N)
    (T := (restrictedTube ξ hι).Total) e he (fun z ↦ (restrictedTube ξ hι).stageMk_mem_support)
      hk z₀).1 ?_
  refine Eq.trans ?_ (map_zero _).symm
  refine eq_zero_of_supportPull_fiber K e he x _ ?_
  -- the isomorphism `β` of the fibre
  let L : ξ.Model ≃L[ℝ] ξ.Fiber (ι x) :=
    (VectorBundle.continuousLinearEquivAt ℝ ξ.Model ξ.Fiber (ι x)).symm
  have hβc : Continuous β := by
    rw [(FiberBundle.totalSpaceMk_isInducing ξ.Model ξ.Fiber (ι x)).continuous_iff]
    exact hβ
  have hβc' : Continuous β.symm := by
    have h₁ : Continuous (β.symm.toLinearMap ∘ₗ L.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    refine (h₁.comp L.symm.continuous).congr fun v ↦ ?_
    exact congrArg β.symm (L.apply_symm_apply v)
  let g : C(Z, ξ.Fiber (ι x)) := ⟨β, hβc⟩
  let g' : C(ξ.Fiber (ι x), Z) := ⟨β.symm, hβc'⟩
  have hg : Bijective (supportPull (K := K) (A := {0}) (B := {0}) g
      (fun _ ↦ β.map_eq_zero_iff.1) (finrank ℝ ξ.Model)) :=
    bijective_rel_of_inverse K (mapsTo_compl_of_preimage g fun _ ↦ β.map_eq_zero_iff.1)
      (mapsTo_compl_of_preimage g' fun _ ↦ β.symm.map_eq_zero_iff.1) β.symm_apply_apply
        β.apply_symm_apply _
  refine hg.1 (Eq.trans ?_ (map_zero _).symm)
  have hm (z : Z) (hz : fiberMap e x (g z) ∈ (restrictedTube ξ hι).support) :
      z ∈ ({0} : Set Z) := β.map_eq_zero_iff.1 ((fiberMap_mem e he (b := x)).1 hz)
  refine (supportPull_comp (fiberMap e x) (fun _ ↦ (fiberMap_mem e he).1) g _
    ((fiberMap e x).comp g) hm (fun _ ↦ rfl) _ _).trans ?_
  exact (supportPull_comp (fiberIncl (restrictedTube ξ hι).Total z₀)
    (fun _ ↦ (restrictedTube ξ hι).stageMk_mem_support.1) ((fiberMap e x).comp g) hm
      (stageVector ξ hι z₀ x β hβ) _ (fun _ ↦ rfl) _ a).trans h

end Vectors

end Restriction

/-! ### Numbers of coordinates -/

section Count

/-- A product over the coordinates of a weight frame is a product over the weights. -/
@[to_additive /-- A sum over the coordinates of a weight frame is a sum over the weights. -/]
theorem prod_coordinates {R : Type*} [CommMonoid R] {q m : ℕ} {k : Fin q → ℕ} {r : Fin m → ℕ}
    (hk : ∀ j, k j ≤ m) (hr : ∀ i : Fin m, #{j | k j = i + 1} = r i) (g : ℕ → R) (hg : g 0 = 1) :
    ∏ j, g (k j) = ∏ i : Fin m, g (i + 1) ^ r i := by
  have h₁ : ∏ j, g (k j) = ∏ i ∈ Finset.range (m + 1), ∏ j with k j = i, g (k j) :=
    (Finset.prod_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_range_succ_iff.2 (hk j)) _).symm
  have h₂ (i : ℕ) : ∏ j with k j = i, g (k j) = g i ^ #{j | k j = i} := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun j hj ↦ congrArg g (Finset.mem_filter.1 hj).2
  rw [h₁, Finset.prod_range_succ', h₂ 0, hg, one_pow, mul_one, Finset.prod_range]
  exact Finset.prod_congr rfl fun i _ ↦ (h₂ _).trans (by rw [hr])

end Count

end TopComb.GenusLocalization
