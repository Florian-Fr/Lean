module

public import TopComb.TransformationGroups.TrivialPrincipalBundle
public import TopComb.TransformationGroups.OverHigherDisksNormalizer

/-!
# A `U(n)`-space over `D³` with trivial invariant `[τ]*`

G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press, 1972), Exercise V.9
(p. 295) and Corollary V.7.3 (p. 263). For closed subgroups `H ⊆ K` of `G`, `N = N(H)/H`,
`S = (N(H) ∩ N(K))/H`, and a collar of `B` in `X`, the product bundles `P = N × X₁` and
`Q = S × B` with the map `f : Q → P|B₁`, `(s, b) ↦ (s, c(b, 1))`, are data for the space
`Y(ρ, (Q, f))` with trivial `ρ` and constant `τ`.

* `TopComb.productReduction`: the map `f`, an `S`-reduction of `P|B₁`
  (`TopComb.isReduction_productReduction`).
* `TopComb.trivialDiskSpaceOver`: the resulting `U(n)`-space over `D³`, `n ≥ 2`, with orbit type
  `U(n)/U(n-1)` over `S²` and `U(n)/U(n-2)` over the interior.
* `TopComb.nonempty_selfEquivalenceClasses_trivialDiskSpaceOver`: its self-equivalences over `D³`
  up to homotopy correspond to `π₃(U(2)) ≅ ℤ`.
-/

@[expose] public section

noncomputable section

open Set Metric Function MulAction Matrix Topology
open scoped TopComb.SecondClassification

namespace TopComb

/-! ### The reduction `S × B → N × B₁` -/

section Reduction

open TrivialPrincipal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H K : Subgroup G}
  (hHK : H ≤ K) {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] (c : BoundaryCollar B X)

variable (H) in
/-- **The bundle `P = N × X₁`**, `N = N(H)/H`. -/
abbrev ProductRegular : Type _ :=
  TrivialPrincipal (NormalizerQuotient H) c.regular

variable (H) in
theorem hasEquivariantCharts_productRegular :
    HasEquivariantCharts (NormalizerQuotient H) (proj : ProductRegular H c → c.regular) :=
  TrivialPrincipal.hasEquivariantCharts

/-- **The map `S × B → P|B₁`, `(s, b) ↦ (s, c(b, 1))`.** -/
def productReduction (q : TrivialPrincipal (normalizerInfQuotient hHK) B) :
    regularTop c (hasEquivariantCharts_productRegular H c) :=
  ⟨homeomorph (((homeomorph.symm q).1 : NormalizerQuotient H), c.top (proj q)), proj q, rfl⟩

theorem coe_productReduction_homeomorph (s : normalizerInfQuotient hHK) (b : B) :
    (productReduction hHK c (homeomorph (s, b)) : ProductRegular H c) = homeomorph (s.1, c.top b) :=
  rfl

/-- **`(s, b) ↦ (s, c(b, 1))` is an `S`-reduction of `P|B₁`.** -/
theorem isReduction_productReduction :
    IsReduction (normalizerInfQuotient hHK) proj
      (regularTopProj c (hasEquivariantCharts_productRegular H c)) (productReduction hHK c) where
  hasEquivariantCharts := TrivialPrincipal.hasEquivariantCharts
  continuous := (homeomorph.continuous.comp
    ((continuous_subtype_val.comp (continuous_fst.comp homeomorph.symm.continuous)).prodMk
      (c.top.continuous.comp continuous_proj))).subtype_mk _
  proj_apply q := by
    rw [regularTopProj, bundleRestrictProj_eq_iff]
    rfl
  map_smul s q := by
    obtain ⟨⟨s', b⟩, rfl⟩ := homeomorph.surjective q
    refine Subtype.ext ?_
    rw [← homeomorph_mul, SubMulAction.val_smul, coe_productReduction_homeomorph,
      coe_productReduction_homeomorph, ← homeomorph_mul]
    rfl

/-- **`[τ]*` is trivial**: `(1, c(b, 1)) ∈ f(S × B)` for all `b`. -/
theorem one_mem_range_productReduction (b : B) :
    (homeomorph (1, c.top b) : ProductRegular H c) ∈
      range fun q => (productReduction hHK c q : ProductRegular H c) :=
  ⟨homeomorph (1, b), rfl⟩

attribute [local instance] balancedProductSMulLeft

/-- The `G`-action on `Y(ρ, (S × B, f))` for `P = N × X₁`. -/
@[instance_reducible]
def productSpaceAction {τ : X → OrbitType G}
    (hτH : ∀ x, (∀ b, x ≠ c.onI (b, 0)) → τ x = OrbitType.mk H) :
    MulAction G (secondClassSpace hHK c (hasEquivariantCharts_productRegular H c)
      (isReduction_productReduction hHK c) hτH) :=
  inferInstance

end Reduction

/-! ### The `U(n)`-space over `D³` -/

section Disk

open TrivialPrincipal

/-- The disk `D³`. -/
local notation "𝔻³" => closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The sphere `S²`. -/
local notation "𝕊²" => sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

variable {n : ℕ}

theorem diagonalStructure_diskCollar_zero (hn : 2 ≤ n) (b : 𝕊²) :
    diagonalStructure hn ((ballCollar 2).onI (b, 0)) = OrbitType.mk (lineStabilizer n) := by
  refine diagonalStructure_of_norm_eq_one hn ?_
  rw [diskCollar_onI, coe_polar, norm_smul, norm_eq_of_mem_sphere]
  simp [unitRadius]

theorem diagonalStructure_of_ne (hn : 2 ≤ n) (x : 𝔻³)
    (hx : ∀ b, x ≠ (ballCollar 2).onI (b, 0)) :
    diagonalStructure hn x = OrbitType.mk (pairStabilizer n) := by
  refine diagonalStructure_of_norm_lt hn
    (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => ?_)
  refine hx ⟨x.1, mem_sphere_zero_iff_norm.2 h⟩ (Subtype.ext ?_)
  rw [diskCollar_onI, coe_polar]
  simp [unitRadius]

theorem t2Space_normalizerQuotient_pairStabilizer :
    T2Space (NormalizerQuotient (pairStabilizer n)) :=
  t2Space_normalizerQuotient isClosed_pairStabilizer

/-- **The `U(n)`-space `Y(ρ, (S × S², f))` over `D³`** for the product bundle `P = N × X₁`. -/
def TrivialDiskSpace (hn : 2 ≤ n) : Type :=
  secondClassSpace pairStabilizer_le (ballCollar 2)
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isReduction_productReduction pairStabilizer_le (ballCollar 2)) (diagonalStructure_of_ne hn)

attribute [local instance] balancedProductSMulLeft

instance (hn : 2 ≤ n) : TopologicalSpace (TrivialDiskSpace hn) :=
  inferInstanceAs (TopologicalSpace (secondClassSpace pairStabilizer_le (ballCollar 2)
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isReduction_productReduction pairStabilizer_le (ballCollar 2))
    (diagonalStructure_of_ne hn)))

instance (hn : 2 ≤ n) : MulAction (unitaryGroup (Fin n) ℂ) (TrivialDiskSpace hn) :=
  productSpaceAction pairStabilizer_le (ballCollar 2) (diagonalStructure_of_ne hn)

instance t2Space_trivialDiskSpace (hn : 2 ≤ n) : T2Space (TrivialDiskSpace hn) :=
  have := t2Space_normalizerQuotient_pairStabilizer (n := n)
  t2Space_secondClassSpace pairStabilizer_le (ballCollar 2)
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer isClosed_lineStabilizer
    (diagonalStructure_of_ne hn) (isReduction_productReduction pairStabilizer_le (ballCollar 2))

instance continuousSMul_trivialDiskSpace (hn : 2 ≤ n) :
    ContinuousSMul (unitaryGroup (Fin n) ℂ) (TrivialDiskSpace hn) :=
  continuousSMul_secondClassSpace pairStabilizer_le (ballCollar 2)
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer isClosed_lineStabilizer
    (diagonalStructure_of_ne hn) (isReduction_productReduction pairStabilizer_le (ballCollar 2))

/-- **A `U(n)`-space over `D³` with trivial invariant**, `n ≥ 2`, with the orbit structure of
`S^{4n-1}`: `U(n)/U(n-1)` over `S²` and `U(n)/U(n-2)` over the interior. -/
def trivialDiskSpaceOver (hn : 2 ≤ n) :
    SpaceOver (diagonalStructure hn) (TrivialDiskSpace hn) :=
  secondClassSpaceOver pairStabilizer_le (ballCollar 2)
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isReduction_productReduction pairStabilizer_le (ballCollar 2))
    (isFiniteDimRealLieGroup_unitaryGroup_fin n) isClosed_pairStabilizer isClosed_lineStabilizer
    (diagonalStructure_diskCollar_zero hn) (diagonalStructure_of_ne hn)

/-- **The self-equivalences over `D³` of the space with trivial invariant correspond, up to
homotopy, to `π₃(U(2)) ≅ ℤ`** (Bredon, *Introduction to Compact Transformation Groups*,
Exercise V.9 (p. 295) and Corollary V.7.3 (p. 263)). -/
theorem nonempty_selfEquivalenceClasses_trivialDiskSpaceOver (hn : 2 ≤ n) :
    Nonempty ((trivialDiskSpaceOver hn).SelfEquivalenceClasses ≃
      HomotopyGroup (Fin 3) (unitaryGroup (Fin 2) ℂ) 1) :=
  have := t2Space_normalizerQuotient_pairStabilizer (n := n)
  (nonempty_homotopyGroup_equiv_selfEquivalenceClasses
    (hasEquivariantCharts_productRegular (pairStabilizer n) (ballCollar 2))
    (isReduction_productReduction pairStabilizer_le (ballCollar 2)) (diagonalStructure_of_ne hn)
    (diagonalStructure_diskCollar_zero hn) hn homeomorph homeomorph_mul proj_homeomorph
    (one_mem_range_productReduction pairStabilizer_le (ballCollar 2))).map Equiv.symm

end Disk

end TopComb
