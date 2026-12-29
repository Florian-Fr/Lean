module

public import TopComb.TopologicalPach.CompactField
public import TopComb.TopologicalPach.Pullback
public import TopComb.FramedManifolds.EndDuality
public import TopComb.Cohomology.PoincareDuality

/-! # Intermediate cohomology forces zero pullback in top degree

Poincaré duality over the integral chains with field-valued cochains supplies
a nonzero cup product for each nonzero intermediate class of a closed oriented
manifold. The cochain comparison is compatible with cup products in arbitrary
characteristic. Since top cohomology is one-dimensional, all its classes are
multiples of such a product, hence pull back trivially to a highly connected
complex of the same dimension.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Module MonoidalCategory Set TauCeti Topology TopologicalSpace AlgebraicTopology
open TopComb.Postnikov (H pull)
open TopComb.FramedManifolds

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {R : Type} [Field R]
local notation "K" => ModuleCat.of R R
set_option quotPrecheck false in
local notation "ℤ₀" => ModuleCat.of ℤ (ULift.{0} ℤ)

variable {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]

/-- For every nonzero field-valued cohomology class on a closed oriented manifold,
some complementary class has nonzero cup product with it. -/
theorem exists_nonzero_complementary_cup {d p q : ℕ} (hd : finrank ℝ E = d)
    (o : HomologicalOrientation M E d) (h : p+q=d)
    (a : AbsH R M p) (ha : a ≠ 0) :
    ∃ b : AbsH R M q, cohomologyCup h a b ≠ 0 := by
  let X := TopCat.of M
  let F := intCoeff R
  obtain ⟨a₀,ha₀⟩ := (bijective_unlift (k := R) (X := X) (n := p)).2 (toInt p a)
  have hane : a₀ ≠ 0 := by
    intro hz
    exact ha (bijective_toInt.1 (by rw [← ha₀,hz,map_zero,map_zero]))
  let y : IntHomology R X q := X.singularCap ℤ (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv
    (ρ_ F).hom p q d h a₀ (o.fundamentalClass hd)
  have hcap := o.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv hd F p q h a₀
  have hy : y ≠ 0 := by
    intro hzero
    apply hane
    have hzero' : o.dualityMap hd F p q h
        ((TopCat.compactSupportCohomologyIsoOfCompactSpace p).inv a₀) = 0 := hcap.trans hzero
    have hi := (TopComb.bijective_dualityMap o hd F p q h).1
    have h₁ := hi (hzero'.trans (map_zero _).symm)
    have h₂ := congrArg (TopCat.compactSupportCohomologyIsoOfCompactSpace p).hom h₁
    rw [Iso.inv_hom_id_apply,map_zero] at h₂
    exact h₂
  obtain ⟨β,hβ⟩ := exists_evalExtend_ne_zero y hy
  obtain ⟨b,hb⟩ := (bijective_toInt (k := R) (X := M) (n := q)).2 β
  refine ⟨b,fun hzero => hβ ?_⟩
  let c := X.singularCup ℤ (S := 𝟙_ (ModuleCat.{0} ℤ)) (ρ_ ℤ₀).inv
    (mulPairing R) p q d h a₀ β
  have hc : unlift X d c = toInt d (cohomologyCup h a b) := by
    rw [show c = X.singularCup ℤ (ρ_ ℤ₀).inv (mulPairing R) p q d h a₀ β from rfl,
      unlift_cup,ha₀,← hb,toInt_cohomologyCup]
  have hc₀ : c = 0 := (bijective_unlift (k := R) (X := X) (n := d)).1
    (by rw [hc,hzero,map_zero,map_zero])
  have he := ConcreteCategory.congr_hom (cap_evalExtend (X := X) (ρ_ ℤ₀).inv h a₀ β)
    (o.fundamentalClass hd)
  change evalExtend β y = X.singularKronecker ℤ d c (o.fundamentalClass hd) at he
  rw [hc₀,map_zero] at he
  exact he.trans (by rfl)

variable [ConnectedSpace M]

/-- Any nonzero top cohomology class generates the top cohomology over a field,
provided the closed connected manifold has nonzero top homology. -/
theorem exists_smul_of_nonzero_top {d : ℕ} (hd : finrank ℝ E = d)
    {μ : ((TopCat.toSSet.obj (TopCat.of M)).homology K d : ModuleCat.{0} R)}
    (hμ : μ ≠ 0) {c : H M K d} (hc : c ≠ 0) (u : H M K d) :
    ∃ r : R, r • c = u := by
  obtain ⟨x⟩ : Nonempty M := inferInstance
  let e := fieldTopHomologyEquiv R hd x hμ
  let v := e.symm 1
  let k := (TopCat.of M).singularCohomologyDualEquiv (k := R) d
  have hv : v ≠ 0 := e.symm.map_ne_zero_iff.2 one_ne_zero
  have hcv : k c v ≠ 0 := by
    intro hz
    apply hc
    apply k.injective
    apply field_linear_eval_injective R e hv
    change k c v = k 0 v
    rw [map_zero,LinearMap.zero_apply]
    exact hz
  refine ⟨(k u v)/(k c v), k.injective ?_⟩
  apply field_linear_eval_injective R e hv
  change k ((k u v / k c v) • c) v = k u v
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hcv]

/-- A simply connected closed manifold with a nonzero intermediate cohomology class
over a field has zero top-degree pullbacks from any domain connected through degree d-1. -/
theorem pull_top_eq_zero_of_intermediate_cohomology [SimplyConnectedSpace M]
    {X : Type} [TopologicalSpace X] {d p : ℕ} (hd : finrank ℝ E = d)
    (hX : IsConnBelow d X) (hp : 0 < p) (hpd : p < d) (f : C(X,M))
    (a : H M K p) (ha : a ≠ 0) (u : H M K d) :
    pull f K d u = 0 := by
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := M) hd
  obtain ⟨μ,hμ⟩ := exists_nonzero_field_top_simplyConnected R (M := M) hd (by omega)
  have hpq : p+(d-p)=d := by omega
  obtain ⟨b,hb⟩ := exists_nonzero_complementary_cup hd o hpq a ha
  obtain ⟨r,hr⟩ := exists_smul_of_nonzero_top hd hμ hb u
  rw [← hr,map_smul]
  have hz : pull f K d (cohomologyCup hpq a b) = 0 :=
    pull_cup_eq_zero hX hp hpd f (λ_ K).hom hpq a b
  rw [hz,smul_zero]

end TopComb.TopologicalPach
