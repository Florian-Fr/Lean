module

public import TopComb.AlgebraicHelly.ShatterCechAmbient

/-! # Supported Čech cochains and their total exactness

The cochain complex on ambient-supported singular chains is identified
with the algebraic dual of the ordered Čech singular-chain total.
Its differential is the sum of the dual boundary and
restriction. This works for open families without finite-dimensionality
assumptions.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Limits Opposite TopologicalSpace Convexity

namespace TopComb.AlgebraicHelly
universe u

variable (X : TopCat.{u}) (K : Type u) [Field K]
variable {ι : Type u} [LinearOrder ι]
variable (A : ι → Opens X) (W : Opens X)

/-- The diagram of singular chains supported in the intersections of an open family. -/
abbrev openIntersectionDiagram :=
  singularIntersectionDiagram X K (fun i => (A i : Set X))

/-- Cochains in total Čech degree n on ambient-supported chains. -/
abbrev SupportedCechCoordinates (n : ℕ) :=
  ∀ p q : ℕ, p+q=n → ∀ s : {s : Finset ι // s.card=p+1},
    Module.Dual K ((openIntersectionDiagram X K A).effectiveSpace s.val q)

/-- Compare ambient-supported cochains to the dual of the
ordered Čech total. -/
def supportedCechToOrdered (hAW : ∀ i, A i ≤ W) {n : ℕ}
    (x : SupportedCechCoordinates X K A n) :
    OrderedCechCoordinates (K := K) (relativeCechOpen X A W) n :=
  fun p q h s => ModuleCat.ofHom ((x p q h s).comp
    (relativeCechChainEquiv X K A W hAW s.val (Finset.card_pos.mp (by rw [s.property]; omega)) q).toLinearMap)

/-- The reverse coefficientwise comparison. -/
def supportedCechFromOrdered (hAW : ∀ i, A i ≤ W) {n : ℕ}
    (x : OrderedCechCoordinates (K := K) (relativeCechOpen X A W) n) :
    SupportedCechCoordinates X K A n :=
  fun p q h s => (x p q h s).hom.comp
    (relativeCechChainEquiv X K A W hAW s.val (Finset.card_pos.mp (by rw [s.property]; omega)) q).symm.toLinearMap

@[simp] theorem supportedCechFromOrdered_toOrdered (hAW : ∀ i, A i ≤ W) {n : ℕ}
    (x : SupportedCechCoordinates X K A n) :
    supportedCechFromOrdered X K A W hAW (supportedCechToOrdered X K A W hAW x) = x := by
  funext p q h s
  apply LinearMap.ext
  intro z
  change x p q h s
    (relativeCechChainEquiv X K A W hAW s.val _ q
      ((relativeCechChainEquiv X K A W hAW s.val _ q).symm z)) = _
  rw [LinearEquiv.apply_symm_apply]

@[simp] theorem supportedCechToOrdered_fromOrdered (hAW : ∀ i, A i ≤ W) {n : ℕ}
    (x : OrderedCechCoordinates (K := K) (relativeCechOpen X A W) n) :
    supportedCechToOrdered X K A W hAW (supportedCechFromOrdered X K A W hAW x) = x := by
  funext p q h s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (x p q h s).hom
    ((relativeCechChainEquiv X K A W hAW s.val _ q).symm
      (relativeCechChainEquiv X K A W hAW s.val _ q z)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The differential on ambient-supported cochains. -/
def supportedCechD (hAW : ∀ i, A i ≤ W) (n : ℕ) (x : SupportedCechCoordinates X K A n) :
    SupportedCechCoordinates X K A (n+1) :=
  supportedCechFromOrdered X K A W hAW (orderedCechCoordinateD (relativeCechOpen X A W) n
    (supportedCechToOrdered X K A W hAW x))

/-- A mixed cochain entry of the supported total differential. -/
theorem supportedCechD_succ_succ [CharP K 2] (hAW : ∀ i, A i ≤ W) (p q : ℕ)
    (x : SupportedCechCoordinates X K A (p+q+1)) (s : {s : Finset ι // s.card=p+2}) :
    supportedCechD X K A W hAW (p+q+1) x (p+1) (q+1) (by omega) s =
      (∑ i : s.val, (x p (q+1) (by omega)
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩).comp
          ((openIntersectionDiagram X K A).effectiveRestriction (s.val.erase_subset i.val) (q+1))) +
      (x (p+1) q (by omega) s).comp ((openIntersectionDiagram X K A).effectiveBoundary s.val q) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechD supportedCechFromOrdered
  rw [orderedCechCoordinateD_succ_succ]
  simp only [LinearMap.comp_apply, ModuleCat.hom_add, ModuleCat.hom_sum, 
    LinearMap.add_apply, LinearMap.sum_apply, supportedCechToOrdered, 
    LinearEquiv.coe_coe]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    change (x p (q+1) (by omega) ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩)
      (relativeCechChainEquiv X K A W hAW (s.val.erase i) _
        (q+1) (((CechSingular (K := K) (relativeCechOpen X A W)).map
          (homOfLE (s.val.erase_subset i.val)).op).f (q+1)
          ((relativeCechChainEquiv X K A W hAW s.val _ (q+1)).symm z))) = _
    rw [relativeCechChainEquiv_restriction X K A W hAW (s.val.erase_subset i.val) (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem i.property, s.property]; omega)) ⟨i.val,i.property⟩, LinearEquiv.apply_symm_apply]
  · change (x (p+1) q (by omega) s)
      (relativeCechChainEquiv X K A W hAW s.val _ q
        (((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s.val)).d (q+1) q
          ((relativeCechChainEquiv X K A W hAW s.val _ (q+1)).symm z))) = _
    rw [relativeCechChainEquiv_boundary, LinearEquiv.apply_symm_apply]

/-- The first column has no preceding horizontal cochain. -/
theorem supportedCechD_zero_succ (hAW : ∀ i, A i ≤ W) (q : ℕ)
    (x : SupportedCechCoordinates X K A q) (s : {s : Finset ι // s.card=1}) :
    supportedCechD X K A W hAW q x 0 (q+1) (by omega) s =
      (x 0 q (by omega) s).comp ((openIntersectionDiagram X K A).effectiveBoundary s.val q) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechD supportedCechFromOrdered
  rw [orderedCechCoordinateD_zero_succ]
  simp only [LinearMap.comp_apply,  supportedCechToOrdered,
     LinearEquiv.coe_coe]
  change (x 0 q (by omega) s) (relativeCechChainEquiv X K A W hAW s.val _ q
        (((CechSingular (K := K) (relativeCechOpen X A W)).obj (op s.val)).d (q+1) q
          ((relativeCechChainEquiv X K A W hAW s.val _ (q+1)).symm z))) = _
  rw [relativeCechChainEquiv_boundary, LinearEquiv.apply_symm_apply]

/-- The bottom row has no preceding vertical cochain. -/
theorem supportedCechD_succ_zero [CharP K 2] (hAW : ∀ i, A i ≤ W) (p : ℕ)
    (x : SupportedCechCoordinates X K A p) (s : {s : Finset ι // s.card=p+2}) :
    supportedCechD X K A W hAW p x (p+1) 0 (by omega) s =
      ∑ i : s.val, (x p 0 (by omega)
        ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩).comp
          ((openIntersectionDiagram X K A).effectiveRestriction (s.val.erase_subset i.val) 0) := by
  apply LinearMap.ext
  intro z
  unfold supportedCechD supportedCechFromOrdered
  rw [orderedCechCoordinateD_succ_zero]
  simp only [LinearMap.comp_apply, ModuleCat.hom_sum,  LinearMap.sum_apply,
    supportedCechToOrdered,  LinearEquiv.coe_coe]
  apply Finset.sum_congr rfl
  intro i hi
  change (x p 0 (by omega) ⟨s.val.erase i, by rw [Finset.card_erase_of_mem i.property, s.property]; omega⟩)
      (relativeCechChainEquiv X K A W hAW (s.val.erase i) _
        0 (((CechSingular (K := K) (relativeCechOpen X A W)).map
          (homOfLE (s.val.erase_subset i.val)).op).f 0
          ((relativeCechChainEquiv X K A W hAW s.val _ 0).symm z))) = _
  rw [relativeCechChainEquiv_restriction X K A W hAW (s.val.erase_subset i.val) (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem i.property, s.property]; omega)) ⟨i.val,i.property⟩, LinearEquiv.apply_symm_apply]

/-- The supported Čech total has zero positive-degree cohomology
where the union has zero singular homology. -/
theorem supportedCech_exact (hAW : ∀ i, A i ≤ W)
    (hcov : ⋃ i, (relativeCechOpen X A W i : Set W) = Set.univ)
    (q : ℕ) (hq : IsZero (((singularHomologyFunctor (ModuleCat.{u} K) (q+1)).obj
      (CechCoeff K)).obj (TopCat.of W)))
    (x : SupportedCechCoordinates X K A (q+1))
    (hx : supportedCechD X K A W hAW (q+1) x = fun _ _ _ _ => 0) :
    ∃ y : SupportedCechCoordinates X K A q, supportedCechD X K A W hAW q y = x := by
  have hx' := congrArg (supportedCechToOrdered X K A W hAW) hx
  rw [supportedCechD, supportedCechToOrdered_fromOrdered] at hx'
  have h0 : supportedCechToOrdered X K A W hAW (fun _ _ _ _ => 0 :
      SupportedCechCoordinates X K A (q+2)) = fun _ _ _ _ => 0 := by
    funext p r h s
    apply ModuleCat.hom_ext
    change (0 : Module.Dual K _) ∘ₗ _ = 0
    exact LinearMap.zero_comp _
  rw [h0] at hx'
  obtain ⟨y,hy⟩ := orderedCechCoordinate_exact (relativeCechOpen X A W) hcov q hq _ hx'
  refine ⟨supportedCechFromOrdered X K A W hAW y, ?_⟩
  rw [supportedCechD, supportedCechToOrdered_fromOrdered, hy, supportedCechFromOrdered_toOrdered]

end TopComb.AlgebraicHelly
