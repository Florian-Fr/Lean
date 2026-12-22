module

public import TopComb.GCW.DifferenceHomotopy
public import TauCeti.Algebra.Homology.LinearYoneda
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The equivariant obstruction class on the image of restriction

The target is equivariant cellular cohomology with coefficients in the homology
representation of the target. Quotienting maps on the n-skeleton by equivariant homotopy
on the lower skeleton models the image of restriction in tom Dieck II(3.10). The
obstruction class descends to this quotient and kills all further restrictions.
When the cellular boundary in degree n+1 is zero, the extension theorem for vanishing
cochains gives the converse with integral coefficients, under its connectivity
and freeness hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb.RelGCWComplex

section Class

universe u

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]
  {Y : Type u} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {n : ℕ}

/-- The obstruction class of an equivariant map on the n-skeleton. -/
def obstructionClass (a : SkeletonGMap K (Y := Y) n) :
    K.cellularCohomology R (homologyRep G R Y n) (n + 1) :=
  let L := K.cellularCochains R (homologyRep G R Y n)
  L.homologyπ (n + 1) (L.moduleCatCyclesMk (n := n + 1) (K.obstructionCochain R a)
    (n + 2) (by simp) (K.obstructionCochain_mem_cycles R a))

theorem obstructionClass_eq_iff (a b : SkeletonGMap K (Y := Y) n) :
    K.obstructionClass R a = K.obstructionClass R b ↔
      ∃ c : (K.cellularChains R).X n ⟶ homologyRep G R Y n,
        (K.cellularChains R).d (n + 1) n ≫ c =
          K.obstructionCochain R a - K.obstructionCochain R b := by
  unfold obstructionClass
  dsimp only
  erw [HomologicalComplex.moduleCat_homologyπ_eq_iff _ (CochainComplex.prev_nat_succ n),
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  rfl

theorem obstructionClass_eq_zero_iff (a : SkeletonGMap K (Y := Y) n) :
    K.obstructionClass R a = 0 ↔
      ∃ c : (K.cellularChains R).X n ⟶ homologyRep G R Y n,
        (K.cellularChains R).d (n + 1) n ≫ c = K.obstructionCochain R a := by
  let L := K.cellularCochains R (homologyRep G R Y n)
  unfold obstructionClass
  dsimp only
  erw [← map_zero (L.homologyπ (n + 1)).hom, L.moduleCat_homologyπ_eq_iff
    (CochainComplex.prev_nat_succ n), L.iCycles_moduleCatCyclesMk, map_zero, sub_zero]
  rfl

theorem obstructionClass_eq_of_belowHomotopy {a b : SkeletonGMap K (Y := Y) n}
    (k : a.BelowHomotopy b) : K.obstructionClass R a = K.obstructionClass R b :=
  (K.obstructionClass_eq_iff R a b).2 ⟨k.difference R, k.coboundary_difference R⟩

theorem obstructionClass_restrictSucc (b : SkeletonGMap K (Y := Y) (n + 1)) :
    K.obstructionClass R b.restrictSucc = 0 :=
  (K.obstructionClass_eq_zero_iff R _).2 ⟨0,
    comp_zero.trans (K.obstructionCochain_eq_zero_of_extends R b.restrictSucc b.toFun
      fun _ ↦ rfl).symm⟩

/-- The class depends only on the map on the base under the hypotheses of II(3.15). -/
theorem obstructionClass_eq_of_free [Nonempty Y]
    (hfree : ∀ x ∈ C, x ∉ D → MulAction.stabilizer G x = ⊥)
    (hY : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y))
    (a b : SkeletonGMap K (Y := Y) n)
    (hD : ∀ x (hx : x ∈ D), a.toFun ⟨x, K.base_subset_skeletonLT _ hx⟩ =
      b.toFun ⟨x, K.base_subset_skeletonLT _ hx⟩) :
    K.obstructionClass R a = K.obstructionClass R b := by
  obtain ⟨c, hc⟩ := K.obstructionCochain_sub_isCoboundary_of_free R hfree hY a b hD
  exact (K.obstructionClass_eq_iff R a b).2 ⟨c, hc.symm⟩

/-- Naturality in the source. -/
theorem obstructionClass_precomp {X' : Type u} [TopologicalSpace X'] [T2Space X']
    [MulAction G X'] [ContinuousSMul G X'] {C' D' : Set X'} {K' : RelGCWComplex G C' D'}
    (a : SkeletonGMap K (Y := Y) n) (f : CellularGMap K' K) :
    cellularCohomologyMap R f (homologyRep G R Y n) (n + 1) (K.obstructionClass R a) =
      K'.obstructionClass R (a.precomp f) := by
  unfold cellularCohomologyMap obstructionClass
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact (obstructionCochain_precomp R a f).symm

variable {Y' : Type u} [TopologicalSpace Y'] [MulAction G Y'] [ContinuousSMul G Y']

/-- An equivariant map induces an intertwiner of homology representations. -/
def homologyRepMap (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y) (n : ℕ) :
    homologyRep G R Y n ⟶ homologyRep G R Y' n :=
  Rep.ofHom {
    toLinearMap := (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom k)) (ModuleCat.of R R) n).hom
    isIntertwining' := fun g ↦ by
      have e : smulTop G Y g ≫ TopCat.ofHom k = TopCat.ofHom k ≫ smulTop G Y' g := by
        ext y
        exact hk g y
      erw [homologyRep_ρ, homologyRep_ρ, ← ModuleCat.hom_comp,
        ← ModuleCat.hom_comp, ← SSet.homologyMap_comp, ← SSet.homologyMap_comp,
        ← Functor.map_comp, ← Functor.map_comp, e] }

/-- The map in equivariant cohomology induced by changing the target. -/
def obstructionCoefficientMap (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y)
    (n : ℕ) :
    K.cellularCohomology R (homologyRep G R Y n) (n + 1) ⟶
      K.cellularCohomology R (homologyRep G R Y' n) (n + 1) :=
  HomologicalComplex.homologyMap
    ((K.cellularChains R).linearYonedaObjMap R (homologyRepMap R k hk n)) (n + 1)

/-- Naturality in the target. -/
theorem obstructionClass_postcomp (a : SkeletonGMap K (Y := Y) n)
    (k : C(Y, Y')) (hk : ∀ (g : G) y, k (g • y) = g • k y) :
    K.obstructionCoefficientMap R k hk n (K.obstructionClass R a) =
      K.obstructionClass R (SkeletonGMap.postcomp K a k hk) := by
  unfold obstructionCoefficientMap obstructionClass
  dsimp only
  erw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  erw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  erw [ChainComplex.linearYonedaObjMap_f_hom_apply]
  exact Rep.hom_ext (Representation.IntertwiningMap.toLinearMap_injective _ _
    (K.obstructionCochain_comp R a k hk).symm)

omit [DiscreteTopology G] [T2Space X] [ContinuousSMul G Y] in
/-- Two maps represent the same point of the restriction image when their restrictions
are equivariantly homotopic. -/
def belowSetoid (Y : Type u) [TopologicalSpace Y] [MulAction G Y] (n : ℕ) :
    Setoid (SkeletonGMap K (Y := Y) n) where
  r a b := Nonempty (a.BelowHomotopy b)
  iseqv := {
    refl := fun _ ↦ ⟨.constant (fun _ _ ↦ rfl)⟩
    symm := fun ⟨k⟩ ↦ ⟨k.symm⟩
    trans := fun ⟨k⟩ ⟨l⟩ ↦ ⟨k.trans l⟩ }

/-- A model for the image of restriction from the n-skeleton on equivariant homotopy classes. -/
abbrev RestrictionImage (Y : Type u) [TopologicalSpace Y] [MulAction G Y] (n : ℕ) :=
  Quotient (K.belowSetoid Y n)

/-- The first map in II(3.10), evaluated on representatives. -/
def restrictClass (b : SkeletonGMap K (Y := Y) (n + 1)) : K.RestrictionImage Y n :=
  Quotient.mk _ b.restrictSucc

/-- The obstruction on the image of restriction, with homological coefficients. -/
def obstructionOnImage (Y : Type u) [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] (n : ℕ) :
    K.RestrictionImage Y n → K.cellularCohomology R (homologyRep G R Y n) (n + 1) :=
  Quotient.lift (K.obstructionClass R)
    (fun _ _ ⟨k⟩ ↦ K.obstructionClass_eq_of_belowHomotopy R k)

/-- Every class in the image of restriction from the next skeleton has zero obstruction. -/
theorem obstructionOnImage_restrict (b : SkeletonGMap K (Y := Y) (n + 1)) :
    K.obstructionOnImage R Y n (K.restrictClass b) = 0 :=
  K.obstructionClass_restrictSucc R b

end Class

section Exactness

variable {G X : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{0, 0} G C D) {Y : Type} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

/-- Exactness of the obstruction sequence when the relevant cellular boundary vanishes. -/
theorem obstructionOnImage_exact_of_d_eq_zero {m : ℕ} {y₀ : Y}
    (hY : ∀ k < m + 2, Subsingleton (HomotopyGroup (Fin k) Y y₀))
    (hfree : ∀ j, K.isotropy (m + 3) j = ⊥)
    (hd : (K.cellularChains ℤ).d (m + 3) (m + 2) = 0)
    (q : K.RestrictionImage Y (m + 2)) :
    K.obstructionOnImage ℤ Y (m + 2) q = 0 ↔
      ∃ b : SkeletonGMap K (Y := Y) (m + 3), K.restrictClass b = q := by
  constructor
  · induction q using Quotient.inductionOn with
    | _ a =>
      intro h
      obtain ⟨c, hc⟩ := (K.obstructionClass_eq_zero_iff ℤ a).1 h
      rw [hd, zero_comp] at hc
      obtain ⟨b, hb⟩ := K.exists_extend_of_obstructionCochain_eq_zero hY hfree a hc.symm
      have he : b.restrictSucc.EqOnBelow a :=
        fun x hx ↦ hb ⟨x, K.skeletonLT_subset_succ (m + 2) hx⟩
      exact ⟨b, Quotient.sound (show Nonempty (b.restrictSucc.BelowHomotopy a) from
        ⟨.constant he⟩)⟩
  · rintro ⟨b, rfl⟩
    exact K.obstructionOnImage_restrict ℤ b

end Exactness

end TopComb.RelGCWComplex
