module

public import TopComb.Volovikov.CohomologySphere

import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! # The mod-p orientation representation of a cohomology sphere -/

noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Module TauCeti

namespace TopComb.Volovikov

/-- Every one-dimensional representation of a group of exponent `p` over `ZMod p`
is isomorphic to the trivial line. -/
theorem nonempty_iso_trivial_of_finrank_eq_one {p : ℕ} [Fact p.Prime]
    {G : Type} [Group G] (hexp : ∀ g : G, g ^ p = 1) (A : Rep.{0} (ZMod p) G)
    (hA : finrank (ZMod p) A = 1) : Nonempty (A ≅ Rep.trivial (ZMod p) G (ZMod p)) := by
  let : Module.Finite (ZMod p) A := Module.finite_of_finrank_eq_succ hA
  let e : A ≃ₗ[ZMod p] ZMod p := LinearEquiv.ofFinrankEq _ _ (hA.trans (finrank_self _).symm)
  have hscalar (g : G) (x : A) : e (A.ρ g x) = e (A.ρ g (e.symm 1)) * e x := by
    have hx : e x • e.symm 1 = x := e.injective (by simp)
    calc
      e (A.ρ g x) = e (A.ρ g (e x • e.symm 1)) := congrArg (fun y => e (A.ρ g y)) hx.symm
      _ = _ := by rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  let c : G →* ZMod p :=
    { toFun := fun g => e (A.ρ g (e.symm 1))
      map_one' := by simp
      map_mul' := by
        intro g h
        change e (A.ρ (g * h) (e.symm 1)) = e (A.ρ g (e.symm 1)) * e (A.ρ h (e.symm 1))
        rw [map_mul, mul_apply_eq_comp, hscalar] }
  have hc (g : G) : c g = 1 := by
    rw [← ZMod.pow_card (c g), ← map_pow, hexp, map_one]
  refine ⟨Rep.mkIso (Representation.Equiv.mk e ?_)⟩
  intro g
  ext x
  change e (A.ρ g x) = e x
  rw [hscalar, show e (A.ρ g (e.symm 1)) = 1 from hc g, one_mul]

/-- The positive-degree orientation homology of the product of a mod-`p` cohomology
sphere with the universal `G`-space is the trivial representation. -/
theorem nonempty_iso_trivial_homology_singularChainsRep_of_isCohomologySphere
    {p n : ℕ} [Fact p.Prime] {G Y : Type} [Group G] [TopologicalSpace Y]
    [MulAction G Y] [ContinuousConstSMul G Y] (hexp : ∀ g : G, g ^ p = 1)
    (hn : 0 < n) (hY : IsCohomologySphere (ZMod p) Y n) :
    Nonempty ((singularChainsRep (ZMod p) (TopCat.of (universalGSpace G × Y)) G).homology n ≅
      Rep.trivial (ZMod p) G (ZMod p)) := by
  let k := ZMod p
  let E := universalGSpace G
  let C := singularChainsRep k (TopCat.of (E × Y)) G
  let F := forget₂ (Rep.{0} k G) (ModuleCat.{0} k)
  let e := (Homeomorph.prodComm E Y).toHomotopyEquiv.trans
    (ContinuousMap.HomotopyEquiv.prodContractible Y E)
  let eH : F.obj (C.homology n) ≅ ((singularChains k).obj (TopCat.of Y)).homology n :=
    ((C.sc n).mapHomologyIso F).symm ≪≫
      (homologyFunctor _ _ n).mapIso (singularChainsRepForget₂Iso k _ G) ≪≫
      e.singularHomologyIso (ModuleCat.of k k) n
  apply nonempty_iso_trivial_of_finrank_eq_one hexp (C.homology n)
  calc
    finrank k (C.homology n) = finrank k (((singularChains k).obj (TopCat.of Y)).homology n) :=
      eH.toLinearEquiv.finrank_eq
    _ = finrank k (fieldCohomology k Y n) :=
      ((TopCat.of Y).finrank_singularCohomology (k := k) n).symm
    _ = 1 := hY.2.1 hn

end TopComb.Volovikov
