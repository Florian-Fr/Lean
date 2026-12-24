module

public import TopComb.GCW.RealizationDisk
public import TopComb.GCW.ObstructionExtension
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Comparison

/-!
# Targets for the obstruction theory with integral homology coefficients

The equivariant obstruction theory with coefficients `Hₙ(Y; ℤ)` uses three properties of the target
`Y`: the homotopy groups below degree `n` vanish, a map `Sⁿ → Y` with zero class in `Hₙ(Y; ℤ)` is
null-homotopic, and every class in `Hₙ(Y; ℤ)` is the difference of a map of the `n`-disk with a
given map of the `n`-disk which agrees with it on the boundary. We collect them in
`TopComb.HurewiczTarget`. By the Hurewicz theorem they hold

* for `(n - 1)`-connected spaces, `n ≥ 2` (`TopComb.HurewiczTarget.of_connected`);
* for `n = 1` and path connected spaces with commutative fundamental group
  (`TopComb.HurewiczTarget.one`), for instance for homotopy circles.

T. tom Dieck, *Transformation Groups*, II.3: the coefficients there are `πₙ(Y)`, for path connected
`n`-simple spaces `Y`. A space with commutative fundamental group is `1`-simple.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped Topology.Homotopy

namespace TopComb

open RelGCWComplex.PairDifference

/-- The value of a map `Sⁿ → Y` on the generator of the integral homology of the sphere. -/
abbrev sphereValue {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (h : TopCat.diskBoundary.{0} (n + 1) ⟶ TopCat.of Y) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y) : ModuleCat ℤ) :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map h).hom
    ((reducedSingularHomologyι (ModuleCat.of ℤ ℤ) n).app (TopCat.diskBoundary.{0} (n + 1))
      ((reducedSingularHomologyTopCatSphereIso (ModuleCat.of ℤ ℤ) n).inv 1))

/-- A target for the obstruction theory in degree `n` with coefficients `Hₙ(Y; ℤ)`. -/
structure HurewiczTarget (Y : Type) [TopologicalSpace Y] (n : ℕ) : Prop where
  /-- The homotopy groups below degree `n` vanish. -/
  connected : ∀ k < n, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)
  /-- A map of the `n`-sphere with zero homology class is null-homotopic. -/
  nullhomotopic : ∀ h : TopCat.diskBoundary.{0} (n + 1) ⟶ TopCat.of Y,
    sphereValue h = 0 → h.hom.Nullhomotopic
  /-- Every homology class is a difference on the disk against a given map. -/
  exists_diskValue : ∀ (g : TopCat.disk.{0} n ⟶ TopCat.of Y)
    (v : ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) n : ModuleCat ℤ)),
    ∃ f : TopCat.disk.{0} n ⟶ TopCat.of Y,
      ∃ h : TopCat.diskBoundaryInclusion n ≫ f = TopCat.diskBoundaryInclusion n ≫ g,
        diskValue f g h = v

namespace HurewiczTarget

variable {Y : Type} [TopologicalSpace Y]

/-- An `(n - 1)`-connected space, `n ≥ 2`. -/
theorem of_connected {m : ℕ}
    (hY : ∀ k < m + 2, ∀ y : Y, Subsingleton (HomotopyGroup (Fin k) Y y)) :
    HurewiczTarget Y (m + 2) where
  connected := hY
  nullhomotopic h hh := (TopCat.Hom.nullhomotopic_iff_singularHomologyMap_eq_zero
    (Z := TopCat.of Y) (z := h ⟨sphereNorthPole (m + 2)⟩) (fun k hk ↦ hY k hk _) h).2 hh
  exists_diskValue := RelGCWComplex.PairDifference.exists_diskValue hY

section One

/-- The value of the Hurewicz homomorphism on the class of a loop. -/
theorem hurewiczHom_one_mk {y : Y} (p : Ω^ (Fin (0 + 1)) Y y) :
    (HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) 0
      (Additive.ofMul (⟦p⟧ : HomotopyGroup (Fin (0 + 1)) Y y))).hom (1 : ℤ) =
      (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom (1 : ℤ) := by
  rw [HomotopyGroup.hurewiczHom_apply]
  have h := HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) 0 p
  exact congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ _ ↦ ModuleCat.Hom.hom f (1 : ℤ)) h

variable [PathConnectedSpace Y]

/-- **The Hurewicz theorem in degree one** for a path connected space with commutative fundamental
group: the class of a loop in `H₁(Y; ℤ)` determines its homotopy class, and every class occurs. -/
theorem bijective_hurewicz_one {y : Y} (hc : ∀ a b : FundamentalGroup Y y, a * b = b * a) :
    Function.Bijective fun a : Additive (HomotopyGroup (Fin 1) Y y) ↦
      (HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) 0 a).hom (1 : ℤ) := by
  let _ : CommGroup (FundamentalGroup Y y) := { mul_comm := hc }
  have h : (fun a : Additive (HomotopyGroup (Fin 1) Y y) ↦
      (HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) 0 a).hom (1 : ℤ)) =
      fun a ↦ -HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of Y) y
        (Additive.ofMul (Group.Abelianization.equivOfComm
          (HomotopyGroup.pi1EquivFundamentalGroup a.toMul))) :=
    funext fun a ↦ HomotopyGroup.hurewiczHom_hom_one_eq_neg_hurewiczHomologyAddEquiv a
  rw [h]
  exact (Equiv.neg _).bijective.comp ((AddEquiv.bijective _).comp
    (Additive.ofMul.bijective.comp ((MulEquiv.bijective _).comp
      ((Equiv.bijective _).comp Additive.toMul.bijective))))

/-- A path connected space with commutative fundamental groups, in degree `n = 1`. -/
theorem one (hc : ∀ (y : Y) (a b : FundamentalGroup Y y), a * b = b * a) :
    HurewiczTarget Y 1 where
  connected k hk y := by
    obtain rfl : k = 0 := by omega
    exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero y).1 inferInstance
  nullhomotopic h hh := by
    let y : Y := h ⟨sphereNorthPole 1⟩
    let p : Ω^ (Fin 1) Y y :=
      (GenLoop.sphereEquiv 1 Y y).symm ⟨h.hom.comp ⟨ULift.up, continuous_uliftUp⟩, rfl⟩
    have hp : GenLoop.diskBoundaryMap p = h := by
      ext s
      rw [GenLoop.diskBoundaryMap_apply, ← GenLoop.coe_sphereEquiv_apply, Equiv.apply_symm_apply]
      rfl
    obtain ⟨ε, hε⟩ := exists_singularHomologyMap_diskBoundaryMap_eq_units_smul_hurewicz 0
    have h1 := hε (TopCat.of Y) y p
    rw [hp] at h1
    have h2 : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom (1 : ℤ) = 0 := by
      have h3 := h1.symm.trans hh
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using h3
      · simpa using h3
    have h4 : (Additive.ofMul ⟦p⟧ : Additive (HomotopyGroup (Fin (0 + 1)) Y y)) = 0 := by
      refine (bijective_hurewicz_one (hc y)).1 ((hurewiczHom_one_mk p).trans (h2.trans ?_))
      dsimp only
      rw [map_zero]
      rfl
    rw [← hp]
    exact (HomotopyGroup.mk_eq_one_iff_nullhomotopic_diskBoundaryMap (X := TopCat.of Y) p).1 h4
  exists_diskValue g v := by
    let y : Y := g (diskCenter 1)
    obtain ⟨a, ha⟩ := (bijective_hurewicz_one (hc y)).2 v
    induction a using Additive.rec with | ofMul a =>
    induction a using Quotient.inductionOn with | _ p =>
    have ha' : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom (1 : ℤ) = v :=
      (hurewiczHom_one_mk p).symm.trans ha
    have H : (point (TopCat.disk.{0} 1) y).hom.Homotopy g.hom :=
      (ContinuousMap.Homotopy.refl g.hom).comp (diskContraction 1).symm
    obtain ⟨f', he', hd⟩ := transport_disk (TopPair.Hom.fst (loopDisk p)) (point _ y) g
      (based_eq (loopDisk p)) H
    exact ⟨f', he', hd.trans ((diskValue_loopDisk p).trans ha')⟩

/-- A path connected space with infinite cyclic fundamental groups, in degree `n = 1`. -/
theorem one_of_mulEquiv
    (hc : ∀ y : Y, Nonempty (HomotopyGroup (Fin (0 + 1)) Y y ≃* Multiplicative ℤ)) :
    HurewiczTarget Y 1 := by
  refine one fun y a b ↦ ?_
  obtain ⟨i⟩ := hc y
  let e : FundamentalGroup Y y ≃* Multiplicative ℤ :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Y) (x := y)).symm.trans i
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

end One

end HurewiczTarget

end TopComb
