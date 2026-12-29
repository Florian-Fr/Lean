module

public import TopComb.TopologicalPach.PachCompactCup
public import TopComb.TransformationGroups.SigmaHomology.Integral
public import TopComb.TransformationGroups.KnotManifoldThree
public import TopComb.Homotopy.ManifoldCWType
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Noncompact
public import TopComb.Connectivity.Glue
public import TopComb.Cech.ManifoldSingularIso

/-! # Recognizing the remaining simply connected targets

If a simply connected closed manifold has no intermediate cohomology over any
prime field, its integral intermediate cohomology vanishes: finite generation
and the coefficient sequence imply divisibility by two and absence of all
prime torsion. Integral Poincaré duality then gives the homology of a sphere.
The existing Hurewicz--Whitehead recognition theorem gives a homotopy sphere
in every dimension at least two. The step to an actual sphere uses the
topological Poincaré theorem (`TopologicalPach/PachSphereRecognition`), separately from this
classification-free homotopy-sphere recognition.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Module Set TauCeti Topology TopologicalSpace AlgebraicTopology Metric
open scoped ContinuousMap Manifold
open TopComb.FramedManifolds
open TopComb.Postnikov (H pull)

namespace TopComb.TopologicalPach

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SimplyConnectedSpace M] {d : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

include d in
omit [SimplyConnectedSpace M] in
/-- Singular mod-p cohomology vanishing implies the same for Čech cohomology
in the coefficient model used by the Bockstein sequence. -/
theorem cech_subsingleton_of_singular {p : ℕ} [Fact p.Prime] {i : ℕ}
    (hs : Subsingleton (H M (ModuleCat.of (ZMod p) (ZMod p)) i)) :
    Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0,0} (ZMod p)) i) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) M
  have := Cech.isIso_cechToSingular_of_chartedSpace (ZMod p)
    (Smith.fieldCoeff.{0,0} (ZMod p)) (EuclideanSpace ℝ (Fin d)) (X := M) i
  let e := (asIso (Cech.cechToSingular (TopCat.of M) (ZMod p)
    (Smith.fieldCoeff.{0,0} (ZMod p)) i)).toLinearEquiv
  let K := ModuleCat.of (ZMod p) (ZMod p)
  let C := (TopCat.toSSet.obj (TopCat.of M)).chainComplex K
  let e' := (Smith.cohomologyDualEquiv C i).trans
    ((TopCat.of M).singularCohomologyDualEquiv (k := ZMod p) i).symm
  exact (e.trans e').toEquiv.subsingleton

/-- Vanishing of all intermediate prime-field cohomology groups implies vanishing of
all intermediate integral Čech cohomology groups. -/
theorem cech_integral_intermediate_subsingleton
    (h : ∀ p : ℕ, p.Prime → ∀ i, 0 < i → i < d →
      Subsingleton (H M (ModuleCat.of (ZMod p) (ZMod p)) i))
    {i : ℕ} (hi : 0 < i) (hid : i < d) :
    Subsingleton (Cech.cohomology PUnit.{1} M ∅ Cech.intCoeff.{0} i) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) M
  have hM : Cech.IsLocallyEuclidean d M := Cech.isLocallyEuclidean_of_chartedSpace
  have hcech (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0<j) (hjd : j<d) :
      Subsingleton (Cech.cohomology PUnit.{1} M ∅ (Smith.fieldCoeff.{0,0} (ZMod p)) j) := by
    let := Fact.mk hp
    exact cech_subsingleton_of_singular (d := d) (h p hp j hj hjd)
  by_cases he : i=1
  · subst i
    have := Cech.isIso_cechToSingular_of_chartedSpace ℤ Cech.intCoeff.{0}
      (EuclideanSpace ℝ (Fin d)) (X := M) 1
    have : Subsingleton (Cech.singularCohomologyOf (TopCat.of M) ℤ Cech.intCoeff.{0} 1) :=
      subsingleton_H_of_connBelow (TopComb.isConnBelow_two_of_simplyConnectedSpace (X := M))
        Cech.intCoeff.{0} (by decide) (by decide)
    exact (asIso (Cech.cechToSingular (TopCat.of M) ℤ Cech.intCoeff.{0} 1)).toLinearEquiv.toEquiv.subsingleton
  · have : Module.Finite ℤ (ULift.{0} ℤ) := Module.Finite.equiv ULift.moduleEquiv.symm
    have : Module.Finite ℤ Cech.intCoeff.{0} := this
    have hf := Cech.module_finite_cohomology_of_isLocallyEuclidean hM Cech.intCoeff.{0} i
    let := Fact.mk Nat.prime_two
    refine Cech.subsingleton_of_two_divisible (Cech.addGroupFG_of_moduleFinite hf)
      (Cech.exists_nsmul_eq_of_subsingleton_mod 2 (hcech 2 Nat.prime_two i hi hid)) ?_
    intro p hp x hx
    let := Fact.mk hp
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    exact Cech.eq_zero_of_subsingleton_mod p (hcech p hp j (by omega) (by omega)) x hx

/-- A simply connected closed manifold without intermediate prime-field cohomology
has the integral homology of a sphere. -/
theorem integral_homology_sphere_of_no_intermediate_field (hd : 2 ≤ d)
    (h : ∀ p : ℕ, p.Prime → ∀ i, 0 < i → i < d →
      Subsingleton (H M (ModuleCat.of (ZMod p) (ZMod p)) i)) :
    (∀ q, q ≠ 0 → q ≠ d → Subsingleton (IntegralHomology q M)) ∧
      Nonempty (IntegralHomology d M ≃+ ℤ) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) M
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨o⟩ := HomologicalOrientation.nonempty_of_simplyConnectedSpace (M := M) hdim
  let X := TopCat.of M
  let F := Cech.intCoeff.{0}
  have hdual (p q : ℕ) (hpq : p+q=d) :
      Nonempty (Cech.cohomology PUnit.{1} M ∅ F p ≃+ IntegralHomology q M) := by
    have := Cech.isIso_cechToSingular_of_chartedSpace ℤ F
      (EuclideanSpace ℝ (Fin d)) (X := M) p
    let e := (asIso (Cech.cechToSingular X ℤ F p)).toLinearEquiv
    let t := LinearEquiv.ofBijective (dualMap F (liftChain X).hom p).hom
      (bijective_dualMap F (liftChain X) p)
    let P := (TopComb.poincareDualityIso o hdim F p q hpq).toLinearEquiv
    let e' := ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).mapIso
      (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X
    exact ⟨e.toAddEquiv.trans (t.symm.toAddEquiv.trans (P.toAddEquiv.trans e'.toLinearEquiv.toAddEquiv))⟩
  refine ⟨fun q hq hqd => ?_, ?_⟩
  · rcases lt_or_gt_of_ne hqd with hlt | hgt
    · obtain ⟨e⟩ := hdual (d-q) q (Nat.sub_add_cancel hlt.le)
      have := cech_integral_intermediate_subsingleton h (by omega : 0 < d-q) (by omega : d-q<d)
      exact e.symm.toEquiv.subsingleton
    · exact ModuleCat.subsingleton_of_isZero
        (isZero_singularHomology_of_lt (M := M) (ModuleCat.of ℤ ℤ) hdim hgt)
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    obtain ⟨n,hn⟩ : ∃ n, d=n+1 := ⟨d-1,by omega⟩
    have htop := singularHomologyIsoOfSimplyConnectedSpace (ModuleCat.of ℤ ℤ) (hdim.trans hn) x
    exact ⟨(hn.symm ▸ htop).toLinearEquiv.toAddEquiv⟩

/-- In every dimension at least two, the only simply connected closed manifolds
without intermediate prime-field cohomology are homotopy spheres. -/
theorem homotopy_sphere_of_no_intermediate_field (hd : 2 ≤ d)
    (h : ∀ p : ℕ, p.Prime → ∀ i, 0 < i → i < d →
      Subsingleton (H M (ModuleCat.of (ZMod p) (ZMod p)) i)) :
    Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) := by
  obtain ⟨h₀,⟨htop⟩⟩ := integral_homology_sphere_of_no_intermediate_field hd h
  have := TopComb.cwType_of_chartedSpace (𝓡 d) M
  have hzero (k : ℕ) (hk : 2 ≤ k) (hkd : k ≠ d) : IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) :=
    have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)) := h₀ k (by omega) hkd
    ModuleCat.isZero_of_subsingleton _
  let e' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of M)) ≃+ ℤ := htop
  obtain ⟨a⟩ := TopCat.nonempty_homotopyEquiv_sphereBouquet_of_fintype hd hzero
    (e'.toIntLinearEquiv.trans (Finsupp.uniqueLinearEquiv ℤ ℤ ()).symm)
  obtain ⟨-, ⟨b⟩⟩ := TopCat.nonempty_homotopyEquiv_sphere_sphereBouquet_one hd
  rw [Fintype.card_unit] at a
  let u : TopCat.sphere.{0} d ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1 := Homeomorph.ulift
  exact ⟨a.trans (b.symm.trans u.toHomotopyEquiv)⟩

/-- The classification-free dichotomy in low dimensions: a simply connected closed
manifold not homotopy equivalent to the sphere has an intermediate prime-field class. -/
theorem exists_intermediate_field_of_not_homotopy_sphere (hd : 2 ≤ d)
    (hn : ¬Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    ∃ (p : ℕ), p.Prime ∧ ∃ i, 0 < i ∧ i < d ∧
      ∃ a : H M (ModuleCat.of (ZMod p) (ZMod p)) i, a ≠ 0 := by
  by_contra! h
  apply hn
  refine homotopy_sphere_of_no_intermediate_field hd ?_
  intro p hp i hi hid
  exact subsingleton_of_forall_eq 0 (h p hp i hi hid)


/-- A nonsphere has a nonzero intermediate prime-field class if the topological
Poincaré implication for the target is available. The implication is explicit. -/
theorem exists_intermediate_field_of_not_sphere_of_poincare (hd : 2 ≤ d)
    (hPC : Nonempty (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1) →
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1))
    (hn : ¬Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1)) :
    ∃ (p : ℕ), p.Prime ∧ ∃ i, 0 < i ∧ i < d ∧
      ∃ a : H M (ModuleCat.of (ZMod p) (ZMod p)) i, a ≠ 0 :=
  exists_intermediate_field_of_not_homotopy_sphere hd (fun hh => hn (hPC hh))

end TopComb.TopologicalPach
