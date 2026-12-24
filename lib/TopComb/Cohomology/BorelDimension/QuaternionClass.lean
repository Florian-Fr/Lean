module

public import TopComb.Cohomology.BorelDimension.SpherePeriodicity
public import TopComb.Cohomology.BorelDimension.QuaternionRestriction
public import TopComb.Cohomology.QuaternionCoefficients
public import TopComb.Cohomology.QuaternionSphere
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ModPDegree
public import TopComb.Cech.ManifoldSingularIso
public import TopComb.Cech.ManifoldTopDegree
public import TopComb.Cohomology.BorelFinitistic
public import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# The four-periodic cohomology of the quaternion groups

A generalized quaternion group `G` acts freely on the sphere `S³` of quaternions of norm one. The
orbit space is a manifold of dimension three, so `H^m_G(S³) = 0` for `m > 3`, and the Euler class
`t ∈ H⁴(BG; 𝔽₂)` of this action gives isomorphisms `H^i(BG; 𝔽₂) ≅ H^{i+4}(BG; 𝔽₂)` for `i ≥ 0`. The
restriction of `t` to the subgroup `C` of order two is not zero. A class of degree not divisible by
four is zero on `C`, hence its fourth power, a multiple of a power of `t`, is zero.

* `TopComb.BorelDimension.subsingleton_borelCohomology_of_free`;
* `TopComb.QuaternionAction.exists_periodicClass`: the class `t`;
* `TopComb.QuaternionAction.exists_periodicRing`: the properties of `H*(BG; 𝔽₂)` that are used for
  the specialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology TauCeti Topology Set Metric
open scoped Quaternion MonoidalCategory

namespace TopComb

/-! ### Free actions on manifolds -/

namespace BorelDimension

/-- **Singular cohomology of a space which is locally Euclidean of dimensions at most `n`** vanishes
in the degrees above `n`. The space is Hausdorff and has a countable basis. -/
theorem subsingleton_singularCohomology_of_isLocallyEuclideanAt {B : Type} [TopologicalSpace B]
    [T2Space B] [SecondCountableTopology B] {n : ℕ}
    (hB : ∀ b : B, ∃ j ≤ n, IsLocallyEuclideanAt b j) (k : Type) [Field k] {m : ℕ} (hm : n < m) :
    Subsingleton ((TopCat.of B).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m) := by
  have := metrizableSpace_of_forall_isLocallyEuclideanAt fun b ↦ (hB b).imp fun _ h ↦ h.2
  have hdim : CoveringDimLE B n := coveringDimLE_iff_hasCoveringDimLE.2
    (coveringDim_le_iff.1 (coveringDim_le_of_forall_isLocallyEuclideanAt hB))
  have h1 := Cech.subsingleton_cohomology_of_coveringDimLE hdim ∅ (ModuleCat.of k k) hm
  have := Cech.isIso_cechToSingular_of_forall_isLocallyEuclideanAt k (ModuleCat.of k k) hB m
  exact (ConcreteCategory.bijective_of_isIso (Cech.cechToSingular (TopCat.of B) k
      (ModuleCat.of k k) m)).2.subsingleton

variable {G : Type} [Group G] [Finite G] {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [SecondCountableTopology X] [MulAction G X] [ContinuousConstSMul G X]

/-- **Borel cohomology of a free action on a compact manifold** vanishes above the dimension. -/
theorem subsingleton_borelCohomology_of_free (hfree : ∀ (g : G) (x : X), g • x = x → g = 1)
    {n : ℕ} (hX : ∀ x : X, IsLocallyEuclideanAt x n) (k : Type) [Field k] {m : ℕ} (hm : n < m) :
    Subsingleton (borelCohomology G X (ModuleCat.of k k) k (ModuleCat.of k k) m) := by
  have : IsCancelSMul G X := ⟨fun g h x hgh ↦ inv_mul_eq_one.1 (hfree _ x (by
    rw [mul_smul, ← show h • x = g • x from hgh.symm, inv_smul_smul])) |>.symm ▸ rfl⟩
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hq : IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel G X)) G :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  let B := MulAction.orbitRel.Quotient G X
  have : T2Space B := Cech.t2Space_orbitRel_quotient_of_finite
  have : CompactSpace B := Quotient.compactSpace
  have : SecondCountableTopology B := hq.isOpenQuotientMap.secondCountableTopology
  have hl := hq.isLocalHomeomorph
  have hB (b : B) : ∃ j ≤ n, IsLocallyEuclideanAt b j := by
    obtain ⟨x, rfl⟩ := hq.surjective b
    obtain ⟨f, hxf, hf⟩ := hl x
    obtain ⟨φ, hφ, ⟨v, hv⟩, hφs⟩ := (hX x).exists_subset (f.open_source.mem_nhds hxf)
    refine ⟨n, le_rfl, Quotient.mk _ ∘ φ, ?_, v, congrArg _ hv⟩
    refine (IsLocalHomeomorph.isOpenEmbedding_of_injective (hl.comp
      hφ.isLocalHomeomorph) fun a b hab ↦ hφ.injective (f.injOn (hφs ⟨a, rfl⟩) (hφs ⟨b, rfl⟩) ?_))
    simpa [hf] using hab
  have h2 := subsingleton_singularCohomology_of_isLocallyEuclideanAt hB k hm
  exact (bijective_borelCohomology_of_quotientCovering hq k m).2.subsingleton

end BorelDimension

/-! ### The sphere of quaternions of norm one -/

namespace QuaternionAction

open BorelEuler BorelDimension HomotopySphere
open Volovikov.Periodicity (Fp Cg)
open Specialization (Coh cup)

theorem isSphere_unitQuaternion : IsSphere 2 (unitary ℍ) 3 := by
  let h : sphere (0 : ℍ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype fun x ↦ by
      change x ∈ sphere (0 : ℍ) 1 ↔ Quaternion.linearIsometryEquivTuple x ∈ sphere _ 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
  exact isSphere_of_homotopyEquiv 2 ((Quaternion.unitaryHomeomorphSphere.trans h).trans
    Homeomorph.ulift.symm).toHomotopyEquiv (isSphere_sphere 2 3)

theorem isLocallyEuclideanAt_unitQuaternion (x : unitary ℍ) : IsLocallyEuclideanAt x 3 := by
  have : Fact (Module.finrank ℝ ℍ = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  have h := isLocallyEuclideanAt_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3))
    (Quaternion.unitaryHomeomorphSphere x)
  rw [finrank_euclideanSpace_fin] at h
  exact h.of_map Quaternion.unitaryHomeomorphSphere.isOpenEmbedding

/-- For a free action of a finite `2`-group on `S³` by a homomorphism to the group `S³` there is a
Thom class whose Euler class is not zero if the group has cohomology in degree four. -/
theorem subsingleton_borel_unitQuaternion {G : Type} [Group G] [Finite G] (ρ : G →* unitary ℍ)
    (hρ : Function.Injective ρ) {m : ℕ} (hm : 3 < m) :
    letI := MulAction.compHom (unitary ℍ) ρ
    Subsingleton (borelCohomology G (unitary ℍ) (Fp 2) (ZMod 2) (Fp 2) m) := by
  let _ := MulAction.compHom (unitary ℍ) ρ
  have : ContinuousConstSMul G (unitary ℍ) := ⟨fun g ↦ continuous_const_mul (ρ g)⟩
  have : CompactSpace (unitary ℍ) := Quaternion.unitaryHomeomorphSphere.symm.compactSpace
  refine subsingleton_borelCohomology_of_free (fun g x h ↦ hρ ?_)
    isLocallyEuclideanAt_unitQuaternion (ZMod 2) hm
  rw [map_one]
  exact mul_eq_right.1 (show ρ g * x = x from h)

variable {G : Type} [Group G] [Finite G] {k : ℕ} (e : G ≃* QuaternionGroup (2 ^ (k + 1)))

theorem centralHom_injective : Function.Injective (centralHom e) := by
  have h1 : centralElement e ≠ 1 := fun h ↦ by
    have := (centralElement_spec e).2
    rw [h, orderOf_one] at this
    omega
  refine (injective_iff_map_eq_one _).2 fun a ha ↦ ?_
  rcases (show ∀ t : Cg 2, t = 1 ∨ t = generator by decide) a with rfl | rfl
  · rfl
  · exact (h1 ((centralHom_generator e).symm.trans ha)).elim

/-- The restriction to the central subgroup of order two. -/
abbrev resCenter (a : ℕ) : Coh G a →ₗ[ZMod 2] Coh (Cg 2) a :=
  (TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
    (TopCat.ofHom (centralHom e).classifyingSpaceMap) a).hom

/-- **The class of degree four** of a generalized quaternion group: multiplication with `t` and with
its restriction to the center `C` is bijective in all degrees. -/
theorem exists_periodicClass : ∃ t : DegreeFour G,
    (∀ i, Function.Bijective (cup G 4 i (4 + i) rfl t)) ∧
      ∀ i, Function.Bijective (cup (Cg 2) 4 i (4 + i) rfl (resCenter e 4 t)) := by
  have hn : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  let ρ : G →* unitary ℍ := (QuaternionSphere.toUnitary (2 ^ (k + 1))).comp e.toMonoidHom
  have hρ : Function.Injective ρ := (QuaternionSphere.toUnitary_injective _).comp e.injective
  have hc := centralHom_injective e
  let _ : MulAction G (unitary ℍ) := MulAction.compHom _ ρ
  let _ : MulAction (Cg 2) (unitary ℍ) := MulAction.compHom _ (ρ.comp (centralHom e))
  have : ContinuousConstSMul G (unitary ℍ) := ⟨fun g ↦ continuous_const_mul (ρ g)⟩
  have : ContinuousConstSMul (Cg 2) (unitary ℍ) :=
    ⟨fun g ↦ continuous_const_mul (ρ (centralHom e g))⟩
  have hG (m : ℕ) (hm : 3 + 1 ≤ m) := subsingleton_borel_unitQuaternion ρ hρ hm
  have hC (m : ℕ) (hm : 3 + 1 ≤ m) :=
    subsingleton_borel_unitQuaternion (ρ.comp (centralHom e)) (hρ.comp hc) hm
  obtain ⟨u, hu⟩ := exists_isGenerator_of_isSphere G isSphere_unitQuaternion
  obtain ⟨t, htu, ht⟩ := exists_borelThomClass _ hu
    (isInvariantClass_of_isPGroup _ (is_two_group e) hu)
  have ht' := isThomClass_change (C := Cg 2) (centralHom e) (fun _ _ ↦ rfl) hu htu
  have he' := euler_change (C := Cg 2) (centralHom e) (fun _ _ ↦ rfl) t
  have h4 : resCenter e 4 (euler t) ≠ 0 := by
    intro h0
    have : Nontrivial (CyclicCohomologyRing.Coh 2 4) := (Module.finrank_pos_iff (R := ZMod 2)).1
      (by rw [CyclicCohomologyRing.finrank_coh]; omega)
    obtain ⟨y, hy⟩ := exists_ne (0 : CyclicCohomologyRing.Coh 2 4)
    obtain ⟨a, ha⟩ := surjective_mul_euler ht' (zero_add 4) (hC 4 le_rfl) y
    refine hy (ha.symm.trans ?_)
    exact (congrArg (mul (zero_add 4) a) (he'.trans h0)).trans (map_zero _)
  have hG0 : euler t ≠ 0 := fun h ↦ h4 ((congrArg _ h).trans (map_zero _))
  refine ⟨euler t, fun i ↦ ?_, fun i ↦ ?_⟩
  · have h := bijective_mul_euler ht (by omega) hG hG0 (add_comm i 4)
    rwa [show (fun a ↦ mul (add_comm i 4) a (euler t)) = cup G 4 i (4 + i) rfl (euler t) from
      funext fun a ↦ Specialization.cup_comm_of_even G (by decide) rfl _ (euler t) a] at h
  · have h := bijective_mul_euler ht' (by omega) hC (fun h ↦ h4 (he'.symm.trans h)) (add_comm i 4)
    rwa [show (fun a ↦ mul (add_comm i 4) a _) = cup (Cg 2) 4 i (4 + i) rfl
      (resCenter e 4 (euler t)) from funext fun a ↦
        (congrArg (mul (add_comm i 4) a) he').trans
          (Specialization.cup_comm_of_even (Cg 2) (by decide) rfl _ _ a)] at h

theorem resCenter_cup {a b c : ℕ} (h : a + b = c) (x : Coh G a) (y : Coh G b) :
    resCenter e c (cup G a b c h x y) =
      cup (Cg 2) a b c h (resCenter e a x) (resCenter e b y) :=
  (TopCat.singularCup_naturality ..).symm

variable {t : DegreeFour G} (ht : ∀ i, Function.Bijective (cup G 4 i (4 + i) rfl t))
  (ht' : ∀ i, Function.Bijective (cup (Cg 2) 4 i (4 + i) rfl (resCenter e 4 t)))

include ht ht' in
/-- In the degrees divisible by four the restriction to the center is injective. -/
theorem resCenter_injective {i : ℕ} (hi : 4 ∣ i) {x : Coh G i} (hx : resCenter e i x = 0) :
    x = 0 := by
  obtain ⟨d, rfl⟩ := hi
  induction d with
  | zero =>
    obtain ⟨c, rfl⟩ := exists_smul_unit (G := G) (k := ZMod 2) x
    have h1 : resCenter e 0 (c • (TopCat.of (classifyingSpace G)).singularCohomologyZeroOne) =
        c • (TopCat.of (classifyingSpace (Cg 2))).singularCohomologyZeroOne :=
      (map_smul (resCenter e 0) c _).trans
        (congrArg (c • ·) (singularCohomologyMap_singularCohomologyZeroOne _))
    rw [(smul_eq_zero.1 (h1.symm.trans hx)).resolve_right (Specialization.unit_ne (Cg 2)),
      zero_smul]
  | succ d ih =>
    generalize hj : 4 * (d + 1) = j at x hx
    obtain rfl : j = 4 + 4 * d := by omega
    obtain ⟨y, rfl⟩ := (ht _).2 x
    rw [resCenter_cup] at hx
    rw [ih ((ht' _).1 (hx.trans (map_zero _).symm)), map_zero]

include e in
/-- **The cohomology ring of a generalized quaternion group** with coefficients in `𝔽₂`: there is a
class `t` of degree four such that the multiplication with `t` is bijective in all degrees, and the
homogeneous classes of degree not divisible by four are nilpotent. -/
theorem exists_periodicRing : ∃ t : DegreeFour G, Specialization.PeriodicRing G t := by
  obtain ⟨t, ht, ht'⟩ := exists_periodicClass e
  refine ⟨t, ⟨(Volovikov.pathConnectedSpace_iff_finrank_singularCohomology_zero_eq_one (ZMod 2)
    (TopCat.of (classifyingSpace G))).1 inferInstance, ht, fun i hi x ↦ ?_⟩⟩
  refine ⟨_, .mul _ _ (4 * i) (by change i + i + (i + i) = _; omega)
    (.mul _ _ (i + i) rfl .self .self) (.mul _ _ (i + i) rfl .self .self), ?_⟩
  refine resCenter_injective e ht ht' (dvd_mul_right 4 i) ?_
  have hx := restrict_center_eq_zero e hi x
  have h2 : resCenter e (i + i) (cup G i i (i + i) rfl x x) = 0 := by
    rw [resCenter_cup]
    exact (congrArg (cup (Cg 2) i i (i + i) rfl _) hx).trans (map_zero _)
  refine (resCenter_cup e _ _ _).trans ?_
  exact (congrArg (cup (Cg 2) (i + i) (i + i) (4 * i) _ _) h2).trans (map_zero _)

end QuaternionAction

end TopComb
