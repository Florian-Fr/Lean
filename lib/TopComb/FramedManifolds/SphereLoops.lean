module

public import TopComb.FramedManifolds.ProductPowers
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import TauCeti.AlgebraicTopology.Singular.Homotopy.ConnectedMap

@[expose] public section

/-!
# Loop spaces of odd spheres

The homology of the loop space `Ω Sⁿ⁺³` is free of rank one in the degrees divisible by `n + 2` and
zero in the other degrees. For even `n` and coefficients in a field of characteristic zero its
cohomology ring is a polynomial ring in a class of degree `n + 2`; the file proves the form of this
statement that is used for the finiteness of the stable homotopy groups of spheres:

* `TopComb.FramedManifolds.bijective_cohomologyCup_loopSph`: the product with a nonzero class of
  degree `n + 2` is an isomorphism `H^q(Ω Sⁿ⁺³; k) → H^{q+n+2}(Ω Sⁿ⁺³; k)`.

The proof applies `TopComb.FramedManifolds.bijective_cohomologyCup_right` to the product
`Ω Sⁿ⁺³ × Sⁿ⁺² → Ω Sⁿ⁺³` of a loop with the values of a map `Sⁿ⁺² → Ω Sⁿ⁺³` that represents a
generator of the first nonzero homotopy group
(`TopComb.FramedManifolds.exists_isNConnected_toSphere`).
-/

noncomputable section

open CategoryTheory Limits Set Topology TauCeti AlgebraicTopology Module Metric
open scoped Topology.Homotopy

namespace TopComb.FramedManifolds

section Connected

variable {X : Type} [TopologicalSpace X]

/-- The sphere of dimension `n`. -/
abbrev Sph (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

theorem subsingleton_homotopyGroup_sph {n : ℕ} {k : ℕ} (hk : k < n) (x : Sph n) :
    Subsingleton (HomotopyGroup (Fin k) (Sph n) x) :=
  subsingleton_homotopyGroup_sphere_of_lt (n := n) (by simp) (by simpa using hk) x

instance pathConnectedSpace_sph (n : ℕ) : PathConnectedSpace (Sph (n + 1)) :=
  (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (TauCeti.sphereNorthPole (n + 1))).2
    (subsingleton_homotopyGroup_sph n.succ_pos _)

/-- **A sphere map from a generator.** If the homotopy groups of `X` below dimension `n + 2` are
trivial and `Hₙ₊₂(X; ℤ)` is cyclic, then there is a generalized loop of dimension `n + 2` whose map
`Sⁿ⁺² → X` is `(n + 2)`-connected. -/
theorem exists_isNConnected_toSphere (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (n + 2)).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X)) (hg : AddSubgroup.zmultiples g = ⊤) :
    ∃ p : Ω^ (Fin (n + 2)) X x, (GenLoop.toSphere p).IsNConnected (n + 2) := by
  have : PathConnectedSpace X :=
    (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero x).2 (hX 0 (by omega))
  let e := HomotopyGroup.hurewiczAddEquiv hX
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul (e.symm g))
  refine ⟨p, ⟨fun y => ⟨TauCeti.sphereNorthPole (n + 2), PathConnectedSpace.joined _ _⟩,
    fun k hk z => ?_,
    fun k hk z => ?_⟩⟩
  · have := subsingleton_homotopyGroup_sph hk z
    exact Function.injective_of_subsingleton _
  · refine (ContinuousMap.surjective_map_iff_of_path (GenLoop.toSphere p)
      (PathConnectedSpace.somePath (TauCeti.sphereNorthPole (n + 2)) z)).1 ?_
    have h₁ {y : X} (hy : GenLoop.toSphere p (TauCeti.sphereNorthPole (n + 2)) = y)
        (h : Function.Surjective (HomotopyGroup.map (N := Fin k) (GenLoop.toSphere p) hy)) :
        Function.Surjective (HomotopyGroup.map (N := Fin k) (GenLoop.toSphere p)
          (rfl : _ = GenLoop.toSphere p (TauCeti.sphereNorthPole (n + 2)))) := by
      subst hy
      exact h
    refine h₁ (GenLoop.toSphere_sphereNorthPole p) ?_
    rcases hk.lt_or_eq with hk | rfl
    · have := hX k hk
      exact Function.surjective_to_subsingleton _
    · intro b
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
        (hg ▸ AddSubgroup.mem_top (e (Additive.ofMul b)))
      let c : HomotopyGroup (Fin (n + 2)) (Sph (n + 2)) (TauCeti.sphereNorthPole (n + 2)) :=
        ⟦sphereGenLoop (n + 2)⟧
      refine ⟨c ^ m, ?_⟩
      have h₂ : HomotopyGroup.map (N := Fin (n + 2)) (GenLoop.toSphere p)
          (GenLoop.toSphere_sphereNorthPole p) c = Additive.toMul (e.symm g) :=
        (congrArg (fun q => (⟦q⟧ : HomotopyGroup (Fin (n + 2)) X x))
          (GenLoop.map_toSphere_sphereGenLoop p)).trans hp
      refine (map_zpow (HomotopyGroup.mapHom (N := Fin (n + 2)) (GenLoop.toSphere p)
        (GenLoop.toSphere_sphereNorthPole p)) _ m).trans ?_
      refine (congrArg (· ^ m) h₂).trans ?_
      have h₃ : e.symm (m • g) = Additive.ofMul b := by rw [hm, e.symm_apply_apply]
      rw [map_zsmul] at h₃
      exact congrArg Additive.toMul h₃

variable {k : Type} [Field k]

/-- A connected map is injective in cohomology. -/
theorem injective_absPull_of_isNConnected {Y : Type} [TopologicalSpace Y] {f : C(X, Y)} {n m : ℕ}
    (hf : f.IsNConnected n) (hm : m ≤ n) : Function.Injective (absPull (k := k) f m) :=
  (ModuleCat.mono_iff_injective _).1
    (hf.mono_singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) hm)

theorem bijective_absPull_of_isNConnected {Y : Type} [TopologicalSpace Y] {f : C(X, Y)} {n m : ℕ}
    (hf : f.IsNConnected n) (hm : m < n) : Function.Bijective (absPull (k := k) f m) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    (hf.isIso_singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) hm)

/-- If the map `Sⁿ⁺¹ → X` of a generalized loop is `(n + 1)`-connected, then `Hⁿ⁺¹(X, x)` injects
into the cohomology of the cube relative to its boundary. -/
theorem injective_cube {x : X} {n : ℕ} (p : Ω^ (Fin (n + 1)) X x)
    (hp : (GenLoop.toSphere p).IsNConnected (n + 1)) :
    Function.Injective (TopPair.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (GenLoop.toCubeBoundaryPairHom p) (n + 1)) := by
  have h₁ : Epi (GenLoop.hurewicz (ModuleCat.of k k) p) := by
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp]
    have := hp.epi_singularHomologyMap k le_rfl
    exact epi_comp _ _
  have h₂ : Epi (TopPair.singularHomologyMap (GenLoop.toCubeBoundaryPairHom p)
      (ModuleCat.of k k) (n + 1)) := by
    have h := GenLoop.hurewicz_comp_singularHomologyIsoOfSubsetSingleton_hom (ModuleCat.of k k) p
    have h₃ : Epi ((singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) (n + 1)).inv ≫
        TopPair.singularHomologyMap (GenLoop.toCubeBoundaryPairHom p) (ModuleCat.of k k)
          (n + 1)) := by
      rw [← h]
      exact epi_comp _ _
    exact epi_of_epi (singularHomologyCubeBoundaryPairIso (ModuleCat.of k k) (n + 1)).inv _
  intro a b hab
  refine ((TopPair.ofSubset (X := TopCat.of X) {x}).singularCohomologyDualEquiv (k := k)
    (n + 1)).injective ?_
  refine LinearMap.dualMap_injective_of_surjective ((ModuleCat.epi_iff_surjective _).1 h₂) ?_
  refine (TopPair.singularCohomologyDualEquiv_singularCohomologyMap _ _ a).symm.trans ?_
  exact (congrArg _ hab).trans
    (TopPair.singularCohomologyDualEquiv_singularCohomologyMap _ _ b)

/-- The cohomology of a space relative to a point is its cohomology, in positive degrees. -/
theorem bijective_toAbs_point (x : X) {q : ℕ} (hq : 0 < q) :
    Function.Bijective (toAbs (k := k) {x} q) := by
  obtain ⟨i, rfl⟩ : ∃ i, q = i + 1 := ⟨q - 1, by omega⟩
  constructor
  · refine injective_toAbs_of_surjective _ rfl fun b => ?_
    let r : C(X, ({x} : Set X)) := ContinuousMap.const X ⟨x, rfl⟩
    refine ⟨absPull r i b, (absPull_absPull _ r i b).trans ?_⟩
    have h : r.comp (ContinuousMap.subtypeVal {x}) = ContinuousMap.id _ :=
      ContinuousMap.ext fun z => Subtype.ext z.2.symm
    rw [h, absPull_id]
  · intro a
    refine (absPull_val_eq_zero_iff {x} (i + 1) a).1 ?_
    have := subsingleton_cohomologyGroup_of_contractible k (TopCat.of ({x} : Set X))
      i.succ_ne_zero
    exact Subsingleton.elim (α := AbsH k ({x} : Set X) (i + 1)) _ _

theorem subsingleton_pairH_zero [PathConnectedSpace X] (A : Set X) [Nonempty A] :
    Subsingleton (PairH k X A 0) := by
  let P := TopPair.ofSubset (X := TopCat.of X) A
  have h₁ : PathConnectedSpace P.fst := inferInstanceAs (PathConnectedSpace X)
  have h₂ : Nonempty P.snd := inferInstanceAs (Nonempty A)
  have := ModuleCat.subsingleton_of_isZero
    (P.isZero_singularHomology_zero (ModuleCat.of k k))
  exact (P.singularCohomologyDualEquiv (k := k) 0).toEquiv.subsingleton

/-- The space `X` has the cohomology of the sphere of positive dimension `n` in positive degrees. -/
structure HasSphereCohomology (k : Type) [Field k] (n : ℕ) (X : Type) [TopologicalSpace X] :
    Prop where
  finrank_eq : finrank k (AbsH k X n) = 1
  subsingleton (q : ℕ) (h₀ : q ≠ 0) (hn : q ≠ n) : Subsingleton (AbsH k X q)

theorem HasSphereCohomology.of_bijective {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (h : HasSphereCohomology k n X) (f : C(X, Y))
    (hf : ∀ q, Function.Bijective (absPull (k := k) f q)) : HasSphereCohomology k n Y where
  finrank_eq := (LinearEquiv.ofBijective _ (hf n)).finrank_eq.trans h.finrank_eq
  subsingleton q h₀ hn := by
    have := h.subsingleton q h₀ hn
    exact (hf q).1.subsingleton

theorem HasSphereCohomology.of_bijective' {Y : Type} [TopologicalSpace Y] {n : ℕ}
    (h : HasSphereCohomology k n Y) (f : C(X, Y))
    (hf : ∀ q, Function.Bijective (absPull (k := k) f q)) : HasSphereCohomology k n X where
  finrank_eq := (LinearEquiv.ofBijective _ (hf n)).finrank_eq.symm.trans h.finrank_eq
  subsingleton q h₀ hn := by
    have := h.subsingleton q h₀ hn
    exact (hf q).2.subsingleton

/-- For `n > 0` the group `Hⁿ(Sⁿ; k)` has rank one, and the other groups of positive degree are
zero. -/
theorem hasSphereCohomology_sph (n : ℕ) (hn : 0 < n) : HasSphereCohomology k n (Sph n) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := by simp
  have h₁ (q : ℕ) := (TopCat.finrank_singularCohomology (k := k) (TopCat.of (Sph n)) q).trans
    (ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of k k) hE q)
  have hk : finrank k (ModuleCat.of k k) = 1 := finrank_self k
  refine ⟨?_, fun q h₀ hq => ?_⟩
  · refine (h₁ n).trans ?_
    rw [ite_eq_left rfl, ite_eq_right hn.ne', hk]
  · let e := (((singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of (Sph n)) (Y := TopCat.sphere n)
        ((sphereHomeomorphOfFinrankEq
        (hE.trans (finrank_euclideanSpace_ulift_fin.{0} (n + 1)).symm)).trans
          (TauCeti.diskBoundaryHomeomorph (n + 1)).symm))).toLinearEquiv
    have hf : Module.Finite k (HomH k (Sph n) q) := Module.Finite.equiv e.symm
    have h₂ : finrank k (AbsH k (Sph n) q) = 0 := by
      refine (h₁ q).trans ?_
      rw [ite_eq_right hq, ite_eq_right h₀]
    have := (TopCat.finite_singularCohomology_iff (TopCat.of (Sph n)) q).2 hf
    exact Module.finrank_zero_iff.1 h₂

section Pointed

variable [PathConnectedSpace X] {n : ℕ} (hX : HasSphereCohomology k n X) (hn : 0 < n) (x : X)

include hX

theorem HasSphereCohomology.subsingleton_pairH {q : ℕ} (hq : q ≠ n) :
    Subsingleton (PairH k X {x} q) := by
  rcases Nat.eq_zero_or_pos q with rfl | h₀
  · exact subsingleton_pairH_zero {x}
  · have := hX.subsingleton q h₀.ne' hq
    exact (bijective_toAbs_point (k := k) x h₀).1.subsingleton

omit [PathConnectedSpace X] in
include hn in
theorem HasSphereCohomology.exists_pairH_generator :
    ∃ σ : PairH k X {x} n, σ ≠ 0 ∧ Submodule.span k {σ} = ⊤ := by
  have h := (LinearEquiv.ofBijective _ (bijective_toAbs_point (k := k) x hn)).finrank_eq.trans
    hX.finrank_eq
  obtain ⟨σ, hσ, h'⟩ := finrank_eq_one_iff'.1 h
  refine ⟨σ, hσ, Submodule.eq_top_iff'.2 fun a => Submodule.mem_span_singleton.2 (h' a)⟩

end Pointed

end Connected

section LoopSphere

variable {k : Type} [Field k] (n : ℕ) (s₀ : Sph (n + 3))

/-- The loop space of the sphere of dimension `n + 3`. -/
abbrev LoopSph : Type := Ω (Sph (n + 3)) s₀

theorem finrank_sph_ambient : finrank ℝ (EuclideanSpace ℝ (Fin (n + 3 + 1))) = n + 3 + 1 := by simp

instance pathConnectedSpace_loopSph : PathConnectedSpace (LoopSph n s₀) :=
  pathConnectedSpace_loopSpace_sphere (finrank_sph_ambient n) (by omega) s₀

theorem finrank_absH_loopSph (m : ℕ) : finrank k (AbsH k (LoopSph n s₀) (m * (n + 2))) = 1 :=
  (TopCat.finrank_singularCohomology (k := k) (TopCat.of (LoopSph n s₀)) _).trans
    (((singularHomologyLoopSpaceSphereIso (finrank_sph_ambient n) (by omega) s₀ k
      m).toLinearEquiv.finrank_eq).trans (finrank_self k))

theorem subsingleton_absH_loopSph {q : ℕ} (hq : ¬ (n + 2) ∣ q) :
    Subsingleton (AbsH k (LoopSph n s₀) q) :=
  have := ModuleCat.subsingleton_of_isZero (isZero_singularHomology_loopSpace_sphere
    (finrank_sph_ambient n) (by omega) s₀ k (k := q) hq)
  ((TopCat.of (LoopSph n s₀)).singularCohomologyDualEquiv (k := k) q).toEquiv.subsingleton

/-- There is a generalized loop of `Ω Sⁿ⁺³` whose map `Sⁿ⁺² → Ω Sⁿ⁺³` is `(n + 2)`-connected. -/
theorem exists_isNConnected_loopSph :
    ∃ p : Ω^ (Fin (n + 2)) (LoopSph n s₀) (Path.refl s₀),
      (GenLoop.toSphere p).IsNConnected (n + 2) := by
  let e := singularHomologyLoopSpaceSphereIso (finrank_sph_ambient n) (by omega) s₀ ℤ 1
  have hd : 1 * (n + 3 - 1) = n + 2 := by omega
  have h : ∃ g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) (1 * (n + 3 - 1))).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LoopSph n s₀)), AddSubgroup.zmultiples g = ⊤ := by
    refine ⟨e.inv 1, (AddSubgroup.eq_top_iff' _).2 fun b =>
      AddSubgroup.mem_zmultiples_iff.2 ⟨e.hom b, ?_⟩⟩
    rw [← map_zsmul, smul_eq_mul, mul_one, Iso.hom_inv_id_apply]
  rw [hd] at h
  obtain ⟨g, hg⟩ := h
  refine exists_isNConnected_toSphere (Path.refl s₀) n (fun i hi => ?_) g hg
  rcases i with _ | i
  · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero _).1 inferInstance
  · have := subsingleton_homotopyGroup_sph (n := n + 3) (k := i + 2) (by omega) s₀
    exact (HomotopyGroup.pathLoopSpaceMulEquiv i).toEquiv.subsingleton

/-- **The cohomology of the loop space of an odd sphere.** Let `n` be even. The product with a
nonzero class of `Hⁿ⁺²(Ω Sⁿ⁺³; k)`, `k` a field of characteristic zero, is an isomorphism
`H^q(Ω Sⁿ⁺³; k) → H^{q+n+2}(Ω Sⁿ⁺³; k)` for every `q`. -/
theorem bijective_cohomologyCup_loopSph [CharZero k] (hn : Even n)
    {x : AbsH k (LoopSph n s₀) (n + 2)} (hx : x ≠ 0) {p m : ℕ} (h : p + (n + 2) = m) :
    Function.Bijective fun a : AbsH k (LoopSph n s₀) p => cohomologyCup h a x := by
  obtain ⟨c, hc⟩ := exists_isNConnected_loopSph n s₀
  let N := TauCeti.sphereNorthPole (n + 2)
  have hS := hasSphereCohomology_sph (k := k) (n + 2) (by omega)
  obtain ⟨σ, hσ, hσ'⟩ := hS.exists_pairH_generator (by omega) N
  let φ : C(LoopSph n s₀ × Sph (n + 2), LoopSph n s₀) :=
    ⟨fun z => (GenLoop.toSphere c z.2).trans z.1, by fun_prop⟩
  refine bijective_cohomologyCup_right hσ hσ' (fun q hq => hS.subsingleton_pairH N hq)
    (by omega) φ ?_ (Path.refl s₀) x ?_ (hn.add even_two)
    (hS.subsingleton _ (by omega) (by omega)) (finrank_absH_loopSph n s₀)
    (fun q hq => subsingleton_absH_loopSph n s₀ hq) h
  · have h₁ : φ.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ N)) =
        Path.prepend (Path.refl s₀) s₀ := ContinuousMap.ext fun b =>
      (congrArg (fun a : LoopSph n s₀ => a.trans b) (GenLoop.toSphere_sphereNorthPole c)).trans
        (Path.prepend_apply _ _).symm
    rw [h₁]
    exact Path.homotopic_prepend_refl s₀ s₀
  · intro h₀
    refine hx (injective_absPull_of_isNConnected hc le_rfl (Eq.trans ?_ (map_zero _).symm))
    refine Eq.trans ?_ h₀
    let H := (Path.reparamHomotopy (x := s₀) (y := s₀)
      (fun t => ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩)
      (by fun_prop) (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
      (Subtype.ext Path.Homotopy.transReflReparamAux_one)).comp
        (ContinuousMap.Homotopy.refl (GenLoop.toSphere c))
    refine congrArg (fun f => f x) ((absPull_eq_of_homotopy H (n + 2)).trans ?_)
    refine congrArg (fun f => absPull f (n + 2)) (ContinuousMap.ext fun s => ?_)
    exact (Path.Homotopy.trans_refl_reparam (GenLoop.toSphere c s)).symm

end LoopSphere

end TopComb.FramedManifolds
