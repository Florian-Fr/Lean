module

public import TopComb.Index.InvolutionDegree.Degree
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Degree

/-!
# Integral degrees of equivariant maps of manifolds with involutions

The integral degree of a map of closed connected oriented manifolds reduces to the degree modulo two
(`TopComb.InvolutionDegree.degreeModTwo_eq_degree`). Hence the formula of
`TopComb.InvolutionDegree.degreeModTwo_eq_sum` determines the parity of the integral degree of an
equivariant map of manifolds with smooth involutions (`degree_eq_sum_degreeModTwo`,
`degree_eq_sum_degree`), as in Corollary 3.11 of Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (p. 53).
-/

@[expose] public section

open CategoryTheory Limits Set TauCeti Metric Module AlgebraicTopology Topology
open scoped Manifold ContDiff

namespace TopComb.InvolutionDegree

noncomputable section

/-! ### Reduction modulo two -/

/-- The integral singular homology. -/
abbrev IntegralH (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
    (TopCat.of X)

/-- The isomorphism of homology groups modulo two given by the isomorphism of the coefficients. -/
def coeffIso (n : ℕ) :
    (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) ≅
      (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj coeffTwo :=
  (singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).mapIso
    (ULift.moduleEquiv : ULift.{0} (ZMod 2) ≃ₗ[ZMod 2] ZMod 2).toModuleIso

/-- **The reduction modulo two** of integral homology classes. -/
def reduction (X : Type) [TopologicalSpace X] (n : ℕ) : IntegralH X n →+ H X n :=
  ((coeffIso n).app (TopCat.of X)).hom.hom.toAddMonoidHom.comp
    (((TopCat.of X).singularHomologyModTwoIso n).hom.hom.toAddMonoidHom.comp
      ((TopCat.of X).singularHomologyReductionModTwo n).hom.toAddMonoidHom)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The reduction modulo two is natural. -/
theorem hmap_reduction (f : C(X, Y)) (n : ℕ) (a : IntegralH X n) :
    hmap f n (reduction X n a) = reduction Y n
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom f)).hom a) := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      (TauCeti.zmodCoefficientSequence.{0} 2).g).naturality (TopCat.ofHom f))) a
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (TopCat.singularHomologyModTwoIso_hom_naturality (TopCat.ofHom f) n))
    (((TopCat.of X).singularHomologyReductionModTwo n).hom a)
  have h3 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    ((coeffIso n).hom.naturality (TopCat.ofHom f)))
    (((TopCat.of X).singularHomologyModTwoIso n).hom.hom
      (((TopCat.of X).singularHomologyReductionModTwo n).hom a))
  refine h3.symm.trans (congrArg ((coeffIso n).app (TopCat.of Y)).hom.hom ?_)
  exact h2.symm.trans (congrArg ((TopCat.of Y).singularHomologyModTwoIso n).hom.hom h1.symm)

/-- A class whose reduction modulo two is zero is twice a class. -/
theorem exists_eq_two_smul_of_reduction_eq_zero {n : ℕ} {a : IntegralH X n}
    (h : reduction X n a = 0) : ∃ b : IntegralH X n, a = (2 : ℤ) • b := by
  have h1 : ((TopCat.of X).singularHomologyModTwoIso n).hom.hom
      (((TopCat.of X).singularHomologyReductionModTwo n).hom a) = 0 :=
    (ModuleCat.mono_iff_injective ((coeffIso n).app (TopCat.of X)).hom).1 inferInstance
      (h.trans (map_zero _).symm)
  have h2 : ((TopCat.of X).singularHomologyReductionModTwo n).hom a = 0 :=
    (ModuleCat.mono_iff_injective ((TopCat.of X).singularHomologyModTwoIso n).hom).1 inferInstance
      (h1.trans (map_zero _).symm)
  have h3 : a ∈ LinearMap.range (LinearMap.lsmul ℤ (IntegralH X n) 2) := by
    rw [← TopCat.ker_singularHomologyReductionModTwo]
    exact h2
  obtain ⟨b, hb⟩ := h3
  exact ⟨b, hb.symm.trans (int_smul_eq_zsmul _ 2 b)⟩

/-! ### The degree -/

section Degree

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N] {n : ℕ}

/-- The reduction of the fundamental class is the nonzero class modulo two. -/
theorem isFundamental_reduction (o : HomologicalOrientation M E n) (hE : finrank ℝ E = n) :
    IsFundamental (reduction M n (o.fundamentalClass hE)) := by
  obtain ⟨μ, hμ⟩ := exists_isFundamental fun x : M =>
    hE ▸ isLocallyEuclideanAt_of_chartedSpace (E := E) x
  have h : reduction M n (o.fundamentalClass hE) ≠ 0 := by
    intro h
    obtain ⟨b, hb⟩ := exists_eq_two_smul_of_reduction_eq_zero h
    obtain ⟨d, rfl⟩ := o.exists_eq_zsmul_fundamentalClass hE b
    have h1 : o.fundamentalClassEquiv hE 1 = o.fundamentalClassEquiv hE (2 * d) := by
      rw [o.fundamentalClassEquiv_apply, o.fundamentalClassEquiv_apply, one_zsmul, mul_zsmul]
      exact hb
    have h2 := (o.fundamentalClassEquiv hE).injective h1
    omega
  rwa [hμ.2 _ h]

/-- **The integral degree and the degree modulo two.** The degree modulo two of a map of closed
connected oriented manifolds is the residue class of the integral degree. -/
theorem degreeModTwo_eq_degree (o : HomologicalOrientation M E n)
    (o' : HomologicalOrientation N F n) (hE : finrank ℝ E = n)
    (hF : finrank ℝ F = n) (f : C(M, N)) :
    degreeModTwo n f = (o.degree o' hE f : ZMod 2) := by
  have hν := isFundamental_reduction o' hF
  have h1 := hmap_eq_degreeModTwo_smul f (isFundamental_reduction o hE) hν
  have h2 := (o.mapFundamentalClass_def hE f).symm.trans
    (o.mapFundamentalClass_eq_degree_smul o' hE hF f)
  have h3 := (hmap_reduction f n (o.fundamentalClass hE)).trans
    ((congrArg (reduction N n) h2).trans (map_zsmul (reduction N n) _ _))
  rw [h1, ← Int.cast_smul_eq_zsmul (ZMod 2)] at h3
  exact (smul_left_injective (ZMod 2) hν.1 h3)

end Degree

/-! ### The theorem for oriented manifolds -/

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {t : C(M, M)} (ht : ∀ x, t (t x) = x)
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] {t' : C(N, N)} (ht' : ∀ y, t' (t' y) = y) {n : ℕ}

include ht ht' in
/-- The parity of the integral degree of an equivariant map of oriented manifolds with smooth
involutions is the sum of the degrees modulo two on the components of the fixed set that have the
dimension of the fixed set of the target. The components need not be orientable, and the involutions
need not preserve the orientations. -/
theorem degree_eq_sum_degreeModTwo (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t)
    (hs' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ t') (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N E' n)
    [ConnectedSpace (Fix t')] {k : ℕ} (hk : ∀ y : Fix t', IsLocallyEuclideanAt y k)
    [Fintype (ConnectedComponents (Fix t))] {m : ConnectedComponents (Fix t) → ℕ}
    (hm : ∀ x : Fix t, IsLocallyEuclideanAt x (m x)) (hmk : ∀ c, m c ≤ k) (f : C(M, N))
    (hf : ∀ x, f (t x) = t' (f x)) :
    (o.degree o' hE f : ZMod 2) =
      ∑ c with m c = k, degreeModTwo k ((fixMap f hf).comp (incl (component c))) := by
  rw [← degreeModTwo_eq_degree o o' hE hE']
  exact degreeModTwo_eq_sum ht ht' hs hs' hE hE' hk hm hmk f hf

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [ChartedSpace F' (Fix t')]

include ht ht' in
/-- **Integral degrees of equivariant maps of manifolds with involutions.** If the fixed set of the
target and the components of its dimension `k` in the fixed set of the source are oriented, then the
integral degree of an equivariant map is congruent modulo two to the sum of the integral degrees of
its restrictions to these components. -/
theorem degree_eq_sum_degree (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ t)
    (hs' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E') ∞ t') (hE : finrank ℝ E = n) (hE' : finrank ℝ E' = n)
    (o : HomologicalOrientation M E n) (o' : HomologicalOrientation N E' n)
    [ConnectedSpace (Fix t')] {k : ℕ} (hF' : finrank ℝ F' = k) (hF : finrank ℝ F = k)
    [Fintype (ConnectedComponents (Fix t))] {m : ConnectedComponents (Fix t) → ℕ}
    (hm : ∀ x : Fix t, IsLocallyEuclideanAt x (m x)) (hmk : ∀ c, m c ≤ k)
    [∀ c : {c // m c = k}, ChartedSpace F (component c.1)]
    (p : ∀ c : {c // m c = k}, HomologicalOrientation (component c.1) F k)
    (p' : HomologicalOrientation (Fix t') F' k) (f : C(M, N)) (hf : ∀ x, f (t x) = t' (f x)) :
    (o.degree o' hE f : ZMod 2) =
      ∑ c : {c // m c = k}, ((p c).degree p' hF ((fixMap f hf).comp (incl (component c.1))) :
        ZMod 2) := by
  rw [degree_eq_sum_degreeModTwo ht ht' hs hs' hE hE' o o'
    (fun y => hF' ▸ isLocallyEuclideanAt_of_chartedSpace (E := F') y) hm hmk f hf]
  have : LocallyConnectedSpace (Fix t) :=
    locallyConnectedSpace_of_isLocallyEuclideanAt fun x => ⟨_, hm x⟩
  have : CompactSpace (Fix t) := isCompact_iff_compactSpace.1 (isClosed_fix t).isCompact
  have : CompactSpace (Fix t') := isCompact_iff_compactSpace.1 (isClosed_fix t').isCompact
  rw [Finset.sum_subtype (p := fun c => m c = k) _ (fun c => by simp)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := connectedSpace_component c.1
  have : CompactSpace (component c.1) :=
    isCompact_iff_compactSpace.1 (isClosed_component c.1).isCompact
  exact degreeModTwo_eq_degree (p c) p' hF hF' _

end Main

end

end TopComb.InvolutionDegree
