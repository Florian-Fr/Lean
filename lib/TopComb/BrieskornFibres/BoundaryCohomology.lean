module

public import TopComb.BrieskornFibres.FibreCohomology
public import TopComb.FramedManifolds.SphereLoops
public import TopComb.Cech.ManifoldSingularIso

@[expose] public section

/-!
# The real cohomology of Brieskorn manifolds

Let `a_k` be prime to all other exponents. The group `ℤ_{a_k}` of `a_k`-th roots of unity acts on
the Brieskorn manifold `W_a` of dimension `n` by maps that are homotopic to the identity, and
`W_a/ℤ_{a_k}` is a sphere (Bredon, *Introduction to Compact Transformation Groups*, the proof of
Theorem V.9.4, p. 279). By the transfer `Hⁱ(W_a; ℝ) = 0` for `0 < i < n`
(`TopComb.BrieskornFibres.subsingleton_absH_brieskorn`).
-/

noncomputable section

open Set Function Topology ContinuousMap TopComb.FramedManifolds Module MulAction
open TopComb.Brieskorn TopComb.Cech CategoryTheory

open scoped Manifold ContDiff

namespace TopComb.BrieskornFibres

/-- **Čech and singular cohomology agree** for manifolds. -/
theorem bijective_cechToAbs_of_chartedSpace {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] (n : ℕ) : Bijective (cechToAbs n X) := by
  have h : Bijective (cechToSingular (TopCat.of X) ℝ (ModuleCat.of ℝ ℝ) n).hom :=
    (ConcreteCategory.isIso_iff_bijective _).1
      (isIso_cechToSingular_of_chartedSpace ℝ (ModuleCat.of ℝ ℝ) E n)
  exact h.comp (g := (cechToSingular (TopCat.of X) ℝ (ModuleCat.of ℝ ℝ) n).hom)
    (fieldEquiv n ℝ X).bijective

/-- The Čech cohomology of a space that is homeomorphic to `Sⁿ` vanishes in the degrees `≠ 0, n`. -/
theorem subsingleton_cohomology_of_homeomorph_sphere {X : Type} [TopologicalSpace X] {n i : ℕ}
    (e : X ≃ₜ Sph n) (hn : 0 < n) (hi : i ≠ 0) (hin : i ≠ n) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} ℝ) i) := by
  have h₁ := (hasSphereCohomology_sph (k := ℝ) n hn).subsingleton i hi hin
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  have h₂ : Subsingleton (cohomology PUnit.{1} (Sph n) ∅ (Smith.fieldCoeff.{0, 0} ℝ) i) :=
    (bijective_cechToAbs_of_chartedSpace (X := Sph n) (EuclideanSpace ℝ (Fin n)) i).1.subsingleton
  exact (cohomologyIsoOfHomeomorph .rel (Smith.fieldCoeff.{0, 0} ℝ) i e
    (A := ∅) (B := ∅) preimage_empty).toLinearEquiv.toEquiv.symm.subsingleton

/-- **The transfer for actions by maps homotopic to the identity**: if `Ȟⁱ(X/G; ℝ) = 0`, then
`Ȟⁱ(X; ℝ) = 0`. -/
theorem subsingleton_cohomology_of_quotient {G : Type} [Group G] [Fintype G] {X : Type}
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [ParacompactSpace X] [T2Space X]
    (hhom : ∀ g : G,
      ContinuousMap.Homotopic (ContinuousMap.id X) ⟨fun x => g • x, continuous_const_smul g⟩)
    {i : ℕ} (hQ : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X) ∅
      (Smith.fieldCoeff.{0, 0} ℝ) i)) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, 0} ℝ) i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ (cohomologyRep (Smith.fieldCoeff.{0, 0} ℝ) i (smul_emptySet_subset (X := X))
      (G := G)).invariants := (mem_cohomologyRep_invariants_iff _ _ _ x).2 fun g => by
    obtain ⟨F⟩ := hhom g
    have h : smulCohomologyMap (Smith.fieldCoeff.{0, 0} ℝ) i (smul_emptySet_subset (X := X)) g =
        𝟙 _ := ((cohomologyMap_eq_of_homotopy (k := .rel) (M := Smith.fieldCoeff.{0, 0} ℝ) (n := i)
      F (A := ∅) (B := ∅) (fun _ _ h => h) (empty_subset _) (empty_subset _)).symm).trans
        (cohomologyMap_eq_id .rel (Smith.fieldCoeff.{0, 0} ℝ) i continuous_id _ rfl _)
    rw [h]
    rfl
  have hQ' : Subsingleton (cohomology PUnit.{1} (orbitRel.Quotient G X)
      (Quotient.mk (orbitRel G X) '' (∅ : Set X)) (Smith.fieldCoeff.{0, 0} ℝ) i) := by
    rw [image_empty]
    exact hQ
  have h := quotientProjCohomologyMap_transferCohomology_of_mem_invariants
    (Smith.fieldCoeff.{0, 0} ℝ) i (smul_emptySet_subset (X := X)) hx
  rw [Subsingleton.elim ((transferCohomology _ i _).hom x) 0, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- **The real cohomology of a Brieskorn manifold** of dimension `n`, with an exponent `a_k` prime
to all others, vanishes in the degrees `0 < i < n`. -/
theorem subsingleton_absH_brieskorn {ι : Type} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
    [ha : ∀ i, NeZero (a i)] {n : ℕ} [hn : Fact (2 * Fintype.card ι = n + 3)] {k : ι}
    (hk : ∀ j, j ≠ k → Nat.Coprime (a k) (a j)) {i : ℕ} (hi : 0 < i) (hin : i < n) :
    Subsingleton (AbsH ℝ (Brieskorn a) i) := by
  have hn' := hn.out
  have hE : finrank ℝ (EuclideanSpace ℂ {j // j ≠ k}) = n + 1 := by
    rw [finrank_euclideanSpace_complex, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  let e := (orbitHomeomorph (fun i => Nat.pos_of_ne_zero (ha i).ne) k).trans
    (TauCeti.sphereHomeomorphOfFinrankEq (hE.trans
      (by simp : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1).symm))
  have h₁ := subsingleton_cohomology_of_quotient (homotopic_smul hk)
    (subsingleton_cohomology_of_homeomorph_sphere e (hi.trans hin) hi.ne' hin.ne)
  have : SecondCountableTopology (Brieskorn a) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) (Brieskorn a)
  exact (bijective_cechToAbs_of_chartedSpace (X := Brieskorn a)
    (EuclideanSpace ℝ (Fin n)) i).2.subsingleton

end TopComb.BrieskornFibres
