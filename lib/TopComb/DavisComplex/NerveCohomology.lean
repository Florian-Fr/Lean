module

public import TopComb.DavisComplex.EquivariantHomology
public import TopComb.DavisComplex.MirrorNerve
public import TopComb.Shelling.RankSelection
public import TopComb.Smith.CohomologyRank
public import TopComb.Smith.QuotientVanishing

/-!
# The formula in terms of the nerve

For a field `k` the groups in Davis's formula for the cohomology of a Coxeter group `W` with
coefficients in the group ring are dual to the homology groups of full subcomplexes of the nerve.

* `TopComb.DavisComplex.nonempty_homologyIso_restrict`: the chain complex of a full subcomplex has
  the homology of the restriction to its vertices.
* `TopComb.DavisComplex.nonempty_mirrorHomologyIso`: the homology of `K^w` is the homology of the
  full subcomplex of the nerve on the simple reflections that are not descents of `w`.
* `TopComb.DavisComplex.nonempty_groupCohomologyIso_nerve`: **over a field `k` the group
  `H^(n+2)(Γ; k Γ)` is the direct sum over all `w` in `W` of the duals of the homology groups
  `H_(n+1)(L_w; k)`, where `L_w` is the full subcomplex of the nerve on the simple reflections that
  are not descents of `w`.**

## References

* M. W. Davis, *The cohomology of a Coxeter group with group ring coefficients*, 1998.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex TopComb.Smith
open TopComb.Nerve Finsupp DirectSum MulAction TopComb.Coxeter
open scoped ContinuousMap

universe u

namespace TopComb.DavisComplex

section Restrict

variable {V : Type u} [LinearOrder V] (K : AbstractSimplicialComplex V) (S : Set V)
  (R : Type u) [Ring R]

theorem restrictChainMap_mem_tripleChains {n : ℕ}
    (x : RelChain (K.restrict S) ((⊥ : PreAbstractSimplicialComplex V).restrict S) R n) :
    restrictChainMap S R n x ∈
      tripleChains (K := K) (L := ⊥) R (fullSub K.toPreAbstractSimplicialComplex S) n :=
  fun c hc => ⟨c.cell.1.2, suppIn_restrictChainMap S x c hc⟩

/-- The chains of the restriction are the chains of the full subcomplex. -/
def restrictChainEquiv (n : ℕ) :
    RelChain (K.restrict S) ((⊥ : PreAbstractSimplicialComplex V).restrict S) R n ≃ₗ[R]
      tripleChains (K := K) (L := ⊥) R (fullSub K.toPreAbstractSimplicialComplex S) n :=
  LinearEquiv.ofBijective ((restrictChainMap S R n).codRestrict _
    (restrictChainMap_mem_tripleChains K S R)) ⟨fun x y h =>
      restrictChainMap_injective S (congrArg Subtype.val h), fun y => by
        obtain ⟨x, hx⟩ := exists_restrictChainMap_eq S (y := y.1) fun c hc => (y.2 hc).2
        exact ⟨x, Subtype.ext hx⟩⟩

/-- **The chain complex of a full subcomplex** has the homology of the restriction to its
vertices. -/
theorem nonempty_homologyIso_restrict (n : ℕ) :
    Nonempty ((preComplexChainComplex K R (fullSub K.toPreAbstractSimplicialComplex S)).homology n ≅
      (orderedSimplicialChainComplex (K.restrict S) R).homology n) := by
  have h : relChainComplex (K.restrict S) ((⊥ : PreAbstractSimplicialComplex V).restrict S) R ≅
      preComplexChainComplex K R (fullSub K.toPreAbstractSimplicialComplex S) :=
    HomologicalComplex.Hom.isoOfComponents (fun n => (restrictChainEquiv K S R n).toModuleIso) (by
      rintro i j (rfl : j + 1 = i)
      rw [relChainComplex_d, tripleChainComplex_d]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => Subtype.ext ?_
      exact LinearMap.congr_fun (RelChain.boundary_comp_map (R := R) (restrictIncl K S)
        (restrictIncl_mapsTo S) j) x)
  rw [PreAbstractSimplicialComplex.bot_restrict] at h
  exact ⟨(HomologicalComplex.homologyFunctor _ _ n).mapIso
    (h.symm ≪≫ relChainComplexBotIso (K.restrict S) R)⟩

end Restrict

variable {B W : Type u} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- **The homology of the union of mirrors** `K^w` is the homology of the full subcomplex of the
nerve on the simple reflections that are not descents of `w`. -/
theorem nonempty_mirrorHomologyIso [Finite B] [LinearOrder {T : Set B // IsSpherical cs T}]
    (R : Type u) [CommRing R] (w : W) (n : ℕ) :
    Nonempty ((preComplexChainComplex (sphericalComplex cs) R (outComplex cs w)).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj
          (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization)) := by
  obtain ⟨e⟩ := nonempty_homologyIso_restrict (sphericalComplex cs)
    {T | ¬ T.1 ⊆ descentSet cs w} R n
  obtain ⟨f⟩ := nonempty_homotopyEquiv_mirrors cs (descentSet cs w)
  have h : (sphericalComplex cs).restrict {T | ¬ T.1 ⊆ descentSet cs w} =
      orderComplex {T : {T : Set B // IsSpherical cs T} // ¬ T.1 ⊆ descentSet cs w} :=
    AbstractSimplicialComplex.toPreAbstractSimplicialComplex_injective (by
      rw [restrict_toPreAbstractSimplicialComplex]
      exact restrict_orderComplex _)
  have g := orderedSimplicialHomologyIsoSingularHomology
    ((sphericalComplex cs).restrict {T | ¬ T.1 ⊆ descentSet cs w}) R n
  rw [h] at g
  exact ⟨e ≪≫ eqToIso (by rw [h]) ≪≫ g ≪≫ f.singularHomologyIso (ModuleCat.of R R) n⟩

/-- **The cohomology of a Coxeter group with coefficients in the group ring** (M. W. Davis), in
terms of the nerve. Let `k` be a field and let `Γ` be a subgroup of finite index of the Coxeter
group `W` with finite set of simple reflections, such that the orders of the stabilizers in `Γ` of
the spherical cosets are not zero in `k`. Then the group `H^(n+2)(Γ; k Γ)` is the direct sum over
all `w` in `W` of the duals of the vector spaces `H_(n+1)(L_w; k)`, where `L_w` is the full
subcomplex of the nerve on the simple reflections that are not descents of `w`. -/
theorem nonempty_groupCohomologyIso_nerve [Finite B] (Γ : Subgroup W) [Γ.FiniteIndex]
    (k : Type u) [Field k] (hst : ∀ C : SphericalCoset cs, Finite (stabilizer Γ C) ∧
      (Nat.card (stabilizer Γ C) : k) ≠ 0) (n : ℕ) :
    Nonempty (groupCohomology (Rep.leftRegular k Γ) (n + 2) ≅ ModuleCat.of k (⨁ w : W,
      Module.Dual k (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} k) (n + 1)).obj
        (ModuleCat.of k k)).obj
          (TopCat.of ((nerve cs).restrict (descentSet cs w)ᶜ).Realization)))) := by
  classical
  let _ : LinearOrder {T : Set B // IsSpherical cs T} := linearOrderOfSTO WellOrderingRel
  obtain ⟨e⟩ := nonempty_groupCohomologyIso_outComplex (cs := cs) Γ k
    (fun C => ⟨(hst C).1, (hst C).2.isUnit⟩) n
  have : Injective (ModuleCat.of k k) :=
    (Module.injective_iff_injective_object k k).mp (module_injective_of_field k k)
  have h := fun w => (nonempty_mirrorHomologyIso (cs := cs) k w (n + 1)).some
  exact ⟨e ≪≫ (DFinsupp.mapRange.linearEquiv fun w =>
    (ChainComplex.kroneckerEquiv k _ (ModuleCat.of k k) (n + 1)).trans
      (ModuleCat.homLinearEquiv.trans (h w).symm.toLinearEquiv.dualMap)).toModuleIso⟩

end TopComb.DavisComplex
