module

public import TopComb.ClassifyingSpaces.Circle.CohomologyRing
public import TopComb.ClassifyingSpaces.Circle.VectorBundleGysin
public import TopComb.PolyhedralProducts.BettiNumbers

/-!
# The cohomology groups of moment-angle complexes

Let `K` be a simplicial complex on a finite set `ι`, and let `F` be a field. The cohomology groups
of the moment-angle complex `Z_K` with coefficients in `F` are finite-dimensional, and there are
isomorphisms

`Hⁱ(Z_K; F) ≅ ⨁_J H̃_{i - |J| - 1}(K_J; F)`

where `J` runs through the subsets of `ι` with at most `i` elements and `K_J` is the full subcomplex
on `J`. The reduced homology `H̃_{j - 1}(K_J; F)` is `homologyOfCard F (restrictFaces K J) j`, the
homology on the chains whose faces have `j` vertices. The set `J = ∅` contributes `H⁰`.

## Main statements

* `finite_cohomologyGroup_diskSphereProduct`: the cohomology groups of the polyhedral products of
  balls and spheres are finite-dimensional.
* `nonempty_cohomologyGroup_diskSphereProduct_equiv`,
  `nonempty_cohomologyGroup_momentAngleComplex_equiv`,
  `nonempty_cohomologyGroup_realMomentAngleComplex_equiv`: the isomorphisms.

## References

* M. Hochster, *Cohen-Macaulay rings, combinatorics, and simplicial complexes*, 1977.
* V. M. Buchstaber, T. E. Panov, *Toric Topology*, 2015.
* A. Bahri, M. Bendersky, F. R. Cohen, S. Gitler, *The polyhedral product functor: a method of
  decomposition for moment-angle complexes, arrangements and related spaces*, 2010.
-/

@[expose] public section

open Set CategoryTheory Module TopComb.SetChain TopComb.FaceRing PreAbstractSimplicialComplex
open TauCeti (bettiNumber bettiNumber_def)
open scoped Simplicial

namespace TopComb.PolyhedralProducts

/-- Over a field, the dimension of the cohomology group is the Betti number. -/
theorem finrank_cohomologyGroup (F : Type) [Field F] (X : Type) [TopologicalSpace X] (i : ℕ) :
    finrank F (CohomologyGroup F (TopCat.of X) i) = bettiNumber F X i := by
  have h := (cellCochainsHomologyEquiv F F (TopCat.toSSet.obj (TopCat.of X)) i).finrank_eq
  rw [bettiNumber_def]
  exact h.symm.trans (finrank_cellCochains_homology F (TopCat.toSSet.obj (TopCat.of X)) i)

variable {ι : Type} [LinearOrder ι] [Fintype ι] (K : PreAbstractSimplicialComplex ι)
  (E : ι → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] (F : Type) [Field F]

omit [LinearOrder ι] in
/-- The cohomology groups of the polyhedral products of balls and spheres are finite-dimensional. -/
theorem finite_cohomologyGroup_diskSphereProduct [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, Nontrivial (E i)] (i : ℕ) :
    Module.Finite F (CohomologyGroup F (TopCat.of (diskSphereProduct K E)) i) := by
  classical
  have := Fintype.ofFinite (NonfacePoset K)
  let A := coordinateFlatSystem K E
  let Y := TopCat.toSSet.obj (TopCat.of A.complement)
  obtain ⟨e⟩ := A.nonempty_augCellCohomology_complement_equiv
    (coordinateFlatSystem_space_top K E) F F i
  have h₀ : ∀ x : Iio (⊤ : NonfacePoset K), Module.Finite F
      (augCellHomology F F (nerve (Ioo x.1 ⊤)ᵒᵈ) ((A.codim x.1 : ℤ) - i - 2)) :=
    fun x => finite_augCellHomology F _ _
  have h₁ : Module.Finite F (augCellCohomology F F Y i) := Module.Finite.equiv e.symm
  have h₂ : Module.Finite F ((cellCochains F F Y ⊥).homology i) := by
    cases i with
    | zero =>
      have : Nonempty (Y _⦋0⦌) := A.nonempty_complementSimplices
      obtain ⟨f⟩ := nonempty_cellCohomology_zero_equiv F F Y
      have h₄ : Module.Finite F (augCellCohomology F F Y 0) := h₁
      exact Module.Finite.equiv f.symm
    | succ i =>
      exact Module.Finite.equiv (augCellCohomologyEquivOfPos F F Y (d := ((i + 1 : ℕ) : ℤ))
        (by push_cast; rfl))
  have h₃ : Module.Finite F (CohomologyGroup F (TopCat.of A.complement) i) :=
    Module.Finite.equiv (cellCochainsHomologyEquiv F F Y i)
  have h₄ : Module.Finite F (CohomologyGroup F (TopCat.of (coordinateComplement K E)) i) := by
    rw [← complement_coordinateFlatSystem K E]
    exact h₃
  exact Module.Finite.equiv
    (homotopyPullback (complementHomotopyEquiv K E) (ModuleCat.of F F) i)

/-- **The cohomology groups of the polyhedral products of balls and spheres.** Let the space `E i`
have the dimension `k i + 1`. The `i`-th cohomology group of the polyhedral product `(D, S)^K` of
the unit balls and the unit spheres is isomorphic to the direct sum over the sets `J` of vertices of
the reduced homology groups of the full subcomplexes `K_J` in degree `i - 1 - ∑_{j ∈ J} k j`. -/
theorem nonempty_cohomologyGroup_diskSphereProduct_equiv {k : ι → ℕ}
    (hE : ∀ i, finrank ℝ (E i) = k i + 1) (i : ℕ) :
    Nonempty (CohomologyGroup F (TopCat.of (diskSphereProduct K E)) i ≃ₗ[F]
      ∀ J : {J : Finset ι // ∑ j ∈ J, k j ≤ i},
        homologyOfCard F (restrictFaces K J.1) (i - ∑ j ∈ J.1, k j)) := by
  have : ∀ i, FiniteDimensional ℝ (E i) := fun i => .of_finrank_eq_succ (hE i)
  have : ∀ i, Nontrivial (E i) := fun i => nontrivial_of_finrank_pos (R := ℝ) (by rw [hE i]; simp)
  have := finite_cohomologyGroup_diskSphereProduct K E F i
  have h (J : {J : Finset ι // ∑ j ∈ J, k j ≤ i}) : Module.Finite F
      (homologyOfCard F (restrictFaces K J.1) (i - ∑ j ∈ J.1, k j)) := finite_homologyOfCard _ _
  have h' (J : {J : Finset ι // ∑ j ∈ J, k j ≤ i}) : Module.Free F
      (homologyOfCard F (restrictFaces K J.1) (i - ∑ j ∈ J.1, k j)) := inferInstance
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_cohomologyGroup, bettiNumber_diskSphereProduct K E F hE i, finrank_pi_fintype]
  exact Finset.sum_subtype _ (fun J => by simp) _

/-- **The cohomology groups of the moment-angle complex** (V. M. Buchstaber and T. E. Panov, by the
theorem of M. Hochster): `Hⁱ(Z_K; F) ≅ ⨁_J H̃_{i - |J| - 1}(K_J; F)`. -/
theorem nonempty_cohomologyGroup_momentAngleComplex_equiv (i : ℕ) :
    Nonempty (CohomologyGroup F (TopCat.of (momentAngleComplex K)) i ≃ₗ[F]
      ∀ J : {J : Finset ι // J.card ≤ i},
        homologyOfCard F (restrictFaces K J.1) (i - J.1.card)) := by
  have := finite_cohomologyGroup_diskSphereProduct K (fun _ => ℂ) F i
  have h (J : {J : Finset ι // J.card ≤ i}) : Module.Finite F
      (homologyOfCard F (restrictFaces K J.1) (i - J.1.card)) := finite_homologyOfCard _ _
  have h' (J : {J : Finset ι // J.card ≤ i}) : Module.Free F
      (homologyOfCard F (restrictFaces K J.1) (i - J.1.card)) := inferInstance
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_cohomologyGroup, bettiNumber_momentAngleComplex, finrank_pi_fintype]
  exact Finset.sum_subtype _ (fun J => by simp) _

/-- **The cohomology groups of the real moment-angle complex**:
`Hⁱ ≅ ⨁_J H̃_{i - 1}(K_J; F)`. -/
theorem nonempty_cohomologyGroup_realMomentAngleComplex_equiv (i : ℕ) :
    Nonempty (CohomologyGroup F (TopCat.of (realMomentAngleComplex K)) i ≃ₗ[F]
      ∀ J : Finset ι, homologyOfCard F (restrictFaces K J) i) := by
  have := finite_cohomologyGroup_diskSphereProduct K (fun _ => ℝ) F i
  have h (J : Finset ι) : Module.Finite F (homologyOfCard F (restrictFaces K J) i) :=
    finite_homologyOfCard _ _
  have h' (J : Finset ι) : Module.Free F (homologyOfCard F (restrictFaces K J) i) := inferInstance
  refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
  rw [finrank_cohomologyGroup, bettiNumber_realMomentAngleComplex, finrank_pi_fintype]

end TopComb.PolyhedralProducts
