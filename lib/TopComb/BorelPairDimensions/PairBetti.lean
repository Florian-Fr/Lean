module

public import TopComb.BorelPairDimensions.RetractCovers
public import TopComb.ClassifyingSpaces.FiniteSkeleta.PairDoubles
public import TopComb.Cohomology.BorelInvariantDimension
public import TopComb.RelativeLerayHirsch.Borel

/-!
# A dimension bound for the cyclic Borel cohomology of a pair

Let `G = ℤ/p`, `p` prime, act on `X` and let `A` be an invariant subset. The relative cohomology of
`(X_G, A_G)` and of `(X, A)` are the kernels of the restrictions to the bottom copy in the
cohomology of the doubles, and the bound for the cohomology of coverings relative to a retract gives
`dim Hʳ_G(X, A; 𝔽_p) ≤ ∑_{j ≤ r} dim Hʲ(X, A; 𝔽_p)`. If equality holds for one `r`, then the
restriction `Hʲ_G(X, A) → Hʲ(X, A)` to the fibre is surjective for `j ≤ r`, `j ≡ r` modulo two. See
T. tom Dieck, *Transformation Groups* (de Gruyter 1987), III.(4.16) and (4.17).

* `TopComb.RelativeDouble.retractKernelEquiv`: the cohomology of a pair as a kernel;
* `TopComb.BorelCyclicDegrees.dimension_borelPair`: the bound and the case of equality.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TauCeti AlgebraicTopology

namespace TopComb

open BorelCyclicDegrees Volovikov.Periodicity RelativeDouble

variable {p : ℕ} [Fact p.Prime]

namespace RelativeDouble

section Kernel

variable {P : TopPair.{0}} {W : Type} [TopologicalSpace W] (j : W ≃ₜ Double (rangeSet P))

/-- The retraction of the double onto its bottom copy. -/
def collapse : TopCat.of W ⟶ TopCat.of W := retraction j ≫ section₀ j

/-- The retraction is idempotent. -/
theorem collapse_comp_collapse : collapse j ≫ collapse j = collapse j := by
  rw [collapse, Category.assoc, ← Category.assoc (section₀ j), section_comp_retraction,
    Category.id_comp]

/-- A class of the double is in the kernel of the retraction onto the bottom copy if and only if its
restriction to the bottom copy vanishes. -/
theorem mem_retractKernel_collapse {n : ℕ} (x : CohomologyGroup (ZMod p) (TopCat.of W) n) :
    x ∈ retractKernel (p := p) (collapse j) n ↔ cohomologyMap (section₀ j) n x = 0 := by
  have h : coverPull (p := p) (collapse j) n x =
      cohomologyMap (retraction j) n (cohomologyMap (section₀ j) n x) :=
    ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (R := Fp p) (k := ZMod p) (M := Fp p) _ _ n) x
  refine LinearMap.mem_ker.trans ⟨fun hx ↦ ?_, fun hx ↦ h.trans (by rw [hx, map_zero])⟩
  have h₁ : cohomologyMap (section₀ j) n (cohomologyMap (retraction j) n
      (cohomologyMap (section₀ j) n x)) = cohomologyMap (section₀ j) n x := by
    rw [← cohomologyMap_comp, section_comp_retraction, cohomologyMap_id]
  rw [← h₁, ← h, hx, map_zero]

/-- **The cohomology of a pair** is the kernel of the retraction of the double onto its bottom copy.
-/
def retractKernelEquiv (n : ℕ) :
    PairCohomology.Group (ZMod p) P n ≃ₗ[ZMod p] retractKernel (p := p) (collapse j) n :=
  LinearEquiv.ofBijective ((toDegree (K := ZMod p) j n).codRestrict _ fun x ↦
      (mem_retractKernel_collapse j _).2 ((exact_toDegree j n _).2 ⟨x, rfl⟩))
    ⟨fun _ _ h ↦ injective_toDegree j n (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨x, hx⟩ := (exact_toDegree j n _).1 ((mem_retractKernel_collapse j _).1 z.2)
      exact ⟨x, Subtype.ext hx⟩⟩

/-- The isomorphism is the map to the cohomology of the double. -/
theorem retractKernelEquiv_coe (n : ℕ) (x : PairCohomology.Group (ZMod p) P n) :
    (retractKernelEquiv j n x : BorelCyclicDegrees.H p (TopCat.of W) n) = toDegree j n x := rfl

end Kernel

end RelativeDouble

namespace BorelCyclicDegrees

variable {X : Type} [TopologicalSpace X] [MulAction (Cg p) X] [ContinuousConstSMul (Cg p) X]
  (A : SubMulAction (Cg p) X)

/-- The retraction of the double onto its bottom copy as an equivariant map. -/
def collapseMap : EquivariantMap (Cg p) (Double (A : Set X)) (Double (A : Set X)) :=
  { (bottom (A : Set X)).comp (fold (A : Set X)) with map_smul' := fun _ _ ↦ rfl }

/-- The retraction of `EG × D` over the retraction of the double `D`. -/
def totalCollapse : Total p (Double (A : Set X)) ⟶ Total p (Double (A : Set X)) :=
  TopCat.ofHom ((ContinuousMap.id _).prodMap (collapseMap A).toContinuousMap)

/-- The projection `EG × D → D`. -/
def totalSnd : Total p (Double (A : Set X)) ⟶ TopCat.of (Double (A : Set X)) :=
  TopCat.ofHom ContinuousMap.snd

omit [ContinuousConstSMul (Cg p) X] in
/-- The projection `EG × D → D` induces isomorphisms in cohomology. -/
theorem bijective_totalSnd (n : ℕ) : Function.Bijective (coverPull (p := p) (totalSnd A) n) :=
  (projXEquiv p (Double (A : Set X)) n).bijective

/-- The kernels of the retractions of `EG × D` and of `D`. -/
def totalKernelEquiv (n : ℕ) :
    retractKernel (p := p) (collapse (subsetDoubleHomeomorph (A : Set X))) n ≃ₗ[ZMod p]
      retractKernel (p := p) (totalCollapse A) n := by
  have h (x : BorelCyclicDegrees.H p (TopCat.of (Double (A : Set X))) n) :
      coverPull (p := p) (totalCollapse A) n (coverPull (totalSnd A) n x) =
        coverPull (totalSnd A) n
          (coverPull (collapse (subsetDoubleHomeomorph (A : Set X))) n x) := by
    refine (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := Fp p) (k := ZMod p)
      (M := Fp p) (totalCollapse A) (totalSnd A) n) x).symm.trans ?_
    exact ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := Fp p) (k := ZMod p)
      (M := Fp p) (totalSnd A) (collapse (subsetDoubleHomeomorph (A : Set X))) n) x
  refine (LinearEquiv.ofBijective _ (bijective_totalSnd A n)).submoduleMap _ |>.trans
    (LinearEquiv.ofEq _ _ (Submodule.ext fun y ↦ ⟨?_, fun hy ↦ ?_⟩))
  · rintro ⟨x, hx, rfl⟩
    exact LinearMap.mem_ker.2 ((h x).trans ((congrArg _ (LinearMap.mem_ker.1 hx)).trans
      (map_zero _)))
  · obtain ⟨x, rfl⟩ := (bijective_totalSnd A n).2 y
    refine ⟨x, LinearMap.mem_ker.2 ((bijective_totalSnd A n).1 ?_), rfl⟩
    exact (h x).symm.trans ((LinearMap.mem_ker.1 hy).trans (map_zero _).symm)

omit [ContinuousConstSMul (Cg p) X] in
/-- The isomorphism of the kernels is the pullback. -/
theorem totalKernelEquiv_coe (n : ℕ)
    (x : retractKernel (p := p) (collapse (subsetDoubleHomeomorph (A : Set X))) n) :
    (totalKernelEquiv A n x : BorelCyclicDegrees.H p (Total p (Double (A : Set X))) n) =
      coverPull (totalSnd A) n x.1 := rfl

/-- The relative cohomology of `(X, A)` in the cohomology of `EG × D`. -/
def fiberKernelEquiv (n : ℕ) :
    PairCohomology.Group (ZMod p) (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) n ≃ₗ[ZMod p]
      retractKernel (p := p) (totalCollapse A) n :=
  (retractKernelEquiv (P := TopPair.ofSubset (X := TopCat.of X) (A : Set X))
    (subsetDoubleHomeomorph (A : Set X)) n).trans (totalKernelEquiv A n)

/-- The square of the retractions of `EG × D` and of `D_G`. -/
theorem totalCollapse_quotientMap :
    totalCollapse A ≫ quotientMap p (Double (A : Set X)) =
      quotientMap p (Double (A : Set X)) ≫
        collapse (P := borelPair A) (borelDoubleHomeomorph A) := by
  refine TopCat.ext fun z ↦ ?_
  rw [collapse, retraction_borelDouble, section_borelDouble]
  refine Eq.symm (((congrArg (borelMap (bottomMap A)) (borelMap_mk (foldMap A) z.1 z.2))).trans ?_)
  exact borelMap_mk (bottomMap A) z.1 (foldMap A z.2)

/-- The restriction to the fibre for the double and for the pair. -/
theorem toDegree_fiber (e : universalGSpace (Cg p)) (n : ℕ)
    (x : PairCohomology.Group (ZMod p) (borelPair A) n) :
    toDegree (P := TopPair.ofSubset (X := TopCat.of X) (A : Set X))
        (subsetDoubleHomeomorph (A : Set X)) n
        (TopPair.singularCohomologyMap (borelPairFiberInclAt A e) n x) =
      cohomologyMap (TopCat.ofHom (borelFiberInclAt (X := Double (A : Set X)) e)) n
        (toDegree (borelDoubleHomeomorph A) n x) :=
  toDegree_map (borelDoubleHomeomorph A)
    (P := borelPair A) (Q := TopPair.ofSubset (X := TopCat.of X) (A : Set X))
    (subsetDoubleHomeomorph (A : Set X)) (borelPairFiberInclAt A e)
    (borelFiberInclAt (X := Double (A : Set X)) e)
    (fun d ↦ borelDoubleHomeomorph_mk A e d) n x

/-- **A dimension bound for the Borel cohomology of a pair** and the case of equality (T. tom Dieck,
*Transformation Groups*, III.(4.16), (4.17)): if all `Hʲ(X, A; 𝔽_p)` are finite dimensional, then
`dim Hʳ_G(X, A) ≤ ∑_{j ≤ r} dim Hʲ(X, A)`, and equality implies that the restriction to the fibre
is surjective in the degrees `j ≤ r` with `r - j` even. -/
theorem dimension_borelPair
    (hfin : ∀ j, FiniteDimensional (ZMod p)
      (PairCohomology.Group (ZMod p) (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) j))
    (e : universalGSpace (Cg p)) (r : ℕ) :
    FiniteDimensional (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) ∧
      (Module.finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) ≤
        ∑ j ∈ Finset.range (r + 1), Module.finrank (ZMod p)
          (PairCohomology.Group (ZMod p) (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) j)) ∧
      ((∑ j ∈ Finset.range (r + 1), Module.finrank (ZMod p)
          (PairCohomology.Group (ZMod p) (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) j)) ≤
        Module.finrank (ZMod p) (PairCohomology.Group (ZMod p) (borelPair A) r) →
          ∀ j, j ≤ r → (r - j) % 2 = 0 → Function.Surjective
            (TopPair.singularCohomologyMap (R := ModuleCat.of (ZMod p) (ZMod p)) (k := ZMod p)
              (M := ModuleCat.of (ZMod p) (ZMod p)) (borelPairFiberInclAt A e) j)) := by
  have H := dimension_retract_cover (isCovering p (Double (A : Set X)))
    (normC_section p (Double (A : Set X))) (ε := totalCollapse A)
    (TopCat.ext fun _ ↦ rfl) (fun _ ↦ TopCat.ext fun _ ↦ rfl)
    (collapse_comp_collapse (P := borelPair A) (borelDoubleHomeomorph A))
    (totalCollapse_quotientMap A) r fun j ↦ Module.Finite.equiv (fiberKernelEquiv A j)
  have hs : ∑ j ∈ Finset.range (r + 1),
      Module.finrank (ZMod p) (retractKernel (p := p) (totalCollapse A) j) =
        ∑ j ∈ Finset.range (r + 1), Module.finrank (ZMod p)
          (PairCohomology.Group (ZMod p) (TopPair.ofSubset (X := TopCat.of X) (A : Set X)) j) :=
    Finset.sum_congr rfl fun j _ ↦ (fiberKernelEquiv A j).finrank_eq.symm
  let ψ (j : ℕ) := retractKernelEquiv (p := p) (P := borelPair A) (borelDoubleHomeomorph A) j
  rw [hs] at H
  have := H.1
  rw [(ψ r).finrank_eq]
  refine ⟨Module.Finite.equiv (ψ r).symm, H.2.1, fun h j hj hj' z ↦ ?_⟩
  obtain ⟨w, hw, hz⟩ := H.2.2 h j hj hj' _ (fiberKernelEquiv A j z).2
  obtain ⟨x, hx⟩ := (ψ j).surjective ⟨w, hw⟩
  refine ⟨x, injective_toDegree (K := ZMod p)
    (P := TopPair.ofSubset (X := TopCat.of X) (A : Set X))
    (subsetDoubleHomeomorph (A : Set X)) j ?_⟩
  refine (toDegree_fiber A e j x).trans ?_
  have hx' : toDegree (borelDoubleHomeomorph A) j x = w := congrArg Subtype.val hx
  rw [hx']
  let u : TopCat.of (Double (A : Set X)) ⟶ Total p (Double (A : Set X)) :=
    TopCat.ofHom ⟨fun d ↦ (e, d), continuous_const.prodMk continuous_id⟩
  have h₁ : cohomologyMap (TopCat.ofHom (borelFiberInclAt (X := Double (A : Set X)) e)) j w =
      cohomologyMap u j (cohomologyMap (quotientMap p (Double (A : Set X))) j w) :=
    cohomologyMap_comp (K := ZMod p) u (quotientMap p (Double (A : Set X))) j w
  have h₂ (y : BorelCyclicDegrees.H p (TopCat.of (Double (A : Set X))) j) :
      cohomologyMap u j (cohomologyMap (totalSnd A) j y) = y := by
    rw [← cohomologyMap_comp, show u ≫ totalSnd A = 𝟙 _ from rfl, cohomologyMap_id]
  exact h₁.trans ((congrArg (cohomologyMap u j) hz).trans (h₂ _))

end BorelCyclicDegrees

end TopComb
