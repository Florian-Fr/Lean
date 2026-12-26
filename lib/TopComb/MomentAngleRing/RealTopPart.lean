module

public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Point
public import TopComb.MomentAngleRing.NegativePart

/-!
# The top part of the cohomology of real coordinate complements

Let `K` be a simplicial complex on a finite set `ι`, and let `P = signProduct K l` be the polyhedral
product of the pairs `(X i, {l i ≠ 0})` for continuous linear functionals `l i` on real normed
spaces; for `X i = ℝ` this is homotopy equivalent to the real moment-angle complex of `K`. The part
of the cohomology of `P` for the set of all coordinates is the reduced cohomology of the polyhedron
of `K` in the degree one lower.

## Main definitions and statements

* `TopComb.MomentAngleRing.degreePart R hP J n`: the classes of degree `n` of the part for `J`.
* `TopComb.MomentAngleRing.ReducedCohomologyGroup R Y n`: the cokernel of the map from the
  cohomology of a point.
* `TopComb.MomentAngleRing.signProductPartEquiv`: the part in degree `n + 1` is the reduced
  cohomology of the polyhedron of `K` in degree `n`.
* `TopComb.MomentAngleRing.signProductPartZeroEquiv`: in degree `0` the part is zero if `K` has a
  face, and it is the ring of coefficients if `K` has no faces.
* `TopComb.MomentAngleRing.AugmentedCohomology K R j`: the reduced cohomology of the polyhedron of
  `K` in degree `j - 1`; `TopComb.MomentAngleRing.signTopEquiv`: the isomorphism in all degrees;
  `TopComb.MomentAngleRing.augmentedMap_signTopEquiv`: it is natural for subcomplexes.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TauCeti PreAbstractSimplicialComplex TopComb.PolyhedralProducts

namespace TopComb.MomentAngleRing

variable {ι : Type}

/-! ### The parts in a fixed degree -/

section Degree

variable [DecidableEq ι] {X : ι → Type} [∀ i, TopologicalSpace (X i)] {a : ∀ i, X i}
  {P Q : Set (∀ i, X i)} (R : Type) [CommRing R]

/-- The endomorphism of the cohomology of degree `n` induced by the map that replaces the coordinate
`i` by the base point. -/
def resetDeg (hP : ResetClosed a P) (n : ℕ) (i : ι) :
    Module.End R (CohomologyGroup R (TopCat.of P) n) := degPull R (resetOn hP {i}) n

theorem resetDeg_apply (hP : ResetClosed a P) (n : ℕ) (i : ι)
    (z : CohomologyGroup R (TopCat.of P) n) :
    resetDeg R hP n i z = degPull R (resetOn hP {i}) n z := rfl

theorem resetDeg_mul_resetDeg (hP : ResetClosed a P) (n : ℕ) (i j : ι) :
    resetDeg R hP n i * resetDeg R hP n j = degPull R (resetOn hP {i, j}) n := by
  refine LinearMap.ext fun z => ?_
  refine (degPull_comp R _ _ n z).symm.trans ?_
  rw [resetOn_comp, Finset.union_comm]
  rfl

theorem resetDeg_idem (hP : ResetClosed a P) (n : ℕ) (i : ι) :
    resetDeg R hP n i * resetDeg R hP n i = resetDeg R hP n i := by
  rw [resetDeg_mul_resetDeg, Finset.pair_eq_singleton]
  rfl

theorem resetDeg_commute (hP : ResetClosed a P) (n : ℕ) (i j : ι) :
    Commute (resetDeg R hP n i) (resetDeg R hP n j) := by
  change _ * _ = _ * _
  rw [resetDeg_mul_resetDeg, resetDeg_mul_resetDeg, Finset.pair_comm]

/-- **The classes of degree `n` of the part of the cohomology for a set `J` of coordinates.** -/
def degreePart (hP : ResetClosed a P) (J : Finset ι) (n : ℕ) :
    Submodule R (CohomologyGroup R (TopCat.of P) n) := setPart (resetDeg R hP n) J

variable {R}

theorem mem_degreePart {hP : ResetClosed a P} {J : Finset ι} {n : ℕ}
    {z : CohomologyGroup R (TopCat.of P) n} : z ∈ degreePart R hP J n ↔
      (∀ i ∈ J, degPull R (resetOn hP {i}) n z = 0) ∧
        ∀ i ∉ J, degPull R (resetOn hP {i}) n z = z := Iff.rfl

theorem mem_degreePart_univ [Fintype ι] {hP : ResetClosed a P} {n : ℕ}
    {z : CohomologyGroup R (TopCat.of P) n} : z ∈ degreePart R hP Finset.univ n ↔
      ∀ i, degPull R (resetOn hP {i}) n z = 0 :=
  mem_degreePart.trans ⟨fun h i => h.1 i (Finset.mem_univ i),
    fun h => ⟨fun i _ => h i, fun i hi => absurd (Finset.mem_univ i) hi⟩⟩

/-- A class of degree `n` lies in the part for `J` if and only if it does so as an element of the
cohomology ring. -/
theorem cohomologyOf_mem_cohomologyPart {hP : ResetClosed a P} {J : Finset ι} {n : ℕ}
    {z : CohomologyGroup R (TopCat.of P) n} :
    cohomologyOf n z ∈ cohomologyPart R hP J ↔ z ∈ degreePart R hP J n := by
  have hof : Function.Injective (cohomologyOf (K := R) (X := TopCat.of P) n) :=
    DirectSum.of_injective n
  rw [mem_cohomologyPart, mem_degreePart]
  simp only [ringPull_cohomologyOf, map_eq_zero_iff _ hof, hof.eq_iff]

variable (R) in
/-- **The decomposition in a fixed degree**: `Hⁿ(P; R)` is the direct sum of the parts for the sets
of coordinates. -/
theorem isInternal_degreePart [Fintype ι] (hP : ResetClosed a P) (n : ℕ) :
    DirectSum.IsInternal fun J => degreePart R hP J n :=
  isInternal_setPart (resetDeg_idem R hP n) (resetDeg_commute R hP n)

theorem degPull_mem_degreePart {hP : ResetClosed a P} {hQ : ResetClosed a Q} (f : C(Q, P))
    (hf : ∀ i, (resetOn hP {i}).comp f = f.comp (resetOn hQ {i})) {J : Finset ι} {n : ℕ}
    {z : CohomologyGroup R (TopCat.of P) n} (hz : z ∈ degreePart R hP J n) :
    degPull R f n z ∈ degreePart R hQ J n := by
  refine map_mem_setPart (degPull R f n) (fun i x => ?_) hz
  rw [resetDeg_apply, resetDeg_apply, ← degPull_comp, ← degPull_comp, hf]

variable (R) in
/-- The restriction of the parts to a subset that is closed under the maps that replace coordinates
by the base points. -/
def restrictPart (hP : ResetClosed a P) (hQ : ResetClosed a Q) (h : Q ⊆ P) (J : Finset ι) (n : ℕ) :
    degreePart R hP J n →ₗ[R] degreePart R hQ J n :=
  (degPull R (ContinuousMap.inclusion h) n).restrict
    fun _ hz => degPull_mem_degreePart (ContinuousMap.inclusion h) (fun _ => rfl) hz

theorem restrictPart_apply (hP : ResetClosed a P) (hQ : ResetClosed a Q) (h : Q ⊆ P)
    (J : Finset ι) (n : ℕ) (z : degreePart R hP J n) :
    (restrictPart R hP hQ h J n z).1 = degPull R (ContinuousMap.inclusion h) n z.1 := rfl

variable (R) in
/-- A homotopy equivalence that commutes with the maps that replace coordinates by the base points
induces isomorphisms of the parts. -/
def degreePartCongr {hP : ResetClosed a P} {hQ : ResetClosed a Q}
    (e : ContinuousMap.HomotopyEquiv Q P)
    (he : ∀ i, (resetOn hP {i}).comp e.toFun = e.toFun.comp (resetOn hQ {i})) (J : Finset ι)
    (n : ℕ) : degreePart R hP J n ≃ₗ[R] degreePart R hQ J n :=
  (degPullEquiv R e n).ofSubmodules _ _ (by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact degPull_mem_degreePart e.toFun he hw
    · intro hz
      obtain ⟨w, rfl⟩ := (degPullEquiv R e n).surjective z
      have hinj := (degPullEquiv R e n).injective
      have h (i : ι) : degPull R e.toFun n (degPull R (resetOn hP {i}) n w) =
          degPull R (resetOn hQ {i}) n (degPull R e.toFun n w) := by
        rw [← degPull_comp, ← degPull_comp, he]
      refine ⟨w, ⟨fun i hi => hinj ?_, fun i hi => hinj ?_⟩, rfl⟩
      · exact (h i).trans ((hz.1 i hi).trans (map_zero _).symm)
      · exact (h i).trans (hz.2 i hi))

end Degree

/-! ### Reduced cohomology -/

section Reduced

variable (R : Type) [CommRing R] (Y : Type) [TopologicalSpace Y]

/-- The classes of the space `Y` that come from a point. -/
def pointClasses (n : ℕ) : Submodule R (CohomologyGroup R (TopCat.of Y) n) :=
  LinearMap.range (degPull R (ContinuousMap.const Y PUnit.unit.{1}) n)

/-- **The reduced cohomology of a space**: the cohomology modulo the classes that come from a point.
In positive degrees this is the cohomology (`reducedCohomologyGroupEquiv`). -/
abbrev ReducedCohomologyGroup (n : ℕ) : Type :=
  CohomologyGroup R (TopCat.of Y) n ⧸ pointClasses R Y n

theorem subsingleton_cohomologyGroup_succ [ContractibleSpace Y] (n : ℕ) :
    Subsingleton (CohomologyGroup R (TopCat.of Y) (n + 1)) :=
  have : ContractibleSpace (TopCat.of Y) := ‹ContractibleSpace Y›
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_contractibleSpace _ _ _
    (TopCat.of Y) n.succ_ne_zero)

theorem pointClasses_succ (n : ℕ) : pointClasses R Y (n + 1) = ⊥ := by
  have := subsingleton_cohomologyGroup_succ R PUnit.{1} n
  refine LinearMap.range_eq_bot.mpr (LinearMap.ext fun z => ?_)
  rw [Subsingleton.elim z 0, map_zero, map_zero]

/-- In positive degrees the reduced cohomology is the cohomology. -/
def reducedCohomologyGroupEquiv (n : ℕ) :
    ReducedCohomologyGroup R Y (n + 1) ≃ₗ[R] CohomologyGroup R (TopCat.of Y) (n + 1) :=
  Submodule.quotEquivOfEqBot _ (pointClasses_succ R Y n)

variable {Y}

/-- A homotopy equivalence induces an isomorphism in reduced cohomology. -/
def reducedCohomologyGroupCongr {Z : Type} [TopologicalSpace Z]
    (e : ContinuousMap.HomotopyEquiv Y Z) (n : ℕ) :
    ReducedCohomologyGroup R Z n ≃ₗ[R] ReducedCohomologyGroup R Y n :=
  Submodule.Quotient.equiv _ _ (degPullEquiv R e n) (by
    ext z
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, degPull_comp R (ContinuousMap.const Z PUnit.unit) e.toFun n w⟩
    · rintro ⟨w, rfl⟩
      exact ⟨_, ⟨w, rfl⟩, (degPull_comp R (ContinuousMap.const Z PUnit.unit) e.toFun n w).symm⟩)

/-- The map in reduced cohomology induced by a continuous map. -/
def reducedPull {Z : Type} [TopologicalSpace Z] (f : C(Y, Z)) (n : ℕ) :
    ReducedCohomologyGroup R Z n →ₗ[R] ReducedCohomologyGroup R Y n :=
  Submodule.mapQ _ _ (degPull R f n) (by
    rintro _ ⟨w, rfl⟩
    exact ⟨w, degPull_comp R (ContinuousMap.const Z PUnit.unit) f n w⟩)

theorem reducedPull_mk {Z : Type} [TopologicalSpace Z] (f : C(Y, Z)) (n : ℕ)
    (z : CohomologyGroup R (TopCat.of Z) n) : reducedPull R f n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (degPull R f n z) := rfl

/-- The classes that come from a contractible space are the classes that come from a point. -/
theorem range_degPull_of_contractibleSpace {Z : Type} [TopologicalSpace Z] [ContractibleSpace Z]
    (f : C(Y, Z)) (n : ℕ) : LinearMap.range (degPull R f n) = pointClasses R Y n := by
  obtain ⟨z₀, hz₀⟩ := id_nullhomotopic Z
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨degPull R (ContinuousMap.const PUnit.{1} z₀) n w, ?_⟩
    rw [← degPull_comp]
    have h : degPull R (ContinuousMap.const Z z₀) n w = w := by
      rw [← degPull_homotopic R hz₀, degPull_id]
    conv_rhs => rw [← h, ← degPull_comp]
    rfl
  · rintro ⟨w, rfl⟩
    exact ⟨degPull R (ContinuousMap.const Z PUnit.unit) n w, (degPull_comp R _ f n w).symm⟩

/-- The value of a class of degree `0` at a point. -/
def zeroValue (y : Y) : CohomologyGroup R (TopCat.of Y) 0 →ₗ[R] R :=
  singularCohomologyZeroEval (k := R) (X := TopCat.of Y) y

theorem zeroValue_ext {u v : CohomologyGroup R (TopCat.of Y) 0}
    (h : ∀ y : Y, zeroValue R y u = zeroValue R y v) : u = v :=
  singularCohomologyZero_ext (k := R) (X := TopCat.of Y) h

theorem zeroValue_degPull {Z : Type} [TopologicalSpace Z] (f : C(Y, Z)) (y : Y)
    (u : CohomologyGroup R (TopCat.of Z) 0) :
    zeroValue R y (degPull R f 0 u) = zeroValue R (f y) u :=
  singularCohomologyZeroEval_naturality (k := R) (TopCat.ofHom f) y u

theorem zeroValue_eq_of_joined {x y : Y} (h : Joined x y)
    (u : CohomologyGroup R (TopCat.of Y) 0) : zeroValue R x u = zeroValue R y u :=
  singularCohomologyZeroEval_eq_of_joined (k := R) (X := TopCat.of Y) h u

theorem exists_zeroValue_eq (f : Y → R) (hf : ∀ x y, Joined x y → f x = f y) :
    ∃ u : CohomologyGroup R (TopCat.of Y) 0, ∀ x, zeroValue R x u = f x :=
  exists_singularCohomologyZeroEval_eq (k := R) (X := TopCat.of Y) f hf

end Reduced

/-! ### The top part -/

variable [DecidableEq ι] [Fintype ι] {K : PreAbstractSimplicialComplex ι} {X : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] {l : ∀ i, X i →L[ℝ] ℝ} {a : ∀ i, X i}
  (ha : ∀ i, l i (a i) = 1) (R : Type) [CommRing R]

/-- The points of `signProduct K l` with a positive coordinate. -/
def posPart (K : PreAbstractSimplicialComplex ι) (l : ∀ i, X i →L[ℝ] ℝ) : Set (∀ i, X i) :=
  {x | x ∈ signProduct K l ∧ ∃ i, 0 < l i (x i)}

omit [DecidableEq ι] [Fintype ι] in
theorem posPart_subset : posPart K l ⊆ signProduct K l := fun _ hx => hx.1

omit [DecidableEq ι] in
theorem signCover_univ : signCover K l ∅ Finset.univ = posPart K l := by
  ext x
  simp [signCover, signPart, posPart]

omit [DecidableEq ι] [Fintype ι] in
theorem signPart_empty : signPart K l ∅ = signProduct K l := by
  ext x
  simp [signPart]

omit [DecidableEq ι] in
theorem isOpen_posPart : IsOpen (posPart K l) := by
  rw [← signCover_univ]
  exact isOpen_signCover _ _

/-- The restriction to `posPart K l` is surjective, and its kernel is the part for the set of all
coordinates. -/
theorem surjective_and_ker_posPart (n : ℕ) :
    Function.Surjective (degPull R (ContinuousMap.inclusion (posPart_subset (K := K) (l := l))) n) ∧
      ∀ z, degPull R (ContinuousMap.inclusion (posPart_subset (K := K) (l := l))) n z = 0 ↔
        z ∈ degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ n := by
  have key {B T : Set (∀ i, X i)} (hB : B = signProduct K l) (hT : T = posPart K l)
      (hTB : T ⊆ B) (hc : ResetClosed a B)
      (h : Function.Surjective (ringPull R (ContinuousMap.inclusion hTB)) ∧
        ∀ z, ringPull R (ContinuousMap.inclusion hTB) z = 0 ↔
          ∀ j ∈ Finset.univ, ringPull R (resetOn hc {j}) z = 0) :
      Function.Surjective (ringPull R (ContinuousMap.inclusion (posPart_subset (K := K)
        (l := l)))) ∧ ∀ z, ringPull R (ContinuousMap.inclusion (posPart_subset (K := K)
          (l := l))) z = 0 ↔ ∀ j ∈ Finset.univ,
            ringPull R (resetOn (resetClosed_signProduct (K := K) ha) {j}) z = 0 := by
    subst hB hT
    exact h
  obtain ⟨h₁, h₂⟩ := key signPart_empty signCover_univ (signCover_subset ∅ Finset.univ)
    (resetClosed_signPart ha ∅) (surjective_and_ker_signCover ha ∅ Finset.univ R)
  have hof (B : Set (∀ i, X i)) : Function.Injective
      (cohomologyOf (K := R) (X := TopCat.of B) n) := DirectSum.of_injective n
  refine ⟨fun y => ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := h₁ (cohomologyOf n y)
    refine ⟨z n, ?_⟩
    rw [← ringPull_apply_degree, hz]
    exact DirectSum.of_eq_same n y
  · have h := h₂ (cohomologyOf n z)
    simp only [ringPull_cohomologyOf, map_eq_zero_iff _ (hof _)] at h
    rw [h, mem_degreePart_univ]
    simp

omit [DecidableEq ι] [Fintype ι] in
theorem signProduct_subset_union : signProduct K l ⊆ posPart K l ∪ negPart K l := by
  intro x hx
  by_cases h : ∃ i, 0 < l i (x i)
  · exact .inl ⟨hx, h⟩
  · exact .inr (mem_negPart_of_nonpos hx fun i => not_lt.mp fun h' => h ⟨i, h'⟩)

omit [DecidableEq ι] [Fintype ι] in
theorem linkPart_subset_posPart : linkPart K l ⊆ posPart K l := fun _ hx =>
  ⟨negPart_subset hx.1, hx.2⟩

omit [DecidableEq ι] [Fintype ι] in
theorem posPart_inter_negPart_subset : posPart K l ∩ negPart K l ⊆ linkPart K l :=
  fun _ hx => ⟨hx.2, hx.1.2⟩

variable (K l) in
omit [DecidableEq ι] in
/-- The connecting map of the cover of `signProduct K l` by `posPart K l` and `negPart K l`, on the
cohomology of the polyhedron of `K`. -/
def linkConnecting (n : ℕ) : CohomologyGroup R (TopCat.of (Nerve.Poly K)) n →ₗ[R]
    CohomologyGroup R (TopCat.of (signProduct K l)) (n + 1) :=
  connectingMap R (isOpen_posPart (K := K) (l := l)) isOpen_negPart posPart_subset
    signProduct_subset_union linkPart_subset_posPart (fun _ hx => hx.1)
      posPart_inter_negPart_subset n ∘ₗ degPull R (linkToPoly K l) n

omit [DecidableEq ι] in
include ha in
theorem linkConnecting_eq_zero_iff [DecidableEq ι] (n : ℕ)
    (x : CohomologyGroup R (TopCat.of (Nerve.Poly K)) n) :
    linkConnecting K l R n x = 0 ↔ x ∈ pointClasses R (Nerve.Poly K) n := by
  have hc := contractibleSpace_negPart (K := K) ha
  obtain ⟨hs, -⟩ := surjective_and_ker_posPart (K := K) ha R n
  have hIV : linkPart K l ⊆ negPart K l := fun x hx => hx.1
  let e := degPullEquiv R (linkPartHomotopyEquiv (K := K) ha) n
  refine (connectingMap_eq_zero_iff R isOpen_posPart isOpen_negPart posPart_subset negPart_subset
    signProduct_subset_union linkPart_subset_posPart hIV posPart_inter_negPart_subset n
      (e x)).trans ?_
  have h₁ : (∃ u v, e x = degPull R (ContinuousMap.inclusion linkPart_subset_posPart) n u -
      degPull R (ContinuousMap.inclusion hIV) n v) ↔ e x ∈ pointClasses R (linkPart K l) n := by
    rw [← range_degPull_of_contractibleSpace R (ContinuousMap.inclusion hIV) n]
    constructor
    · rintro ⟨u, v, h⟩
      obtain ⟨z, rfl⟩ := hs u
      refine ⟨degPull R (ContinuousMap.inclusion negPart_subset) n z - v, ?_⟩
      rw [h, map_sub, ← degPull_comp, ← degPull_comp]
      rfl
    · rintro ⟨v, h⟩
      exact ⟨0, -v, by rw [map_zero, map_neg, sub_neg_eq_add, zero_add, h]⟩
  rw [h₁]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, e.injective ((degPull_comp R (ContinuousMap.const (Nerve.Poly K) PUnit.unit)
      (linkToPoly K l) n w).symm.trans hw)⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, degPull_comp R (ContinuousMap.const (Nerve.Poly K) PUnit.unit) (linkToPoly K l) n w⟩

include ha in
theorem exists_linkConnecting_eq_iff (n : ℕ)
    (y : CohomologyGroup R (TopCat.of (signProduct K l)) (n + 1)) :
    (∃ x, linkConnecting K l R n x = y) ↔
      y ∈ degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ (n + 1) := by
  have hc := contractibleSpace_negPart (K := K) ha
  have := subsingleton_cohomologyGroup_succ R (negPart K l) n
  let e := degPullEquiv R (linkPartHomotopyEquiv (K := K) ha) n
  rw [← (surjective_and_ker_posPart (K := K) ha R (n + 1)).2]
  refine Iff.trans ⟨?_, ?_⟩ ((exists_connectingMap_eq_iff R isOpen_posPart isOpen_negPart
    posPart_subset negPart_subset signProduct_subset_union linkPart_subset_posPart
      (fun x hx => hx.1) posPart_inter_negPart_subset n y).trans
        (and_iff_left (Subsingleton.elim _ _)))
  · rintro ⟨x, h⟩
    exact ⟨e x, h⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨x, rfl⟩

/-- **The top part of the cohomology of a real coordinate complement**: in degree `n + 1` it is the
reduced cohomology of the polyhedron of `K` in degree `n`. The isomorphism is a connecting map of
the Mayer–Vietoris sequence, composed with the homotopy equivalence `linkPartHomotopyEquiv`. The
coefficients are any commutative ring. -/
def signProductPartEquiv (n : ℕ) : ReducedCohomologyGroup R (Nerve.Poly K) n ≃ₗ[R]
    degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ (n + 1) :=
  LinearEquiv.ofBijective (Submodule.liftQ _ ((linkConnecting K l R n).codRestrict _
    fun x => (exists_linkConnecting_eq_iff ha R n _).mp ⟨x, rfl⟩) fun x hx => Subtype.ext
      ((linkConnecting_eq_zero_iff ha R n x).mpr hx)) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((linkConnecting_eq_zero_iff ha R n x).mp
        (congrArg Subtype.val hx))
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (exists_linkConnecting_eq_iff ha R n y).mpr hy
      exact ⟨Submodule.Quotient.mk x, rfl⟩)

theorem signProductPartEquiv_mk (n : ℕ) (x : CohomologyGroup R (TopCat.of (Nerve.Poly K)) n) :
    (signProductPartEquiv ha R n (Submodule.Quotient.mk x)).1 = linkConnecting K l R n x := rfl

/-- A class of degree `0` of the top part is determined by its value at a point of `negPart K l`. -/
theorem eq_zero_of_zeroValue_eq_zero
    {y : CohomologyGroup R (TopCat.of (signProduct K l)) 0}
    (hy : y ∈ degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0)
    {x : signProduct K l} (hx : x.1 ∈ negPart K l) (h : zeroValue R x y = 0) : y = 0 := by
  have hc := contractibleSpace_negPart (K := K) ha
  have h₀ := ((surjective_and_ker_posPart (K := K) ha R 0).2 y).mpr hy
  refine zeroValue_ext R fun z => ?_
  rw [map_zero]
  rcases signProduct_subset_union z.2 with h' | h'
  · have := zeroValue_degPull R (ContinuousMap.inclusion posPart_subset) ⟨z.1, h'⟩ y
    rw [h₀, map_zero] at this
    exact this.symm
  · rw [← h]
    have := (PathConnectedSpace.joined (⟨z.1, h'⟩ : negPart K l) ⟨x.1, hx⟩).map
      (ContinuousMap.inclusion (negPart_subset (K := K) (l := l))).continuous
    exact zeroValue_eq_of_joined R this y

/-- If `K` has a face, then the top part vanishes in degree `0`. -/
theorem degreePart_signProduct_zero_eq_bot (hK : ∃ σ, σ ∈ K) :
    degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0 = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).mpr fun y hy => ?_
  obtain ⟨σ, hσ⟩ := hK
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hσ).1
  let x : ∀ i, X i := fun i => if i ∈ σ then a i else -a i
  have hx (j : ι) : l j (x j) = if j ∈ σ then 1 else -1 := by
    simp only [x]
    split_ifs <;> simp [ha j]
  have hx' : x ∈ negPart K l := ⟨σ, .inr hσ, fun j hj => by
    change l j (x j) < 0
    rw [hx, ite_eq_right hj]
    norm_num⟩
  have hx₀ : x ∈ signProduct K l := negPart_subset hx'
  refine eq_zero_of_zeroValue_eq_zero ha R hy (x := ⟨x, hx₀⟩) hx' ?_
  have h₀ := ((surjective_and_ker_posPart (K := K) ha R 0).2 y).mpr hy
  have := zeroValue_degPull R (ContinuousMap.inclusion posPart_subset)
    ⟨x, hx₀, i, by rw [hx, ite_eq_left hi]; exact one_pos⟩ y
  rw [h₀, map_zero] at this
  exact this.symm

omit [Fintype ι] in
/-- The ring of coefficients if `K` has no faces, and zero otherwise. -/
def emptyComplexCoefficients (K : PreAbstractSimplicialComplex ι) : Submodule R R where
  carrier := {r | (∃ σ, σ ∈ K) → r = 0}
  add_mem' h h' hK := by rw [h hK, h' hK, add_zero]
  zero_mem' _ := rfl
  smul_mem' c r h hK := by rw [h hK, smul_zero]

/-- The point with the coordinates `-a i`. -/
def negPoint (K : PreAbstractSimplicialComplex ι) : signProduct K l :=
  ⟨fun i => -a i, negPart_subset (neg_mem_negPart ha)⟩

theorem zeroValue_mem_emptyComplexCoefficients
    (y : degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0) :
    zeroValue R (negPoint ha K) y.1 ∈ emptyComplexCoefficients R K := fun hK => by
  have h : y.1 = 0 := (Submodule.mem_bot R).mp
    (degreePart_signProduct_zero_eq_bot ha R hK ▸ y.2)
  rw [h, map_zero]

variable (K) in
/-- The value of the classes of degree `0` of the top part at the point `-a`. -/
def signZeroValue : degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0 →ₗ[R]
    emptyComplexCoefficients R K where
  toFun y := ⟨zeroValue R (negPoint ha K) y.1, zeroValue_mem_emptyComplexCoefficients ha R y⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem bijective_signZeroValue : Function.Bijective (signZeroValue K ha R) := by
  have hx₀ : (negPoint ha K).1 ∈ negPart K l := neg_mem_negPart ha
  refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => Subtype.ext
    (eq_zero_of_zeroValue_eq_zero ha R y.2 hx₀ (congrArg Subtype.val hy)), fun r => ?_⟩
  by_cases hK : ∃ σ, σ ∈ K
  · exact ⟨0, Subtype.ext ((map_zero _).trans (r.2 hK).symm)⟩
  have hempty : posPart K l ∩ negPart K l = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨⟨-, i, hi⟩, σ, hσ, h⟩ := hx
    rcases hσ with rfl | hσ
    · exact lt_asymm hi (h i (Finset.notMem_empty i))
    · exact hK ⟨σ, hσ⟩
  let N : Set (signProduct K l) := {x | x.1 ∈ negPart K l}
  have hN : IsClopen N := by
    refine ⟨⟨?_⟩, isOpen_negPart.preimage continuous_subtype_val⟩
    have : Nᶜ = {x | x.1 ∈ posPart K l} := by
      ext x
      constructor
      · exact fun h => (signProduct_subset_union x.2).resolve_right h
      · intro h h'
        have h'' : x.1 ∈ posPart K l ∩ negPart K l := ⟨h, h'⟩
        rw [hempty] at h''
        exact h''
    rw [this]
    exact isOpen_posPart.preimage continuous_subtype_val
  classical
  obtain ⟨u, hu⟩ := exists_zeroValue_eq R (fun x : signProduct K l => if x ∈ N then r.1 else 0)
    fun x y hxy => by
      have h : x ∈ N ↔ y ∈ N := by
        have h₁ : y ∈ connectedComponent x := pathComponent_subset_component x hxy
        constructor
        · exact fun h => hN.connectedComponent_subset h h₁
        · intro h
          exact hN.connectedComponent_subset h
            (connectedComponent_eq h₁ ▸ mem_connectedComponent)
      simp only [h]
  refine ⟨⟨u, ((surjective_and_ker_posPart (K := K) ha R 0).2 u).mp (zeroValue_ext R
    fun x => ?_)⟩, ?_⟩
  · rw [zeroValue_degPull, hu, map_zero, ite_eq_right_iff]
    intro h
    have h' : x.1 ∈ posPart K l ∩ negPart K l := ⟨x.2, h⟩
    rw [hempty] at h'
    exact absurd h' (Set.notMem_empty _)
  · exact Subtype.ext ((hu (negPoint ha K)).trans (ite_eq_left hx₀))

/-- **The top part in degree `0`** is the ring of coefficients if `K` has no faces, and zero
otherwise. The isomorphism is the value at the point `-a`. -/
def signProductPartZeroEquiv : degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0
    ≃ₗ[R] emptyComplexCoefficients R K :=
  LinearEquiv.ofBijective (signZeroValue K ha R) (bijective_signZeroValue ha R)

theorem signProductPartZeroEquiv_apply
    (y : degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ 0) :
    (signProductPartZeroEquiv ha R y).1 = zeroValue R (negPoint ha K) y.1 := rfl

/-! ### All degrees, and restrictions to subcomplexes -/

variable (K) in
omit [Fintype ι] in
/-- **The reduced cohomology of the polyhedron of `K` in degree `j - 1`**, including `j = 0`: in
degree `-1` it is the ring of coefficients if `K` has no faces, and zero otherwise. -/
def AugmentedCohomology : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R (emptyComplexCoefficients R K)
  | n + 1 => ModuleCat.of R (ReducedCohomologyGroup R (Nerve.Poly K) n)

/-- **The top part for the pairs `(X i, {l i ≠ 0})` in every degree.** -/
def signTopEquiv (K : PreAbstractSimplicialComplex ι) :
    ∀ j, degreePart R (resetClosed_signProduct (K := K) ha) Finset.univ j ≃ₗ[R]
      AugmentedCohomology K R j
  | 0 => signProductPartZeroEquiv ha R
  | n + 1 => (signProductPartEquiv ha R n).symm

variable {L : PreAbstractSimplicialComplex ι}

omit [DecidableEq ι] [Fintype ι] in
theorem poly_subset (h : K ≤ L) :
    poly (⊤ : AbstractSimplicialComplex ι) K ⊆ poly (⊤ : AbstractSimplicialComplex ι) L :=
  fun _ hx => h hx

/-- The inclusion of the polyhedron of a subcomplex. -/
def polyInclusion (h : K ≤ L) : C(Nerve.Poly K, Nerve.Poly L) :=
  ContinuousMap.inclusion (poly_subset h)

/-- The restriction to a subcomplex in reduced cohomology. -/
def augmentedMap (h : K ≤ L) : ∀ j, AugmentedCohomology L R j →ₗ[R] AugmentedCohomology K R j
  | 0 => Submodule.inclusion fun _ hr hK => hr (hK.imp fun _ hσ => h hσ)
  | n + 1 => reducedPull R (polyInclusion h) n

omit [DecidableEq ι] [Fintype ι] in
theorem signProduct_mono (h : K ≤ L) : signProduct K l ⊆ signProduct L l :=
  polyhedralProduct_mono h fun _ => subset_rfl

omit [DecidableEq ι] [Fintype ι] in
theorem linkPart_mono (h : K ≤ L) : linkPart K l ⊆ linkPart L l := fun _ hx =>
  ⟨polyhedralProduct_mono h (fun _ => subset_rfl) hx.1, hx.2⟩

omit [DecidableEq ι] in
/-- The connecting maps are natural for subcomplexes. -/
theorem linkConnecting_degPull (h : K ≤ L) (n : ℕ)
    (x : CohomologyGroup R (TopCat.of (Nerve.Poly L)) n) :
    linkConnecting K l R n (degPull R (polyInclusion h) n x) =
      degPull R (ContinuousMap.inclusion (signProduct_mono h)) (n + 1)
        (linkConnecting L l R n x) := by
  have h₁ : degPull R (linkToPoly K l) n (degPull R (polyInclusion h) n x) =
      degPull R (ContinuousMap.inclusion (linkPart_mono h)) n (degPull R (linkToPoly L l) n x) :=
    (degPull_comp R (polyInclusion h) (linkToPoly K l) n x).symm.trans
      (degPull_comp R (linkToPoly L l) (ContinuousMap.inclusion (linkPart_mono h)) n x)
  unfold linkConnecting
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₁]
  exact connectingMap_degPull R isOpen_posPart isOpen_negPart posPart_subset
    signProduct_subset_union linkPart_subset_posPart (fun _ hx => hx.1)
      posPart_inter_negPart_subset isOpen_posPart isOpen_negPart posPart_subset
        signProduct_subset_union linkPart_subset_posPart (fun _ hx => hx.1)
          posPart_inter_negPart_subset (ContinuousMap.inclusion (signProduct_mono h))
            (ContinuousMap.inclusion (linkPart_mono h)) (fun x hx => ⟨signProduct_mono h x.2, hx.2⟩)
              (fun x hx => polyhedralProduct_mono h (fun _ => subset_rfl) hx) (fun _ => rfl) n _

theorem signProductPartEquiv_reducedPull (h : K ≤ L) (n : ℕ)
    (x : ReducedCohomologyGroup R (Nerve.Poly L) n) :
    signProductPartEquiv ha R n (reducedPull R (polyInclusion h) n x) =
      restrictPart R (resetClosed_signProduct ha) (resetClosed_signProduct ha)
        (signProduct_mono h) Finset.univ (n + 1) (signProductPartEquiv ha R n x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact Subtype.ext (linkConnecting_degPull R h n x)

theorem signProductPartZeroEquiv_restrictPart (h : K ≤ L)
    (z : degreePart R (resetClosed_signProduct (K := L) ha) Finset.univ 0) :
    (signProductPartZeroEquiv ha R (restrictPart R (resetClosed_signProduct ha)
      (resetClosed_signProduct ha) (signProduct_mono h) Finset.univ 0 z)).1 =
        (signProductPartZeroEquiv ha R z).1 := by
  rw [signProductPartZeroEquiv_apply, signProductPartZeroEquiv_apply, restrictPart_apply,
    zeroValue_degPull]
  rfl

/-- **The isomorphisms are compatible with the restriction to subcomplexes.** -/
theorem augmentedMap_signTopEquiv (h : K ≤ L) (j : ℕ)
    (z : degreePart R (resetClosed_signProduct (K := L) ha) Finset.univ j) :
    augmentedMap R h j (signTopEquiv ha R L j z) = signTopEquiv ha R K j (restrictPart R
      (resetClosed_signProduct ha) (resetClosed_signProduct ha) (signProduct_mono h)
        Finset.univ j z) := by
  cases j with
  | zero => exact Subtype.ext (signProductPartZeroEquiv_restrictPart ha R h z).symm
  | succ n =>
    obtain ⟨x, rfl⟩ := (signProductPartEquiv ha R n).surjective z
    refine Eq.trans ?_ ((congrArg (signProductPartEquiv ha R n).symm
      (signProductPartEquiv_reducedPull ha R h n x)).symm.trans
        ((signProductPartEquiv ha R n).symm_apply_apply _)).symm
    exact congrArg (reducedPull R (polyInclusion h) n)
      ((signProductPartEquiv ha R n).symm_apply_apply x)

end TopComb.MomentAngleRing
