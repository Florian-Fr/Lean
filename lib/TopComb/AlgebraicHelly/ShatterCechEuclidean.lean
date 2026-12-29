module

public import TopComb.AlgebraicHelly.ShatterCechSupported
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible

/-! # Čech cochain vanishing for finite open Euclidean families -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Limits TopologicalSpace

namespace TopComb.AlgebraicHelly
universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type u} [LinearOrder ι]
  (K : Type u) [Field K] (A : ι → Opens (TopCat.of E))

/-- The union open of the family. -/
def cechUnion : Opens (TopCat.of E) :=
  ⟨⋃ i, (A i : Set E), isOpen_iUnion fun i => (A i).isOpen⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder ι] in
theorem le_cechUnion (i : ι) : A i ≤ cechUnion A :=
  fun _ hx => Set.mem_iUnion.mpr ⟨i,hx⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LinearOrder ι] in
theorem relativeCechOpen_cover :
    ⋃ i, (relativeCechOpen (TopCat.of E) A (cechUnion A) i : Set (cechUnion A)) = Set.univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp x.property
    exact Set.mem_iUnion.mpr ⟨i,hi⟩

/-- An open subset of a d-dimensional real normed space has zero singular
homology in degrees at least d, as long as the degree is positive. -/
theorem isZero_open_euclidean_homology (W : Opens E) {d n : ℕ}
    (hd : Module.finrank ℝ E = d) (hn : d ≤ n) (hn0 : 0 < n) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (CechCoeff K)).obj (TopCat.of W)) := by
  by_cases h : (W : Set E) = Set.univ
  · have he : W = ⊤ := SetLike.coe_injective h
    subst W
    have : ContractibleSpace (TopCat.of ↥(⊤ : Opens E)) :=
      (Homeomorph.Set.univ E).contractibleSpace
    exact TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace _ _ (by omega)
  · exact isZero_singularHomology_opens_of_ne_univ (E := E) (M := E) (CechCoeff K) hd W h hn

/-- Čech cochains of an open family in Euclidean space are exact
in positive degrees at least the ambient dimension. The differential
is the unsigned restriction-plus-singular-coboundary differential
in characteristic two, by the component formulas of ShatterCechSupported. -/
theorem supportedCech_exact_euclidean {d : ℕ} (hd : Module.finrank ℝ E = d) (q : ℕ)
    (hq : d ≤ q+1) (x : SupportedCechCoordinates (TopCat.of E) K A (q+1))
    (hx : supportedCechD (TopCat.of E) K A (cechUnion A) (le_cechUnion A) (q+1) x =
      fun _ _ _ _ => 0) :
    ∃ y : SupportedCechCoordinates (TopCat.of E) K A q,
      supportedCechD (TopCat.of E) K A (cechUnion A) (le_cechUnion A) q y = x :=
  supportedCech_exact (TopCat.of E) K A _ (le_cechUnion A) (relativeCechOpen_cover A) q
    (isZero_open_euclidean_homology K _ hd hq (by omega)) x hx

end TopComb.AlgebraicHelly
