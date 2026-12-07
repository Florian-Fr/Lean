module

public import TopologicalFLM.PostnikovFactor
public import TopologicalFLM.Detection
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section
noncomputable section
open Finset
namespace TopologicalFLM.Postnikov

open Sampling ContinuousMap Topology CategoryTheory Limits MonoidalCategory TauCeti
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
variable {R : Type} [CommRing R]
abbrev H (X : Type) [TopologicalSpace X] (M : ModuleCat.{0} R) (n : ℕ) := (TopCat.of X).singularCohomology (ModuleCat.of R R) R M n
def pull (f : C(X,Y)) (M : ModuleCat.{0} R) (n : ℕ) : H Y M n ⟶ H X M n := TopCat.singularCohomologyMap (TopCat.ofHom f) n
theorem pull_comp (f : C(X,Y)) (g : C(Y,B)) (M : ModuleCat.{0} R) (n) (x : H B M n) :
    pull (g.comp f) M n x = pull f M n (pull g M n x) :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (TopCat.ofHom f) (TopCat.ofHom g) n) x
theorem pull_homotopic {f g : C(X,Y)} (h : f.Homotopic g) (M : ModuleCat.{0} R) (n) :
    pull f M n = pull g M n := by
  obtain ⟨F⟩ := h
  exact TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f) (g := TopCat.ofHom g) F _ _ _ n

variable {V : Type} [Fintype V] (K : AbstractSimplicialComplex V) {r d : ℕ}
def Surj (r : ℕ) (f : C(X,Y)) := ∀ (R : Type) (_ : CommRing R) (M : ModuleCat.{0} R) (n : ℕ),
  n ≤ r → Function.Surjective (pull f M n)

theorem universal_surj (f : C(K.Realization,Y)) (h : Universal.{0} r f) : Surj r f := by
  have := cw K
  let e := sectionMap r K.Realization
  obtain ⟨g,hg⟩ := h _ _ (section_truncated r K.Realization) e
  intro R _ M n hn x
  have : IsIso (pull e M n) := (section_connected r K.Realization).isIso_singularCohomologyMap R R M (by omega)
  obtain ⟨y,hy⟩ := (ModuleCat.epi_iff_surjective (pull e M n)).mp inferInstance x
  exact ⟨pull g M n y,by rw [←pull_comp,pull_homotopic hg,hy]⟩

theorem cohomology_surj (hn : 2 ≤ Fintype.card V) :
    ∃ (Z : FiniteModel.{0} (dimension r (Fintype.card V))) (j : C(K.Realization,Z.set)),
      (ConnectedSpace K.Realization → ConnectedSpace Z.set) ∧ Universal.{0} r j ∧ Surj r j := by
  obtain ⟨Z,j,hc,hj⟩ := universal_factor K r hn
  exact ⟨Z,j,hc,hj,universal_surj K j hj⟩

theorem vanishes {m} (Z : FiniteModel.{0} m) (M : ModuleCat.{0} ℤ) (hm : m < d) :
    Subsingleton (H Z.set M d) :=
  ModuleCat.subsingleton_of_isZero (isZero_singularCohomology_of_isEmpty_cell_gt Z.set _ M Z.dim hm)

theorem detection_class (hn : 2 ≤ Fintype.card V) (ht : Truncated.IsType Y r) (f : C(K.Realization,Y))
    (M : ModuleCat.{0} ℤ) (x : H Y M d) (h : pull f M d x ≠ 0) : Estimates r d (Fintype.card V) := by
  apply detection K hn ht f
  intro m hm Z a b hb
  have := vanishes Z M hm
  apply h
  rw [←pull_homotopic hb,pull_comp,Subsingleton.elim (pull b M d x) 0,map_zero]

/-- The operation need only be defined on CW spaces and natural on their maps. -/
theorem natural_operation (hn : 2 ≤ Fintype.card V) {I : Type} (M : I → ModuleCat.{0} ℤ) (A : ModuleCat.{0} ℤ)
    (q : I → ℕ) (hq : ∀ i,q i ≤ r)
    (θ : ∀ (X : Type) [TopologicalSpace X] [CWType X], (∀ i, H X (M i) (q i)) → H X A d)
    (hθ : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [CWType X] [CWType Y] (f : C(X,Y)) (v : ∀ i,H Y (M i) (q i)),
      pull f A d (θ Y v) = θ X (fun i => pull f (M i) (q i) (v i)))
    (v : ∀ i,H K.Realization (M i) (q i)) (hv : @θ K.Realization _ (cw K) v ≠ 0) : Estimates r d (Fintype.card V) := by
  have := cw K
  obtain ⟨Z,j,_,_,h⟩ := cohomology_surj K (r := r) hn
  choose w hw using fun i => h ℤ _ (M i) (q i) (hq i) (v i)
  apply estimates hn
  by_contra! hh
  have := vanishes Z A hh
  have h' := hθ _ _ j w
  rw [funext hw,Subsingleton.elim (θ Z.set w) 0,map_zero] at h'
  exact hv h'.symm
end TopologicalFLM.Postnikov
