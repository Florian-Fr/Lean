module

public import MetricReconstruction.OpenGeneralHomotopyEquivalence
public import MetricReconstruction.OpenRipsWeakEquivalence
public import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

/-!
# Vietoris complexes of uniformly bounded open covers

Gillespie (arXiv:2303.01019), Theorem 1 and Corollaries 2 and 3.
Adams, Karassev and Virk (arXiv:2512.23108), Theorem 3.1 and Corollary 3.2.

We specify the Vietoris complex by its nonempty faces. Since every vertex is a face,
the family covers the metric space. No restriction on its index type or on the dimension
or completeness of the metric space is necessary; the results of Adams, Karassev and Virk
are stated for finite-dimensional Polish spaces, and only that case is credited to them.
The comparison sends a point of the
weak realization to the probability law with the same barycentric weights.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex Metric Set TopComb CategoryTheory AlgebraicTopology
open scoped ContinuousMap

namespace MetricReconstruction

universe u v

variable {X : Type u} [MetricSpace X]

section Cover

variable {ι : Type*} (U : ι → Set X) (K : AbstractSimplicialComplex X)
  (hface : ∀ σ : Finset X, σ ∈ K ↔ σ.Nonempty ∧ ∃ i, (σ : Set X) ⊆ U i)
  (hopen : ∀ i, IsOpen (U i)) {D : ℝ} (hD : 0 ≤ D)
  (hdiam : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y ≤ D)

include hface hopen hD hdiam

/-- **Theorem 3.1 of arXiv:2512.23108**. The natural bijection for the Vietoris complex of
a uniformly bounded open cover is the forward map of a homotopy equivalence. -/
theorem open_cover_toThickening :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  apply toThickening_homotopyEquiv_of_open_face_enlargements K hD
  · intro σ hσ x hx y hy
    obtain ⟨i, hi⟩ := ((hface σ).mp hσ).2
    exact hdiam i x (hi hx) y (hi hy)
  · intro σ hσ
    obtain ⟨i, hi⟩ := ((hface σ).mp hσ).2
    exact ⟨U i, hopen i, hi, fun τ hτ hsub ↦ (hface τ).mpr ⟨hτ, i, hsub⟩⟩

/-- **Theorem 1 of arXiv:2303.01019**. The weight-preserving bijection is a weak homotopy
equivalence. -/
theorem open_cover_toThickening_weak :
    Function.Bijective (ComplexThickening.toThickening K) ∧
      (ComplexThickening.toThickening K).IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := open_cover_toThickening U K hface hopen hD hdiam
  exact ⟨ComplexThickening.ofRealization_bijective K, he ▸ e.isWeakHomotopyEquivalence⟩

/-- **Corollary 2 of arXiv:2303.01019**. In each degree the canonical map induces an
isomorphism on singular homology with coefficients in M. Pullback on cohomology of
the cochains from chains with coefficients in R to M is also an isomorphism. -/
theorem vietoris_homology_cohomology_iso {A : Type v} [Ring A] (R M : ModuleCat.{u} A)
    (k : Type*) [Ring k] [Linear k (ModuleCat.{u} A)] (n : ℕ) :
    let f := TopCat.ofHom (ComplexThickening.toThickening K)
    IsIso (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map f) ∧
      IsIso (TopCat.singularCohomologyMap (R := R) (k := k) (M := M) f n) := by
  obtain ⟨e, he⟩ := open_cover_toThickening U K hface hopen hD hdiam
  rw [← he]
  exact ⟨e.isWeakHomotopyEquivalence.isIso_singularHomologyMap M n,
    e.isIso_singularCohomologyMap R k M n⟩

end Cover

section Ambient

variable {Z : Type*} [MetricSpace Z] (i : X → Z) {r : ℝ} (hr : 0 < r)

/-- The open Čech complex with vertices in X and possible ball centers in all of Z. -/
def ambientCechLtComplex : AbstractSimplicialComplex X where
  faces := {σ | σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist (i x) z < r}
  isRelLowerSet_faces := fun _ ⟨hσ, z, hz⟩ ↦
    ⟨hσ, fun _ hsub hτ ↦ ⟨hτ, z, fun x hx ↦ hz x (hsub hx)⟩⟩
  singleton_mem x := ⟨Finset.singleton_nonempty x, i x, by simpa using hr⟩

omit [MetricSpace X] in
/-- The common center may lie outside the image of X. -/
theorem mem_ambientCechLtComplex (σ : Finset X) :
    σ ∈ ambientCechLtComplex i hr ↔
      σ.Nonempty ∧ ∃ z : Z, ∀ x ∈ σ, dist (i x) z < r := Iff.rfl

/-- Taking X itself as ambient space recovers the intrinsic open Čech complex. -/
theorem ambientCechLtComplex_id :
    ambientCechLtComplex (id : X → X) hr = cechLtComplex X hr := by
  apply AbstractSimplicialComplex.ext
  ext σ
  change σ ∈ ambientCechLtComplex (id : X → X) hr ↔ σ ∈ cechLt X r
  rw [mem_ambientCechLtComplex, mem_cechLt]
  simp only [id_eq, mem_ball', dist_comm]

/-- **Corollary 3.2 of arXiv:2512.23108**, Čech part. For an isometric embedding the open
Čech complex and metric thickening with ambient centers are homotopy equivalent via the
canonical barycentric map. The Rips part is `toThickening_openRips_homotopyEquiv`. -/
theorem ambient_cech_toThickening (hi : Isometry i) :
    let K := ambientCechLtComplex i hr
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  refine open_cover_toThickening (fun z : Z ↦ i ⁻¹' ball z r) _
    (fun σ ↦ ?_) (fun _ ↦ isOpen_ball.preimage hi.continuous) (show 0 ≤ 2 * r by positivity) ?_
  · rw [mem_ambientCechLtComplex]
    simp only [Set.subset_def, Finset.mem_coe, mem_preimage, mem_ball]
  · intro z x hx y hy
    rw [← hi.dist_eq, two_mul]
    exact (dist_triangle_right (i x) (i y) z).trans
      (add_le_add (mem_ball.mp hx).le (mem_ball.mp hy).le)

end Ambient

section Persistence

variable (X) (A : Type v) [Ring A] (M : ModuleCat.{u} A) (n : ℕ)

/-- **Corollary 3 of arXiv:2303.01019**, Rips. The positive-scale natural isomorphism
on persistent singular homology is induced, component by component, by the natural bijection. -/
theorem openRipsRealizationPersistentHomologyIso_hom_app (r : {r : ℝ // 0 < r}) :
    (openRipsRealizationPersistentHomologyIso X A M n).hom.app r =
      ((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map
        (TopCat.ofHom (ComplexThickening.toThickening (vietorisRipsLtComplex X r.2))) := rfl

/-- **Corollary 3 of arXiv:2303.01019**, Čech. The positive-scale comparison uses the
same weight-preserving map at every scale. -/
theorem openCechRealizationPersistentHomologyIso_hom_app (r : {r : ℝ // 0 < r}) :
    (openCechRealizationPersistentHomologyIso X A M n).hom.app r =
      ((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map
        (TopCat.ofHom (ComplexThickening.toThickening (cechLtComplex X r.2))) := rfl

end Persistence

end MetricReconstruction
