module

public import TopComb.Homotopy.BorsukExtension
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

/-!
# Borsuk's homotopy extension theorem for Euclidean neighborhood retracts

`TopComb.IsEuclideanNeighborhoodRetract` asks for an embedding `e : P → ℝ^N`, an open `U ⊇ e(P)`
and a map `r : U → P` with `r ∘ e = id`. This file proves:

* basic properties: Euclidean neighborhood retracts are nonempty, the property is invariant under
  homeomorphisms, and for compact `P` the open set may be taken to be a metric thickening of `e(P)`
  (`TopComb.IsEuclideanNeighborhoodRetract.exists_thickening`); any finite-dimensional real normed
  space may replace `ℝ^N` (`TopComb.IsEuclideanNeighborhoodRetract.of_isEmbedding`);
* nonempty spaces homeomorphic to compact polyhedra are Euclidean neighborhood retracts
  (`TopComb.IsEuclideanNeighborhoodRetract.of_homeomorph_realization`);
* Borsuk's homotopy extension theorem for maps into a Euclidean neighborhood retract `Y` on a
  closed subset of a paracompact Hausdorff space `X`: a homotopy on `A` whose end extends to `X`
  extends to a homotopy on `X`
  (`TopComb.HomotopyExtension.exists_homotopy_extension_of_isEuclideanNeighborhoodRetract`), so a
  map homotopic to one that extends also extends
  (`TopComb.HomotopyExtension.exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract`).

The proof, for binormal spaces `X`, is in `TopComb.Homotopy.BorsukExtension`.

This is the step "a map homotopic to one that extends also extends" in the proof of Bredon,
*Introduction to Compact Transformation Groups*, Lemma II.9.1 (p. 104; the step is on p. 105),
where it is quoted from Borsuk's theorem for maps into absolute neighborhood retracts on binormal
spaces (E. H. Spanier, *Algebraic Topology*, p. 57).
-/

noncomputable section

open Set Topology unitInterval AbstractSimplicialComplex Metric

namespace TopComb

namespace IsEuclideanNeighborhoodRetract

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-- **Euclidean neighborhood retracts are nonempty.** -/
theorem nonempty (hP : IsEuclideanNeighborhoodRetract P) : Nonempty P := by
  obtain ⟨N, e, U, r, -⟩ := hP
  exact ⟨r 0⟩

/-- **Invariance under homeomorphisms.** A space homeomorphic to a Euclidean neighborhood retract
is a Euclidean neighborhood retract. -/
theorem of_homeomorph (hP : IsEuclideanNeighborhoodRetract P) (h : P ≃ₜ Q) :
    IsEuclideanNeighborhoodRetract Q := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  refine ⟨N, e ∘ h.symm, U, h ∘ r, he.comp h.symm.isEmbedding, hU, ?_,
    h.continuous.comp_continuousOn hr, fun q => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact heU (mem_range_self _)
  · change h (r (e (h.symm q))) = q
    rw [hre, Homeomorph.apply_symm_apply]

/-- **Invariance under homeomorphisms**, as an equivalence. -/
theorem homeomorph_iff (h : P ≃ₜ Q) :
    IsEuclideanNeighborhoodRetract P ↔ IsEuclideanNeighborhoodRetract Q :=
  ⟨fun hP => hP.of_homeomorph h, fun hQ => hQ.of_homeomorph h.symm⟩

/-- **Thickenings of compact Euclidean neighborhood retracts.** If `P` is compact and a Euclidean
neighborhood retract, there are an embedding `e : P → ℝ^N`, a number `ε > 0` and a map
`r : ℝ^N → P`, continuous on the `ε`-thickening of `e(P)`, with `r ∘ e = id`. -/
theorem exists_thickening [CompactSpace P] (hP : IsEuclideanNeighborhoodRetract P) :
    ∃ (N : ℕ) (e : P → EuclideanSpace ℝ (Fin N)) (r : EuclideanSpace ℝ (Fin N) → P) (ε : ℝ),
      IsEmbedding e ∧ 0 < ε ∧ ContinuousOn r (thickening ε (range e)) ∧ ∀ p, r (e p) = p := by
  obtain ⟨N, e, U, r, he, hU, heU, hr, hre⟩ := hP
  obtain ⟨ε, hε, hεU⟩ := (isCompact_range he.continuous).exists_thickening_subset_open hU heU
  exact ⟨N, e, r, ε, he, hε, hr.mono hεU, hre⟩

/-- **Spaces homeomorphic to compact polyhedra are Euclidean neighborhood retracts.** A nonempty
space homeomorphic to the realization of a simplicial complex on a finite vertex type is a
Euclidean neighborhood retract. -/
theorem of_homeomorph_realization {V : Type*} [Finite V] (L : AbstractSimplicialComplex V)
    (e : L.Realization ≃ₜ P) [Nonempty P] : IsEuclideanNeighborhoodRetract P := by
  have : Nonempty V := by
    obtain ⟨p⟩ := ‹Nonempty P›
    obtain ⟨v, -⟩ := L.isRelLowerSet_faces.prop_of_mem (support_mem L (e.symm p))
    exact ⟨v⟩
  exact (realization L).of_homeomorph e

end IsEuclideanNeighborhoodRetract

namespace HomotopyExtension

variable {X : Type*} [TopologicalSpace X] {A : Set X} {Y : Type*} [TopologicalSpace Y]

/-- **Borsuk's homotopy extension theorem for Euclidean neighborhood retracts.** Let `Y` be a
Euclidean neighborhood retract, `X` paracompact Hausdorff and `A ⊆ X` closed. A homotopy `H`
between maps `φ₀ φ₁ : A → Y` such that `φ₁` extends to `F₁ : X → Y` extends to a homotopy
between a map `F₀ : X → Y` and `F₁`. -/
theorem exists_homotopy_extension_of_isEuclideanNeighborhoodRetract [ParacompactSpace X]
    [T2Space X] (hY : IsEuclideanNeighborhoodRetract Y) (hA : IsClosed A) {φ₀ φ₁ : C(A, Y)}
    (H : φ₀.Homotopy φ₁) (F₁ : C(X, Y)) (hF₁ : ∀ a : A, F₁ a = φ₁ a) :
    ∃ (F₀ : C(X, Y)) (G : F₀.Homotopy F₁), ∀ (t : I) (a : A), G (t, (a : X)) = H (t, a) :=
  exists_homotopy_extension_of_isEuclideanNeighborhoodRetract_of_normalSpace hY hA H F₁ hF₁

/-- **A map homotopic to one that extends also extends** (Borsuk), for maps into a Euclidean
neighborhood retract `Y` on a closed subset `A` of a paracompact Hausdorff space `X`. This is the
step quoted in the proof of Bredon, *Introduction to Compact Transformation Groups*, Lemma II.9.1
(p. 104). -/
theorem exists_extension_of_homotopic_of_isEuclideanNeighborhoodRetract [ParacompactSpace X]
    [T2Space X] (hY : IsEuclideanNeighborhoodRetract Y) (hA : IsClosed A) {φ₀ φ₁ : C(A, Y)}
    (hφ : φ₀.Homotopic φ₁) (h₁ : ∃ F₁ : C(X, Y), ∀ a : A, F₁ a = φ₁ a) :
    ∃ F₀ : C(X, Y), ∀ a : A, F₀ a = φ₀ a := by
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₀, G, hG⟩ :=
    exists_homotopy_extension_of_isEuclideanNeighborhoodRetract hY hA hφ.some F₁ hF₁
  refine ⟨F₀, fun a => ?_⟩
  rw [← G.apply_zero, hG, ContinuousMap.Homotopy.apply_zero]

end HomotopyExtension

end TopComb
