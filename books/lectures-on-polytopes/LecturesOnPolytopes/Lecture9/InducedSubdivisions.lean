module

public import TopComb.FiberPolytopes.CoherentSections
public import TopComb.FiberPolytopes.InducedFamilies
public import TopComb.FiberPolytopes.PentagonProjection

/-!
# Lecture 9: induced subdivisions

G. M. Ziegler, *Lectures on Polytopes*, Section 9.1, pp. 292–299, and Exercise 9.3.

The polytope `P` is the convex hull of the points `p i`, and `π` is a linear map with `Q = π (P)`.
An induced subdivision is a family of faces of `P` (`IsInducedFamily`). By `definition_9_1_poset`
these families correspond to the subdivisions of the configuration of the points `π (p i)` whose
cells are the label sets of faces of `P` (`Subdivision.IsInduced`), and the order of the book is the
refinement. The later statements use the second form. The empty face is not a member of a family.
-/

public section

open MeasureTheory Module Set Convex TopComb.Subdivisions TopComb.FiberPolytopes

namespace LecturesOnPolytopes

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Definition 9.1** (p. 292). A family `𝓕` of faces of `P` is an induced subdivision of
`Q = π (P)` if the images of its members are the cells of a polyhedral complex with the union `Q`,
and if `F = F' ∩ π⁻¹(π (F))` for all members with `π (F) ⊆ π (F')`. -/
theorem definition_9_1 (P : Set V) (π : V →ₗ[ℝ] E) (𝓕 : Set (Set V)) :
    IsInducedFamily P π 𝓕 ↔
      (∀ F ∈ 𝓕, IsFace P F) ∧
        (∃ Γ : TopComb.GeometricPolyhedralComplex E,
          Γ.cells = {G | ∃ F ∈ 𝓕, π '' F = G} ∧ ⋃₀ Γ.cells = π '' P) ∧
          ∀ F ∈ 𝓕, ∀ F' ∈ 𝓕, π '' F ⊆ π '' F' → F = F' ∩ π ⁻¹' (π '' F) :=
  ⟨fun h => ⟨h.isFace, h.exists_complex, h.eq_inter⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- **Definition 9.1, the poset of the induced subdivisions** (p. 292). The induced subdivisions
correspond to the subdivisions of the points `π (p i)` whose cells are label sets of faces of `P`.
The order, inclusion of the unions of the families, is the refinement of the subdivisions. -/
theorem definition_9_1_poset (p : ι → V) (π : V →ₗ[ℝ] E) :
    ∃ e : {S : Subdivision fun i => π (p i) // S.IsInduced p} ≃
        {𝓕 : Set (Set V) // IsInducedFamily (convexHull ℝ (range p)) π 𝓕},
      (∀ S, (e S).1 = {F | ∃ C ∈ S.1.cells, convexHull ℝ (p '' (C : Set ι)) = F}) ∧
        ∀ S T, S ≤ T ↔ ⋃₀ (e S).1 ⊆ ⋃₀ (e T).1 :=
  ⟨inducedFamilyEquiv p π, fun _ => rfl, fun _ T => le_iff_sUnion_faceFamily_subset T.2⟩

/-- **The example of p. 293.** For the pentagon `P` with the vertices `(0, 0)`, `(1, 1)`, `(2, 1)`,
`(2, -1)`, `(1, -1)` and the projection to the first coordinate there are exactly three induced
subdivisions: the vertex over `0` together with `P` and the edge over `2`, and the two paths of
edges. -/
theorem page_293_pentagon {𝓕 : Set (Set (Fin 2 → ℝ))} :
    IsInducedFamily (convexHull ℝ (range pentagonPoints)) (firstCoordinate 1) 𝓕 ↔
      𝓕 = {{pentagonPoints 0}, convexHull ℝ (range pentagonPoints),
          segment ℝ (pentagonPoints 2) (pentagonPoints 3)} ∨
        𝓕 = {{pentagonPoints 0}, segment ℝ (pentagonPoints 0) (pentagonPoints 1),
          {pentagonPoints 1}, segment ℝ (pentagonPoints 1) (pentagonPoints 2),
            {pentagonPoints 2}} ∨
          𝓕 = {{pentagonPoints 0}, segment ℝ (pentagonPoints 0) (pentagonPoints 4),
            {pentagonPoints 4}, segment ℝ (pentagonPoints 4) (pentagonPoints 3),
              {pentagonPoints 3}} :=
  isInducedFamily_pentagon_iff

/-- **The poset of the example** (p. 293): the two paths are below the trivial subdivision `⊤` and
are not comparable. -/
theorem page_293_pentagon_order :
    (∀ S : Subdivision fun i => firstCoordinate 1 (pentagonPoints i),
      S.IsInduced pentagonPoints ↔ S = ⊤ ∨ S = pentagonUpper ∨ S = pentagonLower) ∧
      pentagonUpper < ⊤ ∧ pentagonLower < ⊤ ∧ ¬pentagonUpper ≤ pentagonLower ∧
        ¬pentagonLower ≤ pentagonUpper :=
  ⟨fun _ => isInduced_pentagon_iff, pentagon_order⟩

/-- **The maximal members** (p. 293): an induced subdivision is determined by its inclusion-maximal
members. -/
theorem page_293_determined {p : ι → V} {π : V →ₗ[ℝ] E} {𝓕 𝓖 : Set (Set V)}
    (h𝓕 : IsInducedFamily (convexHull ℝ (range p)) π 𝓕)
    (h𝓖 : IsInducedFamily (convexHull ℝ (range p)) π 𝓖)
    (h : ∀ F, Maximal (· ∈ 𝓕) F ↔ Maximal (· ∈ 𝓖) F) : 𝓕 = 𝓖 :=
  h𝓕.eq_of_maximal h𝓖 h

/-- **Tight subdivisions** (p. 293). An induced subdivision is tight if `dim F = dim π (F)` for all
its members. It is equivalent that the inclusion-maximal members have the dimension of `Q`. -/
theorem page_293_tight {p : ι → V} {π : V →ₗ[ℝ] E} {S : Subdivision fun i => π (p i)}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) (hS : S.IsInduced p) :
    (S.IsTight p ↔ ∀ F ∈ faceFamily S p, affineDim F = affineDim (π '' F)) ∧
      (S.IsTight p ↔ ∀ F, Maximal (· ∈ faceFamily S p) F → affineDim F = finrank ℝ E) := by
  refine ⟨isTight_iff_faceFamily, (Subdivision.isTight_iff_maximal ha).trans ?_⟩
  constructor
  · intro h F hF
    obtain ⟨C, hC, rfl⟩ := (maximal_faceFamily_iff hS).1 hF
    exact h C hC
  · exact fun h C hC => h _ ((maximal_faceFamily_iff hS).2 ⟨C, hC, rfl⟩)

/-- **The minimal elements** (p. 294, Exercise 9.3): the minimal elements of the poset of the
induced subdivisions are the tight induced subdivisions. -/
theorem page_294_minimal {p : ι → V} {π : V →ₗ[ℝ] E} {S : Subdivision fun i => π (p i)} :
    Minimal (fun T : Subdivision fun i => π (p i) => T.IsInduced p) S ↔
      S.IsInduced p ∧ S.IsTight p :=
  Subdivision.minimal_isInduced_iff

/-- **Exercise 9.3** (p. 322). For an induced subdivision `S` and a linear functional `c` the lower
faces with respect to `c` over the cells of `S` give an induced subdivision `S.refineBy c ≤ S`. For
all `c` in a dense set it is tight. -/
theorem exercise_9_3 {p : ι → V} {π : V →ₗ[ℝ] E} {S : Subdivision fun i => π (p i)}
    (hS : S.IsInduced p) :
    (∀ c : V →ₗ[ℝ] ℝ, (S.refineBy fun i => c (p i)).IsInduced p ∧
      S.refineBy (fun i => c (p i)) ≤ S) ∧
      Dense {c : StrongDual ℝ V | (S.refineBy fun i => c (p i)).IsTight p} := by
  refine ⟨fun c => ⟨hS.refineBy c, S.refineBy_le _⟩, ?_⟩
  refine (Subdivision.dense_isTight_refineBy p π).mono fun c hc => ?_
  exact hc S

omit [FiniteDimensional ℝ V] in
/-- **Definition 9.2, the printed form** (p. 294). Let `Q^c` be the image of `P` under the map
`x ↦ (π x, c x)`. The coherent subdivision of `c` consists of the preimages in `P` of the lower
faces of `Q^c`. -/
theorem definition_9_2_lower_faces (p : ι → V) (π : V →ₗ[ℝ] E) (c : V →ₗ[ℝ] ℝ) :
    faceFamily (regularSubdivision (fun i => π (p i)) fun i => c (p i)) p =
      (fun G => convexHull ℝ (range p) ∩ (fun x => (π x, c x)) ⁻¹' G) ''
        {G | TopComb.Polytopes.IsLowerFace
          ((fun x => (π x, c x)) '' convexHull ℝ (range p)) G} :=
  faceFamily_regularSubdivision p π c

/-- **Coherent subdivisions are induced** (p. 294): the family of the preimages of the lower faces
of `Q^c` is an induced subdivision. -/
theorem definition_9_2_induced (p : ι → V) (π : V →ₗ[ℝ] E) (c : V →ₗ[ℝ] ℝ) :
    IsInducedFamily (convexHull ℝ (range p)) π
      ((fun G => convexHull ℝ (range p) ∩ (fun x => (π x, c x)) ⁻¹' G) ''
        {G | TopComb.Polytopes.IsLowerFace
          ((fun x => (π x, c x)) '' convexHull ℝ (range p)) G}) := by
  rw [← definition_9_2_lower_faces]
  exact isInducedFamily_faceFamily (Subdivision.IsCoherent.isInduced ⟨c, rfl⟩)

/-- **Lemma 9.5** (p. 298). The minimal elements of the poset of the coherent subdivisions are the
tight coherent subdivisions. -/
theorem lemma_9_5 {p : ι → V} {π : V →ₗ[ℝ] E} {S : Subdivision fun i => π (p i)} :
    Minimal (fun T : Subdivision fun i => π (p i) => T.IsCoherent p) S ↔
      S.IsCoherent p ∧ S.IsTight p :=
  Subdivision.minimal_isCoherent_iff

/-- **The vertices of the fiber polytope** (p. 298) correspond to the tight coherent subdivisions.
They are the averages of the coherent sections, the sections such that some linear functional has
its unique minimum on every fiber at the point of the section. -/
theorem page_298_vertices [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : ι → V} {π : V →ₗ[ℝ] E} (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    Nonempty ({S : Subdivision fun i => π (p i) // S.IsCoherent p ∧ S.IsTight p} ≃
        (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ) ∧
      (fiberPolytope μ (convexHull ℝ (range p)) π).extremePoints ℝ =
        (fun γ : E → V => ⨍ x in π '' convexHull ℝ (range p), γ x ∂μ) ''
          {γ | IsCoherentSection (convexHull ℝ (range p)) π γ} :=
  ⟨⟨tightCoherentEquiv μ ha⟩, extremePoints_fiberPolytope μ ha⟩

end LecturesOnPolytopes
