module

public import Mathlib.Analysis.Convex.Integral
public import TopComb.FiberPolytopes.Basic

/-!
# Lecture 9: fiber polytopes

G. M. Ziegler, *Lectures on Polytopes*, Section 9.1, pp. 294–299.

The polytope `P` is the convex hull of finitely many points `p i`, and `π` is a linear map. The
polytope `Q = π (P)` is assumed to have full dimension, that is, the points `π (p i)` span the
space. The measure `μ` is any Haar measure, for instance the volume.

A subdivision of `Q` is given by cells, which are sets of labels `i`; the corresponding polytope is
the convex hull of the points `π (p i)` with `i` in the cell. In this way a cell carries the
information on the face of `P` above it. `S.IsCoherent p` says that `S` is the subdivision that
arises from a linear functional on the space of `P` as in Definition 9.2.
-/

public section

open MeasureTheory Module TopComb.Subdivisions TopComb.FiberPolytopes
open Set (range)

namespace LecturesOnPolytopes

variable {ι E V : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Definition 9.2** (p. 294). Let `c` be a linear functional on the space of `P`, and consider
the map `x ↦ (π x, c x)`. The cells of the coherent subdivision given by `c` are the sets of the
labels of the points that are mapped to a lower face of the image: a face at which a linear
functional `(y, t) ↦ g y + c₀ t` with `c₀ > 0` is minimal. -/
theorem definition_9_2 [FiniteDimensional ℝ E] (p : ι → V) (π : V →ₗ[ℝ] E) (c : V →ₗ[ℝ] ℝ)
    (C : Finset ι) :
    C ∈ (regularSubdivision (fun i => π (p i)) fun i => c (p i)).cells ↔
      C.Nonempty ∧ ∃ (g : E →ₗ[ℝ] ℝ) (c₀ : ℝ), 0 < c₀ ∧
        ∀ i, i ∈ C ↔ ∀ j, g (π (p i)) + c₀ * c (p i) ≤ g (π (p j)) + c₀ * c (p j) := by
  rw [mem_regularSubdivision_iff]
  refine and_congr_right fun ⟨i₀, hi₀⟩ => ⟨fun ⟨ℓ, hℓ, hC⟩ => ?_, fun ⟨g, c₀, hc₀, hC⟩ => ?_⟩
  · have hlin : ∀ x, ℓ x = ℓ.linear x + ℓ 0 := fun x => by simpa using ℓ.map_vadd 0 x
    refine ⟨-ℓ.linear, 1, one_pos, fun i => ?_⟩
    simp only [LinearMap.neg_apply, one_mul]
    constructor
    · intro hi j
      have h1 := (hC i).1 hi
      have h2 := hℓ j
      rw [hlin] at h1 h2
      linarith
    · intro hi
      refine (hC i).2 (le_antisymm (hℓ i) ?_)
      have h1 := hi i₀
      have h2 := (hC i₀).1 hi₀
      rw [hlin] at h2 ⊢
      linarith
  · set M := g (π (p i₀)) + c₀ * c (p i₀) with hM
    have hmin : ∀ j, M ≤ g (π (p j)) + c₀ * c (p j) := (hC i₀).1 hi₀
    refine ⟨(-c₀⁻¹) • (g.toAffineMap - AffineMap.const ℝ E M), fun j => ?_, fun i => ?_⟩
    · have h1 : c (p j) - (-c₀⁻¹) * (g (π (p j)) - M) =
          c₀⁻¹ * (g (π (p j)) + c₀ * c (p j) - M) := by
        field_simp
        ring
      have h2 := mul_nonneg (inv_pos.2 hc₀).le (sub_nonneg.2 (hmin j))
      change (-c₀⁻¹) * (g (π (p j)) - M) ≤ c (p j)
      linarith
    · have h1 : c (p i) - (-c₀⁻¹) * (g (π (p i)) - M) =
          c₀⁻¹ * (g (π (p i)) + c₀ * c (p i) - M) := by
        field_simp
        ring
      change _ ↔ (-c₀⁻¹) * (g (π (p i)) - M) = c (p i)
      rw [hC i]
      constructor
      · intro hi
        have h2 : g (π (p i)) + c₀ * c (p i) - M = 0 :=
          sub_eq_zero.2 ((hi i₀).antisymm (hmin i))
        rw [h2, mul_zero] at h1
        linarith
      · intro hi j
        rw [hi, sub_self, zero_eq_mul] at h1
        have h2 := h1.resolve_left (inv_pos.2 hc₀).ne'
        linarith [hmin j]

/-- **Coherent subdivisions are induced by faces of `P`** (p. 294). For each cell `C` of a coherent
subdivision the convex hull of the points `p i` with `i ∈ C` is a face of `P`, the set `C` consists
of all labels of points on this face, and the polytope of the cell is the image of the face. -/
theorem definition_9_2_faces [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {p : ι → V}
    {π : V →ₗ[ℝ] E} {S : Subdivision fun i => π (p i)} (hS : S.IsCoherent p) {C : Finset ι}
    (hC : C ∈ S.cells) :
    Convex.IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' (C : Set ι))) ∧
      (∀ i, i ∈ C ↔ p i ∈ convexHull ℝ (p '' (C : Set ι))) ∧
        π '' convexHull ℝ (p '' (C : Set ι)) =
          convexHull ℝ ((fun i => π (p i)) '' (C : Set ι)) := by
  obtain ⟨h1, h2⟩ := isFace_convexHull_of_mem_cells hS hC
  refine ⟨h1, fun i => ⟨fun hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩, h2 i⟩, ?_⟩
  rw [LinearMap.image_convexHull, Set.image_image]

variable [MeasurableSpace E] (μ : Measure E)

/-- **Definition 9.4** (p. 296). The fiber polytope of `P` and `π` is the set of the averages over
`Q = π (P)` of the sections of `π`, the continuous maps `γ : Q → P` with `π (γ x) = x`. -/
theorem definition_9_4 (P : Set V) (π : V →ₗ[ℝ] E) :
    fiberPolytope μ P π = {v | ∃ γ : E → V, ContinuousOn γ (π '' P) ∧
      (∀ x ∈ π '' P, γ x ∈ P) ∧ (∀ x ∈ π '' P, π (γ x) = x) ∧
        (μ.real (π '' P))⁻¹ • ∫ x in π '' P, γ x ∂μ = v} := by
  ext v
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ, hγ.continuousOn, fun _ hx => hγ.mem hx, fun _ hx => hγ.map_eq hx,
      by rwa [setAverage_eq] at h⟩
  · rintro ⟨γ, h1, h2, h3, h⟩
    exact ⟨γ, ⟨h1, fun hx => h2 _ hx, fun hx => h3 _ hx⟩, by rwa [setAverage_eq]⟩

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- **The integral of an affine function over a polytope** (p. 296) is the volume times the value at
the barycenter. -/
theorem page_296_integral [IsFiniteMeasureOnCompacts μ] {R : Set E} (hR : Convex.IsPolytope R)
    (f : E →ᵃ[ℝ] ℝ) :
    ∫ x in R, f x ∂μ = μ.real R * f ((μ.real R)⁻¹ • ∫ x in R, x ∂μ) := by
  have hc : IsCompact R := hR.isCompact
  obtain ⟨L, b, hlin⟩ : ∃ (L : E →L[ℝ] ℝ) (b : ℝ), ∀ x, f x = L x + b :=
    ⟨LinearMap.toContinuousLinearMap f.linear, f 0, fun x => by simpa using f.map_vadd 0 x⟩
  have hid : IntegrableOn (fun x : E => x) R μ := continuousOn_id.integrableOn_compact hc
  have hfin : μ R ≠ ⊤ := hc.measure_lt_top.ne
  have h1 : ∫ x in R, f x ∂μ = L (∫ x in R, x ∂μ) + μ.real R * b := by
    simp_rw [hlin]
    rw [integral_add (L.integrable_comp hid) (integrableOn_const hfin),
      ContinuousLinearMap.integral_comp_comm _ hid, setIntegral_const, smul_eq_mul]
  rw [h1, hlin, map_smul, smul_eq_mul]
  rcases eq_or_ne (μ.real R) 0 with h0 | h0
  · have h2 : μ.restrict R = 0 := Measure.restrict_eq_zero.2 (by
      rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin] at h0)
    rw [h2, h0]
    simp
  · field_simp

variable [μ.IsAddHaarMeasure]

/-- **The integral of an affine function over a simplex** (p. 296): `d + 1` times the integral is
the volume times the sum of the values at the `d + 1` vertices. So the barycenter of a simplex is
the mean of the vertices. -/
theorem page_296_simplex {J : Type*} [Fintype J] (b : AffineBasis J ℝ E) (f : E →ᵃ[ℝ] ℝ) :
    Fintype.card J * ∫ x in convexHull ℝ (range b), f x ∂μ =
      μ.real (convexHull ℝ (range b)) * ∑ j, f (b j) :=
  integral_affineMap_simplex b μ f

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
/-- **The fiber polytope is convex** (p. 296). -/
theorem page_296_convex {P : Set V} (hP : Convex.IsPolytope P) (π : V →ₗ[ℝ] E) :
    Convex ℝ (fiberPolytope μ P π) :=
  convex_fiberPolytope μ hP.isCompact hP.convex

/-- **The fiber polytope lies in a fiber** (p. 296): it is contained in the part of `P` above the
barycenter of `Q`. -/
theorem page_296_fiber {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    fiberPolytope μ (convexHull ℝ (range p)) π ⊆
      π ⁻¹' {⨍ x in π '' convexHull ℝ (range p), x ∂μ} ∩ convexHull ℝ (range p) := by
  have hP : IsCompact (convexHull ℝ (range p)) := isCompact_convexHull_range p
  have hQ : IsCompact (π '' convexHull ℝ (range p)) := hP.image π.continuous_of_finiteDimensional
  intro v hv
  refine ⟨map_eq_average_of_mem_fiberPolytope μ hP hv, ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := hv
  have hpos : μ (π '' convexHull ℝ (range p)) ≠ 0 := by
    intro h0
    have h1 := fiberFactor_pos μ ha
    rw [← image_convexHull_range, fiberFactor, measureReal_def, h0] at h1
    simp at h1
  exact Convex.set_average_mem (convex_convexHull ℝ (range p)) hP.isClosed hpos hQ.measure_lt_top.ne
    ((ae_restrict_iff' hQ.measurableSet).2 (.of_forall fun x hx => hγ.mem hx))
    (hγ.continuousOn.integrableOn_compact hQ)

/-- **Theorem 9.6** (p. 298), the theorem of Billera and Sturmfels. The fiber polytope is a polytope
of the dimension `dim P - dim Q`. -/
theorem theorem_9_6 {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    Convex.IsPolytope (fiberPolytope μ (convexHull ℝ (range p)) π) ∧
      Convex.affineDim (fiberPolytope μ (convexHull ℝ (range p)) π) =
        Convex.affineDim (convexHull ℝ (range p)) - finrank ℝ E :=
  ⟨isPolytope_fiberPolytope μ ha, by have := affineDim_fiberPolytope μ ha; omega⟩

/-- **Theorem 9.6, faces** (pp. 298–299). The nonempty faces of the fiber polytope correspond to the
coherent subdivisions of `Q`, and this correspondence preserves the order: the inclusion of faces is
the refinement of subdivisions. The subdivision given by a functional `c` belongs to the face at
which `c` is minimal. -/
theorem theorem_9_6_faces {p : ι → V} {π : V →ₗ[ℝ] E}
    (ha : affineSpan ℝ (range fun i => π (p i)) = ⊤) :
    ∃ e : {S : Subdivision fun i => π (p i) // S.IsCoherent p} ≃o
        {F : Set V // F ∈ PaperLib.polytopeFaces (fiberPolytope μ (convexHull ℝ (range p)) π)},
      ∀ (c : V →ₗ[ℝ] ℝ) (S : {S : Subdivision fun i => π (p i) // S.IsCoherent p}),
        S.1 = regularSubdivision (fun i => π (p i)) (fun i => c (p i)) →
          (e S : Set V) = {v ∈ fiberPolytope μ (convexHull ℝ (range p)) π |
            ∀ w ∈ fiberPolytope μ (convexHull ℝ (range p)) π, c v ≤ c w} := by
  refine ⟨fiberFaceOrderIso μ ha, fun c S hS => ?_⟩
  have hpos := fiberFactor_pos μ ha
  set r := fiberFactor μ (convexHull ℝ (range fun i => π (p i))) with hr
  have h1 : (fiberFaceOrderIso μ ha S : Set V) =
      secondaryImageFace μ (fun i => π (p i)) (fun i => r • p i) S.1 := rfl
  have h2 : S.1 = regularSubdivision (fun i => π (p i)) (fun i => (r⁻¹ • c) (r • p i)) := by
    rw [hS]
    refine congrArg _ (funext fun i => ?_)
    rw [LinearMap.smul_apply, map_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [h1, h2, secondaryImageFace_regularSubdivision μ _ ha, ← fiberPolytope_eq_secondaryImage μ ha]
  ext v
  refine and_congr_right fun _ => forall₂_congr fun w _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_iff_right₀ (inv_pos.2 hpos)

end LecturesOnPolytopes
