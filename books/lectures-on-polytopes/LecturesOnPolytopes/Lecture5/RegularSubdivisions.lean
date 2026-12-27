module

public import TopComb.Polytopes.RegularComplexes
public import TopComb.Subdivisions.ConvexPolygon

/-!
# Lecture 5: regular subdivisions

G. M. Ziegler, *Lectures on Polytopes*, Section 5.1, pp. 129–130, and Exercise 5.4, p. 146.

The space `ℝ^(d + 1)` is written as `E × ℝ`; the projection that deletes the last coordinate is
`Prod.fst`, and `e_(d + 1)` is `(0, 1)`. Lower faces are nonempty by definition. If the dimension of
`P` is less than `d + 1`, then `P` can be a lower face of itself.
-/

public section

open Set Convex TopComb TopComb.Polytopes TopComb.Subdivisions

namespace LecturesOnPolytopes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Regular subdivisions** (Definition 5.3, p. 129). A complex `Γ` is a regular subdivision of `Q`
if and only if there is a polytope `P` in `E × ℝ` with the projection `Q` such that the cells of `Γ`
are the projections of the nonempty faces `F` of `P` with `x - t e_(d + 1) ∉ P` for all `x ∈ F` and
all `t > 0`. -/
theorem definition_5_3_regular (Γ : GeometricPolyhedralComplex E) (Q : Set E) :
    (Γ.IsRegular ∧ ⋃₀ Γ.cells = Q) ↔
      ∃ P : Set (E × ℝ), IsPolytope P ∧ Prod.fst '' P = Q ∧
        Γ.cells = {R | ∃ F, (IsFace P F ∧ F.Nonempty ∧
          ∀ x ∈ F, ∀ t : ℝ, 0 < t → x - t • ((0 : E), (1 : ℝ)) ∉ P) ∧ Prod.fst '' F = R} := by
  have key : ∀ (x : E × ℝ) (t : ℝ), x - t • ((0 : E), (1 : ℝ)) = (x.1, x.2 - t) := fun x t => by
    ext <;> simp
  simp only [key]
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, rfl⟩
    exact ⟨P, hP, (sUnion_cells_lowerComplex hP).symm, rfl⟩
  · rintro ⟨P, hP, rfl, h⟩
    have h1 : lowerComplex hP = Γ := GeometricPolyhedralComplex.cells_injective h.symm
    exact ⟨⟨P, hP, h1⟩, by rw [← h1, sUnion_cells_lowerComplex]⟩

/-- **The projections of the lower faces form a subdivision** (Definition 5.3, p. 130): for every
polytope `P` in `E × ℝ` they are the cells of a finite complex with the underlying set `π(P)`, and
the poset of the lower faces is isomorphic to the poset of the cells. -/
theorem definition_5_3_subdivision {P : Set (E × ℝ)} (hP : IsPolytope P) :
    (lowerComplex hP).cells = {R | ∃ F, IsLowerFace P F ∧ Prod.fst '' F = R} ∧
      (lowerComplex hP).cells.Finite ∧ ⋃₀ (lowerComplex hP).cells = Prod.fst '' P ∧
      ∃ e : {F : Set (E × ℝ) // IsLowerFace P F} ≃o (lowerComplex hP).cells,
        ∀ F, (e F).1 = Prod.fst '' F.1 :=
  ⟨rfl, finite_cells_lowerComplex hP, sUnion_cells_lowerComplex hP, lowerFaceOrderIso hP,
    fun _ => rfl⟩

/-- **The two descriptions of the lower faces** (Definition 5.3(ii), p. 130). A nonempty set `F` is
a lower face of `P` if and only if `F = {x ∈ P | c x = c₀}` for an inequality `c x ≤ c₀` that is
valid for `P` and has a negative last coefficient. -/
theorem definition_5_3_lower_faces {P F : Set (E × ℝ)} (hP : IsPolytope P) (hF : F.Nonempty) :
    (IsFace P F ∧ ∀ x ∈ F, ∀ t : ℝ, 0 < t → x - t • ((0 : E), (1 : ℝ)) ∉ P) ↔
      ∃ (c : StrongDual ℝ (E × ℝ)) (c₀ : ℝ),
        F = {x ∈ P | c x = c₀} ∧ (∀ x ∈ P, c x ≤ c₀) ∧ c (0, 1) < 0 := by
  have key : ∀ (x : E × ℝ) (t : ℝ), x - t • ((0 : E), (1 : ℝ)) = (x.1, x.2 - t) := fun x t => by
    ext <;> simp
  simp only [key]
  have h := isLowerFace_iff_functional (F := F) hP
  constructor
  · intro h1
    obtain ⟨-, l, c, h2, h3, h4⟩ := h.1 ⟨h1.1, hF, h1.2⟩
    exact ⟨l, c, h4, h3, h2⟩
  · rintro ⟨l, c, h4, h3, h2⟩
    obtain ⟨h5, -, h6⟩ := h.2 ⟨hF, l, c, h2, h3, h4⟩
    exact ⟨h5, h6⟩

/-- **Subdivisions given by sets of labels** (Definition 5.3, p. 129). The regular subdivision of a
point configuration `a` with the heights `h` consists of the projections of the lower faces of
`conv {(a i, h i)}`, and a subdivision of the configuration is regular if and only if its complex
is. -/
theorem definition_5_3_labels {ι : Type*} [Fintype ι] (a : ι → E) :
    (∀ h : ι → ℝ, (regularSubdivision a h).toComplex =
      lowerComplex (isPolytope_liftedConfiguration a h)) ∧
    ∀ S : Subdivision a, S.IsRegular ↔ S.toComplex.IsRegular :=
  ⟨toComplex_regularSubdivision a, fun _ => Subdivision.isRegular_iff_toComplex⟩

/-- **The function `f x = min {y | (x, y) ∈ P}`** (p. 130). The minimum is attained over `π(P)`, the
function is convex, it is piecewise linear, since it is affine on each of the finitely many cells of
the regular subdivision, and the cells are the nonempty sets on which it agrees with an affine
function below it. -/
theorem page_130_minimum {P : Set (E × ℝ)} (hP : IsPolytope P) :
    (∀ x ∈ Prod.fst '' P, IsLeast {y | (x, y) ∈ P} (lowerEnvelope P x)) ∧
      ConvexOn ℝ (Prod.fst '' P) (lowerEnvelope P) ∧
      (∀ R ∈ (lowerComplex hP).cells, ∃ ℓ : E →ᵃ[ℝ] ℝ, EqOn (lowerEnvelope P) ℓ R) ∧
      ∀ R, R ∈ (lowerComplex hP).cells ↔ R.Nonempty ∧
        ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Prod.fst '' P, ℓ x ≤ lowerEnvelope P x) ∧
          R = {x ∈ Prod.fst '' P | ℓ x = lowerEnvelope P x} := by
  refine ⟨fun _ hx => isLeast_lowerEnvelope hP hx, convexOn_lowerEnvelope hP, fun R hR => ?_,
    fun _ => mem_cells_lowerComplex_iff_lowerEnvelope hP⟩
  obtain ⟨-, ℓ, -, rfl⟩ := (mem_cells_lowerComplex_iff_lowerEnvelope hP).1 hR
  exact ⟨ℓ, fun x hx => hx.2.symm⟩

/-- **Piecewise linear convex functions determine regular subdivisions** (p. 130). Let `f` be convex
on `Q`, and let `Q` be the union of finitely many polytopes on which `f` is affine. Then
`P = conv {(x, f x) | x ∈ Q}` is a polytope with the projection `Q`, the function `f` is its lower
envelope, and the cells of the regular subdivision are the nonempty sets on which `f` agrees with an
affine function below it. -/
theorem page_130_convex_function {Q : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Q f)
    {𝒜 : Set (Set E)} (hfin : 𝒜.Finite) (h𝒜 : ∀ A ∈ 𝒜, IsPolytope A) (hcov : ⋃₀ 𝒜 = Q)
    (haff : ∀ A ∈ 𝒜, ∃ ℓ : E →ᵃ[ℝ] ℝ, EqOn f ℓ A) :
    (∀ x ∈ Q, IsLeast {y | (x, y) ∈ convexHull ℝ ((fun x => (x, f x)) '' Q)} (f x)) ∧
    ∃ hP : IsPolytope (convexHull ℝ ((fun x => (x, f x)) '' Q)),
      ⋃₀ (lowerComplex hP).cells = Q ∧
      ∀ R, R ∈ (lowerComplex hP).cells ↔ R.Nonempty ∧
        ∃ ℓ : E →ᵃ[ℝ] ℝ, (∀ x ∈ Q, ℓ x ≤ f x) ∧ R = {x ∈ Q | ℓ x = f x} :=
  ⟨(exists_polytope_of_convexOn hf hfin h𝒜 hcov haff).2.2,
    GeometricPolyhedralComplex.exists_isRegular_of_convexOn hf hfin h𝒜 hcov haff⟩

/-- **Every subdivision of a segment is regular** (p. 130), for polytopal complexes: a finite
complex on the line with a convex underlying set is regular. -/
theorem page_130_segment_complex (Γ : GeometricPolyhedralComplex ℝ) (hfin : Γ.cells.Finite)
    (hconv : Convex ℝ (⋃₀ Γ.cells)) : Γ.IsRegular := by
  classical
  have hV := GeometricPolyhedralComplex.finite_vertices hfin
  have hU := GeometricPolyhedralComplex.convexHull_vertices hconv
  rcases Nat.lt_or_ge hV.toFinset.card 2 with h | h
  · -- at most one vertex
    have h1 : (Γ.vertices).Subsingleton := by
      rw [← hV.coe_toFinset]
      exact Finset.card_le_one_iff_subsingleton.1 (by omega)
    have h2 : (⋃₀ Γ.cells).Subsingleton := by
      rw [← hU, h1.convex.convexHull_eq]
      exact h1
    have hP : IsPolytope (⋃₀ Γ.cells) := GeometricPolyhedralComplex.isPolytope_sUnion hfin hconv
    have h3 : Γ = faceComplex hP := by
      refine GeometricPolyhedralComplex.eq_of_subset_of_sUnion (fun P hP' => ?_)
        (sUnion_cells_faceComplex hP).subset
      have h4 : P = ⋃₀ Γ.cells := (subset_sUnion_of_mem hP').antisymm fun x hx => by
        obtain ⟨y, hy⟩ := Γ.nonempty hP'
        exact h2 hx ⟨P, hP', hy⟩ ▸ hy
      exact (mem_cells_faceComplex hP).2 ⟨h4 ▸ isFace_self _, Γ.nonempty hP'⟩
    rw [h3]
    exact GeometricPolyhedralComplex.isRegular_faceComplex hP
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
    have h1 : range (hV.toFinset.orderEmbOfFin hm) = Γ.vertices := by
      rw [Finset.range_orderEmbOfFin, hV.coe_toFinset]
    refine isRegular_of_forall_subdivision
      (isRegular_of_strictMono (hV.toFinset.orderEmbOfFin hm).strictMono) h1.symm.subset ?_
    rw [h1, hU]

/-- **Every subdivision of a convex polygon without additional vertices is regular** (p. 130), for
polytopal complexes. The points `a 0, …, a (m + 1)`, with `m ≥ 1`, are the vertices of the polygon
in counterclockwise order. -/
theorem page_130_polygon_complex {m : ℕ} {a : Fin (m + 2) → Plane} (ha : IsConvexPolygon a)
    (hm : 1 ≤ m) {Γ : GeometricPolyhedralComplex Plane} (hv : Γ.vertices ⊆ range a)
    (hs : ⋃₀ Γ.cells = convexHull ℝ (range a)) : Γ.IsRegular :=
  isRegular_of_forall_subdivision (ha.isRegular hm) hv hs

/-- **Products of subdivisions** (Exercise 5.4, p. 146). The products of the cells form a complex,
whose underlying set is the product of the underlying sets; for finite complexes with nonempty
convex underlying sets the product is regular if and only if every factor is regular. -/
theorem exercise_5_4 {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    (Γ : ∀ i, GeometricPolyhedralComplex (E i)) (hne : ∀ i, (Γ i).cells.Nonempty)
    (hfin : ∀ i, (Γ i).cells.Finite) (hconv : ∀ i, Convex ℝ (⋃₀ (Γ i).cells)) :
    (GeometricPolyhedralComplex.pi Γ).cells =
        {K | ∃ P : ∀ i, Set (E i), (∀ i, P i ∈ (Γ i).cells) ∧ K = univ.pi P} ∧
      ⋃₀ (GeometricPolyhedralComplex.pi Γ).cells = univ.pi (fun i => ⋃₀ (Γ i).cells) ∧
      ((GeometricPolyhedralComplex.pi Γ).IsRegular ↔ ∀ i, (Γ i).IsRegular) :=
  ⟨Set.ext fun _ => GeometricPolyhedralComplex.mem_cells_pi,
    GeometricPolyhedralComplex.sUnion_cells_pi,
    GeometricPolyhedralComplex.isRegular_pi_iff hne hfin hconv⟩

end LecturesOnPolytopes
