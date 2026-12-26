module

public import TopComb.LengthSpaces.CurvatureBounds
public import TopComb.LengthSpaces.HopfRinow
public import TopComb.MetricConvergence.ScaledSpace

/-!
# Alexandrov spaces of curvature at least `κ`

An *Alexandrov space of curvature at least `κ`* is a complete geodesic metric space in which the
triangle comparison with the plane of curvature `κ` holds for all triangles; for `κ > 0` its
diameter is at most `π / √κ`.

The comparison is the notion `TopComb.LengthSpaces.IsCBBSpace κ X`. For `κ > 0` it only concerns
triangles of perimeter less than `2π / √κ`, and it holds for the line, for rays, for long segments
and for long circles; the bound for the diameter excludes these spaces. For `κ ≤ 0` there is no
condition on the diameter: in the class it is written `√κ * dist x y ≤ π`, and `√κ = 0`.

D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry* (2001), Chapter 10, define
Alexandrov spaces by the comparison for small triangles in complete length spaces. By Toponogov's
globalization theorem the comparison then holds for all triangles; here this is part of the
definition.

## Main definitions and results

* `IsAlexandrov κ X`.
* `isAlexandrov_iff_of_nonpos`, `isAlexandrov_zero_iff`: for `κ ≤ 0` the conditions are
  completeness, shortest paths and `IsCBBSpace κ X`; for `κ = 0` one can take TauCeti's class
  `IsCBBZeroSpace X`.
* `isAlexandrov_of_isLengthSpace`: in the locally compact case it is enough to assume a complete
  length space; such a space is proper (`IsAlexandrov.properSpace`).
* `IsAlexandrov.of_dilation`, `IsAlexandrov.scaledSpace`, `IsAlexandrov.of_isometryEquiv`: a
  dilation with factor `l` changes the bound `κ` to `κ / l ^ 2`.
* `IsAlexandrov.of_isometry`: closed subsets in which any two points are joined by a shortest path.
-/

@[expose] public section

open Real Set TauCeti TopComb.LengthSpaces

namespace TopComb.AlexandrovSpaces

/-- An **Alexandrov space of curvature at least `κ`**: a complete geodesic space in which the
triangle comparison with the plane of curvature `κ` holds for all triangles, and, if `κ > 0`, all
distances are at most `π / √κ`. (D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*,
2001, Chapter 10, p. 351, where the comparison is required for small triangles.) For `κ ≤ 0` the
last condition is empty, because `√κ = 0`. -/
class IsAlexandrov (κ : ℝ) (X : Type*) [MetricSpace X] : Prop extends IsCBBSpace κ X where
  completeSpace : CompleteSpace X
  isGeodesicSpace : IsGeodesicSpace X
  sqrt_mul_dist_le (x y : X) : √κ * dist x y ≤ π

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {κ : ℝ}

/-! ### The diameter -/

/-- In an Alexandrov space of curvature at least `κ > 0` all distances are at most `π / √κ`. -/
theorem IsAlexandrov.dist_le [IsAlexandrov κ X] (hκ : 0 < κ) (x y : X) : dist x y ≤ π / √κ := by
  rw [le_div_iff₀' (sqrt_pos.2 hκ)]
  exact IsAlexandrov.sqrt_mul_dist_le x y

/-- An Alexandrov space of curvature at least `κ > 0` is bounded. -/
theorem IsAlexandrov.isBounded [IsAlexandrov κ X] (hκ : 0 < κ) (s : Set X) :
    Bornology.IsBounded s :=
  Metric.isBounded_iff.2 ⟨π / √κ, fun _ _ _ _ => IsAlexandrov.dist_le hκ _ _⟩

/-- The diameter of an Alexandrov space of curvature at least `κ > 0` is at most `π / √κ`. -/
theorem IsAlexandrov.diam_le [IsAlexandrov κ X] (hκ : 0 < κ) (s : Set X) :
    Metric.diam s ≤ π / √κ :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun _ _ _ _ => IsAlexandrov.dist_le hκ _ _

/-! ### Criteria -/

/-- For `κ > 0` a complete geodesic space with the triangle comparison is an Alexandrov space if and
only if its distances are at most `π / √κ`. -/
theorem isAlexandrov_iff_of_pos (hκ : 0 < κ) : IsAlexandrov κ X ↔
    CompleteSpace X ∧ IsGeodesicSpace X ∧ IsCBBSpace κ X ∧ ∀ x y : X, dist x y ≤ π / √κ :=
  ⟨fun h => ⟨h.completeSpace, h.isGeodesicSpace, h.toIsCBBSpace, h.dist_le hκ⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ => { h₃ with
      completeSpace := h₁
      isGeodesicSpace := h₂
      sqrt_mul_dist_le := fun x y => (le_div_iff₀' (sqrt_pos.2 hκ)).1 (h₄ x y) }⟩

/-- For `κ ≤ 0` an Alexandrov space of curvature at least `κ` is a complete CBB(κ) space. -/
theorem isAlexandrov_iff_of_nonpos (hκ : κ ≤ 0) :
    IsAlexandrov κ X ↔ CompleteSpace X ∧ IsCBBSpace κ X :=
  ⟨fun h => ⟨h.completeSpace, h.toIsCBBSpace⟩, fun ⟨h₁, h₂⟩ => { h₂ with
    completeSpace := h₁
    isGeodesicSpace := h₂.isGeodesicSpace hκ
    sqrt_mul_dist_le := fun x y => by
      rw [sqrt_eq_zero_of_nonpos hκ, zero_mul]; exact pi_pos.le }⟩

/-- Alexandrov spaces of nonnegative curvature are the complete CBB(0) spaces in the sense of
TauCeti's class `IsCBBZeroSpace`. -/
theorem isAlexandrov_zero_iff : IsAlexandrov 0 X ↔ CompleteSpace X ∧ IsCBBZeroSpace X := by
  rw [isAlexandrov_iff_of_nonpos le_rfl, isCBBSpace_zero_iff]

instance [CompleteSpace X] [IsCBBZeroSpace X] : IsAlexandrov 0 X :=
  isAlexandrov_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- A locally compact Alexandrov space is proper. -/
theorem IsAlexandrov.properSpace [LocallyCompactSpace X] (h : IsAlexandrov κ X) : ProperSpace X :=
  have := h.completeSpace
  have := h.isGeodesicSpace
  properSpace_of_completeSpace

/-- A locally compact complete length space with the triangle comparison and the bound for the
diameter is an Alexandrov space: shortest paths exist by the theorem of Hopf, Rinow and
Cohn-Vossen. -/
theorem isAlexandrov_of_isLengthSpace [LocallyCompactSpace X] [CompleteSpace X] [IsLengthSpace X]
    [h : IsCBBSpace κ X] (hd : ∀ x y : X, √κ * dist x y ≤ π) : IsAlexandrov κ X :=
  { h with
    completeSpace := inferInstance
    isGeodesicSpace := isGeodesicSpace_of_completeSpace
    sqrt_mul_dist_le := hd }

/-! ### Dilations, isometries and subspaces -/

/-- A surjective map that multiplies all distances by `l > 0` maps an Alexandrov space of curvature
at least `κ` to one of curvature at least `κ / l ^ 2`. -/
theorem IsAlexandrov.of_dilation [h : IsAlexandrov κ X] {f : X → Y} {l : ℝ} (hl : 0 < l)
    (hf : ∀ x y, dist (f x) (f y) = l * dist x y) (hsurj : Function.Surjective f) :
    IsAlexandrov (κ / l ^ 2) Y := by
  have := h.completeSpace
  have := h.isGeodesicSpace
  have hanti : AntilipschitzWith (l⁻¹).toNNReal f := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [hf, Real.coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ hl.ne']
  have hlip : LipschitzWith l.toNNReal f := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hf, Real.coe_toNNReal _ hl.le]
  refine { IsCBBSpace.of_dilation (κ := κ) hl hf hsurj with
    completeSpace := ?_, isGeodesicSpace := ⟨?_⟩, sqrt_mul_dist_le := ?_ }
  · exact ((completeSpace_congr (e := Equiv.ofBijective f ⟨hanti.injective, hsurj⟩)
      (hanti.isUniformEmbedding hlip.uniformContinuous)).1 inferInstance)
  · intro x y
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment x y
    exact ⟨f ∘ γ, by simp [hγ.source], by simp [hγ.target], fun s hs t ht => by
      rw [Function.comp_apply, Function.comp_apply, hf, hf, hγ.dist_eq s hs t ht]; ring⟩
  · intro x y
    obtain ⟨x, rfl⟩ := hsurj x
    obtain ⟨y, rfl⟩ := hsurj y
    rw [hf, sqrt_div_sq_mul hl]
    exact IsAlexandrov.sqrt_mul_dist_le x y

theorem IsAlexandrov.of_isometryEquiv [IsAlexandrov κ X] (e : X ≃ᵢ Y) : IsAlexandrov κ Y := by
  simpa using IsAlexandrov.of_dilation (κ := κ) one_pos (f := e) (by simp [e.dist_eq]) e.surjective

theorem isAlexandrov_congr (e : X ≃ᵢ Y) : IsAlexandrov κ X ↔ IsAlexandrov κ Y :=
  ⟨fun _ => .of_isometryEquiv e, fun _ => .of_isometryEquiv e.symm⟩

open MetricConvergence in
/-- **Rescaling.** If `X` is an Alexandrov space of curvature at least `κ`, then the scaled space
`cX` is an Alexandrov space of curvature at least `κ / c ^ 2`. -/
instance IsAlexandrov.scaledSpace [IsAlexandrov κ X] (c : ℝ) [NeZero c] :
    IsAlexandrov (κ / c ^ 2) (ScaledSpace c X) := by
  rw [← sq_abs]
  exact IsAlexandrov.of_dilation (κ := κ) (abs_pos.2 (NeZero.ne c)) (dist_toScaled c)
    (toScaled c).surjective

/-- A complete geodesic space that embeds isometrically into an Alexandrov space is an Alexandrov
space of the same curvature bound. -/
theorem IsAlexandrov.of_isometry [IsAlexandrov κ Y] [CompleteSpace X] [IsGeodesicSpace X]
    {f : X → Y} (hf : Isometry f) : IsAlexandrov κ X :=
  { IsCBBSpace.of_isometry (κ := κ) hf fun x y _ =>
      IsGeodesicSpace.exists_isGeodesicSegment x y with
    completeSpace := inferInstance
    isGeodesicSpace := inferInstance
    sqrt_mul_dist_le := fun x y => by
      rw [← hf.dist_eq]; exact IsAlexandrov.sqrt_mul_dist_le _ _ }

/-- A closed subset of an Alexandrov space in which any two points are joined by a shortest path is
an Alexandrov space of the same curvature bound. -/
theorem IsAlexandrov.of_isClosed [h : IsAlexandrov κ X] {A : Set X} (hA : IsClosed A)
    [IsGeodesicSpace A] : IsAlexandrov κ A :=
  have := h.completeSpace
  have := hA.completeSpace_coe
  .of_isometry isometry_subtype_coe

/-- A space with at most one point is an Alexandrov space for every bound. -/
instance (priority := low) [Subsingleton X] : IsAlexandrov κ X where
  isCBBOn_univ := by
    refine ⟨fun {x y} _ _ _ => ⟨fun _ => x, rfl, Subsingleton.elim _ _, fun _ _ _ _ => by
      simp [Subsingleton.elim x y]⟩, fun {x y z m} _ _ _ _ _ => ?_⟩
    obtain rfl := Subsingleton.elim x m
    obtain rfl := Subsingleton.elim x y
    obtain rfl := Subsingleton.elim x z
    have h : IsModelTriangle κ 0 (0 + 0) 0 := by constructor <;> simp [pi_pos]
    simpa using h.cevianDist_self.le
  completeSpace := inferInstance
  isGeodesicSpace := ⟨fun x y => ⟨fun _ => x, rfl, Subsingleton.elim _ _, fun _ _ _ _ => by
    simp [Subsingleton.elim x y]⟩⟩
  sqrt_mul_dist_le x y := by simp [Subsingleton.elim x y, pi_pos.le]

end TopComb.AlexandrovSpaces
