module

public import TopComb.Polytopes.NonisotopicPlanarPoints
public import TopComb.Polytopes.NonisotopicPolytopes

/-!
# Lecture 6: a polytope whose realization space is not connected

G. M. Ziegler, *Lectures on Polytopes*, Section 6.5 (d), pp. 177–179.

The realizations of a polytope are the labelled families of the vertices of combinatorially
equivalent polytopes, as in Definition 4.10: the vertices of an affine basis are fixed, and labels
correspond to each other. A path of realizations is a continuous path of such families.

The fourteen points of Example 6.24 have the labels `0, …, 13` in place of `1, …, 14`. They are
given by homogeneous coordinates with one parameter `s`, the position of the point `4` on the line
through the points `2` and `3`; `s = 0` is the midpoint. The points `0` and `1` are the points at
infinity of the coordinate axes, or points far away for the affine configuration. The parameters
with `0 < |s| < 3 - 2 * √2` give the same oriented matroid.

The change of the sign of `s` is a reflection together with a permutation of the labels. For the
polytope this means that the two classes of realizations are represented by the same polytope with
two numberings of its vertices. So the statement concerns polytopes with labelled vertices.
-/

@[expose] public section

open Module Set TopComb TopComb.OrientedMatroid TopComb.Polytopes TopComb.VectorConfiguration

namespace LecturesOnPolytopes

/-! ### The planar configuration -/

/-- **Determination of the points** (p. 178). A family of fourteen vectors in `ℝ ^ 3`, that is, of
points of the projective plane, with the same collinear triples as the configuration is
`fourteenVectors s` for a parameter `s ≠ 0`, up to a projective transformation and the choice of the
representing vectors. -/
theorem page_178_parameter {s₀ : ℝ} (h0 : s₀ ≠ 0) (hs₀ : |s₀| < 3 - 2 * √2)
    {v : Fin 14 → Fin 3 → ℝ} (h : ∀ i j k, det₃ (v i) (v j) (v k) = 0 ↔
      det₃ (fourteenVectors s₀ i) (fourteenVectors s₀ j) (fourteenVectors s₀ k) = 0) :
    ∃ (s : ℝ) (L : (Fin 3 → ℝ) ≃ₗ[ℝ] Fin 3 → ℝ) (c : Fin 14 → ℝ), s ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
      ∀ i, v i = c i • L (fourteenVectors s i) :=
  exists_eq_smul_fourteenVectors h0 hs₀ h

/-- **The last three points** (p. 178) are collinear only for the midpoint `s = 0`. Their
determinant is a multiple of a square, so it is positive on both sides. -/
theorem page_178_determinant (s : ℝ) :
    det₃ (fourteenVectors s 11) (fourteenVectors s 12) (fourteenVectors s 13) = 32 * s ^ 2 ∧
      (det₃ (fourteenVectors s 11) (fourteenVectors s 12) (fourteenVectors s 13) = 0 ↔ s = 0) := by
  refine ⟨det₃_fourteenVectors_last s, ?_⟩
  rw [det₃_fourteenVectors_last]
  simp

/-- **The two configurations have the same oriented matroid** (p. 178), and the parameter `-s` gives
the mirror image with other labels. -/
theorem page_178_oriented_matroid {s : ℝ} (h0 : s ≠ 0) (hs : |s| < 3 - 2 * √2) :
    pointMatroid (fourteenPoints (-s)) = pointMatroid (fourteenPoints s) ∧
      ∀ i, fourteenPoints (-s) i = (fourteenPoints s (fourteenSwap i)).swap :=
  ⟨pointMatroid_fourteenPoints_eq (neg_ne_zero.2 h0) (by rwa [abs_neg]) h0 hs,
    fourteenPoints_neg s⟩

/-- **Example 6.24, the planar configuration** (pp. 177–178). There are two families of fourteen
points in the plane with the same oriented matroid such that no continuous family of configurations
with this oriented matroid joins an affine image of the first one to an affine image of the second
one. -/
theorem example_6_24_plane : ∃ x y : Fin 14 → ℝ × ℝ, pointMatroid x = pointMatroid y ∧
    ∀ α β : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ,
      ¬JoinedIn {z | pointMatroid z = pointMatroid x} (α ∘ x) (β ∘ y) :=
  ⟨_, _, not_joined_fourteenPoints (s := 1 / 10) (s' := -(1 / 10)) (by norm_num)
    abs_one_div_ten_lt (by norm_num) (by rw [abs_neg]; exact abs_one_div_ten_lt)⟩

/-! ### The polytope -/

/-- **Example 6.24** (p. 178). There are two 24-polytopes in `ℝ ^ 24` with 28 vertices `x i` and
`y i` that are combinatorially equivalent, even with the same oriented matroid, and that cannot be
joined by a continuous family of polytopes with 28 labelled vertices of this combinatorial type,
also not after affine transformations of the two polytopes. -/
theorem example_6_24 : ∃ x y : Fin 14 ⊕ Fin 14 → EuclideanSpace ℝ (Fin 24),
    ConvexIndependent ℝ x ∧ ConvexIndependent ℝ y ∧ affineSpan ℝ (range x) = ⊤ ∧
      affineSpan ℝ (range y) = ⊤ ∧ pointMatroid x = pointMatroid y ∧ LabelledEquivalent x y ∧
        ∀ α β : EuclideanSpace ℝ (Fin 24) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 24),
          ¬JoinedIn {z | LabelledEquivalent x z} (α ∘ x) (β ∘ y) := by
  have h0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  obtain ⟨x, hx, hs, hg⟩ := exists_isGaleDiagram_doubledVectors h0 abs_one_div_ten_lt
  obtain ⟨h1, h2⟩ := not_joined_of_isGaleDiagram (by simp) h0 abs_one_div_ten_lt hg
  refine ⟨x, x ∘ doubledSwap, hx, hx.comp_embedding doubledSwap.toEmbedding, hs, ?_, h1.symm,
    labelledEquivalent_of_pointMatroid_eq h1.symm, h2⟩
  rwa [EquivLike.range_comp]

/-- **Example 6.24, the realization space** (pp. 177–178). There is a 24-polytope in `ℝ ^ 24` with
28 vertices `x i` such that for every choice of an affine basis `x a`, `a ∈ A`, of vertices the
realization space of Definition 4.10, in which these vertices are fixed, has exactly two path
components and exactly two connected components. -/
theorem example_6_24_realization_space :
    ∃ x : Fin 14 ⊕ Fin 14 → EuclideanSpace ℝ (Fin 24), ConvexIndependent ℝ x ∧
      affineSpan ℝ (range x) = ⊤ ∧ ∀ A : Set (Fin 14 ⊕ Fin 14),
        AffineIndependent ℝ (fun a : A => x a) → affineSpan ℝ (x '' A) = ⊤ →
          Nat.card (ZerothHomotopy (realizationSpace x A)) = 2 ∧
            Nat.card (ConnectedComponents (realizationSpace x A)) = 2 := by
  have h0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  obtain ⟨x, hx, hs, hg⟩ := exists_isGaleDiagram_doubledVectors h0 abs_one_div_ten_lt
  exact ⟨x, hx, hs, fun A hA hA' =>
    card_components_realizationSpace (by simp) h0 abs_one_div_ten_lt hg hA hA'⟩

/-- **The labels are essential**: the two realizations can be chosen as one polytope with two
numberings of the vertices. The permutation `π` is a combinatorial symmetry of the polytope that
does not come from a deformation. -/
theorem example_6_24_labels :
    ∃ (x : Fin 14 ⊕ Fin 14 → EuclideanSpace ℝ (Fin 24)) (π : Equiv.Perm (Fin 14 ⊕ Fin 14)),
      ConvexIndependent ℝ x ∧ affineSpan ℝ (range x) = ⊤ ∧ LabelledEquivalent x (x ∘ π) ∧
        ¬JoinedIn {z | LabelledEquivalent x z} x (x ∘ π) := by
  have h0 : (1 / 10 : ℝ) ≠ 0 := by norm_num
  obtain ⟨x, hx, hs, hg⟩ := exists_isGaleDiagram_doubledVectors h0 abs_one_div_ten_lt
  obtain ⟨h1, h2⟩ := not_joined_of_isGaleDiagram (by simp) h0 abs_one_div_ten_lt hg
  exact ⟨x, doubledSwap, hx, hs, labelledEquivalent_of_pointMatroid_eq h1.symm,
    h2 (AffineEquiv.refl ℝ _) (AffineEquiv.refl ℝ _)⟩

/-- **The affine Gale diagram** (p. 178): the vectors `v i` of the planar configuration and their
negatives `-v i` are a Gale diagram of the 28 vertices of a 24-polytope. -/
theorem page_178_gale {s : ℝ} (h0 : s ≠ 0) (hs : |s| < 3 - 2 * √2) :
    ∃ x : Fin 14 ⊕ Fin 14 → EuclideanSpace ℝ (Fin 24), ConvexIndependent ℝ x ∧
      affineSpan ℝ (range x) = ⊤ ∧
        IsGaleDiagram x (Sum.elim (fourteenVectors s) (-fourteenVectors s)) :=
  exists_isGaleDiagram_doubledVectors h0 hs

/-- **The realizations in terms of the planar configurations** (p. 178): the configurations that are
combinatorially equivalent to the 28 vertices are those with a Gale diagram `g i`, `-g i` for a
realization `g` of the oriented matroid of the planar configuration. -/
theorem page_178_realizations {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {s : ℝ} {x : Fin 14 ⊕ Fin 14 → E}
    (hx : IsGaleDiagram x (Sum.elim (fourteenVectors s) (-fourteenVectors s)))
    (y : Fin 14 ⊕ Fin 14 → E') : LabelledEquivalent x y ↔ ∃ g : Fin 14 → Fin 3 → ℝ,
      ofVectors ℝ g = ofVectors ℝ (fourteenVectors s) ∧ IsGaleDiagram y (Sum.elim g (-g)) :=
  labelledEquivalent_iff_exists_isGaleDiagram hx (span_fourteenVectors s)

end LecturesOnPolytopes
