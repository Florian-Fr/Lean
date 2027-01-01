module

public import TopComb.PolytopeTverberg.Affine.LiftedPolytopes
public import TopComb.Polytopes.PureSubdivisions
public import TopComb.Polytopes.ShellableSubdivisions

/-!
# The subdivision given by the fibrewise maximum of an affine function

Let `Q` be a polytope, `p` a linear map, `l` an affine function, and let `h(x)` be the maximum of
`l` on the points of `Q` over `x ∈ p(Q)`. The domains of linearity of the concave function `h` are
the cells of a regular subdivision of `p(Q)` (`fibreMaxComplex`), the projections of the upper faces
of the polytope `R = (p, l)(Q)`. The complex is defined by the lower faces of `(p, -l)(Q)`.

* `TopComb.PolytopeTverberg.sUnion_cells_fibreMaxComplex`,
  `isShellable_fibreMaxComplex` and `affineDim_eq_of_maximal_fibreMaxComplex`: the cells cover
  `p(Q)`, the subdivision is shellable, and its maximal cells have the dimension of `p(Q)`.
* `TopComb.PolytopeTverberg.maxFace Q p l C`: the set `F_C` of the points `w ∈ Q` over `C` with
  `l w = h (p w)`. For a cell `C` it is a face of `Q` (`isFace_maxFace`) with projection `C`
  (`image_maxFace`), and `F_C ∩ F_{C'} = F_{C ∩ C'}` (`maxFace_inter`).
* `TopComb.PolytopeTverberg.fibreMaxSet_eq_iUnion_maxFace`: the points with maximal value of `l`
  form the union of the faces `F_C` over the maximal cells `C`.

## References

* S. Avvakumov, R. Karasev, *The affine Tverberg theorem revisited*, arXiv:2609.12483, Section 8.
-/

@[expose] public section

open Set Convex Module TopComb.Polytopes TopComb.FiberPolytopes TopComb.CellShelling

namespace TopComb.PolytopeTverberg

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Q : Set W}

/-- The lower envelope of `(p, -l)(Q)` is the negative of the fibrewise maximum of `l`. -/
theorem lowerEnvelope_liftedImage_neg (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) (x : E) :
    lowerEnvelope (liftedImage Q p (-l)) x = -fibreMax Q p l x := by
  have h : reflectLast E '' liftedImage Q p l = liftedImage Q p (-l) := by
    rw [liftedImage, image_image]
    rfl
  rw [fibreMax_eq_upperEnvelope, upperEnvelope_eq, h, neg_neg]

/-- **The faces `F_C`**: the points of `Q` over `C` in which `l` is maximal over their image. -/
def maxFace (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) (C : Set E) : Set W :=
  fibreMaxSet Q p l ∩ p ⁻¹' C

@[simp] theorem maxFace_empty (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    maxFace Q p l ∅ = ∅ := by
  rw [maxFace, preimage_empty, inter_empty]

/-- `F_C ∩ F_{C'} = F_{C ∩ C'}`. -/
theorem maxFace_inter (Q : Set W) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) (C C' : Set E) :
    maxFace Q p l C ∩ maxFace Q p l C' = maxFace Q p l (C ∩ C') := by
  exact (inter_inter_distrib_left _ _ _).symm

/-- `p(F_C) = C` for subsets `C` of `p(Q)`. -/
theorem image_maxFace (hQ : IsPolytope Q) {p : W →ₗ[ℝ] E} {l : W →ᵃ[ℝ] ℝ} {C : Set E}
    (hC : C ⊆ p '' Q) : p '' maxFace Q p l C = C := by
  refine Subset.antisymm (image_subset_iff.2 inter_subset_right) fun x hx => ?_
  obtain ⟨w, ⟨hw, hwx⟩, h⟩ := (isGreatest_fibreMax (l := l) hQ (hC hx)).1
  exact ⟨w, ⟨⟨hw, by rw [h, hwx]⟩, by rwa [mem_preimage, hwx]⟩, hwx⟩

variable [FiniteDimensional ℝ E]

/-- **The regular subdivision of `p(Q)`** into the domains of linearity of the fibrewise maximum of
`l`. -/
noncomputable def fibreMaxComplex (hQ : IsPolytope Q) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ) :
    GeometricPolyhedralComplex E :=
  lowerComplex (isPolytope_liftedImage hQ p (-l))

variable (hQ : IsPolytope Q) (p : W →ₗ[ℝ] E) (l : W →ᵃ[ℝ] ℝ)

/-- **The cells** are the nonempty sets on which the fibrewise maximum agrees with an affine
function `γ` with `l ≤ γ ∘ p` on `Q`. -/
theorem mem_cells_fibreMaxComplex {C : Set E} :
    C ∈ (fibreMaxComplex hQ p l).cells ↔ C.Nonempty ∧ ∃ γ : E →ᵃ[ℝ] ℝ,
      (∀ w ∈ Q, l w ≤ γ (p w)) ∧ C = {x ∈ p '' Q | fibreMax Q p l x = γ x} := by
  have hR := isPolytope_liftedImage hQ p (-l)
  rw [fibreMaxComplex, mem_cells_lowerComplex_iff_lowerEnvelope]
  refine and_congr_right fun _ => ?_
  refine (exists_congr fun γ => and_congr_left fun _ => le_lowerEnvelope_iff hR).trans ?_
  simp only [lowerEnvelope_liftedImage_neg, fst_image_liftedImage]
  constructor
  · rintro ⟨γ, h1, h2⟩
    refine ⟨-γ, fun w hw => le_neg_of_le_neg (h1 _ (mem_image_of_mem _ hw)), h2.trans ?_⟩
    ext x
    refine and_congr_right fun _ => ?_
    change γ x = -fibreMax Q p l x ↔ fibreMax Q p l x = -γ x
    rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_comm]
  · rintro ⟨γ, h1, h2⟩
    refine ⟨-γ, ?_, h2.trans ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact neg_le_neg (h1 w hw)
    · ext x
      refine and_congr_right fun _ => ?_
      change fibreMax Q p l x = γ x ↔ -γ x = -fibreMax Q p l x
      rw [neg_inj, eq_comm]

theorem finite_cells_fibreMaxComplex : (fibreMaxComplex hQ p l).cells.Finite :=
  finite_cells_lowerComplex _

/-- **The cells cover `p(Q)`.** -/
theorem sUnion_cells_fibreMaxComplex : ⋃₀ (fibreMaxComplex hQ p l).cells = p '' Q := by
  rw [fibreMaxComplex, sUnion_cells_lowerComplex, fst_image_liftedImage]

/-- **The subdivision is shellable**, as a regular subdivision of a polytope. -/
theorem isShellable_fibreMaxComplex :
    IsShellable (univ : Set (fibreMaxComplex hQ p l).FacePoset) :=
  (GeometricPolyhedralComplex.isRegular_lowerComplex _).isShellable

/-- **The maximal cells have the dimension of `p(Q)`.** -/
theorem affineDim_eq_of_maximal_fibreMaxComplex {C : Set E}
    (hC : Maximal (· ∈ (fibreMaxComplex hQ p l).cells) C) : affineDim C = affineDim (p '' Q) := by
  have h := GeometricPolyhedralComplex.affineDim_eq_of_maximal (finite_cells_fibreMaxComplex hQ p l)
    (by rw [sUnion_cells_fibreMaxComplex]; exact hQ.convex.linear_image p) hC
  rwa [sUnion_cells_fibreMaxComplex] at h

variable {p l} in
theorem subset_of_mem_cells_fibreMaxComplex {C : Set E} (hC : C ∈ (fibreMaxComplex hQ p l).cells) :
    C ⊆ p '' Q := by
  rw [← sUnion_cells_fibreMaxComplex hQ p l]
  exact subset_sUnion_of_mem hC

variable {p l} in
/-- **`F_C` is a face of `Q`** for every cell `C`. -/
theorem isFace_maxFace [FiniteDimensional ℝ W] {C : Set E}
    (hC : C ∈ (fibreMaxComplex hQ p l).cells) : IsFace Q (maxFace Q p l C) := by
  obtain ⟨-, γ, h1, h2⟩ := (mem_cells_fibreMaxComplex hQ p l).1 hC
  have h3 : maxFace Q p l C = {w ∈ Q | (l - γ.comp p.toAffineMap) w = 0} := by
    ext w
    constructor
    · rintro ⟨⟨hw, h4⟩, h5⟩
      rw [mem_preimage, h2] at h5
      exact ⟨hw, sub_eq_zero.2 (h4.trans h5.2)⟩
    · rintro ⟨hw, h4⟩
      have h5 : l w = γ (p w) := sub_eq_zero.1 h4
      obtain ⟨v, ⟨hv, hvw⟩, h6⟩ := (isGreatest_fibreMax (l := l) hQ (mem_image_of_mem p hw)).1
      have h7 : fibreMax Q p l (p w) = γ (p w) := by
        refine le_antisymm ?_ (h5 ▸ le_fibreMax hQ hw)
        rw [← h6, ← hvw]
        exact h1 v hv
      refine ⟨⟨hw, h5.trans h7.symm⟩, ?_⟩
      rw [mem_preimage, h2]
      exact ⟨mem_image_of_mem p hw, h7⟩
  rw [h3]
  exact isFace_setOf_affineMap_eq_zero _ fun w hw => sub_nonpos.2 (h1 w hw)

/-- **The points with maximal value of `l`** form the union of the faces `F_C` over the maximal
cells `C`. -/
theorem fibreMaxSet_eq_iUnion_maxFace : fibreMaxSet Q p l =
    ⋃ C ∈ {C | Maximal (· ∈ (fibreMaxComplex hQ p l).cells) C}, maxFace Q p l C := by
  refine Subset.antisymm (fun w hw => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
  have h1 : p w ∈ ⋃₀ (fibreMaxComplex hQ p l).cells := by
    rw [sUnion_cells_fibreMaxComplex]
    exact mem_image_of_mem p hw.1
  obtain ⟨C, hC, hwC⟩ := h1
  obtain ⟨D, hCD, hD⟩ := (finite_cells_fibreMaxComplex hQ p l).exists_le_maximal hC
  exact mem_biUnion (show D ∈ {C | Maximal (· ∈ (fibreMaxComplex hQ p l).cells) C} from hD)
    ⟨hw, hCD hwC⟩

end TopComb.PolytopeTverberg
