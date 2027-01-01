module

public import TopComb.ProductObstruction.Merge

/-! # Restriction images and the algebraic tensor product -/

@[expose] public section

noncomputable section

open CategoryTheory AbstractSimplicialComplex TopComb.Persistence TopComb.OperationStability
open TopComb.RipsOperations TopComb.DiscreteCohomology
open scoped Classical TensorProduct

namespace TopComb.ProductObstruction

variable {I X k : Type} [MetricSpace X] [Field k]

variable {s : Sites I X} {r : ℝ} {c : I → I}

namespace Sites

variable (P : TotalOperation k)

theorem image_left (h : Stage s r c) (x : Img P X r) :
    P.imageMap (back h) (P.imageMap (inc X h.le) x) = x := by
  apply Subtype.ext
  change pullAll k (back h) (pullAll k (inc X h.le) x.val) = x.val
  rw [← pullAll_comp]
  apply DirectSum.ext_component k
  intro n
  change pull k n (back h ≫ inc X h.le) (x.val n) = x.val n
  rw [pull_homotopic k n (back_inc_homotopy h)]
  exact ConcreteCategory.congr_hom
    (TopCat.singularCohomologyMap_id (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      (VR X r) n) (x.val n)

theorem image_proj (h : Stage s r c) (x : Img P X 1) :
    s.coordinates P (P.imageMap (inc X h.le) (P.imageMap (back h) x)) =
      pre k c (s.coordinates P x) := by
  have he : P.imageMap (inc X h.le) (P.imageMap (back h) x) =
      P.imageMap (inc X h.le ≫ back h) x :=
    Subtype.ext (pullAll_comp k _ _ _).symm
  rw [he]
  exact funext fun i => s.coordinate_pull P _ x i (c i) (inc_back_vertex h i)

theorem image_range (h : Stage s r c) (x : Img P X 1) :
    pre k c (s.coordinates P x) = s.coordinates P x ↔
      ∃ z, P.imageMap (inc X h.le) z = x := by
  rw [← image_proj P h x, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · exact fun hh => ⟨_, hh⟩
  rintro ⟨z, rfl⟩
  rw [image_left P h]

variable {Y J : Type} [MetricSpace Y] {t : Sites J Y} {d : J → J}

/-- Coordinates on the initial tensor product of images. -/
def matrixCoordinates (s : Sites I X) (t : Sites J Y) :
    P.images (VR X 1) (VR Y 1) ≃ₗ[k] (I → k) ⊗[k] (J → k) :=
  TensorProduct.congr (s.coordinates P) (t.coordinates P)

theorem tensor_range (h : Stage s r c) (g : Stage t r d) (x : P.images (VR X 1) (VR Y 1)) :
    TensorProduct.map (pre k c) (pre k d) (matrixCoordinates P s t x) =
      matrixCoordinates P s t x ↔
    ∃ z, TensorProduct.map (P.imageMap (inc X h.le)) (P.imageMap (inc Y h.le)) z = x := by
  let f := TensorProduct.map (P.imageMap (inc X h.le)) (P.imageMap (inc Y h.le))
  let l := TensorProduct.map (P.imageMap (back h)) (P.imageMap (back g))
  have hl (z) : l (f z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => simp [l, f, image_left P h, image_left P g]
    | add _ _ ha hb => simp only [map_add, ha, hb]
  have hr : matrixCoordinates P s t (f (l x)) =
      TensorProduct.map (pre k c) (pre k d) (matrixCoordinates P s t x) := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp [l, f, matrixCoordinates, image_proj P h, image_proj P g]
    | add _ _ ha hb => simp only [map_add, ha, hb]
  rw [← hr, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · exact fun hh => ⟨_, hh⟩
  rintro ⟨z, rfl⟩
  exact congrArg f (hl z)

end Sites

end TopComb.ProductObstruction
