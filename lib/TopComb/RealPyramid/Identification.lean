module

public import TopComb.RealPyramid.GraphBands

/-!
# The real identification for an elementary graph sweep

The correspondence is expressed on canonical bar indices. In
particular the two coordinates are actual distances, and the bars of
the extended functor are left closed and right open.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory TopComb.PersistenceModules TopComb.ZigzagDistance
open TopComb.Pyramid TopComb.ThinBands
open scoped Classical

universe u

namespace TopComb.RealPyramid

variable {C : Set ℝ} {n i j : ℕ} (S : Sampling C n)

open TopComb.BandDiamonds TopComb.GraphDiagrams TopComb.GraphConstancy

namespace Graph

variable (G : Network.{u}) (v : G.Space)
local notation "diam" => Metric.diam (univ : Set G.Space)

variable {R : ℝ} (k : Type u) [Field k] (h : ∀ x y : G.Space, dist x y ≤ R)
    (D : Diagrams k (fun x => dist x v) S.mono.monotone n)

/-- A diagram in the original height coordinates, split by degree. -/
def Matched (p : ℕ) [IsPointwiseFinite ((radial h v).extended k p)] :=
  ∃ e : Color D p ≃ BarIndex ((radial h v).extended k p), ∀ z,
    let x := parse D z.val
    barcode ((radial h v).extended k p) (e z) = lifetime S x ∧
      (radialPoint k h v p (e z)).birth = level S x.low ∧
      (radialPoint k h v p (e z)).death = level S x.high

theorem match_all (hC : Levels G v C) (hR : S.s n = R) (ht : ∀ x, dist x v < R)
    (p : ℕ) [IsPointwiseFinite ((radial h v).extended k p)]
    (hc : Constructible S ((radial h v).extended k p)) :
    Matched S G v k h D p := by
  subst R
  let f := radial h v
  have hlo : ∀ x, S.s 0 < f.val x := fun x => (S.before hC.zero).trans_le dist_nonneg
  have hD := correspondence (f := f) D hlo ht (exact_tiles S G v hC k)
  obtain ⟨e,he⟩ := recover_extended S f D hD p hc
  refine ⟨e,fun z => ⟨he z,?_⟩⟩
  have hh := coords S f (fun _ => dist_nonneg) k p (e z) (hD.1 z.val) (he z)
  exact ⟨congrArg Point.birth hh,congrArg Point.death hh⟩

/-- The entire degree-zero level-set diagram, counted with multiplicities,
identified with the two real extended diagrams. -/
theorem union_real (hC : Levels G v C) (hR : S.s n = R)
    [IsPointwiseFinite ((radial h v).extended k 0)]
    [IsPointwiseFinite ((radial h v).extended k 1)]
    (h₀ : Matched S G v k h D 0) (h₁ : Matched S G v k h D 1) :
    ∃ e : (D 0).Label ≃ BarIndex ((radial h v).extended k 0) ⊕
        BarIndex ((radial h v).extended k 1),
      ∀ a, let x := parse D ⟨0,a⟩
        let q := Sum.elim (radialPoint k h v 0) (radialPoint k h v 1) (e a)
        q.birth = level S x.low ∧ q.death = level S x.high := by
  subst R
  obtain ⟨e₀,h₀⟩ := h₀
  obtain ⟨e₁,h₁⟩ := h₁
  have hz := zero_degree S G v hC D
  refine ⟨(Pyramid.split (f := radial h v) D hz).trans (Equiv.sumCongr e₀ e₁),?_⟩
  intro a
  have hl := split_label (f := radial h v) D hz a
  dsimp only [Equiv.trans_apply]
  generalize Pyramid.split (f := radial h v) D hz a = b at hl ⊢
  rw [← hl]
  cases b with
  | inl z => exact (h₀ z).2
  | inr z => exact (h₁ z).2

end Graph

end TopComb.RealPyramid
