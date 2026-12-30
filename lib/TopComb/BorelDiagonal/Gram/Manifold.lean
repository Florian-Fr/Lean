module

public import TopComb.BorelDiagonal.Gram.Endpoint
public import TopComb.BorelDiagonal.GradedDiagonal

/-!
# The Gram pairing of a mod-two homology manifold

*  `TopComb.BorelDiagonal.Gram.finite_homology_manifold_gram`: a finite mod-two homology manifold of
  dimension `2k` (faces closed under subsets, links mod-two homology spheres) carries a cochain `f`
  whose evaluation on pairs of `k`-cycles descends to a symmetric bilinear form on the homology in
  degree `k`, vanishes on cycles with disjoint supports, gives Gram matrices of rank at most the
  dimension of the homology, and has anchored parity `1` for every map of the complete `k`-skeleton
  on `2k + 3` vertices that is a chain map on its faces, preserves dimensions, sends disjoint faces
  to chains supported on disjoint faces and sends vertices to odd sums of vertices.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.Gram
universe v w i
variable {W : Type w} [LinearOrder W] [Fintype W]

/-- A finite closed mod-two homology manifold, expressed by conventional
augmented link homology spheres, carries a single pairing on its actual
graded simplicial homology. This pairing simultaneously has the disjoint
support vanishing and anchored parity for every graded homological almost
embedding of a complete k-skeleton. No assumed intersection form,
Poincaré-duality pairing, or topological parity theorem occurs. -/
theorem finite_homology_manifold_gram (T : Set (Finset W)) (k : ℕ) (hk : 0<k)
 (hT : ClosedFaces T) (hb : FaceBound T (2*k)) (hL : LinkHomologySphere T (2*k)) :
 ∃ f : Cochain W, ∃ B : Homology T k→ₗ[F] Homology T k→ₗ[F] F,
   (∀ x y : cycles T k, B (homClass T k x) (homClass T k y)=linEval f x.val y.val) ∧
   (∀ x y, B x y=B y x) ∧
   (∀ x y : cycles T k, (∀ s∈x.val.support, ∀ t∈y.val.support, Disjoint s t) →
      linEval f x.val y.val=0) ∧
   (∀ (I : Type i) [Fintype I] (z : I→cycles T k),
      (Matrix.of (fun i j=>linEval f (z i).val (z j).val) : Matrix I I F).rank ≤
         Module.finrank F (Homology T k)) ∧
   (∀ (V : Type v) [LinearOrder V] [Fintype V] (a : Chains V→ₗ[F] Chains W)
      (anchor : V), Fintype.card V=2*k+3 →
      ChainMapOn (skeleton k) a → GradedMap (skeleton k) T a →
      DisjointMapOn (skeleton k) a → AugmentedVertices a →
      anchoredParity anchor k a f=1) := by
 obtain ⟨u,hu,hdiag,htrace⟩ := diagonal_of_homologySphere_graded T (2*k) (by omega) hT hb hL
 obtain ⟨B,hB,hSym⟩ := homPair_exists T k hk u hdiag
 refine ⟨u 0,B,hB,hSym,?_,?_,?_⟩
 · intro x y hd; exact pairing_disjoint_zero (hdiag.1 0 (by omega)) x y hd
 · intro I inst z; exact gram_rank_le_homology T k hk u hdiag z
 · intro V lo ft a anchor hV ha hg hd hv
   exact complete_skeleton_C2 anchor k hk hV ha hg hd hv hu hdiag

end TopComb.BorelDiagonal.Gram
