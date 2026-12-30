module

public import TopComb.BorelDiagonal.JoinGram.Standard

/-!
# Joins of triples in a target with a diagonal class

For a map `a` of the chains of a join of `k + 1` disjoint triples into the chains of a target,
`joinGram L a f s t` evaluates `f` on the images of the tensor projections of `s` and `t`.

*  `TopComb.BorelDiagonal.JoinGram.triple_join_C2`: if `a` is a chain map on the faces of the join,
  preserves dimensions into a target `T` with a periodic diagonal class `u` of length `2k`, sends
  disjoint faces to chains supported on disjoint faces and vertices to odd sums of vertices, then
  `joinGram` of `u 0` takes the value `1` on the standard anchored half-symmetrization;
*  `TopComb.BorelDiagonal.JoinGram.finite_homology_manifold_all_gram`: a finite mod-two homology
  manifold of dimension `2k` carries one cochain `f` whose evaluation on `k`-cycles descends to a
  symmetric bilinear form on homology, vanishes on cycles with disjoint supports, gives Gram
  matrices of rank at most the dimension of the homology, and satisfies both the anchored parity
  equation for every such map of the complete `k`-skeleton on `2k + 3` vertices and the parity
  equation above for every such map of a join of `k + 1` disjoint triples.
-/

@[expose] public section

noncomputable section
open Finset Finsupp
open scoped BigOperators Classical
namespace TopComb.BorelDiagonal.JoinGram
open Gram Pair
universe v w i
variable {V : Type v} [LinearOrder V]
variable {W : Type w} [DecidableEq W]

/-- The evaluation of `f` on the images of the tensor projections of two faces. -/
def joinGram (L : List (Triple V)) (a : Chains V→ₗ[F] Chains W) (f : Cochain W) : Cochain V :=
 fun s t=>linEval f (a (joinP (blocks L) (e s))) (a (joinP (blocks L) (e t)))

/-- Actual homological almost embedding of a join of k+1 disjoint
triples into a target carrying its periodic diagonal. The odd sum is
the 2^k-term anchored pairing on actual image cycles. -/
theorem triple_join_C2 (A : Triple V) (L : List (Triple V)) (k : ℕ) (hk : 0<k)
 (hlen : (A::L).length=k+1) (hp : (blocks (A::L)).Pairwise Disjoint)
 {T : Set (Finset W)} (a : Chains V→ₗ[F] Chains W)
 (ha : Pair.ChainMapOn a (blockJoin (blocks (A::L))))
 (hg : Gram.GradedMap (blockJoin (blocks (A::L))) T a)
 (hd : Pair.AlmostDisjointOn a (blockJoin (blocks (A::L))))
 (hv : Pair.AugmentedVerticesOn a (blockJoin (blocks (A::L))))
 {u : ℕ→Cochain W} (hu : DiagonalData T u (2*k)) :
 pEval (joinGram (A::L) a (u 0)) (standardHalf (A::L))=1 := by
 have hs : Pair.SupportedMapOn a (blockJoin (blocks (A::L))) T :=
   fun s hs t ht=>((chainGrade_iff _ _ _).mp (hg s hs) t ht).1
 have h := triple_standard_parity A L k hk hlen hp (Pair.pullback_diagonal_on ha hs hd hv hu)
 have he : pullback (joinP (blocks (A::L))) (pullback a (u 0))=joinGram (A::L) a (u 0) := by
   funext s t
   exact linEval_pullback_chains a (u 0) _ _
 change pEval (pullback (joinP (blocks (A::L))) (pullback a (u 0))) (standardHalf (A::L))=1 at h
 rwa [he] at h

theorem joinGram_actual_cycles (L : List (Triple V)) (k : ℕ) (hlen : L.length=k+1)
 (hp : (blocks L).Pairwise Disjoint) {T : Set (Finset W)}
 (a : Chains V→ₗ[F] Chains W) (ha : Gram.ChainMapOn (blockJoin (blocks L)) a)
 (hg : Gram.GradedMap (blockJoin (blocks L)) T a) (s : Finset V)
 (hs : s∈blockJoin (blocks L)) (hcard : s.card=k+1) :
 a (joinP (blocks L) (e s))∈cycles T k := by
 have hne : ∀ B∈blocks L,B.Nonempty := fun B hB=>card_pos.mp (by rw [blocks_card L B hB]; omega)
 have hshift := join_shift (blockJoin (blocks L)) (blockJoin_closed _) (blocks L)
      (fun B hB=>blockH_shift hp hB)
 have hcyc : joinP (blocks L) (e s)∈cycles (blockJoin (blocks L)) k := by
   refine ⟨by simpa [hcard] using hshift.1 s hs,?_⟩
   exact joinP_top_cycle (blocks L) hp hne s hs (by rw [blocks_length,hlen,hcard])
 exact map_actual_cycle hg ha ⟨_,hcyc⟩

omit [DecidableEq W] in
theorem joinGram_mapped_eval (L : List (Triple V)) (a : Chains V→ₗ[F] Chains W) (f : Cochain W)
 (s t : Finset V) :
 joinGram L a f s t=linEval f (a (joinP (blocks L) (e s))) (a (joinP (blocks L) (e t))) := rfl

section Manifold
variable {Z : Type w} [LinearOrder Z] [Fintype Z]

/-- One ordinary diagonal cochain on a finite closed mod-two homology
manifold satisfies ALL complete-clique and triple-join parity equations,
and its actual cycle Gram matrices have rank at most the simplicial
Betti dimension. Both families use the same constructed pairing. -/
theorem finite_homology_manifold_all_gram (T : Set (Finset Z)) (k : ℕ) (hk : 0<k)
 (hT : ClosedFaces T) (hb : FaceBound T (2*k)) (hL : LinkHomologySphere T (2*k)) :
 ∃ f : Cochain Z, ∃ B : Homology T k→ₗ[F] Homology T k→ₗ[F] F,
   (∀ x y : cycles T k, B (homClass T k x) (homClass T k y)=linEval f x.val y.val) ∧
   (∀ x y, B x y=B y x) ∧
   (∀ x y : cycles T k, (∀ s∈x.val.support, ∀ t∈y.val.support, Disjoint s t) →
      linEval f x.val y.val=0) ∧
   (∀ (I : Type i) [Fintype I] (z : I→cycles T k),
      (Matrix.of (fun i j=>linEval f (z i).val (z j).val) : Matrix I I F).rank ≤
         Module.finrank F (Homology T k)) ∧
   (∀ (X : Type v) [LinearOrder X] [Fintype X] (a : Chains X→ₗ[F] Chains Z)
      (anchor : X), Fintype.card X=2*k+3 →
      Gram.ChainMapOn (skeleton k) a → Gram.GradedMap (skeleton k) T a →
      Gram.DisjointMapOn (skeleton k) a → AugmentedVertices a →
      anchoredParity anchor k a f=1) ∧
   (∀ (X : Type v) [LinearOrder X] (a : Chains X→ₗ[F] Chains Z)
      (A : Triple X) (L : List (Triple X)), (A::L).length=k+1 →
      (blocks (A::L)).Pairwise Disjoint →
      Pair.ChainMapOn a (blockJoin (blocks (A::L))) →
      Gram.GradedMap (blockJoin (blocks (A::L))) T a →
      Pair.AlmostDisjointOn a (blockJoin (blocks (A::L))) →
      Pair.AugmentedVerticesOn a (blockJoin (blocks (A::L))) →
      pEval (joinGram (A::L) a f) (standardHalf (A::L))=1) := by
 obtain ⟨u,hu,hdiag,htrace⟩ := diagonal_of_homologySphere_graded T (2*k) (by omega) hT hb hL
 obtain ⟨B,hB,hSym⟩ := homPair_exists T k hk u hdiag
 refine ⟨u 0,B,hB,hSym,?_,?_,?_,?_⟩
 · intro x y hd; exact pairing_disjoint_zero (hdiag.1 0 (by omega)) x y hd
 · intro I inst z; exact gram_rank_le_homology T k hk u hdiag z
 · intro X lo ft a anchor hV ha hg hd hv
   exact complete_skeleton_C2 anchor k hk hV ha hg hd hv hu hdiag
 · intro X lo a A L hlen hp ha hg hd hv
   exact triple_join_C2 A L k hk hlen hp a ha hg hd hv hdiag

end Manifold
end TopComb.BorelDiagonal.JoinGram
