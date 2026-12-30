module

public import TopComb.OneStress.Small
public import TopComb.OneStress.Cycle

/-!
# The Nevo–Novinsky classification in dimensions at least four

Theorem 2.5 of I. Novik and H. Zheng, arXiv:2604.16905, for d ≥ 5.
The number of vertices distinguishes the two cases. The proof uses
the sum over vertex links and the socle of the generic quotient.
-/

@[expose] public section

noncomputable section

open TopComb.FaceRing TopComb.GTheorem TopComb.GNumbers TopComb.TriangulatedSurfaces
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex Finset Module
open scoped Classical

namespace TopComb.OneStress

variable {ι k : Type*} [Field k] [CharP k 2] [DecidableEq ι] [Fintype ι]
  {K L : PreAbstractSimplicialComplex ι} {n : ℕ}

namespace Prime

/-- At the minimal vertex count the sphere is a join of two simplex boundaries. -/
theorem boundary_join (H : Prime k K n) (hm : (verts K).card = n+3) :
    BoundaryJoin K n := by
  have hn := H.dim
  obtain ⟨A,hA,ha,hs⟩ := GNumbers.exists_isMissingFace
    H.sphere.isGorensteinStar (by omega)
  have hs' : A ⊆ verts K := fun v hv => vertex.mpr (hs v hv)
  have ha₃ : 3 ≤ A.card := by
    by_contra! h
    obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
    exact hA.1 (.inr (H.complete hm (hs' (by simp)) (hs' (by simp))))
  let B := verts K \ A
  have hB : B.card + A.card = n+3 := (card_sdiff_add_card_eq_card hs').trans hm
  have hb₃ : 3 ≤ B.card := by
    have hd := H.sphere.card_le_of_isMissingFace A hA
    omega
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < B.card by omega)
  refine ⟨A,B,disjoint_sdiff_self_right,union_sdiff_of_subset hs',ha₃,hb₃,by omega,fun T => ?_⟩
  constructor
  · intro ht
    exact ⟨(K.isRelLowerSet_faces ht).1, subverts ht,
      fun h => hA.1 (.inr (face_of ht h (card_pos.mp (by omega)))),
      fun h => H.other_missing hm hs' ha hA hb (face_of ht h ⟨b,hb⟩)⟩
  · rintro ⟨ht,hv,htA,htB⟩
    obtain ⟨x,hx,hxT⟩ := not_subset.mp htA
    obtain ⟨y,hy,hyT⟩ := not_subset.mp htB
    exact face_of (H.mixed hm hs' ha hA hx hy)
      (subset_erase.mpr ⟨subset_erase.mpr ⟨hv,hxT⟩,hyT⟩) ht

theorem classification (H : Prime k K n) : BoundaryJoin K n ∨ CycleJoin K n := by
  rcases H.vertex_lower.eq_or_lt with he | he
  · exact .inl (H.boundary_join he.symm)
  obtain ⟨U,hs,hc,hu⟩ := H.universal_set
  exact .inr (H.cycle_join (U := U) ⟨hs,hc,hu⟩ he)

end Prime

/-- **Theorem 2.5**, d ≥ 5. A homology (d−1)-sphere over a field of
characteristic two, with no missing face larger than d−1 vertices and
second g-number one, is a join of the two specified kinds. -/
theorem nevo_novinsky {d : ℕ} (hd : 5 ≤ d) (h : IsSphereInClass k (d-2) (d-1) K)
    (hg : gNumber K d 2 = 1) :
    BoundaryJoin K (d-1) ∨ CycleJoin K (d-1) := by
  have hn : Prime k K (d-1) := ⟨by omega, by rwa [show d-1-1 = d-2 by omega],
    by rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)]⟩
  exact hn.classification

end TopComb.OneStress
