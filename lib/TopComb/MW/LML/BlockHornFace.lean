module

public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.Base
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-!
# Extending a specified face map across two PL balls

Newman's complement theorem identifies the other face on each boundary.
Alexander extension on the complementary faces and then on the balls keeps
the complete original map, including in face dimension zero.
-/

noncomputable section
open Set

namespace TopComb.MW.LinearFrame.LML

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem extend_ball_boundary {d : ℕ} {U : Set E} {V : Set F} (hU : IsPLBallE d U)
    (hV : IsPLBallE d V) (b : PLEquiv (plBoundary d U) (plBoundary d V)) :
    ∃ v : PLEquiv U V, ∀ x (h : x ∈ plBoundary d U),
      (v.toHomeomorph ⟨x,plBoundary_subset _ _ h⟩ : F) = b.toHomeomorph ⟨x,h⟩ := by
  cases d with
  | zero =>
    refine ⟨hU.some.symm.trans hV.some,fun x h => ?_⟩
    rw [plBoundary_zero] at h
    exact h.elim
  | succ j => exact PLEquiv.exists_extend_plBoundary hU hV b

/-- A given PL homeomorphism between two codimension-one boundary faces extends
over the two ambient balls. The restriction is pointwise on the whole face. -/
theorem exists_extend_boundaryFace {d : ℕ} {P A : Set E} {Q B : Set F} (hP : IsPLBallE (d+1) P)
    (hQ : IsPLBallE (d+1) Q) (hA : IsPLBallE d A) (hB : IsPLBallE d B)
    (sa : A ⊆ plBoundary (d+1) P) (sb : B ⊆ plBoundary (d+1) Q) (f : PLEquiv A B) :
    ∃ G : PLEquiv P Q, ∀ x (hx : x ∈ A),
      (G.toHomeomorph ⟨x,plBoundary_subset _ _ (sa hx)⟩ : F) = f.toHomeomorph ⟨x,hx⟩ := by
  let S := plBoundary (d+1) P
  let T := plBoundary (d+1) Q
  let U := closure (S \ A)
  let V := closure (T \ B)
  obtain ⟨hU,bdU,iU⟩ := UKCollar.ballComplementStmt d E S A hP.isPLSphere_plBoundary hA sa
  obtain ⟨hV,bdV,iV⟩ := UKCollar.ballComplementStmt d F T B hQ.isPLSphere_plBoundary hB sb
  change IsPLBallE d U at hU
  change IsPLBallE d V at hV
  change plBoundary d U = plBoundary d A at bdU
  change plBoundary d V = plBoundary d B at bdV
  change U ∩ A = plBoundary d A at iU
  change V ∩ B = plBoundary d B at iV
  have ua : A ∪ U = S := Subset.antisymm
    (union_subset sa (closure_minimal sdiff_subset hP.isPLSphere_plBoundary.isCompact.isClosed)) (fun x hx => by
      by_cases hh : x ∈ A
      · exact Or.inl hh
      · exact Or.inr (subset_closure ⟨hx,hh⟩))
  have ub : B ∪ V = T := Subset.antisymm
    (union_subset sb (closure_minimal sdiff_subset hQ.isPLSphere_plBoundary.isCompact.isClosed)) (fun x hx => by
      by_cases hh : x ∈ B
      · exact Or.inl hh
      · exact Or.inr (subset_closure ⟨hx,hh⟩))
  let b := f.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) (f.image_plBoundary hA)
  obtain ⟨v,hv⟩ := extend_ball_boundary hU hV (b.cast bdU.symm bdV.symm)
  have agree (x : E) (ha : x ∈ A) (hu : x ∈ U) : (f.toHomeomorph ⟨x,ha⟩ : F) = v.toHomeomorph ⟨x,hu⟩ := by
    have hx := iU.le ⟨hu,ha⟩
    rw [hv x (bdU.ge hx),PLEquiv.cast_apply]
    exact (f.restrictPair_apply (plBoundary_subset d A) (plBoundary_subset d B)
      (f.image_plBoundary hA) ⟨x,hx⟩).symm
  obtain ⟨g,hg,_⟩ := PLEquiv.exists_union hA.isCompactPolyhedron' hU.isCompactPolyhedron' f v agree (by
    intro y hy
    let z := f.toHomeomorph.symm ⟨y,hy.1⟩
    have eq : f.toHomeomorph z = ⟨y,hy.1⟩ := f.toHomeomorph.apply_symm_apply _
    have hb := (f.image_plBoundary hA z).1 (eq ▸ iV.le ⟨hy.2,hy.1⟩)
    exact ⟨z,z.2,(iU.ge hb).1,(congrArg Subtype.val eq).symm⟩)
  obtain ⟨G,hG⟩ := PLEquiv.exists_extend_plBoundary hP hQ (g.cast ua ub)
  exact ⟨G,fun x hx => (hG x (sa hx)).trans ((PLEquiv.cast_apply _ _ _ _).trans (hg x hx))⟩

end TopComb.MW.LinearFrame.LML
