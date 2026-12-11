module

public import TopComb.MW.Main.LMLMeridian
public import TopComb.Unknot.LMLBallPair
public import TopComb.Unknot.BallComplement
public import TopComb.Unknot.ColumnPair

@[expose] public section

/-! # Relative disk moves and extension across one marked ball in the boundary. -/

noncomputable section

namespace TopComb.MW.LML

open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two prescribed parametrizations of proper disks which agree on their boundaries
are interchanged by an ambient PL homeomorphism fixing the entire boundary. -/
theorem exists_match_proper_disks {n l : ℕ} {B X Y : Set E} (hl : 0 < l) (hn : l+3 ≤ n)
    (hX : IsProperBallPair n l B X) (hY : IsProperBallPair n l B Y) (e : PLEquiv X Y)
    (fixed : ∀ x : X, x.val ∈ plBoundary n B → (e.toHomeomorph x).val = x.val) :
    ∃ H : PLEquiv B B, (∀ x : B, x.val ∈ plBoundary n B → H.toHomeomorph x = x) ∧
      ∀ x : X, (H.toHomeomorph ⟨x,hX.1.2.2 x.2⟩ : E) = e.toHomeomorph x := by
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨H,hb,he⟩ := extendBoundaryAndBall hl (by omega)
    (unknotBallStmt_all' _ _ hn E _ _ hX) (unknotBallStmt_all' _ _ hn E _ _ hY)
    (PLEquiv.refl _) e (fun x hx hxb => fixed ⟨x,hx⟩ hxb)
  exact ⟨H,fun x hx => Subtype.ext (hb x hx), fun x => he x x.2⟩

/-- Every PL automorphism of a full-dimensional boundary ball extends over the ambient
ball. Newman's theorem identifies the complement so that Alexander extension applies
twice, retaining every point of the given boundary parametrization. -/
theorem extend_boundary_facet {a : ℕ} {B A : Set E} (hB : IsPLBallE (a+2) B)
    (hA : IsPLBallE (a+1) A) (sub : A ⊆ plBoundary (a+2) B) (f : PLEquiv A A) :
    ∃ H : PLEquiv B B, ∀ x : A,
      (H.toHomeomorph ⟨x,plBoundary_subset _ _ (sub x.2)⟩ : E) = f.toHomeomorph x := by
  let S := plBoundary (a+2) B
  let C := closure (S \ A)
  obtain ⟨hC,bd,inter⟩ := UKCollar.ballComplementStmt (a+1) E S A hB.isPLSphere_plBoundary hA sub
  change IsPLBallE (a+1) C at hC
  change plBoundary (a+1) C = plBoundary (a+1) A at bd
  change C ∩ A = plBoundary (a+1) A at inter
  have uni : A ∪ C = S := by
    refine Subset.antisymm (union_subset sub (closure_minimal sdiff_subset hB.isPLSphere_plBoundary.isCompact.isClosed))
      (fun z hz => ?_)
    by_cases ha : z ∈ A
    · exact Or.inl ha
    · exact Or.inr (subset_closure ⟨hz,ha⟩)
  let fb := f.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) (f.image_plBoundary hA)
  obtain ⟨G,gh⟩ := PLEquiv.exists_extend_plBoundary hC hC (fb.cast bd.symm bd.symm)
  have agree (z : E) (ha : z ∈ A) (hc : z ∈ C) :
      (G.toHomeomorph ⟨z,hc⟩ : E) = f.toHomeomorph ⟨z,ha⟩ := by
    have hb : z ∈ plBoundary (a+1) C := bd.symm ▸ inter.le ⟨hc,ha⟩
    rw [gh _ hb, PLEquiv.cast_apply]
    exact f.restrictPair_apply (plBoundary_subset _ _) (plBoundary_subset _ _) (f.image_plBoundary hA) ⟨z,inter.le ⟨hc,ha⟩⟩
  obtain ⟨b,bf,_⟩ := PLEquiv.exists_union hA.isCompactPolyhedron' hC.isCompactPolyhedron' f G
    (fun z ha hc => (agree z ha hc).symm) (fun y hy => by
      let x := f.toHomeomorph.symm ⟨y,hy.1⟩
      have eq : f.toHomeomorph x = ⟨y,hy.1⟩ := f.toHomeomorph.apply_symm_apply _
      have hb := (f.image_plBoundary hA x).1 (eq ▸ inter.le ⟨hy.2,hy.1⟩)
      exact ⟨x,x.2,(inter.ge hb).1,(congrArg Subtype.val eq).symm⟩)
  obtain ⟨H,h⟩ := PLEquiv.exists_extend_plBoundary hB hB (b.cast uni uni)
  refine ⟨H,fun x => ?_⟩
  rw [h _ (sub x.2), PLEquiv.cast_apply, bf _ x.2]

end TopComb.MW.LML
