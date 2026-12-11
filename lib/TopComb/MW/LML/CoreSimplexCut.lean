module

public import TopComb.MW.LML.BlockSimplex
public import TopComb.MW.LML.GeneralPositionWindow
public import TopComb.MW.LML.RibbonBaseCut
public import TopComb.MW.GenPos.PushOffK.Assemble
public import TopComb.Unknot.BallComplement

@[expose] public section

/-! # Cutting the actual cubical core sphere along one top simplex

A finite geometric triangulation of the core contains a top-dimensional simplex.
Newman's theorem identifies its closed complement and the two intrinsic boundaries.
All other closed simplices stay in that complement, including the proper faces
of the selected simplex.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Geometry TauCeti TopComb

local notation "V" => fun n : ℕ => Fin n → ℝ

private theorem exists_top_core_simplex {k : ℕ} (hk : 0 < k)
    {K : SimplicialComplex ℝ (V (k+1))} (tri : Triangulates K (CubeBd (k+1))) :
    (∀ σ ∈ K.faces, σ.card ≤ k+1) ∧ ∃ τ ∈ K.faces, τ.card = k+1 := by
  classical
  have bound (σ : Finset (V (k+1))) (hs : σ ∈ K.faces) : σ.card ≤ k+1 := by
    have hb := (blockCell_boundary hs).1
    obtain ⟨x,hx⟩ := (K.nonempty_of_mem_faces hs)
    have thin := (dimLE_cubeBd k).mono ((K.convexHull_subset_space hs).trans tri.2.le) le_rfl
    by_contra! h
    exact PushOffK.not_dimLE_of_isPLBall hb (subset_convexHull ℝ _ hx) (thin.mono Subset.rfl (by omega))
  refine ⟨bound,?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_contra! miss
  have small (σ : Finset (V ((j+1)+1))) (hs : σ ∈ K.faces) : σ.card-1 ≤ j := by
    have := bound σ hs
    have := miss σ hs
    omega
  have hd := DimLE.biUnion tri.1 fun σ hs =>
    (TopComb.MW.LML.dimLE_of_isPLBall (blockCell_boundary hs).1).mono Subset.rfl
      (show ((σ.card-1 : ℕ) : ℤ) ≤ j by exact_mod_cast small σ hs)
  have thin : DimLE (CubeBd ((j+1)+1)) j := hd.mono (by
    intro x hx
    obtain ⟨σ,hs,hx⟩ := SimplicialComplex.mem_space_iff.1 (tri.2.ge hx)
    exact mem_biUnion hs hx) le_rfl
  have sphere := (isPLBall_closedBall ((j+1)+1)).isPLSphere_plBoundary
  rw [plBoundary_closedBall] at sphere
  obtain ⟨x,hx,hm⟩ := PushOffK.sphere_exists_notMem sphere thin
  exact hm hx

/-- A split of a positive-dimensional core with one marked top simplex. All the
other simplices of this very triangulation lie on the first side. -/
theorem exists_coreSimplexCut {k : ℕ} (hk : 0 < k) :
    ∃ (B : RibbonBaseCut k) (K : SimplicialComplex ℝ (V (k+1))) (τ : Finset (V (k+1))),
      Triangulates K (CubeBd (k+1)) ∧ τ ∈ K.faces ∧ B.cap = blockCell τ ∧
        ∀ σ ∈ K.faces, σ ≠ τ → blockCell σ ⊆ B.main := by
  classical
  let S := CubeBd (k+1)
  obtain ⟨K,tri,_,_⟩ := (TopComb.MW.L4.isCompactPolyhedron_sphere (k+1)).exists_triangulation
    (ι := Empty) (Y := Empty.elim) (fun e => e.elim) (fun e => e.elim)
    (M := Empty) (F := ℝ) (f := Empty.elim) (fun e => e.elim)
  obtain ⟨bound,τ,hτ,card⟩ := exists_top_core_simplex hk tri
  have dim : τ.card-1 = k := by omega
  obtain ⟨ball,bd⟩ := blockCell_boundary hτ
  rw [dim] at ball bd
  let A := blockCell τ
  let H := closure (S \ A)
  have sub : A ⊆ S := (K.convexHull_subset_space hτ).trans tri.2.le
  have sphere : IsPLSphere k S := by
    have h := (isPLBall_closedBall (k+1)).isPLSphere_plBoundary
    rwa [plBoundary_closedBall] at h
  obtain ⟨hH,bdH,meet⟩ := UKCollar.ballComplementStmt k _ S A sphere ball sub
  have cover : H ∪ A = S := by
    refine Subset.antisymm (union_subset (closure_minimal sdiff_subset sphere.isCompact.isClosed) sub) (fun x hx => ?_)
    by_cases h : x ∈ A
    · exact Or.inr h
    · exact Or.inl (subset_closure ⟨hx,h⟩)
  let B : RibbonBaseCut k := ⟨H,A,hH,ball,cover,meet.trans bdH.symm,meet⟩
  refine ⟨B,K,τ,tri,hτ,rfl,fun σ hs ne x hx => ?_⟩
  by_cases ha : x ∈ A
  · apply fun h => (meet.ge h).1
    apply (bd x).2
    have inter := K.inter_subset_convexHull hτ hs ⟨ha,hx⟩
    have inp : x ∈ blockCell (τ ∩ σ) := by simpa only [blockCell,Finset.coe_inter] using inter
    have hi : (τ ∩ σ).Nonempty := by
      by_contra! empty
      simp [empty,blockCell] at inp
    have ss : τ ∩ σ ⊂ τ := (Finset.inter_subset_left).ssubset_of_ne (by
      intro eq
      have inc : τ ⊆ σ := eq ▸ Finset.inter_subset_right
      exact ne (Finset.eq_of_subset_of_card_le inc ((bound σ hs).trans card.ge)).symm)
    exact ⟨τ ∩ σ,K.down_closed hτ ss.le hi,ss,inp⟩
  · exact subset_closure ⟨tri.2.le (K.convexHull_subset_space hs hx),ha⟩

end TopComb.MW.LinearFrame.LML
