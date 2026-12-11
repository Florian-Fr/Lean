module

public import TopComb.MW.Main.LMLRibbonBlocks
public import TopComb.MW.Main.LMLBoundaryRibbons
public import TopComb.MW.LML.CoreSimplexCut

@[expose] public section

/-!
# The boundary blocks of the moving disk

Choose one top simplex of the actual base sphere and match every block in its
closed complement. The selected simplex is determined by that complement
and their common boundary. Extend the boundary comparison over the disk.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology Geometry TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P R : Set E}

/-- Compare all small radii with a common finite triangulation. If the two charts
assign an ambient point the two base coordinates `u` and `v`, then those
coordinates belong to exactly the same closed simplices. -/
theorem exists_diskRibbonBlocks (hk : 0 < k) (hp : 3 ≤ p) (G : PLEquiv (Cube (k+1) ×ˢ Cube p) P)
    (s : PLEquiv (diskRim k p) R) (hs : R ⊆ plBoundary (k+1+p) P) :
    ∃ K : SimplicialComplex ℝ (V (k+1)), Triangulates K (CubeBd (k+1)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ F : PLEquiv P P,
        F.MapsPair (ribbonRadius (diskRibbonChart G) t) (ribbonRadius s t) ∧
        (∀ x : CubeBd (k+1), let z := zeroOfRim x p
          (F.toHomeomorph (G.toHomeomorph ⟨z,diskRim_subset z.2⟩) : E) = s.toHomeomorph z) ∧
        ∀ σ ∈ K.faces, ∀ u v : diskRim k p,
          (F.toHomeomorph (G.toHomeomorph ⟨u,diskRim_subset u.2⟩) : E) = s.toHomeomorph v →
          (u.val.1 ∈ blockCell σ ↔ v.val.1 ∈ blockCell σ) := by
  classical
  obtain ⟨B,K,τ,tri,hτ,hcap,hother⟩ := exists_coreSimplexCut hk
  let r := diskRibbonChart G
  let S := plBoundary (k+1+p) P
  let : Finite K.faces := tri.1.to_subtype
  let marks : Option K.faces → Set (V (k+1))
    | none => B.main
    | some σ => blockCell σ.val ∩ B.main
  have cm (i) : IsCompactPolyhedron (marks i) := by
    cases i with
    | none => exact B.main_ball.isCompactPolyhedron'
    | some σ => exact (isCompactPolyhedron_convexHull_finset σ.val).inter B.main_ball.isCompactPolyhedron'
  have bm (i) : marks i ⊆ B.main := by
    cases i with
    | none => exact Subset.rfl
    | some σ => exact inter_subset_right
  have hP := (cupProduct_ball (k := k) (q := p) (ca := 0)).of_plEquiv G
  have hd : k+1+p = k+p+1 := by omega
  have hS : IsPLSphere (k+p) S := by
    change IsPLSphere (k+p) (plBoundary (k+1+p) P)
    rw [hd]
    exact (hd ▸ hP : IsPLBallE (k+p+1) P).isPLSphere_plBoundary
  have hr : diskRibbonImage G ⊆ S := diskRibbonImage_subset_boundary G
  refine ⟨K,tri,?_⟩
  filter_upwards [B.eventually_match_blocks hk hp hS r s hr hs marks cm bm] with t ⟨e,er,em,ez⟩
  let b := e.cast (congrArg (fun n => plBoundary n P) hd) (congrArg (fun n => plBoundary n P) hd)
  obtain ⟨F,Fb'⟩ := PLEquiv.exists_extend_plBoundary (hd ▸ hP : IsPLBallE (k+p+1) P) (hd ▸ hP) b
  have Fb (x : E) (hx : x ∈ S) : (F.toHomeomorph ⟨x,plBoundary_subset _ _ hx⟩ : E) = e.toHomeomorph ⟨x,hx⟩ :=
    (Fb' x (hd ▸ hx)).trans (PLEquiv.cast_apply _ _ _ _)
  have fv (z : diskRim k p) :
      (F.toHomeomorph (G.toHomeomorph ⟨z,diskRim_subset z.2⟩) : E) = e.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ := by
    have eq := diskRibbonChart_apply G z
    exact (congrArg (fun y : P => (F.toHomeomorph y : E)) (Subtype.ext eq.symm)).trans
      (Fb (r.toHomeomorph z) (hr (r.toHomeomorph z).2))
  refine ⟨F,?_,fun x => (fv _).trans (ez x),fun σ hσ u v eq => ?_⟩
  · intro y
    by_cases hy : y.val ∈ S
    · rw [Fb _ hy]
      exact er ⟨y,hy⟩
    · exact iff_of_false (fun h => hy ((F.image_plBoundary hP y).1 (hs ((ribbonRadius_subset s t) h))))
        (fun h => hy (hr ((ribbonRadius_subset r t) h)))
  · have eu : (e.toHomeomorph ⟨r.toHomeomorph u,hr (r.toHomeomorph u).2⟩ : E) = s.toHomeomorph v :=
      (fv u).symm.trans eq
    have test (i) : u.val.1 ∈ marks i ↔ v.val.1 ∈ marks i := by
      rw [← ribbonBlock_apply r, ← ribbonBlock_apply s, ← eu]
      exact (em i ⟨r.toHomeomorph u,hr (r.toHomeomorph u).2⟩).symm
    have main : u.val.1 ∈ B.main ↔ v.val.1 ∈ B.main := test none
    have subset : (u.val.1 ∈ blockCell σ ∧ u.val.1 ∈ B.main) ↔
        v.val.1 ∈ blockCell σ ∧ v.val.1 ∈ B.main := test (some ⟨σ,hσ⟩)
    by_cases h : σ = τ
    · subst σ
      rw [← hcap] at subset ⊢
      have uc := B.cover.ge u.2.1
      have vc := B.cover.ge v.2.1
      change _ ∨ _ at uc vc
      tauto
    · exact ⟨fun hu => (subset.1 ⟨hu,hother σ hσ h hu⟩).1,fun hv => (subset.2 ⟨hv,hother σ hσ h hv⟩).1⟩

end TopComb.MW.LinearFrame.LML
