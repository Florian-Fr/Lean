module

public import TopComb.MW.LML.FixedSplitArc

@[expose] public section

/-!
# The common face of the two leg neighborhoods

At the separating hyperplane the marked spine consists of one point. Comparing
a neighborhood function with the distance to that point identifies its small
sublevels in the hyperplane as balls of codimension one.
-/

noncomputable section
open Set Metric Filter Topology Module TauCeti

namespace TopComb.MW.LinearFrame.LML

variable {n : ℕ}
local notation "Coord" => Fin n → ℝ

/-- The cutting hyperplane clipped to the fixed-sheet parameter cube. -/
def splitPlane (ℓ : Coord →L[ℝ] ℝ) (a : Coord) : Set Coord := Cube n ∩ {z | ℓ z = ℓ a}

theorem eventually_splitPlane_ball (ℓ : Coord →L[ℝ] ℝ) {a : Coord}
    (ha : a ∈ ball 0 1) (hdir : ∃ w, 0 < ℓ w) {ψ : Coord → ℝ}
    (hψ : IsNbhdFn (splitPlane ℓ a) {a} ψ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), IsPLBallE (n-1) {z ∈ splitPlane ℓ a | ψ z ≤ ε} := by
  let M := splitPlane ℓ a
  have hM : IsCompactPolyhedron M := by
    let f := ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ Coord (ℓ a)
    have hfn (z : Coord) : f z = ℓ z - ℓ a := rfl
    have h : {z | f z ≤ 0} ∩ {z | (-f) z ≤ 0} = {z | ℓ z = ℓ a} := by
      ext z
      change f z ≤ 0 ∧ -(f z) ≤ 0 ↔ ℓ z = ℓ a
      rw [neg_nonpos,← le_antisymm_iff,hfn,sub_eq_zero]
    exact ((isCell_closedBall n).inter (h ▸ (isConvexPolyhedron_setOf_le f).inter
      (isConvexPolyhedron_setOf_le (-f)))).isCompactPolyhedron
  let ρ := fun z : Coord => ‖z-a‖
  let sub := ContinuousAffineMap.id ℝ Coord - ContinuousAffineMap.const ℝ Coord a
  have hρ : TauCeti.IsPLOn ρ M := (isPLOn_norm univ).comp (isPLOn_continuousAffineMap sub M) (mapsTo_univ _ _)
  have hzero (z : Coord) (hz : z ∈ M) : ψ z = 0 ↔ ρ z = 0 := by
    rw [hψ.2.2 z hz]
    simp [ρ,sub_eq_zero]
  have he := eventually_exists_sublevel_plEquiv_rel hM hψ.1 hρ hψ.2.1
    (fun z _ => norm_nonneg (z-a)) hzero (V :=fun _ : Empty => (∅:Set Coord))
    (fun i => i.elim) (fun i => i.elim)
  let K := LinearMap.ker ℓ.toLinearMap
  have hne : ℓ.toLinearMap ≠ 0 := by
    obtain ⟨w,hw⟩ := hdir
    intro h
    change 0 < ℓ.toLinearMap w at hw
    simp [h] at hw
  have hdim : finrank ℝ K = n-1 := by
    have h := LinearMap.finrank_range_add_finrank_ker ℓ.toLinearMap
    rw [Module.Dual.range_eq_top_of_ne_zero hne,finrank_top,finrank_self,finrank_fin_fun] at h
    dsimp [K]; omega
  let g := ContinuousAffineMap.const ℝ K a + K.subtypeL.toContinuousAffineMap
  have hg (x : K) : g x = a+(x:Coord) := rfl
  have hgi : Function.Injective g := fun x y h => Subtype.ext (add_left_cancel (show a+(x:Coord) = a+(y:Coord) from h))
  have hsmall : 0 < 1-‖a‖ := sub_pos.2 (mem_ball_zero_iff.1 ha)
  filter_upwards [he, (show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin),
    (eventually_lt_nhds hsmall).filter_mono nhdsWithin_le_nhds] with ε ⟨e,_⟩ hε hδ
  let B := closedBall (0 : K) ε
  have hBp : IsConvexCell B := ⟨(isCell_closedBall_zero (q:=n) ε).1.preimage K.subtypeL.toContinuousAffineMap,
    isCompact_closedBall _ _⟩
  have hint : (0:K) ∈ interior B := by
    rw [show B = _ from rfl,interior_closedBall _ hε.ne']
    exact mem_ball_self hε
  have hspan := hBp.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hint⟩
  have hb := isPLBall_of_isCell hBp ⟨_,interior_subset hint⟩
  rw [← direction_affineSpan,hspan,AffineSubspace.direction_top,finrank_top,hdim] at hb
  have him : g '' B = {z ∈ M | ρ z ≤ ε} := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hu' := mem_closedBall_zero_iff.1 hu
      have hf : ℓ (u:Coord) = 0 := u.2
      have hsz : ‖a + (u:Coord)‖ ≤ 1 := (norm_add_le _ _).trans (by change ‖a‖+‖u‖ ≤ 1; linarith)
      exact ⟨⟨mem_closedBall_zero_iff.2 (hg u ▸ hsz),
        show ℓ (g u) = ℓ a by rw [hg,map_add,hf,add_zero]⟩,by simpa [ρ,hg] using hu'⟩
    · rintro ⟨⟨_,hl⟩,hsz⟩
      have hl' : ℓ z = ℓ a := hl
      let u : K := ⟨z-a,by change ℓ (z-a) = 0; rw [map_sub,hl',sub_self]⟩
      exact ⟨u,mem_closedBall_zero_iff.2 hsz,by rw [hg]; change a+(z-a) = z; abel⟩
  exact (hb.of_plEquiv (PLEquiv.ofInjOn' hBp.isCompactPolyhedron
    (isPLOn_continuousAffineMap g _) hgi.injOn him)).of_plEquiv e.symm

end TopComb.MW.LinearFrame.LML
