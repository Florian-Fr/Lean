module

public import TopComb.MW.LML.FixedSheet
public import TopComb.MW.LML.Tube
public import TopComb.Unknot.BallComplement

@[expose] public section

/-!
# The tube has an open margin in the slice

At a point of the core sphere use a hemisphere parametrized by a cross-polytope.
Its product with the transverse cube gives a ball of the same dimension as the slice.
Invariance of domain gives room around every point of the radius-two ribbon inside
the enlarged tube. For a zero-dimensional core, each of its two points has its own
zero-dimensional chart.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Topology Module

/-- An embedded cross-polytope in the cubical sphere centered at a prescribed point. -/
theorem exists_sphere_patch (k : ℕ) (x : Fin (k+1) → ℝ) (hx : x ∈ CubeBd (k+1)) :
    ∃ f : (Fin k → ℝ) → Fin (k+1) → ℝ, TauCeti.IsPLOn f (crossBall k) ∧ InjOn f (crossBall k) ∧
      MapsTo f (crossBall k) (CubeBd (k+1)) ∧ f 0 = x := by
  cases k with
  | zero =>
    exact ⟨fun _ => x, isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (Fin 0 → ℝ) x) _,
      fun p _ q _ _ => Subsingleton.elim p q, fun _ _ => hx, rfl⟩
  | succ k =>
    obtain ⟨H,e,hH,hx',-⟩ := UKCollar.exists_hemisphere_chart (isPLSphere_sphere (k+1)) hx
    obtain ⟨f,-,hf,-,he,-⟩ := e.exists_maps
    refine ⟨f,hf,?_,?_,?_⟩
    · intro u hu v hv huv
      rw [he ⟨u,hu⟩, he ⟨v,hv⟩] at huv
      exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext huv))
    · intro u hu
      rw [he ⟨u,hu⟩]
      exact hH (e.toHomeomorph _).2
    · exact (he ⟨0, interior_subset (zero_mem_interior_crossBall _)⟩).trans hx'

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

/-- The enlarged image is a neighborhood within the slice at every point of its
open transverse cube. -/
theorem ExtendedTube.mem_nhdsWithin (T : ExtendedTube D A) (hm : 2*k+3 ≤ ni+nr-d)
    {x : Fin (k+1) → ℝ} (hx : x ∈ CubeBd (k+1)) {v : Fin D.q' → ℝ} (hv : v ∈ ball 0 3) :
    T.tube '' ribbonDomain k D.q' 3 ∈ 𝓝[D.M] (T.tube (x,v)) := by
  obtain ⟨f,hf,hinj,hmaps,hfx⟩ := exists_sphere_patch k x hx
  let C := crossBall k ×ˢ closedBall (0 : Fin D.q' → ℝ) 3
  let g : ((Fin k → ℝ) × (Fin D.q' → ℝ)) → (Fin (k+1) → ℝ) × (Fin D.q' → ℝ) :=
    fun p => (f p.1,p.2)
  have hcell : IsConvexCell C := UKCollar.isCell_prod (isCell_crossBall _) (isCell_closedBall_zero _)
  have hint : ((0 : Fin k → ℝ),v) ∈ interior C := by
    rw [show C = _ from rfl, interior_prod_eq, interior_closedBall _ (by norm_num : (3:ℝ) ≠ 0)]
    exact ⟨zero_mem_interior_crossBall k,hv⟩
  have hspan := hcell.1.convex.interior_nonempty_iff_affineSpan_eq_top.1 ⟨_,hint⟩
  have hB := isPLBall_of_isCell hcell ⟨_,interior_subset hint⟩
  rw [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top, finrank_prod,
    finrank_fin_fun, finrank_fin_fun] at hB
  have hd : k+D.q' = ni+nr-d := by dsimp [SurgeryData.q']; omega
  have hg : TauCeti.IsPLOn g C :=
    (hf.comp (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin D.q' → ℝ)).toContinuousAffineMap C)
      fun _ hp => hp.1).prodMk (isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin D.q' → ℝ)).toContinuousAffineMap C)
  have hgmap : MapsTo g C (ribbonDomain k D.q' 3) := fun _ hp => ⟨hmaps hp.1,hp.2⟩
  let e := PLEquiv.ofInjOn hcell.isCompactPolyhedron (T.pl_three.isPLOn.comp hg hgmap)
    (show InjOn (T.tube ∘ g) C from fun u hu v hv h => by
      obtain ⟨hx,hy⟩ := Prod.mk.inj (T.inj_three (hgmap hu) (hgmap hv) h)
      exact Prod.ext (hinj hu.1 hv.1 hx) hy)
  have he (p : C) : (e.toHomeomorph p : Fin nr → ℝ) = T.tube (g p) := rfl
  let z : C := ⟨(0,v),interior_subset hint⟩
  have hz : (e.toHomeomorph z : Fin nr → ℝ) = T.tube (x,v) := by rw [he]; simp [z,g,hfx]
  let B := (T.tube ∘ g) '' C
  have hBb : IsPLBallE (k+D.q') B := hB.of_plEquiv e
  have hb : (e.toHomeomorph z : Fin nr → ℝ) ∉ plBoundary (k+D.q') B := by
    rw [e.image_plBoundary hB, plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) hB hcell.2.isClosed]
    exact fun h => h.2 hint
  have hsub : B ⊆ D.M := fun _ ⟨p,hp,he⟩ => he ▸ (T.mapsTo_three (hgmap hp)).1
  let m := ni+nr-d-1
  have hdim : k+D.q' = m+1 := by dsimp [m]; omega
  have hman : IsPLManifold (m+1) D.M := (hd.symm.trans hdim) ▸ D.M_mfd
  rw [hdim] at hBb hb
  have hnear := UKCollar.mem_nhdsWithin_of_not_mem_plBoundary hman hBb hsub (e.toHomeomorph z).2 hb
  rw [hz] at hnear
  exact Filter.mem_of_superset hnear (fun _ ⟨p,hp,he⟩ => ⟨g p,hgmap hp,he⟩)

end TopComb.MW.LinearFrame.LML
