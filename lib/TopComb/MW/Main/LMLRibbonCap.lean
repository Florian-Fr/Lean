module

public import TopComb.MW.LML.RibbonCutGeometry
public import TopComb.MW.Main.Unknotting

@[expose] public section

/-!
# Matching one thickened base ball while prescribing the whole ribbon core

Match the given charts on the first full-dimensional ball. Its complementary
ball contains the remaining core as a proper disk, so relative disk unknotting
extends the map while respecting the remaining core pointwise.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.RibbonBaseCut

open Set Metric TauCeti TopComb.MW.LML
local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k p : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S R R' : Set E} (B : RibbonBaseCut k)

/-- Match every point over the first base ball and every zero over the remaining
base disk, in the whole ambient sphere. -/
theorem exists_match_thick (hk : 0 < k) (hp : 3 ≤ p) (hs : IsPLSphere (k+p) S)
    (r : PLEquiv (diskRim k p) R) (s : PLEquiv (diskRim k p) R')
    (hr : R ⊆ S) (ht : R' ⊆ S) :
    ∃ F : PLEquiv S S,
      (∀ z : diskRim k p, z.val.1 ∈ B.main →
        (F.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ : E) = s.toHomeomorph z) ∧
      ∀ x : CubeBd (k+1), let z := zeroOfRim x p
        (F.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ : E) = s.toHomeomorph z := by
  let t := B.thickChart r
  let t' := B.thickChart s
  let f := t.symm.trans t'
  have fv (y : B.main ×ˢ Cube p) : f.toHomeomorph (t.toHomeomorph y) = t'.toHomeomorph y :=
    congrArg t'.toHomeomorph (t.toHomeomorph.symm_apply_apply y)
  have tf (z : diskRim k p) (hm : z.val.1 ∈ B.main) :
      ∃ hz : (r.toHomeomorph z : E) ∈ B.thick r,
        (f.toHomeomorph ⟨r.toHomeomorph z,hz⟩ : E) = s.toHomeomorph z := by
    let y : B.main ×ˢ Cube p := ⟨z,hm,z.2.2⟩
    have hr' := B.thickChart_val r y
    have hs' := B.thickChart_val s y
    have hz : (r.toHomeomorph z : E) ∈ B.thick r := ⟨z,⟨hm,z.2.2⟩,rfl⟩
    exact ⟨hz,(congrArg (fun u : B.thick r => (f.toHomeomorph u : E)) (Subtype.ext hr'.symm)).trans
      ((congrArg Subtype.val (fv y)).trans hs')⟩
  obtain ⟨u,hu⟩ := B.exists_capChart r
  obtain ⟨u',hu'⟩ := B.exists_capChart s
  let g := u.symm.trans u'
  have gv (x : B.cap) : (g.toHomeomorph (u.toHomeomorph x) : E)
      = s.toHomeomorph (zeroOfRim ⟨x,B.cap_sub x.2⟩ p) :=
    (congrArg (fun y => (u'.toHomeomorph y : E)) (u.toHomeomorph.symm_apply_apply x)).trans (hu' x)
  have pr := B.outside_proper r hs hr
  have ps := B.outside_proper s hs ht
  have hc : k+p = (k+p-1)+1 := by omega
  have std := unknotBallStmt_all' k (k+p) (by omega) E _ _ pr
  have std' := unknotBallStmt_all' k (k+p) (by omega) E _ _ ps
  have fr := B.outside_facts r hs hr
  have fs := B.outside_facts s hs ht
  let fbd := f.restrictPair (plBoundary_subset _ _) (plBoundary_subset _ _) (f.image_plBoundary (B.thick_ball r))
  let b := fbd.cast ((congrArg (fun n => plBoundary n (B.outside r S)) hc).symm ▸ fr.2.1.symm)
    ((congrArg (fun n => plBoundary n (B.outside s S)) hc).symm ▸ fs.2.1.symm)
  have bval (y : E) (hy : y ∈ plBoundary ((k+p-1)+1) (B.outside r S)) :
      (b.toHomeomorph ⟨y,hy⟩ : E) = f.toHomeomorph ⟨y,plBoundary_subset _ _ (fr.2.1.le (hc ▸ hy))⟩ :=
    (PLEquiv.cast_apply _ _ _ _).trans (PLEquiv.restrictPair_apply _ _ _ _ _)
  obtain ⟨v,vb,vg⟩ := TopComb.MW.LML.extendBoundaryAndBall hk (by omega) (hc ▸ std) (hc ▸ std') b g (by
    intro y hy hb
    obtain ⟨x,ex⟩ := u.toHomeomorph.surjective ⟨y,hy⟩
    have xy : (u.toHomeomorph x : E) = y := congrArg Subtype.val ex
    have xb := (u.image_plBoundary B.cap_ball x).1 (xy.symm ▸ pr.2.le ⟨hy,hc ▸ hb⟩)
    let z := zeroOfRim (⟨x,B.cap_sub x.2⟩ : CubeBd (k+1)) p
    have rz : (r.toHomeomorph z : E) = y := (hu x).symm.trans xy
    obtain ⟨hz,hf⟩ := tf z (B.meet_cap.ge xb).1
    rw [← ex,gv,bval y hb]
    exact hf.symm.trans (congrArg (fun w : B.thick r => (f.toHomeomorph w : E)) (Subtype.ext rz)))
  have overlap (y : E) (htk : y ∈ B.thick r) (ho : y ∈ B.outside r S) :
      (f.toHomeomorph ⟨y,htk⟩ : E) = v.toHomeomorph ⟨y,ho⟩ := by
    have hy : y ∈ plBoundary ((k+p-1)+1) (B.outside r S) := hc ▸ fr.2.1.ge (fr.2.2.le ⟨ho,htk⟩)
    exact ((vb y hy).trans (bval y hy)).symm
  obtain ⟨w,wt,wo⟩ := PLEquiv.exists_union (B.thick_ball r).isCompactPolyhedron' fr.1.isCompactPolyhedron'
    f v overlap (by
      rintro y ⟨hyt,hyo⟩
      let x := f.toHomeomorph.symm ⟨y,hyt⟩
      have ex : (f.toHomeomorph x : E) = y := congrArg Subtype.val (f.toHomeomorph.apply_symm_apply _)
      have hxb : x.val ∈ plBoundary (k+p) (B.thick r) :=
        (f.image_plBoundary (B.thick_ball r) x).1 (ex.symm ▸ fs.2.2.le ⟨hyo,hyt⟩)
      exact ⟨x,x.2,(fr.2.2.ge hxb).1,ex.symm⟩)
  let F := w.cast (B.outside_cover r hs hr) (B.outside_cover s hs ht)
  have main (z : diskRim k p) (hz : z.val.1 ∈ B.main) :
      (F.toHomeomorph ⟨r.toHomeomorph z,hr (r.toHomeomorph z).2⟩ : E) = s.toHomeomorph z := by
    obtain ⟨hm,he⟩ := tf z hz
    exact (PLEquiv.cast_apply _ _ _ _).trans ((wt _ hm).trans he)
  refine ⟨F,main,fun x => ?_⟩
  rcases B.cover.ge x.2 with hx | hx
  · exact main _ hx
  · let y : B.cap := ⟨x,hx⟩
    let z := zeroOfRim x p
    have hz : (r.toHomeomorph z : E) ∈ B.capDisk r := ⟨y,rfl⟩
    have eq : (⟨r.toHomeomorph z,hz⟩ : B.capDisk r) = u.toHomeomorph y := Subtype.ext (hu y).symm
    exact (PLEquiv.cast_apply _ _ _ _).trans (((wo _ (pr.1.2.2 hz)).trans (vg _ hz)).trans
      ((congrArg (fun h : B.capDisk r => (g.toHomeomorph h : E)) eq).trans (gv y)))

end TopComb.MW.LinearFrame.LML.RibbonBaseCut
