module

public import TopComb.MW.LML.FixedAngularModel
public import TopComb.MW.Main.LMLTubeOverlap
public import TauCeti.Topology.MetricSpace.Isometry.Basic

@[expose] public section

/-!
# Moving the angular cut inside the original physical overlap

The two angular disk charts have the same boundary parametrization `u ↦ snoc u t`.
Moving the cut to a larger interior height `s` shifts each equator point by
exactly `s-t`. The cap increases by at most that distance, while the main side
shrinks. Thus both normal charts and their original overlap still meet the
entire moved wall with positive angular, longitudinal and transverse margins.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric Filter Topology TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ

theorem angularSide_ball_boundary (k : ℕ) (b : Bool) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    IsPLBallE k (angularSide k t b) ∧ plBoundary k (angularSide k t b) =
      {x ∈ CubeBd (k+1) | angularHeight k x = t} := by
  obtain ⟨e,_,edge⟩ := exists_angularDisk k b ht
  refine ⟨(isPLBall_closedBall k).of_plEquiv e,?_⟩
  ext x
  by_cases h : x ∈ angularSide k t b
  · obtain ⟨u,eu⟩ := e.toHomeomorph.surjective ⟨x,h⟩
    have eq : (e.toHomeomorph u).val=x := congrArg Subtype.val eu
    rw [← eq,e.image_plBoundary (isPLBall_closedBall k),plBoundary_closedBall]
    exact (edge u).symm.trans (and_iff_right (e.toHomeomorph u).2.1).symm
  · apply iff_of_false (fun z => h (plBoundary_subset _ _ z))
    rintro ⟨hx,he⟩
    apply h
    exact ⟨hx,by cases b <;> simp [he]⟩

/-- A closed angular cut with the cap below the literal last-coordinate height. -/
def angularRibbonCut (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) : RibbonBaseCut k := by
  have meet : angularSide k t false ∩ angularSide k t true = {x ∈ CubeBd (k+1) | angularHeight k x=t} := by
    ext x
    exact ⟨fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩,fun h => ⟨⟨h.1,h.2.ge⟩,h.1,h.2.le⟩⟩
  exact {
    main := angularSide k t false
    cap := angularSide k t true
    main_ball := (angularSide_ball_boundary k false ht).1
    cap_ball := (angularSide_ball_boundary k true ht).1
    cover := Subset.antisymm (union_subset (fun _ h => h.1) (fun _ h => h.1)) (fun x hx =>
      (le_total t (angularHeight k x)).elim (fun h => Or.inl ⟨hx,h⟩) (fun h => Or.inr ⟨hx,h⟩))
    meet_main := meet.trans (angularSide_ball_boundary k false ht).2.symm
    meet_cap := meet.trans (angularSide_ball_boundary k true ht).2.symm }

variable {k p : ℕ} {s t : ℝ}

theorem mem_angularRibbon_main {x : V (k+1)} (ht : t ∈ Ioo (-1) 1) :
    x ∈ (angularRibbonCut k ht).main ↔ x ∈ CubeBd (k+1) ∧ t ≤ angularHeight k x := Iff.rfl

theorem mem_angularRibbon_cap {x : V (k+1)} (ht : t ∈ Ioo (-1) 1) :
    x ∈ (angularRibbonCut k ht).cap ↔ x ∈ CubeBd (k+1) ∧ angularHeight k x ≤ t := Iff.rfl

theorem mem_angularRibbon_wall {x : V (k+1)} (ht : t ∈ Ioo (-1) 1) :
    x ∈ (angularRibbonCut k ht).main ∩ (angularRibbonCut k ht).cap ↔ x ∈ CubeBd (k+1) ∧ angularHeight k x=t :=
  ⟨fun h => ⟨h.1.1,le_antisymm h.2.2 h.1.2⟩,fun h => ⟨⟨h.1,h.2.ge⟩,h.1,h.2.le⟩⟩

/-- The full cap and the full main disk have the same parameter on their common boundary. -/
theorem angularRibbonCut_diskCharts (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ∃ (a : PLEquiv (Cube k) (angularRibbonCut k ht).main) (b : PLEquiv (Cube k) (angularRibbonCut k ht).cap),
      ∀ x (hx : x ∈ CubeBd k), (a.toHomeomorph ⟨x,sphere_subset_closedBall hx⟩).val = Fin.snoc x t ∧
        (b.toHomeomorph ⟨x,sphere_subset_closedBall hx⟩).val = Fin.snoc x t := by
  obtain ⟨a,ha,_⟩ := exists_angularDisk k false ht
  obtain ⟨b,hb,_⟩ := exists_angularDisk k true ht
  exact ⟨a,b,fun x hx => ⟨ha _ hx,hb _ hx⟩⟩

/-- Surjectively parametrizes the angular wall in its original coordinates. -/
theorem angularRibbonCut_wallChart (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ∃ e : PLEquiv (CubeBd k) ((angularRibbonCut k ht).main ∩ (angularRibbonCut k ht).cap),
      ∀ x : CubeBd k, (e.toHomeomorph x).val = Fin.snoc x.val t := by
  obtain ⟨b,act,he⟩ := exists_angularDisk k true ht
  have sub : (angularRibbonCut k ht).main ∩ (angularRibbonCut k ht).cap ⊆ angularSide k t true := inter_subset_right
  have bmap : b.MapsPair (CubeBd k) ((angularRibbonCut k ht).main ∩ (angularRibbonCut k ht).cap) := fun x =>
    (mem_angularRibbon_wall ht).trans ((and_iff_right (b.toHomeomorph x).2.1).trans (he x))
  exact ⟨b.restrictPair sphere_subset_closedBall sub bmap,fun x => (b.restrictPair_apply _ _ _ x).trans (act _ x.2)⟩

theorem dist_snoc_levels (u : V k) (s t : ℝ) : dist (Fin.snoc u s : V (k+1)) (Fin.snoc u t) = |s-t| := by
  rw [← (Fin.initLastIsometry ℝ k).dist_eq (Fin.snoc u s) (Fin.snoc u t)]
  simp [Prod.dist_eq,Real.dist_eq]

/-- Project the shifted angular wall to the original wall along its literal vertical line. -/
theorem angularRibbonCut_wall_displacement (ht : t ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1) {x : V (k+1)}
    (hx : x ∈ (angularRibbonCut k hs).main ∩ (angularRibbonCut k hs).cap) :
    ∃ y ∈ (angularRibbonCut k ht).main ∩ (angularRibbonCut k ht).cap, dist x y = |s-t| := by
  obtain ⟨e,act⟩ := angularRibbonCut_wallChart k hs
  obtain ⟨v,hv⟩ := e.toHomeomorph.surjective ⟨x,hx⟩
  have ex : x = Fin.snoc v.val s := (congrArg Subtype.val hv).symm.trans (act v)
  exact ⟨Fin.snoc v.val t,(mem_angularRibbon_wall ht).2 ⟨(snoc_angular_rim ht).2 v.2,Fin.snoc_last _ _⟩,
    ex ▸ dist_snoc_levels v.val s t⟩

theorem angularRibbonCut_main_mono (ht : t ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1) (h : t ≤ s) :
    (angularRibbonCut k hs).main ⊆ (angularRibbonCut k ht).main := fun _ hx => ⟨hx.1,h.trans hx.2⟩

/-- Even the enlarged closed cap stays within the shift distance of the old cap. -/
theorem angularRibbonCut_cap_displacement (ht : t ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1) (h : t ≤ s)
    {x : V (k+1)} (hx : x ∈ (angularRibbonCut k hs).cap) :
    ∃ y ∈ (angularRibbonCut k ht).cap, dist x y ≤ s-t := by
  by_cases inside : angularHeight k x ≤ t
  · exact ⟨x,⟨hx.1,inside⟩,(dist_self x).le.trans (sub_nonneg.2 h)⟩
  have hxt : angularHeight k x ∈ Ioo (-1) 1 := ⟨ht.1.trans (lt_of_not_ge inside),hx.2.trans_lt hs.2⟩
  have eq : (Fin.snoc (Fin.init x) (angularHeight k x) : V (k+1)) = x := Fin.snoc_init_self x
  have hcore := (snoc_angular_rim hxt).1 (eq ▸ hx.1)
  refine ⟨Fin.snoc (Fin.init x) t,⟨(snoc_angular_rim ht).2 hcore,(Fin.snoc_last _ _).le⟩,?_⟩
  calc
    dist x (Fin.snoc (Fin.init x) t) = |angularHeight k x - t| :=
      (congrArg (fun u => dist u (Fin.snoc (Fin.init x) t)) eq.symm).trans (dist_snoc_levels _ _ _)
    _ ≤ s-t := by rw [abs_of_nonneg (sub_nonneg.2 (le_of_not_ge inside))]; exact sub_le_sub_right hx.2 _

/-- A positive amount of a specified relative margin remains after displacing its center. -/
theorem relative_margin_after_shift {E : Type*} [PseudoMetricSpace E] {S U H : Set E} {z : E} {δ ε : ℝ}
    (small : ε < δ) (near : ∃ y ∈ H, dist z y ≤ ε) (margin : cthickening δ H ∩ S ⊆ U) :
    cthickening (δ-ε) ({z} : Set E) ∩ S ⊆ U := by
  obtain ⟨y,hy,hd⟩ := near
  rintro x ⟨hx,hS⟩
  have bound : dist x z ≤ δ-ε := by simpa [cthickening_singleton _ (sub_nonneg.2 small.le)] using hx
  exact margin ⟨mem_cthickening_of_dist_le x y δ H hy ((dist_triangle _ _ _).trans (by linarith)),hS⟩

/-- The shifted angular cut lies strictly inside the domain and target of the
original physical transition, uniformly in angle, time and transverse distance. -/
theorem angularRibbonCut_shiftedWall_margin (ht : t ∈ Ioo (-1) 1) (hs : s ∈ Ioo (-1) 1) {δ : ℝ} (small : |s-t|<δ)
    {U : Set (((V (k+1)) × ℝ) × V p)}
    (margin : cthickening δ ((angularRibbonCut k ht).centralEquator p) ∩ (continuedBase k ×ˢ Cube p) ⊆ U)
    {x : V (k+1)} (hx : x ∈ (angularRibbonCut k hs).main ∩ (angularRibbonCut k hs).cap) :
    closedBall ((x,1),0) (δ-|s-t|) ∩ (continuedBase k ×ˢ Cube p) ⊆ U := by
  obtain ⟨y,hy,hd⟩ := angularRibbonCut_wall_displacement ht hs hx
  have hnear : ∃ z ∈ (angularRibbonCut k ht).centralEquator p, dist ((x,1),0) z ≤ |s-t| := by
    exact ⟨((y,1),0),⟨⟨hy,rfl⟩,rfl⟩,by simp [Prod.dist_eq,hd]⟩
  simpa only [cthickening_singleton _ (sub_nonneg.2 small.le)] using relative_margin_after_shift small hnear margin

end TopComb.MW.LinearFrame.LML
