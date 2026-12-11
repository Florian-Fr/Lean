module

public import TopComb.MW.LML.FixedNeighborhood
public import TopComb.MW.LML.Tube
public import TopComb.Unknot.LMLHudsonGauge

@[expose] public section

/-!
# A common angular height for the fixed-sheet spanning disk and ribbon

Parametrize the spanning disk by the prescribed angular coordinates on its
boundary. Every PL height on that disk then extends over the fixed sheet with
exactly those values on each full fiber of the extended tube. This gives
matching cuts on the actual disk and ribbon before a regular level is chosen.
-/

noncomputable section
open Set Metric TauCeti

namespace TopComb.MW.LinearFrame.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr}

/-- A parametrized spanning disk with the original angular coordinates. -/
structure FixedHandleDisk (D : SurgeryData d ni nr k) where
  disk : Set (V nr)
  chart : PLEquiv (Cube (k+1)) disk
  boundary : ∀ x : CubeBd (k+1), (chart.toHomeomorph ⟨x,sphere_subset_closedBall x.2⟩ : V nr) = D.u x
  trace : disk ∩ D.M = D.u '' CubeBd (k+1)
  inside : disk ⊆ ball 0 1
  off : Disjoint ((fun x => (x,(0:V (d-nr)))) '' disk) D.Ξ

theorem exists_fixedHandleDisk (D : SurgeryData d ni nr k) (hm : 2*k+3 ≤ ni+nr-d) :
    Nonempty (FixedHandleDisk D) := by
  obtain ⟨B,hB,hbd,hi,ht,ho⟩ := TopComb.MW.LML.exists_fixedSheetDisk D hm
  let b := PLEquiv.ofInjOn' (L4.isCompactPolyhedron_sphere (k+1)) D.u_pl.isPLOn D.u_inj hbd.symm
  let b' := b.cast (plBoundary_closedBall _).symm rfl
  obtain ⟨g,hg⟩ := PLEquiv.exists_extend_plBoundary (isPLBall_closedBall (k+1)) hB b'
  refine ⟨⟨B,g,fun x => ?_,ht,hi,ho⟩⟩
  have hx : x.val ∈ plBoundary (k+1) (Cube (k+1)) := (plBoundary_closedBall _).symm ▸ x.2
  rw [hg _ hx,PLEquiv.cast_apply]
  exact PLEquiv.ofInjOn'_apply _ _ _ _ _

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem transport_height {P : Set E} {Q : Set F} (e : PLEquiv P Q) {u : E → ℝ} (hu : TauCeti.IsPLOn u P) :
    ∃ f : F → ℝ, TauCeti.IsPLOn f Q ∧ ∀ x : P, f (e.toHomeomorph x) = u x := by
  obtain ⟨_,g,_,hg,_,hge⟩ := e.exists_maps
  have hmap : MapsTo g Q P := fun z hz => (hge ⟨z,hz⟩).symm ▸ (e.toHomeomorph.symm ⟨z,hz⟩).2
  refine ⟨u ∘ g,hu.comp hg hmap,fun x => congrArg u ?_⟩
  exact (hge _).trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply x))

/-- The full normal ribbon at radius three and the spanning disk have exactly
the same angular height on every fiber, including their common zero section. -/
theorem FixedHandleDisk.exists_height (P : FixedHandleDisk D) (T : ExtendedTube D A)
    (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) {u : V (k+1) → ℝ} (hu : TauCeti.IsPLOn u (Cube (k+1))) :
    ∃ f : V nr → ℝ, TauCeti.IsPLOn f (Cube nr) ∧ (∀ x : Cube (k+1), f (P.chart.toHomeomorph x) = u x) ∧
      ∀ z ∈ ribbonDomain k D.q' 3, f (T.tube z) = u z.1 := by
  let R := ribbonDomain k D.q' 3
  have hR : IsCompactPolyhedron R := UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall_zero 3).isCompactPolyhedron
  let e := PLEquiv.ofInjOn hR T.pl_three.isPLOn T.inj_three
  have he (z : R) : (e.toHomeomorph z : V nr) = T.tube z := rfl
  have hR' := e.isCompactPolyhedron hR
  have hP := P.chart.isCompactPolyhedron (isCell_closedBall_zero 1).isCompactPolyhedron
  let pr := ContinuousLinearMap.fst ℝ (V (k+1)) (V D.q')
  have hur : TauCeti.IsPLOn (u ∘ pr) R := hu.comp (isPLOn_continuousAffineMap pr.toContinuousAffineMap R)
    (fun z hz => sphere_subset_closedBall hz.1)
  obtain ⟨h,hh,hc⟩ := transport_height P.chart hu
  obtain ⟨l,hl,hr⟩ := transport_height e hur
  have hr' (z) (hz : z ∈ R) : l (T.tube z) = u z.1 := (he ⟨z,hz⟩) ▸ hr ⟨z,hz⟩
  have centered (x : CubeBd (k+1)) : T.tube (x,0) = D.u x := by
    simpa [hend x x.2] using T.ray x 0 ⟨by norm_num,by norm_num⟩
  have agree : EqOn h l (P.disk ∩ T.tube '' R) := by
    rintro y ⟨hy,⟨z,hz,rfl⟩⟩
    obtain ⟨x,hx,ex⟩ := P.trace.le ⟨hy,(T.mapsTo_three hz).1⟩
    rw [← ex,← P.boundary ⟨x,hx⟩,hc,P.boundary,← centered ⟨x,hx⟩,
      hr' _ ⟨hx,mem_closedBall_self (by norm_num)⟩]
  classical
  let g := P.disk.piecewise h l
  have gd : EqOn g h P.disk := fun _ hz => piecewise_eq_of_mem _ _ _ hz
  have gr : EqOn g l (T.tube '' R) := by
    intro z hz
    by_cases h' : z ∈ P.disk
    · exact (gd h').trans (agree ⟨h',hz⟩)
    · exact piecewise_eq_of_notMem _ _ _ h'
  have sub : P.disk ∪ T.tube '' R ⊆ Cube nr := union_subset (P.inside.trans ball_subset_closedBall)
    (fun _ ⟨z,hz,e'⟩ => e' ▸ ball_subset_closedBall (T.mapsTo_three hz).2)
  obtain ⟨f,hf,heq⟩ := TopComb.MW.LML.exists_pl_extension (isCell_closedBall_zero 1).isCompactPolyhedron
    (hP.union hR') sub (isPLOn_union hP hR' (hh.congr gd) (hl.congr gr))
  exact ⟨f,hf,fun x => (heq (Or.inl (P.chart.toHomeomorph x).2)).trans ((gd (P.chart.toHomeomorph x).2).trans (hc x)),
    fun z hz => (heq (Or.inr (mem_image_of_mem _ hz))).trans ((gr (mem_image_of_mem _ hz)).trans (hr' z hz))⟩

end TopComb.MW.LinearFrame.LML
