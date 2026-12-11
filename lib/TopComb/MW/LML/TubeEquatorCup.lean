module

public import TopComb.MW.LML.TubeEquatorGauge
public import TopComb.MW.LML.RibbonBoundary

@[expose] public section

/-! # A normalized copy of the lower spherical side in the stabilized side -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML.TubeEquator

open Set Metric Filter Topology TauCeti UKCollar
local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "W" => fun k m : ℕ => V (k+1) × V m

variable {k m : ℕ}

private theorem north_image_mark {A : Set (W k m)} {P : Set (W k (m+1))}
    (G : PLEquiv P P) (a : PLEquiv A A) (sub : north '' A ⊆ P)
    (act : ∀ z : A, (G.toHomeomorph ⟨north z.val,sub (mem_image_of_mem _ z.2)⟩).val = north (a.toHomeomorph z).val) :
    G.MapsPair (north '' A) (north '' A) := by
  obtain ⟨e,ev⟩ := northEquiv A
  apply TopComb.MW.LML.mapsPair_of_extends G ((e.symm.trans a).trans e) sub
  intro z hz
  obtain ⟨x,hx⟩ := e.toHomeomorph.surjective ⟨z,hz⟩
  have e' : north x.val=z := (ev x).symm.trans (congrArg Subtype.val hx)
  have g' : (⟨z,sub hz⟩ : P)=⟨north x.val,sub (mem_image_of_mem _ x.2)⟩ := Subtype.ext e'.symm
  change (G.toHomeomorph _).val=(e.toHomeomorph (a.toHomeomorph (e.toHomeomorph.symm ⟨z,hz⟩))).val
  rw [g',act,← hx,Homeomorph.symm_apply_apply,ev]

theorem cup_sub_side {r : ℝ} (hr : r ≤ 1) : cup k m r ⊆ side k m := by
  rintro _ ⟨w,h,rfl⟩
  rcases h with h|h
  · exact face_mem h.1 (mem_closedBall_zero_iff.2 ((mem_sphere_zero_iff_norm.1 h.2).le.trans hr))
  · exact face_mem (sphere_subset_closedBall h.1) (mem_closedBall_zero_iff.2 h.2.2)

/-- After a change fixed on the outer edge, the stabilized side map preserves
both the small cap edge over the full base and its attaching shell on the rim. -/
theorem exists_cup_motion {f : PLEquiv (diskRim k m) (diskRim k m)} (dim : k+2 ≤ m) (codim : 3 ≤ m)
    (zero : ∀ x : CubeBd (k+1), f.toHomeomorph (zeroOfRim x m) = zeroOfRim x m)
    (stable : RimExtends (stabilizeLast f)) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ G : PLEquiv (side k m) (side k m),
      G.MapsPair (cup k m r) (cup k m r) ∧ ∀ x : diskRim k m, x.val.2 ∈ CubeBd m →
        (G.toHomeomorph ⟨north x.val,face_mem (sphere_subset_closedBall x.2.1) x.2.2⟩).val = north (f.toHomeomorph x).val := by
  let C := CubeBd (k+1) ×ˢ CubeBd m
  have csub : C ⊆ diskRim k m := Set.prod_mono_right sphere_subset_closedBall
  have mark := diskRim_maps_side f
  obtain ⟨hp,g,bound,fixed⟩ := exists_fixed_side dim codim zero mark stable
  have ws : wall k m ⊆ side k m := by
    rintro _ ⟨w,hw,rfl⟩
    exact face_mem (sphere_subset_closedBall hw.1) hw.2
  have es : outerEdge k m ⊆ side k m := (image_mono csub).trans ws
  have wf (x : diskRim k m) : (g.toHomeomorph ⟨north x.val,ws (mem_image_of_mem _ x.2)⟩).val = north (f.toHomeomorph x).val := by
    rw [bound _ x.2.1]
    exact congrArg Subtype.val (stabilizeLast_north f x)
  have gm := north_image_mark g f ws wf
  let b := f.restrictPair csub csub mark
  have ga : g.MapsPair (outerEdge k m) (outerEdge k m) := north_image_mark g b es (fun x =>
    (wf ⟨x,csub x.2⟩).trans (congrArg north (f.restrictPair_apply csub csub mark x).symm))
  have hp' : IsCompactPolyhedron (side k m) := isCompactPolyhedron_prod (isCell_closedBall _).isCompactPolyhedron
    (TopComb.MW.L4.isCompactPolyhedron_sphere _)
  have wn : IsCompactPolyhedron (wall k m) := (isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _)
    (isCell_closedBall _).isCompactPolyhedron).image (isPLOn_north _)
  have an : IsCompactPolyhedron (outerEdge k m) := (isCompactPolyhedron_prod (TopComb.MW.L4.isCompactPolyhedron_sphere _)
    (TopComb.MW.L4.isCompactPolyhedron_sphere _)).image (isPLOn_north _)
  have pl : TauCeti.IsPLOn (height (k:=k) (m:=m)) (side k m) :=
    (TopComb.MW.LML.isPLOn_sphereCutHeight m univ).comp (isPLOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (V (k+1)) (V (m+1))).toContinuousAffineMap _) (mapsTo_univ _ _)
  have pe (z : side k m) : height z.val=0 ↔ z.val.2=northPole m := TopComb.MW.LML.sphereCutHeight_zero z.2.2
  have ze (z : side k m) : height (g.toHomeomorph z).val=0 ↔ height z.val=0 := by
    rw [pe,pe]
    constructor
    · intro h
      let y := g.toHomeomorph z
      let w : side k m := ⟨(y.val.1,northPole m),y.2.1,hp⟩
      have eq : g.toHomeomorph w=y := Subtype.ext ((fixed ⟨y.val.1,y.2.1⟩).trans (Prod.ext rfl h.symm))
      exact (congrArg (fun a => a.val.2) (g.toHomeomorph.injective eq)).symm
    · intro h
      let w : side k m := ⟨(z.val.1,northPole m),z.2.1,hp⟩
      have eq : z=w := Subtype.ext (Prod.ext rfl h)
      exact (congrArg (fun a => (g.toHomeomorph a).val.2) eq).trans (congrArg Prod.snd (fixed ⟨z.val.1,z.2.1⟩))
  have one (z : W k (m+1)) (hz : z ∈ outerEdge k m) : height z=1 := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (height_north w).trans (mem_sphere_zero_iff_norm.1 hw.2)
  obtain ⟨r,⟨G,gw,ge,lev⟩,hr⟩ := ((eventually_fix_level hp' wn ws an es g gm ga pl
    (fun z _ => TopComb.MW.LML.sphereCutHeight_nonneg m z.2) ze one).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨r,hr.1,hr.2,G,fun z => ?_,fun x hx => ?_⟩
  · rw [cup_mem_iff hr.2,cup_mem_iff hr.2]
    have hh := lev z
    have hg := gw z
    change _ ↔ _
    grind
  · exact (congrArg Subtype.val (ge _ (mem_image_of_mem north (show x.val ∈ C from ⟨x.2.1,hx⟩)))).trans (wf x)

end TopComb.MW.LinearFrame.LML.TubeEquator
