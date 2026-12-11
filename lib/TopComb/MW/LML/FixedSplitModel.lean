module

public import TopComb.MW.LML.FixedSplitRibbon
public import TopComb.MW.LML.CupPair
public import TopComb.MW.LinearFrame.Cap.PLTools

@[expose] public section

/-! # The two marked half-boxes in the zero-core model -/

noncomputable section
open Set Metric Topology TauCeti Module

namespace TopComb.MW.LinearFrame.LML

variable {q β : ℕ} {r : ℝ}

private theorem norm_fin_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  have e : x = (fun _ : Fin 1 => x 0) := funext fun i => congrArg x (Subsingleton.elim _ _)
  calc ‖x‖ = ‖(fun _ : Fin 1 => x 0)‖ := congrArg norm e
       _ = _ := by rw [pi_norm_const,Real.norm_eq_abs]

private theorem interval_mem (x c : Fin 1 → ℝ) (s : ℝ) :
    x ∈ closedBall c s ↔ -s ≤ x 0 - c 0 ∧ x 0 - c 0 ≤ s := by
  rw [mem_closedBall,dist_eq_norm,norm_fin_one,Pi.sub_apply,abs_le]

private theorem center_cell (w : Fin 1 → ℝ) : IsConvexCell (closedBall w 1) := by
  let a := ContinuousAffineMap.id ℝ (Fin 1 → ℝ) - ContinuousAffineMap.const ℝ _ w
  have eq : a ⁻¹' closedBall 0 1 = closedBall w 1 := by
    ext x
    exact mem_closedBall_zero_iff.trans (by rw [mem_closedBall,dist_eq_norm]; rfl)
  exact ⟨eq ▸ (isCell_closedBall 1).1.preimage a,isCompact_closedBall _ _⟩

/-- At each pole the corresponding half-box has longitudinal radius one about that pole. -/
def modelSplitHalf (q β : ℕ) (r : ℝ) (b : Bool) : Set (QPoint 0 q β) :=
  closedBall (ZeroSphere.pole b) 1 ×ˢ (closedBall 0 r ×ˢ Cube β)

private theorem modelSplitHalf_cover :
    modelSplitHalf q β r false ∪ modelSplitHalf q β r true = ribbonBox 0 q β r := by
  ext x
  let S := closedBall (0 : Fin q → ℝ) r ×ˢ Cube β
  change (x.1 ∈ closedBall (ZeroSphere.pole false) 1 ∧ x.2 ∈ S) ∨
    (x.1 ∈ closedBall (ZeroSphere.pole true) 1 ∧ x.2 ∈ S) ↔
      (x.1 ∈ closedBall (0 : Fin 1 → ℝ) 2 ∧ x.2 ∈ S)
  rw [interval_mem x.1 (ZeroSphere.pole false),interval_mem x.1 (ZeroSphere.pole true),interval_mem x.1 0]
  simp only [ZeroSphere.pole,Bool.false_eq_true,ite_false,ite_true,Pi.zero_apply,sub_zero]
  constructor
  · rintro (⟨⟨h,h'⟩,s⟩|⟨⟨h,h'⟩,s⟩) <;> exact ⟨⟨by linarith,by linarith⟩,s⟩
  · rintro ⟨⟨h,h'⟩,s⟩
    by_cases hh : x.1 0 ≤ 0
    · exact Or.inl ⟨⟨by linarith,by linarith⟩,s⟩
    · exact Or.inr ⟨⟨by linarith,by linarith⟩,s⟩

theorem modelSplitHalf_inter :
    modelSplitHalf q β r false ∩ modelSplitHalf q β r true =
      ({0} : Set (Fin 1 → ℝ)) ×ˢ (closedBall 0 r ×ˢ Cube β) := by
  ext x
  simp only [modelSplitHalf,mem_inter_iff,mem_prod,mem_singleton_iff,mem_closedBall,dist_eq_norm,
    norm_fin_one,Pi.sub_apply,ZeroSphere.pole,Bool.false_eq_true,ite_false,ite_true,abs_le]
  constructor
  · rintro ⟨⟨⟨_,h⟩,s⟩,⟨h',_⟩,_⟩
    exact ⟨funext fun i => by rw [Subsingleton.elim i 0]; change x.1 0 = 0; linarith,s⟩
  · rintro ⟨e,s⟩
    rw [e]
    exact ⟨⟨by norm_num,s⟩,by norm_num,s⟩

/-- The standard ribbon in its full fixed-sheet box admits a marked disk on either side of x=0. -/
theorem exists_modelDividedRibbon_with_halves (q β : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ L : DividedRibbon (1+(q+β)) q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β),
      L.half = modelSplitHalf q β r := by
  let X := closedBall (0 : Fin q → ℝ) r ×ˢ Cube β
  let H := modelSplitHalf q β r
  have ix : interior X = ball 0 r ×ˢ ball 0 1 := by
    rw [show X = _ from rfl,interior_prod_eq,interior_closedBall _ hr.ne',Cube,interior_closedBall _ one_ne_zero]
  have ic (b : Bool) : interior (H b) = ball (ZeroSphere.pole b) 1 ×ˢ (ball 0 r ×ˢ ball 0 1) := by
    change interior (closedBall (ZeroSphere.pole b) 1 ×ˢ X) = _
    rw [interior_prod_eq,interior_closedBall _ one_ne_zero,ix]
  have xc : IsConvexCell X := UKCollar.isCell_prod (isCell_closedBall_zero _) (isCell_closedBall _)
  have hxd : IsPLBallE (q+β) X := ball_fullCell xc ⟨0,ix ▸ ⟨mem_ball_self hr,mem_ball_self one_pos⟩⟩ (by simp [finrank_prod])
  have hH (b : Bool) : IsPLBallE (1+(q+β)) (H b) :=
    ball_fullCell (UKCollar.isCell_prod (center_cell _) xc) ⟨(ZeroSphere.pole b,0),
      ic b ▸ ⟨mem_ball_self one_pos,mem_ball_self hr,mem_ball_self one_pos⟩⟩ (by simp [finrank_prod])
  let F := ({0} : Set (Fin 1 → ℝ)) ×ˢ X
  have hface : H false ∩ H true = F := modelSplitHalf_inter
  let faceMap (y : (Fin q → ℝ) × (Fin β → ℝ)) : QPoint 0 q β := (0,y)
  have hfp : TauCeti.IsPLOn faceMap X := (Cap.isPLOn_const 0 X).prodMk (isPLOn_id X)
  let ef : PLEquiv X F := PLEquiv.ofInjOn' xc.isCompactPolyhedron
    hfp (fun _ _ _ _ e => congrArg Prod.snd e) (by
      ext z
      exact ⟨fun ⟨x,hx,he⟩ => he ▸ ⟨rfl,hx⟩,fun ⟨hx,hy⟩ => ⟨z.2,hy,Prod.ext hx.symm rfl⟩⟩)
  let f (b : Bool) (y : Fin q → ℝ) : QPoint 0 q β := (ZeroSphere.pole b,r • y,0)
  let M (b : Bool) := f b '' Cube q
  have fpl (b : Bool) : TauCeti.IsPLOn (f b) (Cube q) := (Cap.isPLOn_const _ _).prodMk
    ((isPLOn_continuousAffineMap (r • ContinuousAffineMap.id ℝ (Fin q → ℝ)) _).prodMk (Cap.isPLOn_const 0 _))
  let e (b : Bool) : PLEquiv (Cube q) (M b) := PLEquiv.ofInjOn' (isCell_closedBall _).isCompactPolyhedron
    (fpl b) (fun _ _ _ _ hh => smul_right_injective (Fin q → ℝ) hr.ne' (congrArg (fun x : QPoint 0 q β => x.2.1) hh)) rfl
  have he (b : Bool) (y : Cube q) : ((e b).toHomeomorph y : QPoint 0 q β) = f b y :=
    PLEquiv.ofInjOn'_apply _ _ _ _ _
  have hmaps (b : Bool) (y : Fin q → ℝ) (hy : y ∈ Cube q) : f b y ∈ H b := by
    refine ⟨mem_closedBall_self zero_le_one,mem_closedBall_zero_iff.2 ?_,mem_closedBall_self zero_le_one⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hr.le
  have hb (b : Bool) (y : Cube q) : ((e b).toHomeomorph y : QPoint 0 q β) ∈ plBoundary (1+(q+β)) (H b) ↔
      y.val ∈ CubeBd q := by
    have hc := (hH b).isCompactPolyhedron'.isClosed
    rw [he,plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) (hH b) hc,hc.frontier_eq,ic]
    simp only [mem_sdiff,hmaps _ _ y.2,true_and,mem_prod,f,mem_ball_self one_pos,and_true,
      mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr,not_lt,mem_sphere_zero_iff_norm]
    have hh := mem_closedBall_zero_iff.1 y.2
    constructor <;> intro h <;> nlinarith
  refine ⟨⟨H,M,e,modelSplitHalf_cover,?_,?_,?_,?_,he⟩,rfl⟩
  · intro b
    refine ⟨⟨hH b,(isPLBall_closedBall _).of_plEquiv (e b),?_⟩,?_⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact hmaps b y hy
    · rw [(e b).plBoundary_target (isPLBall_closedBall _),plBoundary_closedBall]
      ext z
      constructor
      · rintro ⟨hz,hz'⟩
        let y := (e b).toHomeomorph.symm ⟨z,hz⟩
        have yval : ((e b).toHomeomorph y : QPoint 0 q β) = z := congrArg Subtype.val ((e b).toHomeomorph.apply_symm_apply _)
        exact ⟨y,(hb b y).1 (yval ▸ hz'),yval.symm⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨((e b).toHomeomorph y).2,(hb b y).2 hy⟩
  · rw [hface,show 1+(q+β)-1=q+β by omega]
    exact hxd.of_plEquiv ef
  · intro b z hz
    have hz' : z.1 = 0 := (hface ▸ hz : z ∈ F).1
    have hc := (hH b).isCompactPolyhedron'.isClosed
    rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) (hH b) hc,hc.frontier_eq,ic]
    refine ⟨by cases b <;> first | exact hz.1 | exact hz.2,fun hi => ?_⟩
    have hh := hi.1
    rw [hz',mem_ball,dist_zero_left,mem_sphere_zero_iff_norm.1 (ZeroSphere.pole_mem b)] at hh
    exact (lt_irrefl (1:ℝ)) hh
  · intro b
    rw [hface]
    refine disjoint_left.2 fun {z} hz hm => ?_
    obtain ⟨y,hy,rfl⟩ := hm
    have hh : ZeroSphere.pole b = 0 := hz.1
    have e' := mem_sphere_zero_iff_norm.1 (ZeroSphere.pole_mem b)
    simp [hh] at e'

theorem exists_modelDividedRibbon (q β : ℕ) {r : ℝ} (hr : 0 < r) :
    Nonempty (DividedRibbon (1+(q+β)) q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β)) := by
  obtain ⟨L,_⟩ := exists_modelDividedRibbon_with_halves q β hr
  exact ⟨L⟩

end TopComb.MW.LinearFrame.LML
