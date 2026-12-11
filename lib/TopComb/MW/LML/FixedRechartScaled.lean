module

public import TopComb.MW.LML.FixedRechartOuter
public import TopComb.MW.LML.AssemblyFramingAction
public import TopComb.MW.LML.FixedSheet

@[expose] public section

/-! # Transport of a corrected normalized meridian to the exact fixed-sheet chart -/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti UKCollar

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {k q β : ℕ}

abbrev fixedUnitProduct (k q β : ℕ) := Cube (k+1) ×ˢ (Cube q ×ˢ Cube β)
abbrev fixedWideProduct (k q β : ℕ) := closedBall (0:V (k+1)) 2 ×ˢ (Cube q ×ˢ Cube β)

def rescaleFixed (k q β : ℕ) : PLEquiv (fixedWideProduct k q β) (qBox k q β) := by
  let v (s : ℝ) : QPoint k q β →ₗ[ℝ] QPoint k q β :=
    (LinearMap.id (R:=ℝ) (M:=V (k+1))).prodMap ((s • (LinearMap.id (R:=ℝ) (M:=V q))).prodMap (LinearMap.id (R:=ℝ) (M:=V β)))
  refine PLEquiv.ofInverse (v 2) (v (1/2))
    (isPLOn_continuousAffineMap (v 2).toContinuousLinearMap.toContinuousAffineMap _)
    (isPLOn_continuousAffineMap (v (1/2)).toContinuousLinearMap.toContinuousAffineMap _) ?_ ?_ ?_ ?_
  · intro z h
    refine ⟨mem_closedBall_zero_iff.1 h.1,?_,mem_closedBall_zero_iff.1 h.2.2⟩
    change ‖(2:ℝ) • z.2.1‖ ≤ 2
    rw [norm_smul,Real.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 h.2.1]
  · intro z h
    refine ⟨mem_closedBall_zero_iff.2 h.1,mem_closedBall_zero_iff.2 ?_,mem_closedBall_zero_iff.2 h.2.2⟩
    change ‖(1/2:ℝ) • z.2.1‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [h.2.1]
  · intro z _
    change (z.1,(1/2:ℝ) • (2:ℝ) • z.2.1,z.2.2) = z
    rw [smul_smul];norm_num
  · intro z _
    change (z.1,(2:ℝ) • (1/2:ℝ) • z.2.1,z.2.2) = z
    rw [smul_smul];norm_num

def unitFixedMeridian (β : ℕ) (x : diskRim k q) : fixedUnitProduct k q β :=
  ⟨(x.val.1,x.val.2,0),sphere_subset_closedBall x.2.1,x.2.2,mem_closedBall_self zero_le_one⟩

def scaledFixedMeridian (β : ℕ) (x : diskRim k q) : qBox k q β :=
  (rescaleFixed k q β).toHomeomorph ⟨(unitFixedMeridian β x).val,
    closedBall_subset_closedBall (by norm_num) (unitFixedMeridian β x).2.1,(unitFixedMeridian β x).2.2⟩

theorem scaledFixedMeridian_apply (x : diskRim k q) : (scaledFixedMeridian β x).val =
    (x.val.1,(2:ℝ) • x.val.2,0) := rfl

/-- A corrected inner product automorphism extends to the full radius-two fixed box,
retaining the prescribed normalized meridian at every point. -/
theorem exists_fixedBox_of_inner (f : PLEquiv (diskRim k q) (diskRim k q))
    (H : PLEquiv (fixedUnitProduct k q β) (fixedUnitProduct k q β))
    (wall : H.MapsPair (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)) (CubeBd (k+1) ×ˢ (Cube q ×ˢ Cube β)))
    (action : ∀ x : diskRim k q, H.toHomeomorph (unitFixedMeridian β x) = unitFixedMeridian β (f.toHomeomorph x)) :
    ∃ G : PLEquiv (qBox k q β) (qBox k q β), ∀ x : diskRim k q,
      G.toHomeomorph (scaledFixedMeridian β x) = scaledFixedMeridian β (f.toHomeomorph x) := by
  obtain ⟨wide,hh⟩ := exists_extend_angular_collar (isCompactPolyhedron_prod (isCell_closedBall q).isCompactPolyhedron
    (isCell_closedBall β).isCompactPolyhedron) H wall
  let e := rescaleFixed k q β
  let j (x : fixedUnitProduct k q β) : fixedWideProduct k q β :=
    ⟨x.val,closedBall_subset_closedBall (by norm_num) x.2.1,x.2.2⟩
  have eq (x : diskRim k q) : wide.toHomeomorph (j (unitFixedMeridian β x)) = j (unitFixedMeridian β (f.toHomeomorph x)) :=
    Subtype.ext ((hh _).trans (congrArg Subtype.val (action x)))
  refine ⟨e.symm.trans (wide.trans e),fun x => ?_⟩
  change e.toHomeomorph (wide.toHomeomorph (e.toHomeomorph.symm (e.toHomeomorph _))) = e.toHomeomorph _
  rw [Homeomorph.symm_apply_apply,eq]

/-- With zero extra coordinates the normalized moving-rim action is precisely the
original framing map at radius two. -/
theorem RibbonChange.onDiskRim_zero_formula (b : RibbonChange k q) (x : diskRim k q) :
    let y := (b.onDiskRim 0).toHomeomorph x
    (y.val.1,(2:ℝ) • y.val.2) = b.map (x.val.1,(2:ℝ) • x.val.2) := by
  obtain ⟨hx,hy⟩ := b.onDiskRim_coords (ca:=0) x
  exact Prod.ext hx (congrArg Prod.fst hy)

variable {d ni nr : ℕ} {D : SurgeryData d ni nr k} {A : V (k+1) × ℝ → V nr} {T : ParametrizedTube D A}

/-- Transfer a fixed-box reparametrization to the actual fixed-sheet chart. The new
chart has exactly the original image. -/
theorem FixedChart.exists_rechart_of_boxAction (Q : FixedChart T) (b : RibbonChange k D.q') (ray : b.FixesRay)
    (G : PLEquiv (qBox k D.q' D.β) (qBox k D.q' D.β))
    (action : ∀ x : diskRim k D.q', G.toHomeomorph (scaledFixedMeridian D.β x) =
      scaledFixedMeridian D.β ((b.onDiskRim 0).toHomeomorph x)) :
    ∃ Q' : FixedChart (T.reparametrize b ray), Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β := by
  let X := qBox k D.q' D.β
  have poly : IsCompactPolyhedron X := by
    have h : X = ribbonBox k D.q' D.β 2 := by ext z;simp [X,qBox,ribbonBox]
    rw [h];exact (isCell_ribbonBox _ _ _ _).isCompactPolyhedron
  obtain ⟨a,l,ha,_,m,_,li,_,eq,_⟩ := UKCollar.exists_maps' G
  have inj : InjOn a X := fun x hx y hy hh => (li _ hx).symm.trans ((congrArg l hh).trans (li _ hy))
  have image : a '' X = X := by
    refine Subset.antisymm (image_subset_iff.2 m) (fun x hx => ?_)
    obtain ⟨w,hw⟩ := G.toHomeomorph.surjective ⟨x,hx⟩
    exact ⟨w,w.2,(eq _ w.2).trans (congrArg Subtype.val hw)⟩
  have imageQ : (Q.map ∘ a) '' X = Q.map '' X := by rw [Set.image_comp,image]
  refine ⟨{ map := Q.map ∘ a
            pl := (Q.pl.isPLOn.comp ha m).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional poly.isCompact
            inj := Q.inj.comp inj m
            mapsTo := Q.mapsTo.comp m
            off := fun _ hx => Q.off _ (m hx)
            ribbon := ?_
            trace_eq := imageQ ▸ T.reparametrize_image b ray ▸ Q.trace_eq },imageQ⟩
  intro z hz
  let w := (rimDilation k D.q').toHomeomorph.symm ⟨z,hz⟩
  have ew : (w.val.1,(2:ℝ) • w.val.2) = z := congrArg Subtype.val ((rimDilation k D.q').toHomeomorph.apply_symm_apply ⟨z,hz⟩)
  let y := (b.onDiskRim 0).toHomeomorph w
  have by' : (y.val.1,(2:ℝ) • y.val.2) = b.map z := (b.onDiskRim_zero_formula w).trans (congrArg b.map ew)
  have scaled (x : diskRim k D.q') : (scaledFixedMeridian D.β x).val =
      (x.val.1,(2:ℝ) • x.val.2,0) := rfl
  let e (u : V (k+1) × V D.q') : QPoint k D.q' D.β := (u.1,u.2,0)
  have src : (scaledFixedMeridian D.β w).val = e z := (scaled w).trans (congrArg e ew)
  have dst : (scaledFixedMeridian D.β y).val = e (b.map z) := (scaled y).trans (congrArg e by')
  have act : a (e z) = e (b.map z) := (congrArg a src.symm).trans
    ((eq _ (scaledFixedMeridian D.β w).2).trans ((congrArg Subtype.val (action w)).trans dst))
  exact (congrArg Q.map act).trans (Q.ribbon (b.map z) (b.bij.mapsTo hz))

end TopComb.MW.LinearFrame.LML
