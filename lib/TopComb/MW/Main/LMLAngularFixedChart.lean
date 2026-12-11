module

public import TopComb.MW.Main.LMLAngularRibbon
public import TopComb.MW.LML.FixedAngularBox

@[expose] public section

/-!
# The positive-dimensional fixed-chart induction step

A lower-dimensional standard box chart on the dividing wall extends over the
whole exterior collar. Restricting the result to radius two gives the fixed
chart used by the local-model construction.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a k q β : ℕ} {r t : ℝ} {B : Set E} {ψ : E → ℝ}
  {f : V ((k+1)+1) × V q → E}

/-- The full fixed-sheet box is determined up to parametrized ambient equivalence
by the chart on its lower-rank wall, provided the ambient cut is by balls. -/
theorem exists_angularBoxExtension (hd : (k+1)+1+(q+β) = a+2) (hr : 0 < r) (ht : t ∈ Ioo (-1) 1)
    (hq : 2 ≤ q) (hc : k+1+q+k+3 ≤ a+2) (hB : IsPLBallE (a+2) B)
    (hf : IsProperRibbon (k+1) q (a+2) r B f) (G : LevelCutGeometry (a+1) B ψ t)
    (height : ∀ z ∈ ribbonDomain (k+1) q r, ψ (f z) = angularHeight (k+1) z.1)
    (v : PLEquiv (ribbonBox k q β r) (cutLevel B ψ t))
    (hv : ∀ z (hz : z ∈ ribbonDomain k q r),
      (v.toHomeomorph ⟨ribbonInclusion k q β z,(isProperRibbon_inclusion k q β hr).mapsTo hz⟩ : E) =
        f (equatorialParameter k q t z)) :
    ∃ H : PLEquiv (ribbonBox (k+1) q β r) B,
      ∀ z (hz : z ∈ ribbonDomain (k+1) q r),
        (H.toHomeomorph ⟨ribbonInclusion (k+1) q β z,(isProperRibbon_inclusion (k+1) q β hr).mapsTo hz⟩ : E) = f z := by
  have hd' : k+1+(q+β) = a+1 := by omega
  have gm := angularBoxCut k q β hr ht
  rw [hd'] at gm
  obtain ⟨e,he⟩ := exists_angularBoxWall k q β (r := r) ht
  let w := e.symm.trans v
  have m := isProperRibbon_inclusion (k+1) q β hr
  have b := isPLBall_ribbonBox (k+1) q β hr
  rw [hd] at m b
  have mheight (z) (_ : z ∈ ribbonDomain (k+1) q r) :
      boxAngularHeight k q β (ribbonInclusion (k+1) q β z) = angularHeight (k+1) z.1 := rfl
  have wall (z) (hz : z ∈ ribbonDomain k q r) :
      (w.toHomeomorph ⟨ribbonInclusion (k+1) q β (equatorialParameter k q t z),
        (m.on_angularWall ht gm mheight).mapsTo hz⟩ : E) = f (equatorialParameter k q t z) := by
    let x : ribbonBox k q β r := ⟨ribbonInclusion k q β z,(isProperRibbon_inclusion k q β hr).mapsTo hz⟩
    have eq : (⟨ribbonInclusion (k+1) q β (equatorialParameter k q t z),
        (m.on_angularWall ht gm mheight).mapsTo hz⟩ :
        cutLevel (ribbonBox (k+1) q β r) (boxAngularHeight k q β) t) = e.toHomeomorph x :=
      Subtype.ext (he x).symm
    change (v.toHomeomorph (e.toHomeomorph.symm _) : E) = _
    rw [eq,Homeomorph.symm_apply_apply]
    exact hv z hz
  obtain ⟨H,-,h⟩ := exists_extend_angularRibbons m hf hr ht hq hc b hB gm G mheight height w wall
  exact ⟨H,h⟩

/-- Restriction of a pointwise equivalence of the exterior ribbon boxes gives the
fixed chart required at the original radius two. -/
theorem CollaredTube.fixedChart_of_boxEquivalence {k d ni nr : ℕ} {D : SurgeryData d ni nr k}
    {A : V (k+1) × ℝ → V nr} {T : ParametrizedTube D A} (C : CollaredTube T)
    (e : PLEquiv (ribbonBox k D.q' D.β C.radius) C.ballSet)
    (he : ∀ z (hz : z ∈ ribbonDomain k D.q' C.radius),
      (e.toHomeomorph ⟨ribbonInclusion k D.q' D.β z,(isProperRibbon_inclusion k D.q' D.β
        (lt_trans (by norm_num : (0:ℝ)<2) C.two_lt)).mapsTo hz⟩ : V nr) = C.wide z) : Nonempty (FixedChart T) := by
  have hr : 0 < C.radius := lt_trans (by norm_num : (0:ℝ)<2) C.two_lt
  obtain ⟨g,-,hpl,-,gv,-⟩ := e.exists_maps
  apply C.exists_fixedChart_of_box g (hpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional (isCell_ribbonBox _ _ _ _).2)
  · intro x hx y hy eq
    rw [gv ⟨x,hx⟩,gv ⟨y,hy⟩] at eq
    exact congrArg Subtype.val (e.toHomeomorph.injective (Subtype.ext eq))
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [gv ⟨x,hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      let x := e.toHomeomorph.symm ⟨y,hy⟩
      exact ⟨x,x.2,(gv x).trans (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply _))⟩
  · intro x hx
    let z : ribbonBox k D.q' D.β C.radius := ⟨ribbonInclusion k D.q' D.β x,
      (isProperRibbon_inclusion k D.q' D.β hr).mapsTo hx⟩
    exact (gv z).trans (he x hx)

variable {d ni nr : ℕ} {D : SurgeryData d ni nr (k+1)}
  {A : V ((k+1)+1) × ℝ → V nr} {T : ParametrizedTube D A}

/-- In the surgery dimensions, the angular cut and its lower-rank box chart
supply an actual fixed chart for the original parametrized tube. -/
theorem CollaredTube.fixedChart_of_angularWall (C : CollaredTube T) (hm : 2*(k+1)+3 ≤ ni+nr-d)
    {h : V nr → ℝ} {t : ℝ} (ht : t ∈ Ioo (-1) 1)
    (G : LevelCutGeometry (nr-1) C.ballSet h t)
    (height : ∀ z ∈ ribbonDomain (k+1) D.q' C.radius, h (C.wide z) = angularHeight (k+1) z.1)
    (v : PLEquiv (ribbonBox k D.q' D.β C.radius) (cutLevel C.ballSet h t))
    (hv : ∀ z (hz : z ∈ ribbonDomain k D.q' C.radius),
      (v.toHomeomorph ⟨ribbonInclusion k D.q' D.β z,(isProperRibbon_inclusion k D.q' D.β
        (lt_trans (by norm_num : (0:ℝ)<2) C.two_lt)).mapsTo hz⟩ : V nr) =
        C.wide (equatorialParameter k D.q' t z)) : Nonempty (FixedChart T) := by
  have hr : 0 < C.radius := lt_trans (by norm_num : (0:ℝ) < 2) C.two_lt
  have hc := fixedRibbon_range D
  have hd := fixedBox_dim D
  have hq : 2 ≤ D.q' := by dsimp [SurgeryData.q']; omega
  have ne : nr-2+2 = nr := by omega
  have G' : LevelCutGeometry ((nr-2)+1) C.ballSet h t := by rwa [show nr-2+1 = nr-1 by omega]
  obtain ⟨e, he⟩ := exists_angularBoxExtension (a := nr-2) (hd.trans ne.symm) hr ht hq (by omega)
    (ne.symm ▸ C.isBall) (ne.symm ▸ C.proper) G' height v hv
  exact C.fixedChart_of_boxEquivalence e he

end TopComb.MW.LinearFrame.LML
