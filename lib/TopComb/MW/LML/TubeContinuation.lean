module

public import TopComb.MW.LML.TubeStable

@[expose] public section

/-!
# Normal products on a continued annulus

For the tube construction it suffices to continue the prescribed annulus across
its terminal seam. The time interval may have boundary at its two distant ends.
A transverse normal product on this compact cylinder gives the same marked tube.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

/-- The domain of an annulus and its continuation. -/
def continuedBase (k : ℕ) : Set ((Fin (k+1) → ℝ) × ℝ) := CubeBd (k+1) ×ˢ Icc 0 2

theorem continuedBase_poly (k : ℕ) : IsCompactPolyhedron (continuedBase k) :=
  UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere _) (UKCollar.isCompactPolyhedron_Icc 0 2)

/-- A PL normal product on the image of the continuation, fixing its zero section,
restricts across the seam to the chart used to construct the terminal tube. -/
def AnnulusNormalChart.ofContinuationProduct
    (J : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ)
    (Jpl : IsPiecewiseAffineOn J (continuedBase k)) (Jinj : InjOn J (continuedBase k))
    (Jedge : EqOn J A (CubeBd (k+1) ×ˢ Icc 0 1))
    (B : (Fin nr → ℝ) × (Fin (D.q'-1) → ℝ) → Fin nr → ℝ)
    (Bpl : IsPiecewiseAffineOn B ((J '' continuedBase k) ×ˢ closedBall 0 1))
    (Binj : InjOn B ((J '' continuedBase k) ×ˢ closedBall 0 1))
    (Bmaps : MapsTo B ((J '' continuedBase k) ×ˢ closedBall 0 1) (D.M ∩ ball 0 1))
    (Bzero : ∀ z ∈ J '' continuedBase k, B (z,0) = z) : AnnulusNormalChart D A := by
  let F := Fin (k+1) → ℝ
  let W := Fin (D.q'-1) → ℝ
  let g : AnnulusPoint k (D.q'-1) → F × ℝ := fun p => (p.1,p.2.1)
  let f : AnnulusPoint k (D.q'-1) → (Fin nr → ℝ) × W := fun p => (J (g p),p.2.2)
  let X := annulusBlock k (D.q'-1)
  have h₁ := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F (ℝ × W)).toContinuousAffineMap X
  have h₂ := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ F (ℝ × W)).toContinuousAffineMap X
  have hgm : MapsTo g X (continuedBase k) := fun _ h => ⟨h.1,h.2.1⟩
  have hfm : MapsTo f X ((J '' continuedBase k) ×ˢ closedBall 0 1) :=
    fun p h => ⟨⟨g p,hgm h,rfl⟩,h.2.2⟩
  refine {
    map := B ∘ f
    pl := Bpl.comp ((Jpl.comp (h₁.prodMk (h₂.clm_comp (ContinuousLinearMap.fst ℝ ℝ W))) hgm).prodMk
      (h₂.clm_comp (ContinuousLinearMap.snd ℝ ℝ W))) hfm
    mapsTo := Bmaps.comp hfm
    inj := Binj.comp ?_ hfm
    center := ?_ }
  · rintro ⟨x,t,w⟩ hx ⟨y,s,v⟩ hy h
    obtain ⟨hj,hw⟩ := Prod.mk.inj h
    obtain ⟨hxy,hts⟩ := Prod.mk.inj (Jinj (hgm hx) (hgm hy) hj)
    exact Prod.ext hxy (Prod.ext hts hw)
  · intro x hx t ht
    change B (J (x,t),0) = A (x,t)
    exact (Bzero _ ⟨(x,t),⟨hx,ht.1,ht.2.trans (by norm_num)⟩,rfl⟩).trans (Jedge ⟨hx,ht⟩)

end TopComb.MW.LinearFrame.LML
