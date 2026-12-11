module

public import TopComb.MW.LML.Tube

@[expose] public section

/-!
# Extracting the marked tube from a short normal product

A normal product only around the terminal sphere suffices. Reparametrize
this short interval onto the chart interval, then shrink its tube off the
compact earlier part of the original annulus. This recovers the required
intersection with the entire prescribed annulus and preserves its time
parametrization.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

variable {d ni nr k n : ℕ}
local notation "S" => (Fin (k+1) → ℝ)
local notation "V" => (Fin nr → ℝ)

/-- The terminal annulus strip with its unstabilized unit normal cube. -/
def shortStrip (k n : ℕ) (ρ : ℝ) : Set (AnnulusPoint k n) :=
  CubeBd (k+1) ×ˢ (Icc (1-ρ) (1+ρ) ×ˢ Cube n)

private def shortParam (ρ : ℝ) (p : AnnulusPoint k n) : AnnulusPoint k n :=
  (p.1,1-ρ+ρ*p.2.1,p.2.2)

private theorem shortParam_pl (ρ : ℝ) : IsPiecewiseAffineOn (shortParam (k:=k) (n:=n) ρ) univ := by
  let B := Fin n → ℝ
  have hx := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ S (ℝ×B)).toContinuousAffineMap univ
  have hv := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ S (ℝ×B)).toContinuousAffineMap univ
  have ht := hv.clm_comp (ContinuousLinearMap.fst ℝ ℝ B)
  have hw := hv.clm_comp (ContinuousLinearMap.snd ℝ ℝ B)
  exact hx.prodMk (((isPiecewiseAffineOn_const (1-ρ) univ).add (ht.clm_comp (ρ • ContinuousLinearMap.id ℝ ℝ))).prodMk hw)

private theorem shortParam_inj {ρ : ℝ} (hρ : 0<ρ) : Function.Injective (shortParam (k:=k) (n:=n) ρ) := by
  rintro ⟨x,t,w⟩ ⟨y,s,v⟩ he
  obtain ⟨h₁,h'⟩ := Prod.mk.inj he
  obtain ⟨h₂,h₃⟩ := Prod.mk.inj h'
  exact Prod.ext h₁ (Prod.ext (mul_left_cancel₀ hρ.ne' (add_left_cancel h₂)) h₃)

private theorem shortParam_maps {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MapsTo (shortParam (k:=k) (n:=n) ρ) (annulusBlock k n) (shortStrip k n ρ) := by
  rintro ⟨x,t,w⟩ ⟨hx,ht,hw⟩
  exact ⟨hx,⟨by dsimp [shortParam]; nlinarith [mul_nonneg hρ ht.1],
    by dsimp [shortParam]; nlinarith [mul_le_mul_of_nonneg_left ht.2 hρ]⟩,hw⟩

/-- An embedded PL product over any short terminal strip yields the full
`ExtendedTube` for the original annulus, including its exact image intersection. -/
theorem nonempty_extendedTube_of_shortStrip (D : SurgeryData d ni nr k) {A : S × ℝ → V}
    (hA : IsPiecewiseAffineOn A (CubeBd (k+1) ×ˢ Icc 0 1)) (hi : InjOn A (CubeBd (k+1) ×ˢ Icc 0 1))
    (hu : ∀ x ∈ CubeBd (k+1), A (x,1)=D.u x) (hq : 0 < D.q')
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {B : AnnulusPoint k (D.q'-1) → V}
    (hB : IsPiecewiseAffineOn B (shortStrip k (D.q'-1) ρ))
    (hBi : InjOn B (shortStrip k (D.q'-1) ρ)) (hBm : MapsTo B (shortStrip k (D.q'-1) ρ) (D.M ∩ ball 0 1))
    (hBc : ∀ x ∈ CubeBd (k+1), ∀ t ∈ Icc (1-ρ) 1, B (x,t,0)=A (x,t)) :
    Nonempty (ExtendedTube D A) := by
  let a (p : S×ℝ) := A (p.1,1-ρ+ρ*p.2)
  let N : AnnulusNormalChart D a := {
    map := B ∘ shortParam ρ
    pl := hB.comp ((shortParam_pl _).mono (subset_univ _)) (shortParam_maps hρ.le)
    inj := hBi.comp (shortParam_inj hρ).injOn (shortParam_maps hρ.le)
    mapsTo := hBm.comp (shortParam_maps hρ.le)
    center := fun x hx t ht => hBc x hx _ ⟨by linarith [mul_nonneg hρ.le ht.1],
      by linarith [mul_le_mul_of_nonneg_left ht.2 hρ.le]⟩ }
  let Z := A '' (CubeBd (k+1) ×ˢ Icc 0 (1-ρ))
  have hsub : CubeBd (k+1) ×ˢ Icc 0 (1-ρ) ⊆ CubeBd (k+1) ×ˢ Icc (0:ℝ) 1 :=
    Set.prod_mono_right (Icc_subset_Icc le_rfl (by linarith))
  have hZ : IsClosed Z := ((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn
    (hA.continuousOn.mono hsub) |>.isClosed
  have ha (x : S) : a (x,1)=A (x,1) := by simp [a]
  obtain ⟨T,hT⟩ := N.exists_extendedTube_avoiding hq (fun x hx => (ha x).trans (hu x hx)) hZ (by
    intro x hx
    rw [ha]
    rintro ⟨⟨y,t⟩,hp,he⟩
    have e := hi (hsub hp) (show (x,(1:ℝ)) ∈ CubeBd (k+1) ×ˢ Icc 0 1 from ⟨hx,zero_le_one,le_rfl⟩) he
    have ht : t=1 := congrArg Prod.snd e
    linarith [hp.2.2])
  have hwide : tubeDomain k D.q' ⊆ CubeBd (k+1) ×ˢ (closedBall 0 3 : Set (Fin D.q' → ℝ)) :=
    Set.prod_mono_right (closedBall_subset_closedBall (by norm_num))
  refine ⟨{
    tube := T.tube
    ε := ρ*T.ε
    ε_pos := mul_pos hρ T.ε_pos
    ε_le := (mul_le_of_le_one_left T.ε_pos.le hρ1).trans T.ε_le
    pl := T.pl
    inj := T.inj
    mapsTo := T.mapsTo
    off := T.off
    pl_three := T.pl_three
    inj_three := T.inj_three
    mapsTo_three := T.mapsTo_three
    off_three := T.off_three
    ray := fun x t ht => (T.ray x t ht).trans (congrArg (fun u => A (x.val,u)) (by ring))
    terminal := ?_ }⟩
  have hrep (t : ℝ) : 1-ρ+ρ*((t-(1-ρ))/ρ)=t := by field_simp; ring
  apply Subset.antisymm
  · rintro z ⟨⟨v,hv,hvz⟩,⟨⟨x,t⟩,⟨hx,ht⟩,hzt⟩⟩
    have hta : 1-ρ < t := lt_of_not_ge (fun he => hT _ (hwide hv) ⟨(x,t),⟨hx,ht.1,he⟩,hzt.trans hvz.symm⟩)
    let s := (t-(1-ρ))/ρ
    have hs : s ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hρ.le,(div_le_iff₀ hρ).2 (by linarith [ht.2])⟩
    have has : a (x,s)=A (x,t) := congrArg (fun u => A (x,u)) (hrep t)
    have hz : z ∈ T.tube '' tubeDomain k D.q' ∩ a '' (CubeBd (k+1) ×ˢ Icc 0 1) :=
      ⟨⟨v,hv,hvz⟩,⟨(x,s),⟨hx,hs⟩,has.trans hzt⟩⟩
    rw [T.terminal] at hz
    obtain ⟨⟨x',s'⟩,⟨hx',hs'⟩,he⟩ := hz
    exact ⟨(x',1-ρ+ρ*s'),⟨hx',⟨by nlinarith [mul_le_mul_of_nonneg_left hs'.1 hρ.le],
      by nlinarith [mul_le_mul_of_nonneg_left hs'.2 hρ.le]⟩⟩,he⟩
  · rintro _ ⟨⟨x,t⟩,⟨hx,ht⟩,rfl⟩
    let s := (t-(1-ρ))/ρ
    have hs : s ∈ Icc (1-2*T.ε) 1 := ⟨(le_div_iff₀ hρ).2 (by nlinarith [ht.1]),
      (div_le_iff₀ hρ).2 (by linarith [ht.2])⟩
    have hz : A (x,t) ∈ a '' (CubeBd (k+1) ×ˢ Icc (1-2*T.ε) 1) :=
      ⟨(x,s),⟨hx,hs⟩,congrArg (fun u => A (x,u)) (hrep t)⟩
    rw [← T.terminal] at hz
    refine ⟨hz.1,⟨(x,t),⟨hx,?_,ht.2⟩,rfl⟩⟩
    nlinarith [T.ε_le, mul_le_mul_of_nonneg_left T.ε_le hρ.le,ht.1]

end TopComb.MW.LinearFrame.LML
