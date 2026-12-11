module

public import TopComb.MW.LML.TubeContinuation
public import TopComb.MW.LML.TubeStableProduct
public import TopComb.MW.LML.SliceChart

@[expose] public section

/-!
# The stabilized normal product in the original slice coordinates

Apply graph straightening to the two stable Euclidean charts. The zero section
of the resulting PL product is exactly the original embedded doubled annulus,
in the original fixed-sheet coordinates, with all extra directions zero.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti

section SliceProduct

variable {E F H : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [FiniteDimensional ℝ H]

/-- Transfer graph straightening through the actual moving-sheet chart and back
to the original fixed-sheet coordinates. -/
theorem exists_stabilizedSliceProduct {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    {X : Set E} (hX : IsCompactPolyhedron X) {U K : Set H} {V : Set F} (C : PLEquiv (X ×ˢ U) V)
    (hK : IsCompact K) (hKU : K ⊆ U) {t₀ : H} (ht₀ : t₀ ∈ K) (J : E → Fin nr → ℝ)
    (hJ : IsPiecewiseAffineOn J X) (hJi : InjOn J X) (hJm : MapsTo J X (D.M ∩ ball 0 1)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ball 0 ε ⊆ D.U ∧
    ∃ B : (E × H) × (Fin ni → ℝ) → ((Fin nr → ℝ) × (Fin (d-nr) → ℝ)) × F,
      IsPiecewiseAffineOn B ((X ×ˢ K) ×ˢ closedBall 0 r) ∧
      InjOn B ((X ×ˢ K) ×ˢ closedBall 0 r) ∧
      MapsTo B ((X ×ˢ K) ×ˢ closedBall 0 r) (((D.M ∩ ball 0 1) ×ˢ ball 0 ε) ×ˢ univ) ∧
      ∀ x ∈ X, B ((x,t₀),0) = ((J x,0),0) := by
  obtain ⟨ε,hε,_,hU,W,hopen,hW,Z,_⟩ := D.exists_stableSliceChart
  obtain ⟨a,b,ha,hb,ham,hbm,hab,hba,_⟩ := UKCollar.exists_maps' Z
  let z (x : E) := (J x, (0 : Fin (d-nr) → ℝ))
  let j := b ∘ z
  have hzpl : IsPiecewiseAffineOn z X := hJ.prodMk (isPiecewiseAffineOn_vconst 0 _)
  have hzm : MapsTo z X ((D.M ∩ ball 0 1) ×ˢ ball 0 ε) :=
    fun _ hx => ⟨hJm hx,mem_ball_self hε⟩
  have hj : IsPiecewiseAffineOn j X := (hb.comp hzpl.isPLOn hzm).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hX.isCompact
  have hji : InjOn j X := by
    intro x hx y hy heq
    have hxy : z x = z y := (hba _ (hzm hx)).symm.trans ((congrArg a heq).trans (hba _ (hzm hy)))
    exact hJi hx hy (congrArg Prod.fst hxy)
  obtain ⟨r,hr,B,hB,hBi,hBm,hBz⟩ := exists_stableGraphProduct hX C hK hKU ht₀ hj hji
    hopen hW (hbm.comp hzm)
  let P : (Fin ni → ℝ) × F → _ := Prod.map a id
  have hP : TauCeti.IsPLOn P (W ×ˢ (univ : Set F)) :=
    ha.prodMap (isPLOn_id _)
  have hPi : InjOn P (W ×ˢ (univ : Set F)) := by
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy h
    obtain ⟨he,huv⟩ := Prod.mk.inj (show (a x,u) = (a y,v) from h)
    exact Prod.ext ((hab _ hx.1).symm.trans ((congrArg b he).trans (hab _ hy.1))) huv
  have hPB := (hP.comp hB.isPLOn hBm).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    ((hX.isCompact.prod hK).prod (isCompact_closedBall _ _))
  refine ⟨r,ε,hr,hε,hU,P ∘ B,hPB,hPi.comp hBi hBm,
    (fun _ hp => ⟨ham (hBm hp).1,mem_univ _⟩), ?_⟩
  intro x hx
  change P (B _) = _
  rw [hBz x hx]
  change (a (b (z x)),0) = _
  rw [hba _ (hzm hx)]

end SliceProduct

/-- A compact interval about the center of the stabilizing chart. -/
def normalInterval : Set ℝ := Icc (1/4) (3/4)

private theorem normalInterval_subset : normalInterval ⊆ Ioo (0:ℝ) 1 := fun _ h =>
  ⟨lt_of_lt_of_le (by norm_num) h.1, lt_of_le_of_lt h.2 (by norm_num)⟩

private theorem half_mem_normalInterval : (1:ℝ)/2 ∈ normalInterval := by
  constructor <;> norm_num

/-- Stabilized normal product of the doubled base in the original slice coordinates.
The normal dimension is `ni+2`, after adding `(d-nr)+(k+3)` directions to the slice. -/
theorem exists_stabilizedNormalProduct {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    (J : (Fin (k+1) → ℝ) × (ℝ × ℝ) → Fin nr → ℝ)
    (hJ : IsPiecewiseAffineOn J (doubleBase k)) (hJi : InjOn J (doubleBase k))
    (hJm : MapsTo J (doubleBase k) (D.M ∩ ball 0 1)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ball 0 ε ⊆ D.U ∧
    ∃ B : (((Fin (k+1) → ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) × (Fin ni → ℝ) →
      ((Fin nr → ℝ) × (Fin (d-nr) → ℝ)) × ((Fin (k+1) → ℝ) × (Fin 2 → ℝ)),
      IsPiecewiseAffineOn B ((doubleBase k ×ˢ (normalInterval ×ˢ normalInterval)) ×ˢ closedBall 0 r) ∧
      InjOn B ((doubleBase k ×ˢ (normalInterval ×ˢ normalInterval)) ×ˢ closedBall 0 r) ∧
      MapsTo B ((doubleBase k ×ˢ (normalInterval ×ˢ normalInterval)) ×ˢ closedBall 0 r)
        (((D.M ∩ ball 0 1) ×ˢ ball 0 ε) ×ˢ univ) ∧
      ∀ x ∈ doubleBase k, B ((x,(1/2,1/2)),0) = ((J x,0),0) :=
  exists_stabilizedSliceProduct (K:=normalInterval ×ˢ normalInterval) (t₀:=((1/2,1/2) : ℝ × ℝ))
    D (doubleBase_poly k) (nonempty_stableDoubleChart k).some
    (isCompact_Icc.prod isCompact_Icc) (Set.prod_mono normalInterval_subset normalInterval_subset)
    ⟨half_mem_normalInterval,half_mem_normalInterval⟩ J hJ hJi hJm

/-- A continued annulus has a realized stabilized normal product. Here the
normal dimension is `ni+1`, after adding `(d-nr)+(k+2)` directions to the slice. -/
theorem exists_stabilizedContinuationProduct {d ni nr k : ℕ} (D : SurgeryData d ni nr k)
    (J : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ)
    (hJ : IsPiecewiseAffineOn J (continuedBase k)) (hJi : InjOn J (continuedBase k))
    (hJm : MapsTo J (continuedBase k) (D.M ∩ ball 0 1)) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ ball 0 ε ⊆ D.U ∧
    ∃ B : (((Fin (k+1) → ℝ) × ℝ) × ℝ) × (Fin ni → ℝ) →
      ((Fin nr → ℝ) × (Fin (d-nr) → ℝ)) × ((Fin (k+1) → ℝ) × ℝ),
      IsPiecewiseAffineOn B ((continuedBase k ×ˢ normalInterval) ×ˢ closedBall 0 r) ∧
      InjOn B ((continuedBase k ×ˢ normalInterval) ×ˢ closedBall 0 r) ∧
      MapsTo B ((continuedBase k ×ˢ normalInterval) ×ˢ closedBall 0 r)
        (((D.M ∩ ball 0 1) ×ˢ ball 0 ε) ×ˢ univ) ∧
      ∀ x ∈ continuedBase k, B ((x,1/2),0) = ((J x,0),0) :=
  exists_stabilizedSliceProduct D (continuedBase_poly k) (nonempty_stableContinuedChart k).some
    isCompact_Icc normalInterval_subset half_mem_normalInterval J hJ hJi hJm

end TopComb.MW.LinearFrame.LML
