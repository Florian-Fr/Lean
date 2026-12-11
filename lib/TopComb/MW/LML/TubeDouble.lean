module

public import TopComb.MW.LML.Tube
public import TopComb.MW.PLB.Support
public import TopComb.Unknot.CollarPush

@[expose] public section

/-!
# Doubling the prescribed annulus

Use the boundary of a square for the time circle. The bottom edge is the given
annulus, and the right edge continues past its terminal corner. Folding the square
back to the bottom edge gives the input to relative general position. Once this map
has been embedded relative to the bottom edge, a realized normal product of its
image restricts to a normal chart across the seam.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
variable {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ}

/-- The PL circle used to double time. -/
abbrev timeCircle : Set (ℝ × ℝ) := sphere 0 1

/-- The bottom edge uses the original time in its original direction. -/
def timeEdge (t : ℝ) : ℝ × ℝ := (2*t-1,-1)

/-- An arc of the doubled circle. Times in `[1,2]` run up the right edge. -/
def timeArc (t : ℝ) : ℝ × ℝ := (min 1 (2*t-1), max (-1) (2*t-3))

/-- The base of the normal block bundle. -/
def doubleBase (k : ℕ) : Set ((Fin (k+1) → ℝ) × (ℝ × ℝ)) :=
  CubeBd (k+1) ×ˢ timeCircle

/-- The part on which relative general position must preserve the parametrization. -/
def fixedHalf (k : ℕ) : Set ((Fin (k+1) → ℝ) × (ℝ × ℝ)) :=
  CubeBd (k+1) ×ˢ (Icc (-1:ℝ) 1 ×ˢ {-1})

/-- Fold the time circle onto the original interval. -/
def foldTime (p : (Fin (k+1) → ℝ) × (ℝ × ℝ)) : (Fin (k+1) → ℝ) × ℝ :=
  (p.1,(p.2.1+1)/2)

theorem timeArc_eq_edge {t : ℝ} (ht : t ≤ 1) : timeArc t = timeEdge t := by
  simp only [timeArc, timeEdge, min_eq_right (by linarith : 2*t-1 ≤ 1),
    max_eq_left (by linarith : 2*t-3 ≤ -1)]

theorem timeArc_mem {t : ℝ} (ht : t ∈ Icc 0 2) : timeArc t ∈ timeCircle := by
  obtain ⟨h0,h2⟩ := ht
  rw [mem_sphere_zero_iff_norm, Prod.norm_def]
  simp only [timeArc, Real.norm_eq_abs, abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

theorem timeArc_injective : Function.Injective timeArc := by
  have h (t : ℝ) : (timeArc t).1 + (timeArc t).2 = 2*t-2 := by
    simp only [timeArc, max_def, min_def]
    split_ifs <;> linarith
  intro s t heq
  have := h s
  rw [heq,h t] at this
  linarith

private theorem plCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    IsPiecewiseAffineOn (⇑L) univ := isPiecewiseAffineOn_continuousAffineMap L.toContinuousAffineMap _

theorem timeArc_pl : IsPiecewiseAffineOn timeArc univ := by
  have h := plCLM ((2:ℝ) • ContinuousLinearMap.id ℝ ℝ)
  exact ((isPiecewiseAffineOn_const 1 univ).min (h.sub (isPiecewiseAffineOn_const 1 univ))).prodMk
    ((isPiecewiseAffineOn_const (-1) univ).max (h.sub (isPiecewiseAffineOn_const 3 univ)))

private theorem point_poly (z : ℝ) : IsCompactPolyhedron ({z} : Set ℝ) := by
  simpa using UKCollar.isCompactPolyhedron_Icc z z

private theorem timeCircle_poly : IsCompactPolyhedron timeCircle := by
  let I : Set ℝ := Icc (-1) 1
  let S : Set ℝ := {-1,1}
  have hS : IsCompactPolyhedron S := by simpa [S] using (point_poly 1).union (point_poly (-1))
  have hI := UKCollar.isCompactPolyhedron_Icc (-1) 1
  have h : timeCircle = (I ×ˢ S) ∪ (S ×ˢ I) := by
    ext ⟨a,b⟩
    simp only [timeCircle, mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, I, S,
      mem_union, mem_prod, mem_Icc, mem_insert_iff, mem_singleton_iff]
    have heq (t : ℝ) : |t| = 1 ↔ t = -1 ∨ t = 1 := (abs_eq (by norm_num)).trans or_comm
    constructor
    · intro hn
      obtain ⟨ha,hb⟩ := max_le_iff.mp hn.le
      rcases le_total |a| |b| with hab | hba
      · rw [max_eq_right hab] at hn
        exact Or.inl ⟨abs_le.mp ha, (heq _).mp hn⟩
      · rw [max_eq_left hba] at hn
        exact Or.inr ⟨(heq _).mp hn, abs_le.mp hb⟩
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
      · rw [(heq _).mpr hb]
        exact max_eq_right (abs_le.mpr ha)
      · rw [(heq _).mpr ha]
        exact max_eq_left (abs_le.mpr hb)
  rw [h]
  exact (UKCollar.isCompactPolyhedron_prod hI hS).union (UKCollar.isCompactPolyhedron_prod hS hI)

theorem doubleBase_poly (k : ℕ) : IsCompactPolyhedron (doubleBase k) :=
  UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere (k+1)) timeCircle_poly

theorem fixedHalf_poly (k : ℕ) : IsCompactPolyhedron (fixedHalf k) :=
  UKCollar.isCompactPolyhedron_prod (L4.isCompactPolyhedron_sphere (k+1))
    (UKCollar.isCompactPolyhedron_prod (UKCollar.isCompactPolyhedron_Icc (-1) 1) (point_poly _))

theorem fixedHalf_subset_doubleBase (k : ℕ) : fixedHalf k ⊆ doubleBase k := by
  rintro ⟨x,u,v⟩ ⟨hx, ⟨h₁,h₂⟩, hv⟩
  have hv' : v = -1 := hv
  subst v
  refine ⟨hx, ?_⟩
  simp only [timeCircle, mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs, abs_neg, abs_one]
  exact max_eq_right (abs_le.mpr ⟨h₁,h₂⟩)

theorem foldTime_mapsTo (k : ℕ) :
    MapsTo (foldTime (k:=k)) (doubleBase k) (CubeBd (k+1) ×ˢ Icc 0 1) := by
  rintro ⟨x,u,v⟩ ⟨hx, hc⟩
  have hnorm : ‖(u,v)‖ = 1 := mem_sphere_zero_iff_norm.mp hc
  have h : |u| ≤ 1 := hnorm ▸ norm_fst_le (u,v)
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  refine ⟨hx, ?_, ?_⟩ <;> dsimp [foldTime] <;> linarith

theorem foldTime_pl (k : ℕ) : IsPiecewiseAffineOn (foldTime (k:=k)) univ := by
  let F := Fin (k+1) → ℝ
  have hx := plCLM (ContinuousLinearMap.fst ℝ F (ℝ × ℝ))
  have hu := (plCLM (ContinuousLinearMap.snd ℝ F (ℝ × ℝ))).clm_comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  apply hx.prodMk
  refine ((hu.add (isPiecewiseAffineOn_const 1 univ)).clm_comp ((2:ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ)).congr ?_
  intro p _
  change (p.2.1 + 1) / 2 = (2:ℝ)⁻¹ * (p.2.1 + 1)
  ring

theorem foldedAnnulus_pl (hA : IsPiecewiseAffineOn A (CubeBd (k+1) ×ˢ Icc 0 1)) :
    IsPiecewiseAffineOn (A ∘ foldTime) (doubleBase k) :=
  hA.comp ((foldTime_pl k).mono (subset_univ _)) (foldTime_mapsTo k)

theorem foldedAnnulus_mapsTo (hA : MapsTo A (CubeBd (k+1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) :
    MapsTo (A ∘ foldTime) (doubleBase k) (D.M ∩ ball 0 1) := hA.comp (foldTime_mapsTo k)

theorem foldedAnnulus_edge (x : Fin (k+1) → ℝ) (t : ℝ) :
    (A ∘ foldTime) (x,timeEdge t) = A (x,t) := by
  have he : (2*t-1+1)/2 = t := by ring
  change A (x,(2*t-1+1)/2) = A (x,t)
  rw [he]

/-- A perturbation relative to the fixed half retains the original parametrization. -/
theorem eqOn_fixedHalf_edge {J : (Fin (k+1) → ℝ) × (ℝ × ℝ) → Fin nr → ℝ}
    (hJ : EqOn J (A ∘ foldTime) (fixedHalf k)) {x : Fin (k+1) → ℝ}
    (hx : x ∈ CubeBd (k+1)) {t : ℝ} (ht : t ∈ Icc 0 1) : J (x,timeEdge t) = A (x,t) := by
  apply (hJ (x := (x,timeEdge t)) _).trans (foldedAnnulus_edge x t)
  exact ⟨hx,⟨by dsimp [timeEdge]; linarith [ht.1], by dsimp [timeEdge]; linarith [ht.2]⟩, rfl⟩

theorem foldedAnnulus_injOn_fixedHalf (hA : InjOn A (CubeBd (k+1) ×ˢ Icc 0 1)) :
    InjOn (A ∘ foldTime) (fixedHalf k) := by
  apply hA.comp _ ((foldTime_mapsTo k).mono_left (fixedHalf_subset_doubleBase k))
  rintro ⟨x,u,v⟩ hx ⟨y,w,z⟩ hy h
  have hv : v = -1 := hx.2.2
  have hz : z = -1 := hy.2.2
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  have h₂' : (u+1)/2 = (w+1)/2 := h₂
  exact Prod.ext h₁ (Prod.ext (by linarith) (hv.trans hz.symm))

/-- The normal product is realized on the actual doubled image and fixes its zero
section pointwise. Restrict it to the embedded time arc to get the chart. -/
def AnnulusNormalChart.ofDoubledProduct
    (J : (Fin (k+1) → ℝ) × (ℝ × ℝ) → Fin nr → ℝ)
    (Jpl : IsPiecewiseAffineOn J (doubleBase k)) (Jinj : InjOn J (doubleBase k))
    (Jedge : ∀ x ∈ CubeBd (k+1), ∀ t ∈ Icc 0 1, J (x,timeEdge t) = A (x,t))
    (B : (Fin nr → ℝ) × (Fin (D.q'-1) → ℝ) → Fin nr → ℝ)
    (Bpl : IsPiecewiseAffineOn B ((J '' doubleBase k) ×ˢ closedBall 0 1))
    (Binj : InjOn B ((J '' doubleBase k) ×ˢ closedBall 0 1))
    (Bmaps : MapsTo B ((J '' doubleBase k) ×ˢ closedBall 0 1) (D.M ∩ ball 0 1))
    (Bzero : ∀ z ∈ J '' doubleBase k, B (z,0) = z) : AnnulusNormalChart D A := by
  let F := Fin (k+1) → ℝ
  let W := Fin (D.q'-1) → ℝ
  let g : AnnulusPoint k (D.q'-1) → F × (ℝ × ℝ) := fun p => (p.1,timeArc p.2.1)
  let f : AnnulusPoint k (D.q'-1) → (Fin nr → ℝ) × W := fun p => (J (g p),p.2.2)
  have hx := isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.fst ℝ F (ℝ × W)).toContinuousAffineMap univ
  have ht := (isPiecewiseAffineOn_continuousAffineMap (ContinuousLinearMap.snd ℝ F (ℝ × W)).toContinuousAffineMap univ)
  have hg : IsPiecewiseAffineOn g univ :=
    hx.prodMk (timeArc_pl.comp (ht.clm_comp (ContinuousLinearMap.fst ℝ ℝ W)) (mapsTo_univ _ _))
  have hgm : MapsTo g (annulusBlock k (D.q'-1)) (doubleBase k) :=
    fun _ hp => ⟨hp.1,timeArc_mem hp.2.1⟩
  have hfm : MapsTo f (annulusBlock k (D.q'-1)) ((J '' doubleBase k) ×ˢ closedBall 0 1) :=
    fun p hp => ⟨⟨g p,hgm hp,rfl⟩,hp.2.2⟩
  refine {
    map := B ∘ f
    pl := Bpl.comp ((Jpl.comp (hg.mono (subset_univ _)) hgm).prodMk
      ((ht.clm_comp (ContinuousLinearMap.snd ℝ ℝ W)).mono (subset_univ _))) hfm
    mapsTo := Bmaps.comp hfm
    inj := Binj.comp ?_ hfm
    center := ?_ }
  · rintro ⟨x,t,w⟩ hx ⟨y,s,v⟩ hy h
    obtain ⟨hJ,hw⟩ := Prod.mk.inj h
    obtain ⟨hxy,hts⟩ := Prod.mk.inj (Jinj (hgm hx) (hgm hy) hJ)
    exact Prod.ext hxy (Prod.ext (timeArc_injective hts) hw)
  · intro x hx t ht
    change B (J (x,timeArc t),0) = A (x,t)
    rw [Bzero _ ⟨(x,timeArc t),⟨hx,timeArc_mem ⟨ht.1,ht.2.trans (by norm_num)⟩⟩,rfl⟩,
      timeArc_eq_edge ht.2, Jedge x hx t ht]

end TopComb.MW.LinearFrame.LML
