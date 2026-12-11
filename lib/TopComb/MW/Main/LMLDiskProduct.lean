module

public import TopComb.MW.Main.LMLRelativeFraming
public import TopComb.MW.LML.AssemblyProduct
public import TopComb.MW.LML.UpperSpineNeighborhood

@[expose] public section

/-!
# Initial product coordinates on the moving disk

A proper spanning disk of codimension at least three admits ambient product
coordinates in which its entire prescribed parametrization is the zero section.
On the moving-sheet neighborhood these coordinates send the boundary zero
section to the prescribed seam pointwise.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model SwapModel

variable {k p : ℕ}

/-- The zero section in the normalized product disk. -/
abbrev diskZeroSection (k p : ℕ) : Set ((Fin (k + 1) → ℝ) × (Fin p → ℝ)) :=
  Cube (k + 1) ×ˢ {0}

theorem diskZeroSection_subset : diskZeroSection k p ⊆ Cube (k+1) ×ˢ Cube p := by
  rintro ⟨x,y⟩ ⟨hx, rfl : y = 0⟩
  exact ⟨hx, mem_closedBall_self zero_le_one⟩

/-- Product inclusion of the parametrized base disk. -/
def diskZeroEquiv (k p : ℕ) : PLEquiv (Cube (k+1)) (diskZeroSection k p) :=
  PLEquiv.ofInverse (fun x => (x, 0)) Prod.fst
    ((isPLOn_id _).prodMk (Cap.isPLOn_const 0 _))
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ (Fin (k+1) → ℝ) (Fin p → ℝ)).toContinuousAffineMap _)
    (fun _ hx => ⟨hx, rfl⟩) (fun _ hy => hy.1) (fun _ _ => rfl)
    (fun ⟨_,y⟩ ⟨_, hy⟩ => Prod.ext rfl (show y = 0 from hy).symm)

theorem diskZeroEquiv_apply (x : Cube (k+1)) :
    ((diskZeroEquiv k p).toHomeomorph x : (Fin (k+1) → ℝ) × (Fin p → ℝ)) = (x.val, 0) := rfl

/-- The product disk meets its zero section properly, including at all corners. -/
theorem diskZeroSection_proper : IsProperBallPair (k+1+p) (k+1)
    (Cube (k+1) ×ˢ Cube p) (diskZeroSection k p) := by
  have hc := isPLBall_closedBall (k+1)
  refine ⟨⟨cupProduct_ball (q := p) (ca := 0), hc.of_plEquiv (diskZeroEquiv k p), diskZeroSection_subset⟩, ?_⟩
  ext ⟨x,y⟩
  by_cases h : (x,y) ∈ diskZeroSection k p
  · obtain ⟨hx, rfl : y = 0⟩ := h
    have hp : (x, (0 : Fin p → ℝ)) ∈ Cube (k+1) ×ˢ Cube p := ⟨hx, mem_closedBall_self zero_le_one⟩
    have e := (diskZeroEquiv k p).image_plBoundary hc ⟨x,hx⟩
    rw [diskZeroEquiv_apply, plBoundary_closedBall] at e
    have hb := cupProduct_boundary_iff (q := p) (ca := 0) hp
    change (x, (0 : Fin p → ℝ)) ∈ plBoundary (k+1+p) (Cube (k+1) ×ˢ Cube p) ↔
      x ∈ CubeBd (k+1) ∨ (0 : Fin p → ℝ) ∈ CubeBd p at hb
    rw [mem_inter_iff, and_iff_right (show (x, (0 : Fin p → ℝ)) ∈ diskZeroSection k p from ⟨hx,rfl⟩)]
    exact hb.trans ((or_iff_left (by simp [CubeBd])).trans e.symm)
  · exact iff_of_false (fun hz => h hz.1) (fun hz => h (plBoundary_subset _ _ hz))

/-- Absolute proper-ball unknotting gives product coordinates with any prescribed
parametrization of the whole zero disk. -/
theorem exists_diskProduct_of_proper {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P M : Set E} (hp : 3 ≤ p) (h : IsProperBallPair (k+1+p) (k+1) P M)
    (g : PLEquiv (Cube (k+1)) M) :
    ∃ G : PLEquiv (Cube (k+1) ×ˢ Cube p) P, G.MapsPair (diskZeroSection k p) M ∧
      ∀ x : Cube (k+1), (G.toHomeomorph ⟨(x.val,0), x.property, mem_closedBall_self zero_le_one⟩ : E) =
        g.toHomeomorph x := by
  have hk : k+1+3 ≤ k+1+p := by omega
  have h₀ := TopComb.MW.unknotBallStmt_all' (k+1) _ hk _ _ _ (diskZeroSection_proper (k := k) (p := p))
  have h₁ := TopComb.MW.unknotBallStmt_all' (k+1) _ hk _ _ _ h
  obtain ⟨E₀, hE⟩ := h₀.2.2.symm.trans h₁.2.2
  let z := diskZeroEquiv k p
  let j := E₀.restrictPair diskZeroSection_subset h.1.2.2 hE
  let a := g.trans (z.trans j).symm
  obtain ⟨H, hH⟩ := exists_product_map a (PLEquiv.refl (Cube p))
  have hz (x : Cube (k+1)) : H.toHomeomorph ⟨(x.val,0), x.property, mem_closedBall_self zero_le_one⟩ =
      ⟨(((a.toHomeomorph x : Cube (k+1)) : Fin (k+1) → ℝ), (0 : Fin p → ℝ)),
        (a.toHomeomorph x).property, mem_closedBall_self zero_le_one⟩ := Subtype.ext (hH _)
  have hHpair : H.MapsPair (diskZeroSection k p) (diskZeroSection k p) := fun u => by
    rw [hH]
    change (_ ∈ Cube (k+1) ∧ u.val.2 = 0) ↔ (u.val.1 ∈ Cube (k+1) ∧ u.val.2 = 0)
    rw [and_iff_right (a.toHomeomorph _).property, and_iff_right u.property.1]
  refine ⟨H.trans E₀, hHpair.trans hE, fun x => ?_⟩
  change (E₀.toHomeomorph (H.toHomeomorph _) : E) = _
  rw [hz]
  have hj := (PLEquiv.restrictPair_apply E₀ diskZeroSection_subset h.1.2.2 hE (z.toHomeomorph (a.toHomeomorph x))).symm
  exact hj.trans (congrArg Subtype.val ((z.trans j).toHomeomorph.apply_symm_apply (g.toHomeomorph x)))

variable {d ni nr : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
  {Q : FixedChart T} {C : CutCoordinates D}

/-- The actual rim parametrization on the boundary zero section. -/
theorem seamRibbonEquiv_zero (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (x : CubeBd (k+1)) :
    ((seamRibbonEquiv Q C.toVerticalCut).toHomeomorph (zeroOfRim x (D.q' + D.ca)) :
      (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) = (D.u x, C.map (1/2, 0)) := by
  rw [seamRibbonEquiv_apply]
  change lowerMap Q C.toVerticalCut (toPt (1/2) (x : Fin (k+1) → ℝ) ((2 : ℝ) • (0 : Fin (D.q' + D.ca) → ℝ))) = _
  rw [smul_zero]
  change (Q.map (x.val, 0, 0), C.map (1/2, 0)) = _
  refine Prod.ext ?_ rfl
  change Q.map (x.val, 0, 0) = D.u x
  have h := Q.ray x 0 ⟨le_rfl, by norm_num⟩
  simpa [hend x x.property] using h

end TopComb.MW.LinearFrame.LML

namespace TopComb.MW.LML.UpperSpine

open Set Metric TauCeti LinearFrame LinearFrame.LML

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k+1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}
  {Q : FixedChart T} {C : CutCoordinates D} (S : UpperSpine Q C)

/-- Parametrize the spanning disk by extending its given seam zero section. -/
theorem exists_coreChart (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x) :
    ∃ g : PLEquiv (Cube (k+1)) S.moving, ∀ x : CubeBd (k+1),
      (g.toHomeomorph ⟨x, sphere_subset_closedBall x.property⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) =
        (seamRibbonEquiv Q C.toVerticalCut).toHomeomorph (zeroOfRim x (D.q' + D.ca)) := by
  let v := C.map (1/2,0)
  let f (x : Fin (k+1) → ℝ) := (D.u x,v)
  have hf : TauCeti.IsPLOn f (CubeBd (k+1)) := D.u_pl.isPLOn.prodMk (Cap.isPLOn_const v _)
  have hi : InjOn f (CubeBd (k+1)) := fun _ hx _ hy h => D.u_inj hx hy (congrArg Prod.fst h)
  have him : f '' CubeBd (k+1) = plBoundary (k+1) S.moving := by
    rw [S.moving_boundary, S.base_boundary]
    ext ⟨y,w⟩
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x,hx,congrArg Prod.fst he⟩, (congrArg Prod.snd he).symm⟩
    · rintro ⟨⟨x,hx,rfl⟩, rfl : w = v⟩
      exact ⟨x,hx,rfl⟩
  let b := PLEquiv.ofInjOn' (L4.isCompactPolyhedron_sphere (k+1)) hf hi him
  let b' := b.cast (plBoundary_closedBall _).symm rfl
  obtain ⟨g, hg⟩ := PLEquiv.exists_extend_plBoundary (isPLBall_closedBall (k+1)) S.moving_ball b'
  refine ⟨g, fun x => ?_⟩
  have hx : x.val ∈ plBoundary (k+1) (Cube (k+1)) := (plBoundary_closedBall _).symm ▸ x.property
  rw [hg _ hx, PLEquiv.cast_apply, seamRibbonEquiv_zero hend]
  exact PLEquiv.ofInjOn'_apply _ _ _ _ _

/-- For the common upper neighborhood, the initial disk coordinates carry the spanning
disk to the zero section and agree with the given seam on every boundary zero. -/
theorem exists_initialDiskProduct (hend : ∀ x ∈ CubeBd (k+1), A (x,1) = D.u x)
    (hdim : 2*k+3 ≤ ni+nr-d) {W : Set ((Fin nr → ℝ) × (Fin (d-nr) → ℝ))}
    (B : C.CommonNeighborhood (C.seamFace Q ∪ S.filling) W)
    (hN : IsPLBallE d B.upper) (hP : IsPLBallE ni B.trace) :
    ∃ G : PLEquiv (Cube (k+1) ×ˢ Cube (D.q'+D.ca)) B.trace,
      G.MapsPair (diskZeroSection k (D.q'+D.ca)) S.moving ∧
      ∀ x : CubeBd (k+1), (G.toHomeomorph ⟨(x.val,0), sphere_subset_closedBall x.property,
        mem_closedBall_self zero_le_one⟩ : (Fin nr → ℝ) × (Fin (d-nr) → ℝ)) =
          (seamRibbonEquiv Q C.toVerticalCut).toHomeomorph (zeroOfRim x (D.q'+D.ca)) := by
  obtain ⟨g,hg⟩ := S.exists_coreChart hend
  have h := S.proper_moving_of_balls B hN hP
  have h' : IsProperBallPair (k+1+(D.q'+D.ca)) (k+1) B.trace S.moving :=
    Eq.mpr (congrArg (fun n => IsProperBallPair n (k+1) B.trace S.moving) (upperPair_dimensions D).2) h
  have hp : 3 ≤ D.q'+D.ca := by dsimp [SurgeryData.q']; omega
  obtain ⟨G,hG,hg'⟩ := exists_diskProduct_of_proper hp h' g
  exact ⟨G,hG,fun x => (hg' ⟨_,sphere_subset_closedBall x.property⟩).trans (hg x)⟩

end TopComb.MW.LML.UpperSpine
