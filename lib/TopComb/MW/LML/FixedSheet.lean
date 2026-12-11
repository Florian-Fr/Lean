module

public import TopComb.MW.LML.AssemblyData
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.CollarPush
public import TopComb.Unknot.GaugeChart

@[expose] public section

/-!
# The chart in the fixed sheet

The outer regular neighborhood meets the slice along an enlarged ribbon of radius greater than two.
Restricting an ambient parametrization to radius two cuts its trace down to the given tube.
After correcting the framing, a second application of moving-boundary ribbon unknotting
gives a chart with the same image. These statements use the parametrized form of Hudson's
ribbon theorem (Mabillard–Wagner, Corollary 23) as an explicit hypothesis.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Topology Module

/-- The fixed-sheet box with variable ribbon radius. -/
def ribbonBox (k q β : ℕ) (r : ℝ) : Set (QPoint k q β) :=
  closedBall 0 2 ×ˢ (closedBall 0 r ×ˢ closedBall 0 1)

/-- Domain of the radius-`r` ribbon. -/
def ribbonDomain (k q : ℕ) (r : ℝ) : Set ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) :=
  CubeBd (k + 1) ×ˢ closedBall 0 r

/-- The standard ribbon embedding in the fixed-sheet coordinates. -/
def ribbonInclusion (k q β : ℕ) :
    ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] QPoint k q β :=
  (LinearMap.fst ℝ _ _).prod ((LinearMap.snd ℝ _ _).prod 0)

private theorem ribbonBox_two (k q β : ℕ) : ribbonBox k q β 2 = qBox k q β := by
  ext p
  simp [ribbonBox, qBox]

theorem isCell_ribbonBox (k q β : ℕ) (r : ℝ) : IsConvexCell (ribbonBox k q β r) :=
  UKCollar.isCell_prod (isCell_closedBall_zero 2)
    (UKCollar.isCell_prod (isCell_closedBall_zero r) (isCell_closedBall_zero 1))

private theorem interior_ribbonBox (k q β : ℕ) {r : ℝ} (hr : 0 < r) :
    interior (ribbonBox k q β r) = ball 0 2 ×ˢ (ball 0 r ×ˢ ball 0 1) := by
  rw [ribbonBox, interior_prod_eq, interior_prod_eq, interior_closedBall _ (by norm_num : (2:ℝ) ≠ 0),
    interior_closedBall _ hr.ne', interior_closedBall _ one_ne_zero]

/-- The model box is a full-dimensional PL ball, including when a block of coordinates is empty. -/
theorem isPLBall_ribbonBox (k q β : ℕ) {r : ℝ} (hr : 0 < r) :
    IsPLBallE (k + 1 + (q + β)) (ribbonBox k q β r) := by
  have hc := isCell_ribbonBox k q β r
  have h0 : (0 : QPoint k q β) ∈ interior (ribbonBox k q β r) := by
    rw [interior_ribbonBox _ _ _ hr]
    exact ⟨mem_ball_self (by norm_num), mem_ball_self hr, mem_ball_self one_pos⟩
  have hspan := (hc.1.convex.interior_nonempty_iff_affineSpan_eq_top).1 ⟨_, h0⟩
  have hb := isPLBall_of_isCell hc ⟨_, interior_subset h0⟩
  rwa [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top,
    finrank_prod, finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun] at hb

/-- A parametrized proper ribbon in an `n`-ball. Only the boundary of its disk factor lies
on the ambient boundary. This also describes both components when `k = 0`. -/
structure IsProperRibbon {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k q n : ℕ) (r : ℝ) (B : Set E) (f : ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) → E) : Prop where
  pl : IsPiecewiseAffineOn f (ribbonDomain k q r)
  inj : InjOn f (ribbonDomain k q r)
  mapsTo : MapsTo f (ribbonDomain k q r) B
  boundary : ∀ x ∈ ribbonDomain k q r, f x ∈ plBoundary n B ↔ ‖x.2‖ = r

theorem isProperRibbon_inclusion (k q β : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProperRibbon k q (k + 1 + (q + β)) r (ribbonBox k q β r) (ribbonInclusion k q β) := by
  have hmaps : MapsTo (ribbonInclusion k q β) (ribbonDomain k q r) (ribbonBox k q β r) := by
    intro x hx
    have hs := mem_sphere_zero_iff_norm.1 hx.1
    change (x.1, x.2, (0 : Fin β → ℝ)) ∈ ribbonBox k q β r
    exact ⟨mem_closedBall_zero_iff.2 (by simp [hs]),
      hx.2, mem_closedBall_self zero_le_one⟩
  refine ⟨isPiecewiseAffineOn_continuousAffineMap (ribbonInclusion k q β).toContinuousLinearMap.toContinuousAffineMap _, ?_, hmaps, ?_⟩
  · intro x hx y hy h
    change (x.1, x.2, (0 : Fin β → ℝ)) = (y.1, y.2, (0 : Fin β → ℝ)) at h
    exact Prod.ext (congrArg (fun z : QPoint k q β => z.1) h) (congrArg (fun z : QPoint k q β => z.2.1) h)
  · intro x hx
    have hc := isCell_ribbonBox k q β r
    have hs := mem_sphere_zero_iff_norm.1 hx.1
    have hy := mem_closedBall_zero_iff.1 hx.2
    rw [plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) (isPLBall_ribbonBox _ _ _ hr)
      hc.2.isClosed, frontier, hc.2.isClosed.closure_eq, interior_ribbonBox _ _ _ hr]
    have hxi : x.1 ∈ ball 0 2 := mem_ball_zero_iff.2 (by linarith)
    change ((ribbonInclusion k q β x ∈ _) ∧ ¬ ((x.1 ∈ ball 0 2) ∧ (x.2 ∈ ball 0 r) ∧
      (0 : Fin β → ℝ) ∈ ball 0 1)) ↔ _
    simp only [hmaps hx, hxi, mem_ball_self one_pos, true_and, and_true, mem_ball_zero_iff,
      not_lt]
    exact ⟨le_antisymm hy, fun h => h.ge⟩

/-- Transport a parametrized proper ribbon through an ambient PL equivalence. -/
theorem IsProperRibbon.map_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k q n : ℕ} {r : ℝ} {B : Set E} {B' : Set F}
    {f : ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) → E} (hf : IsProperRibbon k q n r B f)
    (hB : IsPLBallE n B) (e : PLEquiv B B') {g : E → F} (hg : TauCeti.IsPLOn g B)
    (he : ∀ x : B, g x = (e.toHomeomorph x : F)) :
    IsProperRibbon k q n r B' (g ∘ f) := by
  have hcp : IsCompact (ribbonDomain k q r) := (isCompact_sphere _ _).prod (isCompact_closedBall _ _)
  refine ⟨(hg.comp hf.pl.isPLOn hf.mapsTo).isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hcp,
    ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hf.inj hx hy
    have h : e.toHomeomorph ⟨f x, hf.mapsTo hx⟩ = e.toHomeomorph ⟨f y, hf.mapsTo hy⟩ :=
      Subtype.ext ((he ⟨f x, hf.mapsTo hx⟩).symm.trans (hxy.trans (he ⟨f y, hf.mapsTo hy⟩)))
    exact congrArg Subtype.val (e.toHomeomorph.injective h)
  · intro x hx
    rw [Function.comp_apply, he ⟨f x, hf.mapsTo hx⟩]
    exact Subtype.coe_prop _
  · intro x hx
    rw [Function.comp_apply, he ⟨f x, hf.mapsTo hx⟩,
      PLEquiv.image_plBoundary hB e, hf.boundary x hx]

/-- Moving-boundary ribbon unknotting in a ball of fixed dimension. This is the endpoint
homeomorphism of the ambient isotopy in Mabillard–Wagner, Corollary 23. -/
def MovingRibbonStmt (k q n : ℕ) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ (B : Set (Fin n → ℝ)), IsPLBallE n B →
  ∀ f g : ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) → Fin n → ℝ,
  ∀ (hf : IsProperRibbon k q n r B f), IsProperRibbon k q n r B g →
    ∃ H : PLEquiv B B, ∀ x (hx : x ∈ ribbonDomain k q r),
      (H.toHomeomorph ⟨f x, hf.mapsTo hx⟩ : Fin n → ℝ) = g x

/-- Extend a ribbon parametrization over the box onto a specified ball, pointwise on
the ribbon. The rest of the boundary of the box may move. -/
theorem exists_ribbonBox_param {k q β n : ℕ} (hdim : k + 1 + (q + β) = n)
    (hudson : MovingRibbonStmt k q n) {r : ℝ} (hr : 0 < r) {B : Set (Fin n → ℝ)}
    (hB : IsPLBallE n B) {f : ((Fin (k + 1) → ℝ) × (Fin q → ℝ)) → Fin n → ℝ}
    (hf : IsProperRibbon k q n r B f) :
    ∃ g : QPoint k q β → Fin n → ℝ,
      IsPiecewiseAffineOn g (ribbonBox k q β r) ∧ InjOn g (ribbonBox k q β r) ∧
      g '' ribbonBox k q β r = B ∧ ∀ x ∈ ribbonDomain k q r, g (x.1, x.2, 0) = f x := by
  have hbox : IsPLBallE n (ribbonBox k q β r) := hdim ▸ isPLBall_ribbonBox k q β hr
  let e₀ := hbox.some
  let e₁ := hB.some
  let e := e₀.symm.trans e₁
  obtain ⟨g₀, -, hg₀, -, he, -⟩ := e.exists_maps
  have hstd := isProperRibbon_inclusion k q β hr
  rw [hdim] at hstd
  have hproper := hstd.map_equiv hbox e hg₀ he
  obtain ⟨H, hH⟩ := hudson hr B hB _ f hproper hf
  obtain ⟨g, -, hg, -, hge, -⟩ := (e.trans H).exists_maps
  have hcp := (isCell_ribbonBox k q β r).2
  refine ⟨g, hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hcp, ?_, ?_, ?_⟩
  · intro x hx y hy h
    rw [hge ⟨x,hx⟩, hge ⟨y,hy⟩] at h
    exact congrArg Subtype.val ((e.trans H).toHomeomorph.injective (Subtype.ext h))
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [hge ⟨x,hx⟩]
      exact Subtype.coe_prop _
    · intro hy
      let x := (e.trans H).toHomeomorph.symm ⟨y,hy⟩
      exact ⟨x, x.2, (hge x).trans (congrArg Subtype.val ((e.trans H).toHomeomorph.apply_symm_apply _))⟩
  · intro x hx
    let z : ribbonBox k q β r := ⟨ribbonInclusion k q β x, hstd.mapsTo hx⟩
    change g z = f x
    rw [hge z]
    change (H.toHomeomorph (e.toHomeomorph z) : Fin n → ℝ) = f x
    have hz : e.toHomeomorph z = ⟨(g₀ ∘ ribbonInclusion k q β) x, hproper.mapsTo hx⟩ :=
      Subtype.ext (he z).symm
    rw [hz]
    exact hH x hx

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
    {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ}

/-- The ribbon, disk and transverse block dimensions add up to the fixed-sheet dimension. -/
theorem fixedBox_dim (D : SurgeryData d ni nr k) : k + 1 + (D.q' + D.β) = nr := by
  have h₁ := D.whitney_i
  have h₂ := D.pair
  dsimp [SurgeryData.q', SurgeryData.β]
  omega

/-- The metastable bound for the moving-boundary application is `nr ≥ m+k+3`, with
`m=k+q'` the dimension of the ribbon. -/
theorem fixedRibbon_range (D : SurgeryData d ni nr k) : k + D.q' + k + 3 ≤ nr := by
  have h₁ := D.whitney_i
  have h₂ := D.k_le
  have h₃ := D.pair
  dsimp [SurgeryData.q']
  omega

/-- A regular neighborhood whose intersection with the slice is an exterior collar of the
tube. This input precedes the ambient unknotting step. -/
structure CollaredTube (T : ParametrizedTube D A) where
  radius : ℝ
  two_lt : 2 < radius
  ballSet : Set (Fin nr → ℝ)
  isBall : IsPLBallE nr ballSet
  inside : ballSet ⊆ ball 0 1
  off : ∀ x ∈ ballSet, (x, (0 : Fin (d - nr) → ℝ)) ∉ D.Ξ
  wide : ((Fin (k + 1) → ℝ) × (Fin D.q' → ℝ)) → Fin nr → ℝ
  proper : IsProperRibbon k D.q' nr radius ballSet wide
  extendsTube : EqOn wide T.tube (tubeDomain k D.q')
  trace : ballSet ∩ D.M = wide '' ribbonDomain k D.q' radius

/-- Restriction of the chart of an enlarged ribbon. Injectivity on the larger box rules
out points of the outer part of the collar reappearing inside the smaller box. -/
theorem CollaredTube.exists_fixedChart_of_box {T : ParametrizedTube D A} (C : CollaredTube T)
    (g : QPoint k D.q' D.β → Fin nr → ℝ) (hpl : IsPiecewiseAffineOn g (ribbonBox k D.q' D.β C.radius))
    (hinj : InjOn g (ribbonBox k D.q' D.β C.radius)) (hball : g '' ribbonBox k D.q' D.β C.radius = C.ballSet)
    (hrib : ∀ x ∈ ribbonDomain k D.q' C.radius, g (x.1,x.2,0) = C.wide x) :
    Nonempty (FixedChart T) := by
  have hsub : qBox k D.q' D.β ⊆ ribbonBox k D.q' D.β C.radius := by
    rw [← ribbonBox_two]
    exact prod_mono_right (prod_mono_left (closedBall_subset_closedBall C.two_lt.le))
  have hdom : tubeDomain k D.q' ⊆ ribbonDomain k D.q' C.radius :=
    prod_mono_right (closedBall_subset_closedBall C.two_lt.le)
  have hmap : MapsTo g (qBox k D.q' D.β) C.ballSet := by
    intro x hx
    rw [← hball]
    exact mem_image_of_mem _ (hsub hx)
  have hext : ∀ x ∈ tubeDomain k D.q', g (x.1, x.2, 0) = T.tube x := by
    intro x hx
    exact (hrib x (hdom hx)).trans (C.extendsTube hx)
  refine ⟨⟨g, hpl.mono hsub, hinj.mono hsub, hmap.mono_right C.inside,
    fun x hx => C.off _ (hmap hx), hext, ?_⟩⟩
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hm⟩
    obtain ⟨x, hx, hxg⟩ := C.trace ▸ (show g p ∈ C.ballSet ∩ D.M from ⟨hmap hp, hm⟩)
    have hstd := (isProperRibbon_inclusion k D.q' D.β (lt_trans (by norm_num : (0:ℝ) < 2) C.two_lt)).mapsTo hx
    have hpx : (x.1, x.2, (0 : Fin D.β → ℝ)) = p := hinj hstd (hsub hp) ((hrib x hx).trans hxg)
    subst p
    have hx' : x ∈ tubeDomain k D.q' := ⟨hx.1, mem_closedBall_zero_iff.2 hp.2.1⟩
    exact ⟨x, hx', (hext x hx').symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hstd := (isProperRibbon_inclusion k D.q' D.β (by norm_num : (0 : ℝ) < 2)).mapsTo hx
    refine ⟨⟨(x.1, x.2, 0), ?_, hext x hx⟩, (T.mapsTo hx).1⟩
    rw [← ribbonBox_two]
    exact hstd

/-- Moving-boundary ribbon unknotting supplies a parametrization of the enlarged box. -/
theorem exists_fixedChart_of_collaredTube {T : ParametrizedTube D A} (C : CollaredTube T)
    (hudson : MovingRibbonStmt k D.q' nr) : Nonempty (FixedChart T) := by
  obtain ⟨g, hpl, hinj, hball, hrib⟩ := exists_ribbonBox_param (fixedBox_dim D) hudson
    (lt_trans (by norm_num : (0:ℝ) < 2) C.two_lt) C.isBall C.proper
  exact C.exists_fixedChart_of_box g hpl hinj hball hrib

/-- In a fixed-sheet chart the parametrized tube is a proper ribbon. Its boundary is
recognized using the model box and invariance of PL ball boundaries. -/
theorem FixedChart.properRibbon {T : ParametrizedTube D A} (Q : FixedChart T) :
    IsProperRibbon k D.q' nr 2 (Q.map '' qBox k D.q' D.β) T.tube := by
  have hcell := isCell_ribbonBox k D.q' D.β 2
  rw [ribbonBox_two] at hcell
  let e := PLEquiv.ofInjOn' hcell.isCompactPolyhedron Q.pl.isPLOn Q.inj
    (rfl : Q.map '' qBox k D.q' D.β = _)
  have he : ∀ z : qBox k D.q' D.β, (e.toHomeomorph z : Fin nr → ℝ) = Q.map z :=
    fun z => PLEquiv.ofInjOn'_apply _ _ _ _ z
  have hB := isPLBall_ribbonBox k D.q' D.β (by norm_num : (0 : ℝ) < 2)
  have hstd := isProperRibbon_inclusion k D.q' D.β (by norm_num : (0 : ℝ) < 2)
  rw [ribbonBox_two, fixedBox_dim D] at hB hstd
  have hproper := hstd.map_equiv hB e Q.pl.isPLOn fun z => (he z).symm
  refine ⟨T.pl, T.inj, ?_, ?_⟩
  · intro x hx
    rw [← Q.ribbon x hx]
    exact hproper.mapsTo hx
  · intro x hx
    rw [← Q.ribbon x hx]
    exact hproper.boundary x hx

/-- After any change of tube parametrization preserving its image and its boundary image,
choose a new chart onto exactly the original ball. This permits construction of the upper
ball and its face before the final framing is chosen. -/
theorem FixedChart.exists_reparametrize {T T' : ParametrizedTube D A} (Q : FixedChart T)
    (hudson : MovingRibbonStmt k D.q' nr)
    (himage : T'.tube '' tubeDomain k D.q' = T.tube '' tubeDomain k D.q')
    (hboundary : T'.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2) =
      T.tube '' (CubeBd (k + 1) ×ˢ sphere 0 2)) :
    ∃ Q' : FixedChart T', Q'.map '' qBox k D.q' D.β = Q.map '' qBox k D.q' D.β := by
  let B := Q.map '' qBox k D.q' D.β
  have hcell := isCell_ribbonBox k D.q' D.β 2
  have hbox := isPLBall_ribbonBox k D.q' D.β (by norm_num : (0 : ℝ) < 2)
  rw [ribbonBox_two] at hcell hbox
  rw [fixedBox_dim D] at hbox
  have hB : IsPLBallE nr B := hbox.of_plEquiv
    (PLEquiv.ofInjOn hcell.isCompactPolyhedron Q.pl.isPLOn Q.inj)
  have hT := Q.properRibbon
  have hbd : (CubeBd (k + 1) ×ˢ sphere 0 2) ⊆ tubeDomain k D.q' :=
    prod_mono_right sphere_subset_closedBall
  have hm : MapsTo T'.tube (tubeDomain k D.q') B := by
    intro x hx
    obtain ⟨p, hp, he⟩ := himage ▸ mem_image_of_mem T'.tube hx
    rw [← he]
    exact hT.mapsTo hp
  have hproper : IsProperRibbon k D.q' nr 2 B T'.tube := by
    refine ⟨T'.pl, T'.inj, hm, fun x hx => ⟨fun hb => ?_, fun hy => ?_⟩⟩
    · obtain ⟨p, hp, he⟩ := himage ▸ mem_image_of_mem T'.tube hx
      have hy := (hT.boundary p hp).1 (he.symm ▸ hb)
      have hr : T'.tube x ∈ T'.tube '' (CubeBd (k+1) ×ˢ sphere 0 2) := by
        rw [hboundary, ← he]
        exact mem_image_of_mem _ ⟨hp.1, mem_sphere_zero_iff_norm.2 hy⟩
      obtain ⟨z, hz, he'⟩ := hr
      have hzx := T'.inj (hbd hz) hx he'
      exact hzx ▸ mem_sphere_zero_iff_norm.1 hz.2
    · have hx' : x ∈ CubeBd (k+1) ×ˢ sphere 0 2 := ⟨hx.1, mem_sphere_zero_iff_norm.2 hy⟩
      obtain ⟨p, hp, he⟩ := hboundary ▸ mem_image_of_mem T'.tube hx'
      rw [← he]
      exact (hT.boundary p (hbd hp)).2 (mem_sphere_zero_iff_norm.1 hp.2)
  obtain ⟨g, hg, hinj, hGB, hrib⟩ := exists_ribbonBox_param (fixedBox_dim D) hudson
    (by norm_num : (0 : ℝ) < 2) hB hproper
  rw [ribbonBox_two] at hg hinj hGB
  have hmem : ∀ x ∈ qBox k D.q' D.β, g x ∈ B := fun x hx => hGB ▸ mem_image_of_mem g hx
  refine ⟨⟨g, hg, hinj, fun x hx => ?_, fun x hx => ?_, hrib, ?_⟩, hGB⟩
  · obtain ⟨p, hp, he⟩ := hmem x hx
    exact he ▸ Q.mapsTo hp
  · obtain ⟨p, hp, he⟩ := hmem x hx
    exact he ▸ Q.off p hp
  · rw [hGB, himage]
    exact Q.trace_eq

end TopComb.MW.LinearFrame.LML
