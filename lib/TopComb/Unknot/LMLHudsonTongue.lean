module

public import TopComb.Unknot.LMLHudsonDisks
public import TopComb.Unknot.LMLHudsonGauge
public import TopComb.Unknot.Dominate

@[expose] public section

/-!
# A meridional cut reaching the boundary in a missing sector

After a shear the vertical normal line avoids both sheets outside their common meridian.
Polyhedral domination provides a solid cone around that line with the same trace. Its small
sublevel sets give the model for a cut into two ambient balls.
-/

noncomputable section

open Set Metric TauCeti Module TopComb

namespace TopComb.MW.LML

/-- Nonnegative PL height vanishing on a solid upward cone in the normal coordinates. -/
def tongueGauge (b c : ℕ) (δ : ℝ) (z : (Fin (b+c) → ℝ) × ℝ) : ℝ :=
  max 0 (‖splitR b c z.1‖ - δ*z.2)

theorem isPLOn_tongueGauge (b c : ℕ) (δ : ℝ) (P : Set ((Fin (b+c) → ℝ) × ℝ)) :
    TauCeti.IsPLOn (tongueGauge b c δ) P := by
  let pr := (splitR b c).comp (ContinuousLinearMap.fst ℝ (Fin (b+c) → ℝ) ℝ)
  have hv := (isPLOn_norm univ).comp (isPLOn_continuousAffineMap pr.toContinuousAffineMap P)
    (fun _ _ => mem_univ _)
  have ht := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin (b+c) → ℝ) ℝ).toContinuousAffineMap P
  exact (isPLOn_max (UKCollar.isPLOn_const' 0 P) (isPLOn_add hv (isPLOn_neg (isPLOn_const_mul ht δ)))).congr
    (fun _ _ => by simp [tongueGauge, sub_eq_add_neg, pr])

/-- Choose a single solid cone, of positive width, which meets the entire sheet only along the
aligned meridian. The chart preserves that meridian. -/
theorem exists_meridianTongue {b c : ℕ} {r : ℤ} (hd : r < c) {S : Set ((Fin (b+c) → ℝ) × ℝ)}
    (hS : IsCompactPolyhedron S) (hSB : S ⊆ heightBox (b+c) (-1) 1) (hDim : DimLE S r) :
    ∃ (e : PLEquiv (heightBox (b+c) (-1) 1) (heightBox (b+c) (-1) 1)) (δ : ℝ),
      0 < δ ∧ δ < 1/2 ∧ e.MapsPair (flatDisk b c) (flatDisk b c) ∧
        ∀ z, z.val ∈ S → (tongueGauge b c δ (e.toHomeomorph z) = 0 ↔ z.val ∈ flatDisk b c) := by
  let B := heightBox (b+c) (-1) 1
  obtain ⟨e, flat, _, miss⟩ := exists_missing_vertical_chart hd hDim
  let Q := chartImage e S
  have hQ := (e.restrictPair hSB (e.image_subset S) (e.mapsPair_image S)).isCompactPolyhedron hS
  let pr := (splitR b c).comp (ContinuousLinearMap.fst ℝ (Fin (b+c) → ℝ) ℝ)
  let v (z : (Fin (b+c) → ℝ) × ℝ) := ‖splitR b c z.1‖
  have hv : TauCeti.IsPLOn v Q := (isPLOn_norm univ).comp (isPLOn_continuousAffineMap pr.toContinuousAffineMap Q)
    (fun _ _ => mem_univ _)
  have ht := isPLOn_continuousAffineMap (ContinuousLinearMap.snd ℝ (Fin (b+c) → ℝ) ℝ).toContinuousAffineMap Q
  obtain ⟨L, hL, bound⟩ := exists_le_mul_of_isPLOn hQ ht hv (fun _ _ => norm_nonneg _) (by
    rintro _ ⟨z, hz, rfl⟩ hvz
    exact ((flat z).2 (miss z hz (norm_eq_zero.1 hvz))).2)
  let δ := 1/(4*(L+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have small : δ < 1/2 := by dsimp [δ]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hδL : δ*L < 1 := by dsimp [δ]; rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]; linarith
  refine ⟨e, δ, hδ, small, flat, fun z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let w := e.toHomeomorph z
    have wb : w.val.2 ≤ L * v w := bound w ⟨z, hz, rfl⟩
    have hw : v w ≤ δ * w.val.2 := by
      change max 0 (v w - δ*w.val.2) = 0 at h
      linarith [le_max_right 0 (v w - δ*w.val.2)]
    have hn : v w = 0 := by
      by_contra hne
      have vp : 0 < v w := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have upper := mul_le_mul_of_nonneg_left wb hδ.le
      have lower := mul_lt_mul_of_pos_right hδL vp
      linarith [show δ*(L*v w) = (δ*L)*v w by ring]
    exact miss z hz (norm_eq_zero.1 hn)
  · obtain ⟨hu, ht'⟩ := (flat z).2 h
    simp [tongueGauge, hu, ht']

/-- The closed upper and lower sides of a positive cut level. -/
abbrev tongueUpper (b c : ℕ) (δ ε : ℝ) := {z ∈ heightBox (b+c) (-1) 1 | tongueGauge b c δ z ≤ ε}
abbrev tongueLower (b c : ℕ) (δ ε : ℝ) := {z ∈ heightBox (b+c) (-1) 1 | ε ≤ tongueGauge b c δ z}

/-- A finite family of affine inequalities for the epigraph of the sup norm with affine height. -/
private theorem isConvexPolyhedron_norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : ℕ} (p : G →L[ℝ] (Fin c → ℝ)) (h : G →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron {z | ‖p z‖ ≤ h z} := by
  let u (j : Fin c) := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c => ℝ) j).comp p).toContinuousAffineMap
  let f (a : Option (Fin c × Bool)) : G →ᴬ[ℝ] ℝ := a.elim (-h) fun j => if j.2 then u j.1 - h else -u j.1 - h
  convert isConvexPolyhedron_setOf_forall f using 1
  ext z
  constructor
  · intro hz a
    have h0 := (norm_nonneg _).trans hz
    rcases a with _ | ⟨j,t⟩
    · exact neg_nonpos.2 h0
    · have hj := (norm_le_pi_norm (p z) j).trans hz
      rw [Real.norm_eq_abs, abs_le] at hj
      cases t
      · change -(p z j) - h z ≤ 0
        linarith [hj.1]
      · change p z j - h z ≤ 0
        linarith [hj.2]
  · intro hz
    have h0 : -h z ≤ 0 := hz none
    refine (pi_norm_le_iff_of_nonneg (neg_nonpos.1 h0)).2 fun j => ?_
    have lo : -(p z j) - h z ≤ 0 := hz (some (j, false))
    have hi : p z j - h z ≤ 0 := hz (some (j, true))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- The small upper side is a full-dimensional convex cell. -/
theorem tongueUpper_ball (b c : ℕ) (δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    IsPLBallE (b+c+1) (tongueUpper b c δ ε) := by
  let B := heightBox (b+c) (-1) 1
  let p := (splitR b c).comp (ContinuousLinearMap.fst ℝ (Fin (b+c) → ℝ) ℝ)
  let t := ContinuousLinearMap.snd ℝ (Fin (b+c) → ℝ) ℝ
  let h := δ • t.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ ε
  have eq : tongueUpper b c δ ε = B ∩ {z | ‖p z‖ ≤ h z} := by
    ext z
    change (_ ∧ max 0 (‖p z‖ - δ*z.2) ≤ ε) ↔ _ ∧ ‖p z‖ ≤ δ*z.2+ε
    rw [max_le_iff, and_iff_right he.le]
    exact and_congr_right fun _ => by constructor <;> intro hh <;> linarith
  have hb : IsConvexCell B := UKCollar.isCell_prod (isCell_closedBall _) ⟨isConvexPolyhedron_Icc_real _ _, isCompact_Icc⟩
  have hc := eq ▸ hb.inter (isConvexPolyhedron_norm_le p h)
  have hi : (interior (tongueUpper b c δ ε)).Nonempty := by
    rw [eq, interior_inter]
    refine ⟨0, ?_, ?_⟩
    · change (0 : (Fin (b+c) → ℝ) × ℝ) ∈ interior (closedBall 0 1 ×ˢ Icc (-1) 1)
      rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
      exact ⟨mem_ball_self one_pos, by norm_num⟩
    · apply interior_mono (show {z | ‖p z‖ < h z} ⊆ {z | ‖p z‖ ≤ h z} from
        fun z (hz : ‖p z‖ < h z) => show ‖p z‖ ≤ h z from hz.le)
      rw [(isOpen_lt p.continuous.norm h.continuous).interior_eq]
      change ‖p 0‖ < δ*(0:ℝ)+ε
      simpa using he
  have span := (hc.1.convex.interior_nonempty_iff_affineSpan_eq_top).1 hi
  have ball := isPLBall_of_isCell hc (hi.mono interior_subset)
  rwa [← direction_affineSpan, span, AffineSubspace.direction_top, finrank_top, finrank_prod,
    Module.finrank_fin_fun, Module.finrank_self] at ball

/-- The complementary side is a box below a PL graph which stays above its bottom face. -/
theorem tongueLower_ball (b c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (heδ : ε ≤ δ/2) :
    IsPLBallE (b+c+1) (tongueLower b c δ ε) := by
  let g (x : Fin (b+c) → ℝ) := max (-1) ((ε - ‖splitR b c x‖)/δ)
  let D := closedBall (0 : Fin (b+c) → ℝ) 1
  have hg : TauCeti.IsPLOn g D := by
    have hv := (isPLOn_norm univ).comp (isPLOn_continuousAffineMap (splitR b c).toContinuousAffineMap D)
      (fun _ _ => mem_univ _)
    exact (isPLOn_max (UKCollar.isPLOn_const' (-1) D) (isPLOn_const_mul
      (isPLOn_add (UKCollar.isPLOn_const' ε D) (isPLOn_neg hv)) δ⁻¹)).congr
      fun x _ => by simp [g, div_eq_inv_mul, sub_eq_add_neg]
  have gb (x) (_ : x ∈ D) : -(1:ℝ) ≤ g x ∧ g x ≤ 1/2 := by
    refine ⟨le_max_left _ _, max_le (by norm_num) ((div_le_iff₀ hδ).2 ?_)⟩
    linarith [norm_nonneg (splitR b c x)]
  let flip (z : (Fin (b+c) → ℝ) × ℝ) := (z.1, -z.2)
  have hf (Q) : TauCeti.IsPLOn flip Q := (isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin (b+c) → ℝ) ℝ).toContinuousAffineMap Q).prodMk
      (isPLOn_neg (isPLOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ (Fin (b+c) → ℝ) ℝ).toContinuousAffineMap Q))
  have inv (z) : flip (flip z) = z := by simp [flip]
  have cap (z) : flip z ∈ heightCap g ↔ z ∈ tongueLower b c δ ε := by
    change ((z.1 ∈ D ∧ -(1:ℝ) ≤ -z.2 ∧ -z.2 ≤ 1) ∧ max (-1) ((ε - ‖splitR b c z.1‖)/δ) ≤ -z.2) ↔
      (z.1 ∈ D ∧ -(1:ℝ) ≤ z.2 ∧ z.2 ≤ 1) ∧ ε ≤ max 0 (‖splitR b c z.1‖ - δ*z.2)
    rw [max_le_iff, div_le_iff₀ hδ, le_max_iff, or_iff_right (not_le.2 he)]
    constructor
    · rintro ⟨⟨hx, hl, hu⟩, _, h⟩
      exact ⟨⟨hx, by linarith, by linarith⟩, by nlinarith⟩
    · rintro ⟨⟨hx, hl, hu⟩, h⟩
      exact ⟨⟨hx, by linarith, by linarith⟩, by linarith, by nlinarith⟩
  let e := PLEquiv.ofInverse flip flip (hf (heightCap g)) (hf (tongueLower b c δ ε))
    (fun z hz => (cap (flip z)).1 (by rw [inv]; exact hz)) (fun z hz => (cap z).2 hz)
    (fun z _ => inv z) (fun z _ => inv z)
  exact (heightCap_ball hg gb).of_plEquiv e

/-- At a positive level the common face is the graph of one explicit PL function. -/
theorem tongueGauge_eq_iff (b c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε)
    (z : (Fin (b+c) → ℝ) × ℝ) : tongueGauge b c δ z = ε ↔ z.2 = (‖splitR b c z.1‖-ε)/δ := by
  rw [tongueGauge, eq_div_iff hδ.ne']
  rcases le_total 0 (‖splitR b c z.1‖-δ*z.2) with hn | hn
  · rw [max_eq_right hn]
    constructor <;> intro e <;> nlinarith
  · rw [max_eq_left hn]
    constructor <;> intro e <;> nlinarith

/-- The graph forming the common face is a proper disk. Its boundary is exactly its intersection
with the original ambient boundary. -/
theorem tongueSeam_geometry (b c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (heδ : ε ≤ δ/2) :
    IsPLBallE (b+c) (tongueUpper b c δ ε ∩ tongueLower b c δ ε) ∧
      ∀ z ∈ tongueUpper b c δ ε ∩ tongueLower b c δ ε,
        z ∈ plBoundary (b+c) (tongueUpper b c δ ε ∩ tongueLower b c δ ε) ↔
        z ∈ plBoundary (b+c+1) (heightBox (b+c) (-1) 1) := by
  let A := closedBall (0 : Fin (b+c) → ℝ) 1 ∩ {x | ‖splitR b c x‖ ≤ δ+ε}
  let h (x : Fin (b+c) → ℝ) := (‖splitR b c x‖-ε)/δ
  let f (x : Fin (b+c) → ℝ) := (x, h x)
  have cell : IsConvexCell A := (isCell_closedBall _).inter
    (isConvexPolyhedron_norm_le (splitR b c) (ContinuousAffineMap.const ℝ _ (δ+ε)))
  have intA : (0 : Fin (b+c) → ℝ) ∈ interior A := by
    rw [show A = closedBall 0 1 ∩ {x | ‖splitR b c x‖ ≤ δ+ε} from rfl, interior_inter, interior_closedBall _ one_ne_zero]
    refine ⟨mem_ball_self one_pos, ?_⟩
    apply interior_mono (show {x | ‖splitR b c x‖ < δ+ε} ⊆ {x | ‖splitR b c x‖ ≤ δ+ε} from
      fun x (hx : ‖splitR b c x‖ < δ+ε) => show ‖splitR b c x‖ ≤ δ+ε from hx.le)
    rw [(isOpen_lt (splitR b c).continuous.norm continuous_const).interior_eq]
    simpa using add_pos hδ he
  obtain ⟨φ, hφ, hφi, hφA, _⟩ := isPLBall_of_mem_interior cell intA
  have ballA : TopComb.IsPLBallE (b+c) A := isPLBall_iff_isPLBallIn.2 ⟨φ, hφ, hφi, hφA⟩
  have hp : TauCeti.IsPLOn h A := by
    have hv := (isPLOn_norm univ).comp (isPLOn_continuousAffineMap (splitR b c).toContinuousAffineMap A)
      (fun _ _ => mem_univ _)
    exact (isPLOn_const_mul (isPLOn_add hv (UKCollar.isPLOn_const' (-ε) A)) δ⁻¹).congr
      (fun x _ => by simp [h, div_eq_inv_mul, sub_eq_add_neg])
  have eq : f '' A = tongueUpper b c δ ε ∩ tongueLower b c δ ε := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hl : tongueGauge b c δ (f x) = ε := (tongueGauge_eq_iff b c hδ he _).2 rfl
      have low : -(1:ℝ) ≤ h x := (le_div_iff₀ hδ).2 (by nlinarith [norm_nonneg (splitR b c x)])
      have up : h x ≤ 1 := (div_le_iff₀ hδ).2 (by linarith [show ‖splitR b c x‖ ≤ δ+ε from hx.2])
      exact ⟨⟨⟨hx.1, low, up⟩, hl.le⟩, ⟨⟨hx.1, low, up⟩, hl.ge⟩⟩
    · rintro ⟨⟨hz, hu⟩, _, hl⟩
      have lev := (tongueGauge_eq_iff b c hδ he z).1 (le_antisymm hu hl)
      refine ⟨z.1, ⟨hz.1, ?_⟩, Prod.ext rfl lev.symm⟩
      have up : (‖splitR b c z.1‖-ε)/δ ≤ 1 := lev ▸ hz.2.2
      change ‖splitR b c z.1‖ ≤ δ+ε
      linarith [(div_le_iff₀ hδ).1 up]
  let e := PLEquiv.ofInjOn' cell.isCompactPolyhedron ((isPLOn_id A).prodMk hp)
    (show InjOn f A from fun _ _ _ _ h => congrArg Prod.fst h) eq
  refine ⟨ballA.of_plEquiv e, fun z hz => ?_⟩
  obtain ⟨x, ex⟩ := e.toHomeomorph.surjective ⟨z, hz⟩
  have ez : (e.toHomeomorph x).val = z := congrArg Subtype.val ex
  have ef : (e.toHomeomorph x).val = f x := PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hb := heightBox_ball (b+c) (show (-1:ℝ)<1 by norm_num)
  have hbc := hb.isCompactPolyhedron'.isCompact.isClosed
  rw [← ez, e.image_plBoundary ballA, plBoundary_eq_frontier_of_finrank (by simp) ballA cell.2.isClosed,
    plBoundary_eq_frontier_of_finrank (by simp [finrank_prod]) hb hbc, cell.2.isClosed.frontier_eq, hbc.frontier_eq]
  simp only [Set.mem_sdiff, x.2, (e.toHomeomorph x).2.1.1, true_and]
  rw [ef]
  apply not_congr
  have surj : Function.Surjective (splitR b c) := fun v => ⟨Fin.append 0 v, splitR_append 0 v⟩
  have aeq : A = closedBall 0 1 ∩ splitR b c ⁻¹' closedBall 0 (δ+ε) := by
    ext v
    exact and_congr_right fun _ => mem_closedBall_zero_iff.symm
  rw [congrArg interior aeq, interior_inter, ← ((splitR b c).isOpenMap surj).preimage_interior_eq_interior_preimage
    (splitR b c).continuous, interior_closedBall _ (add_pos hδ he).ne', interior_closedBall _ one_ne_zero,
    heightBox, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
  change (x.val ∈ ball 0 1 ∧ splitR b c x.val ∈ ball 0 (δ+ε)) ↔ x.val ∈ ball 0 1 ∧ -1 < h x ∧ h x < 1
  rw [mem_ball_zero_iff]
  refine and_congr_right fun _ => ?_
  rw [mem_ball_zero_iff]
  change ‖splitR b c x.val‖ < δ+ε ↔ -1 < (‖splitR b c x.val‖-ε)/δ ∧ (‖splitR b c x.val‖-ε)/δ < 1
  rw [lt_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor
  · intro ht
    exact ⟨by nlinarith [norm_nonneg (splitR b c x.val)], by linarith⟩
  · rintro ⟨_, ht⟩
    linarith

theorem tongueSeam_ball (b c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (heδ : ε ≤ δ/2) :
    IsPLBallE (b+c) (tongueUpper b c δ ε ∩ tongueLower b c δ ε) :=
  (tongueSeam_geometry b c hδ he heδ).1

end TopComb.MW.LML
