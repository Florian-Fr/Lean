module

public import TopComb.Unknot.LMLHudsonTongue

@[expose] public section

/-!
# Ambient sides and common faces of the relative cuts

Neighborhood comparison acts on the entire ambient box and matches both open and closed
sublevels. Thus it identifies both closed sides and their common face with the concrete tongue
cut. The comparison applies separately to the two sheet-adapted height functions.
-/

noncomputable section

open Set Filter Topology Metric Module

namespace TopComb.MW.LML

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The boundary of a full-dimensional sublevel: interior points of the original ball stay
interior at every strict inequality. The equality case is checked by a transverse variation. -/
private theorem boundary_of_sign {P K : Set E} {n : ℕ} (hd : finrank ℝ E = n)
    (hP : TopComb.IsPLBallE n P) (hK : TopComb.IsPLBallE n K) {f : E → ℝ} (hf : Continuous f)
    (eq : K = P ∩ {x | f x ≤ 0}) (level : ∀ x ∈ K, f x = 0 → x ∉ interior K)
    {x : E} (hx : x ∈ K) : x ∈ plBoundary n K ↔ x ∈ plBoundary n P ∨ f x = 0 := by
  have hsub : K ⊆ P := eq.le.trans inter_subset_left
  have hc := hK.isCompactPolyhedron'.isCompact.isClosed
  have hp := hP.isCompactPolyhedron'.isCompact.isClosed
  rw [plBoundary_eq_frontier_of_finrank hd hK hc, plBoundary_eq_frontier_of_finrank hd hP hp,
    hc.frontier_eq, hp.frontier_eq]
  simp only [Set.mem_sdiff, hx, hsub hx, true_and]
  constructor
  · intro hk
    by_contra! hh
    have lt : f x < 0 := lt_of_le_of_ne (eq.le hx).2 hh.2
    apply hk
    rw [eq, interior_inter]
    refine ⟨hh.1, ?_⟩
    apply interior_mono (show {x | f x < 0} ⊆ {x | f x ≤ 0} from
      fun z (hz : f z < 0) => show f z ≤ 0 from hz.le)
    rwa [(isOpen_lt hf continuous_const).interior_eq]
  · rintro (h | h)
    · exact fun hi => h (interior_mono hsub hi)
    · exact level x hx h

theorem tongueUpper_boundary {b c : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε)
    {z : (Fin (b+c) → ℝ) × ℝ} (hz : z ∈ tongueUpper b c δ ε) :
    z ∈ plBoundary (b+c+1) (tongueUpper b c δ ε) ↔
      z ∈ plBoundary (b+c+1) (heightBox (b+c) (-1) 1) ∨ tongueGauge b c δ z = ε := by
  let f (w : (Fin (b+c) → ℝ) × ℝ) := ‖splitR b c w.1‖ - δ*w.2 - ε
  have eq : tongueUpper b c δ ε = heightBox (b+c) (-1) 1 ∩ {w | f w ≤ 0} := by
    ext w
    change (_ ∧ max 0 (_ - _) ≤ ε) ↔ _ ∧ _-_-ε ≤ 0
    rw [max_le_iff, and_iff_right he.le]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have zero (w) : f w = 0 ↔ tongueGauge b c δ w = ε := by
    rw [tongueGauge_eq_iff b c hδ he, eq_div_iff hδ.ne']
    unfold f
    constructor <;> intro h <;> nlinarith
  have lev (w) (_ : w ∈ tongueUpper b c δ ε) (h : f w = 0) (hi : w ∈ interior (tongueUpper b c δ ε)) : False := by
    obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    have bad : (w.1, w.2-r/2) ∈ ball w r := by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
      exact max_lt hr (half_lt_self hr)
    have hbad : f (w.1,w.2-r/2) ≤ 0 := (eq.le (hh bad)).2
    change ‖splitR b c w.1‖ - δ*(w.2-r/2)-ε ≤ 0 at hbad
    dsimp [f] at h
    nlinarith [mul_pos hδ hr]
  exact (boundary_of_sign (by simp [finrank_prod]) (heightBox_ball _ (by norm_num)) (tongueUpper_ball b c δ he)
    (show Continuous f by dsimp [f]; fun_prop) eq lev hz).trans (or_congr_right (zero z))

theorem tongueLower_boundary {b c : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (heδ : ε ≤ δ/2)
    {z : (Fin (b+c) → ℝ) × ℝ} (hz : z ∈ tongueLower b c δ ε) :
    z ∈ plBoundary (b+c+1) (tongueLower b c δ ε) ↔
      z ∈ plBoundary (b+c+1) (heightBox (b+c) (-1) 1) ∨ tongueGauge b c δ z = ε := by
  let f (w : (Fin (b+c) → ℝ) × ℝ) := ε-(‖splitR b c w.1‖ - δ*w.2)
  have eq : tongueLower b c δ ε = heightBox (b+c) (-1) 1 ∩ {w | f w ≤ 0} := by
    ext w
    change (_ ∧ ε ≤ max 0 (_ - _)) ↔ _ ∧ ε-(_-_) ≤ 0
    rw [le_max_iff, or_iff_right (not_le.2 he)]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith
  have zero (w) : f w = 0 ↔ tongueGauge b c δ w = ε := by
    rw [tongueGauge_eq_iff b c hδ he, eq_div_iff hδ.ne']
    unfold f
    constructor <;> intro h <;> nlinarith
  have lev (w) (_ : w ∈ tongueLower b c δ ε) (h : f w = 0) (hi : w ∈ interior (tongueLower b c δ ε)) : False := by
    obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hi)
    have bad : (w.1, w.2+r/2) ∈ ball w r := by
      rw [mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact max_lt hr (half_lt_self hr)
    have hbad : f (w.1,w.2+r/2) ≤ 0 := (eq.le (hh bad)).2
    change ε-(‖splitR b c w.1‖ - δ*(w.2+r/2)) ≤ 0 at hbad
    dsimp [f] at h
    nlinarith [mul_pos hδ hr]
  exact (boundary_of_sign (by simp [finrank_prod]) (heightBox_ball _ (by norm_num)) (tongueLower_ball b c hδ he heδ)
    (show Continuous f by dsimp [f]; fun_prop) eq lev hz).trans (or_congr_right (zero z))

abbrev cutSide (P : Set E) (f : E → ℝ) (ε : ℝ) (side : Bool) : Set E :=
  {x ∈ P | if side then f x ≤ ε else ε ≤ f x}

abbrev cutLevel (P : Set E) (f : E → ℝ) (ε : ℝ) : Set E := {x ∈ P | f x = ε}

/-- Both ambient pieces and their entire common face, with the pointwise boundary of each piece. -/
structure LevelCutGeometry (n : ℕ) (P : Set E) (f : E → ℝ) (ε : ℝ) : Prop where
  side_ball : ∀ s, TopComb.IsPLBallE (n+1) (cutSide P f ε s)
  face_ball : TopComb.IsPLBallE n (cutLevel P f ε)
  boundary : ∀ s, ∀ x ∈ cutSide P f ε s, x ∈ plBoundary (n+1) (cutSide P f ε s) ↔
    x ∈ plBoundary (n+1) P ∨ f x = ε
  face_boundary : ∀ x ∈ cutLevel P f ε, x ∈ plBoundary n (cutLevel P f ε) ↔ x ∈ plBoundary (n+1) P

/-- The concrete cone cuts satisfy all the ambient-side conditions. -/
theorem tongueCutGeometry (b c : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) (heδ : ε ≤ δ/2) :
    LevelCutGeometry (b+c) (heightBox (b+c) (-1) 1) (tongueGauge b c δ) ε := by
  have both : cutLevel (heightBox (b+c) (-1) 1) (tongueGauge b c δ) ε =
      tongueUpper b c δ ε ∩ tongueLower b c δ ε := by
    ext w
    constructor
    · rintro ⟨hw, eq⟩
      exact ⟨⟨hw, eq.le⟩, hw, eq.ge⟩
    · exact fun h => ⟨h.1.1, le_antisymm h.1.2 h.2.2⟩
  refine ⟨fun s => ?_, both ▸ tongueSeam_ball b c hδ he heδ, fun s x hx => ?_, ?_⟩
  · cases s
    · exact tongueLower_ball b c hδ he heδ
    · exact tongueUpper_ball b c δ he
  · cases s
    · exact tongueLower_boundary hδ he heδ hx
    · exact tongueUpper_boundary hδ he hx
  · rw [both]
    exact (tongueSeam_geometry b c hδ he heδ).2

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Transfer both sides, their complete intersection, and their boundary traces along one
ambient homeomorphism matching the weak and strict sublevels. -/
theorem LevelCutGeometry.of_plEquiv {n : ℕ} {P : Set E} {Q : Set F} {f : E → ℝ} {g : F → ℝ} {ε : ℝ}
    (h : LevelCutGeometry n P f ε) (hp : TopComb.IsPLBallE (n+1) P) (e : PLEquiv P Q)
    (matchLevel : ∀ x : P, (f x ≤ ε ↔ g (e.toHomeomorph x) ≤ ε) ∧ (f x < ε ↔ g (e.toHomeomorph x) < ε)) :
    LevelCutGeometry n Q g ε := by
  have eq (x : P) : g (e.toHomeomorph x) = ε ↔ f x = ε := by
    rw [le_antisymm_iff, le_antisymm_iff]
    exact and_congr (matchLevel x).1.symm (not_lt.symm.trans ((matchLevel x).2.not.symm.trans not_lt))
  have hs (s) : e.MapsPair (cutSide P f ε s) (cutSide Q g ε s) := by
    intro x
    refine and_congr (iff_of_true (e.toHomeomorph x).2 x.2) ?_
    cases s
    · exact not_lt.symm.trans ((matchLevel x).2.not.symm.trans not_lt)
    · exact (matchLevel x).1.symm
  let a (s) := e.restrictPair (show cutSide P f ε s ⊆ P from fun _ h => h.1)
      (show cutSide Q g ε s ⊆ Q from fun _ h => h.1) (hs s)
  have hf : e.MapsPair (cutLevel P f ε) (cutLevel Q g ε) := fun x =>
    and_congr (iff_of_true (e.toHomeomorph x).2 x.2) (eq x)
  let t := e.restrictPair (show cutLevel P f ε ⊆ P from fun _ h => h.1)
    (show cutLevel Q g ε ⊆ Q from fun _ h => h.1) hf
  refine ⟨fun s => (h.side_ball s).of_plEquiv (a s), h.face_ball.of_plEquiv t, fun s y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨w, ew⟩ := (a s).toHomeomorph.surjective ⟨y, hy⟩
    let x : P := ⟨w, w.2.1⟩
    have close : ((a s).toHomeomorph w : F) = e.toHomeomorph x := PLEquiv.restrictPair_apply e
      (show cutSide P f ε s ⊆ P from fun _ h => h.1) (show cutSide Q g ε s ⊆ Q from fun _ h => h.1) (hs s) w
    have ewy : ((a s).toHomeomorph w : F) = y := congrArg Subtype.val ew
    rw [← ewy, (a s).image_plBoundary (h.side_ball s), h.boundary s w w.2, close,
      e.image_plBoundary hp, eq x]
  · obtain ⟨w, ew⟩ := t.toHomeomorph.surjective ⟨y, hy⟩
    have ewy : (t.toHomeomorph w : F) = y := congrArg Subtype.val ew
    have close : (t.toHomeomorph w : F) = e.toHomeomorph ⟨w, w.2.1⟩ := PLEquiv.restrictPair_apply e
      (show cutLevel P f ε ⊆ P from fun _ h => h.1) (show cutLevel Q g ε ⊆ Q from fun _ h => h.1) hf w
    rw [← ewy, t.image_plBoundary h.face_ball, h.face_boundary w w.2, close, e.image_plBoundary hp]

/-- Every sufficiently small level of a sheet-adapted neighborhood function for the meridian
tongue has two ambient balls, a ball as common face, and precisely the model boundary traces. -/
theorem eventually_tongueCutGeometry {b c : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {H : Set ((Fin (b+c) → ℝ) × ℝ)} {ψ : ((Fin (b+c) → ℝ) × ℝ) → ℝ}
    (zero : ∀ z ∈ heightBox (b+c) (-1) 1, tongueGauge b c δ z = 0 ↔ z ∈ H)
    (hψ : IsNbhdFn (heightBox (b+c) (-1) 1) H ψ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), LevelCutGeometry (b+c) (heightBox (b+c) (-1) 1) ψ ε := by
  let B := heightBox (b+c) (-1) 1
  have hb := heightBox_ball (b+c) (show -(1:ℝ) < 1 by norm_num)
  have comp := eventually_exists_sublevel_equiv_rel hb.isCompactPolyhedron'
    (isPLOn_tongueGauge b c δ B) hψ.1 (fun _ _ => le_max_left _ _) hψ.2.1
    (fun z hz => (zero z hz).trans (hψ.2.2 z hz).symm) (V := fun e : Empty => e.elim)
    (fun e => e.elim) (fun e => e.elim)
  filter_upwards [comp, self_mem_nhdsWithin, (eventually_lt_nhds (half_pos hδ)).filter_mono nhdsWithin_le_nhds]
    with ε ⟨u, v, hu, hv, mu, mv, vu, uv, lev, _⟩ he hsmall
  exact (tongueCutGeometry b c hδ he hsmall.le).of_plEquiv hb
    (PLEquiv.ofInverse u v hu hv mu mv vu uv) (fun x => lev x x.2)

end TopComb.MW.LML
