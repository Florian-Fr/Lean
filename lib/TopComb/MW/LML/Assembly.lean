module

public import TopComb.MW.LML.AssemblyData

@[expose] public section

/-!
# Gluing the relative local model

Glue the lower product chart to the parametrization of the upper ball pair along the
closed common face. The open cut separates points strictly below the face from the
entire upper chart. The exact intersection of the fixed-sheet chart with the given
annulus gives the half-open avoidance condition after gluing.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti Model

variable {d ni nr k : ℕ} {D : SurgeryData d ni nr k}
  {A : (Fin (k + 1) → ℝ) × ℝ → Fin nr → ℝ} {T : ParametrizedTube D A}

private theorem qPart_mem {z : D.ModelPt} (hz : z ∈ modelBox k D.q' D.ca D.β) :
    SurgeryData.qPart z ∈ qBox k D.q' D.β :=
  ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2.2⟩

private theorem ribbonPoint_mem {r : (Fin (k + 1) → ℝ) × (Fin D.q' → ℝ)}
    (hr : r ∈ tubeDomain k D.q') : (r.1, r.2, (0 : Fin D.β → ℝ)) ∈ qBox k D.q' D.β := by
  have hx : ‖r.1‖ = 1 := mem_sphere_zero_iff_norm.1 hr.1
  exact ⟨by linarith, mem_closedBall_zero_iff.1 hr.2, by simp⟩

/-- Injectivity and the chart's trace determine the entire inverse image of the
slice manifold, including the transverse coordinate `b`. -/
theorem FixedChart.mem_slice_iff (Q : FixedChart T) {p : QPoint k D.q' D.β}
    (hp : p ∈ qBox k D.q' D.β) : Q.map p ∈ D.M ↔ p.2.2 = 0 ∧ ‖p.1‖ = 1 := by
  constructor
  · intro h
    have ht : Q.map p ∈ T.tube '' tubeDomain k D.q' :=
      Q.trace_eq ▸ ⟨mem_image_of_mem _ hp, h⟩
    obtain ⟨r, hr, he⟩ := ht
    have heq := Q.inj hp (ribbonPoint_mem hr) (he.symm.trans (Q.ribbon r hr).symm)
    rw [heq]
    exact ⟨rfl, mem_sphere_zero_iff_norm.1 hr.1⟩
  · rintro ⟨hb, hx⟩
    have hr : (p.1, p.2.1) ∈ tubeDomain k D.q' :=
      ⟨mem_sphere_zero_iff_norm.2 hx, mem_closedBall_zero_iff.2 hp.2.1⟩
    have he : Q.map p = T.tube (p.1, p.2.1) := by
      calc
        Q.map p = Q.map (p.1, p.2.1, 0) := by rw [← hb]
        _ = _ := Q.ribbon _ hr
    rw [he]
    exact (T.mapsTo hr).1

/-- Truncating the terminal ribbon gives strict avoidance at every earlier time.
Injectivity of the *given* annulus is used at the common endpoint. -/
theorem FixedChart.disjoint_initial (Q : FixedChart T)
    (hi : InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1))
    (hm : MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) :
    Disjoint (Q.map '' qBox k D.q' D.β) (A '' (CubeBd (k + 1) ×ˢ Ico 0 (1 - 2 * T.ε))) := by
  rw [Set.disjoint_left]
  rintro _ hv ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  have hfull : (x, t) ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hx, ht.1, by linarith [ht.2, T.ε_pos]⟩
  have htube : A (x, t) ∈ T.tube '' tubeDomain k D.q' :=
    Q.trace_eq ▸ ⟨hv, (hm hfull).1⟩
  have hterm : A (x, t) ∈ A '' (CubeBd (k + 1) ×ˢ Icc (1 - 2 * T.ε) 1) :=
    T.terminal ▸ ⟨htube, mem_image_of_mem _ hfull⟩
  obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, he⟩ := hterm
  have hsfull : (y, s) ∈ CubeBd (k + 1) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hy, by linarith [hs.1, T.ε_le], hs.2⟩
  have htime : s = t := congrArg Prod.snd (hi hsfull hfull he)
  linarith [ht.2, hs.1]

/-- The fixed-sheet chart retains the annular ray, including its terminal corner. -/
theorem FixedChart.ray (Q : FixedChart T) (x : CubeBd (k + 1)) (t : ℝ) (ht : t ∈ Icc 0 2) :
    Q.map ((x : Fin (k + 1) → ℝ), t • (fun _ => (1 : ℝ)), 0) = A (x, 1 - T.ε * t) := by
  have hn : ‖t • (fun _ : Fin D.q' => (1 : ℝ))‖ ≤ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro j
    simpa only [Pi.smul_apply, smul_eq_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  exact (Q.ribbon ((x : Fin (k + 1) → ℝ), _) ⟨x.2, mem_closedBall_zero_iff.2 hn⟩).trans
    (T.ray x t ht)

private def qPartLinear (D : SurgeryData d ni nr k) : D.ModelPt →ₗ[ℝ] QPoint k D.q' D.β where
  toFun := SurgeryData.qPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def uPartLinear (D : SurgeryData d ni nr k) : D.ModelPt →ₗ[ℝ] ℝ × (Fin D.ca → ℝ) where
  toFun := SurgeryData.uPart
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem lowerMap_pl (Q : FixedChart T) (C : VerticalCut D) :
    IsPiecewiseAffineOn (lowerMap Q C) (modelSlab k D.q' D.ca D.β) := by
  let proj := (qPartLinear D).toContinuousLinearMap.toContinuousAffineMap
  let vert := (C.ψ.comp (uPartLinear D)).toContinuousLinearMap.toContinuousAffineMap
  exact (Q.pl.comp (isPiecewiseAffineOn_continuousAffineMap proj (modelSlab k D.q' D.ca D.β))
    (fun _ hz => qPart_mem hz.1)).prodMk (isPiecewiseAffineOn_continuousAffineMap vert _)

theorem lowerMap_inj (Q : FixedChart T) (C : VerticalCut D) :
    InjOn (lowerMap Q C) (modelSlab k D.q' D.ca D.β) := by
  intro x hx y hy he
  have hq := Q.inj (qPart_mem hx.1) (qPart_mem hy.1) (congrArg Prod.fst he)
  have hu := C.ψ_inj (congrArg Prod.snd he)
  exact congrArg₂ (fun (q : QPoint k D.q' D.β) (v : ℝ × (Fin D.ca → ℝ)) =>
    (v.1, q.1, q.2.1, v.2, q.2.2)) hq hu

private theorem lower_ball (Q : FixedChart T) (C : VerticalCut D) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) : lowerMap Q C z ∈ ball 0 1 := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  exact ⟨mem_ball_zero_iff.1 (Q.mapsTo (qPart_mem hz.1)), mem_ball_zero_iff.1 (C.lower_mem z hz).2⟩

theorem lowerMap_moving (Q : FixedChart T) (C : VerticalCut D) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) :
    lowerMap Q C z ∈ D.fi '' Cube ni ↔ z ∈ P0 k D.q' D.ca D.β := by
  have hq := qPart_mem hz.1
  have hs : |z.s| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hz.1.1], hz.2⟩
  exact ((D.vert _ (ball_subset_closedBall (Q.mapsTo hq)) _ (C.lower_mem z hz).1).trans
    (Q.mem_slice_iff hq)).trans (mem_P0_iff_of_abs_s_le hs).symm

private theorem lower_fixed (Q : FixedChart T) (C : VerticalCut D) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) :
    lowerMap Q C z ∈ Cube nr ×ˢ {0} ↔ z ∈ Q0 k D.q' D.ca D.β := by
  constructor
  · intro h
    have he : SurgeryData.uPart z = 0 := C.ψ_inj (h.2.trans C.ψ.map_zero.symm)
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · intro h
    have he : SurgeryData.uPart z = 0 := Prod.ext h.1 h.2
    exact ⟨ball_subset_closedBall (Q.mapsTo (qPart_mem hz.1)),
      (congrArg C.ψ he).trans C.ψ.map_zero⟩

private theorem lower_off (Q : FixedChart T) (C : VerticalCut D) {z : D.ModelPt}
    (hz : z ∈ modelSlab k D.q' D.ca D.β) : lowerMap Q C z ∉ D.others ∪ D.Ξ := by
  have hq := qPart_mem hz.1
  rintro (ho | hΞ)
  · exact D.not_mem_others_of_slab (ball_subset_closedBall (Q.mapsTo hq)) (C.lower_mem z hz).1
      (Q.off _ hq) ho
  · have hv : C.ψ (SurgeryData.uPart z) = 0 := (D.Ξ_sub hΞ).2
    exact Q.off _ hq (by simpa only [lowerMap, hv] using hΞ)

private theorem zero_mem_cut (C : VerticalCut D) : (0 : Fin (d - nr) → ℝ) ∈ C.cut :=
  C.window ⟨0, by norm_num [U1], C.ψ.map_zero⟩

variable {Q : FixedChart T} {C : VerticalCut D}

/-- The lower product and upper embedding glued along the face at height `1/2`. -/
def UpperChart.glue (H : UpperChart Q C) (z : D.ModelPt) :=
  if z.s ≤ 1 / 2 then lowerMap Q C z else H.map z

private theorem glue_lower (H : UpperChart Q C) {z : D.ModelPt} (hs : z.s ≤ 1 / 2) :
    H.glue z = lowerMap Q C z := by simp only [UpperChart.glue, hs, ↓reduceIte]

private theorem glue_upper (H : UpperChart Q C) {z : D.ModelPt} (hz : z ∈ upperBox D) :
    H.glue z = H.map z := by
  by_cases hs : z.s ≤ 1 / 2
  · exact (glue_lower H hs).trans (H.seam z hz.1 (le_antisymm hs hz.2)).symm
  · simp only [UpperChart.glue, hs, ↓reduceIte]

/-- A finite polyhedral cover for a map given on two convex polyhedral patches.
Clipping each affine cell to its own patch makes the conclusion valid right up to
the common boundary, for any domain `V`. -/
private theorem pl_on_two_patches {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V L U : Set E} {f : E → F}
    (hL : IsConvexPolyhedron L) (hU : IsConvexPolyhedron U) (hc : V ⊆ L ∪ U)
    (hl : IsPiecewiseAffineOn f (V ∩ L)) (hu : IsPiecewiseAffineOn f (V ∩ U)) :
    IsPiecewiseAffineOn f V := by
  obtain ⟨n, C₁, B₁, hC₁, hcov₁, heq₁⟩ := isPiecewiseAffineOn_iff.1 hl
  obtain ⟨m, C₂, B₂, hC₂, hcov₂, heq₂⟩ := isPiecewiseAffineOn_iff.1 hu
  refine isPiecewiseAffineOn_of_finite (ι := Fin n ⊕ Fin m)
    (C := Sum.elim (fun i => L ∩ C₁ i) (fun i => U ∩ C₂ i)) (A := Sum.elim B₁ B₂) ?_ ?_ ?_
  · rintro (i | i)
    · exact hL.inter (hC₁ i)
    · exact hU.inter (hC₂ i)
  · intro x hx
    rcases hc hx with hl | hu
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov₁ ⟨hx, hl⟩)
      exact mem_iUnion.2 ⟨Sum.inl i, hl, hi⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov₂ ⟨hx, hu⟩)
      exact mem_iUnion.2 ⟨Sum.inr i, hu, hi⟩
  · rintro (i | i) x ⟨hx, hpatch, hcell⟩
    · exact heq₁ i ⟨⟨hx, hpatch⟩, hcell⟩
    · exact heq₂ i ⟨⟨hx, hpatch⟩, hcell⟩

private theorem glue_pl (H : UpperChart Q C) : IsPiecewiseAffineOn H.glue (modelBox k D.q' D.ca D.β) := by
  let ht : D.ModelPt →ᴬ[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ _).toContinuousAffineMap
  let c := ContinuousAffineMap.const ℝ D.ModelPt (1 / 2 : ℝ)
  have hl : IsConvexPolyhedron {z : D.ModelPt | z.s ≤ 1 / 2} := by
    convert isConvexPolyhedron_setOf_le (ht - c) using 1
    ext z
    exact (sub_nonpos : (z.s - 1 / 2 ≤ 0) ↔ _).symm
  have hu : IsConvexPolyhedron {z : D.ModelPt | 1 / 2 ≤ z.s} := by
    convert isConvexPolyhedron_setOf_le (c - ht) using 1
    ext z
    exact (sub_nonpos : (1 / 2 - z.s ≤ 0) ↔ _).symm
  exact pl_on_two_patches hl hu (fun z _ => le_total z.s (1 / 2))
    ((lowerMap_pl Q C).congr fun _ hz => glue_lower H hz.2) (H.pl.congr fun _ hz => glue_upper H hz)

private theorem glue_inj (H : UpperChart Q C) : InjOn H.glue (modelBox k D.q' D.ca D.β) := by
  intro x hx y hy he
  have sep : ∀ a ∈ modelBox k D.q' D.ca D.β, a.s < 1 / 2 →
      ∀ b ∈ upperBox D, H.glue a ≠ H.glue b := by
    intro a ha hs b hb heq
    rw [glue_lower H hs.le, glue_upper H hb] at heq
    exact H.outside b hb ((congrArg Prod.snd heq) ▸ C.below_mem_cut a ⟨ha, hs.le⟩ hs)
  rcases lt_or_ge x.s (1 / 2) with hxl | hxu <;> rcases lt_or_ge y.s (1 / 2) with hyl | hyu
  · rw [glue_lower H hxl.le, glue_lower H hyl.le] at he
    exact lowerMap_inj Q C ⟨hx, hxl.le⟩ ⟨hy, hyl.le⟩ he
  · exact (sep x hx hxl y ⟨hy, hyu⟩ he).elim
  · exact (sep y hy hyl x ⟨hx, hxu⟩ he.symm).elim
  · rw [glue_upper H ⟨hx, hxu⟩, glue_upper H ⟨hy, hyu⟩] at he
    exact H.inj ⟨hx, hxu⟩ ⟨hy, hyu⟩ he

/-- The glued embedding supplies all four local model clauses, with the identity
parametrization of the core. -/
theorem UpperChart.conclusion (H : UpperChart Q C) (hend : ∀ x ∈ CubeBd (k + 1), A (x, 1) = D.u x) :
    LMLFConclusion D H.glue Q.map C.ψ (PLEquiv.refl _) := by
  refine ⟨glue_pl H, glue_inj H, ?_, ?_, ?_, ?_, ?_, Q.pl, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rcases le_total z.s (1 / 2) with hl | hu
    · rw [glue_lower H hl]
      exact lower_ball Q C ⟨hz, hl⟩
    · rw [glue_upper H ⟨hz, hu⟩]
      exact H.mapsTo ⟨hz, hu⟩
  · intro z hz
    rcases le_total z.s (1 / 2) with hl | hu
    · rw [glue_lower H hl]
      exact lowerMap_moving Q C ⟨hz, hl⟩
    · rw [glue_upper H ⟨hz, hu⟩]
      exact H.moving z ⟨hz, hu⟩
  · intro z hz
    rcases le_total z.s (1 / 2) with hl | hu
    · rw [glue_lower H hl]
      exact lower_fixed Q C ⟨hz, hl⟩
    · rw [glue_upper H ⟨hz, hu⟩]
      constructor
      · intro h
        exact (H.outside z ⟨hz, hu⟩ (h.2.symm ▸ zero_mem_cut C)).elim
      · intro h
        have hs : z.s = 0 := h.1
        linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    rcases le_total z.s (1 / 2) with hl | hu
    · rw [glue_lower H hl]
      exact lower_off Q C ⟨hz, hl⟩
    · rw [glue_upper H ⟨hz, hu⟩]
      rintro (h | h)
      · exact H.off z ⟨hz, hu⟩ h
      · have he : (H.map z).2 = 0 := (D.Ξ_sub h).2
        exact H.outside z ⟨hz, hu⟩ (he.symm ▸ zero_mem_cut C)
  · intro x
    have hr := Q.ray x 0 (by norm_num)
    have he : Q.map ((x : Fin (k + 1) → ℝ), 0, 0) = D.u x := by
      simpa only [zero_smul, mul_zero, sub_zero, hend x x.2] using hr
    rw [glue_lower H (by change (0 : ℝ) ≤ 1 / 2; norm_num)]
    change (Q.map ((x : Fin (k + 1) → ℝ), 0, 0), C.ψ 0) = (D.u x, 0)
    exact Prod.ext he C.ψ.map_zero
  · intro z hz
    exact ⟨ball_subset_closedBall (Q.mapsTo (qPart_mem hz.1)), (C.lower_mem z hz).1,
      glue_lower H hz.2⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hm
    rw [glue_upper H hz] at hm
    exact H.outside z hz (C.window hm.2)

/-- The image of the glued box avoids the half-open initial annulus. This covers
all of the upper half by separation from the fixed sheet. -/
theorem UpperChart.disjoint_initial (H : UpperChart Q C)
    (hi : InjOn A (CubeBd (k + 1) ×ˢ Icc 0 1))
    (hm : MapsTo A (CubeBd (k + 1) ×ˢ Icc 0 1) (D.M ∩ ball 0 1)) :
    Disjoint (H.glue '' modelBox k D.q' D.ca D.β)
      ((fun p => (A p, (0 : Fin (d - nr) → ℝ))) '' (CubeBd (k + 1) ×ˢ Ico 0 (1 - 2 * T.ε))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, he⟩
  rcases le_total z.s (1 / 2) with hl | hu
  · rw [glue_lower H hl] at he
    exact Set.disjoint_left.1 (Q.disjoint_initial hi hm) (mem_image_of_mem _ (qPart_mem hz))
      ⟨p, hp, congrArg Prod.fst he⟩
  · rw [glue_upper H ⟨hz, hu⟩] at he
    exact H.outside z ⟨hz, hu⟩ ((congrArg Prod.snd he) ▸ zero_mem_cut C)

end TopComb.MW.LinearFrame.LML
