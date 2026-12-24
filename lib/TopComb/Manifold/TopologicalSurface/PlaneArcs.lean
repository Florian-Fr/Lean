module

public import TopComb.Manifold.TopologicalSurface.Attach
public import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Arcs in the plane

Two points of a space are joined by an arc in a subset `S` when they are the end points of an
injective path in `S`. This relation is transitive, so that two points of a connected open subset
of the plane are joined by an arc. With the theorem that an arc does not separate the plane, and
with the Schoenflies theorem with prescribed boundary values, every arc in the plane is flat: after
shortening it a little at both ends it is carried onto a segment of the real axis by a
homeomorphism of the plane (`TopComb.Surface.exists_homeomorph_arc`).

## Main definitions and results

* `TopComb.Surface.ArcJoined`: two points are equal or are joined by an arc in a set.
* `TopComb.Surface.exists_trim`: a piece of a path between two disjoint closed sets.
* `TopComb.Surface.exists_homeomorph_circle`: the Schoenflies theorem for the plane, with
  prescribed boundary values.
* `TopComb.Surface.exists_homeomorph_theta`: two arcs with common end points as the bottom side and
  the union of the other sides of a rectangle.
* `TopComb.Surface.exists_homeomorph_arc`: flatness of arcs in the plane.
-/

@[expose] public section

open Set Topology Function TauCeti

noncomputable section

namespace TopComb.Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S S' : Set X} {x y z : X}

/-! ### Joining points by arcs -/

/-- `f` is an arc in `S`, parametrized by the interval `[a, b]`. -/
structure IsArc (S : Set X) (f : ℝ → X) (a b : ℝ) : Prop where
  lt : a < b
  cont : ContinuousOn f (Icc a b)
  inj : InjOn f (Icc a b)
  mem : MapsTo f (Icc a b) S

theorem IsArc.mono {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) (hS : S ⊆ S') : IsArc S' f a b :=
  ⟨h.lt, h.cont, h.inj, fun _ ht => hS (h.mem ht)⟩

theorem IsArc.sub {f : ℝ → X} {a b c d : ℝ} (h : IsArc S f a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) : IsArc S f c d :=
  have hs : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
  ⟨hcd, h.cont.mono hs, h.inj.mono hs, fun _ ht => h.mem (hs ht)⟩

theorem IsArc.map {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) {φ : X → Y} {T : Set Y}
    (hφ : ContinuousOn φ S) (hi : InjOn φ S) (hT : MapsTo φ S T) : IsArc T (φ ∘ f) a b :=
  ⟨h.lt, hφ.comp h.cont h.mem, hi.comp h.inj h.mem, hT.comp h.mem⟩

/-- An arc run backwards. -/
theorem IsArc.reverse {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) :
    IsArc S (fun t => f (-t)) (-b) (-a) := by
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-b) (-a)) (Icc a b) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact ⟨by linarith [h.lt], h.cont.comp continuous_neg.continuousOn hm,
    h.inj.comp neg_injective.injOn hm, fun t ht => h.mem (hm ht)⟩

/-- An arc run at another speed. -/
theorem IsArc.affine {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) {c d : ℝ} (hcd : c < d) :
    IsArc S (fun t => f (a + (t - c) / (d - c) * (b - a))) c d := by
  have hd : 0 < d - c := by linarith
  have hb : 0 < b - a := by linarith [h.lt]
  have hm : MapsTo (fun t : ℝ => a + (t - c) / (d - c) * (b - a)) (Icc c d) (Icc a b) := by
    intro t ht
    have h1 : 0 ≤ (t - c) / (d - c) := div_nonneg (by linarith [ht.1]) hd.le
    have h2 : (t - c) / (d - c) ≤ 1 := by rw [div_le_one hd]; linarith [ht.2]
    constructor <;> nlinarith
  refine ⟨hcd, h.cont.comp (by fun_prop) hm, h.inj.comp ?_ hm, fun t ht => h.mem (hm ht)⟩
  intro s _ t _ hst
  have h1 : (s - c) / (d - c) * (b - a) = (t - c) / (d - c) * (b - a) := by
    simpa using hst
  have h2 := mul_right_cancel₀ hb.ne' h1
  have h3 := (div_left_inj₀ hd.ne').1 h2
  linarith

/-- Two points of `S` are equal or are the end points of an arc in `S`. -/
def ArcJoined (S : Set X) (x y : X) : Prop :=
  x ∈ S ∧ (x = y ∨ ∃ (f : ℝ → X) (a b : ℝ), IsArc S f a b ∧ f a = x ∧ f b = y)

theorem ArcJoined.refl (h : x ∈ S) : ArcJoined S x x := ⟨h, .inl rfl⟩

theorem ArcJoined.mono (h : ArcJoined S x y) (hS : S ⊆ S') : ArcJoined S' x y :=
  ⟨hS h.1, h.2.imp_right fun ⟨f, a, b, hf, h1, h2⟩ => ⟨f, a, b, hf.mono hS, h1, h2⟩⟩

theorem ArcJoined.mem_right (h : ArcJoined S x y) : y ∈ S := by
  rcases h.2 with rfl | ⟨f, a, b, hf, -, rfl⟩
  · exact h.1
  · exact hf.mem ⟨hf.lt.le, le_rfl⟩

theorem ArcJoined.symm (h : ArcJoined S x y) : ArcJoined S y x := by
  refine ⟨h.mem_right, ?_⟩
  rcases h.2 with rfl | ⟨f, a, b, hf, h1, h2⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, _, hf.reverse, by simpa using h2, by simpa using h1⟩

theorem ArcJoined.map (h : ArcJoined S x y) {φ : X → Y} {T : Set Y}
    (hφ : ContinuousOn φ S) (hi : InjOn φ S) (hT : MapsTo φ S T) :
    ArcJoined T (φ x) (φ y) := by
  refine ⟨hT h.1, ?_⟩
  rcases h.2 with rfl | ⟨f, a, b, hf, h1, h2⟩
  · exact .inl rfl
  · exact .inr ⟨_, _, _, hf.map hφ hi hT, congrArg φ h1, congrArg φ h2⟩

theorem IsArc.arcJoined {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) : ArcJoined S (f a) (f b) :=
  ⟨h.mem ⟨le_rfl, h.lt.le⟩, .inr ⟨f, a, b, h, rfl, rfl⟩⟩

theorem ArcJoined.exists_isArc (h : ArcJoined S x y) (hxy : x ≠ y) :
    ∃ (f : ℝ → X) (a b : ℝ), IsArc S f a b ∧ f a = x ∧ f b = y := h.2.resolve_left hxy

theorem IsArc.isCompact_image {f : ℝ → X} {a b : ℝ} (h : IsArc S f a b) :
    IsCompact (f '' Icc a b) := isCompact_Icc.image_of_continuousOn h.cont

/-- **Concatenation of arcs.** Two arcs that meet only in the end point of the first and the initial
point of the second. -/
theorem IsArc.trans {f g : ℝ → X} {a b c d : ℝ} (hf : IsArc S f a b) (hg : IsArc S g c d)
    (h : f b = g c) (hd : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, f s = g t → s = b ∧ t = c) :
    ∃ k : ℝ → X, IsArc S k a (b + (d - c)) ∧ k a = f a ∧ k (b + (d - c)) = g d := by
  classical
  have hab := hf.lt
  have hcd := hg.lt
  let k : ℝ → X := fun t => if t ≤ b then f t else g (c + (t - b))
  have k1 : ∀ t, t ≤ b → k t = f t := fun t ht => ite_eq_left ht
  have k2 : ∀ t, b ≤ t → k t = g (c + (t - b)) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [k1 _ le_rfl, h]; simp
    · exact ite_eq_right (not_le.2 ht)
  have hsplit : Icc a (b + (d - c)) = Icc a b ∪ Icc b (b + (d - c)) :=
    (Icc_union_Icc_eq_Icc hab.le (by linarith)).symm
  have hm : MapsTo (fun t : ℝ => c + (t - b)) (Icc b (b + (d - c))) (Icc c d) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨k, ⟨by linarith, ?_, ?_, ?_⟩, k1 a hab.le, ?_⟩
  · rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hf.cont.congr fun t ht => k1 t ht.2
    · exact (hg.cont.comp (by fun_prop) hm).congr fun t ht => k2 t ht.1
  · intro s hs t ht hst
    rcases le_total s b with hsb | hsb <;> rcases le_total t b with htb | htb
    · rw [k1 s hsb, k1 t htb] at hst
      exact hf.inj ⟨hs.1, hsb⟩ ⟨ht.1, htb⟩ hst
    · rw [k1 s hsb, k2 t htb] at hst
      obtain ⟨h1, h2⟩ := hd s ⟨hs.1, hsb⟩ _ (hm ⟨htb, ht.2⟩) hst
      simp only at h2; linarith
    · rw [k2 s hsb, k1 t htb] at hst
      obtain ⟨h1, h2⟩ := hd t ⟨ht.1, htb⟩ _ (hm ⟨hsb, hs.2⟩) hst.symm
      simp only at h2; linarith
    · rw [k2 s hsb, k2 t htb] at hst
      have := hg.inj (hm ⟨hsb, hs.2⟩) (hm ⟨htb, ht.2⟩) hst
      simp only at this; linarith
  · intro t ht
    rcases le_total t b with htb | htb
    · rw [k1 t htb]; exact hf.mem ⟨ht.1, htb⟩
    · rw [k2 t htb]; exact hg.mem (hm ⟨htb, ht.2⟩)
  · rw [k2 _ (by linarith)]; congr 1; ring

/-- **Arc joining is transitive** in a Hausdorff space. -/
theorem ArcJoined.trans [T2Space X] (h : ArcJoined S x y) (h' : ArcJoined S y z) :
    ArcJoined S x z := by
  rcases h.2 with rfl | ⟨f, a, b, hf, rfl, rfl⟩
  · exact h'
  rcases h'.2 with rfl | ⟨g, c, d, hg, hgc, rfl⟩
  · exact h
  -- the first point of the first arc on the second one
  let T : Set ℝ := Icc a b ∩ f ⁻¹' (g '' Icc c d)
  have hT : IsClosed T := hf.cont.preimage_isClosed_of_isClosed isClosed_Icc
    hg.isCompact_image.isClosed
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset hT inter_subset_left
  have hTn : T.Nonempty := ⟨b, ⟨hf.lt.le, le_rfl⟩, c, ⟨le_rfl, hg.lt.le⟩, hgc⟩
  obtain ⟨t₀, ⟨ht₀, s₀, hs₀, hst⟩, hmin⟩ := hTc.exists_isLeast hTn
  rcases ht₀.1.eq_or_lt with rfl | hat
  · -- the initial point lies on the second arc
    rcases hs₀.2.eq_or_lt with rfl | hsd
    · rw [hst]; exact ArcJoined.refl h.1
    · rw [← hst]; exact (hg.sub hs₀.1 hsd le_rfl).arcJoined
  rcases hs₀.2.eq_or_lt with rfl | hsd
  · rw [hst]; exact (hf.sub le_rfl hat ht₀.2).arcJoined
  obtain ⟨k, hk, k1, k2⟩ := (hf.sub le_rfl hat ht₀.2).trans (hg.sub hs₀.1 hsd le_rfl) hst.symm (by
    intro s hs t ht hst'
    have : t₀ ≤ s := hmin ⟨⟨hs.1, hs.2.trans ht₀.2⟩, t, ⟨hs₀.1.trans ht.1, ht.2⟩, hst'.symm⟩
    obtain rfl : s = t₀ := le_antisymm hs.2 this
    exact ⟨rfl, hg.inj ⟨hs₀.1.trans ht.1, ht.2⟩ hs₀ (hst'.symm.trans hst.symm)⟩)
  rw [← k1, ← k2]; exact hk.arcJoined

/-- Two points of a segment contained in `S` are joined by an arc in `S`. -/
theorem arcJoined_of_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    {x y : E} (h : segment ℝ x y ⊆ S) : ArcJoined S x y := by
  refine ⟨h (left_mem_segment ℝ x y), ?_⟩
  by_cases hxy : x = y
  · exact .inl hxy
  refine .inr ⟨fun t => x + t • (y - x), 0, 1, ⟨one_pos, by fun_prop, ?_, ?_⟩, by simp, by simp⟩
  · intro s _ t _ hst
    exact smul_left_injective ℝ (sub_ne_zero.2 (Ne.symm hxy)) (add_left_cancel hst)
  · intro t ht
    exact h (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)

/-- **Arcs in connected open sets.** Two points of a preconnected open subset of a normed space are
joined by an arc in it. -/
theorem _root_.IsPreconnected.arcJoined {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsPreconnected U) (hUo : IsOpen U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ArcJoined U x y := by
  have key : ∀ z ∈ U, ∃ r > 0, ∀ w ∈ Metric.ball z r, ArcJoined U z w := by
    intro z hz
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo z hz
    exact ⟨r, hr, fun w hw => arcJoined_of_segment
      (((convex_ball z r).segment_subset (Metric.mem_ball_self hr) hw).trans hrU)⟩
  have h1 : IsOpen {z | ArcJoined U x z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, h⟩ := key z hz.mem_right
    exact ⟨r, hr, fun w hw => hz.trans (h w hw)⟩
  have h2 : IsOpen {z | z ∈ U ∧ ¬ ArcJoined U x z} := by
    refine Metric.isOpen_iff.2 fun z hz => ?_
    obtain ⟨r, hr, h⟩ := key z hz.1
    exact ⟨r, hr, fun w hw => ⟨(h w hw).mem_right, fun h' => hz.2 (h'.trans (h w hw).symm)⟩⟩
  by_contra hne
  obtain ⟨z, -, hz, hz'⟩ := hU _ _ h1 h2 (fun z hz => or_iff_not_imp_left.2 fun h => ⟨hz, h⟩)
    ⟨x, hx, .refl hx⟩ ⟨y, hy, hy, hne⟩
  exact hz'.2 hz

/-- **Trimming a path.** A path from a closed set `A` to a disjoint closed set `B` has a piece from
`A` to `B` whose interior lies off `A` and `B`. -/
theorem exists_trim {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (ha : f a ∈ A)
    (hb : f b ∈ B) : ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s ∈ A ∧ f t ∈ B ∧
      ∀ u ∈ Ioo s t, f u ∉ A ∧ f u ∉ B := by
  have hT : IsCompact (Icc a b ∩ f ⁻¹' B) := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc hB) inter_subset_left
  obtain ⟨t, ⟨ht, htB⟩, hmin⟩ := hT.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hf' : ContinuousOn f (Icc a t) := hf.mono (Icc_subset_Icc le_rfl ht.2)
  have hT' : IsCompact (Icc a t ∩ f ⁻¹' A) := isCompact_Icc.of_isClosed_subset
    (hf'.preimage_isClosed_of_isClosed isClosed_Icc hA) inter_subset_left
  obtain ⟨s, ⟨hs, hsA⟩, hmax⟩ := hT'.exists_isGreatest ⟨a, ⟨le_rfl, ht.1⟩, ha⟩
  have hst : s < t := lt_of_le_of_ne hs.2 fun h => disjoint_left.1 hAB hsA (h ▸ htB)
  refine ⟨s, t, hs.1, hst, ht.2, hsA, htB, fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact absurd (hmax ⟨⟨hs.1.trans hu.1.le, hu.2.le⟩, h⟩) (not_le.2 hu.1)
  · exact absurd (hmin ⟨⟨hs.1.trans hu.1.le, hu.2.le.trans ht.2⟩, h⟩) (not_le.2 hu.2)

/-! ### The Schoenflies theorem for the plane with prescribed boundary values -/

/-- The cone `z ↦ ‖z‖ ψ (z / ‖z‖)` over a map of the unit circle, on the plane. -/
def planeCone (ψ : S1 → S1) (z : ℂ) : ℂ :=
  if h : z = 0 then 0 else (‖z‖ : ℂ) * (ψ ⟨z / ‖z‖, by simp [h]⟩ : ℂ)

theorem norm_planeCone (ψ : S1 → S1) (z : ℂ) : ‖planeCone ψ z‖ = ‖z‖ := by
  unfold planeCone
  split_ifs with h
  · simp [h]
  · simp

theorem planeCone_mul (ψ : S1 → S1) {r : ℝ} (hr : 0 ≤ r) (w : S1) :
    planeCone ψ (r * w) = r * ψ w := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [planeCone]
  have hw : ‖(w : ℂ)‖ = 1 := norm_coe_S1 w
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hn : ‖(r * w : ℂ)‖ = r := by rw [norm_mul, hw, mul_one, Complex.norm_of_nonneg hr.le]
  have hne : (r * w : ℂ) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact hr.ne')
  rw [planeCone, dite_eq_right hne]
  have e : (r * w : ℂ) / ‖(r * w : ℂ)‖ = w := by rw [hn]; field_simp
  have : ∀ h, (⟨(r * w : ℂ) / ‖(r * w : ℂ)‖, h⟩ : S1) = w := fun h => Subtype.ext e
  rw [this, hn]

theorem exists_eq_mul (z : ℂ) : ∃ w : S1, z = ‖z‖ * (w : ℂ) := by
  by_cases h : z = 0
  · exact ⟨circS 0, by simp [h]⟩
  · refine ⟨⟨z / ‖z‖, by simp [h]⟩, ?_⟩
    have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    change z = ‖z‖ * (z / ‖z‖); field_simp

theorem planeCone_comp {ψ ψ' : S1 → S1} (h : ∀ w, ψ (ψ' w) = w) (z : ℂ) :
    planeCone ψ (planeCone ψ' z) = z := by
  obtain ⟨w, hw⟩ := exists_eq_mul z
  rw [hw, planeCone_mul _ (norm_nonneg z), planeCone_mul _ (norm_nonneg z), h]

theorem continuous_planeCone {ψ : S1 → S1} (hψ : Continuous ψ) : Continuous (planeCone ψ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : planeCone ψ 0 = 0 := by simp [planeCone]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_planeCone]
    exact (continuous_norm.tendsto' (0 : ℂ) 0 norm_zero)
  · have hU : IsOpen {w : ℂ | w ≠ 0} := isOpen_ne
    refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hz)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun w : {w : ℂ | w ≠ 0} => (w : ℂ) / ‖(w : ℂ)‖ :=
      continuous_subtype_val.div (Complex.continuous_ofReal.comp
        (continuous_norm.comp continuous_subtype_val))
        fun w => by exact_mod_cast norm_ne_zero_iff.2 w.2
    have h2 : Continuous fun w : {w : ℂ | w ≠ 0} =>
        (‖(w : ℂ)‖ : ℂ) * (ψ ⟨(w : ℂ) / ‖(w : ℂ)‖, by
          simp [show (w : ℂ) ≠ 0 from w.2]⟩ : ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).mul
        (continuous_subtype_val.comp (hψ.comp (h1.subtype_mk _)))
    refine h2.congr fun w => ?_
    have hw : ¬ (w : ℂ) = 0 := w.2
    rw [Set.domRestrict_apply, planeCone, dite_eq_right hw]

/-- The cone over a homeomorphism of the unit circle, as a homeomorphism of the plane. -/
def planeConeHomeomorph (ψ : S1 ≃ₜ S1) : ℂ ≃ₜ ℂ where
  toFun := planeCone ψ
  invFun := planeCone ψ.symm
  left_inv := planeCone_comp ψ.symm_apply_apply
  right_inv := planeCone_comp ψ.apply_symm_apply
  continuous_toFun := continuous_planeCone ψ.continuous
  continuous_invFun := continuous_planeCone ψ.symm.continuous

theorem planeConeHomeomorph_coe (ψ : S1 ≃ₜ S1) (w : S1) :
    planeConeHomeomorph ψ (w : ℂ) = (ψ w : ℂ) := by
  have := planeCone_mul ψ zero_le_one w
  rwa [Complex.ofReal_one, one_mul, one_mul] at this

/-- **The Schoenflies theorem with prescribed boundary values, for the plane.** A continuous
injection of the unit circle into the plane extends to a homeomorphism of the plane. -/
theorem exists_homeomorph_circle {b : S1 → ℂ} (hb : Continuous b) (hi : Injective b) :
    ∃ E : ℂ ≃ₜ ℂ, ∀ w : S1, E w = b w := by
  obtain ⟨E, h1, -, -⟩ := (isJordanCurve_range_circle hb hi).exists_homeomorph_image_sphere
  have hmem : ∀ z, E.symm (b z) ∈ Metric.sphere (0 : ℂ) 1 := fun z => by
    have : b z ∈ E '' Metric.sphere 0 1 := h1 ▸ ⟨z, rfl⟩
    obtain ⟨w, hw, hwz⟩ := this
    rw [← hwz, E.symm_apply_apply]; exact hw
  let ψ₀ : S1 → S1 := fun z => ⟨E.symm (b z), hmem z⟩
  have hψc : Continuous ψ₀ := (E.symm.continuous.comp hb).subtype_mk _
  have hψi : Injective ψ₀ := fun z w h => hi (E.symm.injective (congrArg Subtype.val h))
  let ψ : S1 ≃ₜ S1 := (Equiv.ofBijective ψ₀
    ⟨hψi, surjective_of_injective_circle hψc hψi⟩).toHomeomorphOfIsInducing
    (hψc.isClosedEmbedding hψi).isInducing
  refine ⟨(planeConeHomeomorph ψ).trans E, fun w => ?_⟩
  change E (planeConeHomeomorph ψ w) = b w
  rw [planeConeHomeomorph_coe]
  exact E.apply_symm_apply (b w)

/-- The three upper sides of the brick. -/
def brickUpper : Set ℂ := brickLoop '' Icc 0 4

/-- **Two arcs with common end points.** Let `f` and `g` be arcs in the plane with the same end
points that are otherwise disjoint. Then a homeomorphism of the plane carries the bottom side of
the brick onto the first arc, affinely in the parameter, and the union of the other three sides
onto the second. -/
theorem exists_homeomorph_theta {f g : ℝ → ℂ} {a b c d : ℝ} (hf : IsArc univ f a b)
    (hg : IsArc univ g c d) (h1 : f a = g c) (h2 : f b = g d)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Ioo c d, f s ≠ g t) :
    ∃ E : ℂ ≃ₜ ℂ, (∀ x ∈ Icc (0 : ℝ) 2, E ⟨x, 0⟩ = f (a + x / 2 * (b - a))) ∧
      E '' brickUpper = g '' Icc c d := by
  classical
  have hab := hf.lt
  have hcd := hg.lt
  let G₁ : ℝ → ℝ := fun t => d - t * (3 / 2) * (d - c)
  let G₂ : ℝ → ℝ := fun t => a + (3 * t - 2) * (b - a)
  let G : ℝ → ℂ := fun t => if t ≤ 2 / 3 then g (G₁ t) else f (G₂ t)
  have m₁ : ∀ t ∈ Icc (0 : ℝ) (2 / 3), G₁ t ∈ Icc c d := fun t ht => by
    constructor <;> simp only [G₁] <;> nlinarith [ht.1, ht.2]
  have m₂ : ∀ t ∈ Icc (2 / 3 : ℝ) 1, G₂ t ∈ Icc a b := fun t ht => by
    constructor <;> simp only [G₂] <;> nlinarith [ht.1, ht.2]
  have e₁ : ∀ t, t ≤ 2 / 3 → G t = g (G₁ t) := fun t ht => ite_eq_left ht
  have e₂ : ∀ t, 2 / 3 ≤ t → G t = f (G₂ t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · rw [e₁ _ le_rfl]
      simp only [G₁, G₂]
      rw [show d - 2 / 3 * (3 / 2) * (d - c) = c by ring,
        show a + (3 * (2 / 3) - 2) * (b - a) = a by ring, h1]
    · exact ite_eq_right (not_le.2 ht)
  have hG01 : G 0 = G 1 := by
    rw [e₁ 0 (by norm_num), e₂ 1 (by norm_num)]
    simp only [G₁, G₂]
    rw [show d - 0 * (3 / 2) * (d - c) = d by ring,
      show a + (3 * 1 - 2) * (b - a) = b by ring, h2]
  have hGc : ContinuousOn G (Icc 0 1) := by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 / 3 by norm_num)
      (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (hg.cont.comp (by fun_prop) m₁).congr fun t ht => e₁ t ht.2
    · exact (hf.cont.comp (by fun_prop) m₂).congr fun t ht => e₂ t ht.1
  have hGi : InjOn G (Ico 0 1) := by
    -- a point of the first piece and an interior point of the second one
    have cross : ∀ s ∈ Icc (0 : ℝ) (2 / 3), ∀ t ∈ Ioo (2 / 3 : ℝ) 1, G s ≠ G t := by
      intro s hs t ht hst
      rw [e₁ s hs.2, e₂ t ht.1.le] at hst
      have m := m₂ t ⟨ht.1.le, ht.2.le⟩
      by_cases hs' : G₁ s ∈ Ioo c d
      · exact h _ m _ hs' hst.symm
      · have : G₁ s = c ∨ G₁ s = d := by
          have := m₁ s hs
          by_contra hne
          push Not at hne
          exact hs' ⟨lt_of_le_of_ne this.1 (Ne.symm hne.1), lt_of_le_of_ne this.2 hne.2⟩
        rcases this with h' | h'
        · rw [h', ← h1] at hst
          have := hf.inj ⟨le_rfl, hab.le⟩ m hst
          simp only [G₂] at this
          nlinarith [ht.1]
        · rw [h', ← h2] at hst
          have := hf.inj ⟨hab.le, le_rfl⟩ m hst
          simp only [G₂] at this
          nlinarith [ht.2]
    intro s hs t ht hst
    rcases le_or_gt s (2 / 3) with h3 | h3 <;> rcases le_or_gt t (2 / 3) with h4 | h4
    · rw [e₁ s h3, e₁ t h4] at hst
      have := hg.inj (m₁ s ⟨hs.1, h3⟩) (m₁ t ⟨ht.1, h4⟩) hst
      simp only [G₁] at this
      have h5 : (s - t) * (d - c) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h5 | h5 <;> linarith
    · exact absurd hst (cross s ⟨hs.1, h3⟩ t ⟨h4, ht.2⟩)
    · exact absurd hst.symm (cross t ⟨ht.1, h4⟩ s ⟨h3, hs.2⟩)
    · rw [e₂ s h3.le, e₂ t h4.le] at hst
      have := hf.inj (m₂ s ⟨h3.le, hs.2.le⟩) (m₂ t ⟨h4.le, ht.2.le⟩) hst
      simp only [G₂] at this
      have h5 : (s - t) * (b - a) = 0 := by linarith
      rcases mul_eq_zero.1 h5 with h5 | h5 <;> linarith
  let H : ℝ → ℂ := fun t => G (Int.fract t)
  have hHp : ∀ t, H (t + 1) = H t := fun t => by simp only [H, Int.fract_add_one]
  have hH1 : ∀ t ∈ Icc (0 : ℝ) 1, H t = G t := fun t ht => by
    simp only [H]
    rcases ht.2.lt_or_eq with h' | rfl
    · rw [Int.fract_eq_self.2 ⟨ht.1, h'⟩]
    · rw [Int.fract_one, hG01]
  have hHc : Continuous H := ContinuousOn.comp_fract'' (f := G) hGc hG01
  have hHi : InjOn H (Ico 0 1) := fun s hs t ht hst => by
    rw [hH1 s (Ico_subset_Icc_self hs), hH1 t (Ico_subset_Icc_self ht)] at hst
    exact hGi hs ht hst
  obtain ⟨E₁, hE₁⟩ := exists_homeomorph_circle (continuous_circLift hHp hHc)
    (injective_circLift hHp hHi)
  obtain ⟨E₂, hE₂⟩ := exists_homeomorph_circle continuous_brickCirc injective_brickCirc
  have hE : ∀ v ∈ Icc (0 : ℝ) 6, E₁ (E₂.symm (brickLoop v)) = G (v / 6) := by
    intro v hv
    have hv' : v / 6 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have : E₂ (circS (v / 6) : ℂ) = brickLoop v := by
      rw [hE₂, brickCirc_of_mem hv']; congr 1; ring
    rw [← this, E₂.symm_apply_apply, hE₁, circLift_circS hHp, hH1 _ hv']
  refine ⟨E₂.symm.trans E₁, fun x hx => ?_, ?_⟩
  · have hx' : x + 4 ∈ Icc (4 : ℝ) 6 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have : (⟨x, 0⟩ : ℂ) = brickLoop (x + 4) := by
      rw [brickLoop_bottom hx']; simp
    change E₁ (E₂.symm _) = _
    rw [this, hE _ ⟨by linarith [hx.1], hx'.2⟩, e₂ _ (by linarith [hx.1])]
    congr 1; simp only [G₂]; ring
  · ext z
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      change E₁ (E₂.symm _) ∈ _
      rw [hE v ⟨hv.1, by linarith [hv.2]⟩, e₁ _ (by linarith [hv.2])]
      exact ⟨_, m₁ _ ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have h5 : 0 < d - c := by linarith
      have h6 : 0 ≤ (d - t) / (d - c) := div_nonneg (by linarith [ht.2]) h5.le
      have h7 : (d - t) / (d - c) ≤ 1 := by rw [div_le_one h5]; linarith [ht.1]
      refine ⟨_, ⟨4 * ((d - t) / (d - c)), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      change E₁ (E₂.symm _) = _
      rw [hE _ ⟨by linarith, by linarith⟩, e₁ _ (by linarith)]
      congr 1; simp only [G₁]; field_simp; ring

/-- The complement of an arc in the plane is preconnected. -/
theorem isPreconnected_compl_arc {f : ℝ → ℂ} {a b : ℝ} (h : IsArc univ f a b) :
    IsPreconnected (f '' Icc a b)ᶜ := by
  have hm : ∀ t : unitInterval, a + (t : ℝ) * (b - a) ∈ Icc a b := fun t => by
    have := h.lt
    constructor <;> nlinarith [t.2.1, t.2.2]
  let γ : Path (f a) (f b) :=
    { toFun := fun t => f (a + (t : ℝ) * (b - a))
      continuous_toFun := h.cont.comp_continuous (by fun_prop) hm
      source' := by simp
      target' := by simp }
  have hi : Injective γ := fun s t hst => by
    have := h.inj (hm s) (hm t) hst
    have h2 : ((s : ℝ) - t) * (b - a) = 0 := by linarith
    refine Subtype.ext ?_
    rcases mul_eq_zero.1 h2 with h2 | h2 <;> linarith [h.lt]
  have hr : range γ = f '' Icc a b := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, hm t, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      have h5 : 0 < b - a := by linarith [h.lt]
      refine ⟨⟨(t - a) / (b - a), div_nonneg (by linarith [ht.1]) h5.le,
        by rw [div_le_one h5]; linarith [ht.2]⟩, ?_⟩
      change f (a + (t - a) / (b - a) * (b - a)) = f t
      congr 1; field_simp; ring
  rw [← hr]
  exact (γ.isConnected_compl_range_of_injective hi).isPreconnected

/-- **Arcs in the plane are flat.** Let `f` be an arc in the plane, parametrized by `[a', b']`, and
`a' < a < b < b'`. Then there are `a' ≤ a₂ < a` and `b < b₂ ≤ b'` and a homeomorphism of the plane
that restricts to `f` on the segment `[a₂, b₂]` of the real axis. -/
theorem exists_homeomorph_arc {f : ℝ → ℂ} {a' a b b' : ℝ} (hf : IsArc univ f a' b') (h1 : a' < a)
    (h2 : a < b) (h3 : b < b') : ∃ (E : ℂ ≃ₜ ℂ) (a₂ b₂ : ℝ), a' ≤ a₂ ∧ a₂ < a ∧ b < b₂ ∧ b₂ ≤ b' ∧
      ∀ x ∈ Icc a₂ b₂, E ⟨x, 0⟩ = f x := by
  have hs : IsArc univ f a b := hf.sub h1.le h2 h3.le
  have hdis : ∀ t ∈ Icc a' b', t ∉ Icc a b → f t ∈ (f '' Icc a b)ᶜ := by
    rintro t ht hn ⟨s, hs', hst⟩
    exact hn (hf.inj ⟨h1.le.trans hs'.1, hs'.2.trans h3.le⟩ ht hst ▸ hs')
  -- an arc from one end point to the other in the complement of the middle piece
  have hj : ArcJoined (f '' Icc a b)ᶜ (f a') (f b') :=
    (isPreconnected_compl_arc hs).arcJoined hs.isCompact_image.isClosed.isOpen_compl
      (hdis _ ⟨le_rfl, by linarith⟩ fun h => absurd h.1 (not_le.2 h1))
      (hdis _ ⟨by linarith, le_rfl⟩ fun h => absurd h.2 (not_le.2 h3))
  obtain ⟨g, c, d, hg, hgc, hgd⟩ := hj.exists_isArc fun h => by
    have := hf.inj ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ h
    linarith
  have hA : IsClosed (f '' Icc a' a) :=
    (isCompact_Icc.image_of_continuousOn (hf.cont.mono (Icc_subset_Icc le_rfl
      (by linarith)))).isClosed
  have hB : IsClosed (f '' Icc b b') :=
    (isCompact_Icc.image_of_continuousOn (hf.cont.mono (Icc_subset_Icc (by linarith)
      le_rfl))).isClosed
  have hAB : Disjoint (f '' Icc a' a) (f '' Icc b b') := by
    rw [disjoint_left]
    rintro _ ⟨s, hs', rfl⟩ ⟨t, ht, hst⟩
    have := hf.inj ⟨by linarith [ht.1], ht.2⟩ ⟨hs'.1, by linarith [hs'.2]⟩ hst
    linarith [hs'.2, ht.1]
  obtain ⟨s, t, hcs, hst, htd, ⟨a₂, ha₂, hsa⟩, ⟨b₂, hb₂, htb⟩, hu⟩ := exists_trim hg.lt.le hg.cont
    hA hB hAB ⟨a', ⟨le_rfl, h1.le⟩, hgc.symm⟩ ⟨b', ⟨h3.le, le_rfl⟩, hgd.symm⟩
  have hsm : s ∈ Icc c d := ⟨hcs, by linarith⟩
  have htm : t ∈ Icc c d := ⟨by linarith, htd⟩
  have ha₂' : a₂ < a := lt_of_le_of_ne ha₂.2 fun h => hg.mem hsm
    (hsa ▸ ⟨a₂, ⟨h.ge, by linarith⟩, rfl⟩)
  have hb₂' : b < b₂ := lt_of_le_of_ne hb₂.1 fun h => hg.mem htm
    (htb ▸ ⟨b₂, ⟨by linarith, h.ge⟩, rfl⟩)
  obtain ⟨E, hE, -⟩ := exists_homeomorph_theta (hf.sub ha₂.1 (by linarith) hb₂.2)
    ((hg.sub hcs hst htd).mono (subset_univ _)) hsa htb (by
      intro x hx u hu' h
      have hum : u ∈ Icc c d := ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      rcases le_total x a with h4 | h4
      · exact (hu u hu').1 ⟨x, ⟨ha₂.1.trans hx.1, h4⟩, h⟩
      · rcases le_total x b with h5 | h5
        · exact hg.mem hum ⟨x, ⟨h4, h5⟩, h⟩
        · exact (hu u hu').2 ⟨x, ⟨h5, hx.2.trans hb₂.2⟩, h⟩)
  -- rescale the real axis
  have hr : 0 < (b₂ - a₂) / 2 := by linarith
  have hr0 : (((b₂ - a₂) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨(affineHomeomorph (((b₂ - a₂) / 2 : ℝ) : ℂ) (a₂ : ℂ) hr0).symm.trans E, a₂, b₂, ha₂.1,
    ha₂', hb₂', hb₂.2, fun x hx => ?_⟩
  have h5 : 0 < b₂ - a₂ := by linarith
  have h6 : 0 ≤ (x - a₂) / (b₂ - a₂) := div_nonneg (by linarith [hx.1]) h5.le
  have h7 : (x - a₂) / (b₂ - a₂) ≤ 1 := by rw [div_le_one h5]; linarith [hx.2]
  have e : (affineHomeomorph (((b₂ - a₂) / 2 : ℝ) : ℂ) (a₂ : ℂ) hr0).symm ⟨x, 0⟩ =
      ⟨2 * ((x - a₂) / (b₂ - a₂)), 0⟩ := by
    rw [Homeomorph.symm_apply_eq]
    apply Complex.ext
    · simp; field_simp; ring
    · simp
  change E ((affineHomeomorph (((b₂ - a₂) / 2 : ℝ) : ℂ) (a₂ : ℂ) hr0).symm ⟨x, 0⟩) = _
  rw [e, hE _ ⟨by linarith, by linarith⟩]
  congr 1; field_simp; ring

end TopComb.Surface
