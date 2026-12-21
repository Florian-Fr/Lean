module

public import TopComb.HW.FKTGeneric
public import TopComb.Unknot.Lemma19
public import TopComb.Unknot.ColumnPair
public import TopComb.Unknot.RelExtension
public import TopComb.Unknot.ExpansionTools
public import TopComb.MW.LinearFrame.Cap.PLTools
public import TopComb.MW.Main.Unknotting
public import Mathlib.Analysis.Convex.KreinMilman
public import TauCeti.Analysis.Convex.Polyhedron.Face

@[expose] public section

/-!
# Step B of Weber's theorem: Prop. 4 in the cross-polytope model (W5, model part)

Weber's Prop. 4 ([We67, §4]) in his own model:
`Sᵈ = crossSphere (d+1)`, `Bᵈ` the hemisphere `{x₀ ≥ 0}`, `Sᵇ` the standard sphere
`Sᵈ ∩ coordSub (d+1) (b+1)`, and the mirror `μ : x₀ ↦ −x₀`. For a PL `a`-sphere `Sᵃ ⊆ Sᵈ` meeting
both hemispheres in proper balls `Bᵃ`, `B'ᵃ`, with `B'ᵃ ∩ Sᵇ = ∅`:

* `exists_relMove_model` (i): a PL self-homeomorphism of the hemisphere, the identity on the
  equator, carries `Bᵃ` onto the mirror image `B*ᵃ = μ(B'ᵃ)`, which misses `Sᵇ`;
* `exists_disjoint_balls_model` (ii): `S*ᵃ = B'ᵃ ∪ B*ᵃ` bounds a proper `(a+1)`-ball in
  `crossBall (d+1)` that misses any given proper `(b+1)`-ball bounded by `Sᵇ`.

The ball for (ii) is the **swept ball** `{x | x' ∈ π(B'ᵃ), |x₀| ≤ 1 − |x'|₁}`, `x' = dropZero x`,
`π = dropZero` (the hemisphere `{x₀ ≤ 0}` is the graph of `−(1 − |x'|₁)` over `crossBall d`). It is
the image of `crossBall (a+1)` under an injective PL map: the fibre coordinate is stretched by a
PL map (`stretch`, slope `1` near `0` and `1 + c` outside), which needs the comparability of two PL
functions with the same zero set (`exists_le_mul_of_isPLOn`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, Prop. 4.
-/

noncomputable section

open Set Metric TauCeti

namespace TopComb.HW

/-! ### Comparability of PL functions with the same zero set -/

section Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A convex cell has finitely many extreme points. -/
theorem finite_extremePoints_of_cell {Q : Set E} (hQ : IsConvexCell Q) :
    (Q.extremePoints ℝ).Finite := by
  refine (hQ.1.finite_setOf_convex_isExtreme.preimage
    (f := fun v : E => ({v} : Set E)) fun v _ w _ h => singleton_injective h).subset ?_
  intro v hv
  exact ⟨convex_singleton v, isExtreme_singleton.2 hv⟩

omit [FiniteDimensional ℝ E] in
/-- A convex cell is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_of_cell {Q : Set E} (hQ : IsConvexCell Q) :
    convexHull ℝ (Q.extremePoints ℝ) = Q := by
  have h := closure_convexHull_extremePoints hQ.2 hQ.1.convex
  have hc : IsClosed (convexHull ℝ (Q.extremePoints ℝ)) :=
    ((finite_extremePoints_of_cell hQ).isCompact_convexHull ℝ).isClosed
  rwa [hc.closure_eq] at h

omit [FiniteDimensional ℝ E] in
/-- An affine function on a convex combination. -/
theorem affine_sum_smul {F : Type*} [AddCommGroup F] [Module ℝ F] (A : E →ᵃ[ℝ] F) {s : Finset E}
    {a : E → ℝ} (ha : ∑ e ∈ s, a e = 1) : A (∑ e ∈ s, a e • e) = ∑ e ∈ s, a e • A e := by
  classical
  have h1 := Finset.affineCombination_eq_linear_combination s (id : E → E) a ha
  have h2 := Finset.affineCombination_eq_linear_combination s (A ∘ (id : E → E)) a ha
  simp only [id_eq, Function.comp_apply] at h1 h2
  rw [← h1, ← h2, Finset.map_affineCombination _ _ _ ha]

omit [FiniteDimensional ℝ E] in
/-- **Comparability on a cell.** If `B ≥ 0` and `A` are affine and `A` vanishes where `B` does on
a convex cell `Q`, then `A ≤ C · B` on `Q` for some `C`. -/
theorem exists_le_mul_of_cell {Q : Set E} (hQ : IsConvexCell Q) (A B : E →ᵃ[ℝ] ℝ)
    (hB : ∀ x ∈ Q, 0 ≤ B x) (hAB : ∀ x ∈ Q, B x = 0 → A x = 0) :
    ∃ C, ∀ x ∈ Q, A x ≤ C * B x := by
  classical
  set V := (finite_extremePoints_of_cell hQ).toFinset
  have hVQ : ∀ v ∈ V, v ∈ Q := fun v hv =>
    (((finite_extremePoints_of_cell hQ).mem_toFinset.1 hv) : v ∈ Q.extremePoints ℝ).1
  refine ⟨∑ v ∈ V, |A v| / B v, fun x hx => ?_⟩
  have hCv : ∀ v ∈ V, A v ≤ (∑ v ∈ V, |A v| / B v) * B v := by
    intro v hv
    rcases (hB v (hVQ v hv)).eq_or_lt with h0 | hpos
    · rw [hAB v (hVQ v hv) h0.symm, ← h0, mul_zero]
    · have h1 : |A v| / B v ≤ ∑ v ∈ V, |A v| / B v :=
        Finset.single_le_sum (f := fun v => |A v| / B v)
          (fun w hw => div_nonneg (abs_nonneg _) (hB w (hVQ w hw))) hv
      calc A v ≤ |A v| := le_abs_self _
        _ = |A v| / B v * B v := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hpos.le
  rw [← convexHull_extremePoints_of_cell hQ, ← (finite_extremePoints_of_cell hQ).coe_toFinset] at hx
  obtain ⟨a, ha0, -, ha1, rfl⟩ := exists_weights hx
  rw [affine_sum_smul A ha1, affine_sum_smul B ha1, Finset.mul_sum]
  refine Finset.sum_le_sum fun v hv => ?_
  simp only [smul_eq_mul]
  nlinarith [hCv v hv, ha0 v]

/-- **Comparability of PL functions.** On a convex cell `D`, if `g ≥ 0` and `u` are PL and `u`
vanishes where `g` does, then `u ≤ C · g` for some `C ≥ 0`. -/
theorem exists_le_mul_of_isPLOn {D : Set E} (hD : IsConvexCell D) {u g : E → ℝ}
    (hu : TauCeti.IsPLOn u D) (hg : TauCeti.IsPLOn g D) (hg0 : ∀ x ∈ D, 0 ≤ g x)
    (hz : ∀ x ∈ D, g x = 0 → u x = 0) : ∃ C, 0 ≤ C ∧ ∀ x ∈ D, u x ≤ C * g x := by
  classical
  obtain ⟨n, Cu, Au, hCu, hcu, heu⟩ := isPiecewiseAffineOn_iff.1
    (hu.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hD.2)
  obtain ⟨n', Cg, Ag, hCg, hcg, heg⟩ := isPiecewiseAffineOn_iff.1
    (hg.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hD.2)
  have hcell : ∀ i j, IsConvexCell (D ∩ Cu i ∩ Cg j) := fun i j => (hD.inter (hCu i)).inter (hCg j)
  have hloc : ∀ i j, ∃ C, ∀ x ∈ D ∩ Cu i ∩ Cg j, u x ≤ C * g x := by
    intro i j
    obtain ⟨C, hC⟩ := exists_le_mul_of_cell (hcell i j) (Au i).toAffineMap (Ag j).toAffineMap
      (fun x hx => by
        have := heg j ⟨hx.1.1, hx.2⟩
        simp only [ContinuousAffineMap.coe_toAffineMap]
        rw [← this]; exact hg0 x hx.1.1)
      (fun x hx h0 => by
        have h1 := heu i ⟨hx.1.1, hx.1.2⟩
        have h2 := heg j ⟨hx.1.1, hx.2⟩
        simp only [ContinuousAffineMap.coe_toAffineMap] at h0 ⊢
        rw [← h1]; rw [← h2] at h0; exact hz x hx.1.1 h0)
    refine ⟨C, fun x hx => ?_⟩
    have h1 := heu i ⟨hx.1.1, hx.1.2⟩
    have h2 := heg j ⟨hx.1.1, hx.2⟩
    have := hC x hx
    simp only [ContinuousAffineMap.coe_toAffineMap] at this
    rw [h1, h2]; exact this
  choose C hC using hloc
  refine ⟨∑ i, ∑ j, |C i j|, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    abs_nonneg _, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcu hx)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcg hx)
  have hle : C i j ≤ ∑ i, ∑ j, |C i j| :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  exact (hC i j x ⟨⟨hx, hi⟩, hj⟩).trans (mul_le_mul_of_nonneg_right hle (hg0 x hx))

end Compare

/-! ### The stretch of the fibre coordinate -/

section Stretch

/-- The **stretch** `s ↦ s + c · (max 0 (s − m) − max 0 (−s − m))`: the identity on `[−m, m]` and
of slope `1 + c` outside. -/
def stretch (c m s : ℝ) : ℝ := s + c * (max 0 (s - m) - max 0 (-s - m))

/-- Its inverse, for `c ≥ 0`, `m ≥ 0`. -/
def unstretch (c m t : ℝ) : ℝ := t - c / (1 + c) * (max 0 (t - m) - max 0 (-t - m))

theorem stretch_of_abs_le {c m s : ℝ} (h : |s| ≤ m) : stretch c m s = s := by
  rw [abs_le] at h
  simp [stretch, max_eq_left (by linarith : s - m ≤ 0), max_eq_left (by linarith : -s - m ≤ 0)]

theorem stretch_of_ge {c m s : ℝ} (_hm : 0 ≤ m) (h : m ≤ s) :
    stretch c m s = (1 + c) * s - c * m := by
  simp only [stretch, max_eq_right (by linarith : 0 ≤ s - m),
    max_eq_left (by linarith : -s - m ≤ 0)]
  ring

theorem stretch_neg (c m s : ℝ) : stretch c m (-s) = -stretch c m s := by
  simp only [stretch, neg_neg]; ring

theorem unstretch_stretch {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (s : ℝ) :
    unstretch c m (stretch c m s) = s := by
  have h1c : 0 < 1 + c := by linarith
  have key : ∀ s, 0 ≤ s → unstretch c m (stretch c m s) = s := by
    intro s hs
    rcases le_total s m with h | h
    · rw [stretch_of_abs_le (by rwa [abs_of_nonneg hs])]
      simp [unstretch, max_eq_left (by linarith : s - m ≤ 0),
        max_eq_left (by linarith : -s - m ≤ 0)]
    · rw [stretch_of_ge hm h]
      have h2 : m ≤ (1 + c) * s - c * m := by nlinarith
      simp only [unstretch, max_eq_right (by linarith : 0 ≤ (1 + c) * s - c * m - m),
        max_eq_left (by linarith : -((1 + c) * s - c * m) - m ≤ 0)]
      field_simp
      ring
  rcases le_total 0 s with hs | hs
  · exact key s hs
  · have := key (-s) (by linarith)
    rw [stretch_neg] at this
    have hu : ∀ t, unstretch c m (-t) = -unstretch c m t := fun t => by
      simp only [unstretch, neg_neg]; ring
    rw [hu] at this
    linarith

theorem stretch_unstretch {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (t : ℝ) :
    stretch c m (unstretch c m t) = t := by
  have h1c : 0 < 1 + c := by linarith
  have key : ∀ t, 0 ≤ t → stretch c m (unstretch c m t) = t := by
    intro t ht
    rcases le_total t m with h | h
    · have : unstretch c m t = t := by
        simp [unstretch, max_eq_left (by linarith : t - m ≤ 0),
          max_eq_left (by linarith : -t - m ≤ 0)]
      rw [this, stretch_of_abs_le (by rwa [abs_of_nonneg ht])]
    · have hu : unstretch c m t = (t + c * m) / (1 + c) := by
        simp only [unstretch, max_eq_right (by linarith : 0 ≤ t - m),
          max_eq_left (by linarith : -t - m ≤ 0)]
        field_simp
        ring
      have h2 : m ≤ (t + c * m) / (1 + c) := by
        rw [le_div_iff₀ h1c]; nlinarith
      rw [hu, stretch_of_ge hm h2]
      field_simp
      ring
  have hu : ∀ t, unstretch c m (-t) = -unstretch c m t := fun t => by
    simp only [unstretch, neg_neg]; ring
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · have := key (-t) (by linarith)
    rw [hu, stretch_neg] at this
    linarith

theorem stretch_mono {c m : ℝ} (hc : 0 ≤ c) : Monotone (stretch c m) := by
  intro s t hst
  simp only [stretch]
  have h1 : max 0 (s - m) ≤ max 0 (t - m) := max_le_max le_rfl (by linarith)
  have h2 : max 0 (-t - m) ≤ max 0 (-s - m) := max_le_max le_rfl (by linarith)
  nlinarith

/-- `|stretch s|` is `stretch |s|`. -/
theorem abs_stretch {c m : ℝ} (hc : 0 ≤ c) (_hm : 0 ≤ m) (s : ℝ) :
    |stretch c m s| = stretch c m |s| := by
  have hpos : ∀ s, 0 ≤ s → 0 ≤ stretch c m s := fun s hs => by
    have := stretch_mono (m := m) hc hs
    simpa [stretch, max_eq_left (by linarith : (0 : ℝ) - m ≤ 0),
      max_eq_left (by linarith : -(0 : ℝ) - m ≤ 0)] using this
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (hpos s hs)]
  · have := hpos (-s) (by linarith)
    rw [stretch_neg] at this
    rw [abs_of_nonpos hs, abs_of_nonpos (by linarith), ← stretch_neg]

/-- The level `g` goes to the level `u` when `m = g − (u − g)/c`, `g ≤ u ≤ (1 + c) g`. -/
theorem stretch_level {c g u : ℝ} (hc : 0 < c) (hgu : g ≤ u) (hu : u ≤ (1 + c) * g) :
    0 ≤ g - (u - g) / c ∧ g - (u - g) / c ≤ g ∧ stretch c (g - (u - g) / c) g = u := by
  have hm0 : 0 ≤ g - (u - g) / c := by
    rw [sub_nonneg, div_le_iff₀ hc]; nlinarith
  have hmg : g - (u - g) / c ≤ g := by
    have : 0 ≤ (u - g) / c := div_nonneg (by linarith) hc.le
    linarith
  refine ⟨hm0, hmg, ?_⟩
  rw [stretch_of_ge hm0 hmg]
  field_simp
  ring

/-- `|s| ≤ g ↔ |stretch s| ≤ u`, and `|s| = g ↔ |stretch s| = u`, under the hypotheses of
`stretch_level`. -/
theorem abs_stretch_le_iff {c g u : ℝ} (hc : 0 < c) (hgu : g ≤ u) (hu : u ≤ (1 + c) * g)
    (s : ℝ) : (|stretch c (g - (u - g) / c) s| ≤ u ↔ |s| ≤ g) ∧
      (|stretch c (g - (u - g) / c) s| = u ↔ |s| = g) := by
  obtain ⟨hm0, -, hlev⟩ := stretch_level hc hgu hu
  set m := g - (u - g) / c
  rw [abs_stretch hc.le hm0]
  have hsm : StrictMono (stretch c m) := by
    intro s t hst
    have h := stretch_unstretch (c := c) (m := m) hc.le hm0
    rcases (stretch_mono (m := m) hc.le hst.le).eq_or_lt with heq | hlt
    · have := congrArg (unstretch c m) heq
      rw [unstretch_stretch hc.le hm0, unstretch_stretch hc.le hm0] at this
      exact absurd this hst.ne
    · exact hlt
  rw [← hlev]
  exact ⟨hsm.le_iff_le, hsm.injective.eq_iff⟩

end Stretch


/-! ### The fibre map -/

section Fibre

/-- The fibre map `[−g, g] → [−h, h]`: stretch `[−g, g]` onto `[−u, u]` and unstretch onto
`[−h, h]`, `u = max g h`. -/
def fibreMap (c₁ c₂ g h s : ℝ) : ℝ :=
  unstretch c₂ (h - (max g h - h) / c₂) (stretch c₁ (g - (max g h - g) / c₁) s)

variable {c₁ c₂ g h : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hg : 0 ≤ g) (hh : 0 ≤ h)
  (h1 : max g h ≤ (1 + c₁) * g) (h2 : max g h ≤ (1 + c₂) * h)

include hc₁ hc₂ h1 h2 in
/-- The fibre map carries `|s| ≤ g` to `|·| ≤ h`, and `|s| = g` to `|·| = h`. -/
theorem abs_fibreMap (s : ℝ) : (|fibreMap c₁ c₂ g h s| ≤ h ↔ |s| ≤ g) ∧
    (|fibreMap c₁ c₂ g h s| = h ↔ |s| = g) := by
  obtain ⟨A1, A2⟩ := abs_stretch_le_iff hc₁ (le_max_left g h) h1 s
  obtain ⟨hm₂, -, -⟩ := stretch_level hc₂ (le_max_right g h) h2
  set t := stretch c₁ (g - (max g h - g) / c₁) s
  obtain ⟨B1, B2⟩ := abs_stretch_le_iff hc₂ (le_max_right g h) h2
    (unstretch c₂ (h - (max g h - h) / c₂) t)
  rw [stretch_unstretch hc₂.le hm₂] at B1 B2
  exact ⟨B1.symm.trans A1, B2.symm.trans A2⟩

include hc₁ hc₂ h1 h2 in
theorem fibreMap_injective : Function.Injective (fibreMap c₁ c₂ g h) := by
  obtain ⟨hm₁, -, -⟩ := stretch_level hc₁ (le_max_left g h) h1
  obtain ⟨hm₂, -, -⟩ := stretch_level hc₂ (le_max_right g h) h2
  intro s s' hss
  have := congrArg (stretch c₂ (h - (max g h - h) / c₂)) hss
  simp only [fibreMap, stretch_unstretch hc₂.le hm₂] at this
  have := congrArg (unstretch c₁ (g - (max g h - g) / c₁)) this
  rwa [unstretch_stretch hc₁.le hm₁, unstretch_stretch hc₁.le hm₁] at this

include hc₁ hc₂ h1 h2 in
theorem fibreMap_level : fibreMap c₁ c₂ g h g = h ∧ fibreMap c₁ c₂ g h (-g) = -h := by
  obtain ⟨-, -, hl₁⟩ := stretch_level hc₁ (le_max_left g h) h1
  obtain ⟨hm₂, -, hl₂⟩ := stretch_level hc₂ (le_max_right g h) h2
  have hu : unstretch c₂ (h - (max g h - h) / c₂) (max g h) = h := by
    have := unstretch_stretch hc₂.le hm₂ h
    rwa [hl₂] at this
  have hun : ∀ t, unstretch c₂ (h - (max g h - h) / c₂) (-t) =
      -unstretch c₂ (h - (max g h - h) / c₂) t := fun t => by
    simp only [unstretch, neg_neg]; ring
  refine ⟨by rw [fibreMap, hl₁, hu], ?_⟩
  rw [fibreMap, stretch_neg, hl₁, hun, hu]

end Fibre

/-- PL of the fibre map in PL data. -/
theorem isPLOn_fibreMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (c₁ c₂ : ℝ) {g h s : E → ℝ} (hg : TauCeti.IsPLOn g S) (hh : TauCeti.IsPLOn h S)
    (hs : TauCeti.IsPLOn s S) :
    TauCeti.IsPLOn (fun x => fibreMap c₁ c₂ (g x) (h x) (s x)) S := by
  have hu : TauCeti.IsPLOn (fun x => max (g x) (h x)) S := isPLOn_max hg hh
  have hm₁ : TauCeti.IsPLOn (fun x => g x - (max (g x) (h x) - g x) / c₁) S := by
    simp only [div_eq_mul_inv]
    have := isPLOn_add hg (isPLOn_const_mul (isPLOn_add hu (isPLOn_neg hg)) (-c₁⁻¹))
    refine this.congr fun x _ => ?_
    ring
  have hm₂ : TauCeti.IsPLOn (fun x => h x - (max (g x) (h x) - h x) / c₂) S := by
    simp only [div_eq_mul_inv]
    have := isPLOn_add hh (isPLOn_const_mul (isPLOn_add hu (isPLOn_neg hh)) (-c₂⁻¹))
    refine this.congr fun x _ => ?_
    ring
  have hst : ∀ {m t : E → ℝ} (c : ℝ), TauCeti.IsPLOn m S → TauCeti.IsPLOn t S →
      TauCeti.IsPLOn (fun x => t x + c * (max 0 (t x - m x) - max 0 (-t x - m x))) S := by
    intro m t c hm ht
    have h0 : TauCeti.IsPLOn (fun _ : E => (0 : ℝ)) S := MW.LinearFrame.Cap.isPLOn_const 0 S
    have ha := isPLOn_max h0 (isPLOn_add ht (isPLOn_neg hm))
    have hb := isPLOn_max h0 (isPLOn_add (isPLOn_neg ht) (isPLOn_neg hm))
    have := isPLOn_add ht (isPLOn_const_mul (isPLOn_add ha (isPLOn_neg hb)) c)
    refine this.congr fun x _ => ?_
    simp only [sub_eq_add_neg]
  have h1 := hst c₁ hm₁ hs
  have h2 := hst (-(c₂ / (1 + c₂))) hm₂ h1
  refine h2.congr fun x _ => ?_
  simp only [fibreMap, unstretch, stretch]
  ring

/-! ### The model sphere: coordinates, mirror, the lower hemisphere as a graph -/

section Coords

variable {q : ℕ}

theorem l1Norm_cons (s : ℝ) (w : Fin q → ℝ) :
    l1Norm (Fin.cons s w : Fin (q + 1) → ℝ) = |s| + l1Norm w := by
  simp [l1Norm, Fin.sum_univ_succ]

theorem dropZero_cons (s : ℝ) (w : Fin q → ℝ) : dropZero q (Fin.cons s w) = w := by
  funext i
  simp [dropZero_apply]

theorem cons_self (x : Fin (q + 1) → ℝ) :
    (Fin.cons (x 0) (dropZero q x) : Fin (q + 1) → ℝ) = x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [dropZero_apply]

theorem l1Norm_split (x : Fin (q + 1) → ℝ) : l1Norm x = |x 0| + l1Norm (dropZero q x) := by
  conv_lhs => rw [← cons_self x]
  exact l1Norm_cons _ _

theorem cons_eq_add (s : ℝ) (w : Fin q → ℝ) :
    (Fin.cons s w : Fin (q + 1) → ℝ) = consZero q w + s • Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [consZero_apply_zero]
  · simp [consZero_apply_succ]

theorem isPLOn_cons {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {ρ : E → Fin q → ℝ} {S : Set E} (hφ : TauCeti.IsPLOn φ S) (hρ : TauCeti.IsPLOn ρ S) :
    TauCeti.IsPLOn (fun x => (Fin.cons (φ x) (ρ x) : Fin (q + 1) → ℝ)) S := by
  simp_rw [cons_eq_add]
  exact MW.LinearFrame.Cap.isPLOn_add
    ((MW.LinearFrame.Cap.isPLOn_clm (consZero q) univ).comp hρ fun _ _ => mem_univ _)
    (MW.LinearFrame.Cap.isPLOn_smul_const hφ _)

theorem isPLOn_dropZero (S : Set (Fin (q + 1) → ℝ)) : TauCeti.IsPLOn (dropZero q) S :=
  MW.LinearFrame.Cap.isPLOn_clm (dropZero q) S

theorem isPLOn_coord0 (S : Set (Fin (q + 1) → ℝ)) :
    TauCeti.IsPLOn (fun x : Fin (q + 1) → ℝ => x 0) S :=
  MW.LinearFrame.Cap.isPLOn_clm (ContinuousLinearMap.proj 0) S

/-- The **mirror** `x₀ ↦ −x₀`. -/
def mir (x : Fin (q + 1) → ℝ) : Fin (q + 1) → ℝ := Fin.cons (-x 0) (dropZero q x)

@[simp] theorem mir_zero (x : Fin (q + 1) → ℝ) : mir x 0 = -x 0 := by simp [mir]

@[simp] theorem dropZero_mir (x : Fin (q + 1) → ℝ) : dropZero q (mir x) = dropZero q x :=
  dropZero_cons _ _

@[simp] theorem mir_mir (x : Fin (q + 1) → ℝ) : mir (mir x) = x := by
  rw [mir, mir_zero, neg_neg, dropZero_mir, cons_self]

theorem l1Norm_mir (x : Fin (q + 1) → ℝ) : l1Norm (mir x) = l1Norm x := by
  rw [l1Norm_split, l1Norm_split x, mir_zero, abs_neg, dropZero_mir]

theorem isPLOn_mir (S : Set (Fin (q + 1) → ℝ)) : TauCeti.IsPLOn mir S :=
  isPLOn_cons (isPLOn_neg (isPLOn_coord0 S)) (isPLOn_dropZero S)

theorem mir_mem_hemisphere {s : ℝ} {x : Fin (q + 2) → ℝ} (hx : x ∈ hemisphere (q + 1) s) :
    mir x ∈ hemisphere (q + 1) (-s) := by
  refine ⟨?_, ?_⟩
  · rw [crossSphere, mem_ofPred_eq, ← l1Norm, l1Norm_mir]; exact hx.1
  · have := hx.2
    simp only [mem_ofPred_eq, mir_zero] at this ⊢
    linarith

theorem mir_mem_coordSub {n : ℕ} (hn : 1 ≤ n) {x : Fin (q + 1) → ℝ}
    (hx : x ∈ coordSub (q + 1) n) : mir x ∈ coordSub (q + 1) n := by
  intro i hi
  refine Fin.cases (fun h => absurd h (by simp; omega)) (fun j hj => ?_) i hi
  simp only [mir, Fin.cons_succ, dropZero_apply]
  exact hx _ hj

theorem mir_of_mem_equator {x : Fin (q + 2) → ℝ} (hx : x ∈ equator (q + 1)) : mir x = x := by
  have h0 : x 0 = 0 := hx.2
  rw [mir, h0, neg_zero, ← h0, cons_self]

theorem zero_of_mem_hemisphere_neg {x : Fin (q + 2) → ℝ} (hx : x ∈ hemisphere (q + 1) (-1)) :
    x 0 = -(1 - l1Norm (dropZero (q + 1) x)) := by
  have h1 : l1Norm x = 1 := hx.1
  have h2 : x 0 ≤ 0 := by have := hx.2; simp only [mem_ofPred_eq] at this; linarith
  rw [l1Norm_split, abs_of_nonpos h2] at h1
  linarith

/-- The lower hemisphere is a graph over `crossBall (q+1)`. -/
theorem eq_of_dropZero_eq {x y : Fin (q + 2) → ℝ} (hx : x ∈ hemisphere (q + 1) (-1))
    (hy : y ∈ hemisphere (q + 1) (-1)) (h : dropZero (q + 1) x = dropZero (q + 1) y) : x = y := by
  rw [← cons_self x, ← cons_self y, zero_of_mem_hemisphere_neg hx, zero_of_mem_hemisphere_neg hy,
    h]

end Coords


/-! ### The swept ball -/

section Sweep

variable {m k : ℕ}

theorem l1Norm_dropZero_le {q : ℕ} (x : Fin (q + 1) → ℝ) : l1Norm (dropZero q x) ≤ l1Norm x := by
  rw [l1Norm_split x]; linarith [abs_nonneg (x 0)]

theorem dropZero_mem_crossBall {q : ℕ} {x : Fin (q + 1) → ℝ} (hx : x ∈ crossBall (q + 1)) :
    dropZero q x ∈ crossBall q :=
  mem_crossBall.2 ((l1Norm_dropZero_le x).trans (mem_crossBall.1 hx))

/-- **The swept ball.** Let `ψ` be an injective PL map of `crossBall (k+1)` into the lower
hemisphere of `crossSphere (m+2)` with `ψ w` on the equator iff `w ∈ crossSphere (k+1)`. Then an
injective PL map `Ψ : crossBall (k+2) → crossBall (m+2)` sends exactly the boundary sphere to the
boundary sphere, the boundary sphere onto `B'ᵃ ∪ μ(B'ᵃ)` (`B'ᵃ = ψ(crossBall (k+1))`), and every
point to a point over `π(B'ᵃ)`. -/
theorem exists_sweep {ψ : (Fin (k + 1) → ℝ) → Fin (m + 2) → ℝ}
    (hψ : TauCeti.IsPLOn ψ (crossBall (k + 1))) (hψi : InjOn ψ (crossBall (k + 1)))
    (hψm : MapsTo ψ (crossBall (k + 1)) (hemisphere (m + 1) (-1)))
    (hψb : ∀ w ∈ crossBall (k + 1), ψ w ∈ equator (m + 1) ↔ w ∈ crossSphere (k + 1)) :
    ∃ Ψ : (Fin (k + 2) → ℝ) → Fin (m + 2) → ℝ, TauCeti.IsPLOn Ψ (crossBall (k + 2)) ∧
      InjOn Ψ (crossBall (k + 2)) ∧ MapsTo Ψ (crossBall (k + 2)) (crossBall (m + 2)) ∧
      (∀ x ∈ crossBall (k + 2), Ψ x ∈ crossSphere (m + 2) ↔ x ∈ crossSphere (k + 2)) ∧
      Ψ '' crossSphere (k + 2) = ψ '' crossBall (k + 1) ∪ mir '' (ψ '' crossBall (k + 1)) ∧
      ∀ x ∈ crossBall (k + 2), ∃ w ∈ crossBall (k + 1),
        dropZero (m + 1) (Ψ x) = dropZero (m + 1) (ψ w) := by
  -- the two fibre lengths
  set g : (Fin (k + 1) → ℝ) → ℝ := fun w => 1 - l1Norm w with hgdef
  set h : (Fin (k + 1) → ℝ) → ℝ := fun w => 1 - l1Norm (dropZero (m + 1) (ψ w)) with hhdef
  have hgPL : TauCeti.IsPLOn g (crossBall (k + 1)) :=
    isPLOn_add (MW.LinearFrame.Cap.isPLOn_const 1 _) (isPLOn_neg (isPLOn_l1Norm _))
  have hhPL : TauCeti.IsPLOn h (crossBall (k + 1)) :=
    isPLOn_add (MW.LinearFrame.Cap.isPLOn_const 1 _) (isPLOn_neg
      ((isPLOn_l1Norm univ).comp ((isPLOn_dropZero univ).comp hψ fun _ _ => mem_univ _)
        fun _ _ => mem_univ _))
  have hψS : ∀ w ∈ crossBall (k + 1), l1Norm (ψ w) = 1 := fun w hw => (hψm hw).1
  have hg0 : ∀ w ∈ crossBall (k + 1), 0 ≤ g w := fun w hw => by
    simp only [hgdef]; linarith [mem_crossBall.1 hw]
  have hh0 : ∀ w ∈ crossBall (k + 1), 0 ≤ h w := fun w hw => by
    simp only [hhdef]; linarith [l1Norm_dropZero_le (ψ w), hψS w hw]
  have hgz : ∀ w ∈ crossBall (k + 1), g w = 0 ↔ w ∈ crossSphere (k + 1) := fun w _ => by
    simp only [hgdef, mem_crossSphere]; constructor <;> intro h <;> linarith
  have hhz : ∀ w ∈ crossBall (k + 1), h w = 0 ↔ w ∈ crossSphere (k + 1) := fun w hw => by
    rw [← hψb w hw]
    have hs := hψS w hw
    rw [l1Norm_split] at hs
    simp only [hhdef, equator, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h0
      exact ⟨(hψm hw).1, abs_eq_zero.1 (by linarith)⟩
    · rintro ⟨-, h0⟩
      rw [h0, abs_zero] at hs; linarith
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_le_mul_of_isPLOn (isCell_crossBall (k + 1)) hhPL hgPL hg0
    fun w hw h0 => (hhz w hw).2 ((hgz w hw).1 h0)
  obtain ⟨C₂, hC₂, hC₂'⟩ := exists_le_mul_of_isPLOn (isCell_crossBall (k + 1)) hgPL hhPL hh0
    fun w hw h0 => (hgz w hw).2 ((hhz w hw).1 h0)
  set c₁ := 1 + C₁
  set c₂ := 1 + C₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hb₁ : ∀ w ∈ crossBall (k + 1), max (g w) (h w) ≤ (1 + c₁) * g w := fun w hw =>
    max_le (by nlinarith [hg0 w hw]) (by nlinarith [hg0 w hw, hC₁' w hw])
  have hb₂ : ∀ w ∈ crossBall (k + 1), max (g w) (h w) ≤ (1 + c₂) * h w := fun w hw =>
    max_le (by nlinarith [hh0 w hw, hC₂' w hw]) (by nlinarith [hh0 w hw])
  -- the map
  set F : (Fin (k + 2) → ℝ) → ℝ := fun x =>
    fibreMap c₁ c₂ (g (dropZero (k + 1) x)) (h (dropZero (k + 1) x)) (x 0) with hFdef
  set Ψ : (Fin (k + 2) → ℝ) → Fin (m + 2) → ℝ := fun x =>
    Fin.cons (F x) (dropZero (m + 1) (ψ (dropZero (k + 1) x))) with hΨdef
  have hdm : MapsTo (dropZero (k + 1)) (crossBall (k + 2)) (crossBall (k + 1)) :=
    fun x hx => dropZero_mem_crossBall hx
  have hΨPL : TauCeti.IsPLOn Ψ (crossBall (k + 2)) := by
    refine isPLOn_cons ?_ ((isPLOn_dropZero univ).comp (hψ.comp (isPLOn_dropZero _) hdm)
      fun _ _ => mem_univ _)
    exact isPLOn_fibreMap c₁ c₂ (hgPL.comp (isPLOn_dropZero _) hdm)
      (hhPL.comp (isPLOn_dropZero _) hdm) (isPLOn_coord0 _)
  -- fibre facts
  have hx0 : ∀ x ∈ crossBall (k + 2), (|x 0| ≤ g (dropZero (k + 1) x)) ∧
      (|x 0| = g (dropZero (k + 1) x) ↔ x ∈ crossSphere (k + 2)) := fun x hx => by
    have := mem_crossBall.1 hx
    rw [l1Norm_split] at this
    refine ⟨by simp only [hgdef]; linarith, ?_⟩
    rw [mem_crossSphere, l1Norm_split]
    simp only [hgdef]; constructor <;> intro h <;> linarith
  have hfib : ∀ x ∈ crossBall (k + 2), |F x| ≤ h (dropZero (k + 1) x) ∧
      (|F x| = h (dropZero (k + 1) x) ↔ x ∈ crossSphere (k + 2)) := fun x hx => by
    have hw := hdm hx
    obtain ⟨A1, A2⟩ := abs_fibreMap hc₁ hc₂ (hb₁ _ hw) (hb₂ _ hw) (x 0)
    exact ⟨A1.2 (hx0 x hx).1, A2.trans (hx0 x hx).2⟩
  have hl1 : ∀ x ∈ crossBall (k + 2),
      l1Norm (Ψ x) = |F x| + (1 - h (dropZero (k + 1) x)) := fun x _ => by
    simp only [hΨdef, l1Norm_cons, hhdef]; ring
  have hψ0 : ∀ w ∈ crossBall (k + 1), ψ w 0 = -h w := fun w hw =>
    zero_of_mem_hemisphere_neg (hψm hw)
  refine ⟨Ψ, hΨPL, ?_, ?_, ?_, ?_, fun x hx => ⟨_, hdm hx, dropZero_cons _ _⟩⟩
  · -- injective
    intro x hx y hy hxy
    have hd : dropZero (m + 1) (ψ (dropZero (k + 1) x)) =
        dropZero (m + 1) (ψ (dropZero (k + 1) y)) := by
      have := congrArg (dropZero (m + 1)) hxy
      simpa [hΨdef, dropZero_cons] using this
    have hw : dropZero (k + 1) x = dropZero (k + 1) y :=
      hψi (hdm hx) (hdm hy) (eq_of_dropZero_eq (hψm (hdm hx)) (hψm (hdm hy)) hd)
    have hF : F x = F y := by
      have := congrFun hxy 0
      simpa [hΨdef] using this
    have hw' := hdm hx
    have h0 : x 0 = y 0 := by
      simp only [hFdef, hw] at hF
      exact fibreMap_injective hc₁ hc₂ (hb₁ _ (hw ▸ hw')) (hb₂ _ (hw ▸ hw')) hF
    rw [← cons_self x, ← cons_self y, h0, hw]
  · intro x hx
    rw [mem_crossBall, hl1 x hx]
    linarith [(hfib x hx).1]
  · intro x hx
    rw [mem_crossSphere, hl1 x hx]
    constructor
    · intro h1; exact (hfib x hx).2.1 (by linarith)
    · intro h1; rw [(hfib x hx).2.2 h1]; ring
  · -- the image of the sphere
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxB := crossSphere_subset_crossBall hx
      have hw := hdm hxB
      have habs := (hfib x hxB).2.2 hx
      rcases abs_eq (hh0 _ hw) |>.1 habs with hpos | hneg
      · right
        refine ⟨ψ (dropZero (k + 1) x), ⟨_, hw, rfl⟩, ?_⟩
        rw [mir, hψ0 _ hw, neg_neg, ← hpos]
      · left
        refine ⟨_, hw, ?_⟩
        conv_lhs => rw [← cons_self (ψ (dropZero (k + 1) x)), hψ0 _ hw, ← hneg]
    · have hsph : ∀ w ∈ crossBall (k + 1), ∀ σ : ℝ, |σ| = 1 →
          (Fin.cons (σ * g w) w : Fin (k + 2) → ℝ) ∈ crossSphere (k + 2) := by
        intro w hw σ hσ
        rw [mem_crossSphere, l1Norm_cons, abs_mul, hσ, one_mul, abs_of_nonneg (hg0 w hw)]
        simp only [hgdef]; ring
      have hlev := fun w (hw : w ∈ crossBall (k + 1)) =>
        fibreMap_level hc₁ hc₂ (hb₁ w hw) (hb₂ w hw)
      rintro (⟨w, hw, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
      · refine ⟨_, hsph w hw (-1) (by simp), ?_⟩
        simp only [hΨdef, hFdef, dropZero_cons, Fin.cons_zero, neg_one_mul, (hlev w hw).2]
        conv_rhs => rw [← cons_self (ψ w), hψ0 w hw]
      · refine ⟨_, hsph w hw 1 (by simp), ?_⟩
        simp only [hΨdef, hFdef, dropZero_cons, Fin.cons_zero, one_mul, (hlev w hw).1]
        rw [mir, hψ0 w hw, neg_neg]

end Sweep


/-! ### Relative moves and the two parts of Prop. 4 in the model -/

section Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Alexander trick rel boundary.** Two PL `(n+1)`-balls with the same boundary are PL
homeomorphic by a map that is the identity on the boundary. -/
theorem exists_relBoundary_homeo {n : ℕ} {D₁ D₂ : Set E} (h₁ : IsPLBallE (n + 1) D₁)
    (h₂ : IsPLBallE (n + 1) D₂) (hb : plBoundary (n + 1) D₁ = plBoundary (n + 1) D₂) :
    ∃ g g' : E → E, TauCeti.IsPLOn g D₁ ∧ TauCeti.IsPLOn g' D₂ ∧ MapsTo g D₁ D₂ ∧
      MapsTo g' D₂ D₁ ∧ LeftInvOn g' g D₁ ∧ LeftInvOn g g' D₂ ∧
      ∀ y ∈ plBoundary (n + 1) D₁, g y = y := by
  obtain ⟨Φ, hΦ⟩ := PLEquiv.exists_extend_plBoundary h₁ h₂ ((PLEquiv.refl _).cast rfl hb)
  obtain ⟨f, f', hf, hf', hfe, hf'e⟩ := Φ.exists_maps
  refine ⟨f, f', hf, hf', fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · rw [hfe ⟨x, hx⟩]; exact Subtype.coe_prop _
  · rw [hf'e ⟨y, hy⟩]; exact Subtype.coe_prop _
  · rw [hfe ⟨x, hx⟩, hf'e, Homeomorph.symm_apply_apply]
  · rw [hf'e ⟨y, hy⟩, hfe, Homeomorph.apply_symm_apply]
  · rw [hfe ⟨y, plBoundary_subset _ _ hy⟩, hΦ y hy, PLEquiv.cast_apply]
    rfl

/-- A PL self-homeomorphism (ambient maps) gives a `PLEquiv`. -/
def plEquivOfMaps {B : Set E} {H H' : E → E} (hH : TauCeti.IsPLOn H B)
    (hH' : TauCeti.IsPLOn H' B) (hHm : MapsTo H B B) (hH'm : MapsTo H' B B)
    (hinv : LeftInvOn H' H B) (hinv' : LeftInvOn H H' B) : PLEquiv B B :=
  PLEquiv.ofInverse H H' hH hH' hHm hH'm hinv hinv'

omit [FiniteDimensional ℝ E] in
/-- The image of a proper ball pair under a PL self-homeomorphism of the ambient ball. -/
theorem isProperBallPair_image {q n : ℕ} {B D : Set E} {H H' : E → E}
    (hH : TauCeti.IsPLOn H B) (hH' : TauCeti.IsPLOn H' B) (hHm : MapsTo H B B)
    (hH'm : MapsTo H' B B) (hinv : LeftInvOn H' H B) (hinv' : LeftInvOn H H' B)
    (hD : IsProperBallPair q n B D) :
    IsProperBallPair q n B (H '' D) ∧ plBoundary n (H '' D) = H '' plBoundary n D := by
  have hDB := hD.1.2.2
  let e := plEquivOfMaps hH hH' hHm hH'm hinv hinv'
  have he : ∀ x : B, (e.toHomeomorph x : E) = H x := fun _ => rfl
  have hmp : e.MapsPair D (H '' D) := fun x => by
    show (e.toHomeomorph x : E) ∈ H '' D ↔ (x : E) ∈ D
    rw [he]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have h1 := congrArg H' hxy
      rw [hinv (hDB hy), hinv x.2] at h1
      rw [← h1]; exact hy
    · intro hx; exact ⟨x, hx, rfl⟩
  have hsub : H '' D ⊆ B := hHm.mono_left hDB |>.image_subset
  refine ⟨hD.of_pairPLHomeomorphic hsub ⟨e, hmp⟩, ?_⟩
  let eD := e.restrictPair hDB hsub hmp
  rw [eD.plBoundary_target hD.1.2.1]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [PLEquiv.restrictPair_apply]; rfl
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨x, plBoundary_subset _ _ hx⟩, hx, ?_⟩
    rw [PLEquiv.restrictPair_apply]; rfl

end Moves

section Model

variable {m k b : ℕ}

/-- The mirror as a PL homeomorphism of the lower onto the upper hemisphere. -/
def mirEquiv (m : ℕ) : PLEquiv (hemisphere (m + 1) (-1)) (hemisphere (m + 1) 1) :=
  PLEquiv.ofInverse mir mir (isPLOn_mir _) (isPLOn_mir _)
    (fun x hx => by simpa using mir_mem_hemisphere hx)
    (fun x hx => mir_mem_hemisphere hx) (fun x _ => mir_mir x) (fun x _ => mir_mir x)

theorem mem_mir_image {S : Set (Fin (m + 2) → ℝ)} {x : Fin (m + 2) → ℝ} :
    mir x ∈ mir '' S ↔ x ∈ S := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have h1 := congrArg mir hxy
    rw [mir_mir, mir_mir] at h1
    rw [← h1]; exact hy
  · intro hx; exact ⟨x, hx, rfl⟩

/-- A proper ball in the lower hemisphere: its boundary lies on the equator. -/
theorem plBoundary_subset_equator {s : ℝ} (hs : |s| = 1) {B : Set (Fin (m + 2) → ℝ)}
    (hB : IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) s) B) :
    plBoundary (k + 1) B ⊆ equator (m + 1) := by
  rw [← hB.2, Lemma19.plBoundary_hemisphere hs]
  exact inter_subset_right

/-- The mirror image of a proper ball of the lower hemisphere is a proper ball of the upper one,
with the same boundary. -/
theorem isProperBallPair_mir {B : Set (Fin (m + 2) → ℝ)}
    (hB : IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) (-1)) B) :
    IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) 1) (mir '' B) ∧
      plBoundary (k + 1) (mir '' B) = plBoundary (k + 1) B := by
  have hBH := hB.1.2.2
  have hmp : (mirEquiv m).MapsPair B (mir '' B) := fun x => mem_mir_image
  have hsub : mir '' B ⊆ hemisphere (m + 1) 1 := by
    rintro _ ⟨x, hx, rfl⟩; simpa using mir_mem_hemisphere (hBH hx)
  refine ⟨hB.of_pairPLHomeomorphic hsub ⟨mirEquiv m, hmp⟩, ?_⟩
  let eD := (mirEquiv m).restrictPair hBH hsub hmp
  rw [eD.plBoundary_target hB.1.2.1]
  have heq := plBoundary_subset_equator (by norm_num) hB
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [PLEquiv.restrictPair_apply]
    change mir (x : Fin (m + 2) → ℝ) ∈ _
    rwa [mir_of_mem_equator (heq hx)]
  · intro hy
    refine ⟨⟨y, plBoundary_subset _ _ hy⟩, hy, ?_⟩
    rw [PLEquiv.restrictPair_apply]
    change y = mir y
    rw [mir_of_mem_equator (heq hy)]

/-- **Prop. 4 (i) in the model.** If `Bᵃ`, `B'ᵃ` are proper `(k+1)`-balls of the upper and lower
hemispheres with the same boundary (`k + 4 ≤ m + 1`, codimension `≥ 3`), a PL self-homeomorphism
`H` of the upper hemisphere, the identity on the equator, carries `Bᵃ` onto the mirror image
`μ(B'ᵃ)`. -/
theorem exists_relMove_model (hkm : k + 4 ≤ m + 1) {Ba B'a : Set (Fin (m + 2) → ℝ)}
    (hB : IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) 1) Ba)
    (hB' : IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) (-1)) B'a)
    (hbd : plBoundary (k + 1) Ba = plBoundary (k + 1) B'a) :
    ∃ H H' : (Fin (m + 2) → ℝ) → Fin (m + 2) → ℝ,
      TauCeti.IsPLOn H (hemisphere (m + 1) 1) ∧ TauCeti.IsPLOn H' (hemisphere (m + 1) 1) ∧
      MapsTo H (hemisphere (m + 1) 1) (hemisphere (m + 1) 1) ∧
      MapsTo H' (hemisphere (m + 1) 1) (hemisphere (m + 1) 1) ∧
      LeftInvOn H' H (hemisphere (m + 1) 1) ∧ LeftInvOn H H' (hemisphere (m + 1) 1) ∧
      (∀ y ∈ equator (m + 1), H y = y) ∧ H '' Ba = mir '' B'a := by
  obtain ⟨hM, hMb⟩ := isProperBallPair_mir hB'
  have hs₁ := MW.unknotBallStmt_all' (k + 1) (m + 1) (by omega) (Fin (m + 2) → ℝ) _ _ hB
  have hs₂ := MW.unknotBallStmt_all' (k + 1) (m + 1) (by omega) (Fin (m + 2) → ℝ) _ _ hM
  obtain ⟨g, g', hg, hg', hgm, hg'm, hgi, hgi', hgfix⟩ :=
    exists_relBoundary_homeo hB.1.2.1 hM.1.2.1 (hbd.trans hMb.symm)
  obtain ⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_relHomeo_of_isStdBallPair (by omega) (by omega) hs₁ hs₂ hg hg' hgm hg'm hgi hgi' hgfix
  refine ⟨H, H', h1, h2, h3, h4, h5, h6, fun y hy => h7 y ?_, ?_⟩
  · rwa [Lemma19.plBoundary_hemisphere (by norm_num)]
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [h8 x hx]; exact hgm hx
    · intro hz; exact ⟨g' z, hg'm hz, by rw [h8 _ (hg'm hz), hgi' hz]⟩

/-- A point over `π(B'ᵃ)` misses `coordSub (b+1)` when `B'ᵃ` does. -/
theorem not_mem_coordSub_of_dropZero {x y : Fin (m + 2) → ℝ}
    (hxy : dropZero (m + 1) x = dropZero (m + 1) y) (hy : y ∉ coordSub (m + 2) (b + 1)) :
    x ∉ coordSub (m + 2) (b + 1) := by
  intro hx
  apply hy
  intro i hi
  refine Fin.cases (fun h => absurd h (by simp)) (fun j hj => ?_) i hi
  have h1 := congrFun hxy j
  simp only [dropZero_apply] at h1
  rw [← h1]
  exact hx _ hj

/-- The flat ball `crossBall (m+2) ∩ coordSub (m+2) (b+1)` is standard. -/
theorem isStdBallPair_flat (hb : b + 1 ≤ m + 2) :
    IsStdBallPair (m + 2) (b + 1) (crossBall (m + 2))
      (crossBall (m + 2) ∩ coordSub (m + 2) (b + 1)) :=
  ⟨hb, inter_subset_left, PLEquiv.refl _, fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩⟩

/-- **Prop. 4 (ii) in the model.** Let `B'ᵃ` be a proper `(k+1)`-ball of the lower hemisphere
missing `coordSub (m+2) (b+1)`, and `D` a proper `(b+1)`-ball of `crossBall (m+2)` bounded by the
standard sphere `Sᵇ = crossSphere (m+2) ∩ coordSub (m+2) (b+1)` (`b + 4 ≤ m + 2`). Then
`S*ᵃ = B'ᵃ ∪ μ(B'ᵃ)` bounds a proper `(k+2)`-ball of `crossBall (m+2)` disjoint from `D`. -/
theorem exists_disjoint_balls_model (hbm : b + 4 ≤ m + 2) {B'a D : Set (Fin (m + 2) → ℝ)}
    (hB' : IsProperBallPair (m + 1) (k + 1) (hemisphere (m + 1) (-1)) B'a)
    (hB'b : Disjoint B'a (coordSub (m + 2) (b + 1)))
    (hD : IsProperBallPair (m + 2) (b + 1) (crossBall (m + 2)) D)
    (hDb : plBoundary (b + 1) D = crossSphere (m + 2) ∩ coordSub (m + 2) (b + 1)) :
    ∃ Da : Set (Fin (m + 2) → ℝ), IsProperBallPair (m + 2) (k + 2) (crossBall (m + 2)) Da ∧
      plBoundary (k + 2) Da = B'a ∪ mir '' B'a ∧ Disjoint Da D := by
  have hBH := hB'.1.2.2
  -- the ball `B'ᵃ` as the image of `crossBall (k+1)`
  obtain ⟨α, hα⟩ := hB'.1.2.1.exists_crossBall
  obtain ⟨ψ, -, hψ, -, hψe, -⟩ := α.exists_maps
  have hψmem : ∀ w (hw : w ∈ crossBall (k + 1)), ψ w ∈ B'a := fun w hw => by
    rw [hψe ⟨w, hw⟩]; exact Subtype.coe_prop _
  have hψimg : ψ '' crossBall (k + 1) = B'a := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hψmem w hw
    · intro hy
      refine ⟨α.toHomeomorph.symm ⟨y, hy⟩, Subtype.coe_prop _, ?_⟩
      rw [hψe, Homeomorph.apply_symm_apply]
  have hψinj : InjOn ψ (crossBall (k + 1)) := fun w hw w' hw' h => by
    rw [hψe ⟨w, hw⟩, hψe ⟨w', hw'⟩] at h
    exact congrArg Subtype.val (α.toHomeomorph.injective (Subtype.ext h))
  have hψb : ∀ w ∈ crossBall (k + 1), ψ w ∈ equator (m + 1) ↔ w ∈ crossSphere (k + 1) := by
    intro w hw
    have h1 := hα ⟨w, hw⟩
    rw [← hψe ⟨w, hw⟩] at h1
    rw [← h1, ← hB'.2, Lemma19.plBoundary_hemisphere (by norm_num)]
    exact ⟨fun h => ⟨hψmem w hw, h⟩, fun h => h.2⟩
  obtain ⟨Ψ, hΨ, hΨi, hΨm, hΨs, hΨimg, hΨd⟩ := exists_sweep hψ hψinj
    (fun w hw => hBH (hψmem w hw)) hψb
  rw [hψimg] at hΨimg
  -- the swept ball
  set W := Ψ '' crossBall (k + 2)
  let eW : PLEquiv (crossBall (k + 2)) W :=
    PLEquiv.ofInjOn' (isCompactPolyhedron_crossBall _) hΨ hΨi rfl
  have hWball : IsPLBallE (k + 2) W := (isPLBall_crossBall _).of_plEquiv eW
  have hWbd : plBoundary (k + 2) W = B'a ∪ mir '' B'a := by
    rw [eW.plBoundary_target (isPLBall_crossBall _), plBoundary_crossBall, ← hΨimg]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (PLEquiv.ofInjOn'_apply _ _ _ _ x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, crossSphere_subset_crossBall hx⟩, hx,
        (PLEquiv.ofInjOn'_apply (isCompactPolyhedron_crossBall _) hΨ hΨi rfl
          ⟨x, crossSphere_subset_crossBall hx⟩).symm⟩
  have hWprop : IsProperBallPair (m + 2) (k + 2) (crossBall (m + 2)) W := by
    refine ⟨⟨isPLBall_crossBall _, hWball, hΨm.image_subset⟩, ?_⟩
    rw [plBoundary_crossBall, hWbd, ← hΨimg]
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, (hΨs x hx).1 hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, crossSphere_subset_crossBall hx, rfl⟩,
        (hΨs x (crossSphere_subset_crossBall hx)).2 hx⟩
  have hWflat : Disjoint W (coordSub (m + 2) (b + 1)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, hdw⟩ := hΨd x hx
    exact not_mem_coordSub_of_dropZero hdw
      (Set.disjoint_left.1 hB'b (hψmem w hw))
  -- relative unknotting carries the flat ball onto `D`
  have hstd₁ := isStdBallPair_flat (m := m) (b := b) (by omega)
  have hstd₂ := MW.unknotBallStmt_all' (b + 1) (m + 2) (by omega) (Fin (m + 2) → ℝ) _ _ hD
  obtain ⟨g, g', hg, hg', hgm, hg'm, hgi, hgi', hgfix⟩ :=
    exists_relBoundary_homeo hstd₁.isProperBallPair.1.2.1 hD.1.2.1
      ((plBoundary_crossBall_inter (by omega)).trans hDb.symm)
  obtain ⟨H, H', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_relHomeo_of_isStdBallPair (by omega) (by omega) hstd₁ hstd₂ hg hg' hgm hg'm hgi hgi'
      hgfix
  obtain ⟨hDa, hDabd⟩ := isProperBallPair_image h1 h2 h3 h4 h5 h6 hWprop
  have hWsph : ∀ y ∈ plBoundary (k + 2) W, y ∈ crossSphere (m + 2) := fun y hy => by
    rw [← hWprop.2, plBoundary_crossBall] at hy; exact hy.2
  refine ⟨H '' W, hDa, ?_, ?_⟩
  · rw [hDabd, ← hWbd]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h7 x (by rw [plBoundary_crossBall]; exact hWsph x hx)]; exact hx
    · intro hy
      exact ⟨y, hy, h7 y (by rw [plBoundary_crossBall]; exact hWsph y hy)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hD'
    have hxB : x ∈ crossBall (m + 2) := hWprop.1.2.2 hx
    obtain ⟨f, hf, hfz⟩ : ∃ f ∈ crossBall (m + 2) ∩ coordSub (m + 2) (b + 1), H f = H x :=
      ⟨g' (H x), hg'm hD', by rw [h8 _ (hg'm hD'), hgi' hD']⟩
    have hfx : f = x := by
      have := congrArg H' hfz
      rwa [h5 hf.1, h5 hxB] at this
    exact Set.disjoint_left.1 hWflat hx (hfx ▸ hf.2)

end Model

end TopComb.HW
