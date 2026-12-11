module

public import TopComb.MW.GenPos.PushOneFacts
public import TopComb.MW.GenPos.Perimeter

@[expose] public section

/-!
# The push-off annulus from the geometric data (for `PushOffStmt 1`)

`TopComb.MW.PushOne.Geo.annulus`: from the geometric hypotheses `TopComb.MW.PushOne.Geo` on the annulus data
(and the bridge avoidance), the zig-zag map of `TopComb.MW.PushOne.Blocks.toData`, read through the
perimeter coordinate `TopComb.MW.Perimeter.θ`, is a PL embedding `CubeBd 2 × [0, 1] → |K|` starting at
the given loop and meeting `X` only on the polygon.

* PL: `TopComb.MW.ZigZag.Data.isPiecewiseAffineOn_map` and `TopComb.MW.Perimeter.isPiecewiseAffineOn_comp_θ`.
* Injective: `TopComb.MW.ZigZag.Data.injOn_map`, with the pair condition `TopComb.MW.PushOne.Blocks.pair`
  and the facts `TopComb.MW.PushOne.Geo.facts`.
* Start: on the bottom edge the map is the affine interpolation of the polygon vertices and edge
  midpoints.
-/

noncomputable section

open Set Metric Module Geometry TopComb

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

namespace Geo

variable {K : SimplicialComplex ℝ E} [Fintype K.vertices] [DecidableEq K.vertices]
  {D : Blocks E} {γ : ℕ → ℝ → E} {t : ℕ → ℝ} {ρ : ℕ → Finset E} {X : Set E}
  (G : Geo K D γ t ρ X)
include G

theorem Hper (j r : ℕ) : D.H (j + D.N) r = D.H j r := by
  rw [G.Hdef, G.Hdef, G.Wper, G.γcongr _ _ (G.Wper j)]

theorem Winj {j j' : ℕ} (hj : j < D.N) (hj' : j' < D.N) (h : D.W j = D.W j') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact G.Wne j (j' - j) (by omega) (by omega) (by rw [show j + (j' - j) = j' by omega, h])
  · exact G.Wne j' (j - j') (by omega) (by omega) (by rw [show j' + (j - j') = j by omega, h])

theorem Wmod (j : ℕ) : D.W j = D.W (j % D.N) := by
  have hN := G.N3
  conv_lhs => rw [← Nat.mod_add_div j D.N]
  generalize j / D.N = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, G.Wper, ih]

theorem sec_sub_space {j r : ℕ} (hr : r ≤ D.R) : D.Sec j r ⊆ K.space := by
  obtain ⟨σ, hσ, hwσ, hσx⟩ := G.sec_face j hr
  have hlt := (G.sec j).t_mono (show r < r + 1 by omega) (by omega)
  refine (convexHull_min ?_ (convex_convexHull ℝ _)).trans (K.convexHull_subset_space hσ)
  intro y hy
  simp only [mem_insert_iff, mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact subset_convexHull ℝ _ hwσ
  · rw [G.Hdef]; exact hσx _ ⟨le_rfl, hlt.le⟩ _ half_mem
  · rw [G.Hdef]; exact hσx _ ⟨hlt.le, le_rfl⟩ _ half_mem

theorem br_sub_space (i : ℕ) : D.Br0 i ∪ D.Br1 i ⊆ K.space := by
  obtain ⟨hm, hq, hp, hq'⟩ := G.ρpts i
  rintro y (hy | hy) <;> refine K.convexHull_subset_space (G.ρK i) (convexHull_min ?_
    (convex_convexHull ℝ _) hy) <;> intro z hz <;>
    simp only [mem_insert_iff, mem_singleton_iff] at hz <;> rcases hz with rfl | rfl | rfl <;>
    assumption

/-- Each image triangle is a sector triangle or a bridge triangle. -/
theorem img_cases (hP : D.Params) {ℓ : ℕ} :
    (∃ j r, r ≤ D.R ∧ D.toData.img ℓ = D.Sec j r) ∨
      ∃ i, D.toData.img ℓ = D.Br0 i ∨ D.toData.img ℓ = D.Br1 i := by
  have hR := hP.hR
  obtain ⟨i, k, hk, rfl⟩ := D.exists_blk ℓ
  have hB : D.B = D.R + 3 := rfl
  have kind : k + 1 ≤ D.R ∨ k = D.R ∨ k = D.R + 1 ∨ k = D.R + 2 := by omega
  rcases kind with h | rfl | rfl | rfl
  · exact Or.inl ⟨i, k + 1, h, D.img_A G.ends h⟩
  · exact Or.inr ⟨i, Or.inl D.img_B⟩
  · exact Or.inr ⟨i, Or.inr D.img_C⟩
  · exact Or.inl ⟨i + 1, 0, by omega, D.img_D hP G.ends⟩

theorem img_sub_space (hP : D.Params) (ℓ : ℕ) : D.toData.img ℓ ⊆ K.space := by
  rcases G.img_cases hP (ℓ := ℓ) with ⟨j, r, hr, h⟩ | ⟨i, h | h⟩ <;> rw [h]
  · exact G.sec_sub_space hr
  · exact subset_union_left.trans (G.br_sub_space i)
  · exact subset_union_right.trans (G.br_sub_space i)

omit [DecidableEq E] [Fintype K.vertices] [DecidableEq K.vertices] in
omit G in
theorem strip_eq (hP : D.Params) (hθ0 : D.θ 0 = 0) (hθN : D.θ D.N = 8) :
    D.toData.strip (D.N * D.B) = Icc 0 8 ×ˢ Icc 0 1 := by
  have hR := hP.hR
  obtain ⟨b0, c0, -, -⟩ := D.at_A (i := 0) (k := 0) (by omega)
  obtain ⟨bL, cL, -, -⟩ := D.at_A (i := D.N) (k := 0) (by omega)
  simp only [zero_mul, add_zero, zero_add, Blocks.x_one] at b0 c0 bL cL
  ext ⟨τ, t'⟩
  simp only [ZigZag.Data.strip, ZigZag.Data.xe, mem_ofPred_eq, mem_prod, mem_Icc, b0, c0, bL,
    cL, hθ0, hθN]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨by linarith, by linarith⟩, h1, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3, h4, by linarith, by linarith⟩

/-- **The bottom edge** is the polygon. -/
theorem map_bottom (hP : D.Params) (hθ0 : D.θ 0 = 0) (hθN : D.θ D.N = 8)
    {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 8) : ∃ i < D.N, τ ∈ Icc (D.θ i) (D.θ (i + 1)) ∧
      D.toData.map (D.N * D.B) (τ, 0) =
        AffineMap.lineMap (D.W i) (D.W (i + 1)) ((τ - D.θ i) / (D.θ (i + 1) - D.θ i)) := by
  classical
  have hR := hP.hR
  have hN := G.N3
  have hstep : ∀ ℓ < D.N * D.B, D.toData.Step ℓ := fun ℓ hℓ => hP.step hℓ
  obtain ⟨i, hi, hτi', hτi⟩ : ∃ i, i < D.N ∧ D.θ i ≤ τ ∧ τ ≤ D.θ (i + 1) := by
    have hex : ∃ i, i < D.N ∧ τ ≤ D.θ (i + 1) :=
      ⟨D.N - 1, by omega, by rw [show D.N - 1 + 1 = D.N by omega, hθN]; exact hτ.2.le⟩
    obtain ⟨hi, hτi⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, hi, ?_, hτi⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0, hθ0]; exact hτ.1
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      simp only [not_and, not_le] at this
      have h1 := (this (by omega)).le
      rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at h1
  refine ⟨i, hi, ⟨hτi', hτi⟩, ?_⟩
  have hlt := hP.mono i hi
  have hμ : D.μ i = (D.θ i + D.θ (i + 1)) / 2 := rfl
  have hm : D.m i = AffineMap.lineMap (D.W i) (D.W (i + 1)) (1 / 2 : ℝ) := rfl
  have hB : D.B = D.R + 3 := rfl
  have hhalf : ∀ (ℓ : ℕ) (a b : ℝ) (P Q : E), ℓ < D.N * D.B → D.toData.b ℓ = a →
      D.toData.b (ℓ + 1) = b → D.toData.c (ℓ + 1) = D.toData.c ℓ →
      D.toData.f ℓ = P → D.toData.f (ℓ + 1) = Q → D.toData.g (ℓ + 1) = D.toData.g ℓ →
      a ≤ τ → τ ≤ b → D.toData.map (D.N * D.B) (τ, 0) = AffineMap.lineMap P Q ((τ - a) / (b - a)) := by
    intro ℓ a b P Q hℓ hb hb' hc hf hf' hg h1 h2
    have hmem : (τ, (0 : ℝ)) ∈ D.toData.tri ℓ :=
      ⟨le_rfl, zero_le_one, by simp [ZigZag.Data.xe, hb, h1], by simp [ZigZag.Data.xe, hb', h2]⟩
    rw [ZigZag.Data.map_eq_aff hstep hℓ hmem, ZigZag.Data.aff_apply]
    simp only [ZigZag.Data.ev, ZigZag.Data.xe, ZigZag.Data.D, ZigZag.Data.V, hb, hb', hc, hf, hf',
      hg, sub_self, add_zero, sub_zero, one_mul, zero_mul, one_smul, zero_smul,
      AffineMap.lineMap_apply_module]
    module
  have hℓbound : ∀ k < D.B, i * D.B + k < D.N * D.B := fun k hk => by
    have := Nat.mul_le_mul_right D.B (show i + 1 ≤ D.N by omega); rw [Nat.succ_mul] at this
    omega
  by_cases hh : τ ≤ D.μ i
  · obtain ⟨b1, c1, f1, g1⟩ := D.at_A (i := i) (k := D.R - 1) (by omega)
    obtain ⟨b2, c2, f2, g2⟩ := D.at_B (i := i)
    have e : i * D.B + (D.R - 1) + 1 = i * D.B + D.R := by omega
    rw [show D.R - 1 + 1 = D.R by omega] at c1 g1
    rw [hhalf _ _ _ _ _ (hℓbound _ (by omega)) b1 (e ▸ b2) (by rw [e, c2, c1]) f1 (e ▸ f2)
      (by rw [e, g2, g1]) hτi' hh, hm, lineMap_lineMap_half]
    congr 1
    rw [hμ]
    generalize D.θ i = a at *
    generalize D.θ (i + 1) = b at *
    have hd : b - a ≠ 0 := by linarith
    have hd3 : -a + b ≠ 0 := by linarith
    have hd2 : (a + b) / 2 - a ≠ 0 := by linarith
    show (τ - a) / ((a + b) / 2 - a) / 2 = (τ - a) / (b - a)
    rw [show (a + b) / 2 - a = (b - a) / 2 by ring, div_div, div_mul_cancel₀ _ two_ne_zero]
  · push Not at hh
    obtain ⟨b1, c1, f1, g1⟩ := D.at_D (i := i)
    obtain ⟨b2, c2, f2, g2⟩ := D.at_A (i := i + 1) (k := 0) (by omega)
    simp only [zero_add, Blocks.x_one] at b2 c2 f2 g2
    have e : i * D.B + (D.R + 2) + 1 = (i + 1) * D.B + 0 := Blocks.succ_D
    rw [hhalf _ _ _ _ _ (hℓbound _ (by omega)) b1 (e ▸ b2) (by rw [e, c2, c1]) f1 (e ▸ f2)
      (by rw [e, g2, g1]) hh.le hτi, hm]
    have hl : ∀ (a b : E) (κ : ℝ), AffineMap.lineMap (AffineMap.lineMap a b (1 / 2 : ℝ)) b κ =
        AffineMap.lineMap a b (1 / 2 + κ / 2) := fun a b κ => by
      simp only [AffineMap.lineMap_apply_module]; module
    rw [hl]
    congr 1
    rw [hμ]
    generalize D.θ i = a at *
    generalize D.θ (i + 1) = b at *
    have hd : b - a ≠ 0 := by linarith
    have hd3 : -a + b ≠ 0 := by linarith
    have hd' : b - (a + b) / 2 ≠ 0 := by linarith
    show 1 / 2 + (τ - (a + b) / 2) / (b - (a + b) / 2) / 2 = (τ - a) / (b - a)
    rw [show b - (a + b) / 2 = (b - a) / 2 by ring, div_div, div_mul_cancel₀ _ two_ne_zero]
    field_simp
    ring


omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] [Fintype K.vertices]
  [DecidableEq K.vertices] in
omit G in
theorem θ_bounds (hP : D.Params) (hθ0 : D.θ 0 = 0) (hθN : D.θ D.N = 8) {j : ℕ} (hj : j ≤ D.N) :
    0 ≤ D.θ j ∧ D.θ j ≤ 8 := by
  have up : ∀ k, k ≤ j → D.θ 0 ≤ D.θ k := fun k hk => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hP.mono k (by omega)).le
  have dn : ∀ k, j + k ≤ D.N → D.θ j ≤ D.θ (j + k) := fun k hk => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (ih (by omega)).trans (hP.mono (j + k) (by omega)).le
  refine ⟨hθ0 ▸ up j le_rfl, ?_⟩
  have := dn (D.N - j) (by omega)
  rwa [show j + (D.N - j) = D.N by omega, hθN] at this

/-- **The push-off annulus.** -/
theorem annulus (hP : D.Params) (hθ0 : D.θ 0 = 0) (hθN : D.θ D.N = 8) {u : (Fin 2 → ℝ) → E}
    (hbot : ∀ i < D.N, ∀ τ ∈ Icc (D.θ i) (D.θ (i + 1)), u (Perimeter.P τ) =
      AffineMap.lineMap (D.W i) (D.W (i + 1)) ((τ - D.θ i) / (D.θ (i + 1) - D.θ i)))
    (hbr : ∀ i y, (y ∈ D.Br0 i ∨ y ∈ D.Br1 i) → y ∈ X → y = D.m i) :
    ∃ A : (Fin 2 → ℝ) × ℝ → E,
      TauCeti.IsPiecewiseAffineOn A (CubeBd 2 ×ˢ Icc 0 1) ∧ InjOn A (CubeBd 2 ×ˢ Icc 0 1) ∧
      (∀ x ∈ CubeBd 2, A (x, 0) = u x) ∧ MapsTo A (CubeBd 2 ×ˢ Icc 0 1) K.space ∧
      A '' (CubeBd 2 ×ˢ Icc 0 1) ∩ X ⊆ u '' CubeBd 2 := by
  have hR := hP.hR
  have hN := G.N3
  have hB : D.B = D.R + 3 := rfl
  have hL : 0 < (D.N * D.B) := Nat.mul_pos (by omega) (by omega)
  have hstep : ∀ ℓ < (D.N * D.B), D.toData.Step ℓ := fun ℓ hℓ => hP.step hℓ
  have hstrip := strip_eq (D := D) hP hθ0 hθN
  have hPL := D.toData.isPiecewiseAffineOn_map hstep hL
  rw [hstrip] at hPL
  obtain ⟨b0, c0, f0, g0⟩ := D.at_A (i := 0) (k := 0) (by omega)
  obtain ⟨bL, cL, fL, gL⟩ := D.at_A (i := D.N) (k := 0) (by omega)
  simp only [zero_mul, add_zero, zero_add, Blocks.x_one] at b0 c0 f0 g0 bL cL fL gL
  have hxe0 : ∀ t', D.toData.xe 0 t' = 0 := fun t' => by simp [ZigZag.Data.xe, b0, c0, hθ0]
  have hxeL : ∀ t', D.toData.xe (D.N * D.B) t' = 8 := fun t' => by
    simp only [ZigZag.Data.xe, bL, cL, hθN]; ring
  have hper : ∀ t' ∈ Icc (0 : ℝ) 1, D.toData.map (D.N * D.B) (0, t') = D.toData.map (D.N * D.B) (8, t') := fun t' ht' => by
    have h1 := D.toData.map_crossEdge hstep (Nat.zero_le (D.N * D.B)) hL ht'.1 ht'.2
    have h2 := D.toData.map_crossEdge hstep le_rfl hL ht'.1 ht'.2
    rw [hxe0] at h1
    rw [hxeL] at h2
    rw [h1, h2]
    simp only [ZigZag.Data.ev, f0, g0, fL, gL]
    rw [show D.H D.N 1 = D.H (0 + D.N) 1 by rw [zero_add], G.Hper,
      show D.W D.N = D.W (0 + D.N) by rw [zero_add], G.Wper]
  -- the pieces of the injectivity criterion
  have hnd : ∀ ℓ < (D.N * D.B), D.toData.Nondeg ℓ := fun ℓ _ =>
    D.nondeg hP G.ends (fun i r hr => G.ind_sec i hr) G.ind_br0 G.ind_br1
  have hpair := D.pair hP G.ends G.facts (by omega) G.Wper G.Hper
    (fun j j' hj hj' h => G.Winj hj hj' h)
  have hinj := D.toData.injOn_map hstep hL hnd hpair
  -- the polygon lies in the image of `u`
  have segU : ∀ j, segment ℝ (D.W j) (D.W (j + 1)) ⊆ u '' CubeBd 2 := by
    intro j z hz
    have hjN : j % D.N < D.N := Nat.mod_lt _ (by omega)
    rw [G.Wmod j, show D.W (j + 1) = D.W (j % D.N + 1) from G.Wshiftk (G.Wmod j) 1] at hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    set a := D.θ (j % D.N)
    set b := D.θ (j % D.N + 1)
    have hab := hP.mono _ hjN
    have hτ : a + l * (b - a) ∈ Icc a b := ⟨by nlinarith [hl.1], by nlinarith [hl.2]⟩
    have ha := (θ_bounds (D := D) hP hθ0 hθN (j := j % D.N) hjN.le).1
    have hb := (θ_bounds (D := D) hP hθ0 hθN (j := j % D.N + 1) (by omega)).2
    refine ⟨Perimeter.P (a + l * (b - a)), Perimeter.P_mem ⟨by linarith [hτ.1], by linarith [hτ.2]⟩,
      ?_⟩
    rw [hbot _ hjN _ hτ]
    congr 1
    field_simp [sub_ne_zero.2 hab.ne']
    ring
  refine ⟨fun p => D.toData.map (D.N * D.B) (Perimeter.θ p.1, p.2), ?_, ?_, ?_, ?_, ?_⟩
  · exact Perimeter.isPiecewiseAffineOn_comp_θ hPL hper
  · rintro ⟨x, t'⟩ ⟨hx, ht'⟩ ⟨x', t''⟩ ⟨hx', ht''⟩ h
    have hθx := Perimeter.θ_mem hx
    have hθx' := Perimeter.θ_mem hx'
    have hm1 : (Perimeter.θ x, t') ∈ {p | p ∈ D.toData.strip (D.N * D.B) ∧ p.1 < D.toData.xe (D.N * D.B) p.2} :=
      ⟨by rw [hstrip]; exact ⟨⟨hθx.1, hθx.2.le⟩, ht'⟩, by rw [hxeL]; exact hθx.2⟩
    have hm2 : (Perimeter.θ x', t'') ∈ {p | p ∈ D.toData.strip (D.N * D.B) ∧ p.1 < D.toData.xe (D.N * D.B) p.2} :=
      ⟨by rw [hstrip]; exact ⟨⟨hθx'.1, hθx'.2.le⟩, ht''⟩, by rw [hxeL]; exact hθx'.2⟩
    have := hinj hm1 hm2 h
    simp only [Prod.mk.injEq] at this
    have h1 := congrArg Perimeter.P this.1
    rw [Perimeter.P_θ hx, Perimeter.P_θ hx'] at h1
    exact Prod.ext h1 this.2
  · intro x hx
    obtain ⟨i, hi, hτ, he⟩ := G.map_bottom hP hθ0 hθN (Perimeter.θ_mem hx)
    simp only
    rw [he, ← hbot i hi _ hτ, Perimeter.P_θ hx]
  · rintro ⟨x, t'⟩ ⟨hx, ht'⟩
    have hθx := Perimeter.θ_mem hx
    have hm : (Perimeter.θ x, t') ∈ D.toData.strip (D.N * D.B) := by
      rw [hstrip]; exact ⟨⟨hθx.1, hθx.2.le⟩, ht'⟩
    obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 (D.toData.strip_subset_iUnion_tri hL hm)
    exact G.img_sub_space hP ℓ (D.toData.map_mem_convexHull hstep ℓ.2 hℓ)
  · rintro _ ⟨⟨⟨x, t'⟩, ⟨hx, ht'⟩, rfl⟩, hyX⟩
    have hθx := Perimeter.θ_mem hx
    have hm : (Perimeter.θ x, t') ∈ D.toData.strip (D.N * D.B) := by
      rw [hstrip]; exact ⟨⟨hθx.1, hθx.2.le⟩, ht'⟩
    obtain ⟨ℓ, hℓ⟩ := mem_iUnion.1 (D.toData.strip_subset_iUnion_tri hL hm)
    have hy := D.toData.map_mem_convexHull hstep ℓ.2 hℓ
    change D.toData.map (D.N * D.B) (Perimeter.θ x, t') ∈ D.toData.img ℓ at hy
    simp only at hyX ⊢
    generalize D.toData.map (D.N * D.B) (Perimeter.θ x, t') = y at hy hyX ⊢
    rcases G.img_cases hP (ℓ := ℓ) with ⟨j, r, hr, h⟩ | ⟨i, h | h⟩ <;> rw [h] at hy
    · obtain ⟨τ, hτ, β, hβ, rfl, -, -⟩ := G.secPt hr hy
      have hτI := (G.sec j).piece_sub hr hτ
      have hseg : ∀ z, AffineMap.lineMap (D.W j) z β ∈ segment ℝ (D.W j) z := fun z => by
        rw [segment_eq_image_lineMap]; exact ⟨β, ⟨hβ.1, by linarith [hβ.2]⟩, rfl⟩
      rcases hβ.1.eq_or_lt with hβ0 | hβ0
      · rw [← hβ0, AffineMap.lineMap_apply_zero]
        exact segU j (left_mem_segment ℝ _ _)
      rcases hτI.1.eq_or_lt with hτ0 | hτ0
      · have := hseg (γ j τ)
        rw [← hτ0, G.γ0] at this ⊢
        refine segU (j + (D.N - 1)) ?_
        rw [G.W_add_N_sub, segment_symm]
        exact this
      rcases hτI.2.eq_or_lt with hτ1 | hτ1
      · have := hseg (γ j τ)
        rw [hτ1, G.γ1] at this ⊢
        exact segU j this
      exact absurd hyX (G.good j τ ⟨hτ0, hτ1⟩ β ⟨hβ0, by linarith [hβ.2]⟩)
    · rw [hbr i y (Or.inl hy) hyX]
      exact segU i ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp only [Blocks.m, AffineMap.lineMap_apply_module]; module⟩
    · rw [hbr i y (Or.inr hy) hyX]
      exact segU i ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        simp only [Blocks.m, AffineMap.lineMap_apply_module]; module⟩

end Geo

end PushOne

end TopComb.MW
