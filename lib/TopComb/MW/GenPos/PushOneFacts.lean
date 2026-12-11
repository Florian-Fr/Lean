module

public import TopComb.MW.GenPos.PushOneGeom

@[expose] public section

/-!
# The intersection facts of the push-off annulus (for `PushOffStmt 1`)

From the geometric hypotheses `TopComb.MW.PushOne.Geo` (sector polygons in the links, bridges in fat
faces with barycentric bounds, a generic bridge point) we prove the facts `P2`–`P6` of
`TopComb.MW.PushOne.Blocks.Facts` (`P1` is `TopComb.MW.PushOne.Sector.Hyp.inter`).

The separation arguments use the global barycentric coordinates `TopComb.MW.HalfStar.lam`: the
sector `j` has coordinate `≥ 1/2` at `W j`, the bridges of the edge `i` have coordinates `≤ 1/2`
at both ends of the edge and coordinate sum `≥ 7/8` there.
-/

noncomputable section

open Set Metric Module Geometry TopComb

namespace TopComb.MW

namespace PushOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

open HalfStar in
/-- The geometric hypotheses on the annulus data. -/
structure Geo (K : SimplicialComplex ℝ E) [Fintype K.vertices] [DecidableEq K.vertices]
    (D : Blocks E) (γ : ℕ → ℝ → E) (t : ℕ → ℝ) (ρ : ℕ → Finset E) (X : Set E) : Prop where
  N3 : 3 ≤ D.N
  Wper : ∀ j, D.W (j + D.N) = D.W j
  Wne : ∀ a k, 0 < k → k < D.N → D.W (a + k) ≠ D.W a
  Wshift : ∀ a b, D.W a = D.W b → D.W (a + 1) = D.W (b + 1)
  γcongr : ∀ a b, D.W a = D.W b → γ a = γ b
  Hdef : ∀ j r, D.H j r = AffineMap.lineMap (D.W j) (γ j (t r)) (1 / 2 : ℝ)
  sec : ∀ j, Sector.Hyp K (D.W j) (γ j) t D.R
  γ0 : ∀ j, γ j 0 = D.W (j + (D.N - 1))
  γ1 : ∀ j, γ j 1 = D.W (j + 1)
  good : ∀ j, ∀ τ ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) 1,
    AffineMap.lineMap (D.W j) (γ j τ) s ∉ X
  WX : ∀ j, D.W j ∈ X
  ρK : ∀ i, ρ i ∈ K.faces
  ρW : ∀ i, D.W i ∈ ρ i ∧ D.W (i + 1) ∈ ρ i
  ρpts : ∀ i, D.m i ∈ convexHull ℝ (ρ i : Set E) ∧ D.H i D.R ∈ convexHull ℝ (ρ i : Set E) ∧
    D.p i ∈ convexHull ℝ (ρ i : Set E) ∧ D.H (i + 1) 1 ∈ convexHull ℝ (ρ i : Set E)
  lamp : ∀ i, lam K (D.p i) (D.W i) < 1 / 2 ∧ lam K (D.p i) (D.W (i + 1)) < 1 / 2 ∧
    7 / 8 ≤ lam K (D.p i) (D.W i) + lam K (D.p i) (D.W (i + 1))
  lamq : ∀ i, lam K (D.H i D.R) (D.W (i + 1)) < 1 / 2 ∧
    7 / 8 ≤ lam K (D.H i D.R) (D.W i) + lam K (D.H i D.R) (D.W (i + 1))
  lamq' : ∀ i, lam K (D.H (i + 1) 1) (D.W i) < 1 / 2 ∧
    7 / 8 ≤ lam K (D.H (i + 1) 1) (D.W i) + lam K (D.H (i + 1) 1) (D.W (i + 1))
  pgen : ∀ i, D.p i ∉ affineSpan ℝ ({D.m i, D.H i D.R, D.H (i + 1) 1} : Set E)

theorem half_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

omit [DecidableEq E] in
/-- The halving map is injective. -/
theorem half_inj {w a b : E}
    (h : AffineMap.lineMap w a (1 / 2 : ℝ) = AffineMap.lineMap w b (1 / 2 : ℝ)) : a = b := by
  simp only [AffineMap.lineMap_apply_module] at h
  exact smul_right_injective E (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_left_cancel h)

omit [DecidableEq E] in
/-- Coordinates of a convex combination of points of a face. -/
theorem lam_comb {K : SimplicialComplex ℝ E} [Fintype K.vertices] [DecidableEq K.vertices]
    {σ : Finset E} (hσ : σ ∈ K.faces) {a b c : E}
    (ha : a ∈ convexHull ℝ (σ : Set E)) (hb : b ∈ convexHull ℝ (σ : Set E))
    (hc : c ∈ convexHull ℝ (σ : Set E)) {α β γ' : ℝ} (h0 : 0 ≤ α) (h1 : 0 ≤ β) (h2 : 0 ≤ γ')
    (hs : α + β + γ' = 1) {v : E} (hv : v ∈ σ) :
    HalfStar.lam K (α • a + β • b + γ' • c) v =
      α * HalfStar.lam K a v + β * HalfStar.lam K b v + γ' * HalfStar.lam K c v ∧
      α • a + β • b + γ' • c ∈ convexHull ℝ (σ : Set E) := by
  have hx : α • a + β • b + γ' • c ∈ convexHull ℝ (σ : Set E) := by
    have := (convex_convexHull ℝ (σ : Set E)).sum_mem (t := Finset.univ) (w := ![α, β, γ'])
      (z := ![a, b, c]) (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
      (fun i _ => by fin_cases i <;> simpa)
    simpa [Fin.sum_univ_three] using this
  refine ⟨?_, hx⟩
  rw [← HalfStar.simplexCoord_eq_lam hσ hx ⟨v, hv⟩, ← HalfStar.simplexCoord_eq_lam hσ ha ⟨v, hv⟩,
    ← HalfStar.simplexCoord_eq_lam hσ hb ⟨v, hv⟩, ← HalfStar.simplexCoord_eq_lam hσ hc ⟨v, hv⟩]
  exact affine_coeffs3 _ hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum3 {a b c : E} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : E → ℝ) :
    ∑ y ∈ ({a, b, c} : Finset E), f y = f a + f b + f c := by
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; ring

omit [DecidableEq E] in
/-- `h (α z₁ + β z₂) = α h z₁ + β h z₂` for the halving map. -/
theorem half_comb (w z₁ z₂ : E) {α β : ℝ} (h : α + β = 1) :
    α • AffineMap.lineMap w z₁ (1 / 2 : ℝ) + β • AffineMap.lineMap w z₂ (1 / 2 : ℝ) =
      AffineMap.lineMap w (AffineMap.lineMap z₁ z₂ β) (1 / 2 : ℝ) := by
  have hα : α = 1 - β := by linarith
  subst hα
  simp only [AffineMap.lineMap_apply_module]; module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
theorem pos_zero {c l : ℝ} (hc : 0 ≤ c) (hl : l < 1 / 2) (h : 0 ≤ c * (l - 1 / 2)) : c = 0 := by
  by_contra hne
  have := mul_pos (lt_of_le_of_ne hc (Ne.symm hne)) (sub_pos.2 hl)
  nlinarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem sum4 {a b c d : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (f : E → ℝ) :
    ∑ y ∈ ({a, b, c, d} : Finset E), f y = f a + f b + f c + f d := by
  rw [Finset.sum_insert (by simp [hab, hac, had]), sum3 hbc hbd hcd]; ring

namespace Geo

variable {K : SimplicialComplex ℝ E} [Fintype K.vertices] [DecidableEq K.vertices]
  {D : Blocks E} {γ : ℕ → ℝ → E} {t : ℕ → ℝ} {ρ : ℕ → Finset E} {X : Set E}
  (G : Geo K D γ t ρ X)
include G

theorem W_add_N_sub (j : ℕ) : D.W (j + (D.N - 1) + 1) = D.W j := by
  rw [show j + (D.N - 1) + 1 = j + D.N by have := G.N3; omega, G.Wper]

theorem W_two_ne (a : ℕ) : D.W (a + 2) ≠ D.W a := G.Wne a 2 (by norm_num) (by have := G.N3; omega)

theorem W_succ_ne (a : ℕ) : D.W (a + 1) ≠ D.W a := G.Wne a 1 (by norm_num) (by have := G.N3; omega)

/-- `m i` is the halved image of the end of the sector path `i`. -/
theorem m_eq_H (i : ℕ) : D.m i = AffineMap.lineMap (D.W i) (γ i 1) (1 / 2 : ℝ) := by
  rw [G.γ1]; rfl

/-- ... and of the start of the sector path `i + 1`. -/
theorem m_eq_H' (i : ℕ) : D.m i = AffineMap.lineMap (D.W (i + 1)) (γ (i + 1) 0) (1 / 2 : ℝ) := by
  rw [G.γ0, show i + 1 + (D.N - 1) = i + D.N by have := G.N3; omega, G.Wper]
  simp only [Blocks.m, AffineMap.lineMap_apply_module]; module

/-- Sector points lie in `|K|`. -/
theorem sec_space {j : ℕ} {τ β : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (D.W j) (γ j τ) β ∈ K.space := by
  obtain ⟨r, hr, hτr⟩ := (G.sec j).exists_piece hτ
  obtain ⟨σ, ⟨hσK, -, hσw⟩, hσγ⟩ := (G.sec j).face r hr
  rw [Finset.union_singleton] at hσw
  refine K.convexHull_subset_space hσw ?_
  rw [AffineMap.lineMap_apply_module]
  refine convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
    (convexHull_mono (by simp [Set.subset_insert]) (hσγ ⟨τ, hτr, rfl⟩)) (by linarith [hβ.2])
    hβ.1 (by ring)

/-- Points of a sector triangle, with their coordinate at the apex. -/
theorem secPt {j r : ℕ} (hr : r ≤ D.R) {x : E} (hx : x ∈ D.Sec j r) :
    ∃ τ ∈ Icc (t r) (t (r + 1)), ∃ β ∈ Icc (0 : ℝ) (1 / 2),
      x = AffineMap.lineMap (D.W j) (γ j τ) β ∧ HalfStar.lam K x (D.W j) = 1 - β ∧
      x ∈ K.space := by
  unfold Blocks.Sec at hx
  rw [G.Hdef, G.Hdef] at hx
  obtain ⟨τ, hτ, β, hβ, rfl⟩ := (G.sec j).mem hr hx
  have hτ' := (G.sec j).piece_sub hr hτ
  have hβ' : β ∈ Icc (0 : ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
  exact ⟨τ, hτ, β, hβ, rfl, (G.sec j).lam_eq hτ' hβ', G.sec_space hτ' hβ'⟩

/-- A path point equal to a polygon vertex is an end of the path. -/
theorem endpt {j a : ℕ} {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (h : γ j τ = D.W a) : τ = 0 ∨ τ = 1 := by
  by_contra hcon
  push Not at hcon
  apply G.good j τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hcon.1), lt_of_le_of_ne hτ.2 hcon.2⟩ 1
    ⟨one_pos, le_rfl⟩
  rw [AffineMap.lineMap_apply_one, h]
  exact G.WX a

theorem r_of_one {r : ℕ} (hr : r ≤ D.R) (h : (1 : ℝ) ∈ Icc (t r) (t (r + 1))) : r = D.R := by
  by_contra hne
  have := (G.sec 0).t_mono (show r + 1 < D.R + 1 by omega) le_rfl
  rw [(G.sec 0).t1] at this
  linarith [h.2]

theorem r_of_zero {r : ℕ} (hr : r ≤ D.R) (h : (0 : ℝ) ∈ Icc (t r) (t (r + 1))) : r = 0 := by
  by_contra hne
  have := (G.sec 0).t_mono (show 0 < r by omega) (by omega)
  rw [(G.sec 0).t0] at this
  linarith [h.1]


/-- **Two different sectors** meet only at a common edge midpoint (`P2`). -/
theorem P2 {j j' r r' : ℕ} (hr : r ≤ D.R) (hr' : r' ≤ D.R) (hW : D.W j ≠ D.W j') {x : E}
    (hx : x ∈ D.Sec j r) (hx' : x ∈ D.Sec j' r') :
    (D.W j' = D.W (j + 1) ∧ r = D.R ∧ r' = 0 ∧ x = D.m j) ∨
      (D.W j = D.W (j' + 1) ∧ r' = D.R ∧ r = 0 ∧ x = D.m j') := by
  obtain ⟨τ, hτ, β, hβ, hxe, hl, hxK⟩ := G.secPt hr hx
  obtain ⟨τ', hτ', β', hβ', hxe', hl', -⟩ := G.secPt hr' hx'
  have hsum := sum_lam_le hxK {D.W j, D.W j'}
  rw [Finset.sum_pair hW, hl, hl'] at hsum
  have hb : β = 1 / 2 := by linarith [hβ.2, hβ'.2]
  have hb' : β' = 1 / 2 := by linarith [hβ.2, hβ'.2]
  have hmid := HalfStar.eq_midpoint hxK hW (by rw [hl]; linarith) (by rw [hl']; linarith)
  have hmj : (1 / 2 : ℝ) • D.W j + (1 / 2 : ℝ) • D.W j' =
      AffineMap.lineMap (D.W j) (D.W j') (1 / 2 : ℝ) := by
    simp only [AffineMap.lineMap_apply_module]; norm_num
  have hz : γ j τ = D.W j' := by
    rw [hxe, hb, hmj] at hmid; exact half_inj hmid
  have hmj' : (1 / 2 : ℝ) • D.W j + (1 / 2 : ℝ) • D.W j' =
      AffineMap.lineMap (D.W j') (D.W j) (1 / 2 : ℝ) := by
    simp only [AffineMap.lineMap_apply_module]; module
  have hz' : γ j' τ' = D.W j := by
    rw [hxe', hb', hmj'] at hmid; exact half_inj hmid
  have hτI := (G.sec j).piece_sub hr hτ
  have hτI' := (G.sec j').piece_sub hr' hτ'
  have hmm : x = AffineMap.lineMap (D.W j) (D.W j') (1 / 2 : ℝ) := by rw [hxe, hb, hz]
  rcases G.endpt hτI hz with h0 | h1 <;> rcases G.endpt hτI' hz' with h0' | h1'
  · -- both at the start: impossible
    exfalso
    rw [h0, G.γ0] at hz
    rw [h0', G.γ0] at hz'
    have e1 := G.Wshift _ _ hz
    rw [G.W_add_N_sub] at e1
    have e2 := G.Wshift _ _ hz'
    rw [G.W_add_N_sub] at e2
    have e3 := G.Wshift _ _ e2
    exact G.W_two_ne j (by rw [show j + 2 = j + 1 + 1 by ring, ← e3, ← e1])
  · -- `τ = 0`, `τ' = 1`
    right
    rw [h1', G.γ1] at hz'
    rw [h0] at hτ
    refine ⟨hz'.symm, G.r_of_one hr' (h1' ▸ hτ'), G.r_of_zero hr hτ, ?_⟩
    rw [hmm]
    simp only [Blocks.m, AffineMap.lineMap_apply_module, ← hz']
    module
  · -- `τ = 1`, `τ' = 0`
    left
    rw [h1, G.γ1] at hz
    rw [h0'] at hτ'
    refine ⟨hz.symm, G.r_of_one hr (h1 ▸ hτ), G.r_of_zero hr' hτ', ?_⟩
    rw [hmm, ← hz]; rfl
  · -- both at the end: impossible
    exfalso
    rw [h1, G.γ1] at hz
    rw [h1', G.γ1] at hz'
    exact G.W_two_ne j (by rw [show j + 2 = j + 1 + 1 by ring, G.Wshift _ _ hz, hz'])


/-! ### Bridges -/

theorem lam_m_i (i : ℕ) : HalfStar.lam K (D.m i) (D.W i) = 1 / 2 := by
  rw [G.m_eq_H, (G.sec i).lam_eq ⟨zero_le_one, le_rfl⟩ half_mem]; norm_num

theorem lam_m_i' (i : ℕ) : HalfStar.lam K (D.m i) (D.W (i + 1)) = 1 / 2 := by
  rw [G.m_eq_H', (G.sec (i + 1)).lam_eq ⟨le_rfl, zero_le_one⟩ half_mem]; norm_num

theorem lam_q (i : ℕ) : HalfStar.lam K (D.H i D.R) (D.W i) = 1 / 2 := by
  rw [G.Hdef, (G.sec i).lam_eq ((G.sec i).t_mem (by omega)) half_mem]; norm_num

theorem lam_q' (i : ℕ) : HalfStar.lam K (D.H (i + 1) 1) (D.W (i + 1)) = 1 / 2 := by
  rw [G.Hdef, (G.sec (i + 1)).lam_eq ((G.sec (i + 1)).t_mem (by have := G.N3; omega)) half_mem]
  norm_num

/-- Coordinates on the bridges. -/
theorem br_bounds {i : ℕ} {x : E} (hx : x ∈ D.Br0 i ∨ x ∈ D.Br1 i) :
    x ∈ K.space ∧ HalfStar.lam K x (D.W i) ≤ 1 / 2 ∧ HalfStar.lam K x (D.W (i + 1)) ≤ 1 / 2 ∧
      7 / 8 ≤ HalfStar.lam K x (D.W i) + HalfStar.lam K x (D.W (i + 1)) := by
  obtain ⟨hm, hq, hp, hq'⟩ := G.ρpts i
  obtain ⟨hp1, hp2, hp3⟩ := G.lamp i
  obtain ⟨hq1, hq2⟩ := G.lamq i
  obtain ⟨hq'1, hq'2⟩ := G.lamq' i
  have hm1 := G.lam_m_i i
  have hm2 := G.lam_m_i' i
  have hqq := G.lam_q i
  have hqq' := G.lam_q' i
  rcases hx with hx | hx
  · obtain ⟨α, β, γ', h0, h1, h2, hs, rfl⟩ := exists_coeffs3 hx
    obtain ⟨e1, hxσ⟩ := lam_comb (G.ρK i) hm hq hp h0 h1 h2 hs (G.ρW i).1
    obtain ⟨e2, -⟩ := lam_comb (G.ρK i) hm hq hp h0 h1 h2 hs (G.ρW i).2
    refine ⟨K.convexHull_subset_space (G.ρK i) hxσ, ?_, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e2]; nlinarith
    · rw [e1, e2]; nlinarith
  · obtain ⟨α, β, γ', h0, h1, h2, hs, rfl⟩ := exists_coeffs3 hx
    obtain ⟨e1, hxσ⟩ := lam_comb (G.ρK i) hm hp hq' h0 h1 h2 hs (G.ρW i).1
    obtain ⟨e2, -⟩ := lam_comb (G.ρK i) hm hp hq' h0 h1 h2 hs (G.ρW i).2
    refine ⟨K.convexHull_subset_space (G.ρK i) hxσ, ?_, ?_, ?_⟩
    · rw [e1]; nlinarith
    · rw [e2]; nlinarith
    · rw [e1, e2]; nlinarith

/-- A sector point has coordinate `≤ 1/8` at a vertex outside the bridge edge... in the form: a
point of a sector `j` and of a bridge `i` has `W j ∈ {W i, W (i + 1)}`. -/
theorem sec_br_vertex {j r i : ℕ} (hr : r ≤ D.R) {x : E} (hx : x ∈ D.Sec j r)
    (hx' : x ∈ D.Br0 i ∨ x ∈ D.Br1 i) : D.W j = D.W i ∨ D.W j = D.W (i + 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ, -, β, hβ, -, hl, hxK⟩ := G.secPt hr hx
  obtain ⟨-, -, -, hb⟩ := G.br_bounds hx'
  have := sum_lam_le hxK {D.W j, D.W i, D.W (i + 1)}
  rw [sum3 hcon.1 hcon.2 (G.W_succ_ne i).symm, hl] at this
  linarith [hβ.2]


/-- A point of the segment between two path points of one piece is a path point of that piece. -/
theorem piece_lineMap {j r : ℕ} (hr : r ≤ D.R) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1) :
    ∃ τ ∈ Icc (t r) (t (r + 1)),
      AffineMap.lineMap (γ j (t r)) (γ j (t (r + 1))) β = γ j τ := by
  obtain ⟨A, hA⟩ := (G.sec j).aff r hr
  have hlt := (G.sec j).t_mono (show r < r + 1 by omega) (by omega)
  refine ⟨AffineMap.lineMap (t r) (t (r + 1)) β, ?_, ?_⟩
  · simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    constructor <;> nlinarith [hβ.1, hβ.2]
  · have hmem : AffineMap.lineMap (t r) (t (r + 1)) β ∈ Icc (t r) (t (r + 1)) := by
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
      constructor <;> nlinarith [hβ.1, hβ.2]
    rw [hA hmem, hA ⟨le_rfl, hlt.le⟩, hA ⟨hlt.le, le_rfl⟩, ContinuousAffineMap.apply_lineMap]

/-- **A sector and the first bridge triangle** (`P3`). -/
theorem P3 {i j r : ℕ} (hr : r ≤ D.R) {x : E} (hx : x ∈ D.Sec j r) (hx' : x ∈ D.Br0 i) :
    (D.W j = D.W i ∧ ((r = D.R ∧ x ∈ segment ℝ (D.m i) (D.H i D.R)) ∨
      (r + 1 = D.R ∧ x = D.H i D.R))) ∨
    (D.W j ≠ D.W i ∧ D.W j = D.W (i + 1) ∧ r = 0 ∧ x = D.m i) := by
  obtain ⟨τ, hτ, β, hβ, hxe, hl, hxK⟩ := G.secPt hr hx
  obtain ⟨hm, hq, hp, -⟩ := G.ρpts i
  obtain ⟨hp1, hp2, -⟩ := G.lamp i
  obtain ⟨hq1, -⟩ := G.lamq i
  obtain ⟨α, b, c, h0, h1, h2, hs, hxc⟩ := exists_coeffs3 hx'
  obtain ⟨e1, -⟩ := lam_comb (G.ρK i) hm hq hp h0 h1 h2 hs (G.ρW i).1
  obtain ⟨e2, -⟩ := lam_comb (G.ρK i) hm hq hp h0 h1 h2 hs (G.ρW i).2
  rw [← hxc, G.lam_m_i, G.lam_q] at e1
  rw [← hxc, G.lam_m_i'] at e2
  have hτI := (G.sec j).piece_sub hr hτ
  rcases G.sec_br_vertex hr hx (Or.inl hx') with hW | hW
  · left
    refine ⟨hW, ?_⟩
    rw [hW] at hl
    have hc : c = 0 := pos_zero h2 hp1 (by nlinarith [hβ.2])
    subst hc
    by_cases hrR : r = D.R
    · exact Or.inl ⟨hrR, ⟨α, b, h0, h1, by linarith, by rw [hxc]; simp⟩⟩
    right
    have hβ2 : β = 1 / 2 := by nlinarith [hβ.2]
    have hγ := G.γcongr _ _ hW
    rw [hW, hγ, hβ2] at hxe
    have hx2 : x = AffineMap.lineMap (D.W i) (AffineMap.lineMap (γ i (t D.R)) (γ i 1) α)
        (1 / 2 : ℝ) := by
      rw [hxc, G.m_eq_H, G.Hdef, zero_smul, add_zero, add_comm,
        half_comb _ _ _ (by linarith : b + α = 1)]
    obtain ⟨τ'', hτ'', he⟩ := G.piece_lineMap (j := i) (r := D.R) le_rfl ⟨h0, by linarith⟩
    rw [(G.sec i).t1] at he hτ''
    rw [he] at hx2
    rw [hxe] at hx2
    have hττ := (G.sec i).inj hτI ((G.sec i).piece_sub le_rfl
      (by rw [(G.sec i).t1]; exact hτ'')) (half_inj hx2)
    have hrlt : r < D.R := lt_of_le_of_ne hr hrR
    have hr1 : r + 1 = D.R := by
      by_contra hne
      have := (G.sec i).t_mono (show r + 1 < D.R by omega) (by omega)
      linarith [hτ.2, hτ''.1, hττ]
    refine ⟨hr1, ?_⟩
    have : τ = t D.R := le_antisymm (hr1 ▸ hτ.2) (hττ ▸ hτ''.1)
    rw [hxe, this, G.Hdef]
  · right
    have hWi : D.W j ≠ D.W i := fun h => G.W_succ_ne i (hW ▸ h)
    rw [hW] at hl
    have key : 0 ≤ b * (HalfStar.lam K (D.H i D.R) (D.W (i + 1)) - 1 / 2) +
        c * (HalfStar.lam K (D.p i) (D.W (i + 1)) - 1 / 2) := by nlinarith [hβ.2]
    have t1 : b * (HalfStar.lam K (D.H i D.R) (D.W (i + 1)) - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have t2 : c * (HalfStar.lam K (D.p i) (D.W (i + 1)) - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
    have hb0 : b = 0 := pos_zero h1 hq1 (by linarith)
    have hc0 : c = 0 := pos_zero h2 hp2 (by linarith)
    subst hb0 hc0
    have hα : α = 1 := by linarith
    subst hα
    have hxm : x = D.m i := by rw [hxc]; simp
    have hβ2 : β = 1 / 2 := by nlinarith [hβ.2]
    have hγ := G.γcongr _ _ hW
    rw [hW, hγ, hβ2, hxm, G.m_eq_H'] at hxe
    have hτ0 := (G.sec (i + 1)).inj ⟨le_rfl, zero_le_one⟩ hτI (half_inj hxe)
    exact ⟨hWi, hW, G.r_of_zero hr (hτ0 ▸ hτ), hxm⟩


theorem Wshiftk {a b : ℕ} (h : D.W a = D.W b) (k : ℕ) : D.W (a + k) = D.W (b + k) := by
  induction k with
  | zero => simpa
  | succ k ih => exact G.Wshift _ _ ih

theorem Wunshift {a b : ℕ} (h : D.W (a + 1) = D.W (b + 1)) : D.W a = D.W b := by
  have := G.Wshiftk h (D.N - 1)
  rwa [show a + 1 + (D.N - 1) = a + D.N by have := G.N3; omega,
    show b + 1 + (D.N - 1) = b + D.N by have := G.N3; omega, G.Wper, G.Wper] at this

/-- **A sector and the second bridge triangle** (`P4`). -/
theorem P4 {i j r : ℕ} (hr : r ≤ D.R) {x : E} (hx : x ∈ D.Sec j r) (hx' : x ∈ D.Br1 i) :
    (D.W j = D.W (i + 1) ∧ ((r = 0 ∧ x ∈ segment ℝ (D.m i) (D.H (i + 1) 1)) ∨
      (r = 1 ∧ x = D.H (i + 1) 1))) ∨
    (D.W j ≠ D.W (i + 1) ∧ D.W j = D.W i ∧ r = D.R ∧ x = D.m i) := by
  obtain ⟨τ, hτ, β, hβ, hxe, hl, hxK⟩ := G.secPt hr hx
  obtain ⟨hm, -, hp, hq'⟩ := G.ρpts i
  obtain ⟨hp1, hp2, -⟩ := G.lamp i
  obtain ⟨hq1, -⟩ := G.lamq' i
  obtain ⟨α, b, c, h0, h1, h2, hs, hxc⟩ := exists_coeffs3 hx'
  obtain ⟨e1, -⟩ := lam_comb (G.ρK i) hm hp hq' h0 h1 h2 hs (G.ρW i).1
  obtain ⟨e2, -⟩ := lam_comb (G.ρK i) hm hp hq' h0 h1 h2 hs (G.ρW i).2
  rw [← hxc, G.lam_m_i] at e1
  rw [← hxc, G.lam_m_i', G.lam_q'] at e2
  have hτI := (G.sec j).piece_sub hr hτ
  rcases G.sec_br_vertex hr hx (Or.inr hx') with hW | hW
  · right
    have hWi : D.W j ≠ D.W (i + 1) := fun h => G.W_succ_ne i (h ▸ hW)
    rw [hW] at hl
    have key : 0 ≤ b * (HalfStar.lam K (D.p i) (D.W i) - 1 / 2) +
        c * (HalfStar.lam K (D.H (i + 1) 1) (D.W i) - 1 / 2) := by nlinarith [hβ.2]
    have t1 : b * (HalfStar.lam K (D.p i) (D.W i) - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
    have t2 : c * (HalfStar.lam K (D.H (i + 1) 1) (D.W i) - 1 / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
    have hb0 : b = 0 := pos_zero h1 hp1 (by linarith)
    have hc0 : c = 0 := pos_zero h2 hq1 (by linarith)
    subst hb0 hc0
    have hα : α = 1 := by linarith
    subst hα
    have hxm : x = D.m i := by rw [hxc]; simp
    have hβ2 : β = 1 / 2 := by nlinarith [hβ.2]
    have hγ := G.γcongr _ _ hW
    rw [hW, hγ, hβ2, hxm, G.m_eq_H] at hxe
    have hτ1 := (G.sec i).inj ⟨zero_le_one, le_rfl⟩ hτI (half_inj hxe)
    exact ⟨hWi, hW, G.r_of_one hr (hτ1 ▸ hτ), hxm⟩
  · left
    refine ⟨hW, ?_⟩
    rw [hW] at hl
    have hb : b = 0 := pos_zero h1 hp2 (by nlinarith [hβ.2])
    subst hb
    by_cases hr0 : r = 0
    · exact Or.inl ⟨hr0, ⟨α, c, h0, h2, by linarith, by rw [hxc]; simp⟩⟩
    right
    have hβ2 : β = 1 / 2 := by nlinarith [hβ.2]
    have hγ := G.γcongr _ _ hW
    rw [hW, hγ, hβ2] at hxe
    have hx2 : x = AffineMap.lineMap (D.W (i + 1))
        (AffineMap.lineMap (γ (i + 1) (t 0)) (γ (i + 1) (t (0 + 1))) c) (1 / 2 : ℝ) := by
      rw [hxc, G.m_eq_H', G.Hdef, zero_smul, add_zero, (G.sec (i + 1)).t0, zero_add,
        half_comb _ _ _ (by linarith : α + c = 1)]
    obtain ⟨τ'', hτ'', he⟩ := G.piece_lineMap (j := i + 1) (r := 0) (by omega) ⟨h2, by linarith⟩
    rw [he, hxe] at hx2
    have hττ := (G.sec (i + 1)).inj hτI ((G.sec (i + 1)).piece_sub (by omega) hτ'') (half_inj hx2)
    have hr1 : r = 1 := by
      by_contra hne
      have := (G.sec (i + 1)).t_mono (show 0 + 1 < r by omega) (by omega)
      linarith [hτ.1, hτ''.2, hττ]
    refine ⟨hr1, ?_⟩
    subst hr1
    have : τ = t 1 := le_antisymm (by have := hτ''.2; simp only [zero_add] at this; linarith)
      hτ.1
    rw [hxe, this, G.Hdef]

/-- **The two bridge triangles of an edge** meet along `[m i, p i]` (`P5`). -/
theorem P5 {i : ℕ} {x : E} (hx : x ∈ D.Br0 i) (hx' : x ∈ D.Br1 i) :
    x ∈ segment ℝ (D.m i) (D.p i) := by
  obtain ⟨hm, hq, hp, hq'⟩ := G.ρpts i
  obtain ⟨hq1, -⟩ := G.lamq' i
  obtain ⟨a₁, b₁, c₁, h0, h1, h2, hs, hxc⟩ := exists_coeffs3 hx
  obtain ⟨a₂, b₂, c₂, h0', h1', h2', hs', hxc'⟩ := exists_coeffs3 hx'
  have hcb : c₁ = b₂ := by
    by_contra hne
    apply G.pgen i
    have hd : c₁ - b₂ ≠ 0 := sub_ne_zero.2 hne
    have hvec : (c₁ - b₂) • (D.p i - D.m i) =
        c₂ • (D.H (i + 1) 1 - D.m i) - b₁ • (D.H i D.R - D.m i) := by
      have heq := hxc.symm.trans hxc'
      have ha₁ : a₁ = 1 - b₁ - c₁ := by linarith
      have ha₂ : a₂ = 1 - b₂ - c₂ := by linarith
      subst ha₁ ha₂
      linear_combination (norm := module) heq
    have h := congrArg (fun v => (c₁ - b₂)⁻¹ • v) hvec
    simp only [smul_smul, inv_mul_cancel₀ hd, one_smul, smul_sub] at h
    have hpm : D.p i = (((c₁ - b₂)⁻¹ * c₂) • (D.H (i + 1) 1 -ᵥ D.m i) -
        ((c₁ - b₂)⁻¹ * b₁) • (D.H i D.R -ᵥ D.m i)) +ᵥ D.m i := by
      rw [vadd_eq_add, vsub_eq_sub, vsub_eq_sub, smul_sub, smul_sub, ← h]; abel
    rw [hpm]
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (subset_affineSpan ℝ _ (by simp))
    rw [direction_affineSpan]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
      (Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (by simp) (by simp)))
  subst hcb
  obtain ⟨e1, -⟩ := lam_comb (G.ρK i) hm hq hp h0 h1 h2 hs (G.ρW i).1
  obtain ⟨e2, -⟩ := lam_comb (G.ρK i) hm hp hq' h0' h1' h2' hs' (G.ρW i).1
  rw [← hxc, G.lam_m_i, G.lam_q] at e1
  rw [← hxc', G.lam_m_i] at e2
  have hc0 : c₂ = 0 := pos_zero h2' hq1 (by nlinarith)
  subst hc0
  exact ⟨a₂, c₁, h0', h1', by linarith, by rw [hxc']; simp⟩

/-- **Bridges of different edges are disjoint** (`P6`). -/
theorem P6 {i i' : ℕ} (hii : D.W i ≠ D.W i') {x : E} (hx : x ∈ D.Br0 i ∨ x ∈ D.Br1 i)
    (hx' : x ∈ D.Br0 i' ∨ x ∈ D.Br1 i') : False := by
  obtain ⟨hxK, a1, a2, a3⟩ := G.br_bounds hx
  obtain ⟨-, b1, b2, b3⟩ := G.br_bounds hx'
  by_cases h1 : D.W (i + 1) = D.W i'
  · have h12 : D.W (i' + 1) = D.W (i + 2) := (G.Wshift _ _ h1).symm
    have := sum_lam_le hxK {D.W i, D.W (i + 1), D.W (i + 2)}
    rw [sum3 (G.W_succ_ne i).symm (G.W_two_ne i).symm (G.W_succ_ne (i + 1)).symm, ← h12, h1] at this
    linarith
  by_cases h2 : D.W i = D.W (i' + 1)
  · have h12 : D.W (i + 1) = D.W (i' + 2) := G.Wshift _ _ h2
    have := sum_lam_le hxK {D.W i', D.W (i' + 1), D.W (i' + 2)}
    rw [sum3 (G.W_succ_ne i').symm (G.W_two_ne i').symm (G.W_succ_ne (i' + 1)).symm, ← h12, ← h2]
      at this
    linarith
  have h3 : D.W (i + 1) ≠ D.W (i' + 1) := fun h => hii (G.Wunshift h)
  have := sum_lam_le hxK {D.W i, D.W (i + 1), D.W i', D.W (i' + 1)}
  rw [sum4 (G.W_succ_ne i).symm hii h2 h1 h3 (G.W_succ_ne i').symm] at this
  linarith


/-! ### Assembly of the facts -/

theorem ends : D.Ends where
  last i := by rw [G.Hdef, (G.sec i).t1, G.γ1]; rfl
  first i := by rw [G.Hdef, (G.sec (i + 1)).t0, ← G.m_eq_H']

/-- The faces carrying the sector triangles. -/
theorem sec_face (i : ℕ) {r : ℕ} (hr : r ≤ D.R) : ∃ σ ∈ K.faces, D.W i ∈ σ ∧
    ∀ τ ∈ Icc (t r) (t (r + 1)), ∀ β ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (D.W i) (γ i τ) β ∈ convexHull ℝ (σ : Set E) := by
  obtain ⟨σ, ⟨-, -, hσw⟩, hσγ⟩ := (G.sec i).face r hr
  rw [Finset.union_singleton] at hσw
  refine ⟨insert (D.W i) σ, hσw, Finset.mem_insert_self _ _, fun τ hτ β hβ => ?_⟩
  rw [AffineMap.lineMap_apply_module]
  exact convex_convexHull ℝ _ (subset_convexHull ℝ _ (by simp))
    (convexHull_mono (by simp [Set.subset_insert]) (hσγ ⟨τ, hτ, rfl⟩)) (by linarith [hβ.2]) hβ.1
    (by ring)

theorem ind_sec (i : ℕ) {r : ℕ} (hr : r ≤ D.R) : Blocks.Ind3 (D.W i) (D.H i r) (D.H i (r + 1)) := by
  obtain ⟨σ, hσ, hwσ, hσx⟩ := G.sec_face i hr
  have hlt := (G.sec i).t_mono (show r < r + 1 by omega) (by omega)
  set φ := TopComb.RegNbhd.simplexCoord (K.indep hσ) ⟨D.W i, hwσ⟩
  have hv : ∀ τ ∈ Icc (t r) (t (r + 1)), φ (AffineMap.lineMap (D.W i) (γ i τ) (1 / 2 : ℝ)) = 1 / 2 :=
    fun τ hτ => by
      rw [HalfStar.simplexCoord_eq_lam hσ (hσx τ hτ _ half_mem),
        (G.sec i).lam_eq ((G.sec i).piece_sub hr hτ) half_mem]
      norm_num
  rw [G.Hdef, G.Hdef]
  refine Blocks.ind3_of_affine φ (by rw [hv _ ⟨le_rfl, hlt.le⟩, hv _ ⟨hlt.le, le_rfl⟩]) ?_ ?_
  · rw [hv _ ⟨le_rfl, hlt.le⟩, TopComb.RegNbhd.simplexCoord_self]; norm_num
  · intro h
    have := (G.sec i).inj ((G.sec i).t_mem (by omega)) ((G.sec i).t_mem (by omega)) (half_inj h)
    exact hlt.ne this

theorem m_ne_q (i : ℕ) : D.m i ≠ D.H i D.R := by
  rw [G.m_eq_H, G.Hdef]
  intro h
  have := (G.sec i).inj ⟨zero_le_one, le_rfl⟩ ((G.sec i).t_mem (by omega)) (half_inj h)
  have h2 := (G.sec i).t_mono (show D.R < D.R + 1 by omega) le_rfl
  rw [(G.sec i).t1] at h2
  linarith

theorem m_ne_q' (i : ℕ) : D.m i ≠ D.H (i + 1) 1 := by
  rw [G.m_eq_H', G.Hdef]
  intro h
  have := (G.sec (i + 1)).inj ⟨le_rfl, zero_le_one⟩ ((G.sec (i + 1)).t_mem (by have := G.N3; omega))
    (half_inj h)
  have h2 := (G.sec (i + 1)).t_mono (show 0 < 1 by omega) (by have := G.N3; omega)
  rw [(G.sec (i + 1)).t0] at h2
  linarith

theorem ind_br0 (i : ℕ) : Blocks.Ind3 (D.m i) (D.H i D.R) (D.p i) := by
  obtain ⟨hm, hq, hp, -⟩ := G.ρpts i
  set φ := TopComb.RegNbhd.simplexCoord (K.indep (G.ρK i)) ⟨D.W i, (G.ρW i).1⟩
  have e : ∀ x ∈ convexHull ℝ (ρ i : Set E), φ x = HalfStar.lam K x (D.W i) := fun x hx =>
    HalfStar.simplexCoord_eq_lam (G.ρK i) hx _
  refine (Blocks.ind3_of_affine φ (b := D.m i) (c := D.H i D.R) ?_ ?_ (G.m_ne_q i)).rot
  · rw [e _ hm, e _ hq, G.lam_m_i, G.lam_q]
  · rw [e _ hp, e _ hm, G.lam_m_i]; exact (G.lamp i).1.ne

theorem ind_br1 (i : ℕ) : Blocks.Ind3 (D.m i) (D.p i) (D.H (i + 1) 1) := by
  obtain ⟨hm, -, hp, hq'⟩ := G.ρpts i
  set φ := TopComb.RegNbhd.simplexCoord (K.indep (G.ρK i)) ⟨D.W (i + 1), (G.ρW i).2⟩
  have e : ∀ x ∈ convexHull ℝ (ρ i : Set E), φ x = HalfStar.lam K x (D.W (i + 1)) := fun x hx =>
    HalfStar.simplexCoord_eq_lam (G.ρK i) hx _
  refine (Blocks.ind3_of_affine φ (b := D.H (i + 1) 1) (c := D.m i) ?_ ?_ (G.m_ne_q' i).symm).rot.rot
  · rw [e _ hm, e _ hq', G.lam_m_i', G.lam_q']
  · rw [e _ hp, e _ hq', G.lam_q']; exact (G.lamp i).2.1.ne

open Classical in
/-- **The six intersection facts.** -/
theorem facts : D.Facts where
  P1 j r r' hrr hr' := by
    rintro x ⟨hx, hx'⟩
    unfold Blocks.Sec at hx hx'
    rw [G.Hdef, G.Hdef] at hx hx'
    rcases (G.sec j).inter hrr hr' hx hx' with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Blocks.mem_ite_empty.2 ⟨h1, by rw [G.Hdef]; exact h2⟩)
  P2 j j' r r' hr hr' hW := by
    rintro x ⟨hx, hx'⟩
    rcases G.P2 hr hr' hW hx hx' with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact Or.inl (by rw [ite_eq_left ⟨a, b, c⟩]; exact d)
    · exact Or.inr (by rw [ite_eq_left ⟨a, b, c⟩]; exact d)
  P3 i j r hr := by
    rintro x ⟨hx, hx'⟩
    rcases G.P3 hr hx hx' with ⟨hW, (⟨hr', h⟩ | ⟨hr', h⟩)⟩ | ⟨hW', hW, hr', h⟩
    · rw [ite_eq_left hW, ite_eq_left hr']; exact h
    · have : r ≠ D.R := by omega
      rw [ite_eq_left hW, ite_eq_right this, ite_eq_left hr']; exact h
    · rw [ite_eq_right hW', ite_eq_left ⟨hW, hr'⟩]; exact h
  P4 i j r hr := by
    rintro x ⟨hx, hx'⟩
    rcases G.P4 hr hx hx' with ⟨hW, (⟨hr', h⟩ | ⟨hr', h⟩)⟩ | ⟨hW', hW, hr', h⟩
    · rw [ite_eq_left hW, ite_eq_left hr']; exact h
    · rw [ite_eq_left hW, ite_eq_right (by omega), ite_eq_left hr']; exact h
    · rw [ite_eq_right hW', ite_eq_left ⟨hW, hr'⟩]; exact h
  P5 i := fun x ⟨hx, hx'⟩ => G.P5 hx hx'
  P6 i i' hii := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hx hx' => G.P6 hii hx hx'

end Geo

end PushOne

end TopComb.MW
