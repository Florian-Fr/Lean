module

public import TopComb.MW.GenPos.ZigZag
public import TopComb.Homotopy.Cube
public import TopComb.PLMfd.SphereArc

@[expose] public section

/-!
# The perimeter parametrization of `∂I²` (for `PushOffStmt 1`)

`TopComb.MW.Perimeter.P : ℝ → ℝ²` runs once around the boundary `CubeBd 2` of the sup-norm square
`[-1, 1]²` as the parameter runs over `[0, 8]`, starting and ending at the corner `(1, -1)`.
`TopComb.MW.Perimeter.θ` is its inverse on `CubeBd 2`, with values in `[0, 8)`.

**Transport** (`TopComb.MW.Perimeter.isPiecewiseAffineOn_comp_θ`): a map `F` piecewise affine on
`[0, 8] × [0, 1]` with `F (0, t) = F (8, t)` gives the map `(x, t) ↦ F (θ x, t)`, piecewise affine
on `CubeBd 2 × [0, 1]`: on each side of the square `θ` is affine, up to the seam corner, where the
periodicity of `F` repairs it.
-/

noncomputable section

open Set Metric

namespace TopComb.MW

namespace Perimeter

/-! ### Piecewise affine maps glued over a polyhedral cover -/

theorem isPiecewiseAffineOn_of_cover {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {V : Set E} {ι : Type*} [Finite ι]
    {P : ι → Set E} (hP : ∀ k, TauCeti.IsConvexPolyhedron (P k)) (hcov : V ⊆ ⋃ k, P k)
    (h : ∀ k, TauCeti.IsPiecewiseAffineOn f (V ∩ P k)) : TauCeti.IsPiecewiseAffineOn f V := by
  choose n C A hC hcovC heq using fun k => TauCeti.isPiecewiseAffineOn_iff.1 (h k)
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := Σ k, Fin (n k))
    (C := fun q => C q.1 q.2 ∩ P q.1) (A := fun q => A q.1 q.2)
    (fun q => (hC q.1 q.2).inter (hP q.1)) (fun x hx => ?_) (fun q x hx => ?_)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcovC k ⟨hx, hk⟩)
    exact mem_iUnion.2 ⟨⟨k, j⟩, hj, hk⟩
  · exact heq q.1 q.2 ⟨⟨hx.1, hx.2.2⟩, hx.2.1⟩

/-! ### The square -/

theorem mem_cubeBd_two {x : Fin 2 → ℝ} :
    x ∈ CubeBd 2 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ (|x 0| = 1 ∨ |x 1| = 1) := by
  rw [CubeBd, mem_sphere_zero_iff_norm]
  have hle : ‖x‖ ≤ 1 ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]
    simp [Real.norm_eq_abs]
  have hlt : ‖x‖ < 1 ↔ |x 0| < 1 ∧ |x 1| < 1 := by
    rw [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_two]
    simp [Real.norm_eq_abs]
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := hle.1 h.le
    refine ⟨h0, h1, ?_⟩
    by_contra hne
    push Not at hne
    have := hlt.2 ⟨lt_of_le_of_ne h0 hne.1, lt_of_le_of_ne h1 hne.2⟩
    linarith
  · rintro ⟨h0, h1, h2⟩
    refine le_antisymm (hle.2 ⟨h0, h1⟩) ?_
    rcases h2 with h2 | h2
    · have := norm_le_pi_norm x 0
      rw [Real.norm_eq_abs, h2] at this
      exact this
    · have := norm_le_pi_norm x 1
      rw [Real.norm_eq_abs, h2] at this
      exact this

/-- The perimeter parametrization. -/
def P (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 2 then ![1, t - 1] else if t ≤ 4 then ![3 - t, 1] else if t ≤ 6 then ![-1, 5 - t]
    else ![t - 7, -1]

/-- Its inverse on the square boundary. -/
def θ (x : Fin 2 → ℝ) : ℝ :=
  if x 0 = 1 ∧ x 1 < 1 then x 1 + 1 else if x 1 = 1 ∧ -1 < x 0 then 3 - x 0
    else if x 0 = -1 ∧ -1 < x 1 then 5 - x 1 else x 0 + 7

theorem P_zero : P 0 = ![1, -1] := by
  ext i; fin_cases i <;> simp [P]

theorem P_eight : P 8 = ![1, -1] := by
  ext i; fin_cases i <;> simp [P] <;> norm_num

theorem P_eq0 {t : ℝ} (h : t ≤ 2) : P t = ![1, t - 1] := by simp [P, h]

theorem P_eq1 {t : ℝ} (h1 : 2 ≤ t) (h2 : t ≤ 4) : P t = ![3 - t, 1] := by
  rcases h1.eq_or_lt with rfl | h1
  · ext i; fin_cases i <;> simp [P] <;> norm_num
  · simp [P, not_le.2 h1, h2]

theorem P_eq2 {t : ℝ} (h1 : 4 ≤ t) (h2 : t ≤ 6) : P t = ![-1, 5 - t] := by
  rcases h1.eq_or_lt with rfl | h1
  · ext i; fin_cases i <;> simp [P] <;> norm_num
  · simp [P, not_le.2 h1, h2, not_le.2 (show 2 < t by linarith)]

theorem P_eq3 {t : ℝ} (h1 : 6 ≤ t) : P t = ![t - 7, -1] := by
  rcases h1.eq_or_lt with rfl | h1
  · ext i; fin_cases i <;> simp [P] <;> norm_num
  · simp [P, not_le.2 h1, not_le.2 (show 2 < t by linarith), not_le.2 (show 4 < t by linarith)]

theorem θ_side0 {x : Fin 2 → ℝ} (h0 : x 0 = 1) (h1 : x 1 < 1) : θ x = x 1 + 1 := by
  unfold θ; rw [ite_eq_left ⟨h0, h1⟩]

theorem θ_side1 {x : Fin 2 → ℝ} (h1 : x 1 = 1) (h0 : -1 < x 0) : θ x = 3 - x 0 := by
  unfold θ
  rw [ite_eq_right (fun c => by linarith [c.2]), ite_eq_left ⟨h1, h0⟩]

theorem θ_side2 {x : Fin 2 → ℝ} (h0 : x 0 = -1) (h1 : -1 < x 1) : θ x = 5 - x 1 := by
  unfold θ
  rw [ite_eq_right (fun c => by linarith [c.1]), ite_eq_right (fun c => by linarith [c.2]),
    ite_eq_left ⟨h0, h1⟩]

theorem θ_side3 {x : Fin 2 → ℝ} (h1 : x 1 = -1) (h0 : x 0 < 1) : θ x = x 0 + 7 := by
  unfold θ
  rw [ite_eq_right (fun c => by linarith [c.1]), ite_eq_right (fun c => by linarith [c.1]),
    ite_eq_right (fun c => by linarith [c.2])]

/-- The four sides of the square, matching the branches of `θ`. -/
theorem sides {x : Fin 2 → ℝ} (hx : x ∈ CubeBd 2) :
    (x 0 = 1 ∧ -1 ≤ x 1 ∧ x 1 < 1) ∨ (x 1 = 1 ∧ -1 < x 0 ∧ x 0 ≤ 1) ∨
      (x 0 = -1 ∧ -1 < x 1 ∧ x 1 ≤ 1) ∨ (x 1 = -1 ∧ -1 ≤ x 0 ∧ x 0 < 1) := by
  obtain ⟨h0, h1, h2⟩ := mem_cubeBd_two.1 hx
  rw [abs_le] at h0 h1
  rcases h2 with h2 | h2 <;> rcases abs_eq (zero_le_one' ℝ) |>.1 h2 with h2 | h2
  · rcases lt_or_eq_of_le h1.2 with h | h
    · exact Or.inl ⟨h2, h1.1, h⟩
    · exact Or.inr (Or.inl ⟨h, by linarith, h0.2⟩)
  · rcases lt_or_eq_of_le h1.1 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h, h1.2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h0.1, by linarith⟩))
  · rcases lt_or_eq_of_le h0.1 with h | h
    · exact Or.inr (Or.inl ⟨h2, h, h0.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, by linarith, h1.2⟩))
  · rcases lt_or_eq_of_le h0.2 with h | h
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h0.1, h⟩))
    · exact Or.inl ⟨h, by linarith, by linarith⟩

theorem eq_vec {x : Fin 2 → ℝ} : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl

theorem θ_mem {x : Fin 2 → ℝ} (hx : x ∈ CubeBd 2) : θ x ∈ Ico (0 : ℝ) 8 := by
  rcases sides hx with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [θ_side0 a c]; constructor <;> linarith
  · rw [θ_side1 a b]; constructor <;> linarith
  · rw [θ_side2 a b]; constructor <;> linarith
  · rw [θ_side3 a c]; constructor <;> linarith

theorem P_θ {x : Fin 2 → ℝ} (hx : x ∈ CubeBd 2) : P (θ x) = x := by
  conv_rhs => rw [eq_vec (x := x)]
  rcases sides hx with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [θ_side0 a c, P_eq0 (by linarith), a]; congr 1; simp
  · rw [θ_side1 a b, P_eq1 (by linarith) (by linarith), a]; simp
  · rw [θ_side2 a b, P_eq2 (by linarith) (by linarith), a]; simp
  · rw [θ_side3 a c, P_eq3 (by linarith), a]; simp

theorem P_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 8) : P t ∈ CubeBd 2 := by
  obtain ⟨h0, h8⟩ := ht
  rw [mem_cubeBd_two]
  by_cases h2 : t ≤ 2
  · rw [P_eq0 h2]
    exact ⟨by simp, by simp [abs_le]; constructor <;> linarith, Or.inl (by simp)⟩
  by_cases h4 : t ≤ 4
  · rw [P_eq1 (by linarith) h4]
    exact ⟨by simp [abs_le]; constructor <;> linarith, by simp, Or.inr (by simp)⟩
  by_cases h6 : t ≤ 6
  · rw [P_eq2 (by linarith) h6]
    exact ⟨by simp, by simp [abs_le]; constructor <;> linarith, Or.inl (by simp)⟩
  · rw [P_eq3 (by linarith)]
    exact ⟨by simp [abs_le]; constructor <;> linarith, by simp, Or.inr (by simp)⟩

theorem θ_P {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 8) : θ (P t) = t := by
  obtain ⟨h0, h8⟩ := ht
  by_cases h2 : t < 2
  · rw [P_eq0 h2.le, θ_side0 (by simp) (by simp; linarith)]; simp
  by_cases h4 : t < 4
  · rw [P_eq1 (by linarith) h4.le, θ_side1 (by simp) (by simp; linarith)]; simp
  by_cases h6 : t < 6
  · rw [P_eq2 (by linarith) h6.le, θ_side2 (by simp) (by simp; linarith)]; simp
  · rw [P_eq3 (by linarith), θ_side3 (by simp) (by simp; linarith)]; simp

theorem lineCAM_vec (a b c d t : ℝ) :
    SpherePath.lineCAM ![a, b] ![c, d] t = ![a + t * (c - a), b + t * (d - b)] := by
  simp only [SpherePath.lineCAM_apply, AffineMap.lineMap_apply_module]
  ext i; fin_cases i <;> simp <;> ring

/-- **The perimeter parametrization is piecewise affine** on `[0, 8]`. -/
theorem isPiecewiseAffineOn_P : TauCeti.IsPiecewiseAffineOn P (Icc 0 8) := by
  let g : ℝ → ℝ →ᴬ[ℝ] ℝ := fun c => SpherePath.lineCAM (-c) (1 - c)
  have hg : ∀ c t, g c t = t - c := fun c t => by
    simp only [g, SpherePath.lineCAM_apply, AffineMap.lineMap_apply_module, smul_eq_mul]; ring
  have hneg : ∀ c t, (-g c) t = c - t := fun c t => by
    rw [ContinuousAffineMap.neg_apply, hg]; ring
  let C : Fin 4 → Set ℝ := ![{t | g 2 t ≤ 0}, {t | (-g 2) t ≤ 0} ∩ {t | g 4 t ≤ 0},
    {t | (-g 4) t ≤ 0} ∩ {t | g 6 t ≤ 0}, {t | (-g 6) t ≤ 0}]
  let A : Fin 4 → ℝ →ᴬ[ℝ] (Fin 2 → ℝ) := ![SpherePath.lineCAM ![1, -1] ![1, 0],
    SpherePath.lineCAM ![3, 1] ![2, 1], SpherePath.lineCAM ![-1, 5] ![-1, 4],
    SpherePath.lineCAM ![-7, -1] ![-6, -1]]
  refine TauCeti.isPiecewiseAffineOn_of_finite (C := C) (A := A) (fun k => ?_) (fun t _ => ?_)
    (fun k t ht => ?_)
  · fin_cases k
    · exact TauCeti.isConvexPolyhedron_setOf_le _
    · exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
    · exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
    · exact TauCeti.isConvexPolyhedron_setOf_le _
  · simp only [mem_iUnion]
    by_cases h1 : t ≤ 2
    · exact ⟨0, by simp [C, hg, h1]⟩
    by_cases h2 : t ≤ 4
    · exact ⟨1, by simp [C, hg, hneg]; constructor <;> linarith⟩
    by_cases h3 : t ≤ 6
    · exact ⟨2, by simp [C, hg, hneg]; constructor <;> linarith⟩
    · exact ⟨3, by simp [C, hneg]; linarith⟩
  · obtain ⟨-, hk⟩ := ht
    fin_cases k <;> simp [C, hg, hneg] at hk <;> simp only [A] <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, lineCAM_vec]
    · rw [P_eq0 (by linarith)]; congr 1 <;> ring_nf
    · rw [P_eq1 (by linarith) (by linarith)]; congr 1 <;> ring_nf
    · rw [P_eq2 (by linarith) (by linarith)]; congr 1 <;> ring_nf
    · rw [P_eq3 (by linarith)]; congr 1 <;> ring_nf


/-- The affine map `(x, t) ↦ (α + β x i, t)`. -/
def sideMap (i : Fin 2) (α β : ℝ) : ((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ × ℝ :=
  (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).smulRight
      ((β, 0) : ℝ × ℝ) + (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) ℝ).smulRight ((0, 1) : ℝ × ℝ)
    ).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ ((α, 0) : ℝ × ℝ)

theorem sideMap_apply (i : Fin 2) (α β : ℝ) (p : (Fin 2 → ℝ) × ℝ) :
    sideMap i α β p = (α + β * p.1 i, p.2) := by
  simp [sideMap]; ring

/-- The coordinate functional `(x, t) ↦ x i + c`. -/
def coordFn (i : Fin 2) (c : ℝ) : ((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ :=
  ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) ℝ)).toContinuousAffineMap
    + ContinuousAffineMap.const ℝ _ c

theorem coordFn_apply (i : Fin 2) (c : ℝ) (p : (Fin 2 → ℝ) × ℝ) : coordFn i c p = p.1 i + c := by
  simp [coordFn]

/-- The slab `{x i = v}` as a convex polyhedron. -/
theorem isConvexPolyhedron_side (i : Fin 2) (v : ℝ) :
    TauCeti.IsConvexPolyhedron {p : (Fin 2 → ℝ) × ℝ | p.1 i = v} := by
  convert (TauCeti.isConvexPolyhedron_setOf_le (coordFn i (-v))).inter
    (TauCeti.isConvexPolyhedron_setOf_le (-coordFn i (-v))) using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, coordFn_apply]
  constructor
  · intro h; constructor <;> linarith
  · rintro ⟨h1, h2⟩; linarith

/-- **Transport to the square.** A map piecewise affine on `[0, 8] × [0, 1]`, periodic in the
first variable, gives a piecewise affine map on `CubeBd 2 × [0, 1]` through `θ`. -/
theorem isPiecewiseAffineOn_comp_θ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : TauCeti.IsPiecewiseAffineOn F (Icc 0 8 ×ˢ Icc 0 1))
    (hper : ∀ t ∈ Icc (0 : ℝ) 1, F (0, t) = F (8, t)) :
    TauCeti.IsPiecewiseAffineOn (fun p : (Fin 2 → ℝ) × ℝ => F (θ p.1, p.2))
      (CubeBd 2 ×ˢ Icc 0 1) := by
  set V := CubeBd 2 ×ˢ Icc (0 : ℝ) 1
  let Sd : Fin 4 → Set ((Fin 2 → ℝ) × ℝ) := ![{p | p.1 0 = 1}, {p | p.1 1 = 1},
    {p | p.1 0 = -1}, {p | p.1 1 = -1}]
  let G : Fin 4 → ((Fin 2 → ℝ) × ℝ) →ᴬ[ℝ] ℝ × ℝ :=
    ![sideMap 1 1 1, sideMap 0 3 (-1), sideMap 1 5 (-1), sideMap 0 7 1]
  have hbd : ∀ p ∈ V, -1 ≤ p.1 0 ∧ p.1 0 ≤ 1 ∧ -1 ≤ p.1 1 ∧ p.1 1 ≤ 1 := fun p hp => by
    obtain ⟨h0, h1, -⟩ := mem_cubeBd_two.1 hp.1
    rw [abs_le] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  -- on each side, `F ∘ θ` is `F ∘ G k`
  have heq : ∀ k, ∀ p ∈ V ∩ Sd k, F (θ p.1, p.2) = F (G k p) := by
    intro k p ⟨hpV, hpS⟩
    obtain ⟨a, b, c, d⟩ := hbd p hpV
    fin_cases k <;> simp only [Sd, G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      mem_ofPred_eq] at hpS ⊢ <;> rw [sideMap_apply]
    · rcases lt_or_eq_of_le d with h | h
      · rw [θ_side0 hpS h]; congr 1; simp; ring
      · rw [θ_side1 h (by linarith)]; congr 1; simp; rw [hpS, h]; norm_num
    · rcases lt_or_eq_of_le a with h | h
      · rw [θ_side1 hpS h]; congr 1; simp; ring
      · rw [θ_side2 h.symm (by linarith)]; congr 1; simp; rw [hpS, ← h]; norm_num
    · rcases lt_or_eq_of_le c with h | h
      · rw [θ_side2 hpS h]; congr 1; simp; ring
      · rw [θ_side3 h.symm (by linarith)]; congr 1; simp; rw [hpS, ← h]; norm_num
    · rcases lt_or_eq_of_le b with h | h
      · rw [θ_side3 hpS h]; congr 1; simp; ring
      · rw [θ_side0 h (by linarith), hpS, h, show (-1 : ℝ) + 1 = 0 by norm_num, hper p.2 hpV.2]
        congr 1; norm_num
  refine isPiecewiseAffineOn_of_cover (P := Sd) (fun k => ?_) (fun p hp => ?_) (fun k => ?_)
  · fin_cases k <;> exact isConvexPolyhedron_side _ _
  · rcases sides hp.1 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact mem_iUnion.2 ⟨1, h⟩
    · exact mem_iUnion.2 ⟨2, h⟩
    · exact mem_iUnion.2 ⟨3, h⟩
  · refine (hF.comp (TauCeti.isPiecewiseAffineOn_continuousAffineMap (G k) _) ?_).congr
      (fun p hp => heq k p hp)
    intro p ⟨hpV, hpS⟩
    obtain ⟨a, b, c, d⟩ := hbd p hpV
    fin_cases k <;> simp only [Sd, G, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
      mem_ofPred_eq] at hpS ⊢ <;> rw [sideMap_apply] <;>
      exact ⟨⟨by linarith, by linarith⟩, hpV.2⟩

end Perimeter

end TopComb.MW
