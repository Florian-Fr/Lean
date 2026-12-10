module

public import AdmissiblePrescribable.PLTop.GenericCone

@[expose] public section

/-!
# The cone over a closed curve is a disk (Thm 6.1)

C3(b) (`RegNbhdConeInput`) needs the disk `D` of step `i` as a cone disk (`IsConeDisk`); the
proof also uses that it is an embedded PL 2-ball. `D` is the cone
from a generic apex `a` over a closed polygonal curve `ℓ`.

* `eventually_generic_isPLBallIn_coneOver`: for `d ≥ 4` and a generic apex, the cone is an
  embedded PL 2-ball. The apex avoids the affine spans of pairs of edges of the curve (dimension
  `≤ 3`), so the segments from `a` to distinct points of the curve meet only in `a`. The square
  `I²` is the cone from its center over its boundary; parametrize the boundary by the curve and
  extend conewise: the map is affine on the triangles spanned by the center and the pieces of the
  boundary on which the curve is affine.

The auxiliary statements live in the namespace `ConeDisk`:

* Polar coordinates on the square: `sqP s t` is the point at radius `t` from the center `sqc`
  towards the point `sqβ s` of the boundary loop. On the cone over side `k` of the square, the
  radius `sqT k` and the product `sqS k` of radius and boundary parameter are affine.
* `lineMap_eq_iff_polarRel`: on the cone over a closed loop, if the radius of a point is
  determined by the point, polar coordinates are unique up to the obvious identifications. This
  applies to the square (the radius is twice the sup-distance to the center) and to the cone over
  the curve from an apex on no line through two points of the curve.
* `exists_breakpoints`: finitely many breakpoints, between consecutive ones the curve is affine.
-/

noncomputable section

open Set Filter Topology Module

namespace AdmissiblePrescribable

variable {d : ℕ}

namespace ConeDisk

/-! ### The square as the cone from its center over its boundary -/

/-- An affine function on the plane, `x ↦ α x₀ + β x₁ + γ`. -/
def aff2 (α β γ : ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  (α • ContinuousLinearMap.proj 0 + β • ContinuousLinearMap.proj 1 :
    (Fin 2 → ℝ) →L[ℝ] ℝ).toContinuousAffineMap + ContinuousAffineMap.const ℝ _ γ

@[simp] theorem aff2_apply (α β γ : ℝ) (x : Fin 2 → ℝ) :
    aff2 α β γ x = α * x 0 + β * x 1 + γ := by
  simp [aff2]

/-- Lower ends of the quarters of `[0,1]`. -/
def qlo : Fin 4 → ℝ := ![0, 1/4, 1/2, 3/4]

/-- Upper ends of the quarters of `[0,1]`. -/
def qhi : Fin 4 → ℝ := ![1/4, 1/2, 3/4, 1]

/-- The boundary loop of the unit square, run through once on `[0,1]`. -/
def sqβ (s : ℝ) : Fin 2 → ℝ :=
  if s ≤ 1/4 then ![4 * s, 0] else if s ≤ 1/2 then ![1, 4 * s - 1]
  else if s ≤ 3/4 then ![3 - 4 * s, 1] else ![0, 4 - 4 * s]

/-- The sides of the square, as affine lines. -/
def sideβ : Fin 4 → ℝ → Fin 2 → ℝ
  | 0, s => ![4 * s, 0]
  | 1, s => ![1, 4 * s - 1]
  | 2, s => ![3 - 4 * s, 1]
  | 3, s => ![0, 4 - 4 * s]

/-- The center of the square. -/
def sqc : Fin 2 → ℝ := ![1/2, 1/2]

/-- Polar coordinates on the square: `t` is the radius, `s` the boundary parameter. -/
def sqP (s t : ℝ) : Fin 2 → ℝ := AffineMap.lineMap sqc (sqβ s) t

/-- The radius on the cone over side `k`. -/
def sqT : Fin 4 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ![aff2 0 (-2) 1, aff2 2 0 (-1), aff2 0 2 (-1), aff2 (-2) 0 1]

/-- Radius times boundary parameter on the cone over side `k`. -/
def sqS : Fin 4 → (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ![aff2 (1/4) (-1/4) 0, aff2 (3/4) (1/4) (-1/2), aff2 (-1/4) (5/4) (-1/2),
    aff2 (-7/4) (-1/4) 1]

theorem sqβ_eq {k : Fin 4} {s : ℝ} (hs : s ∈ Icc (qlo k) (qhi k)) : sqβ s = sideβ k s := by
  obtain ⟨h1, h2⟩ := hs
  fin_cases k <;> simp only [qlo, qhi, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] at h1 h2 <;> unfold sqβ <;> split_ifs <;> (try rfl) <;>
    ext i <;> fin_cases i <;> simp [sideβ] <;> linarith

theorem sqP_eq {k : Fin 4} {s : ℝ} (hs : s ∈ Icc (qlo k) (qhi k)) (t : ℝ) :
    sqP s t = AffineMap.lineMap sqc (sideβ k s) t := by
  rw [sqP, sqβ_eq hs]

theorem sqT_sqP {k : Fin 4} {s : ℝ} (hs : s ∈ Icc (qlo k) (qhi k)) (t : ℝ) :
    sqT k (sqP s t) = t := by
  rw [sqP_eq hs]
  fin_cases k <;> simp [sqT, sideβ, sqc, AffineMap.lineMap_apply_module'] <;> ring

theorem sqS_sqP {k : Fin 4} {s : ℝ} (hs : s ∈ Icc (qlo k) (qhi k)) (t : ℝ) :
    sqS k (sqP s t) = t * s := by
  rw [sqP_eq hs]
  fin_cases k <;> simp [sqS, sideβ, sqc, AffineMap.lineMap_apply_module'] <;> ring

/-- `sqT k` and `sqS k` are affine coordinates on the cone over side `k`. -/
theorem eq_sqP {k : Fin 4} {s t : ℝ} (hs : s ∈ Icc (qlo k) (qhi k)) {x : Fin 2 → ℝ}
    (hT : sqT k x = t) (hS : sqS k x = t * s) : x = sqP s t := by
  rw [sqP_eq hs]
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [sqT, sqS, sideβ, sqc, AffineMap.lineMap_apply_module'] at hT hS ⊢ <;> linarith

theorem sqT_le_one (k : Fin 4) {x : Fin 2 → ℝ} (hx : x ∈ unitCube 2) : sqT k x ≤ 1 := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h0' := hx.2 0
  have h1' := hx.2 1
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1 h0' h1'
  fin_cases k <;> simp [sqT] <;> linarith

/-- The cones over the four sides cover the plane. -/
theorem exists_quarter (x : Fin 2 → ℝ) :
    ∃ k : Fin 4, qlo k * sqT k x ≤ sqS k x ∧ sqS k x ≤ qhi k * sqT k x := by
  rcases le_total (x 1) (x 0) with h | h <;> rcases le_total (x 0 + x 1) 1 with h' | h'
  · exact ⟨0, by simp [qlo, qhi, sqT, sqS]; constructor <;> linarith⟩
  · exact ⟨1, by simp [qlo, qhi, sqT, sqS]; constructor <;> linarith⟩
  · exact ⟨3, by simp [qlo, qhi, sqT, sqS]; constructor <;> linarith⟩
  · exact ⟨2, by simp [qlo, qhi, sqT, sqS]; constructor <;> linarith⟩

/-- The cone from the center over the part `[p, q]` of side `k`. -/
def cell (k : Fin 4) (p q : ℝ) : Set (Fin 2 → ℝ) :=
  {x | p * sqT k x ≤ sqS k x ∧ sqS k x ≤ q * sqT k x}

theorem isConvexPolyhedron_cell (k : Fin 4) (p q : ℝ) :
    TauCeti.IsConvexPolyhedron (cell k p q) := by
  convert (TauCeti.isConvexPolyhedron_setOf_le (p • sqT k - sqS k)).inter
    (TauCeti.isConvexPolyhedron_setOf_le (sqS k - q • sqT k)) using 1
  ext x
  simp [cell]

theorem sqP_mem_cell {k : Fin 4} {p q s t : ℝ} (hs : s ∈ Icc p q) (hk : s ∈ Icc (qlo k) (qhi k))
    (ht : 0 ≤ t) : sqP s t ∈ cell k p q := by
  refine ⟨?_, ?_⟩ <;> rw [sqT_sqP hk, sqS_sqP hk]
  · nlinarith [hs.1]
  · nlinarith [hs.2]

/-- The points of the square in the cell over `[p, q]` have polar coordinates with `s ∈ [p, q]`. -/
theorem exists_of_mem_cell {k : Fin 4} {p q : ℝ} (hpq : p < q)
    (hk : Icc p q ⊆ Icc (qlo k) (qhi k)) {x : Fin 2 → ℝ} (hx : x ∈ unitCube 2)
    (hxc : x ∈ cell k p q) : ∃ s ∈ Icc p q, ∃ t ∈ Icc (0 : ℝ) 1, x = sqP s t := by
  obtain ⟨h1, h2⟩ := hxc
  have ht0 : 0 ≤ sqT k x := by nlinarith
  have ht1 := sqT_le_one k hx
  rcases ht0.eq_or_lt with h | h
  · refine ⟨p, left_mem_Icc.2 hpq.le, 0, left_mem_Icc.2 zero_le_one, ?_⟩
    refine eq_sqP (hk (left_mem_Icc.2 hpq.le)) h.symm ?_
    rw [← h] at h1 h2
    linarith
  · refine ⟨sqS k x / sqT k x, ⟨?_, ?_⟩, sqT k x, ⟨h.le, ht1⟩, ?_⟩
    · rw [le_div_iff₀ h]
      exact h1
    · rw [div_le_iff₀ h]
      exact h2
    · refine eq_sqP (hk ⟨?_, ?_⟩) rfl (by field_simp)
      · rw [le_div_iff₀ h]
        exact h1
      · rw [div_le_iff₀ h]
        exact h2

/-- Every point of the square has polar coordinates. -/
theorem exists_sqP {x : Fin 2 → ℝ} (hx : x ∈ unitCube 2) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, x = sqP s t := by
  obtain ⟨k, hk⟩ := exists_quarter x
  have hlt : qlo k < qhi k := by fin_cases k <;> norm_num [qlo, qhi]
  obtain ⟨s, hs, t, ht, rfl⟩ := exists_of_mem_cell hlt subset_rfl hx hk
  refine ⟨s, ⟨?_, ?_⟩, t, ht, rfl⟩
  · have : 0 ≤ qlo k := by fin_cases k <;> norm_num [qlo]
    linarith [hs.1]
  · have : qhi k ≤ 1 := by fin_cases k <;> norm_num [qhi]
    linarith [hs.2]

theorem exists_quarter_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ k : Fin 4, s ∈ Icc (qlo k) (qhi k) := by
  obtain ⟨h0, h1⟩ := hs
  by_cases a1 : s ≤ 1/4
  · exact ⟨0, by simp [qlo, qhi]; constructor <;> linarith⟩
  by_cases a2 : s ≤ 1/2
  · exact ⟨1, by simp [qlo, qhi]; constructor <;> linarith⟩
  by_cases a3 : s ≤ 3/4
  · exact ⟨2, by simp [qlo, qhi]; constructor <;> linarith⟩
  · exact ⟨3, by simp [qlo, qhi]; constructor <;> linarith⟩

theorem quarter_subset (k : Fin 4) : Icc (qlo k) (qhi k) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (by fin_cases k <;> norm_num [qlo]) (by fin_cases k <;> norm_num [qhi])

theorem sqc_mem : sqc ∈ unitCube 2 := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [sqc]

theorem sqβ_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sqβ s ∈ unitCube 2 := by
  obtain ⟨k, hk⟩ := exists_quarter_of_mem hs
  rw [sqβ_eq hk]
  obtain ⟨h1, h2⟩ := hk
  constructor <;> intro i <;> fin_cases k <;> fin_cases i <;>
    simp [qlo, qhi, sideβ] at h1 h2 ⊢ <;> linarith

theorem sqP_mem {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    sqP s t ∈ unitCube 2 :=
  (convex_unitCube 2).lineMap_mem sqc_mem (sqβ_mem hs) ht

/-- The boundary of the square is the sphere of radius `1/2` about the center (sup norm). -/
theorem norm_sqβ_sub {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖sqβ s - sqc‖ = 1/2 := by
  obtain ⟨k, hk⟩ := exists_quarter_of_mem hs
  rw [sqβ_eq hk]
  obtain ⟨h1, h2⟩ := hk
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    fin_cases k <;> fin_cases i <;> simp [qlo, qhi, sideβ, sqc, abs_le] at h1 h2 ⊢ <;>
      first | (constructor <;> linarith) | norm_num
  · fin_cases k
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 1)
      norm_num [sideβ, sqc]
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 0)
      norm_num [sideβ, sqc]
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 1)
      norm_num [sideβ, sqc]
    · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ 0)
      norm_num [sideβ, sqc]

/-- The radius of a point of the square is determined by the point. -/
theorem sqP_radius {s s' t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap sqc (sqβ s) t = AffineMap.lineMap sqc (sqβ s') t') : t = t' := by
  have key : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      ‖AffineMap.lineMap sqc (sqβ s) t - sqc‖ = t * (1/2) := by
    intro s t hs ht
    rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub, norm_smul, norm_sqβ_sub hs,
      Real.norm_of_nonneg ht.1]
  have := key s t hs ht
  rw [h, key s' t' hs' ht'] at this
  linarith

theorem sqβ_zero_eq_one : sqβ 0 = sqβ 1 := by
  unfold sqβ
  norm_num

theorem sqβ_injOn : InjOn sqβ (Ico 0 1) := by
  intro s hs s' hs' h
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hs0', hs1'⟩ := hs'
  unfold sqβ at h
  split_ifs at h
  all_goals
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp at e0 e1
  all_goals linarith

/-! ### Cones over closed loops -/

/-- Polar coordinates `y = (s, t)` and `y'` on the cone over a closed loop name the same point. -/
def PolarRel (y y' : ℝ × ℝ) : Prop :=
  y.2 = y'.2 ∧ (y.2 = 0 ∨ y.1 = y'.1 ∨ (y.1 = 0 ∧ y'.1 = 1) ∨ (y.1 = 1 ∧ y'.1 = 0))

theorem loop_eq_cases {E : Type*} {γ : ℝ → E} (hinj : InjOn γ (Ico 0 1)) (hcl : γ 0 = γ 1)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : γ s = γ s') :
    s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  rcases hs.2.lt_or_eq with h1 | rfl <;> rcases hs'.2.lt_or_eq with h1' | rfl
  · exact Or.inl (hinj ⟨hs.1, h1⟩ ⟨hs'.1, h1'⟩ h)
  · exact Or.inr (Or.inl ⟨hinj ⟨hs.1, h1⟩ ⟨le_rfl, zero_lt_one⟩ (h.trans hcl.symm), rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl, hinj ⟨hs'.1, h1'⟩ ⟨le_rfl, zero_lt_one⟩ (h.symm.trans hcl.symm)⟩)
  · exact Or.inl rfl

/-- On the cone from `o` over a closed loop `γ`, if the radius of a point is determined by the
point, then two polar coordinates name the same point exactly when they are related. -/
theorem lineMap_eq_iff_polarRel {E : Type*} [AddCommGroup E] [Module ℝ E] {o : E} {γ : ℝ → E}
    (ht : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap o (γ s) t = AffineMap.lineMap o (γ s') t' → t = t')
    (hinj : InjOn γ (Ico 0 1)) (hcl : γ 0 = γ 1) {y y' : ℝ × ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hy' : y' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    AffineMap.lineMap o (γ y.1) y.2 = AffineMap.lineMap o (γ y'.1) y'.2 ↔ PolarRel y y' := by
  obtain ⟨s, t⟩ := y
  obtain ⟨s', t'⟩ := y'
  obtain ⟨hs, htI⟩ := hy
  obtain ⟨hs', htI'⟩ := hy'
  constructor
  · intro h
    obtain rfl := ht s hs s' hs' t htI t' htI' h
    refine ⟨rfl, ?_⟩
    by_cases h0 : t = 0
    · exact Or.inl h0
    refine Or.inr (loop_eq_cases hinj hcl hs hs' ?_)
    rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at h
    simpa using smul_right_injective E h0 (add_right_cancel h)
  · rintro ⟨rfl, h | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · obtain rfl : t = 0 := h
      simp
    · rfl
    · rw [hcl]
    · rw [hcl]

/-! ### Breakpoints of the curve -/

/-- A PL curve on `[0,1]` has finitely many breakpoints in `[0,1]`, among them the quarter
points, such that between consecutive breakpoints the curve is affine. -/
theorem exists_breakpoints {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {ℓ : ℝ → F} (hℓ : TauCeti.IsPiecewiseAffineOn ℓ (Icc 0 1)) :
    ∃ B : Finset ℝ, (0 : ℝ) ∈ B ∧ (1/4 : ℝ) ∈ B ∧ (1/2 : ℝ) ∈ B ∧ (3/4 : ℝ) ∈ B ∧ (1 : ℝ) ∈ B ∧
      (∀ r ∈ B, r ∈ Icc (0 : ℝ) 1) ∧
      ∀ p ∈ B, ∀ q ∈ B, p < q → (∀ r ∈ B, r ≤ p ∨ q ≤ r) →
        ∃ A : ℝ →ᴬ[ℝ] F, EqOn ℓ A (Icc p q) := by
  classical
  obtain ⟨n, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.1 hℓ
  let S : Fin n → Set ℝ := fun i => Icc 0 1 ∩ C i
  have hbdd : ∀ i, BddBelow (S i) := fun i => ⟨0, fun x hx => hx.1.1⟩
  have hbdd' : ∀ i, BddAbove (S i) := fun i => ⟨1, fun x hx => hx.1.2⟩
  let B : Finset ℝ := {0, 1/4, 1/2, 3/4, 1} ∪ Finset.univ.image (fun i => sInf (S i)) ∪
    Finset.univ.image (fun i => sSup (S i))
  have hInfB : ∀ i, sInf (S i) ∈ B := fun i => by simp [B]
  have hSupB : ∀ i, sSup (S i) ∈ B := fun i => by simp [B]
  have hBI : ∀ r ∈ B, r ∈ Icc (0 : ℝ) 1 := by
    intro r hr
    simp only [B, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hr
    rcases hr with ((rfl | rfl | rfl | rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · rcases (S i).eq_empty_or_nonempty with h | h
      · rw [h, Real.sInf_empty]
        norm_num
      · exact ⟨le_csInf h fun x hx => hx.1.1, (csInf_le (hbdd i) h.some_mem).trans h.some_mem.1.2⟩
    · rcases (S i).eq_empty_or_nonempty with h | h
      · rw [h, Real.sSup_empty]
        norm_num
      · exact ⟨h.some_mem.1.1.trans (le_csSup (hbdd' i) h.some_mem), csSup_le h fun x hx => hx.1.2⟩
  refine ⟨B, by simp [B], by simp [B], by simp [B], by simp [B], by simp [B], hBI, ?_⟩
  intro p hp q hq hpq hcons
  have hm : (p + q) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hBI p hp).1, (hBI q hq).1], by linarith [(hBI p hp).2, (hBI q hq).2]⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hm)
  have hSne : (S i).Nonempty := ⟨_, hm, hi⟩
  have hScl : IsClosed (S i) := isClosed_Icc.inter (hC i).isClosed
  have hInf : sInf (S i) ≤ p := by
    rcases hcons _ (hInfB i) with h | h
    · exact h
    · have := csInf_le (hbdd i) (show (p + q) / 2 ∈ S i from ⟨hm, hi⟩)
      linarith
  have hSup : q ≤ sSup (S i) := by
    rcases hcons _ (hSupB i) with h | h
    · have := le_csSup (hbdd' i) (show (p + q) / 2 ∈ S i from ⟨hm, hi⟩)
      linarith
    · exact h
  have hconv : Convex ℝ (S i) := (convex_Icc 0 1).inter (hC i).convex
  have hsub : Icc p q ⊆ S i := fun x hx =>
    hconv.ordConnected.out (hScl.csInf_mem hSne (hbdd i)) (hScl.csSup_mem hSne (hbdd' i))
      ⟨hInf.trans hx.1, hx.2.trans hSup⟩
  exact ⟨A i, fun x hx => heq i (hsub hx)⟩

/-- Every point of `[0,1]` lies between two consecutive breakpoints. -/
theorem exists_consecutive {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B) (h1 : (1 : ℝ) ∈ B) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ p ∈ B, ∃ q ∈ B, p < q ∧ (∀ r ∈ B, r ≤ p ∨ q ≤ r) ∧ s ∈ Icc p q := by
  classical
  rcases hs.2.lt_or_eq with hs1 | rfl
  · have hne : (B.filter (· ≤ s)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, hs.1⟩⟩
    have hne' : (B.filter (s < ·)).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1, hs1⟩⟩
    have hp := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    have hq := Finset.mem_filter.1 (Finset.min'_mem _ hne')
    refine ⟨_, hp.1, _, hq.1, hp.2.trans_lt hq.2, fun r hr => ?_, hp.2, hq.2.le⟩
    by_cases hrs : r ≤ s
    · exact Or.inl (Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, hrs⟩))
    · exact Or.inr (Finset.min'_le _ r (Finset.mem_filter.2 ⟨hr, lt_of_not_ge hrs⟩))
  · have hne : (B.filter (· < 1)).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, zero_lt_one⟩⟩
    have hp := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    refine ⟨_, hp.1, 1, h1, hp.2, fun r hr => ?_, hp.2.le, le_rfl⟩
    by_cases hr1 : r < 1
    · exact Or.inl (Finset.le_max' _ r (Finset.mem_filter.2 ⟨hr, hr1⟩))
    · exact Or.inr (not_lt.1 hr1)

/-- An interval between consecutive breakpoints lies in a quarter of `[0,1]`. -/
theorem exists_quarter_of_consecutive {B : Finset ℝ} (h14 : (1/4 : ℝ) ∈ B)
    (h12 : (1/2 : ℝ) ∈ B) (h34 : (3/4 : ℝ) ∈ B) {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hcons : ∀ r ∈ B, r ≤ p ∨ q ≤ r) :
    ∃ k : Fin 4, Icc p q ⊆ Icc (qlo k) (qhi k) := by
  rcases hcons _ h14 with a1 | a1
  · rcases hcons _ h12 with a2 | a2
    · rcases hcons _ h34 with a3 | a3
      · exact ⟨3, Icc_subset_Icc (by simpa [qlo] using a3) (by simpa [qhi] using hq.2)⟩
      · exact ⟨2, Icc_subset_Icc (by simpa [qlo] using a2) (by simpa [qhi] using a3)⟩
    · exact ⟨1, Icc_subset_Icc (by simpa [qlo] using a1) (by simpa [qhi] using a2)⟩
  · exact ⟨0, Icc_subset_Icc (by simpa [qlo] using hp.1) (by simpa [qhi] using a1)⟩

theorem apply_eq_lineMap {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : ℝ →ᴬ[ℝ] F) (s : ℝ) : A s = s • (A 1 - A 0) + A 0 := by
  have := (A : ℝ →ᵃ[ℝ] F).apply_lineMap 0 1 s
  rw [AffineMap.lineMap_apply_ring'] at this
  simp only [sub_zero, mul_one, add_zero, ContinuousAffineMap.coe_toAffineMap] at this
  rw [this, AffineMap.lineMap_apply_module']

theorem apply_mem_line {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (A : ℝ →ᴬ[ℝ] F) {p q : ℝ} (hpq : p ≠ q) (s : ℝ) : A s ∈ line[ℝ, A p, A q] := by
  have hs : s = AffineMap.lineMap p q ((s - p) / (q - p)) := by
    rw [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ (sub_ne_zero.2 hpq.symm)]
    ring
  rw [hs]
  have := (A : ℝ →ᵃ[ℝ] F).apply_lineMap p q ((s - p) / (q - p))
  simp only [ContinuousAffineMap.coe_toAffineMap] at this
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

/-- The curve lies in the union of the lines through consecutive breakpoints. -/
theorem exists_mem_line {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {ℓ : ℝ → F} {B : Finset ℝ} (h0 : (0 : ℝ) ∈ B) (h1 : (1 : ℝ) ∈ B)
    (hBaff : ∀ p ∈ B, ∀ q ∈ B, p < q → (∀ r ∈ B, r ≤ p ∨ q ≤ r) →
      ∃ A : ℝ →ᴬ[ℝ] F, EqOn ℓ A (Icc p q)) :
    ∀ z ∈ ℓ '' Icc 0 1, ∃ p ∈ B, ∃ q ∈ B, z ∈ line[ℝ, ℓ p, ℓ q] := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨p, hp, q, hq, hpq, hcons, hspq⟩ := exists_consecutive h0 h1 hs
  obtain ⟨A, hA⟩ := hBaff p hp q hq hpq hcons
  refine ⟨p, hp, q, hq, ?_⟩
  rw [hA hspq, hA (left_mem_Icc.2 hpq.le), hA (right_mem_Icc.2 hpq.le)]
  exact apply_mem_line A hpq.ne s

/-! ### A generic apex -/

/-- A generic apex lies on no line through two points of a curve contained in finitely many
lines: these lines lie in finitely many affine subspaces of dimension `≤ 3 < d`. -/
theorem eventually_forall_ne_lineMap (hd : 4 ≤ d) (B : Finset ℝ) (ℓ : ℝ → Fin d → ℝ)
    (hB : ∀ z ∈ ℓ '' Icc 0 1, ∃ p ∈ B, ∃ q ∈ B, z ∈ line[ℝ, ℓ p, ℓ q]) :
    ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ z ∈ ℓ '' Icc 0 1, ∀ z' ∈ ℓ '' Icc 0 1, ∀ r : ℝ,
      a ≠ AffineMap.lineMap z' z r := by
  have key : ∀ᶠ a in genericFilter (Fin d → ℝ), ∀ p ∈ B, ∀ q ∈ B, ∀ p' ∈ B, ∀ q' ∈ B,
      a ∉ affineSpan ℝ (range ![ℓ p, ℓ q, ℓ p', ℓ q']) := by
    refine (Filter.eventually_all_finset B).2 fun p _ => (Filter.eventually_all_finset B).2
      fun q _ => (Filter.eventually_all_finset B).2 fun p' _ =>
        (Filter.eventually_all_finset B).2 fun q' _ =>
          eventually_genericFilter_not_mem _ fun htop => ?_
    have h1 := finrank_vectorSpan_range_le ℝ ![ℓ p, ℓ q, ℓ p', ℓ q'] (n := 3) (by simp)
    rw [← direction_affineSpan, htop, finrank_top, Module.finrank_fin_fun] at h1
    omega
  filter_upwards [key] with a ha z hz z' hz' r heq
  obtain ⟨p, hp, q, hq, hzl⟩ := hB z hz
  obtain ⟨p', hp', q', hq', hzl'⟩ := hB z' hz'
  apply ha p hp q hq p' hp' q' hq'
  rw [heq]
  refine AffineMap.lineMap_mem r (affineSpan_mono ℝ ?_ hzl') (affineSpan_mono ℝ ?_ hzl)
  · exact insert_subset_iff.2 ⟨⟨2, rfl⟩, singleton_subset_iff.2 ⟨3, rfl⟩⟩
  · exact insert_subset_iff.2 ⟨⟨0, rfl⟩, singleton_subset_iff.2 ⟨1, rfl⟩⟩

/-- If the apex lies on no line through two points of the curve, the radius of a point of the
cone is determined by the point. -/
theorem curve_radius {ℓ : ℝ → Fin d → ℝ} {a : Fin d → ℝ}
    (ha : ∀ z ∈ ℓ '' Icc 0 1, ∀ z' ∈ ℓ '' Icc 0 1, ∀ r : ℝ, a ≠ AffineMap.lineMap z' z r)
    {s s' t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap a (ℓ s) t = AffineMap.lineMap a (ℓ s') t') : t = t' := by
  by_contra htt
  have hne : t - t' ≠ 0 := sub_ne_zero.2 htt
  apply ha (ℓ s) (mem_image_of_mem ℓ hs) (ℓ s') (mem_image_of_mem ℓ hs') (t / (t - t'))
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at h
  rw [AffineMap.lineMap_apply_module']
  apply smul_right_injective _ hne
  simp only
  rw [smul_add, smul_smul, mul_div_cancel₀ _ hne]
  have h' := add_right_cancel h
  linear_combination (norm := module) (-1 : ℝ) • h'

/-! ### Assembly -/

/-- A map that is affine on each of finitely many convex polyhedra covering `V` is PL on `V`. -/
theorem isPiecewiseAffineOn_of_finset {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {ι : Type*}
    (I : Finset ι) {C : ι → Set E} {f : E → F} {V : Set E}
    (hC : ∀ i ∈ I, TauCeti.IsConvexPolyhedron (C i)) (hcov : ∀ x ∈ V, ∃ i ∈ I, x ∈ C i)
    (h : ∀ i ∈ I, ∃ A : E →ᴬ[ℝ] F, EqOn f A (V ∩ C i)) : TauCeti.IsPiecewiseAffineOn f V := by
  choose! A hA using h
  refine TauCeti.isPiecewiseAffineOn_of_finite (ι := I) (C := fun i => C i)
    (A := fun i => A i) (fun i => hC i i.2) (fun x hx => ?_) fun i => hA i i.2
  obtain ⟨i, hi, hxi⟩ := hcov x hx
  exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩

/-- The cone from an apex on no line through two points of a closed PL curve is a PL disk: the
map `sqP s t ↦ lineMap a (ℓ s) t` is well defined, injective and PL on the square. -/
theorem isPLBallIn_coneOver_of {ℓ : ℝ → Fin d → ℝ} {B : Finset ℝ}
    (h0 : (0 : ℝ) ∈ B) (h14 : (1/4 : ℝ) ∈ B) (h12 : (1/2 : ℝ) ∈ B) (h34 : (3/4 : ℝ) ∈ B)
    (h1 : (1 : ℝ) ∈ B) (hBI : ∀ r ∈ B, r ∈ Icc (0 : ℝ) 1)
    (hBaff : ∀ p ∈ B, ∀ q ∈ B, p < q → (∀ r ∈ B, r ≤ p ∨ q ≤ r) →
      ∃ A : ℝ →ᴬ[ℝ] (Fin d → ℝ), EqOn ℓ A (Icc p q))
    (hinj : InjOn ℓ (Ico 0 1)) (hcl : ℓ 0 = ℓ 1) {a : Fin d → ℝ}
    (ha : ∀ z ∈ ℓ '' Icc 0 1, ∀ z' ∈ ℓ '' Icc 0 1, ∀ r : ℝ, a ≠ AffineMap.lineMap z' z r) :
    IsPLBallIn 2 (coneOver a (ℓ '' Icc 0 1)) := by
  classical
  let D : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let P : ℝ × ℝ → Fin 2 → ℝ := fun y => sqP y.1 y.2
  let G : ℝ × ℝ → Fin d → ℝ := fun y => AffineMap.lineMap a (ℓ y.1) y.2
  have hP : ∀ y ∈ D, ∀ y' ∈ D, P y = P y' ↔ PolarRel y y' := fun y hy y' hy' =>
    lineMap_eq_iff_polarRel (fun s hs s' hs' t ht t' ht' h => sqP_radius hs hs' ht ht' h)
      sqβ_injOn sqβ_zero_eq_one hy hy'
  have hG : ∀ y ∈ D, ∀ y' ∈ D, G y = G y' ↔ PolarRel y y' := fun y hy y' hy' =>
    lineMap_eq_iff_polarRel (fun s hs s' hs' t _ t' _ h => curve_radius ha hs hs' h)
      hinj hcl hy hy'
  let Φ : (Fin 2 → ℝ) → Fin d → ℝ := fun x => G (Function.invFunOn P D x)
  have hΦ : ∀ y ∈ D, Φ (P y) = G y := by
    intro y hy
    have hex : ∃ y' ∈ D, P y' = P y := ⟨y, hy, rfl⟩
    exact (hG _ (Function.invFunOn_mem hex) y hy).2
      ((hP _ (Function.invFunOn_mem hex) y hy).1 (Function.invFunOn_eq hex))
  have hPD : P '' D = unitCube 2 := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, ⟨hs, ht⟩, rfl⟩
      exact sqP_mem hs ht
    · obtain ⟨s, hs, t, ht, rfl⟩ := exists_sqP hx
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  refine ⟨Φ, ?_, ?_, ?_⟩
  · let I : Finset (ℝ × ℝ × Fin 4) := (B ×ˢ B ×ˢ Finset.univ).filter fun i =>
      i.1 < i.2.1 ∧ Icc i.1 i.2.1 ⊆ Icc (qlo i.2.2) (qhi i.2.2) ∧
        ∃ A : ℝ →ᴬ[ℝ] (Fin d → ℝ), EqOn ℓ A (Icc i.1 i.2.1)
    refine isPiecewiseAffineOn_of_finset I (C := fun i => cell i.2.2 i.1 i.2.1)
      (fun i _ => isConvexPolyhedron_cell _ _ _) ?_ ?_
    · intro x hx
      obtain ⟨s, hs, t, ht, rfl⟩ := exists_sqP hx
      obtain ⟨p, hp, q, hq, hpq, hcons, hspq⟩ := exists_consecutive h0 h1 hs
      obtain ⟨k, hk⟩ := exists_quarter_of_consecutive h14 h12 h34 (hBI p hp) (hBI q hq) hcons
      exact ⟨(p, q, k), Finset.mem_filter.2 ⟨by simp [hp, hq], hpq, hk,
        hBaff p hp q hq hpq hcons⟩, sqP_mem_cell hspq (hk hspq) ht.1⟩
    · rintro ⟨p, q, k⟩ hi
      obtain ⟨-, hpq, hk, A, hA⟩ := Finset.mem_filter.1 hi
      refine ⟨ContinuousAffineMap.const ℝ _ a +
        (ContinuousLinearMap.toSpanSingleton ℝ (A 0 - a)).toContinuousAffineMap.comp (sqT k) +
        (ContinuousLinearMap.toSpanSingleton ℝ (A 1 - A 0)).toContinuousAffineMap.comp (sqS k),
        ?_⟩
      rintro x ⟨hx, hxc⟩
      obtain ⟨s, hs, t, ht, rfl⟩ := exists_of_mem_cell hpq hk hx hxc
      have hsD : (s, t) ∈ D := ⟨quarter_subset k (hk hs), ht⟩
      change Φ (P (s, t)) = _
      rw [hΦ _ hsD]
      simp only [G, ContinuousAffineMap.add_apply, ContinuousAffineMap.comp_apply,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousAffineMap.coe_const, Function.const_apply, sqT_sqP (hk hs), sqS_sqP (hk hs),
        hA hs, apply_eq_lineMap A s, AffineMap.lineMap_apply_module']
      module
  · rw [← hPD]
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h
    rw [hΦ y hy, hΦ y' hy'] at h
    exact (hP y hy y' hy').2 ((hG y hy y' hy').1 h)
  · rw [← hPD, ← image_comp]
    refine (EqOn.image_eq (fun y hy => hΦ y hy)).trans ?_
    ext w
    constructor
    · rintro ⟨y, ⟨hs, ht⟩, rfl⟩
      exact ⟨ℓ y.1, mem_image_of_mem ℓ hs, y.2, ht, rfl⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, t, ht, rfl⟩
      exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

end ConeDisk

open ConeDisk in
/-- **The disk.** The cone from a generic apex over a closed polygonal curve is an embedded PL
2-ball (`d ≥ 4`). -/
theorem eventually_generic_isPLBallIn_coneOver (hd : 4 ≤ d) {ℓ : ℝ → Fin d → ℝ}
    (hℓ : TauCeti.IsPiecewiseAffineOn ℓ (Icc 0 1)) (hinj : InjOn ℓ (Ico 0 1))
    (hcl : ℓ 0 = ℓ 1) :
    ∀ᶠ a in genericFilter (Fin d → ℝ), IsPLBallIn 2 (coneOver a (ℓ '' Icc 0 1)) := by
  obtain ⟨B, h0, h14, h12, h34, h1, hBI, hBaff⟩ := exists_breakpoints hℓ
  filter_upwards [eventually_forall_ne_lineMap hd B ℓ (exists_mem_line h0 h1 hBaff)] with a ha
  exact isPLBallIn_coneOver_of h0 h14 h12 h34 h1 hBI hBaff hinj hcl ha

end AdmissiblePrescribable
