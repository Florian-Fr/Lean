module

public import TopComb.PLTop.TwoPiece

@[expose] public section

/-!
# A box with wall-parallel slices along a two-piece segment

The injective Whitney move (`PLTop/Whitney/InjStatement.lean`) sweeps a box of the sheet `F`
around an arc across a thickened disk. The sweep is a thin tube over a core with linear fibres,
so the box of `F` must itself be such a tube: `F` must be affine on each slice of the box. A PL
map is not affine on a slice that crosses a wall; it is if the slice is parallel to the wall.

Let `f` be two-piece along `e` at every point `x t = u + t e` of a segment (`TwoPieceAt`,
`PLTop/TwoPiece.lean`), and affine near the ends. The slices of the box are
`x t + slice Q e (ρ t) y = x t + Q y + (ρ t ⬝ y) e`: the frame `Q` sheared along `e`. The shear
`ρ` is a sum of plateau bumps, one per wall, and makes the slices parallel to the wall near each
wall parameter (`exists_wall_box`). Then `f` is affine on the slices of radius `κ`: near every
point of the segment it is two-piece (`A₁`, `A₂` on the two sides of `φ`) with `φ` constant along
the slice and `A₁ = A₂` on the slice directions.

The finitely many centres come from a cover of the parameter interval by the neighbourhoods of the
two-piece structures; a point of such a neighbourhood other than its centre is off the wall, so
`f` is affine near it.
-/

noncomputable section

open Set Filter Topology Metric Matrix

namespace TopComb

namespace WallBox

variable {p n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The plateau bump: `1` within `δ` of `a`, `0` from `2 δ` on. -/
def bump (δ a t : ℝ) : ℝ := max 0 (min 1 (2 - |t - a| / δ))

theorem bump_of_le {δ a t : ℝ} (hδ : 0 < δ) (h : |t - a| ≤ δ) : bump δ a t = 1 := by
  have h1 : |t - a| / δ ≤ 1 := (div_le_one hδ).2 h
  have : 1 ≤ 2 - |t - a| / δ := by linarith
  rw [bump, min_eq_left this, max_eq_right zero_le_one]

theorem bump_of_ge {δ a t : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ |t - a|) : bump δ a t = 0 := by
  have : 2 ≤ |t - a| / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [bump, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem abs_bump_sub_le {δ : ℝ} (hδ : 0 < δ) (a t t' : ℝ) :
    |bump δ a t - bump δ a t'| ≤ |t - t'| / δ := by
  unfold bump
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp; positivity) ?_)
  rw [show 2 - |t - a| / δ - (2 - |t' - a| / δ) = (|t' - a| - |t - a|) / δ by ring, abs_div,
    abs_of_pos hδ]
  refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hδ.le
  rw [show t' - a - (t - a) = -(t - t') by ring, abs_neg]

/-- The slice displacement: the frame `Q` sheared along `e` by `ρ`. -/
def slice (Q : Matrix (Fin p) (Fin n) ℝ) (e : Fin p → ℝ) (ρ y : Fin n → ℝ) : Fin p → ℝ :=
  Q *ᵥ y + (ρ ⬝ᵥ y) • e

theorem aff_add (A : (Fin p → ℝ) →ᵃ[ℝ] V) (x v : Fin p → ℝ) : A (x + v) = A x + A.linear v := by
  rw [show x + v = v +ᵥ x from add_comm x v, A.map_vadd, vadd_eq_add, add_comm]

theorem aff_add_real (A : (Fin p → ℝ) →ᵃ[ℝ] ℝ) (x v : Fin p → ℝ) :
    A (x + v) = A x + A.linear v := by
  rw [show x + v = v +ᵥ x from add_comm x v, A.map_vadd, vadd_eq_add, add_comm]

/-- A finite set of positive reals has a positive strict lower bound. -/
theorem exists_pos_lt_of_finset (S : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    ∃ δ > 0, ∀ x ∈ S, δ < x := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · refine ⟨S.min' hne / 2, half_pos (hS _ (S.min'_mem hne)), fun x hx => ?_⟩
    have h1 := S.min'_le x hx
    have h2 := hS _ (S.min'_mem hne)
    linarith

/-- Two affine pieces that agree with `f` on the two closed sides of `φ` near `x₀ ∈ {φ = 0}` have
equal linear parts on the directions of the wall. -/
theorem linear_eq_of_wall {f : (Fin p → ℝ) → V} {A₁ A₂ : (Fin p → ℝ) →ᵃ[ℝ] V}
    {φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ} {x₀ : Fin p → ℝ} {R : ℝ} (hR : 0 < R) (hφ : φ x₀ = 0)
    (htwo : ∀ w ∈ ball x₀ R, (0 ≤ φ w → f w = A₁ w) ∧ (φ w ≤ 0 → f w = A₂ w))
    {v : Fin p → ℝ} (hv : φ.linear v = 0) : A₁.linear v = A₂.linear v := by
  set s : ℝ := R / (2 * (‖v‖ + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hmem : x₀ + s • v ∈ ball x₀ R := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, hs]
    have : R / (2 * (‖v‖ + 1)) * ‖v‖ < R / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    calc _ < R / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := this
      _ = R / 2 := by field_simp
      _ < R := half_lt_self hR
  have hφs : φ (x₀ + s • v) = 0 := by rw [aff_add_real, hφ, map_smul, hv, smul_zero, add_zero]
  have h0 : A₁ x₀ = A₂ x₀ := by
    rw [← (htwo x₀ (mem_ball_self hR)).1 hφ.ge, (htwo x₀ (mem_ball_self hR)).2 hφ.le]
  have h1 : A₁ (x₀ + s • v) = A₂ (x₀ + s • v) := by
    rw [← (htwo _ hmem).1 hφs.ge, (htwo _ hmem).2 hφs.le]
  rw [aff_add, aff_add, h0, add_left_cancel_iff, map_smul, map_smul] at h1
  exact smul_right_injective V hs0.ne' h1

/-- `f` is affine near `x`. -/
def AffNear (f : (Fin p → ℝ) → V) (x : Fin p → ℝ) : Prop :=
  ∃ B : (Fin p → ℝ) →ᵃ[ℝ] V, ∃ R > 0, ∀ w ∈ ball x R, f w = B w

/-- **The wall box.** Let `f` be two-piece along `e` at every point `u + t e`, `t ∈ [T₀, T₁]`, and
affine near those with `t ≤ lo` or `hi ≤ t`. Then there are a Lipschitz shear `ρ`, zero for
`t ≤ lo` and `t ≥ hi`, and a radius `κ > 0` such that near each point `x t = u + t e` the map `f`
is two-piece on `B(x t, κ)` (pieces `A₁`, `A₂` on the sides of `φ`), and the slices
`slice Q e (ρ t) y` are parallel to the wall (`φ.linear` vanishes on them) with `A₁ = A₂` on
them. -/
theorem exists_wall_box {f : (Fin p → ℝ) → V} {u e : Fin p → ℝ} (Q : Matrix (Fin p) (Fin n) ℝ)
    {T₀ T₁ lo hi : ℝ} (htwo : ∀ t ∈ Icc T₀ T₁, TwoPieceAt f (u + t • e) e)
    (hend : ∀ t ∈ Icc T₀ T₁, (t ≤ lo ∨ hi ≤ t) → AffNear f (u + t • e)) :
    ∃ ρ : ℝ → Fin n → ℝ, (∀ t, (t ≤ lo ∨ hi ≤ t) → ρ t = 0) ∧
      (∃ L, 0 ≤ L ∧ ∀ t t', ‖ρ t - ρ t'‖ ≤ L * |t - t'|) ∧
      ∃ κ > 0, ∀ t ∈ Icc T₀ T₁, ∃ (A₁ A₂ : (Fin p → ℝ) →ᵃ[ℝ] V) (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ),
        (∀ w ∈ ball (u + t • e) κ, (0 ≤ φ w → f w = A₁ w) ∧ (φ w ≤ 0 → f w = A₂ w)) ∧
        (∀ y, φ.linear (slice Q e (ρ t) y) = 0) ∧
        (∀ y, A₁.linear (slice Q e (ρ t) y) = A₂.linear (slice Q e (ρ t) y)) := by
  classical
  set x : ℝ → Fin p → ℝ := fun t => u + t • e with hxdef
  have hxsub : ∀ t t', x t - x t' = (t - t') • e := fun t t' => by
    simp only [hxdef]; rw [sub_smul]; abel
  have hxdist : ∀ t t', dist (x t) (x t') = |t - t'| * ‖e‖ := fun t t' => by
    rw [dist_eq_norm, hxsub, norm_smul, Real.norm_eq_abs]
  -- the two-piece data at each point, on balls
  have hdata : ∀ t ∈ Icc T₀ T₁, ∃ (R : ℝ) (A₁ A₂ : (Fin p → ℝ) →ᵃ[ℝ] V)
      (φ : (Fin p → ℝ) →ᵃ[ℝ] ℝ), 0 < R ∧ φ.linear e ≠ 0 ∧ φ (x t) = 0 ∧
      ∀ w ∈ ball (x t) R, (0 ≤ φ w → f w = A₁ w) ∧ (φ w ≤ 0 → f w = A₂ w) := by
    intro t ht
    obtain ⟨U, hU, A₁, A₂, φ, he, hφ, h1, h2⟩ := htwo t ht
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨R, A₁, A₂, φ, hR, he, hφ, fun w hw => ⟨h1 w (hRU hw), h2 w (hRU hw)⟩⟩
  choose! R A₁ A₂ φ hR hφe hφx htw using hdata
  -- off the wall, `f` is affine nearby
  have hoff : ∀ t ∈ Icc T₀ T₁, ∀ t', |t' - t| * ‖e‖ < R t / 2 → t' ≠ t → AffNear f (x t') := by
    intro t ht t' hd hne
    have hin : x t' ∈ ball (x t) (R t) := by
      rw [mem_ball, hxdist]; linarith [hR t ht]
    have hφt : φ t (x t') ≠ 0 := by
      rw [show x t' = x t + (t' - t) • e by rw [← hxsub]; abel, aff_add_real, hφx t ht,
        zero_add, map_smul, smul_eq_mul]
      exact mul_ne_zero (sub_ne_zero.2 hne) (hφe t ht)
    have hcont : Continuous (φ t) := (φ t).continuous_of_finiteDimensional
    rcases lt_or_gt_of_ne hφt with hneg | hpos
    · have hO : IsOpen (ball (x t) (R t) ∩ {w | φ t w < 0}) :=
        isOpen_ball.inter (isOpen_lt hcont continuous_const)
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ ⟨hin, hneg⟩
      exact ⟨A₂ t, r, hr, fun w hw => ((htw t ht w (hrO hw).1).2 (hrO hw).2.le)⟩
    · have hO : IsOpen (ball (x t) (R t) ∩ {w | 0 < φ t w}) :=
        isOpen_ball.inter (isOpen_lt continuous_const hcont)
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ ⟨hin, hpos⟩
      exact ⟨A₁ t, r, hr, fun w hw => ((htw t ht w (hrO hw).1).1 (hrO hw).2.le)⟩
  -- the cover of the parameter interval
  set η : ℝ → ℝ := fun t => R t / (2 * (‖e‖ + 1)) with hηdef
  have hη : ∀ t ∈ Icc T₀ T₁, 0 < η t := fun t ht => by
    simp only [hηdef]; have := hR t ht; positivity
  have hηR : ∀ t ∈ Icc T₀ T₁, ∀ t', |t' - t| < η t → |t' - t| * ‖e‖ < R t / 2 := by
    intro t ht t' h
    have hR0 := hR t ht
    calc |t' - t| * ‖e‖ ≤ |t' - t| * (‖e‖ + 1) := by nlinarith [abs_nonneg (t' - t)]
      _ < η t * (‖e‖ + 1) := mul_lt_mul_of_pos_right h (by positivity)
      _ = R t / 2 := by simp only [hηdef]; field_simp
  obtain ⟨C, hCI, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun t => ball t (η t))
    fun t ht => ball_mem_nhds t (hη t ht)
  have hwf : ∀ t ∈ Icc T₀ T₁, ∀ c ∈ C, t ∈ ball c (η c) → t ≠ c → AffNear f (x t) :=
    fun t _ c hc hmem hne => hoff c (hCI c hc) t (hηR c (hCI c hc) t (by
      rw [mem_ball, Real.dist_eq] at hmem; exact hmem)) hne
  -- the wall centres
  set W := C.filter fun c => ¬ AffNear f (x c) with hWdef
  have hWC : ∀ a ∈ W, a ∈ C := fun a ha => (Finset.mem_filter.1 ha).1
  have hWI : ∀ a ∈ W, a ∈ Icc T₀ T₁ := fun a ha => hCI a (hWC a ha)
  have hWlh : ∀ a ∈ W, lo < a ∧ a < hi := by
    intro a ha
    have hna := (Finset.mem_filter.1 ha).2
    by_contra hc
    rw [not_and_or, not_lt, not_lt] at hc
    exact hna (hend a (hWI a ha) hc)
  -- the shear vectors
  set r : ℝ → Fin n → ℝ := fun a => if a ∈ W then
    fun j => -(φ a).linear (Q *ᵥ Pi.single j 1) / (φ a).linear e else 0 with hrdef
  have hφslice : ∀ a ∈ W, ∀ y, (φ a).linear (slice Q e (r a) y) = 0 := by
    intro a ha y
    have hne := hφe a (hWI a ha)
    have hQ : (φ a).linear (Q *ᵥ y) = ∑ j, y j * (φ a).linear (Q *ᵥ Pi.single j 1) := by
      have := LinearMap.pi_apply_eq_sum_univ ((φ a).linear ∘ₗ Matrix.toLin' Q) y
      simp only [LinearMap.coe_comp, Function.comp_apply, Matrix.toLin'_apply,
        smul_eq_mul] at this
      rw [this]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 3
      ext i
      simp [Pi.single_apply, eq_comm]
    simp only [slice, map_add, map_smul, hQ, hrdef, ha, ↓reduceIte, dotProduct, smul_eq_mul]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    field_simp
    ring
  -- `δ`
  set S : Finset ℝ := ((C ×ˢ C).filter (fun q => q.1 ≠ q.2)).image (fun q => |q.1 - q.2| / 4) ∪
    W.image (fun a => η a / 2) ∪ W.image (fun a => (a - lo) / 2) ∪ W.image (fun a => (hi - a) / 2)
    with hSdef
  have hSpos : ∀ s ∈ S, 0 < s := by
    intro s hs
    simp only [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product] at hs
    rcases hs with (((⟨q, ⟨_, hq⟩, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
    · exact div_pos (abs_pos.2 (sub_ne_zero.2 hq)) (by norm_num)
    · exact half_pos (hη a (hWI a ha))
    · exact half_pos (sub_pos.2 (hWlh a ha).1)
    · exact half_pos (sub_pos.2 (hWlh a ha).2)
  obtain ⟨δ, hδ, hδS⟩ := exists_pos_lt_of_finset S hSpos
  have hsep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 4 * δ ≤ |a - b| := by
    intro a ha b hb hab
    have := hδS (|a - b| / 4) (by
      simp only [hSdef, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      exact Or.inl (Or.inl (Or.inl ⟨(a, b), ⟨⟨ha, hb⟩, hab⟩, rfl⟩)))
    linarith
  have hδη : ∀ a ∈ W, 2 * δ < η a := by
    intro a ha
    have := hδS (η a / 2) (by
      simp only [hSdef, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
    linarith
  have hδlo : ∀ a ∈ W, lo < a - 2 * δ := by
    intro a ha
    have := hδS ((a - lo) / 2) (by
      simp only [hSdef, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inr ⟨a, ha, rfl⟩))
    linarith
  have hδhi : ∀ a ∈ W, a + 2 * δ < hi := by
    intro a ha
    have := hδS ((hi - a) / 2) (by
      simp only [hSdef, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨a, ha, rfl⟩)
    linarith
  -- the shear
  set ρ : ℝ → Fin n → ℝ := fun t => ∑ a ∈ C, bump δ a t • r a with hρdef
  have hrW : ∀ a, a ∉ W → r a = 0 := fun a ha => by simp only [hrdef, ha, ↓reduceIte]
  have hρ0 : ∀ t, (∀ a ∈ W, 2 * δ ≤ |t - a|) → ρ t = 0 := by
    intro t ht
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a ∈ W
    · rw [bump_of_ge hδ (ht a ha), zero_smul]
    · rw [hrW a ha, smul_zero]
  have hρa : ∀ a ∈ W, ∀ t, |t - a| ≤ δ → ρ t = r a := by
    intro a ha t ht
    show ∑ b ∈ C, bump δ b t • r b = r a
    rw [Finset.sum_eq_single a]
    · rw [bump_of_le hδ ht, one_smul]
    · intro b hb hba
      have h1 := hsep a (hWC a ha) b hb (Ne.symm hba)
      have h2 : 2 * δ ≤ |t - b| := by
        have := abs_sub_abs_le_abs_sub (a - b) (t - b)
        rw [show a - b - (t - b) = -(t - a) by ring, abs_neg] at this
        linarith
      rw [bump_of_ge hδ h2, zero_smul]
    · exact fun h => absurd (hWC a ha) h
  refine ⟨ρ, fun t ht => hρ0 t fun a ha => ?_, ⟨∑ a ∈ C, ‖r a‖ / δ, Finset.sum_nonneg
    fun a _ => by positivity, fun t t' => ?_⟩, ?_⟩
  · rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_pos (by linarith [hδlo a ha])]; linarith [hδlo a ha]
    · rw [abs_of_pos (by linarith [hδhi a ha])]; linarith [hδhi a ha]
  · simp only [hρdef]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    calc |bump δ a t - bump δ a t'| * ‖r a‖ ≤ |t - t'| / δ * ‖r a‖ :=
          mul_le_mul_of_nonneg_right (abs_bump_sub_le hδ a t t') (norm_nonneg _)
      _ = ‖r a‖ / δ * |t - t'| := by ring
  -- the radius away from the walls
  set K := Icc T₀ T₁ ∩ {t | ∀ a ∈ W, δ ≤ |t - a|} with hKdef
  have hKc : IsCompact K := isCompact_Icc.inter_right (by
    rw [show {t : ℝ | ∀ a ∈ W, δ ≤ |t - a|} = ⋂ a ∈ W, {t | δ ≤ |t - a|} by ext; simp]
    exact isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop))
  have hKaff : ∀ t ∈ K, AffNear f (x t) := by
    intro t ht
    obtain ⟨c, hc, hmem⟩ := mem_iUnion₂.1 (hcov ht.1)
    by_cases htc : t = c
    · subst htc
      by_contra hna
      have ha : t ∈ W := Finset.mem_filter.2 ⟨hc, hna⟩
      have := ht.2 t ha
      rw [sub_self, abs_zero] at this
      linarith
    · exact hwf t ht.1 c hc hmem htc
  choose! B RB hRB hB using hKaff
  obtain ⟨CK, hCK, hcovK⟩ := hKc.elim_nhds_subcover
    (fun t => ball t (RB t / (2 * (‖e‖ + 1)))) fun t ht => ball_mem_nhds t (by
      have := hRB t ht; positivity)
  obtain ⟨κ, hκ, hκS⟩ := exists_pos_lt_of_finset (CK.image (fun c => RB c / 2) ∪
    W.image (fun a => R a / 2)) (by
      intro s hs
      simp only [Finset.mem_union, Finset.mem_image] at hs
      rcases hs with ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩
      · exact half_pos (hRB c (hCK c hc))
      · exact half_pos (hR a (hWI a ha)))
  have hκB : ∀ c ∈ CK, κ < RB c / 2 := fun c hc =>
    hκS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
  have hκW : ∀ a ∈ W, κ < R a / 2 := fun a ha =>
    hκS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  refine ⟨κ, hκ, fun t ht => ?_⟩
  by_cases hA : ∃ a ∈ W, |t - a| ≤ δ
  · -- near a wall centre: the pieces of the centre
    obtain ⟨a, ha, hta⟩ := hA
    have haI := hWI a ha
    have hρt := hρa a ha t hta
    have hxa : dist (x t) (x a) < R a / 2 := by
      rw [hxdist]
      exact hηR a haI t (by linarith [hδη a ha, hδ])
    have hsub : ball (x t) κ ⊆ ball (x a) (R a) := fun w hw => by
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w (x t) (x a), hκW a ha]
    refine ⟨A₁ a, A₂ a, φ a, fun w hw => htw a haI w (hsub hw), fun y => ?_, fun y => ?_⟩
    · rw [hρt]; exact hφslice a ha y
    · rw [hρt]
      exact linear_eq_of_wall (hR a haI) (hφx a haI) (htw a haI) (hφslice a ha y)
  · -- away from the walls: one affine piece
    push Not at hA
    have htK : t ∈ K := ⟨ht, fun a ha => (hA a ha).le⟩
    obtain ⟨c, hc, hmem⟩ := mem_iUnion₂.1 (hcovK htK)
    have hcK := hCK c hc
    have hxc : dist (x t) (x c) < RB c / 2 := by
      rw [hxdist]
      have hR0 := hRB c hcK
      rw [mem_ball, Real.dist_eq] at hmem
      calc |t - c| * ‖e‖ ≤ |t - c| * (‖e‖ + 1) := by nlinarith [abs_nonneg (t - c)]
        _ < RB c / (2 * (‖e‖ + 1)) * (‖e‖ + 1) := mul_lt_mul_of_pos_right hmem (by positivity)
        _ = RB c / 2 := by field_simp
    have hsub : ball (x t) κ ⊆ ball (x c) (RB c) := fun w hw => by
      rw [mem_ball] at hw ⊢
      linarith [dist_triangle w (x t) (x c), hκB c hc]
    refine ⟨B c, B c, 0, fun w hw => ⟨fun _ => hB c hcK w (hsub hw),
      fun _ => hB c hcK w (hsub hw)⟩, fun y => by simp, fun y => rfl⟩

end WallBox

end TopComb
