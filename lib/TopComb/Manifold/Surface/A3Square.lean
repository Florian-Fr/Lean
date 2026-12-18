module

public import TopComb.Manifold.Surface.A3Disks

/-!
# The `1`-handle as a closed disc with prescribed boundary

Half A3 of the normal form of closed surfaces (track SF of Theorem 1.7(b) of arXiv:2107.09816).
The `1`-handle `𝔻 1 × 𝔻 1` is a square; its two sides `{±1} × 𝔻 1` are attached. Given a
strictly increasing `a` and a strictly decreasing `b` (the parametrizations of the attaching arcs
by the edges they run through), `exists_squareHomeomorph` gives a homeomorphism `H` of the
closed disc with `p + q + 2` edges onto the square: edges `0, …, p - 1` go to the side `x = 1`
(with `a (y) = l + τ`), edge `p` to the top `y = 1`, edges `p + 1, …, p + q` to the side
`x = -1` (with `b (y) = l + τ`) and the last edge to the bottom `y = -1`. It is the cone over a
homeomorphism of the circle, built from the piecewise map `κ` of the boundary of the square onto
the circle, followed by TauCeti's radial homeomorphism of the square onto the disc.
-/

@[expose] public section

open Set Topology Function Real

noncomputable section

universe u

namespace TopComb.Surface

/-! ### The disk `𝔻 1` -/

/-- The coordinate of a point of `𝔻 1`. -/
def c1 (w : TopCat.disk.{u} 1) : ℝ := dvec w 0

theorem norm_fin_one (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

theorem abs_c1_le (w : TopCat.disk.{u} 1) : |c1 w| ≤ 1 := by
  rw [c1, ← norm_fin_one]; exact norm_dvec_le w

theorem c1_mem (w : TopCat.disk.{u} 1) : c1 w ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_c1_le w)

theorem continuous_c1 : Continuous c1.{u} :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_dvec

theorem c1_injective : Injective c1.{u} := fun a b h => by
  apply dvec_injective
  ext i
  rw [Subsingleton.elim i 0]
  exact h

theorem mem_range_incl_one (w : TopCat.disk.{u} 1) :
    w ∈ range (TopCat.diskBoundaryInclusion.{u} 1) ↔ |c1 w| = 1 := by
  rw [mem_range_incl_iff, norm_fin_one]; rfl

/-- The point of `𝔻 1` with coordinate `y ∈ [-1, 1]`. -/
def dmk1 (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : TopCat.disk.{u} 1 :=
  dmk (EuclideanSpace.single 0 y) (by rw [norm_fin_one]; simpa using abs_le.2 hy)

@[simp]
theorem c1_dmk1 (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : c1 (dmk1.{u} y hy) = y := by
  simp [c1, dmk1]

/-- `𝔻 1` is the interval `[-1, 1]`. -/
def diskOneHomeomorph : TopCat.disk.{u} 1 ≃ₜ Icc (-1 : ℝ) 1 where
  toFun w := ⟨c1 w, c1_mem w⟩
  invFun y := dmk1 y y.2
  left_inv w := c1_injective (by simp)
  right_inv y := Subtype.ext (by simp)
  continuous_toFun := continuous_c1.subtype_mk _
  continuous_invFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    have h1 : (fun y : ℝ => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) y) =
        fun y => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => y) := by
      funext y; ext i; fin_cases i; simp
    have : Continuous (fun y : ℝ => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) y) := by
      rw [h1]
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun _ => continuous_id)
    exact this.comp continuous_subtype_val

/-! ### The square as the closed disc -/

theorem norm_vec2_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : ‖(![x, y] : Fin 2 → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; fin_cases i <;> simpa

theorem norm_vec2_eq_one {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖(![x, y] : Fin 2 → ℝ)‖ = 1 ↔ |x| = 1 ∨ |y| = 1 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : ‖(![x, y] : Fin 2 → ℝ)‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      intro i; fin_cases i
      · simpa using lt_of_le_of_ne hx hc.1
      · simpa using lt_of_le_of_ne hy hc.2
    linarith
  · intro h
    refine le_antisymm (norm_vec2_le hx hy) ?_
    rcases h with h | h
    · have := norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 0
      simp only [Matrix.cons_val_zero, Real.norm_eq_abs] at this
      linarith
    · have := norm_le_pi_norm (![x, y] : Fin 2 → ℝ) 1
      simp at this
      linarith

theorem c1_diskOneHomeomorph_symm (y : Icc (-1 : ℝ) 1) :
    c1 (diskOneHomeomorph.{u}.symm y) = y := c1_dmk1 _ y.2

/-- A coordinate of a point of the closed unit ball of the sup norm. -/
def ballCoord (i : Fin 2) (v : Metric.closedBall (0 : Fin 2 → ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨v.1 i, abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
    ((norm_le_pi_norm v.1 i).trans (mem_closedBall_zero_iff.1 v.2)))⟩

theorem continuous_ballCoord (i : Fin 2) : Continuous (ballCoord i) :=
  Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

/-- The square `𝔻 1 × 𝔻 1` as the closed unit ball of the sup norm. -/
def squareBall : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 ≃ₜ Metric.closedBall (0 : Fin 2 → ℝ) 1 where
  toFun p := ⟨![c1 p.1, c1 p.2], mem_closedBall_zero_iff.2 (norm_vec2_le (abs_c1_le _)
    (abs_c1_le _))⟩
  invFun v := (diskOneHomeomorph.symm (ballCoord 0 v), diskOneHomeomorph.symm (ballCoord 1 v))
  left_inv p := Prod.ext (c1_injective (by simp [c1_diskOneHomeomorph_symm, ballCoord]))
    (c1_injective (by simp [c1_diskOneHomeomorph_symm, ballCoord]))
  right_inv v := Subtype.ext (by
    ext i; fin_cases i <;> simp [c1_diskOneHomeomorph_symm, ballCoord])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · exact (continuous_c1.{u}.comp
        (continuous_fst (X := TopCat.disk.{u} 1) (Y := TopCat.disk.{u} 1)) :)
    · exact (continuous_c1.{u}.comp
        (continuous_snd (X := TopCat.disk.{u} 1) (Y := TopCat.disk.{u} 1)) :)
  continuous_invFun :=
    (diskOneHomeomorph.symm.continuous.comp (continuous_ballCoord 0)).prodMk
      (diskOneHomeomorph.symm.continuous.comp (continuous_ballCoord 1))

/-- **The square as the closed disc**, through TauCeti's radial homeomorphism. -/
def squareDisk : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 ≃ₜ Disk :=
  squareBall.trans ((TauCeti.diskHomeomorphClosedBall.{u} 2).symm.trans diskTwo.symm)

theorem norm_squareDisk (p : TopCat.disk.{u} 1 × TopCat.disk.{u} 1) :
    ‖(squareDisk p : ℂ)‖ = 1 ↔ |c1 p.1| = 1 ∨ |c1 p.2| = 1 := by
  set z := (TauCeti.diskHomeomorphClosedBall.{u} 2).symm (squareBall p) with hz
  have h1 : (squareDisk p : Disk) = diskTwo.symm z := rfl
  have h2 : ‖(squareDisk p : ℂ)‖ = ‖dvec z‖ := by
    rw [h1, ← norm_dvec_diskTwo, Homeomorph.apply_symm_apply]
  rw [h2, ← mem_range_incl_iff, ← TauCeti.norm_diskHomeomorphClosedBall_eq_one_iff, hz,
    Homeomorph.apply_symm_apply]
  exact norm_vec2_eq_one (abs_c1_le _) (abs_c1_le _)

/-! ### The boundary of the square and the circle -/

/-- The data of the boundary map: the parametrizations `a` (increasing) and `b` (decreasing) of
the two attached sides by the `p` and `q` edges they run through. -/
structure SqData (p q : ℕ) (a b : ℝ → ℝ) : Prop where
  hp : 1 ≤ p
  hq : 1 ≤ q
  ha : ContinuousOn a (Icc (-1) 1)
  ham : StrictMonoOn a (Icc (-1) 1)
  ha0 : a (-1) = 0
  ha1 : a 1 = p
  hb : ContinuousOn b (Icc (-1) 1)
  hba : StrictAntiOn b (Icc (-1) 1)
  hb0 : b 1 = 0
  hb1 : b (-1) = q

namespace SqData

variable {p q : ℕ} {a b : ℝ → ℝ} (S : SqData p q a b)
include S

omit S in
theorem m1' : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
omit S in
theorem p1' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩

theorem a_ge {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ a y := by
  rcases hy.1.lt_or_eq with h | h
  · rw [← S.ha0]; exact (S.ham m1' hy h).le
  · rw [← h, S.ha0]

theorem a_le {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : a y ≤ p := by
  rcases hy.2.lt_or_eq with h | h
  · rw [← S.ha1]; exact (S.ham hy p1' h).le
  · rw [h, S.ha1]

theorem a_lt {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (h : y < 1) : a y < p := by
  rw [← S.ha1]; exact S.ham hy p1' h

theorem b_ge {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : 0 ≤ b y := by
  rcases hy.2.lt_or_eq with h | h
  · rw [← S.hb0]; exact (S.hba hy p1' h).le
  · rw [h, S.hb0]

theorem b_pos {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (h : y < 1) : 0 < b y := by
  rw [← S.hb0]; exact S.hba hy p1' h

theorem b_le {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : b y ≤ q := by
  rcases hy.1.lt_or_eq with h | h
  · rw [← S.hb1]; exact (S.hba m1' hy h).le
  · rw [← h, S.hb1]

end SqData

/-- The angle, in units of edges, of a boundary point `(x, y)` of the square. -/
def sqAngle (p q : ℕ) (a b : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = 1 then a y else if y = 1 then p + (1 - x) / 2 else if x = -1 then p + 1 + b y
  else p + q + 1 + (x + 1) / 2

theorem sqAngle_cases {p q : ℕ} {a b : ℝ → ℝ} {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hbd : |x| = 1 ∨ |y| = 1) :
    (x = 1 ∧ sqAngle p q a b x y = a y) ∨
      (x < 1 ∧ y = 1 ∧ sqAngle p q a b x y = p + (1 - x) / 2) ∨
      (x = -1 ∧ y < 1 ∧ sqAngle p q a b x y = p + 1 + b y) ∨
      (-1 < x ∧ x < 1 ∧ y = -1 ∧ sqAngle p q a b x y = p + q + 1 + (x + 1) / 2) := by
  unfold sqAngle
  by_cases h1 : x = 1
  · exact Or.inl ⟨h1, by simp [h1]⟩
  have hx1 : x < 1 := lt_of_le_of_ne hx.2 h1
  by_cases h2 : y = 1
  · exact Or.inr (Or.inl ⟨hx1, h2, by simp [h1, h2]⟩)
  have hy1 : y < 1 := lt_of_le_of_ne hy.2 h2
  by_cases h3 : x = -1
  · refine Or.inr (Or.inr (Or.inl ⟨h3, hy1, ?_⟩))
    simp only [h1, h2, ↓reduceIte]
    simp [h3]
  have hx2 : -1 < x := lt_of_le_of_ne hx.1 (Ne.symm h3)
  have hy2 : y = -1 := by
    rcases hbd with h | h
    · rcases abs_eq (zero_le_one) |>.1 h with h' | h' <;> contradiction
    · rcases abs_eq (zero_le_one) |>.1 h with h' | h'
      · contradiction
      · exact h'
  exact Or.inr (Or.inr (Or.inr ⟨hx2, hx1, hy2, by simp [h1, h2, h3]⟩))

/-- The boundary of the square. -/
def SqB : Type u := {w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 // |c1 w.1| = 1 ∨ |c1 w.2| = 1}

instance : TopologicalSpace SqB.{u} := inferInstanceAs (TopologicalSpace (Subtype _))

theorem isClosed_sqB : IsClosed {w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 |
    |c1 w.1| = 1 ∨ |c1 w.2| = 1} :=
  (isClosed_eq (continuous_abs.comp (continuous_c1.comp continuous_fst)) continuous_const).union
    (isClosed_eq (continuous_abs.comp (continuous_c1.comp continuous_snd)) continuous_const)

instance : CompactSpace SqB.{u} := isCompact_iff_compactSpace.1 isClosed_sqB.isCompact

instance : T2Space SqB.{u} := inferInstanceAs (T2Space (Subtype _))

namespace SqData

variable {p q : ℕ} {a b : ℝ → ℝ} (S : SqData p q a b)
include S

/-- The four sides of the square, with the ranges of the angle. -/
theorem sqAngle_region {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hbd : |x| = 1 ∨ |y| = 1) :
    (x = 1 ∧ sqAngle p q a b x y = a y ∧ 0 ≤ sqAngle p q a b x y ∧ sqAngle p q a b x y ≤ p) ∨
      (x < 1 ∧ y = 1 ∧ sqAngle p q a b x y = p + (1 - x) / 2 ∧ p < sqAngle p q a b x y ∧
        sqAngle p q a b x y ≤ p + 1) ∨
      (x = -1 ∧ y < 1 ∧ sqAngle p q a b x y = p + 1 + b y ∧ p + 1 < sqAngle p q a b x y ∧
        sqAngle p q a b x y ≤ p + 1 + q) ∨
      (-1 < x ∧ x < 1 ∧ y = -1 ∧ sqAngle p q a b x y = p + q + 1 + (x + 1) / 2 ∧
        p + q + 1 < sqAngle p q a b x y ∧ sqAngle p q a b x y < p + q + 2) := by
  rcases sqAngle_cases hx hy hbd with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h1, h2, by rw [h2]; exact S.a_ge hy, by rw [h2]; exact S.a_le hy⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3, by rw [h3]; linarith, by rw [h3]; linarith [hx.1]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, by rw [h3]; linarith [S.b_pos hy h2],
      by rw [h3]; linarith [S.b_le hy]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, by rw [h4]; linarith, by rw [h4]; linarith⟩))

theorem sqAngle_inj {x y x' y' : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hbd : |x| = 1 ∨ |y| = 1) (hx' : x' ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1)
    (hbd' : |x'| = 1 ∨ |y'| = 1) (h : sqAngle p q a b x y = sqAngle p q a b x' y') :
    x = x' ∧ y = y' := by
  have hq := S.hq
  rcases S.sqAngle_region hx hy hbd with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4, a5⟩ |
    ⟨a1, a2, a3, a4, a5⟩ | ⟨a1, a2, a3, a4, a5, a6⟩ <;>
  rcases S.sqAngle_region hx' hy' hbd' with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4, b5⟩ |
    ⟨b1, b2, b3, b4, b5⟩ | ⟨b1, b2, b3, b4, b5, b6⟩
  all_goals try (exfalso; linarith)
  · refine ⟨a1.trans b1.symm, S.ham.injOn hy hy' ?_⟩
    rw [← a2, ← b2, h]
  · refine ⟨by rw [a3, b3] at h; linarith, a2.trans b2.symm⟩
  · refine ⟨a1.trans b1.symm, S.hba.injOn hy hy' ?_⟩
    rw [a3, b3] at h; linarith
  · refine ⟨by rw [a4, b4] at h; linarith, a3.trans b3.symm⟩

theorem sqAngle_lt {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hbd : |x| = 1 ∨ |y| = 1) :
    0 ≤ sqAngle p q a b x y ∧ sqAngle p q a b x y < ((p + q + 2 : ℕ) : ℝ) := by
  have hp := S.hp
  push_cast
  rcases S.sqAngle_region hx hy hbd with ⟨-, -, h3, h4⟩ | ⟨-, -, -, h4, h5⟩ |
    ⟨-, -, -, h4, h5⟩ | ⟨-, -, -, -, h5, h6⟩ <;> constructor <;> linarith

/-- Every angle is attained on the boundary of the square. -/
theorem exists_sqAngle {T : ℝ} (hT : T ∈ Ico (0 : ℝ) ((p + q + 2 : ℕ) : ℝ)) :
    ∃ x y, x ∈ Icc (-1 : ℝ) 1 ∧ y ∈ Icc (-1 : ℝ) 1 ∧ (|x| = 1 ∨ |y| = 1) ∧
      sqAngle p q a b x y = T := by
  push_cast at hT
  by_cases h1 : T ≤ p
  · obtain ⟨y, hy, hay⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) S.ha
      (by rw [S.ha0, S.ha1]; exact ⟨hT.1, h1⟩)
    exact ⟨1, y, p1', hy, Or.inl (by norm_num), by simp [sqAngle, hay]⟩
  push Not at h1
  by_cases h2 : T ≤ p + 1
  · refine ⟨1 - 2 * (T - p), 1, ⟨by linarith, by linarith⟩, p1', Or.inr (by norm_num), ?_⟩
    have : (1 - 2 * (T - p) : ℝ) ≠ 1 := by intro h; linarith
    simp only [sqAngle, this, ↓reduceIte]
    ring
  push Not at h2
  by_cases h3 : T ≤ p + 1 + q
  · obtain ⟨y, hy, hby⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 1) S.hb
      (show T - (p + 1) ∈ Icc (b 1) (b (-1)) by
        rw [S.hb0, S.hb1]; exact ⟨by linarith, by linarith⟩)
    have hy1 : y ≠ 1 := by
      intro h; rw [h, S.hb0] at hby; linarith
    refine ⟨-1, y, m1', hy, Or.inl (by norm_num), ?_⟩
    simp only [sqAngle, hy1, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]
    simp only [hby]
    ring
  push Not at h3
  refine ⟨2 * (T - (p + q + 1)) - 1, -1, ⟨by linarith, by linarith [hT.2]⟩, m1',
    Or.inr (by norm_num), ?_⟩
  have h4 : (2 * (T - (p + q + 1)) - 1 : ℝ) ≠ 1 := by intro h; linarith [hT.2]
  have h5 : (2 * (T - (p + q + 1)) - 1 : ℝ) ≠ -1 := by intro h; linarith
  simp only [sqAngle, h4, h5, ↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num]
  ring

end SqData

/-- The boundary of the square onto the circle, through the angle. -/
def kappa (p q : ℕ) (a b : ℝ → ℝ) (v : SqB.{u}) : S1 :=
  circS (sqAngle p q a b (c1 v.1.1) (c1 v.1.2) / ((p + q + 2 : ℕ) : ℝ))

theorem circS_div_inj {m A A' : ℝ} (hm : 0 < m) (hA : A ∈ Ico 0 m) (hA' : A' ∈ Ico 0 m)
    (h : circS (A / m) = circS (A' / m)) : A = A' := by
  obtain ⟨k, hk⟩ := circS_eq_circS_iff.1 h
  have h1 : A = A' + k * m := by
    field_simp at hk; linarith
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc; push Not at hc; nlinarith [hA.2, hA'.1]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc; push Not at hc; nlinarith [hA.1, hA'.2]
  have : k = 0 := by
    have a1 : k < (1 : ℤ) := by exact_mod_cast hk1
    have a2 : (-1 : ℤ) < k := by exact_mod_cast hk2
    omega
  rw [h1, this]; simp

theorem circS_div_eq {m A T : ℝ} (hm : 0 < m) (hA : A ∈ Ico 0 m) (hT : T ∈ Icc 0 m)
    (h : circS (A / m) = circS (T / m)) : A = T ∨ (T = m ∧ A = 0) := by
  rcases hT.2.lt_or_eq with hT2 | hT2
  · exact Or.inl (circS_div_inj hm hA ⟨hT.1, hT2⟩ h)
  · refine Or.inr ⟨hT2, circS_div_inj hm hA ⟨le_rfl, hm⟩ ?_⟩
    rw [h, hT2, div_self hm.ne', zero_div]
    simpa using circS_add_int 0 1

namespace SqData

variable {p q : ℕ} {a b : ℝ → ℝ} (S : SqData p q a b)
include S

theorem sqAngle_top (x : ℝ) : sqAngle p q a b x 1 = p + (1 - x) / 2 := by
  unfold sqAngle
  by_cases h1 : x = 1
  · simp [h1, S.ha1]
  · simp [h1]

theorem sqAngle_left (y : ℝ) : sqAngle p q a b (-1) y = p + 1 + b y := by
  unfold sqAngle
  by_cases h2 : y = 1
  · norm_num [h2, S.hb0]
  · norm_num [h2]

theorem sqAngle_bot {x : ℝ} (hx : x ≠ 1) : sqAngle p q a b x (-1) = p + q + 1 + (x + 1) / 2 := by
  unfold sqAngle
  by_cases h3 : x = -1
  · norm_num [h3, S.hb1]; ring
  · norm_num [hx, h3]

theorem sqAngle_one_bot : sqAngle p q a b 1 (-1) = 0 := by
  simp [sqAngle, S.ha0]

theorem continuous_kappa : Continuous (kappa.{u} p q a b) := by
  set m : ℝ := ((p + q + 2 : ℕ) : ℝ) with hm
  let F : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 → S1 := fun w =>
    circS (sqAngle p q a b (c1 w.1) (c1 w.2) / m)
  have c1f : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 => c1 w.1 :=
    continuous_c1.comp continuous_fst
  have c1s : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 => c1 w.2 :=
    continuous_c1.comp continuous_snd
  have ca : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 => a (c1 w.2) :=
    S.ha.comp_continuous c1s fun w => c1_mem _
  have cb : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 => b (c1 w.2) :=
    S.hb.comp_continuous c1s fun w => c1_mem _
  have hR : ContinuousOn F {w | c1 w.1 = 1} := by
    have g : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 => a (c1 w.2) / m :=
      ca.div_const m
    refine (continuous_circS.comp g).continuousOn.congr fun w hw => ?_
    have hw' : c1 w.1 = 1 := hw
    simp only [F, sqAngle, hw', ↓reduceIte, comp_apply]
  have hT : ContinuousOn F {w | c1 w.2 = 1} := by
    have g : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 =>
        ((p : ℝ) + (1 - c1 w.1) / 2) / m :=
      (continuous_const.add ((continuous_const.sub c1f).div_const 2)).div_const m
    refine (continuous_circS.comp g).continuousOn.congr fun w hw => ?_
    simp only [F, comp_apply]
    rw [show c1 w.2 = 1 from hw, S.sqAngle_top]
  have hL : ContinuousOn F {w | c1 w.1 = -1} := by
    have g : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 =>
        ((p : ℝ) + 1 + b (c1 w.2)) / m :=
      (continuous_const.add cb).div_const m
    refine (continuous_circS.comp g).continuousOn.congr fun w hw => ?_
    simp only [F, comp_apply]
    rw [show c1 w.1 = -1 from hw, S.sqAngle_left]
  have hB : ContinuousOn F {w | c1 w.2 = -1} := by
    have g : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 =>
        ((p : ℝ) + q + 1 + (c1 w.1 + 1) / 2) / m :=
      (continuous_const.add ((c1f.add continuous_const).div_const 2)).div_const m
    refine (continuous_circS.comp g).continuousOn.congr fun w hw => ?_
    simp only [F, comp_apply]
    rw [show c1 w.2 = -1 from hw]
    by_cases h1 : c1 w.1 = 1
    · rw [h1, S.sqAngle_one_bot, zero_div]
      have hm0 : m ≠ 0 := by rw [hm]; positivity
      have : ((p : ℝ) + q + 1 + (1 + 1) / 2) / m = 0 + ((1 : ℤ) : ℝ) := by
        rw [hm]; push_cast; field_simp; ring
      rw [this, circS_add_int]
    · rw [S.sqAngle_bot h1]
  have hcl : ∀ (g : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 → ℝ), Continuous g → ∀ c : ℝ,
      IsClosed {w | g w = c} := fun g hg c => isClosed_eq hg continuous_const
  have hall := ((hR.union_of_isClosed hT (hcl _ c1f 1) (hcl _ c1s 1)).union_of_isClosed hL
    ((hcl _ c1f 1).union (hcl _ c1s 1)) (hcl _ c1f (-1))).union_of_isClosed hB
    (((hcl _ c1f 1).union (hcl _ c1s 1)).union (hcl _ c1f (-1))) (hcl _ c1s (-1))
  have hset : {w : TopCat.disk.{u} 1 × TopCat.disk.{u} 1 | |c1 w.1| = 1 ∨ |c1 w.2| = 1} =
      {w | c1 w.1 = 1} ∪ {w | c1 w.2 = 1} ∪ {w | c1 w.1 = -1} ∪ {w | c1 w.2 = -1} := by
    ext w
    simp only [mem_ofPred_eq, mem_union, abs_eq zero_le_one]
    tauto
  rw [← hset] at hall
  exact hall.domRestrict

theorem kappa_bijective : Bijective (kappa.{u} p q a b) := by
  have hm : (0 : ℝ) < ((p + q + 2 : ℕ) : ℝ) := by positivity
  constructor
  · intro v v' h
    have hA := S.sqAngle_lt (c1_mem v.1.1) (c1_mem v.1.2) v.2
    have hA' := S.sqAngle_lt (c1_mem v'.1.1) (c1_mem v'.1.2) v'.2
    have h1 := circS_div_inj hm ⟨hA.1, hA.2⟩ ⟨hA'.1, hA'.2⟩ h
    obtain ⟨h2, h3⟩ := S.sqAngle_inj (c1_mem _) (c1_mem _) v.2 (c1_mem _) (c1_mem _) v'.2 h1
    exact Subtype.ext (Prod.ext (c1_injective h2) (c1_injective h3))
  · intro z
    set t := Int.fract (angleFrom 0 z) with ht
    have hz : circS t = z := by
      rw [ht, ← circS_add_int (Int.fract _) ⌊angleFrom 0 z⌋, Int.fract_add_floor]
      exact Subtype.ext (circ_angleFrom 0 (norm_coe_S1 z))
    have hT : ((p + q + 2 : ℕ) : ℝ) * t ∈ Ico (0 : ℝ) ((p + q + 2 : ℕ) : ℝ) :=
      ⟨mul_nonneg hm.le (Int.fract_nonneg _), by
        nth_rw 2 [← mul_one ((p + q + 2 : ℕ) : ℝ)]
        exact mul_lt_mul_of_pos_left (Int.fract_lt_one _) hm⟩
    obtain ⟨x, y, hx, hy, hbd, hxy⟩ := S.exists_sqAngle hT
    refine ⟨⟨(dmk1 x hx, dmk1 y hy), by simpa using hbd⟩, ?_⟩
    simp only [kappa, c1_dmk1, hxy]
    rw [← hz, mul_div_cancel_left₀ _ hm.ne']

end SqData

/-- The boundary of the square onto the circle, through `squareDisk`. -/
def sqBoundary (v : SqB.{u}) : S1 :=
  ⟨squareDisk v.1, mem_sphere_zero_iff_norm.2 ((norm_squareDisk v.1).2 v.2)⟩

theorem bijective_sqBoundary : Bijective sqBoundary.{u} := by
  constructor
  · intro v v' h
    have h' : ((squareDisk v.1 : Disk) : ℂ) = squareDisk v'.1 :=
      congrArg (fun w : S1 => (w : ℂ)) h
    exact Subtype.ext (squareDisk.injective (Subtype.ext h'))
  · intro z
    refine ⟨⟨squareDisk.symm z.toDisk, (norm_squareDisk _).1 (by
      rw [Homeomorph.apply_symm_apply]; exact norm_coe_S1 z)⟩, Subtype.ext ?_⟩
    change ((squareDisk (squareDisk.symm z.toDisk) : Disk) : ℂ) = z
    rw [Homeomorph.apply_symm_apply]; rfl

/-- `sqBoundary` as a homeomorphism. -/
def sqBoundaryHomeo : SqB.{u} ≃ₜ S1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_sqBoundary)
    (Continuous.subtype_mk (continuous_subtype_val.comp (squareDisk.continuous.comp
      continuous_subtype_val)) _)

namespace SqData

variable {p q : ℕ} {a b : ℝ → ℝ} (S : SqData p q a b)
include S

/-- `kappa` as a homeomorphism. -/
def kappaHomeo : SqB.{u} ≃ₜ S1 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ S.kappa_bijective)
    S.continuous_kappa

/-- **The `1`-handle as the closed disc with `p + q + 2` edges.** -/
theorem exists_squareHomeomorph :
    ∃ H : Disk ≃ₜ (TopCat.disk.{u} 1 × TopCat.disk.{u} 1),
      (∀ z : Disk, ‖(z : ℂ)‖ = 1 ↔ (|c1 (H z).1| = 1 ∨ |c1 (H z).2| = 1)) ∧
      (∀ l < p, ∀ τ ∈ Icc (0 : ℝ) 1, c1 (H (edgeDisk (p + q + 2) l τ)).1 = 1 ∧
        a (c1 (H (edgeDisk (p + q + 2) l τ)).2) = l + τ) ∧
      (∀ l < q, ∀ τ ∈ Icc (0 : ℝ) 1, c1 (H (edgeDisk (p + q + 2) (p + 1 + l) τ)).1 = -1 ∧
        b (c1 (H (edgeDisk (p + q + 2) (p + 1 + l) τ)).2) = l + τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, c1 (H (edgeDisk (p + q + 2) p τ)).1 = 1 - 2 * τ ∧
        c1 (H (edgeDisk (p + q + 2) p τ)).2 = 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, c1 (H (edgeDisk (p + q + 2) (p + q + 1) τ)).1 = 2 * τ - 1 ∧
        c1 (H (edgeDisk (p + q + 2) (p + q + 1) τ)).2 = -1) := by
  have hp := S.hp
  have hq := S.hq
  have hm : (0 : ℝ) < ((p + q + 2 : ℕ) : ℝ) := by positivity
  let ψ : S1 ≃ₜ S1 := S.kappaHomeo.symm.trans sqBoundaryHomeo
  let H : Disk ≃ₜ (TopCat.disk.{u} 1 × TopCat.disk.{u} 1) :=
    (coneHomeomorph ψ).trans squareDisk.symm
  have hsq : ∀ z, squareDisk (H z) = coneHomeomorph ψ z := fun z => by
    simp [H]
  have hnorm : ∀ z : Disk, ‖(z : ℂ)‖ = 1 ↔ (|c1 (H z).1| = 1 ∨ |c1 (H z).2| = 1) := fun z => by
    rw [← norm_squareDisk, hsq, norm_coneHomeomorph]
  have hH : ∀ (z : Disk) (hz : ‖(z : ℂ)‖ = 1),
      H z = (S.kappaHomeo.symm ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).1 := fun z hz => by
    apply squareDisk.injective
    rw [hsq]
    apply Subtype.ext
    rw [coneHomeomorph_of_norm ψ z hz]
    rfl
  have hkap : ∀ u, kappa p q a b (S.kappaHomeo.symm u) = u := fun u =>
    S.kappaHomeo.apply_symm_apply u
  -- the angle of the image of an edge point
  have hangle : ∀ l < p + q + 2, ∀ τ ∈ Icc (0 : ℝ) 1,
      sqAngle p q a b (c1 (H (edgeDisk (p + q + 2) l τ)).1)
          (c1 (H (edgeDisk (p + q + 2) l τ)).2) = l + τ ∨
        ((l : ℝ) + τ = (p + q + 2 : ℕ) ∧ sqAngle p q a b (c1 (H (edgeDisk (p + q + 2) l τ)).1)
          (c1 (H (edgeDisk (p + q + 2) l τ)).2) = 0) := by
    intro l hl τ hτ
    have hz := norm_edgeDisk (p + q + 2) l τ
    have h1 := congrArg Subtype.val (hkap ⟨_, mem_sphere_zero_iff_norm.2 hz⟩)
    simp only [kappa, coe_circS] at h1
    rw [← hH _ hz, coe_edgeDisk] at h1
    have h2 : circS (sqAngle p q a b (c1 (H (edgeDisk (p + q + 2) l τ)).1)
        (c1 (H (edgeDisk (p + q + 2) l τ)).2) / ((p + q + 2 : ℕ) : ℝ)) =
        circS ((l + τ) / ((p + q + 2 : ℕ) : ℝ)) := Subtype.ext h1
    have hA := S.sqAngle_lt (c1_mem (H (edgeDisk (p + q + 2) l τ)).1)
      (c1_mem (H (edgeDisk (p + q + 2) l τ)).2) ((hnorm _).1 hz)
    have hl' : (l : ℝ) + 1 ≤ ((p + q + 2 : ℕ) : ℝ) := by exact_mod_cast hl
    exact circS_div_eq hm ⟨hA.1, hA.2⟩ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ h2
  refine ⟨H, hnorm, ?_, ?_, ?_, ?_⟩
  · intro l hl τ hτ
    have hbd := (hnorm _).1 (norm_edgeDisk (p + q + 2) l τ)
    have hl' : (l : ℝ) + 1 ≤ p := by exact_mod_cast hl
    rcases hangle l (by omega) τ hτ with hA | ⟨hA, -⟩
    · rcases S.sqAngle_region (c1_mem _) (c1_mem _) hbd with ⟨b1, b2, -, -⟩ |
        ⟨-, -, -, b4, -⟩ | ⟨-, -, -, b4, -⟩ | ⟨-, -, -, -, b5, -⟩
      · exact ⟨b1, by rw [← b2, hA]⟩
      all_goals exfalso; push_cast at *; linarith [hτ.2]
    · push_cast at hA; linarith [hτ.2]
  · intro l hl τ hτ
    have hbd := (hnorm _).1 (norm_edgeDisk (p + q + 2) (p + 1 + l) τ)
    have hl' : (l : ℝ) + 1 ≤ q := by exact_mod_cast hl
    rcases hangle (p + 1 + l) (by omega) τ hτ with hA | ⟨hA, -⟩
    · push_cast at hA
      rcases S.sqAngle_region (c1_mem _) (c1_mem _) hbd with ⟨-, -, -, b4⟩ |
        ⟨b1, b2, b3, -, b5⟩ | ⟨b1, -, b3, -, -⟩ | ⟨-, -, -, -, b5, -⟩
      · exfalso; linarith [hτ.1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      · have hl0 : (l : ℝ) + τ = 0 := by linarith [hτ.1, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
        refine ⟨by rw [b3] at hA; linarith, ?_⟩
        rw [b2, S.hb0, hl0]
      · refine ⟨b1, ?_⟩
        rw [b3] at hA; linarith
      · exfalso; linarith [hτ.2]
    · push_cast at hA; linarith [hτ.2]
  · intro τ hτ
    have hbd := (hnorm _).1 (norm_edgeDisk (p + q + 2) p τ)
    rcases hangle p (by omega) τ hτ with hA | ⟨hA, -⟩
    · rcases S.sqAngle_region (c1_mem _) (c1_mem _) hbd with ⟨b1, b2, -, b4⟩ |
        ⟨-, b2, b3, -, -⟩ | ⟨-, -, -, b4, -⟩ | ⟨-, -, -, -, b5, -⟩
      · have hτ0 : τ = 0 := by linarith [hτ.1]
        have hy : c1 (H (edgeDisk (p + q + 2) p τ)).2 = 1 :=
          S.ham.injOn (c1_mem _) SqData.p1' (by rw [← b2, hA, S.ha1, hτ0, add_zero])
        exact ⟨by rw [b1, hτ0]; ring, hy⟩
      · exact ⟨by rw [b3] at hA; linarith, b2⟩
      all_goals exfalso; linarith [hτ.2]
    · push_cast at hA; linarith [hτ.2]
  · intro τ hτ
    have hbd := (hnorm _).1 (norm_edgeDisk (p + q + 2) (p + q + 1) τ)
    rcases hangle (p + q + 1) (by omega) τ hτ with hA | ⟨hA, hA0⟩
    · push_cast at hA
      rcases S.sqAngle_region (c1_mem _) (c1_mem _) hbd with ⟨-, -, -, b4⟩ |
        ⟨-, -, -, -, b5⟩ | ⟨b1, -, b3, -, -⟩ | ⟨-, -, b3, b4, -, -⟩
      · exfalso; linarith [hτ.1]
      · exfalso; linarith [hτ.1, (show (1 : ℝ) ≤ q by exact_mod_cast hq)]
      · have hτ0 : τ = 0 := by linarith [hτ.1, S.b_le (c1_mem (H (edgeDisk (p + q + 2)
          (p + q + 1) τ)).2)]
        subst hτ0
        have hy : c1 (H (edgeDisk (p + q + 2) (p + q + 1) 0)).2 = -1 := by
          apply S.hba.injOn (c1_mem _) SqData.m1'
          rw [S.hb1]; rw [b3] at hA; linarith
        exact ⟨by rw [b1]; ring, hy⟩
      · exact ⟨by rw [b4] at hA; linarith, b3⟩
    · rcases S.sqAngle_region (c1_mem _) (c1_mem _) hbd with ⟨b1, b2, -, -⟩ |
        ⟨-, -, -, b4, -⟩ | ⟨-, -, -, b4, -⟩ | ⟨-, -, -, -, b5, -⟩
      · have hτ1 : τ = 1 := by push_cast at hA; linarith
        have hy : c1 (H (edgeDisk (p + q + 2) (p + q + 1) τ)).2 = -1 :=
          S.ham.injOn (c1_mem _) SqData.m1' (by rw [← b2, hA0, S.ha0])
        exact ⟨by rw [b1, hτ1]; ring, hy⟩
      all_goals exfalso; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

end SqData

end TopComb.Surface
