import SphericalRips.RipsSpecCertData

/-!
# Soundness of the interval certificate of Appendix A

`NormConfig g a chart sg t y` says that `y` is a configuration for the program `g` in normal form:
unit vectors, distinct, all pairs in `[-a, β(a)]`, the edges of the graph tight, the apex at the
north pole, the first ring path starting at azimuth `0` and turning in the positive direction,
and, for a second ring path, starting at the point of parameter `t` of the chart `chart = ±1`
and turning in the direction `sg = ±1`.

`safe_of_checkC`: if a certificate checks for a box, no configuration in normal form has its
parameters in the box (`Safe`). The proof follows the construction: ring paths are determined by
their first two points (`ring_tight`), reflections by the two tight neighbours (`refl_eq`), and
every interval operation encloses its real value (`RipsSpecIval`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips.Ival

open Iv

/-! ## Real ring points and rotations -/

/-- The ring point with cosine and sine `v` on the tight circle of the north pole. -/
def ringV (a : ℝ) (v : ℝ × ℝ) : Eu 3 := !₂[sR a * v.1, sR a * v.2, -a]

/-- The rotation by the ring step, in the direction `sg`. -/
def rotR (a : ℝ) (sg : ℤ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * cR a - v.2 * snR a * sg, v.2 * cR a + v.1 * snR a * sg)

/-- The chart `t ↦ chart · ((1-t²)/(1+t²), 2t/(1+t²))`. -/
def chartR (t : ℝ) (chart : ℤ) : ℝ × ℝ :=
  ((1 - t ^ 2) * chart / (1 + t ^ 2), t * (2 * chart) / (1 + t ^ 2))

section Band

variable {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2)
include ha0 ha1

theorem sR_pos : 0 < sR a := Real.sqrt_pos.mpr (by nlinarith)

theorem sR_sq : sR a ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)

theorem cR_sq_lt : cR a ^ 2 < 1 := by
  unfold cR
  rw [div_pow, div_lt_one (by nlinarith)]; nlinarith

theorem snR_pos : 0 < snR a := Real.sqrt_pos.mpr (by linarith [cR_sq_lt ha0 ha1])

theorem snR_sq : snR a ^ 2 = 1 - cR a ^ 2 := Real.sq_sqrt (by linarith [cR_sq_lt ha0 ha1])

theorem sR_sq_cR : sR a ^ 2 * cR a = -a * (1 + a) := by
  have : (1 : ℝ) - a ≠ 0 := by linarith
  rw [sR_sq ha0 ha1, cR]; field_simp; ring

end Band

theorem rotR_inv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    (v : ℝ × ℝ) : rotR a (-sg) (rotR a sg v) = v := by
  have h := snR_sq ha0 ha1
  have hs : ((sg : ℝ)) ^ 2 = 1 := by rcases hsg with h | h <;> simp [h]
  unfold rotR
  ext
  · simp only; push_cast; linear_combination v.1 * (snR a ^ 2 * hs + h)
  · simp only; push_cast; linear_combination v.2 * (snR a ^ 2 * hs + h)

theorem rotR_unit (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1 / 2) {sg : ℤ} (hsg : sg = 1 ∨ sg = -1)
    {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 = 1) :
    (rotR a sg v).1 ^ 2 + (rotR a sg v).2 ^ 2 = 1 := by
  have h := snR_sq ha0 ha1
  have hs : ((sg : ℝ)) ^ 2 = 1 := by rcases hsg with h | h <;> simp [h]
  unfold rotR; simp only
  linear_combination (cR a ^ 2 + snR a ^ 2 * sg ^ 2) * hv + h + snR a ^ 2 * hs

theorem ringV_apply0 (a : ℝ) (v : ℝ × ℝ) : ringV a v 0 = sR a * v.1 := rfl
theorem ringV_apply1 (a : ℝ) (v : ℝ × ℝ) : ringV a v 1 = sR a * v.2 := rfl
theorem ringV_apply2 (a : ℝ) (v : ℝ × ℝ) : ringV a v 2 = -a := rfl

theorem norm_ringV {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) {v : ℝ × ℝ}
    (hv : v.1 ^ 2 + v.2 ^ 2 = 1) : ‖ringV a v‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [norm_sq_eu3, ringV_apply0, ringV_apply1, ringV_apply2]
  have := sR_sq ha0 ha1
  linear_combination sR a ^ 2 * hv + this

theorem inner_zN_ringV (a : ℝ) (v : ℝ × ℝ) : ⟪ringV a v, zN⟫ = -a := by
  rw [inner_coords]; simp [ringV_apply2]

/-- **Ring step**: a unit vector tight to the north pole and to the ring point `v` is one of the
two ring points `rotR a (±1) v`. -/
theorem ring_tight {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 2) {w : Eu 3} (hw : ‖w‖ = 1)
    (hz : ⟪w, zN⟫ = -a) {v : ℝ × ℝ} (hv : v.1 ^ 2 + v.2 ^ 2 = 1)
    (ht : ⟪w, ringV a v⟫ = -a) :
    w = ringV a (rotR a 1 v) ∨ w = ringV a (rotR a (-1) v) := by
  have hs0 := sR_pos ha0 ha1
  have hs2 := sR_sq ha0 ha1
  have hsc := sR_sq_cR ha0 ha1
  have hsn2 := snR_sq ha0 ha1
  have hsn0 := snR_pos ha0 ha1
  rw [inner_coords] at hz ht
  simp only [zN_apply0, zN_apply1, zN_apply2, ringV_apply0, ringV_apply1, ringV_apply2] at hz ht
  have h2 : w 2 = -a := by linarith
  have hn := norm_sq_eu3 w
  rw [hw, h2] at hn
  set X := w 0 * v.1 + w 1 * v.2 with hX
  set Y := -w 0 * v.2 + w 1 * v.1 with hY
  have hXv : X = sR a * cR a := by
    have : sR a * X = sR a * (sR a * cR a) := by rw [hX]; nlinarith
    exact mul_left_cancel₀ hs0.ne' this
  have hXY : X ^ 2 + Y ^ 2 = sR a ^ 2 := by
    rw [hX, hY]; linear_combination (w 0 ^ 2 + w 1 ^ 2) * hv - hn - hs2
  have hY2 : Y ^ 2 = (sR a * snR a) ^ 2 := by
    rw [hXv] at hXY; linear_combination hXY - sR a ^ 2 * hsn2
  have hw0 : w 0 = X * v.1 - Y * v.2 := by
    rw [hX, hY]; linear_combination (-(w 0)) * hv
  have hw1 : w 1 = X * v.2 + Y * v.1 := by
    rw [hX, hY]; linear_combination (-(w 1)) * hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hY2 with hYv | hYv
  · left
    refine eu3_ext ?_ ?_ ?_
    · rw [hw0, hXv, hYv, ringV_apply0, rotR]; push_cast; ring
    · rw [hw1, hXv, hYv, ringV_apply1, rotR]; push_cast; ring
    · rw [h2, ringV_apply2]
  · right
    refine eu3_ext ?_ ?_ ?_
    · rw [hw0, hXv, hYv, ringV_apply0, rotR]; push_cast; ring
    · rw [hw1, hXv, hYv, ringV_apply1, rotR]; push_cast; ring
    · rw [h2, ringV_apply2]

theorem inner_crossE_self (u v : Eu 3) :
    ⟪crossE u v, crossE u v⟫ = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [inner_coords, norm_sq_eu3, norm_sq_eu3, inner_coords]
  simp only [crossE, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Reflection step**: if `x ≠ w` are unit vectors with the same inner products with `u` and
`v`, and `n = u × v ≠ 0`, then `x` is the mirror image `w - (2⟪w,n⟫/⟪n,n⟫) n`. -/
theorem refl_eq {x w u v : Eu 3} (hxw : x ≠ w) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1)
    (hu : ⟪x, u⟫ = ⟪w, u⟫) (hv : ⟪x, v⟫ = ⟪w, v⟫) (hn : ⟪crossE u v, crossE u v⟫ ≠ 0) :
    x = w - (⟪w, crossE u v⟫ * 2 / ⟪crossE u v, crossE u v⟫) • crossE u v := by
  set n := crossE u v with hndef
  set N := ⟪n, n⟫ with hN
  have D1 : (x 0 - w 0) * u 0 + (x 1 - w 1) * u 1 + (x 2 - w 2) * u 2 = 0 := by
    rw [inner_coords, inner_coords] at hu; linarith
  have D2 : (x 0 - w 0) * v 0 + (x 1 - w 1) * v 1 + (x 2 - w 2) * v 2 = 0 := by
    rw [inner_coords, inner_coords] at hv; linarith
  have hn0 : n 0 = u 1 * v 2 - u 2 * v 1 := rfl
  have hn1 : n 1 = u 2 * v 0 - u 0 * v 2 := rfl
  have hn2 : n 2 = u 0 * v 1 - u 1 * v 0 := rfl
  have hNc : N = n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := by rw [hN, inner_coords]; ring
  set dn := (x 0 - w 0) * n 0 + (x 1 - w 1) * n 1 + (x 2 - w 2) * n 2 with hdn
  have hpar : ∀ i : Fin 3, N * (x i - w i) = dn * n i := by
    intro i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rw [hNc, hdn, hn0, hn1, hn2]
    · linear_combination ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * u 0 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 0) * D1 +
        ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 0 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0) * D2
    · linear_combination ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * u 1 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 1) * D1 +
        ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 1 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1) * D2
    · linear_combination ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * u 2 -
        (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * v 2) * D1 +
        ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 2 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2) * D2
  set lam := dn / N with hlam
  have hd : ∀ i : Fin 3, x i = w i + lam * n i := by
    intro i
    have e : x i - w i = lam * n i := by
      rw [hlam, div_mul_eq_mul_div, eq_div_iff hn]; linarith [hpar i]
    linarith
  have hx2 := norm_sq_eu3 x
  have hw2 := norm_sq_eu3 w
  rw [hx] at hx2; rw [hw] at hw2
  have hwn : ⟪w, n⟫ = w 0 * n 0 + w 1 * n 1 + w 2 * n 2 := inner_coords w n
  have hquad : lam * (2 * ⟪w, n⟫ + lam * N) = 0 := by
    rw [hd 0, hd 1, hd 2] at hx2
    rw [hwn, hNc]; linear_combination hw2 - hx2
  have hlam0 : lam ≠ 0 := by
    intro h0; apply hxw
    exact eu3_ext (by rw [hd 0, h0]; ring) (by rw [hd 1, h0]; ring) (by rw [hd 2, h0]; ring)
  have hlv : lam = -(⟪w, n⟫ * 2 / N) := by
    have := (mul_eq_zero.mp hquad).resolve_left hlam0
    field_simp; linarith
  refine eu3_ext ?_ ?_ ?_ <;> simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [hd 0, hlv]; ring
  · rw [hd 1, hlv]; ring
  · rw [hd 2, hlv]; ring

/-! ## Validity of programs and configurations in normal form -/

def adj (g : Prog) (i j : ℕ) : Bool := g.edges.contains (i, j) || g.edges.contains (j, i)

def chainOK (g : Prog) : List ℕ → Bool
  | a :: b :: r => adj g a b && chainOK g (b :: r)
  | _ => true

def reflsOK (g : Prog) : List ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | _, [] => true
  | K, (i, j, k, l) :: r => K.contains j && K.contains k && K.contains l && adj g i j &&
      adj g i k && adj g l j && adj g l k && decide (i ≠ l) && decide (j ≠ k) &&
      decide (i < g.q) && decide (j < g.q) && decide (k < g.q) && decide (l < g.q) &&
      reflsOK g (i :: K) r

/-- The checkable validity of a program: the table of Appendix A matches the graph. -/
def Prog.Valid (g : Prog) : Prop :=
  g.apex < g.q ∧ (g.apex :: (g.path0 ++ g.path1)).Nodup ∧
    (∀ x ∈ g.path0 ++ g.path1, x < g.q ∧ adj g x g.apex = true) ∧
    chainOK g g.path0 = true ∧ chainOK g g.path1 = true ∧ 2 ≤ g.path0.length ∧
    (g.path1 = [] ∨ 2 ≤ g.path1.length) ∧
    reflsOK g (g.apex :: (g.path0 ++ g.path1)) g.rf = true ∧
    (∀ m < g.q, m ∈ g.apex :: (g.path0 ++ g.path1) ∨ m ∈ g.rf.map (·.1))

instance (g : Prog) : Decidable g.Valid := by unfold Prog.Valid; infer_instance

/-- A configuration for the program `g` in normal form, at pair parameter `a`, with the chart
`chart`, the direction `sg` and the parameter `t` of the second ring path. -/
structure NormConfig (g : Prog) (a : ℝ) (chart sg : ℤ) (t : ℝ) (y : ℕ → Eu 3) : Prop where
  hchart : chart = 1 ∨ chart = -1
  hsg : sg = 1 ∨ sg = -1
  unit : ∀ n < g.q, ‖y n‖ = 1
  inj : ∀ n < g.q, ∀ m < g.q, n ≠ m → y n ≠ y m
  lo : ∀ n < g.q, ∀ m < g.q, n ≠ m → -a ≤ ⟪y n, y m⟫
  hi : ∀ n < g.q, ∀ m < g.q, n ≠ m → ⟪y n, y m⟫ ≤ betaR a
  edge : ∀ e ∈ g.edges, ⟪y e.1, y e.2⟫ = -a
  apex : y g.apex = zN
  p0 : ∀ p q r, g.path0 = p :: q :: r → y p = ringV a (1, 0) ∧ y q = ringV a (rotR a 1 (1, 0))
  p1 : ∀ p q r, g.path1 = p :: q :: r →
    y p = ringV a (chartR t chart) ∧ y q = ringV a (rotR a sg (chartR t chart))

theorem NormConfig.adj_tight {g : Prog} {a : ℝ} {chart sg : ℤ} {t : ℝ} {y : ℕ → Eu 3}
    (hN : NormConfig g a chart sg t y) {i j : ℕ} (h : adj g i j = true) : ⟪y i, y j⟫ = -a := by
  unfold adj at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact hN.edge (i, j) (by simpa using h)
  · rw [real_inner_comm]; exact hN.edge (j, i) (by simpa using h)

/-- A ring path with its real ring points. -/
def PathReal (y : ℕ → Eu 3) (a : ℝ) (sg : ℤ) : List ℕ → ℝ × ℝ → Prop
  | [], _ => True
  | i :: r, v => y i = ringV a v ∧ PathReal y a sg r (rotR a sg v)

theorem chain_real {g : Prog} {a : ℝ} {chart sg0 : ℤ} {t : ℝ} {y : ℕ → Eu 3}
    (hN : NormConfig g a chart sg0 t y) (ha0 : 0 < a) (ha1 : a < 1 / 2) {sg : ℤ}
    (hsg : sg = 1 ∨ sg = -1) :
    ∀ (r : List ℕ) (p q : ℕ) (v : ℝ × ℝ), chainOK g (p :: q :: r) = true →
      (∀ x ∈ p :: q :: r, x < g.q ∧ adj g x g.apex = true) → (p :: q :: r).Nodup →
      v.1 ^ 2 + v.2 ^ 2 = 1 → y p = ringV a v → y q = ringV a (rotR a sg v) →
      PathReal y a sg (p :: q :: r) v := by
  intro r
  induction r with
  | nil => intro p q v _ _ _ _ hp hq; exact ⟨hp, hq, trivial⟩
  | cons s r ih =>
    intro p q v hc hx hnd hv hp hq
    simp only [chainOK, Bool.and_eq_true] at hc
    have hsq : s < g.q ∧ adj g s g.apex = true := hx s (by simp)
    have hqq : q < g.q ∧ adj g q g.apex = true := hx q (by simp)
    have hpq : p < g.q := (hx p (by simp)).1
    have hz : ⟪y s, zN⟫ = -a := by rw [← hN.apex]; exact hN.adj_tight hsq.2
    have hvq := rotR_unit a ha0 ha1 hsg hv
    have ht : ⟪y s, ringV a (rotR a sg v)⟫ = -a := by
      rw [← hq, real_inner_comm]; exact hN.adj_tight hc.2.1
    have hps : p ≠ s := by
      intro e; subst e; simp at hnd
    have hs' : y s = ringV a (rotR a sg (rotR a sg v)) := by
      rcases ring_tight ha0 ha1 (hN.unit s hsq.1) hz hvq ht with h | h <;>
        rcases hsg with rfl | rfl
      · exact h
      · exfalso; apply hN.inj p hpq s hsq.1 hps
        have e := rotR_inv ha0 ha1 (sg := -1) (Or.inr rfl) v
        simp only [neg_neg] at e
        rw [hp, h, e]
      · exfalso; apply hN.inj p hpq s hsq.1 hps
        rw [hp, h, rotR_inv ha0 ha1 (Or.inl rfl)]
      · exact h
    have hc2 : chainOK g (q :: s :: r) = true := by
      simp only [chainOK, Bool.and_eq_true]; exact hc.2
    have := ih q s (rotR a sg v) hc2 (fun x hx' => hx x (by simp at hx' ⊢; tauto))
      (List.nodup_cons.mp hnd).2 hvq hq hs'
    exact ⟨hp, this⟩

/-! ## Soundness of the interval evaluation -/

theorem memV_ringI {pr : Params} {a : ℝ} (hp : pr.Sound a) {v : ℝ × ℝ} {CO SI : Iv}
    (hco : mem v.1 CO) (hsi : mem v.2 SI) : (ringI pr CO SI).memV (ringV a v) :=
  ⟨mem_mul hp.ms hco, mem_mul hp.ms hsi, mem_neg hp.ma⟩

theorem mem_rot {pr : Params} {a : ℝ} (hp : pr.Sound a) {v : ℝ × ℝ} {CO SI : Iv} (sg : ℤ)
    (hco : mem v.1 CO) (hsi : mem v.2 SI) :
    mem (rotR a sg v).1 ((CO.mul pr.c).sub ((SI.mul pr.sn).mul (cst sg))) ∧
      mem (rotR a sg v).2 ((SI.mul pr.c).add ((CO.mul pr.sn).mul (cst sg))) :=
  ⟨mem_sub (mem_mul hco hp.mc) (mem_mul (mem_mul hsi hp.msn) (mem_cst sg)),
    mem_add (mem_mul hsi hp.mc) (mem_mul (mem_mul hco hp.msn) (mem_cst sg))⟩

/-- The invariant: the interval state encloses the configuration on the placed labels. -/
def Inv (y : ℕ → Eu 3) (P : St) (K : List ℕ) : Prop := ∀ m ∈ K, (P m).memV (y m)

theorem path_sound {pr : Params} {a : ℝ} (hp : pr.Sound a) (y : ℕ → Eu 3) (sg : ℤ) :
    ∀ (l : List ℕ) (P : St) (CO SI : Iv) (v : ℝ × ℝ) (K : List ℕ), Inv y P K →
      mem v.1 CO → mem v.2 SI → PathReal y a sg l v → Inv y (path pr P CO SI sg l) (l ++ K) := by
  intro l
  induction l with
  | nil => intro P CO SI v K hK _ _ _; simpa [path] using hK
  | cons i l ih =>
    intro P CO SI v K hK hco hsi hpr
    obtain ⟨hyi, hrest⟩ := hpr
    obtain ⟨h1, h2⟩ := mem_rot hp sg hco hsi
    have hK' : Inv y (upd P i (ringI pr CO SI)) (i :: K) := by
      intro m hm
      unfold upd
      by_cases hmi : m = i
      · subst hmi; simp only [↓reduceIte]; rw [hyi]; exact memV_ringI hp hco hsi
      · simp only [hmi, ↓reduceIte]; exact hK m (by simpa [hmi] using hm)
    have := ih _ _ _ _ _ hK' h1 h2 hrest
    intro m hm
    exact this m (by simp at hm ⊢; tauto)

theorem mem_of_inter {I J K : Iv} (h : I.inter J = some K) : J.lo ≤ K.lo := by
  unfold Iv.inter at h
  split_ifs at h
  cases h; exact le_max_right _ _

theorem denrange_lo_pos : 0 < denrange.lo := by decide

theorem mem_denrange {x : ℝ} (h1 : 3 / 10 ≤ x) (h2 : x ≤ 1) : mem x denrange := by
  unfold mem denrange
  have hS : (SC : ℝ) = 2 ^ 45 := by rw [SC_eq]; push_cast; ring
  simp only; rw [hS]; constructor
  · norm_num; nlinarith
  · nlinarith

theorem mem_unitRange {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : mem x unitRange := by
  unfold mem unitRange
  have hS := SC_posR
  simp only; push_cast; constructor <;> nlinarith

theorem coord_le_one {x : Eu 3} (hx : ‖x‖ = 1) (i : Fin 3) : -1 ≤ x i ∧ x i ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [hx] at h
  have : x i ^ 2 ≤ 1 := by
    have := Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
    simp only [Real.norm_eq_abs, sq_abs] at this h
    linarith
  constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]

theorem refl_sound (y : ℕ → Eu 3) (P : St) (K : List ℕ) (hK : Inv y P K) {i j k l : ℕ}
    (hj : j ∈ K) (hk : k ∈ K) (hl : l ∈ K)
    (hden1 : 3 / 10 ≤ ⟪crossE (y j) (y k), crossE (y j) (y k)⟫)
    (hden2 : ⟪crossE (y j) (y k), crossE (y j) (y k)⟫ ≤ 1)
    (hyi : y i = y l - (⟪y l, crossE (y j) (y k)⟫ * 2 /
      ⟪crossE (y j) (y k), crossE (y j) (y k)⟫) • crossE (y j) (y k))
    (hc : ∀ c : Fin 3, -1 ≤ y i c ∧ y i c ≤ 1) :
    ∃ P', refl P i j k l = some P' ∧ Inv y P' (i :: K) := by
  have hn := mem_cross (hK j hj) (hK k hk)
  have hD := mem_add (mem_add (mem_sq hn.1) (mem_sq hn.2.1)) (mem_sq hn.2.2)
  have hN : ⟪crossE (y j) (y k), crossE (y j) (y k)⟫ = crossE (y j) (y k) 0 ^ 2 +
      crossE (y j) (y k) 1 ^ 2 + crossE (y j) (y k) 2 ^ 2 := by rw [inner_coords]; ring
  rw [hN] at hden1 hden2 hyi
  obtain ⟨den, hden, hmden⟩ := mem_inter hD (mem_denrange hden1 hden2)
  have hpos : 0 < den.lo := denrange_lo_pos.trans_le (mem_of_inter hden)
  obtain ⟨f, hf, hmf⟩ := mem_div hpos (mem_mul (mem_dot (hK l hl) hn) (mem_cst 2)) hmden
  have hco : ∀ c : Fin 3, y i c = y l c - (⟪y l, crossE (y j) (y k)⟫ * ((2 : ℤ) : ℝ) /
      (crossE (y j) (y k) 0 ^ 2 + crossE (y j) (y k) 1 ^ 2 + crossE (y j) (y k) 2 ^ 2)) *
        crossE (y j) (y k) c := by
    intro c; rw [hyi]; simp
  obtain ⟨X, hX, hmX⟩ := mem_inter (mem_sub (hK l hl).1 (mem_mul hmf hn.1))
    (by rw [← hco 0]; exact mem_unitRange (hc 0).1 (hc 0).2)
  obtain ⟨Y, hY, hmY⟩ := mem_inter (mem_sub (hK l hl).2.1 (mem_mul hmf hn.2.1))
    (by rw [← hco 1]; exact mem_unitRange (hc 1).1 (hc 1).2)
  obtain ⟨Z, hZ, hmZ⟩ := mem_inter (mem_sub (hK l hl).2.2 (mem_mul hmf hn.2.2))
    (by rw [← hco 2]; exact mem_unitRange (hc 2).1 (hc 2).2)
  refine ⟨upd P i ⟨X, Y, Z⟩, by simp only [refl, hden, hf, hX, hY, hZ], ?_⟩
  intro m hm
  unfold upd
  by_cases hmi : m = i
  · subst hmi; simp only [↓reduceIte]
    exact ⟨by rw [hco 0]; exact hmX, by rw [hco 1]; exact hmY, by rw [hco 2]; exact hmZ⟩
  · simp only [hmi, ↓reduceIte]; exact hK m (by simpa [hmi] using hm)

theorem betaR_le {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 4845 / 10000) : betaR a ≤ 83 / 100 := by
  unfold betaR
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith

theorem den_bounds {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 4845 / 10000) {u v : Eu 3} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (h1 : -a ≤ ⟪u, v⟫) (h2 : ⟪u, v⟫ ≤ betaR a) :
    3 / 10 ≤ ⟪crossE u v, crossE u v⟫ ∧ ⟪crossE u v, crossE u v⟫ ≤ 1 := by
  rw [inner_crossE_self, hu, hv]
  have := betaR_le ha0 ha
  constructor <;> nlinarith [sq_nonneg ⟪u, v⟫]

theorem Inv.mono {y : ℕ → Eu 3} {P : St} {K K' : List ℕ} (h : Inv y P K) (hs : ∀ m ∈ K', m ∈ K) :
    Inv y P K' := fun m hm => h m (hs m hm)

theorem refls_sound {g : Prog} {a : ℝ} {chart sg : ℤ} {t : ℝ} {y : ℕ → Eu 3}
    (hN : NormConfig g a chart sg t y) (ha0 : 0 < a) (ha : a ≤ 4845 / 10000) :
    ∀ (rf : List (ℕ × ℕ × ℕ × ℕ)) (P : St) (K : List ℕ), reflsOK g K rf = true → Inv y P K →
      ∃ P', refls P rf = some P' ∧ Inv y P' (rf.map (·.1) ++ K) := by
  intro rf
  induction rf with
  | nil => intro P K _ hK; exact ⟨P, rfl, by simpa using hK⟩
  | cons x rf ih =>
    obtain ⟨i, j, k, l⟩ := x
    intro P K hok hK
    simp only [reflsOK, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hj, hk⟩, hl⟩, hij⟩, hik⟩, hlj⟩, hlk⟩, hil⟩, hjk⟩, hiq⟩, hjq⟩, hkq⟩, hlq⟩,
      hrest⟩ := hok
    have hyi := refl_eq (x := y i) (w := y l) (u := y j) (v := y k)
      (hN.inj i hiq l hlq hil) (hN.unit i hiq) (hN.unit l hlq)
      (by rw [hN.adj_tight hij, hN.adj_tight hlj]) (by rw [hN.adj_tight hik, hN.adj_tight hlk])
    obtain ⟨hd1, hd2⟩ := den_bounds ha0 ha (hN.unit j hjq) (hN.unit k hkq)
      (hN.lo j hjq k hkq hjk) (hN.hi j hjq k hkq hjk)
    obtain ⟨P', hP', hK'⟩ := refl_sound y P K hK hj hk hl hd1 hd2 (hyi (by linarith))
      (coord_le_one (hN.unit i hiq))
    obtain ⟨P'', hP'', hK''⟩ := ih P' (i :: K) hrest hK'
    refine ⟨P'', by simp only [refls, hP', hP''], hK''.mono fun m hm => ?_⟩
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hm ⊢
    tauto

theorem sq_lo_nonneg (I : Iv) : 0 ≤ I.sq.lo := by
  unfold Iv.sq; split_ifs
  · exact le_refl 0
  · exact Int.ediv_nonneg (le_min (mul_self_nonneg _) (mul_self_nonneg _)) SC_pos.le

theorem chartI_sound {T : Iv} {t : ℝ} (hT : mem t T) (chart : ℤ) :
    ∃ CO SI, chartI T chart = some (CO, SI) ∧ mem (chartR t chart).1 CO ∧
      mem (chartR t chart).2 SI := by
  have hds := mem_add (mem_cst 1) (mem_sq hT)
  have hpos : 0 < ((cst 1).add T.sq).lo := by
    have := sq_lo_nonneg T
    have := SC_pos
    simp only [Iv.add, cst]; omega
  obtain ⟨CO, hCO, hmCO⟩ := mem_div hpos (mem_mul (mem_sub (mem_cst 1) (mem_sq hT))
    (mem_cst chart)) hds
  obtain ⟨SI, hSI, hmSI⟩ := mem_div hpos (mem_mul hT (mem_cst (2 * chart))) hds
  refine ⟨CO, SI, by simp only [chartI, hCO, hSI], ?_, ?_⟩
  · simpa [chartR] using hmCO
  · simpa [chartR] using hmSI

theorem chartR_unit {t : ℝ} {chart : ℤ} (h : chart = 1 ∨ chart = -1) :
    (chartR t chart).1 ^ 2 + (chartR t chart).2 ^ 2 = 1 := by
  have hc : (chart : ℝ) ^ 2 = 1 := by rcases h with h | h <;> simp [h]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  unfold chartR; simp only
  field_simp
  linear_combination ((1 - t ^ 2) ^ 2 + 4 * t ^ 2) * hc

theorem compute_sound {g : Prog} (hv : g.Valid) {a : ℝ} {chart sg : ℤ} {t : ℝ} {y : ℕ → Eu 3}
    (hN : NormConfig g a chart sg t y) (ha0 : 0 < a) (ha : a ≤ 4845 / 10000) {A T : Iv}
    (hA : A.hi < SC) (hmA : mem a A) (hmT : mem t T) :
    ∃ pr P, compute g A T chart sg = some (pr, P) ∧ pr.Sound a ∧
      ∀ m < g.q, (P m).memV (y m) := by
  classical
  obtain ⟨hapq, hnd, hadj, hc0, hc1, hl0, hl1, hrf, hall⟩ := hv
  have ha12 : a < 1 / 2 := by linarith
  obtain ⟨pr, hpr, hps⟩ := mkParams_sound hA ha0 ha12 hmA
  set P0 : St := upd (fun _ => zeroV) g.apex ⟨cst 0, cst 0, cst 1⟩ with hP0
  have hI0 : Inv y P0 [g.apex] := by
    intro m hm
    rw [List.mem_singleton.mp hm, hP0]; simp only [upd, ↓reduceIte, hN.apex]
    refine ⟨?_, ?_, ?_⟩
    · have := mem_cst 0; simpa [zN] using this
    · have := mem_cst 0; simpa [zN] using this
    · have := mem_cst 1; simpa [zN] using this
  have hx0 : ∀ x ∈ g.path0, x < g.q ∧ adj g x g.apex = true :=
    fun x hx => hadj x (List.mem_append_left _ hx)
  have hx1 : ∀ x ∈ g.path1, x < g.q ∧ adj g x g.apex = true :=
    fun x hx => hadj x (List.mem_append_right _ hx)
  have hnd01 := (List.nodup_cons.mp hnd).2
  have hnd0 := hnd01.of_append_left
  have hnd1 := hnd01.of_append_right
  -- the first ring path
  have hR0 : PathReal y a 1 g.path0 (1, 0) := by
    obtain ⟨p, q, r, hpath⟩ : ∃ p q r, g.path0 = p :: q :: r := by
      match h : g.path0, hl0 with
      | p :: q :: r, _ => exact ⟨p, q, r, rfl⟩
    rw [hpath] at hc0 hx0 hnd0 ⊢
    obtain ⟨h1, h2⟩ := hN.p0 p q r hpath
    exact chain_real hN ha0 ha12 (Or.inl rfl) r p q (1, 0) hc0 hx0 hnd0 (by norm_num) h1 h2
  set P1 := path pr P0 (cst 1) (cst 0) 1 g.path0
  have hI1 : Inv y P1 (g.path0 ++ [g.apex]) :=
    path_sound hps y 1 g.path0 P0 (cst 1) (cst 0) (1, 0) [g.apex] hI0
      (by have := mem_cst 1; simpa using this) (by have := mem_cst 0; simpa using this) hR0
  -- the second ring path
  obtain ⟨CO, SI, hch, P2, hP2, hI2⟩ : ∃ CO SI,
      (if g.path1 = [] then some (cst 1, cst 0) else chartI T chart) = some (CO, SI) ∧
      ∃ P2, path pr P1 CO SI sg g.path1 = P2 ∧ Inv y P2 (g.path1 ++ (g.path0 ++ [g.apex])) := by
    by_cases h1 : g.path1 = []
    · refine ⟨cst 1, cst 0, by simp [h1], P1, by simp [h1, path], by simpa [h1] using hI1⟩
    · obtain ⟨CO, SI, hCS, hm1, hm2⟩ := chartI_sound hmT chart
      refine ⟨CO, SI, by simp [h1, hCS], _, rfl, ?_⟩
      obtain ⟨p, q, r, hpath⟩ : ∃ p q r, g.path1 = p :: q :: r := by
        rcases hl1 with h | h
        · exact absurd h h1
        · match h' : g.path1, h with
          | p :: q :: r, _ => exact ⟨p, q, r, rfl⟩
      have hR1 : PathReal y a sg g.path1 (chartR t chart) := by
        rw [hpath] at hc1 hx1 hnd1 ⊢
        obtain ⟨e1, e2⟩ := hN.p1 p q r hpath
        exact chain_real hN ha0 ha12 hN.hsg r p q _ hc1 hx1 hnd1 (chartR_unit hN.hchart) e1 e2
      exact path_sound hps y sg g.path1 P1 CO SI _ _ hI1 hm1 hm2 hR1
  -- the reflections
  have hI2' : Inv y P2 (g.apex :: (g.path0 ++ g.path1)) :=
    hI2.mono fun m hm => by simp only [List.mem_cons, List.mem_append] at hm ⊢; tauto
  obtain ⟨P, hP, hI⟩ := refls_sound hN ha0 ha g.rf P2 _ hrf hI2'
  refine ⟨pr, P, ?_, hps, fun m hm => hI m ?_⟩
  · simp only [compute, hpr, hch]; rw [hP2, hP]
  · rcases hall m hm with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h

/-- **Soundness of a leaf.** -/
theorem leaf_sound {g : Prog} (hv : g.Valid) {a : ℝ} {chart sg : ℤ} {t : ℝ} {y : ℕ → Eu 3}
    (hN : NormConfig g a chart sg t y) (ha0 : 0 < a) (ha : a ≤ 4845 / 10000) {A T : Iv}
    {h : Option (ℕ × ℕ × Bool)} (hleaf : leafOK g A T chart sg h = true) (hmA : mem a A)
    (hmT : mem t T) : False := by
  unfold leafOK at hleaf
  rw [Bool.and_eq_true, decide_eq_true_eq] at hleaf
  obtain ⟨hA, hrest⟩ := hleaf
  obtain ⟨pr, P, hc, hps, hP⟩ := compute_sound hv hN ha0 ha hA hmA hmT
  rw [hc] at hrest
  rcases h with _ | ⟨i, j, e⟩
  · simp at hrest
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
    obtain ⟨⟨⟨hij, hjq⟩, he⟩, hpf⟩ := hrest
    have hiq : i < g.q := by omega
    have hne : i ≠ j := by omega
    have hdot := mem_dot (hP i hiq) (hP j hjq)
    have hlo := hN.lo i hiq j hjq hne
    have hhi := hN.hi i hiq j hjq hne
    have hS := SC_posR
    unfold pairFails at hpf
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpf
    rcases hpf with (h1 | h2) | ⟨he', h3⟩
    · have hm := mem_add hdot hps.ma
      have : ((((dot (P i) (P j)).add pr.a).hi : ℤ) : ℝ) < 0 := by exact_mod_cast h1
      nlinarith [hm.2]
    · have hm := mem_sub hdot hps.mbeta
      have : (0 : ℝ) < ((((dot (P i) (P j)).sub pr.beta).lo : ℤ) : ℝ) := by exact_mod_cast h2
      nlinarith [hm.1]
    · have hedge : (i, j) ∈ g.edges := by
        rw [he'] at he; simpa using he
      have htight := hN.edge (i, j) hedge
      have hm := mem_add hdot hps.ma
      have : (0 : ℝ) < ((((dot (P i) (P j)).add pr.a).lo : ℤ) : ℝ) := by exact_mod_cast h3
      simp only at htight
      rw [htight] at hm
      nlinarith [hm.1]

/-- No configuration in normal form has its parameters in the box `A × T`. -/
def Safe (g : Prog) (chart sg : ℤ) (A T : Iv) : Prop :=
  ∀ (a t : ℝ) (y : ℕ → Eu 3), mem a A → mem t T → 0 < a → a ≤ 4845 / 10000 →
    NormConfig g a chart sg t y → False

theorem mem_halves {x : ℝ} {A A1 A2 : Iv} (hh : halves A = some (A1, A2)) (hx : mem x A) :
    mem x A1 ∨ mem x A2 := by
  unfold halves at hh
  split_ifs at hh
  cases hh
  unfold mem at hx ⊢
  simp only
  rcases le_total (x * SC) (((A.lo + A.hi) / 2 : ℤ) : ℝ) with h | h
  · exact Or.inl ⟨hx.1, h⟩
  · exact Or.inr ⟨h, hx.2⟩

theorem safe_nodeA {g : Prog} {chart sg : ℤ} {A T A1 A2 : Iv} (hh : halves A = some (A1, A2))
    (h1 : Safe g chart sg A1 T) (h2 : Safe g chart sg A2 T) : Safe g chart sg A T := by
  intro a t y hA hT ha0 ha hN
  rcases mem_halves hh hA with h | h
  · exact h1 a t y h hT ha0 ha hN
  · exact h2 a t y h hT ha0 ha hN

theorem safe_nodeT {g : Prog} {chart sg : ℤ} {A T T1 T2 : Iv} (hh : halves T = some (T1, T2))
    (h1 : Safe g chart sg A T1) (h2 : Safe g chart sg A T2) : Safe g chart sg A T := by
  intro a t y hA hT ha0 ha hN
  rcases mem_halves hh hT with h | h
  · exact h1 a t y hA h ha0 ha hN
  · exact h2 a t y hA h ha0 ha hN

/-- **Soundness of the certificate check.** -/
theorem safe_of_checkC {g : Prog} (hv : g.Valid) {chart sg : ℤ} :
    ∀ (C : Cert) (A T : Iv), checkC g chart sg C A T = true → Safe g chart sg A T := by
  intro C
  induction C with
  | leaf h =>
    intro A T hc a t y hA hT ha0 ha hN
    exact leaf_sound hv hN ha0 ha hc hA hT
  | node l r ihl ihr =>
    intro A T hc
    unfold checkC at hc
    split_ifs at hc
    · split at hc
      · exact absurd hc (by simp)
      · rename_i A1 A2 hh
        rw [Bool.and_eq_true] at hc
        exact safe_nodeA hh (ihl _ _ hc.1) (ihr _ _ hc.2)
    · split at hc
      · exact absurd hc (by simp)
      · rename_i T1 T2 hh
        rw [Bool.and_eq_true] at hc
        exact safe_nodeT hh (ihl _ _ hc.1) (ihr _ _ hc.2)

end SphericalRips.Ival
