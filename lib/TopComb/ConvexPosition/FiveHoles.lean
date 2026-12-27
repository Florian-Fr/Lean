module

public import TopComb.ConvexPosition.Holes
public import TopComb.ConvexPosition.ConvexPolygons
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import TopComb.ConvexPosition.RelativeCups
import TopComb.KSets.Planar

/-!
# Holes with five points

Every set of at least `37` points in the plane, no three on a line, has a `5`-hole. By the bound of
Tóth and Valtr the set contains the vertices of a convex hexagon, where `37 = C(7, 4) + 2`. A
hexagon is chosen that contains as few points of the set as possible. If there is at most one point
of the set in its interior, then some of the vertices and this point form a `5`-hole. Otherwise let
`x y` be an edge of the convex hull of the points in the interior. If three vertices of the hexagon
lie beyond the line through `x` and `y`, then three consecutive ones form a `5`-hole with `x` and
`y`. If not, then four consecutive vertices on the other side form with `x` and `y` a hexagon that
contains fewer points.

## Main results

* `TopComb.ConvexPosition.exists_isHole_card_five`: the existence of a `5`-hole.

## References

* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, 2002,
  Proposition 3.2.1.
-/

public section

noncomputable section

open Finset TopComb.Incidences

namespace TopComb.ConvexPosition

/-- The plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### Convex pentagons and hexagons -/

private theorem isConvexPolygon_five {a b c d e : ℝ²} (h1 : 0 < signedArea a b c)
    (h2 : 0 < signedArea a b d) (h3 : 0 < signedArea a b e) (h4 : 0 < signedArea a c d)
    (h5 : 0 < signedArea a c e) (h6 : 0 < signedArea a d e) (h7 : 0 < signedArea b c d)
    (h8 : 0 < signedArea b c e) (h9 : 0 < signedArea b d e) (h10 : 0 < signedArea c d e) :
    IsConvexPolygon ![a, b, c, d, e] := by
  intro i j k hij hjk
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | (fin_cases k <;> first | exact absurd hjk (by decide) | assumption)

private theorem isConvexPolygon_six {a b c d e f : ℝ²} (hp : IsConvexPolygon ![b, c, d, e, f])
    (h1 : 0 < signedArea a b c) (h2 : 0 < signedArea a b d) (h3 : 0 < signedArea a b e)
    (h4 : 0 < signedArea a b f) (h5 : 0 < signedArea a c d) (h6 : 0 < signedArea a c e)
    (h7 : 0 < signedArea a c f) (h8 : 0 < signedArea a d e) (h9 : 0 < signedArea a d f)
    (h10 : 0 < signedArea a e f) : IsConvexPolygon ![a, b, c, d, e, f] := by
  intro i j k hij hjk
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjk)
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hij)
  have hjk := Fin.succ_lt_succ_iff.1 hjk
  refine Fin.cases (fun _ => ?_) (fun i hij => ?_) i hij
  · fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | assumption
  · exact hp i j k (Fin.succ_lt_succ_iff.1 hij) hjk

/-- Four vertices `a`, `b`, `c`, `d` of a convex polygon and a point inside, on their side of the
line `a d`. -/
private theorem isConvexPolygon_diagonal {a b c d x : ℝ²} (h1 : 0 < signedArea a b c)
    (h2 : 0 < signedArea a b d) (h3 : 0 < signedArea a c d) (h4 : 0 < signedArea b c d)
    (hab : 0 < signedArea a b x) (hbc : 0 < signedArea b c x) (hcd : 0 < signedArea c d x)
    (had : 0 < signedArea a d x) : IsConvexPolygon ![a, b, c, d, x] := by
  have hx : signedArea d a x < 0 := by
    rw [KSets.signedArea_swap]
    linarith
  have hb : 0 < signedArea d a b := by rwa [← signedArea_rotate]
  have hc : 0 < signedArea d a c := by rwa [← signedArea_rotate]
  have ha : signedArea d a a = 0 := signedArea_self_right d a
  have hd : signedArea d a d = 0 := signedArea_self_left d a
  exact isConvexPolygon_five h1 h2 hab h3
    (signedArea_pos_of_separated d a h1 hab.le hbc.le (by linarith) (by linarith) (by linarith))
    had h4 hbc
    (signedArea_pos_of_separated d a h4 hbc.le hcd.le (by linarith) (by linarith) (by linarith)) hcd

/-- Three vertices `a`, `b`, `c` of a convex polygon and two points inside, such that the vertices
lie to the left of the line `y x`. -/
private theorem isConvexPolygon_three {a b c x y : ℝ²} (h : 0 < signedArea a b c)
    (hax : 0 < signedArea a b x) (hbx : 0 < signedArea b c x) (hay : 0 < signedArea a b y)
    (hby : 0 < signedArea b c y) (ha : 0 < signedArea y x a) (hb : 0 < signedArea y x b)
    (hc : 0 < signedArea y x c) : IsConvexPolygon ![y, x, a, b, c] := by
  have hx : signedArea y x x = 0 := signedArea_self_right y x
  have hy : signedArea y x y = 0 := signedArea_self_left y x
  have h1 := signedArea_pos_of_separated y x h hax.le hbx.le (by linarith) (by linarith)
    (by linarith)
  have h2 := signedArea_pos_of_separated y x h hay.le hby.le (by linarith) (by linarith)
    (by linarith)
  refine isConvexPolygon_five ha hb hc ?_ ?_ ?_ ?_ ?_ ?_ h <;> rwa [← signedArea_rotate]

/-- Four vertices `a`, `b`, `c`, `d` of a convex polygon and two points inside, such that the
vertices lie to the left of the line `y x`. -/
private theorem isConvexPolygon_four {a b c d x y : ℝ²} (h : IsConvexPolygon ![a, b, c, d])
    (hax : 0 < signedArea a b x) (hbx : 0 < signedArea b c x) (hcx : 0 < signedArea c d x)
    (hay : 0 < signedArea a b y) (hby : 0 < signedArea b c y) (hcy : 0 < signedArea c d y)
    (ha : 0 < signedArea y x a) (hb : 0 < signedArea y x b)
    (hc : 0 < signedArea y x c) (hd : 0 < signedArea y x d) :
    IsConvexPolygon ![y, x, a, b, c, d] := by
  have h1 : 0 < signedArea a b c := h 0 1 2 (by decide) (by decide)
  have h2 : 0 < signedArea a b d := h 0 1 3 (by decide) (by decide)
  have h3 : 0 < signedArea a c d := h 0 2 3 (by decide) (by decide)
  have h4 : 0 < signedArea b c d := h 1 2 3 (by decide) (by decide)
  have key : ∀ z, signedArea y x z = 0 → 0 < signedArea a b z → 0 < signedArea b c z →
      0 < signedArea c d z → 0 < signedArea z a c ∧ 0 < signedArea z b d ∧ 0 < signedArea z a d :=
    fun z hz e1 e2 e3 => by
      have e4 := signedArea_pos_of_separated y x h1 e1.le e2.le (by linarith) (by linarith)
        (by linarith)
      have e5 := signedArea_pos_of_separated y x h4 e2.le e3.le (by linarith) (by linarith)
        (by linarith)
      have e6 := signedArea_pos_of_separated y x h3 e4.le e3.le (by linarith) (by linarith)
        (by linarith)
      refine ⟨?_, ?_, ?_⟩ <;> rwa [← signedArea_rotate]
  obtain ⟨x1, x2, x3⟩ := key x (signedArea_self_right y x) hax hbx hcx
  obtain ⟨y1, y2, y3⟩ := key y (signedArea_self_left y x) hay hby hcy
  rw [signedArea_rotate] at hax hbx hcx hay hby hcy
  exact isConvexPolygon_six (isConvexPolygon_five hax x1 x3 hbx x2 hcx h1 h2 h3 h4)
    ha hb hc hd hay y1 y3 hby y2 hcy

/-! ### The sides of a line in a cyclic sequence of six vertices -/

/-- The signs of a cyclic sequence do not alternate on four places. -/
private def NoAlternation (s : Fin 6 → Bool) : Prop :=
  ∀ i j k l : Fin 6, i < j → j < k → k < l →
    ¬ (s i = true ∧ s j = false ∧ s k = true ∧ s l = false) ∧
    ¬ (s i = false ∧ s j = true ∧ s k = false ∧ s l = true)

/-- There are three consecutive positive signs or four consecutive negative signs. -/
private def HasConsecutive (s : Fin 6 → Bool) : Prop :=
  (∃ i, s i = true ∧ s (i + 1) = true ∧ s (i + 2) = true) ∨
    ∃ i, s i = false ∧ s (i + 1) = false ∧ s (i + 2) = false ∧ s (i + 3) = false

private instance : DecidablePred NoAlternation := fun s => by
  unfold NoAlternation
  infer_instance

private instance : DecidablePred HasConsecutive := fun s => by
  unfold HasConsecutive
  infer_instance

private theorem exists_consecutive : ∀ s : Fin 6 → Bool, NoAlternation s → HasConsecutive s := by
  decide +kernel

private theorem cyclic_of_ne : ∀ i k : Fin 6, k ≠ i → k ≠ i + 1 →
    i < i + 1 ∧ i + 1 < k ∨ i + 1 < k ∧ k < i ∨ k < i ∧ i < i + 1 := by
  decide

private theorem cyclic_add : ∀ r i j k : Fin 6, i < j → j < k →
    i + r < j + r ∧ j + r < k + r ∨ j + r < k + r ∧ k + r < i + r ∨
      k + r < i + r ∧ i + r < j + r := by
  decide +kernel

/-- The sides of a line through two points inside a convex hexagon. -/
private theorem exists_consecutive_vertices {p : Fin 6 → ℝ²} (hp : IsConvexPolygon p) {u v : ℝ²}
    (h : ∀ i, signedArea u v (p i) ≠ 0) :
    (∃ i, 0 < signedArea u v (p i) ∧ 0 < signedArea u v (p (i + 1)) ∧
      0 < signedArea u v (p (i + 2))) ∨
      ∃ i, signedArea u v (p i) < 0 ∧ signedArea u v (p (i + 1)) < 0 ∧
        signedArea u v (p (i + 2)) < 0 ∧ signedArea u v (p (i + 3)) < 0 := by
  classical
  have h1 := exists_consecutive (fun i => decide (0 < signedArea u v (p i)))
  simp only [NoAlternation, HasConsecutive, decide_eq_true_eq, decide_eq_false_iff_not,
    not_lt] at h1
  have h2 {i} (hi : signedArea u v (p i) ≤ 0) : signedArea u v (p i) < 0 := lt_of_le_of_ne hi (h i)
  refine (h1 fun i j k l hij hjk hkl => ?_).imp_right fun ⟨i, h3, h4, h5, h6⟩ =>
    ⟨i, h2 h3, h2 h4, h2 h5, h2 h6⟩
  have e := signedArea_mul_add_eq u v (p i) (p j) (p k) (p l)
  have e1 := hp i j k hij hjk
  have e2 := hp i j l hij (hjk.trans hkl)
  have e3 := hp i k l (hij.trans hjk) hkl
  have e4 := hp j k l hjk hkl
  constructor
  · rintro ⟨h3, h4, h5, h6⟩
    have := mul_pos e4 h3
    have := mul_pos e2 h5
    have := mul_nonpos_of_nonneg_of_nonpos e3.le h4
    have := mul_nonpos_of_nonneg_of_nonpos e1.le h6
    linarith
  · rintro ⟨h3, h4, h5, h6⟩
    have := mul_pos e3 h4
    have := mul_pos e1 h6
    have := mul_nonpos_of_nonneg_of_nonpos e4.le h3
    have := mul_nonpos_of_nonneg_of_nonpos e2.le h5
    linarith

/-! ### The existence of a hole -/

section

variable {X : Finset ℝ²}

/-- Among at least two points, no three on a line, there are two such that all others lie to the
left of the line through them. -/
private theorem exists_edge {I : Finset ℝ²} (hI : 2 ≤ #I)
    (hX : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z}) :
    ∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ ∀ z ∈ I, z ≠ x → z ≠ y → 0 < signedArea x y z := by
  classical
  obtain ⟨t, ht, a, b, h⟩ := exists_forall_pos (card_pos.1 (by omega : 0 < #I))
  have hinj := injOn_direction ht hX h
  obtain ⟨y, hy, hmin⟩ := (I.erase t).exists_min_image (direction a b t)
    (card_pos.1 (by rw [card_erase_of_mem ht]; omega))
  obtain ⟨hyt, hy⟩ := mem_erase.1 hy
  refine ⟨t, ht, y, hy, hyt.symm, fun z hz hzt hzy => ?_⟩
  rw [← direction_lt_iff (h y hy hyt) (h z hz hzt)]
  exact lt_of_le_of_ne (hmin z (mem_erase.2 ⟨hzt, hz⟩))
    fun h0 => hzy (hinj ⟨hz, hzt⟩ ⟨hy, hyt⟩ h0.symm)

/-- A convex hexagon with vertices in `X` whose interior contains points of `X` gives a hole with
five points, or a hexagon that contains fewer points of `X`. -/
private theorem exists_isHole_or_exists_lt
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    {p : Fin 6 → ℝ²} (hp : IsConvexPolygon p) (hpX : ∀ i, p i ∈ X) :
    (∃ q : Fin 5 → ℝ², IsConvexPolygon q ∧ IsHole (X : Set ℝ²) (Set.range q)) ∨
      ∃ q : Fin 6 → ℝ², IsConvexPolygon q ∧ (∀ i, q i ∈ X) ∧
        ((X : Set ℝ²) ∩ convexHull ℝ (Set.range q)).ncard <
          ((X : Set ℝ²) ∩ convexHull ℝ (Set.range p)).ncard := by
  classical
  have hinj := hp.injective (by norm_num)
  have hpc := (hp.convexIndependent (by norm_num)).range
  have hsub := subset_convexHull ℝ (Set.range p)
  set I : Finset ℝ² := {x ∈ X | x ∈ convexHull ℝ (Set.range p) ∧ x ∉ Set.range p} with hIdef
  have hI {x} : x ∈ I ↔ x ∈ X ∧ x ∈ convexHull ℝ (Set.range p) ∧ x ∉ Set.range p := by
    rw [hIdef, mem_filter]
  have hIX : I ⊆ X := filter_subset _ _
  have hsucc : ∀ i : Fin 6, i ≠ i + 1 := by decide
  -- the points of `I` lie inside the hexagon
  have hin {x} (hx : x ∈ I) (i : Fin 6) : 0 < signedArea (p i) (p (i + 1)) x := by
    obtain ⟨h1, h2, h3⟩ := hI.1 hx
    have h4 : Set.range p ⊆ {z | 0 ≤ signedArea (p i) (p (i + 1)) z} := by
      rintro _ ⟨k, rfl⟩
      rcases eq_or_ne k i with rfl | hk
      · simp
      rcases eq_or_ne k (i + 1) with rfl | hk'
      · simp
      · exact (hp.pos (cyclic_of_ne i k hk hk')).le
    have h5 : p i ≠ p (i + 1) := hinj.ne (hsucc i)
    refine lt_of_le_of_ne (convexHull_min h4 (convex_setOf_signedArea_nonneg _ _) h2)
      (signedArea_ne_zero h5 (hX _ (hpX _) _ (hpX _) _ h1 h5 ?_ ?_)).symm
    · exact fun h => h3 ⟨_, h⟩
    · exact fun h => h3 ⟨_, h⟩
  -- a pentagon that contains no other points of `I` is a hole
  have hpent {q : Fin 5 → ℝ²} (hq : IsConvexPolygon q)
      (hqX : ∀ i, q i ∈ X ∧ q i ∈ convexHull ℝ (Set.range p))
      (hqI : ∀ x ∈ I, x ∈ convexHull ℝ (Set.range q) → x ∈ Set.range q) :
      IsHole (X : Set ℝ²) (Set.range q) := by
    refine .of_forall_mem (Set.range_subset_iff.2 fun i => (hqX i).1)
      (hq.convexIndependent (by norm_num)).range fun x hx hx' => ?_
    have hqp : Set.range q ⊆ convexHull ℝ (Set.range p) := Set.range_subset_iff.2 fun i => (hqX i).2
    by_cases hxp : x ∈ Set.range p
    · exact mem_of_mem_convexHull_of_subset hpc hqp hxp hx'
    · exact hqI x (hI.2 ⟨hx, convexHull_min hqp (convex_convexHull ℝ _) hx', hxp⟩) hx'
  have hpmem (i) : p i ∈ X ∧ p i ∈ convexHull ℝ (Set.range p) := ⟨hpX i, hsub ⟨i, rfl⟩⟩
  have hImem {x} (hx : x ∈ I) : x ∈ X ∧ x ∈ convexHull ℝ (Set.range p) :=
    ⟨(hI.1 hx).1, (hI.1 hx).2.1⟩
  have hcyc (r) {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
      0 < signedArea (p (r + i)) (p (r + j)) (p (r + k)) := by
    rw [add_comm r, add_comm r, add_comm r]
    exact hp.pos (cyclic_add r i j k hij hjk)
  obtain h0 | h1 | h2 : #I = 0 ∨ #I = 1 ∨ 2 ≤ #I := by omega
  · -- no points inside
    refine Or.inl ⟨p ∘ Fin.castSucc, hp.comp_strictMono Fin.strictMono_castSucc, hpent
      (hp.comp_strictMono Fin.strictMono_castSucc) (fun i => hpmem _) ?_⟩
    simp [card_eq_zero.1 h0]
  · -- one point inside
    obtain ⟨x, hIx⟩ := card_eq_one.1 h1
    have hx : x ∈ I := by simp [hIx]
    have key (r : Fin 6) (h : 0 < signedArea (p r) (p (r + 3)) x) :
        IsConvexPolygon ![p r, p (r + 1), p (r + 2), p (r + 3), x] := by
      have e := fun i j k (hij : i < j) (hjk : j < k) => hcyc r (i := i) (j := j) (k := k) hij hjk
      have e1 := e 0 1 2 (by decide) (by decide)
      have e2 := e 0 1 3 (by decide) (by decide)
      have e3 := e 0 2 3 (by decide) (by decide)
      have e4 := e 1 2 3 (by decide) (by decide)
      have e5 := hin hx (r + 1)
      have e6 := hin hx (r + 2)
      rw [add_assoc] at e5 e6
      simp only [add_zero] at e1 e2 e3
      exact isConvexPolygon_diagonal e1 e2 e3 e4 (hin hx r) e5 e6 h
    obtain ⟨r, hr⟩ : ∃ r, 0 < signedArea (p r) (p (r + 3)) x := by
      have h5 : p 0 ≠ p 3 := hinj.ne (by decide)
      have h3 := (hI.1 hx).2.2
      rcases (signedArea_ne_zero h5 (hX _ (hpX _) _ (hpX _) _ (hIX hx) h5 (fun h => h3 ⟨_, h⟩)
        fun h => h3 ⟨_, h⟩)).lt_or_gt with h | h
      · refine ⟨3, ?_⟩
        change 0 < signedArea (p 3) (p 0) x
        rw [KSets.signedArea_swap]
        linarith
      · exact ⟨0, h⟩
    refine Or.inl ⟨_, key r hr, hpent (key r hr) ?_ fun y hy _ => ?_⟩
    · simp [Fin.forall_fin_succ, hpmem, hImem hx]
    · rw [hIx, mem_singleton] at hy
      exact ⟨4, hy.symm⟩
  · -- an edge of the convex hull of the points inside
    obtain ⟨x, hx, y, hy, hxy, h⟩ := exists_edge h2 fun x hx y hy z hz =>
      hX x (hIX hx) y (hIX hy) z (hIX hz)
    have hne (i) : signedArea y x (p i) ≠ 0 :=
      signedArea_ne_zero hxy.symm (hX _ (hIX hy) _ (hIX hx) _ (hpX i) hxy.symm
        (fun h => (hI.1 hy).2.2 ⟨i, h.symm⟩) fun h => (hI.1 hx).2.2 ⟨i, h.symm⟩)
    rcases exists_consecutive_vertices hp hne with ⟨r, h3, h4, h5⟩ | ⟨r, h3, h4, h5, h6⟩
    · have e1 := hcyc r (i := 0) (j := 1) (k := 2) (by decide) (by decide)
      rw [add_zero] at e1
      have e2 := hin hx (r + 1)
      have e3 := hin hy (r + 1)
      rw [add_assoc] at e2 e3
      have hq := isConvexPolygon_three e1 (hin hx r) e2 (hin hy r) e3 h3 h4 h5
      refine Or.inl ⟨_, hq, hpent hq ?_ fun z hz hz' => ?_⟩
      · simp [Fin.forall_fin_succ, hpmem, hImem hx, hImem hy]
      · by_contra hzq
        have h7 : Set.range ![y, x, p r, p (r + 1), p (r + 2)] ⊆ {z | 0 ≤ signedArea y x z} := by
          simp only [Set.range_subset_iff, Fin.forall_fin_succ]
          simp [h3.le, h4.le, h5.le]
        have h8 : 0 ≤ signedArea y x z := convexHull_min h7 (convex_setOf_signedArea_nonneg _ _) hz'
        have h9 := h z hz (fun h => hzq ⟨1, h.symm⟩) fun h => hzq ⟨0, h.symm⟩
        rw [KSets.signedArea_swap] at h8
        linarith
    · have e2 := hin hx (r + 1)
      have e3 := hin hy (r + 1)
      have e4 := hin hx (r + 2)
      have e5 := hin hy (r + 2)
      rw [add_assoc] at e2 e3 e4 e5
      have hq4 : IsConvexPolygon ![p r, p (r + 1), p (r + 2), p (r + 3)] := by
        have : ![p r, p (r + 1), p (r + 2), p (r + 3)] =
            fun i : Fin 4 => p (r + Fin.castLE (by norm_num) i) := by
          ext i : 1
          fin_cases i <;> simp
        rw [this]
        exact fun i j k hij hjk => hcyc r (by simpa using hij) (by simpa using hjk)
      have hneg {z} (h : signedArea y x z < 0) : 0 < signedArea x y z := by
        rw [KSets.signedArea_swap]
        linarith
      have hq := isConvexPolygon_four hq4 (hin hy r) e3 e5 (hin hx r) e2 e4 (hneg h3) (hneg h4)
        (hneg h5) (hneg h6)
      refine Or.inr ⟨_, hq, by simp [Fin.forall_fin_succ, hpX, hIX hx, hIX hy], ?_⟩
      have hqp : Set.range ![x, y, p r, p (r + 1), p (r + 2), p (r + 3)] ⊆
          convexHull ℝ (Set.range p) := by
        simp only [Set.range_subset_iff, Fin.forall_fin_succ]
        simp [hpmem, hImem hx, hImem hy]
      refine Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right _
        (convexHull_min hqp (convex_convexHull ℝ _)), fun h7 => ?_⟩
        (X.finite_toSet.subset Set.inter_subset_left)
      have h8 := mem_of_mem_convexHull_of_subset hpc hqp ⟨r + 4, rfl⟩ (h7 (hpmem (r + 4))).2
      obtain ⟨i, hi⟩ := h8
      have h9 : ∀ r : Fin 6, r ≠ r + 4 ∧ r + 1 ≠ r + 4 ∧ r + 2 ≠ r + 4 ∧ r + 3 ≠ r + 4 := by decide
      obtain ⟨n1, n2, n3, n4⟩ := h9 r
      fin_cases i
      · exact (hI.1 hx).2.2 ⟨_, hi.symm⟩
      · exact (hI.1 hy).2.2 ⟨_, hi.symm⟩
      · exact n1 (hinj hi)
      · exact n2 (hinj hi)
      · exact n3 (hinj hi)
      · exact n4 (hinj hi)

/-- **Existence of a hole with five points.** Every set of at least `37` points in the plane, no
three on a line, has a `5`-hole: five of the points are the vertices of a convex pentagon that
contains no other points of the set. J. Matoušek, *Lectures on Discrete Geometry*,
Proposition 3.2.1. -/
theorem exists_isHole_card_five
    (hX : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → x ≠ z → y ≠ z → ¬ Collinear ℝ {x, y, z})
    (hc : 37 ≤ #X) : ∃ Y ⊆ X, #Y = 5 ∧ IsHole (X : Set ℝ²) Y := by
  classical
  obtain ⟨Y, hY, hY6, hYc⟩ := exists_convexIndependent_of_choose_le (k := 6) (by norm_num) hX hc
  obtain ⟨p, hp, hpY⟩ := exists_isConvexPolygon_range_eq hY6
    (fun x hx y hy z hz => hX x (hY hx) y (hY hy) z (hY hz)) hYc
  have hpX (i) : p i ∈ X := hY (mem_coe.1 (hpY ▸ ⟨i, rfl⟩))
  obtain ⟨q, hq, hqX⟩ : ∃ q : Fin 5 → ℝ², IsConvexPolygon q ∧
      IsHole (X : Set ℝ²) (Set.range q) := by
    generalize hn : ((X : Set ℝ²) ∩ convexHull ℝ (Set.range p)).ncard = n
    clear hpY
    induction n using Nat.strong_induction_on generalizing p with
    | _ n ih =>
      rcases exists_isHole_or_exists_lt hX hp hpX with h | ⟨q, hq, hqX, hlt⟩
      · exact h
      · exact ih _ (hn ▸ hlt) q hq hqX rfl
  refine ⟨univ.image q, image_subset_iff.2 fun i _ => hqX.subset ⟨i, rfl⟩,
    hq.card_image (by norm_num), ?_⟩
  rwa [coe_image, coe_univ, Set.image_univ]

end

end TopComb.ConvexPosition
