module

public import TopComb.TolerantTverberg.Centers
public import Mathlib.Tactic.FinCases

/-!
# A planar map without a universal center

Proposition A.3: a continuous map from the simplex with `8` vertices to the plane that has no
universal center with `3` vertices for `r = 2`
(`TopComb.TolerantTverberg.exists_planar_not_isUniversalCenter`). Hence Conjecture A.1 fails
(`TopComb.TolerantTverberg.not_centerConjecture`).

The map is given by one formula on the whole simplex. The vertices are placed on the horizontal axis
at the positions `p v`, and `x = ∑ λ_v p v` is the first coordinate of the image of `λ`. The second
coordinate is

  `height p s λ = ∑_{a, b} s a b · λ_a λ_b · (x - p a)⁺ (p b - x)⁺`,

where `s a b = ± 1` is the side of the edge `ab` for `p a < p b`. Only pairs with `p a < x < p b`
contribute.

* If all pairs `a`, `b` in the support of `λ` with `p a < x < p b` have the same sign `ε`, then the
  height is `ε · (spread p λ) ^ 2`, where `spread p λ = ∑ λ_a (x - p a)⁺` (`height_eq`). The spread
  is `0` only if `λ` is supported on vertices at the position `x`.
* So the image of a face does not contain a vertex `v` outside of the face if all edges of the face
  over `v` are on the same side (`notMem_image_of_sign`).
* On an edge the image is a graph over the segment between its ends, above or below the axis. Two
  edges without common ends have disjoint images if their sides differ, or if their ends do not
  alternate (`disjoint_image_edges`).

With these facts, all candidate centers are checked by `decide`.

The numbering is that of arXiv:2612.30206.
-/

@[expose] public section

open Finset

namespace TopComb.TolerantTverberg

namespace PlanarExample

/-! ### The map for given positions and signs -/

section General

variable {V : Type*} [Fintype V] (p : V → ℝ) (s : V → V → ℝ) {x y : V → ℝ} {A : Set V} {ε : ℝ}

/-- The first coordinate: the affine map with the value `p v` at the vertex `v`. -/
def position (x : V → ℝ) : ℝ := ∑ v, x v * p v

/-- The second coordinate, `∑ s a b λ_a λ_b (x - p a)⁺ (p b - x)⁺`. -/
def height (x : V → ℝ) : ℝ :=
  ∑ a, ∑ b, s a b * ((x a * max (position p x - p a) 0) * (x b * max (p b - position p x) 0))

/-- The planar map with the coordinates `position` and `height`. -/
def planarMap (x : V → ℝ) : Fin 2 → ℝ := ![position p x, height p s x]

/-- The mean distance to the left of the mean position. -/
def spread (x : V → ℝ) : ℝ := ∑ v, x v * max (position p x - p v) 0

theorem continuous_position : Continuous (position p) := by unfold position; fun_prop

theorem continuous_planarMap : Continuous (planarMap p s) := by
  have h := continuous_position p
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact h
  · change Continuous (height p s)
    unfold height
    fun_prop

variable {p s}

/-- The mean distances to the left and to the right of the mean position are equal. -/
theorem sum_right_eq_spread (hx : x ∈ simplex V) :
    ∑ v, x v * max (p v - position p x) 0 = spread p x := by
  rw [← sub_eq_zero, spread, ← sum_sub_distrib]
  have h : ∀ v, x v * max (p v - position p x) 0 - x v * max (position p x - p v) 0 =
      x v * p v - x v * position p x := fun v => by
    rcases le_total (p v) (position p x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  rw [sum_congr rfl fun v _ => h v, sum_sub_distrib, ← sum_mul, hx.2, one_mul]
  exact sub_self _

theorem spread_nonneg (hx : x ∈ simplex V) : 0 ≤ spread p x :=
  sum_nonneg fun v _ => mul_nonneg (hx.1 v) (le_max_right _ _)

/-- If the spread is `0`, the support is contained in one position. -/
theorem eq_position_of_spread_eq_zero (hx : x ∈ simplex V) (h : spread p x = 0) {v : V}
    (hv : x v ≠ 0) : p v = position p x := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hx.1 v) (le_max_right _ _)).1 h v (mem_univ v)
  have h2 := (sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (hx.1 v) (le_max_right _ _)).1 ((sum_right_eq_spread hx).trans h) v (mem_univ v)
  have h1 := max_eq_right_iff.1 ((mul_eq_zero.1 h1).resolve_left hv)
  have h2 := max_eq_right_iff.1 ((mul_eq_zero.1 h2).resolve_left hv)
  linarith

/-- If all edges over the point have the sign `ε`, the height is `ε` times the square of the
spread. -/
theorem height_eq (hx : x ∈ face A)
    (h : ∀ a ∈ A, ∀ b ∈ A, p a < position p x → position p x < p b → s a b = ε) :
    height p s x = ε * spread p x ^ 2 := by
  have key : height p s x = ∑ a, ∑ b,
      ε * ((x a * max (position p x - p a) 0) * (x b * max (p b - position p x) 0)) := by
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    by_cases ha : a ∈ A
    swap; · simp [hx.2 a ha]
    by_cases hb : b ∈ A
    swap; · simp [hx.2 b hb]
    rcases le_or_gt (position p x) (p a) with ha' | ha'
    · simp [max_eq_right (sub_nonpos.2 ha')]
    rcases le_or_gt (p b) (position p x) with hb' | hb'
    · simp [max_eq_right (sub_nonpos.2 hb')]
    rw [h a ha b hb ha' hb']
  simp only [key, ← mul_sum, ← sum_mul, sum_right_eq_spread hx.1]
  rw [← spread]
  ring

/-- A vertex `v` is mapped to the point `(p v, 0)` of the axis. -/
theorem planarMap_of_mem_face_singleton {v : V} (hx : x ∈ face {v}) :
    position p x = p v ∧ height p s x = 0 := by
  have h1 : position p x = p v := by
    have h : ∀ w, x w * p w = x w * p v := fun w => by
      by_cases hw : w = v
      · rw [hw]
      · rw [hx.2 w hw, zero_mul, zero_mul]
    rw [position, sum_congr rfl fun w _ => h w, ← sum_mul, hx.1.2, one_mul]
  refine ⟨h1, ?_⟩
  rw [height_eq (ε := 0) hx, zero_mul]
  rintro a rfl b - hab
  exact absurd h1 hab.ne'

/-- The image of a face does not meet the image of a vertex `v` outside of the face if all edges of
the face over `v` are on the same side. -/
theorem notMem_image_of_sign (hp : p.Injective) {v : V} (hv : v ∉ A) (hε : ε ≠ 0)
    (h : ∀ a ∈ A, ∀ b ∈ A, p a < p v → p v < p b → s a b = ε) :
    planarMap p s '' face A ∩ planarMap p s '' face {v} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
  obtain ⟨h1, h2⟩ := planarMap_of_mem_face_singleton (p := p) (s := s) hy
  have hpos : position p x = p v := (congrFun hxy 0).symm.trans h1
  have hh : height p s x = 0 := (congrFun hxy 1).symm.trans h2
  rw [height_eq hx (by rwa [hpos])] at hh
  have hs : spread p x = 0 := by simpa [hε] using hh
  obtain ⟨w, hw⟩ : ∃ w, x w ≠ 0 := by
    by_contra! hcon
    simpa [hcon] using hx.1.2
  have hwv : w = v := hp ((eq_position_of_spread_eq_zero hx.1 hs hw).trans hpos)
  exact hw (hx.2 w (hwv ▸ hv))

/-! ### Edges -/

/-- The coordinates of a point on an edge `ab`: the position `x` lies between the ends, the spread
is `(x - p a) (p b - x) / (p b - p a)`, and the height is its square with the sign of the edge. -/
theorem edge_coordinates {a b : V} (hab : p a < p b) (hx : x ∈ face {a, b}) :
    p a ≤ position p x ∧ position p x ≤ p b ∧
      (p b - p a) * spread p x = (position p x - p a) * (p b - position p x) ∧
      height p s x = s a b * spread p x ^ 2 := by
  classical
  have hne : a ≠ b := fun h => hab.ne (congrArg p h)
  have hsum : ∀ g : V → ℝ, ∑ v, x v * g v = x a * g a + x b * g b := fun g => by
    rw [← sum_pair hne (f := fun v => x v * g v)]
    refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
    rw [hx.2 v (by simpa using hv), zero_mul]
  have h1 : x a + x b = 1 := by simpa [hx.1.2] using (hsum fun _ => 1).symm
  have hpos : position p x = x a * p a + x b * p b := hsum p
  have ha := hx.1.1 a
  have hb := hx.1.1 b
  have hl : position p x - p a = x b * (p b - p a) := by
    rw [hpos]; linear_combination (p a) * h1
  have hr : p b - position p x = x a * (p b - p a) := by
    rw [hpos]; linear_combination (-p b) * h1
  have hl0 : 0 ≤ position p x - p a := hl ▸ mul_nonneg hb (sub_pos.2 hab).le
  have hr0 : 0 ≤ p b - position p x := hr ▸ mul_nonneg ha (sub_pos.2 hab).le
  refine ⟨by linarith, by linarith, ?_, height_eq hx ?_⟩
  · rw [spread, hsum fun v => max (position p x - p v) 0, max_eq_left hl0,
      max_eq_right (by linarith), hr]
    ring
  · rintro c (rfl | rfl) d (rfl | rfl) h1 h2
    · linarith
    · rfl
    · linarith
    · linarith

/-- Over a segment inside of a longer segment, the graph of the longer edge is higher. -/
theorem spread_lt_of_nested {a b c d : V} (hac : p a < p c) (hcd : p c < p d) (hdb : p d < p b)
    (hx : x ∈ face {a, b}) (hy : y ∈ face {c, d}) (hxy : position p x = position p y) :
    spread p y < spread p x := by
  obtain ⟨-, -, h1, -⟩ := edge_coordinates (s := fun _ _ => 0) (hac.trans (hcd.trans hdb)) hx
  obtain ⟨h2, h3, h4, -⟩ := edge_coordinates (s := fun _ _ => 0) hcd hy
  rw [hxy] at h1
  set z := position p y
  have hu : 0 ≤ z - p c := by linarith
  have hw : 0 ≤ p d - z := by linarith
  have hP : 0 < p c - p a := by linarith
  have hQ : 0 < p b - p d := by linarith
  have key : 0 < (p b - p a) * (p d - p c) * (spread p x - spread p y) := by
    have : (p b - p a) * (p d - p c) * (spread p x - spread p y) =
        (p b - p d) * (z - p c) ^ 2 + (p c - p a) * (p d - z) ^ 2 +
          (p c - p a) * (p b - p d) * (p d - p c) := by
      linear_combination (p d - p c) * h1 - (p b - p a) * h4
    rw [this]
    have := mul_pos (mul_pos hP hQ) (sub_pos.2 hcd)
    positivity
  have h5 : 0 < (p b - p a) * (p d - p c) := mul_pos (by linarith) (by linarith)
  linarith [(mul_pos_iff_of_pos_left h5).1 key]

/-- Two edges `ab` and `cd` without common ends have disjoint images if they are on different sides,
or if their ends do not alternate on the axis. -/
theorem disjoint_image_edges {a b c d : V} (hab : p a < p b) (hcd : p c < p d)
    (hac : p a ≠ p c) (had : p a ≠ p d) (hbc : p b ≠ p c) (hbd : p b ≠ p d)
    (hs : ∀ v w, s v w = 1 ∨ s v w = -1)
    (h : s a b ≠ s c d ∨ p b < p c ∨ p d < p a ∨ (p a < p c ∧ p d < p b) ∨
      (p c < p a ∧ p b < p d)) :
    planarMap p s '' face {a, b} ∩ planarMap p s '' face {c, d} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
  have hpos : position p x = position p y := (congrFun hxy 0).symm
  have hh : height p s x = height p s y := (congrFun hxy 1).symm
  obtain ⟨hx1, hx2, hx3, hx4⟩ := edge_coordinates (s := s) hab hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := edge_coordinates (s := s) hcd hy
  have hx0 := spread_nonneg (p := p) hx.1
  have hy0 := spread_nonneg (p := p) hy.1
  rw [hx4, hy4] at hh
  by_cases hss : s a b = s c d
  · have hsp : spread p x = spread p y := by
      rw [hss] at hh
      have : s c d ≠ 0 := by rcases hs c d with h | h <;> rw [h] <;> norm_num
      exact (pow_left_inj₀ hx0 hy0 two_ne_zero).1 (mul_left_cancel₀ this hh)
    rcases h with h | h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h hss
    · linarith
    · linarith
    · exact (spread_lt_of_nested h1 hcd h2 hx hy hpos).ne' hsp
    · exact (spread_lt_of_nested h1 hab h2 hy hx hpos.symm).ne hsp
  · have h0 : spread p x = 0 ∧ spread p y = 0 := by
      rcases hs a b with h1 | h1 <;> rcases hs c d with h2 | h2 <;> rw [h1, h2] at hh hss
      · exact absurd rfl hss
      · constructor <;> nlinarith
      · constructor <;> nlinarith
      · exact absurd rfl hss
    rw [h0.1, mul_zero] at hx3
    rw [h0.2, mul_zero, ← hpos] at hy3
    rcases mul_eq_zero.1 hx3.symm with h1 | h1 <;> rcases mul_eq_zero.1 hy3.symm with h2 | h2
    · exact hac (by linarith)
    · exact had (by linarith)
    · exact hbc (by linarith)
    · exact hbd (by linarith)

end General

/-! ### The example -/

/-- The lower edges `ab`, `a < b`, of the example. The vertices `L₁, …, L₄, R₁, …, R₄` are
`0, …, 7`; the edge `L_i R_j` is lower if `|i - j| = 1` or `i = j ∈ {1, 4}`, condition (A.3). -/
def IsLower (a b : Fin 8) : Bool :=
  decide (a.1 < 4 ∧ 4 ≤ b.1 ∧
    (b.1 = a.1 + 3 ∨ b.1 = a.1 + 5 ∨ (a.1 = 0 ∧ b.1 = 4) ∨ (a.1 = 3 ∧ b.1 = 7)))

/-- The positions `1, …, 8` of the vertices, condition (A.2). -/
def pos (v : Fin 8) : ℝ := (v : ℕ) + 1

/-- The sign of a side: `-1` for lower and `1` for upper edges. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- The map of Proposition A.3. -/
def planarExample : (Fin 8 → ℝ) → Fin 2 → ℝ := planarMap pos fun a b => sign (IsLower a b)

theorem pos_lt_pos {a b : Fin 8} : pos a < pos b ↔ a < b := by simp [pos]

theorem pos_injective : pos.Injective := fun a b h => by
  simpa [pos, Fin.ext_iff] using h

theorem sign_eq (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem sign_injective : sign.Injective := by
  intro a b h
  cases a <;> cases b <;> simp [sign] at h ⊢ <;> norm_num at h

/-- All edges over the vertex `v` with ends in `S` are on the same side. -/
def SameSide (S : Finset (Fin 8)) (v : Fin 8) : Prop :=
  ∃ e : Bool, ∀ a ∈ S, ∀ b ∈ S, a < v → v < b → IsLower a b = e

/-- The edges `ab` and `cd` are on different sides, or their ends do not alternate. -/
def Apart (a b c d : Fin 8) : Prop :=
  IsLower a b ≠ IsLower c d ∨ b < c ∨ d < a ∨ (a < c ∧ d < b) ∨ (c < a ∧ b < d)

instance (S : Finset (Fin 8)) (v : Fin 8) : Decidable (SameSide S v) := by
  unfold SameSide; infer_instance

instance (a b c d : Fin 8) : Decidable (Apart a b c d) := by unfold Apart; infer_instance

theorem image_inter_eq_empty_of_sameSide {S : Finset (Fin 8)} {v : Fin 8} (hv : v ∉ S)
    (h : SameSide S v) :
    planarExample '' face (S : Set (Fin 8)) ∩ planarExample '' face {v} = ∅ := by
  obtain ⟨e, he⟩ := h
  refine notMem_image_of_sign pos_injective (by simpa using hv) (ε := sign e) ?_ ?_
  · rcases sign_eq e with h | h <;> rw [h] <;> norm_num
  · intro a ha b hb hav hvb
    rw [he a ha b hb (pos_lt_pos.1 hav) (pos_lt_pos.1 hvb)]

theorem image_inter_eq_empty_of_apart {a b c d : Fin 8} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h : Apart a b c d) :
    planarExample '' face {a, b} ∩ planarExample '' face {c, d} = ∅ := by
  refine disjoint_image_edges (pos_lt_pos.2 hab) (pos_lt_pos.2 hcd) (pos_injective.ne hac)
    (pos_injective.ne had) (pos_injective.ne hbc) (pos_injective.ne hbd) (fun _ _ => sign_eq _) ?_
  simpa only [pos_lt_pos, sign_injective.ne_iff, Apart] using h

/-- Candidate centers with parts of `3` and `0` vertices: some vertex outside of the triangle is not
covered by it. -/
theorem exists_sameSide : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
    ∃ v, v ∉ ({a, b, c} : Finset (Fin 8)) ∧ SameSide {a, b, c} v := by
  decide +kernel

/-- Candidate centers with parts of `2` and `1` vertices: for some vertex `v` outside, the triangle
`abv` does not cover `c`, and the edges `ab` and `cv` are disjoint. -/
theorem exists_sameSide_apart : ∀ a b c : Fin 8, a < b → c ≠ a → c ≠ b →
    ∃ v, v ∉ ({a, b, c} : Finset (Fin 8)) ∧ SameSide {a, b, v} c ∧
      Apart a b (min c v) (max c v) := by
  decide +kernel

/-- For every candidate center `(A, B)` in which `A` is the larger part, some vertex can be added to
neither part. -/
theorem exists_blocking {A B : Finset (Fin 8)} (hd : Disjoint A B) (hcard : #A + #B = 3)
    (hB : #B ≤ 1) : ∃ v, v ∉ A ∧ v ∉ B ∧
      planarExample '' face (insert v (A : Set (Fin 8))) ∩
        planarExample '' face (B : Set (Fin 8)) = ∅ ∧
      planarExample '' face (A : Set (Fin 8)) ∩
        planarExample '' face (insert v (B : Set (Fin 8))) = ∅ := by
  obtain hB0 | hB1 : #B = 0 ∨ #B = 1 := by omega
  · obtain rfl := card_eq_zero.1 hB0
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 (show #A = 3 by simpa using hcard)
    obtain ⟨v, hv, h⟩ := exists_sameSide a b c hab hac hbc
    refine ⟨v, hv, by simp, by simp, ?_⟩
    simpa only [coe_empty, insert_empty_eq] using image_inter_eq_empty_of_sameSide hv h
  · obtain ⟨c, rfl⟩ := card_eq_one.1 hB1
    obtain ⟨a, b, hab, rfl⟩ : ∃ a b, a < b ∧ A = {a, b} := by
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (show #A = 2 by omega)
      rcases hab.lt_or_gt with h | h
      · exact ⟨a, b, h, rfl⟩
      · exact ⟨b, a, h, pair_comm a b⟩
    have hc : c ≠ a ∧ c ≠ b := by simpa [eq_comm] using hd
    obtain ⟨v, hv, h1, h2⟩ := exists_sameSide_apart a b c hab hc.1 hc.2
    simp only [mem_insert, mem_singleton, not_or] at hv
    refine ⟨v, by simp [hv.1, hv.2.1], by simp [hv.2.2], ?_, ?_⟩
    · have h3 : c ∉ ({a, b, v} : Finset (Fin 8)) := by simp [hc.1, hc.2, Ne.symm hv.2.2]
      have h4 : insert v (({a, b} : Finset (Fin 8)) : Set (Fin 8)) =
          (({a, b, v} : Finset (Fin 8)) : Set (Fin 8)) := by
        ext w; simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [h4, coe_singleton]
      exact image_inter_eq_empty_of_sameSide h3 h1
    · have h3 : insert v ((({c} : Finset (Fin 8))) : Set (Fin 8)) = {min c v, max c v} := by
        rw [coe_singleton]
        rcases le_total c v with h | h
        · rw [min_eq_left h, max_eq_right h, Set.pair_comm]
        · rw [min_eq_right h, max_eq_left h]
      rw [h3, coe_pair]
      refine image_inter_eq_empty_of_apart hab (min_lt_max.2 (Ne.symm hv.2.2)) ?_ ?_ ?_ ?_ h2
      all_goals first
        | rcases min_choice c v with h | h <;> rw [h] <;> tauto
        | rcases max_choice c v with h | h <;> rw [h] <;> tauto

end PlanarExample

open PlanarExample

/-- **Proposition A.3 of arXiv:2612.30206.** There is a continuous map from the simplex with `8`
vertices to `ℝ²` that has no universal center with `3` vertices for `r = 2`. -/
theorem exists_planar_not_isUniversalCenter : ∃ f : (Fin 8 → ℝ) → Fin 2 → ℝ, Continuous f ∧
    ¬ ∃ C : Fin 2 → Finset (Fin 8), ∑ i, #(C i) = 3 ∧ IsUniversalCenter f C := by
  refine ⟨planarExample, continuous_planarMap _ _, ?_⟩
  rintro ⟨C, hC, hd, h⟩
  rw [Fin.sum_univ_two] at hC
  have h01 : Disjoint (C 0) (C 1) := hd (by decide)
  obtain ⟨v, hv0, hv1, h0, h1⟩ : ∃ v, v ∉ C 0 ∧ v ∉ C 1 ∧
      planarExample '' face (insert v (C 0 : Set (Fin 8))) ∩
        planarExample '' face (C 1 : Set (Fin 8)) = ∅ ∧
      planarExample '' face (C 0 : Set (Fin 8)) ∩
        planarExample '' face (insert v (C 1 : Set (Fin 8))) = ∅ := by
    rcases le_or_gt #(C 1) 1 with h | h
    · exact exists_blocking h01 hC h
    · obtain ⟨v, h1, h0, h2, h3⟩ := exists_blocking h01.symm (by omega) (by omega)
      exact ⟨v, h0, h1, by rwa [Set.inter_comm], by rwa [Set.inter_comm]⟩
  obtain ⟨j, y, hy⟩ := h v (by simp [Fin.forall_fin_two, hv0, hv1])
  simp only [Set.mem_iInter, Fin.forall_fin_two] at hy
  fin_cases j
  · exact Set.eq_empty_iff_forall_notMem.1 h0 y (by simpa using hy)
  · exact Set.eq_empty_iff_forall_notMem.1 h1 y (by simpa using hy)

/-- Conjecture A.1 fails for `r = d = 2` and `8` vertices. -/
theorem not_centerConjectureAt : ¬ CenterConjectureAt 2 2 8 := by
  intro h
  obtain ⟨f, hf, hf'⟩ := exists_planar_not_isUniversalCenter
  exact hf' (h f hf.continuousOn)

/-- **Conjecture A.1 of arXiv:2612.30206 does not hold.** -/
theorem not_centerConjecture : ¬ CenterConjecture := fun h =>
  not_centerConjectureAt (h 2 2 8 Nat.prime_two.isPrimePow (by norm_num) (by norm_num))

end TopComb.TolerantTverberg
