module

public import TopComb.PolyhedralSpaces.PolyhedralAtlas

/-!
# Segments in one-dimensional spaces with polar coordinates

The spaces of directions of a surface are circles, and those of a polygon are arcs. This file treats
one-dimensional spaces with polar coordinates of curvature `κ`: two different directions at a point
have the distance `π`. Distances less than `π / √κ` are considered. A point `m` lies *between* `p`
and `q` if `dist p m + dist m q = dist p q`.

* `ConeCharts.IsOneDimensional`, `isOneDimensional_of_isSphereLike`.
* `ConeCharts.dist_eq_sub_of_between`: the points between two points are linearly ordered.
* `ConeCharts.IsOneDimensional.exists_finite_net`: a compact polyhedral subset contains finitely
  many points such that every other point lies between two of them.
* `IsAdjacent κ Z p q`: neighbours in a set `Z`; `ConeCharts.exists_isAdjacent`: a point that lies
  between two points of a finite set `Z` belongs to `Z` or lies between two neighbours.
* `ConeCharts.IsOneDimensional.between_cases`: a point at distance less than `π / √κ` from a point
  between `p` and `q` lies on the side of `p` or on the side of `q`.
-/

@[expose] public section

open Set Filter Real TauCeti TopComb.MetricCones
open scoped Topology

namespace TopComb.PolyhedralSpaces

universe u

/-- The points `p` and `q` are **neighbours** in the set `Z`: they are different points of `Z` at a
distance less than `π / √κ`, and there is no other point of `Z` between them. -/
structure IsAdjacent (κ : ℝ) {X : Type*} [MetricSpace X] (Z : Set X) (p q : X) : Prop where
  left_mem : p ∈ Z
  right_mem : q ∈ Z
  ne : p ≠ q
  lt : √κ * dist p q < π
  eq_or_eq : ∀ m ∈ Z, dist p m + dist m q = dist p q → m = p ∨ m = q

theorem IsAdjacent.symm {κ : ℝ} {X : Type*} [MetricSpace X] {Z : Set X} {p q : X}
    (h : IsAdjacent κ Z p q) : IsAdjacent κ Z q p where
  left_mem := h.right_mem
  right_mem := h.left_mem
  ne := h.ne.symm
  lt := dist_comm p q ▸ h.lt
  eq_or_eq m hm hd := (h.eq_or_eq m hm (by
    rw [dist_comm p m, dist_comm m q, dist_comm p q]
    linarith)).symm

namespace ConeCharts

variable {κ : ℝ} {X : Type*} [MetricSpace X] {K : ConeCharts κ X} {p q m a b w : X} {S Z : Set X}

theorem sqrt_mul_lt_of_le {r s : ℝ} (h : r ≤ s) (hs : √κ * s < π) : √κ * r < π :=
  (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg κ)).trans_lt hs

/-- The points between `p` and `q` are the points on the segment in the direction of `q`. -/
theorem exp_eq_of_between (hpq : √κ * dist p q < π) {v : K.Base p}
    (hv : K.exp p (dist p q) v = q) (h : dist p m + dist m q = dist p q) :
    K.exp p (dist p m) v = m := by
  have h0 := dist_nonneg (x := p) (y := m)
  have h1 := dist_nonneg (x := m) (y := q)
  have hm : √κ * dist p m < π := sqrt_mul_lt_of_le (by linarith) hpq
  refine (K.eq_of_between hpq h ?_ ?_).symm
  · exact K.dist_exp h0 hm.le v
  · conv_lhs => rw [← hv]
    rw [dist_exp_exp_same h0 hm.le dist_nonneg hpq.le, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

/-- **The order of the points between two points.** -/
theorem dist_eq_sub_of_between (K : ConeCharts κ X) (hpq : √κ * dist p q < π)
    (ha : dist p a + dist a q = dist p q) (hb : dist p b + dist b q = dist p q)
    (hab : dist p a ≤ dist p b) : dist a b = dist p b - dist p a := by
  by_cases hne : p = q
  · subst hne
    rw [dist_self] at ha hb
    have h1 := dist_nonneg (x := p) (y := a)
    have h2 := dist_nonneg (x := p) (y := b)
    have h3 := dist_nonneg (x := a) (y := p)
    have h4 := dist_nonneg (x := b) (y := p)
    rw [← dist_eq_zero.1 (by linarith : dist p a = 0),
      ← dist_eq_zero.1 (by linarith : dist p b = 0)]
    simp
  obtain ⟨v, hv⟩ := K.exists_exp_eq hne hpq
  have ha' : √κ * dist p a < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := a) (y := q)]) hpq
  have hb' : √κ * dist p b < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := b) (y := q)]) hpq
  have h := dist_exp_exp_same (K := K) (w := v) dist_nonneg ha'.le dist_nonneg hb'.le
  rw [exp_eq_of_between hpq hv ha, exp_eq_of_between hpq hv hb] at h
  rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]

/-- **Convexity**: points between two points of a polyhedral set at a distance less than `π / √κ`
belong to the set. -/
theorem mem_of_between (K : ConeCharts κ X) (hS : IsPolyhedralSet S) (hp : p ∈ S) (hq : q ∈ S)
    (hpq : √κ * dist p q < π) (h : dist p m + dist m q = dist p q) : m ∈ S := by
  obtain ⟨H, -, rfl⟩ := hS
  by_cases hne : p = q
  · subst hne
    rw [dist_self] at h
    rwa [← dist_eq_zero.1 (by
      linarith [dist_nonneg (x := p) (y := m), dist_nonneg (x := m) (y := p)]
      : dist p m = 0)]
  obtain ⟨v, hv⟩ := K.exists_exp_eq hne hpq
  rw [← exp_eq_of_between hpq hv h]
  exact exp_mem_polyhedron hp hpq (hv.symm ▸ hq)
    ⟨dist_nonneg, by linarith [dist_nonneg (x := m) (y := q)]⟩

/-- There is a point with given distances between two points at a distance less than `π / √κ`. -/
theorem exists_between (K : ConeCharts κ X) (hpq : √κ * dist p q < π) {t : ℝ}
    (ht : t ∈ Icc 0 (dist p q)) : ∃ m, dist p m = t ∧ dist m q = dist p q - t := by
  by_cases hne : p = q
  · subst hne
    rw [dist_self] at ht ⊢
    exact ⟨p, by simp [le_antisymm ht.2 ht.1]⟩
  obtain ⟨v, hv⟩ := K.exists_exp_eq hne hpq
  have ht' := sqrt_mul_lt_of_le ht.2 hpq
  refine ⟨K.exp p t v, K.dist_exp ht.1 ht'.le v, ?_⟩
  conv_lhs => rw [← hv]
  rw [dist_exp_exp_same ht.1 ht'.le dist_nonneg hpq.le, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 ht.2)]

/-! ### Neighbours in a finite set -/

/-- A point between two points of a finite set `Z` belongs to `Z` or lies between two neighbours. -/
theorem exists_isAdjacent (K : ConeCharts κ X) (hZ : Z.Finite) (hw : w ∉ Z)
    (h : ∃ p ∈ Z, ∃ q ∈ Z, √κ * dist p q < π ∧ dist p w + dist w q = dist p q) :
    ∃ p q, IsAdjacent κ Z p q ∧ dist p w + dist w q = dist p q := by
  let W : Set (X × X) := {z ∈ Z ×ˢ Z | √κ * dist z.1 z.2 < π ∧
    dist z.1 w + dist w z.2 = dist z.1 z.2}
  have hW : W.Finite := (hZ.prod hZ).subset (sep_subset _ _)
  have hne : W.Nonempty := by
    obtain ⟨p, hp, q, hq, h1, h2⟩ := h
    exact ⟨(p, q), ⟨hp, hq⟩, h1, h2⟩
  obtain ⟨⟨p, q⟩, ⟨⟨hp, hq⟩, h1, h2⟩, hmin⟩ := W.exists_min_image (fun z => dist z.1 z.2) hW hne
  have hp : p ∈ Z := hp
  have hq : q ∈ Z := hq
  have h1 : √κ * dist p q < π := h1
  have h2 : dist p w + dist w q = dist p q := h2
  have hpw : 0 < dist p w := dist_pos.2 fun h => hw (h ▸ hp)
  have hwq : 0 < dist w q := dist_pos.2 fun h => hw (h ▸ hq)
  refine ⟨p, q, ⟨hp, hq, fun h => ?_, h1, fun m hm h3 => ?_⟩, h2⟩
  · rw [h, dist_self] at h2
    rw [h] at hpw
    linarith
  by_contra! hcon
  have hpm : 0 < dist p m := dist_pos.2 hcon.1.symm
  have hmq : 0 < dist m q := dist_pos.2 hcon.2
  rcases le_total (dist p m) (dist p w) with hle | hle
  · have h4 := K.dist_eq_sub_of_between h1 h3 h2 hle
    have h5 : dist p q ≤ dist m q :=
      hmin (m, q) ⟨⟨hm, hq⟩, sqrt_mul_lt_of_le (by linarith) h1, by
        change dist m w + dist w q = dist m q
        linarith⟩
    linarith
  · have h4 := K.dist_eq_sub_of_between h1 h2 h3 hle
    have h5 : dist p q ≤ dist p m :=
      hmin (p, m) ⟨⟨hp, hm⟩, sqrt_mul_lt_of_le (by linarith) h1, by
        change dist p w + dist w m = dist p m
        linarith⟩
    linarith

/-- A point strictly between two neighbours of `Z` does not belong to `Z`. -/
theorem _root_.TopComb.PolyhedralSpaces.IsAdjacent.notMem (h : IsAdjacent κ Z p q)
    (hw : dist p w + dist w q = dist p q) (hp : w ≠ p) (hq : w ≠ q) : w ∉ Z := fun hwZ =>
  (h.eq_or_eq w hwZ hw).elim hp hq

/-! ### One-dimensional spaces -/

variable (K) in
/-- The space is **one-dimensional**: there are at most two directions at each point, and two
different directions have the distance `π`. -/
def IsOneDimensional : Prop :=
  ∀ (p : X) (v w : K.Base p), v ≠ w → dist v w = π ∧ ∀ u, u = v ∨ u = w

namespace IsOneDimensional

variable (hK : K.IsOneDimensional)
include hK

/-- Let `w` lie strictly between `p` and `q`. A point `a` at distance less than `π / √κ` from `w`
lies on the side of `p` or on the side of `q`. -/
theorem between_cases (hpq : √κ * dist p q < π) (hw : dist p w + dist w q = dist p q) (hp : w ≠ p)
    (hq : w ≠ q) (ha : √κ * dist w a < π) :
    (dist w a + dist a p = dist w p ∨ dist w p + dist p a = dist w a) ∨
      (dist w a + dist a q = dist w q ∨ dist w q + dist q a = dist w a) := by
  by_cases haw : w = a
  · subst haw
    simp
  obtain ⟨v, v', hvv, hv, hv'⟩ := K.exists_directions_of_between hp hq hpq hw
  obtain ⟨u, hu⟩ := K.exists_exp_eq haw ha
  have hp' : √κ * dist w p < π := by
    rw [dist_comm w p]
    exact sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := w) (y := q)]) hpq
  have hq' : √κ * dist w q < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := p) (y := w)]) hpq
  have key {b : X} {v : K.Base w} (hb : √κ * dist w b < π) (hv : K.exp w (dist w b) v = b)
      (huv : u = v) : dist w a + dist a b = dist w b ∨ dist w b + dist b a = dist w a := by
    subst huv
    have h := dist_exp_exp_same (K := K) (w := u) dist_nonneg ha.le dist_nonneg hb.le
    rw [hu, hv] at h
    rcases le_total (dist w a) (dist w b) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)] at h
      exact .inl (by linarith)
    · rw [abs_of_nonneg (sub_nonneg.2 hle)] at h
      exact .inr (by rw [dist_comm b a]; linarith)
  have hne : v ≠ v' := by
    rintro rfl
    rw [dist_self] at hvv
    exact pi_pos.ne hvv
  rcases (hK w v v' hne).2 u with h | h
  · exact .inl (key hp' hv h)
  · exact .inr (key hq' hv' h)

/-- A set of directions in a one-dimensional space is finite. -/
theorem finite_base (p : X) : Finite (K.Base p) := by
  by_cases h : ∃ v w : K.Base p, v ≠ w
  · obtain ⟨v, w, h⟩ := h
    refine Set.finite_univ_iff.1 ((Set.toFinite {v, w}).subset fun u _ => ?_)
    exact (hK p v w h).2 u
  · push Not at h
    have : Subsingleton (K.Base p) := ⟨h⟩
    infer_instance

/-- **Finite nets**: a compact polyhedral set in a one-dimensional space contains finitely many
points such that every point of the set lies between two of them at a distance less than `π /
√κ`. -/
theorem exists_finite_net (hS : IsPolyhedralSet S) (hc : IsCompact S) :
    ∃ N ⊆ S, N.Finite ∧ ∀ w ∈ S, ∃ p ∈ N, ∃ q ∈ N, √κ * dist p q < π ∧
      dist p w + dist w q = dist p q := by
  refine hc.induction_on (p := fun S' => ∃ N ⊆ S, N.Finite ∧ ∀ w ∈ S', ∃ p ∈ N, ∃ q ∈ N,
    √κ * dist p q < π ∧ dist p w + dist w q = dist p q) ?_ ?_ ?_ ?_
  · exact ⟨∅, empty_subset _, finite_empty, fun _ h => absurd h (notMem_empty _)⟩
  · rintro S₁ S₂ h ⟨N, hN, hf, h2⟩
    exact ⟨N, hN, hf, fun w hw => h2 w (h hw)⟩
  · rintro S₁ S₂ ⟨N₁, hN₁, hf₁, h1⟩ ⟨N₂, hN₂, hf₂, h2⟩
    refine ⟨N₁ ∪ N₂, union_subset hN₁ hN₂, hf₁.union hf₂, ?_⟩
    rintro w (hw | hw)
    · obtain ⟨p, hp, q, hq, h⟩ := h1 w hw
      exact ⟨p, .inl hp, q, .inl hq, h⟩
    · obtain ⟨p, hp, q, hq, h⟩ := h2 w hw
      exact ⟨p, .inr hp, q, .inr hq, h⟩
  · intro p hp
    have := hK.finite_base p
    obtain ⟨δ, hδ, hδ0⟩ := ((eventually_forall_mem_Ioo
      (K.hasDirections_directions hS hp)).and self_mem_nhdsWithin).exists
    have hδ0 : 0 < δ := hδ0
    obtain ⟨r, ⟨hr0, hrκ⟩, hr⟩ := ((eventually_radius κ).and (Ioo_mem_nhdsGT hδ0)).exists
    refine ⟨S ∩ Metric.ball p r, inter_mem_nhdsWithin S (Metric.ball_mem_nhds p hr0),
      insert p ((fun v => K.exp p r v) '' K.directions S p), ?_, (Set.toFinite _).insert p, ?_⟩
    · refine insert_subset hp ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (hδ r hr v).2 hv
    · rintro w ⟨hwS, hw⟩
      rw [Metric.mem_ball'] at hw
      by_cases hpw : p = w
      · subst hpw
        exact ⟨p, mem_insert _ _, p, mem_insert _ _, by simpa using pi_pos, by simp⟩
      have hwκ := sqrt_mul_lt_of_le hw.le hrκ
      obtain ⟨v, hv⟩ := K.exists_exp_eq hpw hwκ
      have hvS : v ∈ K.directions S p :=
        (hδ _ ⟨dist_pos.2 hpw, hw.trans hr.2⟩ v).1 (hv.symm ▸ hwS)
      have h1 := K.dist_exp hr0.le hrκ.le v
      have h2 := dist_exp_exp_same (K := K) (w := v) dist_nonneg hwκ.le hr0.le hrκ.le
      rw [hv, abs_sub_comm, abs_of_nonneg (by linarith)] at h2
      refine ⟨p, mem_insert _ _, _, mem_insert_of_mem _ ⟨v, hvS, rfl⟩, by rwa [h1], ?_⟩
      change dist p w + dist w (K.exp p r v) = dist p (K.exp p r v)
      rw [h1, h2]
      ring

/-! #### Neighbours in one-dimensional spaces -/

/-- Let `w` lie strictly between the neighbours `p` and `q`. If `n` is another point of `Z`, then
one of the points `p` and `q` lies between `w` and `n`. -/
theorem side (h : IsAdjacent κ Z p q) (hw : dist p w + dist w q = dist p q) (hp : w ≠ p)
    (hq : w ≠ q) {n : X} (hn : n ∈ Z) (hwn : √κ * dist w n < π) :
    dist w p + dist p n = dist w n ∨ dist w q + dist q n = dist w n := by
  have h1 := dist_pos.2 hp
  have h2 := dist_pos.2 hq
  have h3 := dist_comm p w
  have h4 := dist_comm q w
  rcases hK.between_cases h.lt hw hp hq hwn with (h5 | h5) | h5 | h5
  · rcases h.eq_or_eq n hn (by
      linarith [dist_triangle p n q, dist_triangle n w q, dist_comm p n, dist_comm n w])
      with rfl | rfl
    · simp
    · linarith [dist_comm n p]
  · exact .inl h5
  · rcases h.eq_or_eq n hn (by
      linarith [dist_triangle p n q, dist_triangle p w n, dist_comm p n, dist_comm n w])
      with rfl | rfl
    · linarith [dist_comm n q]
    · simp
  · exact .inr h5

/-- Let `w` lie strictly between the neighbours `p` and `q` and between the points `n` and `n'` of
`Z`. Then `p` and `q` lie on different sides. -/
theorem sides (h : IsAdjacent κ Z p q) (hw : dist p w + dist w q = dist p q) (hp : w ≠ p)
    (hq : w ≠ q) {n n' : X} (hn : n ∈ Z) (hn' : n' ∈ Z) (hnn : √κ * dist n n' < π)
    (hwn : dist n w + dist w n' = dist n n') :
    (dist w p + dist p n = dist w n ∧ dist w q + dist q n' = dist w n') ∨
      (dist w q + dist q n = dist w n ∧ dist w p + dist p n' = dist w n') := by
  have h1 := dist_pos.2 hp
  have h2 := dist_pos.2 hq
  have h3 := dist_comm n w
  have hn1 : √κ * dist w n < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := w) (y := n')]) hnn
  have hn2 : √κ * dist w n' < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := n) (y := w)]) hnn
  rcases hK.side h hw hp hq hn hn1 with h5 | h5 <;> rcases hK.side h hw hp hq hn' hn2 with h6 | h6
  · linarith [dist_triangle n p n', dist_comm n p]
  · exact .inl ⟨h5, h6⟩
  · exact .inr ⟨h5, h6⟩
  · linarith [dist_triangle n q n', dist_comm n q]

/-- If a polyhedral set contains a point strictly between two neighbours `p` and `q` in `Z` and if
this point lies between two points of `Z` in the set, then the set contains `p` and `q`. -/
theorem mem_and_mem (h : IsAdjacent κ Z p q) (hw : dist p w + dist w q = dist p q) (hp : w ≠ p)
    (hq : w ≠ q) (hS : IsPolyhedralSet S) (hwS : w ∈ S) {n n' : X} (hn : n ∈ Z) (hn' : n' ∈ Z)
    (hnS : n ∈ S) (hnS' : n' ∈ S) (hnn : √κ * dist n n' < π)
    (hwn : dist n w + dist w n' = dist n n') : p ∈ S ∧ q ∈ S := by
  have h3 := dist_comm n w
  have hn1 : √κ * dist w n < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := w) (y := n')]) hnn
  have hn2 : √κ * dist w n' < π :=
    sqrt_mul_lt_of_le (by linarith [dist_nonneg (x := n) (y := w)]) hnn
  rcases hK.sides h hw hp hq hn hn' hnn hwn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨K.mem_of_between hS hwS hnS hn1 h1, K.mem_of_between hS hwS hnS' hn2 h2⟩
  · exact ⟨K.mem_of_between hS hwS hnS' hn2 h2, K.mem_of_between hS hwS hnS hn1 h1⟩

/-- A point lies strictly between at most one pair of neighbours. -/
theorem eq_and_eq_or (h : IsAdjacent κ Z p q) (hw : dist p w + dist w q = dist p q) (hp : w ≠ p)
    (hq : w ≠ q) {p' q' : X} (h' : IsAdjacent κ Z p' q')
    (hw' : dist p' w + dist w q' = dist p' q') :
    (p = p' ∧ q = q') ∨ (p = q' ∧ q = p') := by
  have key {a a' b' : X} (ha : a ∈ Z) (haw : w ≠ a) (h' : IsAdjacent κ Z a' b')
      (hw' : dist a' w + dist w b' = dist a' b') (h1 : dist w a + dist a a' = dist w a') :
      a = a' := by
    have h0 := dist_pos.2 haw
    have h3 := dist_comm a' w
    have h4 := dist_comm a' a
    have h5 : dist a' a + dist a b' = dist a' b' := by
      linarith [dist_triangle a' a b', dist_triangle a w b', dist_comm a w]
    rcases h'.eq_or_eq a ha h5 with h | rfl
    · exact h
    · linarith
  rcases hK.sides h hw hp hq h'.left_mem h'.right_mem h'.lt hw' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine .inl ⟨key h.left_mem hp h' hw' h1, key h.right_mem hq h'.symm ?_ h2⟩
    linarith [dist_comm p' w, dist_comm q' w, dist_comm p' q']
  · refine .inr ⟨key h.left_mem hp h'.symm ?_ h2, key h.right_mem hq h' hw' h1⟩
    linarith [dist_comm p' w, dist_comm q' w, dist_comm p' q']

private theorem exists_isAdjacent_aux {u v : X} (huv : √κ * dist u v < π)
    (h0 : ∀ m ∈ Z, dist u m + dist m v = dist u v → m = u ∨ m = v) (hu : u ∉ Z)
    (hnet : ∃ p ∈ Z, ∃ q ∈ Z, √κ * dist p q < π ∧ dist p u + dist u q = dist p q)
    (hZ : Z.Finite) : ∃ p q, IsAdjacent κ Z p q ∧ dist p u + dist u q = dist p q ∧
      dist p v + dist v q = dist p q := by
  obtain ⟨p, q, h, hw⟩ := K.exists_isAdjacent hZ hu hnet
  have hp : u ≠ p := fun h' => hu (h' ▸ h.left_mem)
  have hq : u ≠ q := fun h' => hu (h' ▸ h.right_mem)
  refine ⟨p, q, h, hw, ?_⟩
  have h3 := dist_comm p u
  have h4 := dist_comm q v
  have h5 := dist_comm p v
  rcases hK.between_cases h.lt hw hp hq huv with (h6 | h6) | h6 | h6
  · linarith [dist_triangle p v q, dist_triangle v u q, dist_comm v u]
  · rcases h0 p h.left_mem h6 with h7 | h7
    · exact absurd h7.symm hp
    · simp [h7]
  · linarith [dist_triangle p v q, dist_triangle p u v]
  · rcases h0 q h.right_mem h6 with h7 | h7
    · exact absurd h7.symm hq
    · simp [h7]

/-- Two different points `u`, `v` without points of `Z` strictly between them lie between the same
two neighbours of `Z`, if they lie between points of `Z`. -/
theorem exists_isAdjacent_of_forall {u v : X} (huv : √κ * dist u v < π) (hne : u ≠ v)
    (h0 : ∀ m ∈ Z, dist u m + dist m v = dist u v → m = u ∨ m = v)
    (hu : ∃ p ∈ Z, ∃ q ∈ Z, √κ * dist p q < π ∧ dist p u + dist u q = dist p q)
    (hv : ∃ p ∈ Z, ∃ q ∈ Z, √κ * dist p q < π ∧ dist p v + dist v q = dist p q)
    (hZ : Z.Finite) : ∃ p q, IsAdjacent κ Z p q ∧ dist p u + dist u q = dist p q ∧
      dist p v + dist v q = dist p q := by
  by_cases hu' : u ∈ Z
  · by_cases hv' : v ∈ Z
    · exact ⟨u, v, ⟨hu', hv', hne, huv, h0⟩, by simp, by simp⟩
    · obtain ⟨p, q, h, h1, h2⟩ := hK.exists_isAdjacent_aux (dist_comm u v ▸ huv)
        (fun m hm h => (h0 m hm (by
          linarith [dist_comm u m, dist_comm m v, dist_comm u v])).symm) hv' hv hZ
      exact ⟨p, q, h, h2, h1⟩
  · exact hK.exists_isAdjacent_aux huv h0 hu' hu hZ

end IsOneDimensional

end ConeCharts

/-- A space in which the directions at each point are sphere-like up to the dimension `1` is
one-dimensional. -/
theorem isOneDimensional_of_isSphereLike {κ : ℝ} {X : Type u} [MetricSpace X]
    {K : ConeCharts.{u, u} κ X} (h : ∀ p, IsSphereLike 1 (K.Base p)) : K.IsOneDimensional := by
  intro p v w hvw
  obtain ⟨-, K', hK'⟩ := h p
  have hempty (x : K.Base p) : IsEmpty (K'.Base x) := hK' x
  have hrad (x y : K.Base p) : KCone.radius ((K'.chart x).symm y) = dist x y := by
    rw [← KCone.dist_apex_left, ← (K'.chart x).dist_eq, K'.chart_apex,
      IsometryEquiv.apply_symm_apply]
  have key {x y : K.Base p} (hxy : x ≠ y) : dist x y = π := by
    refine le_antisymm (K.dist_le_pi _ _) (not_lt.1 fun hlt => ?_)
    obtain ⟨u, -⟩ := K'.exists_exp_eq hxy (by rwa [Real.sqrt_one, one_mul])
    exact (hempty x).elim u
  refine ⟨key hvw, fun u => or_iff_not_imp_left.2 fun hu => ?_⟩
  have h1 : KCone.radius ((K'.chart v).symm u) = π / √1 := by
    rw [hrad, key (Ne.symm hu), Real.sqrt_one, div_one]
  have h2 : KCone.radius ((K'.chart v).symm w) = π / √1 := by
    rw [hrad, key hvw, Real.sqrt_one, div_one]
  rw [KCone.radius_eq_pi_div_iff] at h1 h2
  exact (K'.chart v).symm.injective (h1.trans h2.symm)

end TopComb.PolyhedralSpaces
