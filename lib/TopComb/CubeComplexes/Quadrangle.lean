module

public import TopComb.CubeComplexes.MedianGraph

/-!
# Median graphs and the quadrangle condition

* `TopComb.CubeComplexes.isMedianGraph_of_quadrangle`: a connected bipartite graph that satisfies
  the quadrangle condition, and in which two vertices have at most one common neighbour closer than
  both to a third vertex, is a median graph.

The conditions are also necessary, see `IsMedianGraph.dist_ne_of_adj`, `IsMedianGraph.quadrangle`
and `IsMedianGraph.eq_of_adj_of_adj`.

## References

* V. Chepoi, *Graphs of some CAT(0) complexes*, Adv. in Appl. Math. 24 (2000).
-/

@[expose] public section

open Set

namespace TopComb.CubeComplexes

variable {V : Type*} {G : SimpleGraph V}

private theorem dist_eq_or_of_ne (hG : G.Connected)
    (hbip : ∀ x y z, G.Adj y z → G.dist x y ≠ G.dist x z) {y z : V} (hyz : G.Adj y z) (x : V) :
    G.dist x z = G.dist x y + 1 ∨ G.dist x y = G.dist x z + 1 := by
  have h₁ := hG.dist_triangle (u := x) (v := y) (w := z)
  have h₂ := hG.dist_triangle (u := x) (v := z) (w := y)
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hyz] at h₁
  rw [SimpleGraph.dist_eq_one_iff_adj.2 hyz.symm] at h₂
  have := hbip x y z hyz
  omega

/-- If the intervals from `x` to `y` and from `x` to `z` have only `x` in common, then `x` lies on a
shortest path from `y` to `z`. -/
private theorem dist_eq_add_of_inter (hG : G.Connected)
    (hbip : ∀ x y z, G.Adj y z → G.dist x y ≠ G.dist x z)
    (hquad : ∀ x z v w, G.Adj z v → G.Adj z w → v ≠ w → G.dist x v + 1 = G.dist x z →
      G.dist x w + 1 = G.dist x z → ∃ m, G.Adj m v ∧ G.Adj m w ∧ G.dist x m + 1 = G.dist x v)
    {x y : V} (n : ℕ) : ∀ z, G.dist x z = n → geodInterval G x y ∩ geodInterval G x z ⊆ {x} →
      G.dist y z = G.dist y x + G.dist x z := by
  induction n with
  | zero =>
    intro z hz _
    rw [hG.dist_eq_zero_iff.1 hz, SimpleGraph.dist_self, add_zero]
  | succ n ih =>
    intro z hz hI
    have hne : x ≠ z := by rintro rfl; simp at hz
    have hsub (t : V) (ht : G.Adj t z) (htx : G.dist x t + 1 = G.dist x z) :
        G.dist y t = G.dist y x + G.dist x t := by
      refine ih t (by omega) ((inter_subset_inter_right _ (geodInterval_subset hG ?_)).trans hI)
      rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 ht, htx]
    obtain ⟨z', hz', hxz'⟩ := exists_adj_dist_add_one hG hne
    have h₁ := hsub z' hz' hxz'
    rcases dist_eq_or_of_ne hG hbip hz' y with h₂ | h₂
    · omega
    exfalso
    rcases eq_or_ne x z' with rfl | hne'
    · -- then `z` lies in both intervals
      have : z ∈ geodInterval G x y ∩ geodInterval G x z := by
        refine ⟨?_, right_mem_geodInterval x z⟩
        rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hz', G.dist_comm (u := z),
          G.dist_comm (u := x) (v := y)]
        omega
      exact hne (hI this).symm
    · obtain ⟨z'', hz'', hxz''⟩ := exists_adj_dist_add_one hG hne'
      have hsub' : z' ∈ geodInterval G x z := by
        rw [mem_geodInterval, SimpleGraph.dist_eq_one_iff_adj.2 hz', hxz']
      have h₃ : G.dist y z'' = G.dist y x + G.dist x z'' := by
        have h₄ := hG.dist_triangle (u := y) (v := x) (w := z'')
        rcases dist_eq_or_of_ne hG hbip hz'' y with h₅ | h₅ <;> omega
      have hzz : z ≠ z'' := by rintro rfl; omega
      obtain ⟨t, htz, htz'', ht⟩ := hquad y z' z z'' hz' hz''.symm hzz (by omega) (by omega)
      have h₆ := dist_eq_or_of_ne hG hbip htz x
      have h₇ := dist_eq_or_of_ne hG hbip htz'' x
      have := hsub t htz (by omega)
      omega

/-- **Median graphs from the quadrangle condition.** A connected graph in which the distances of
adjacent vertices to any vertex are different (that is, a bipartite graph), which satisfies the
quadrangle condition, and in which two different vertices have at most one common neighbour closer
than both to a third vertex, is a median graph. -/
theorem isMedianGraph_of_quadrangle (hG : G.Connected)
    (hbip : ∀ x y z, G.Adj y z → G.dist x y ≠ G.dist x z)
    (hquad : ∀ x z v w, G.Adj z v → G.Adj z w → v ≠ w → G.dist x v + 1 = G.dist x z →
      G.dist x w + 1 = G.dist x z → ∃ m, G.Adj m v ∧ G.Adj m w ∧ G.dist x m + 1 = G.dist x v)
    (huniq : ∀ x y z v w, y ≠ z → G.Adj v y → G.Adj v z → G.Adj w y → G.Adj w z →
      G.dist x v + 1 = G.dist x y → G.dist x v + 1 = G.dist x z → G.dist x w + 1 = G.dist x y →
      v = w) : IsMedianGraph G := by
  have hdist := @dist_eq_or_of_ne V G hG hbip
  -- existence of medians
  have hex (x y z : V) : ∃ m, m ∈ geodInterval G x y ∧ m ∈ geodInterval G y z ∧
      m ∈ geodInterval G x z := by
    obtain ⟨m, ⟨h₁, h₂⟩, hmax⟩ : ∃ m ∈ geodInterval G x y ∩ geodInterval G x z,
        ∀ w ∈ geodInterval G x y ∩ geodInterval G x z, G.dist x w ≤ G.dist x m := by
      classical
      have hb : ∀ n, (∃ w ∈ geodInterval G x y ∩ geodInterval G x z, G.dist x w = n) →
          n ≤ G.dist x y := by
        rintro n ⟨w, hw, rfl⟩
        have := hw.1
        rw [mem_geodInterval] at this
        omega
      have h0 : ∃ w ∈ geodInterval G x y ∩ geodInterval G x z, G.dist x w = 0 :=
        ⟨x, ⟨left_mem_geodInterval x y, left_mem_geodInterval x z⟩, by simp⟩
      obtain ⟨m, hm, hd⟩ := Nat.findGreatest_spec (P := fun n => ∃ w ∈ geodInterval G x y ∩
        geodInterval G x z, G.dist x w = n) (Nat.zero_le (G.dist x y)) h0
      exact ⟨m, hm, fun w hw => hd ▸ Nat.le_findGreatest (hb _ ⟨w, hw, rfl⟩) ⟨w, hw, rfl⟩⟩
    refine ⟨m, h₁, ?_, h₂⟩
    rw [mem_geodInterval] at *
    refine (dist_eq_add_of_inter hG hbip hquad _ z rfl fun w hw => ?_).symm
    have h₃ := hw.1
    have h₄ := hw.2
    rw [mem_geodInterval] at h₃ h₄
    have h₅ := hG.dist_triangle (u := x) (v := m) (w := w)
    have h₆ := hG.dist_triangle (u := x) (v := w) (w := y)
    have h₇ := hG.dist_triangle (u := x) (v := w) (w := z)
    have h₈ := hmax w ⟨by rw [mem_geodInterval]; omega, by rw [mem_geodInterval]; omega⟩
    exact (hG.dist_eq_zero_iff.1 (show G.dist m w = 0 by omega)).symm
  -- uniqueness of medians, by induction on the perimeter
  have hun (n : ℕ) : ∀ x y z m m', G.dist x y + G.dist y z + G.dist x z = n →
      m ∈ geodInterval G x y → m ∈ geodInterval G y z → m ∈ geodInterval G x z →
      m' ∈ geodInterval G x y → m' ∈ geodInterval G y z → m' ∈ geodInterval G x z → m = m' := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x y z m m' hn h₁ h₂ h₃ h₁' h₂' h₃'
      by_contra hmm
      rw [mem_geodInterval] at h₁ h₂ h₃ h₁' h₂' h₃'
      have hs₁ := G.dist_comm (u := y) (v := m)
      have hs₂ := G.dist_comm (u := y) (v := m')
      have hxm : x ≠ m := by
        rintro rfl
        rw [SimpleGraph.dist_self] at *
        exact hmm (hG.dist_eq_zero_iff.1 (by omega))
      have hxm' : x ≠ m' := by
        rintro rfl
        rw [SimpleGraph.dist_self] at *
        exact hmm (hG.dist_eq_zero_iff.1 (by omega)).symm
      -- neighbours of `x` towards `m` and `m'`
      obtain ⟨a, ha, hma⟩ := exists_adj_dist_add_one hG hxm.symm
      obtain ⟨b, hb, hmb⟩ := exists_adj_dist_add_one hG hxm'.symm
      rw [G.dist_comm (u := m) (v := a), G.dist_comm (u := m) (v := x)] at hma
      rw [G.dist_comm (u := m') (v := b), G.dist_comm (u := m') (v := x)] at hmb
      have closer {t c p : V} (ht : G.Adj t x) (htc : G.dist t c + 1 = G.dist x c)
          (hp : G.dist x c + G.dist c p = G.dist x p) : G.dist p t + 1 = G.dist p x := by
        have e₁ := hG.dist_triangle (u := t) (v := c) (w := p)
        have e₂ := hdist ht p
        rw [G.dist_comm (u := p), G.dist_comm (u := p)] at *
        omega
      have hay := closer ha hma h₁
      have haz := closer ha hma h₃
      have hby := closer hb hmb h₁'
      have hbz := closer hb hmb h₃'
      have hab : a ≠ b := by
        rintro rfl
        rw [G.dist_comm (u := y) (v := a), G.dist_comm (u := y) (v := x)] at hay
        rw [G.dist_comm (u := z) (v := a), G.dist_comm (u := z) (v := x)] at haz
        exact hmm (ih _ (by omega) a y z m m' rfl (by rw [mem_geodInterval]; omega) h₂
          (by rw [mem_geodInterval]; omega) (by rw [mem_geodInterval]; omega) h₂'
          (by rw [mem_geodInterval]; omega))
      obtain ⟨w, hwa, hwb, hw⟩ := hquad y x a b ha.symm hb.symm hab hay hby
      rcases hdist hwa z with hwz | hwz
      · -- `w` is closer to `y` and to `z`
        obtain ⟨q, hq₁, hq₂, hq₃⟩ := hex w y z
        rw [mem_geodInterval] at hq₁ hq₂ hq₃
        have hqm {t c : V} (ht : G.Adj w t) (htc : G.dist t c + 1 = G.dist x c)
            (hty : G.dist y t + 1 = G.dist y x) (htz : G.dist z t + 1 = G.dist z x)
            (e₁ : G.dist x c + G.dist c y = G.dist x y) (e₂ : G.dist y c + G.dist c z = G.dist y z)
            (e₃ : G.dist x c + G.dist c z = G.dist x z) : q = c := by
          have e₄ := hG.dist_triangle (u := t) (v := w) (w := q)
          have e₅ := hG.dist_triangle (u := t) (v := q) (w := y)
          have e₆ := hG.dist_triangle (u := t) (v := q) (w := z)
          rw [SimpleGraph.dist_eq_one_iff_adj.2 ht.symm] at e₄
          have s₁ := G.dist_comm (u := y) (v := w)
          have s₂ := G.dist_comm (u := z) (v := w)
          have s₃ := G.dist_comm (u := y) (v := q)
          have s₄ := G.dist_comm (u := y) (v := t)
          have s₅ := G.dist_comm (u := z) (v := t)
          have s₆ := G.dist_comm (u := y) (v := x)
          have s₇ := G.dist_comm (u := z) (v := x)
          have s₈ := G.dist_comm (u := y) (v := c)
          exact ih _ (by omega) t y z q c rfl (by rw [mem_geodInterval]; omega) hq₂
            (by rw [mem_geodInterval]; omega) (by rw [mem_geodInterval]; omega) e₂
            (by rw [mem_geodInterval]; omega)
        exact hmm ((hqm hwa hma hay haz h₁ h₂ h₃).symm.trans (hqm hwb hmb hby hbz h₁' h₂' h₃'))
      · -- `a` and `b` are common neighbours of `x` and `w` that are closer to `z`
        have hxw : x ≠ w := by rintro rfl; omega
        exact hab (huniq z x w a b hxw ha hwa.symm hb hwb.symm haz hwz.symm (by omega))
  exact ⟨hG, fun x y z => by
    obtain ⟨m, hm⟩ := hex x y z
    exact ⟨m, hm, fun m' hm' => hun _ x y z m' m rfl hm'.1 hm'.2.1 hm'.2.2 hm.1 hm.2.1 hm.2.2⟩⟩

end TopComb.CubeComplexes
