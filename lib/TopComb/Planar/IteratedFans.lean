module

public import TopComb.Planar.StraightLineGluing

/-!
# Planar graphs from iterated double fans

* `TopComb.exists_isBasedDrawing_of_height`: **double fans.** Let `a` and `b` be two vertices of a
  graph, such that the other vertices have different heights in `ℕ`, and the edges between them join
  consecutive heights. Then the graph has a drawing with straight edges in which all other vertices
  lie on a ray above the segment from `a` to `b`.
* `TopComb.iteratedFan m`: the graph with the vertices `0, 1, 2, …` that is obtained from an edge by
  adding paths with `m` vertices. All vertices of a path are joined to the first two vertices of the
  path before it.
* `TopComb.isPlanarGraph_induce_iteratedFan`: its finite initial parts are planar. Every double fan
  is glued to the union of the double fans before it along an edge.
-/

@[expose] public section

open Set

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Subgraphs that contain the base have based drawings. -/
theorem IsBasedDrawing.comp_hom {a b : W} {p : W → ℝ × ℝ} (h : IsBasedDrawing H a b p) (f : G →g H)
    (hf : Function.Injective f) {a' b' : V} (ha : f a' = a) (hb : f b' = b) :
    IsBasedDrawing G a' b' (p ∘ f) where
  isStraightDrawing := h.isStraightDrawing.comp_hom f hf
  left := (congrArg p ha).trans h.left
  right := (congrArg p hb).trans h.right
  pos v hva hvb := h.pos (f v) (fun hv => hva (hf (hv.trans ha.symm)))
    fun hv => hvb (hf (hv.trans hb.symm))

/-- **Drawings of double fans.** Let `a` and `b` be two vertices of a graph, such that the other
vertices have different heights `h v`, and every edge between two of them joins consecutive heights.
Then the graph has a based drawing for `a` and `b`, in which the vertex `v` is
`(1 / 2, h v + 1)`. -/
theorem exists_isBasedDrawing_of_height {a b : V} (hab : a ≠ b) (h : V → ℕ)
    (hinj : ∀ u v, u ≠ a → u ≠ b → v ≠ a → v ≠ b → h u = h v → u = v)
    (hG : ∀ u v, G.Adj u v → u ≠ a → u ≠ b → v ≠ a → v ≠ b → h v = h u + 1 ∨ h u = h v + 1) :
    ∃ p, IsBasedDrawing G a b p := by
  classical
  let p : V → ℝ × ℝ := fun v => if v = a then (0, 0) else if v = b then (1, 0) else
    (1 / 2, (h v : ℝ) + 1)
  have hpa : p a = (0, 0) := ite_eq_left rfl
  have hpb : p b = (1, 0) := (ite_eq_right hab.symm).trans (ite_eq_left rfl)
  have hp {v : V} (hva : v ≠ a) (hvb : v ≠ b) : p v = (1 / 2, (h v : ℝ) + 1) := by
    simp only [p, ite_eq_right hva, ite_eq_right hvb]
  have hcase (v : V) : v = a ∨ v = b ∨ (v ≠ a ∧ v ≠ b) := by tauto
  -- the points of the segments between the four kinds of vertices
  have hS (u v : V) (huv : G.Adj u v) (z : ℝ × ℝ) (hz : z ∈ openSegment ℝ (p u) (p v)) :
      (s(u, v) = s(a, b) ∧ 0 < z.1 ∧ z.1 < 1 ∧ z.2 = 0) ∨
      (∃ w, w ≠ a ∧ w ≠ b ∧ s(u, v) = s(a, w) ∧ 0 < z.1 ∧ z.1 < 1 / 2 ∧
        z.2 = 2 * (h w + 1) * z.1) ∨
      (∃ w, w ≠ a ∧ w ≠ b ∧ s(u, v) = s(b, w) ∧ 1 / 2 < z.1 ∧ z.1 < 1 ∧
        z.2 = 2 * (h w + 1) * (1 - z.1)) ∨
      ∃ w w', w ≠ a ∧ w ≠ b ∧ w' ≠ a ∧ w' ≠ b ∧ s(u, v) = s(w, w') ∧ h w' = h w + 1 ∧
        z.1 = 1 / 2 ∧ h w + 1 < z.2 ∧ z.2 < h w + 2 := by
    have hne := huv.ne
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
    obtain rfl : s = 1 - t := by linarith
    rcases hcase u with rfl | rfl | ⟨hua, hub⟩ <;> rcases hcase v with rfl | rfl | ⟨hva, hvb⟩
    · exact (hne rfl).elim
    · refine Or.inl ⟨rfl, ?_⟩
      simp only [hpa, hpb, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inr (Or.inl ⟨v, hva, hvb, rfl, ?_⟩)
      simp only [hpa, hp hva hvb, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inl ⟨Sym2.eq_swap, ?_⟩
      simp only [hpa, hpb, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · exact (hne rfl).elim
    · refine Or.inr (Or.inr (Or.inl ⟨v, hva, hvb, rfl, ?_⟩))
      simp only [hpb, hp hva hvb, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inr (Or.inl ⟨u, hua, hub, Sym2.eq_swap, ?_⟩)
      simp only [hpa, hp hua hub, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inr (Or.inr (Or.inl ⟨u, hua, hub, Sym2.eq_swap, ?_⟩))
      simp only [hpb, hp hua hub, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · refine Or.inr (Or.inr (Or.inr ?_))
      rcases hG u v huv hua hub hva hvb with h1 | h1
      · refine ⟨u, v, hua, hub, hva, hvb, rfl, h1, ?_⟩
        simp only [hp hua hub, hp hva hvb, h1, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · refine ⟨v, u, hva, hvb, hua, hub, Sym2.eq_swap, h1, ?_⟩
        simp only [hp hua hub, hp hva hvb, h1, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
        push_cast
        refine ⟨?_, ?_, ?_⟩ <;> linarith
  have hcast {w w' : V} (hwa : w ≠ a) (hwb : w ≠ b) (hwa' : w' ≠ a) (hwb' : w' ≠ b)
      (h1 : (h w : ℝ) < h w' + 1) (h2 : (h w' : ℝ) < h w + 1) : w = w' := by
    refine hinj w w' hwa hwb hwa' hwb' ?_
    have h3 : h w < h w' + 1 := by exact_mod_cast h1
    have h4 : h w' < h w + 1 := by exact_mod_cast h2
    lia
  have hslope {w w' : V} {x : ℝ} (hx : 0 < x) (h1 : 2 * ((h w : ℝ) + 1) * x = 2 * (h w' + 1) * x) :
      (h w : ℝ) = h w' := by
    have := mul_right_cancel₀ hx.ne' h1
    linarith
  refine ⟨p, IsStraightDrawing.of_openSegment (fun u v huv => ?_) (fun u v w huv hw => ?_)
    fun u v u' v' huv huv' hne => disjoint_left.2 fun z hz hz' => ?_, hpa, hpb, fun v hva hvb => ?_⟩
  · rcases hcase u with rfl | rfl | ⟨hua, hub⟩ <;> rcases hcase v with rfl | rfl | ⟨hva, hvb⟩
    · rfl
    · simp [hpa, hpb] at huv
    · simp [hpa, hp hva hvb] at huv
    · simp [hpa, hpb] at huv
    · rfl
    · norm_num [hpb, hp hva hvb] at huv
    · simp [hpa, hp hua hub] at huv
    · norm_num [hpb, hp hua hub] at huv
    · rw [hp hua hub, hp hva hvb, Prod.mk.injEq, add_left_inj, Nat.cast_inj] at huv
      exact hinj u v hua hub hva hvb huv.2
  · have h1 := hS u v huv _ hw
    rcases hcase w with rfl | rfl | ⟨hwa, hwb⟩
    · rw [hpa] at h1
      norm_num at h1
    · rw [hpb] at h1
      norm_num at h1
    · rw [hp hwa hwb] at h1
      rcases h1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, -, -, h1, -⟩ | ⟨-, -, -, -, h1, -, -⟩ |
        ⟨w', -, -, -, -, -, -, -, -, h1, h2⟩
      · linarith [(h w).cast_nonneg (α := ℝ)]
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h1
      · have h3 : h w' < h w := by exact_mod_cast (show (h w' : ℝ) < h w by linarith)
        have h4 : h w < h w' + 1 := by exact_mod_cast (show (h w : ℝ) < h w' + 1 by linarith)
        lia
  · refine hne ?_
    rcases hS u v huv z hz with ⟨e, h1, h2, h3⟩ | ⟨w, hwa, hwb, e, h1, h2, h3⟩ |
        ⟨w, hwa, hwb, e, h1, h2, h3⟩ | ⟨w, x, hwa, hwb, hxa, hxb, e, hx, h1, h2, h3⟩ <;>
      rcases hS u' v' huv' z hz' with ⟨e', h1', h2', h3'⟩ | ⟨w', hwa', hwb', e', h1', h2', h3'⟩ |
        ⟨w', hwa', hwb', e', h1', h2', h3'⟩ |
        ⟨w', x', hwa', hwb', hxa', hxb', e', hx', h1', h2', h3'⟩
    · exact e.trans e'.symm
    · have := mul_pos (show 0 < 2 * ((h w' : ℝ) + 1) by positivity) h1'
      linarith
    · have := mul_pos (show 0 < 2 * ((h w' : ℝ) + 1) by positivity) (sub_pos.2 h2')
      linarith
    · linarith [(h w').cast_nonneg (α := ℝ)]
    · have := mul_pos (show 0 < 2 * ((h w : ℝ) + 1) by positivity) h1
      linarith
    · have := hslope h1 (h3.symm.trans h3')
      rw [e, e', hcast hwa hwb hwa' hwb' (by linarith) (by linarith)]
    · linarith
    · linarith
    · have := mul_pos (show 0 < 2 * ((h w : ℝ) + 1) by positivity) (sub_pos.2 h2)
      linarith
    · linarith
    · have := hslope (sub_pos.2 h2) (h3.symm.trans h3')
      rw [e, e', hcast hwa hwb hwa' hwb' (by linarith) (by linarith)]
    · linarith
    · linarith [(h w).cast_nonneg (α := ℝ)]
    · linarith
    · linarith
    · obtain rfl := hcast hwa hwb hwa' hwb' (by linarith) (by linarith)
      rw [e, e', hinj x x' hxa hxb hxa' hxb' (hx.trans hx'.symm)]
  · rw [hp hva hvb]
    exact ⟨by norm_num, by norm_num, by positivity⟩

/-! ### Iterated double fans -/

/-- The two vertices to which the path with the number `k` is attached: the vertices `0` and `1`
for `k = 0`, and otherwise the first two vertices of the path with the number `k - 1`. The path with
the number `k` has the vertices `k * m + 2, …, k * m + m + 1`. -/
def fanBase (m k u : ℕ) : Prop :=
  (k = 0 ∧ u ≤ 1) ∨ ∃ j, k = j + 1 ∧ (u = j * m + 2 ∨ u = j * m + 3)

/-- **Iterated double fans.** The graph with the vertices `0, 1, 2, …` that is obtained from the
edge between `0` and `1` by adding paths with `m` vertices. All vertices of a path are joined to the
two vertices of `TopComb.fanBase`. -/
def iteratedFan (m : ℕ) : SimpleGraph ℕ :=
  SimpleGraph.fromRel fun u v => (u = 0 ∧ v = 1) ∨ ∃ k, k * m + 2 ≤ v ∧ v ≤ k * m + m + 1 ∧
    (fanBase m k u ∨ (v = u + 1 ∧ k * m + 2 ≤ u))

theorem fanBase.lt {m k u : ℕ} (hm : 2 ≤ m) (h : fanBase m k u) : u < k * m + 2 := by
  rcases h with ⟨rfl, h⟩ | ⟨j, rfl, h⟩
  · lia
  · rw [add_mul]
    lia

/-- The finite initial parts of the iterated double fans have based drawings. -/
theorem exists_isBasedDrawing_iteratedFan {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    ∃ p, IsBasedDrawing ((iteratedFan m).induce (Iio (K * m + 2))) ⟨0, by simp⟩ ⟨1, by simp⟩ p := by
  induction K with
  | zero =>
    refine exists_isBasedDrawing_of_height (by simp) (fun v => v.1) ?_ ?_
    · exact fun u v _ _ _ _ huv => Subtype.ext huv
    · rintro ⟨u, hu⟩ - - h1 h2
      simp only [mem_Iio, ne_eq, Subtype.mk.injEq] at hu h1 h2
      lia
  | succ K ih =>
    obtain ⟨p₁, h₁⟩ := ih
    have hK : (K + 1) * m = K * m + m := by ring
    obtain ⟨c, d, hcd, hbase, hAdj, h01⟩ : ∃ c d, c ≠ d ∧ (∀ u, fanBase m K u ↔ u = c ∨ u = d) ∧
        (iteratedFan m).Adj c d ∧ (s(0, 1) = s(c, d) → 0 = c ∧ 1 = d) := by
      rcases K with - | j
      · refine ⟨0, 1, by simp, fun u => ?_, by simp [iteratedFan], fun _ => ⟨rfl, rfl⟩⟩
        simp only [fanBase]
        lia
      · refine ⟨j * m + 2, j * m + 3, by simp, fun u => ?_, ?_, fun h => ?_⟩
        · simp [fanBase]
        · rw [iteratedFan, SimpleGraph.fromRel_adj]
          exact ⟨by simp, Or.inl (Or.inr ⟨j, by lia, by lia, Or.inr (by simp)⟩)⟩
        · rcases Sym2.eq_iff.1 h with h | h <;> lia
    have hc := ((hbase c).2 (Or.inl rfl)).lt hm
    have hd := ((hbase d).2 (Or.inr rfl)).lt hm
    -- an edge with an end in the last path
    have hlast {u v : ℕ} (huv : (iteratedFan m).Adj u v) (hlt : u < v) (hv : K * m + 2 ≤ v)
        (hv' : v < (K + 1) * m + 2) : (u = c ∨ u = d) ∨ (v = u + 1 ∧ K * m + 2 ≤ u) := by
      rw [iteratedFan, SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with (h | ⟨k, h1, h2, h3⟩) | (h | ⟨k, h1, h2, h3⟩)
      · lia
      · obtain rfl : k = K := by
          have h4 : k < K + 1 := lt_of_mul_lt_mul_right (a := m) (by lia) (by lia)
          have h5 : K < k + 1 := lt_of_mul_lt_mul_right (a := m) (by rw [add_mul k]; lia) (by lia)
          lia
        rwa [← hbase]
      · lia
      · have h4 := h3.imp_left (fanBase.lt hm)
        lia
    let A : Set (Iio ((K + 1) * m + 2)) := {v | v.1 < K * m + 2}
    let B : Set (Iio ((K + 1) * m + 2)) := {v | (v.1 = c ∨ v.1 = d) ∨ K * m + 2 ≤ v.1}
    have hadj {u v : Iio ((K + 1) * m + 2)} (huv : (iteratedFan m).Adj u.1 v.1) (hlt : u.1 < v.1) :
        (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
      by_cases hv : v.1 < K * m + 2
      · exact Or.inl ⟨hlt.trans hv, hv⟩
      · exact Or.inr ⟨(hlast huv hlt (not_lt.1 hv) v.2).imp_right And.right, Or.inr (not_lt.1 hv)⟩
    obtain ⟨p₂, h₂⟩ : ∃ p, IsBasedDrawing
        (((iteratedFan m).induce (Iio ((K + 1) * m + 2))).induce B)
        ⟨⟨c, by simp only [mem_Iio]; lia⟩, Or.inl (Or.inl rfl)⟩
        ⟨⟨d, by simp only [mem_Iio]; lia⟩, Or.inl (Or.inr rfl)⟩ p := by
      refine exists_isBasedDrawing_of_height (by simpa using hcd) (fun v => v.1.1) ?_ ?_
      · exact fun u v _ _ _ _ huv => Subtype.ext (Subtype.ext huv)
      · rintro ⟨⟨u, hu⟩, hu'⟩ ⟨⟨v, hv⟩, hv'⟩ huv h1 h2 h3 h4
        simp only [ne_eq, Subtype.mk.injEq] at h1 h2 h3 h4
        have huv : (iteratedFan m).Adj u v := huv
        have hu' : (u = c ∨ u = d) ∨ K * m + 2 ≤ u := hu'
        have hv' : (v = c ∨ v = d) ∨ K * m + 2 ≤ v := hv'
        rcases huv.ne.lt_or_gt with hlt | hlt
        · have := hlast huv hlt (by lia) hv
          lia
        · have := hlast huv.symm hlt (by lia) hu
          lia
    refine exists_isBasedDrawing_of_induce (A := A) (B := B)
      (c := ⟨c, by simp only [mem_Iio]; lia⟩) (d := ⟨d, by simp only [mem_Iio]; lia⟩)
      (fun v => ?_) (fun u v huv => ?_) (fun v hvA hvB => ?_) (show 0 < K * m + 2 by lia)
      (show 1 < K * m + 2 by lia) hc hd (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) hAdj
      (fun h => ?_) (p₁ := p₁ ∘ fun v : A => ⟨v.1.1, v.2⟩) ?_ h₂
    · exact (lt_or_ge v.1 (K * m + 2)).imp id Or.inr
    · rcases (SimpleGraph.Adj.ne huv).lt_or_gt with hlt | hlt
      · exact hadj huv hlt
      · exact (hadj huv.symm hlt).imp And.symm And.symm
    · have h1 : v.1 < K * m + 2 := hvA
      exact (hvB.resolve_right (not_le.2 h1)).imp Subtype.ext Subtype.ext
    · have := h01 (congrArg (Sym2.map Subtype.val) h)
      exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩
    · exact h₁.comp_hom ⟨fun v : A => ⟨v.1.1, v.2⟩, fun h => h⟩
        (fun u v huv => by
          have h1 := congrArg Subtype.val huv
          exact Subtype.ext (Subtype.ext h1)) rfl rfl

/-- **The finite initial parts of the iterated double fans are planar.** -/
theorem isPlanarGraph_induce_iteratedFan {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    IsPlanarGraph ((iteratedFan m).induce (Iio n)) := by
  obtain ⟨p, hp⟩ := exists_isBasedDrawing_iteratedFan hm n
  refine (hp.isStraightDrawing.isPlanarGraph (by simp)).of_hom
    ⟨fun v => ⟨v.1, ?_⟩, fun h => h⟩ fun u v huv => ?_
  · have h1 : v.1 < n := v.2
    exact mem_Iio.2 (by nlinarith)
  · have h1 := congrArg Subtype.val huv
    exact Subtype.ext h1

end TopComb
