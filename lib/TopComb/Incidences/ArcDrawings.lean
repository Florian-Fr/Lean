module

public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import TopComb.Incidences.CrossingNumbers
public import TopComb.Incidences.StraightLine

@[expose] public section

/-!
# Drawings with arcs of given curves

* `TopComb.Incidences.CrossingDrawing.ofParam`: the drawing in which every edge is given by a curve
  with a real parameter, for example a segment or an arc of a circle.
* `TopComb.Incidences.CrossingDrawing.crossingCount_le_of_curves`: **an upper bound for the number
  of crossings.** If the edges are arcs of `m` curves, different arcs of the same curve do not
  overlap, and different curves have at most `s` common points, then there are at most `s C(m, 2)`
  crossings, and at most as many crossing pairs
  (`TopComb.Incidences.CrossingDrawing.ncard_crossingPairs_le_of_curves`). For circles `s = 2`
  (`TopComb.Incidences.encard_sphere_inter_sphere_le_two`).
* `TopComb.Incidences.parabolaDrawing`: a drawing of an arbitrary multigraph without loops in the
  plane, with the vertices on a line and with arcs of parabolas on one side of the line as edges.
  Different edges have at most two crossings, and only if the intervals between their ends overlap
  (`TopComb.Incidences.crossingNumber_le_two_mul_card`).
* `TopComb.Incidences.crossingNumber_ne_top`: the crossing number of a finite multigraph without
  loops is finite; it is at most `2 C(e, 2)` (`TopComb.Incidences.crossingNumber_le_choose`).
  With this the crossing lemma for the crossing numbers is stated with real quotients:
  `TopComb.Incidences.div_sub_le_toNat_graphCrossingNumber` for simple graphs,
  `TopComb.Incidences.div_sub_le_toNat_crossingNumber` for multigraphs.
* `TopComb.Incidences.crossingNumber_parallel_edges`: two vertices and any number of parallel edges
  have crossing number `0`, so that the multiplicity of the edges matters.
-/

noncomputable section

open Set Topology unitInterval

namespace TopComb.Incidences

universe u v w

variable {V : Type u} {E : Type v} {ends : E → Sym2 V}

/-! ### Curves with a real parameter -/

namespace CrossingDrawing

variable {X : Type w} [TopologicalSpace X]

theorem image_lineMap_unitInterval_Ioo {s t : ℝ} (hst : s < t) :
    (fun x : I => AffineMap.lineMap s t (x : ℝ)) '' Ioo 0 1 = Ioo s t := by
  rw [← openSegment_eq_Ioo hst, openSegment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, ⟨hr.1, hr.2⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr.1.le, hr.2.le⟩, ⟨hr.1, hr.2⟩, rfl⟩

/-- **A drawing given by curves with real parameters**: the edge `e` with the ends `a e` and `b e`
is the curve `γ e` on the interval `[s e, t e]`. The curve is injective on the open interval and
does not pass through points of vertices there. -/
@[simps point]
def ofParam (p : V → X) (hp : Function.Injective p) (a b : E → V)
    (hab : ∀ e, ends e = s(a e, b e)) (γ : E → ℝ → X) (s t : E → ℝ) (hst : ∀ e, s e < t e)
    (hγ : ∀ e, ContinuousOn (γ e) (Icc (s e) (t e))) (hs : ∀ e, γ e (s e) = p (a e))
    (ht : ∀ e, γ e (t e) = p (b e)) (hinj : ∀ e, InjOn (γ e) (Ioo (s e) (t e)))
    (hv : ∀ e, ∀ x ∈ Ioo (s e) (t e), ∀ v, γ e x ≠ p v) : CrossingDrawing ends X where
  point := p
  arc := (WeakDrawing.ofParam p a b hab γ s t (fun e => (hst e).le) hγ hs ht).arc
  point_injective := hp
  arc_ends := (WeakDrawing.ofParam p a b hab γ s t (fun e => (hst e).le) hγ hs ht).arc_ends
  arc_injOn e x hx y hy h := by
    have key {x : I} (hx : x ∈ Ioo (0 : I) 1) :
        AffineMap.lineMap (s e) (t e) (x : ℝ) ∈ Ioo (s e) (t e) :=
      image_lineMap_unitInterval_Ioo (hst e) ▸ mem_image_of_mem _ hx
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (hst e).ne (hinj e (key hx) (key hy) h))
  arc_ne_point e x hx v :=
    hv e _ (image_lineMap_unitInterval_Ioo (hst e) ▸ mem_image_of_mem _ hx) v

theorem interior_ofParam {p : V → X} {hp : Function.Injective p} {a b : E → V}
    {hab : ∀ e, ends e = s(a e, b e)} {γ : E → ℝ → X} {s t : E → ℝ} {hst : ∀ e, s e < t e}
    {hγ : ∀ e, ContinuousOn (γ e) (Icc (s e) (t e))} {hs : ∀ e, γ e (s e) = p (a e)}
    {ht : ∀ e, γ e (t e) = p (b e)} {hinj : ∀ e, InjOn (γ e) (Ioo (s e) (t e))}
    {hv : ∀ e, ∀ x ∈ Ioo (s e) (t e), ∀ v, γ e x ≠ p v} (e : E) :
    (ofParam p hp a b hab γ s t hst hγ hs ht hinj hv).interior e = γ e '' Ioo (s e) (t e) := by
  rw [← image_lineMap_unitInterval_Ioo (hst e), image_image]
  rfl

/-- **The number of crossings of arcs of given curves.** Let the interior of every edge `e` lie on
the curve `C (k e)`, one of `m` curves. If different edges on the same curve have disjoint interiors
and two different curves have at most `s` common points, then there are at most `s C(m, 2)`
crossings. -/
theorem crossingCount_le_of_curves {κ : Type*} [Finite κ] (D : CrossingDrawing ends X) (k : E → κ)
    (C : κ → Set X) (hC : ∀ e, D.interior e ⊆ C (k e))
    (hd : ∀ e e', e ≠ e' → k e = k e' → Disjoint (D.interior e) (D.interior e')) {s : ℕ}
    (hs : ∀ i j, i ≠ j → (C i ∩ C j).encard ≤ s) :
    D.crossingCount ≤ s * ((Nat.card κ).choose 2 : ℕ) := by
  classical
  have := Fintype.ofFinite κ
  -- a crossing is determined by its point and the two curves
  let T : Set (Sym2 κ × X) := {p | ¬ p.1.IsDiag ∧ ∀ i ∈ p.1, p.2 ∈ C i}
  have h1 : D.crossingCount ≤ T.encard := by
    refine encard_le_encard_of_injOn (f := Prod.map (Sym2.map k) id) ?_ ?_
    · rintro ⟨z, x⟩ hz
      induction z using Sym2.ind with | _ e e' => ?_
      rw [mk_mem_crossings] at hz
      refine ⟨fun h => disjoint_left.1 (hd e e' hz.1 (Sym2.mk_isDiag_iff.1 h)) hz.2.1 hz.2.2,
        fun i hi => ?_⟩
      rcases Sym2.mem_iff.1 hi with rfl | rfl
      · exact hC e hz.2.1
      · exact hC e' hz.2.2
    · rintro ⟨z, x⟩ hz ⟨z', x'⟩ hz' h
      obtain rfl : x = x' := congrArg Prod.snd h
      have h : z.map k = z'.map k := congrArg Prod.fst h
      have huniq {e e' : E} (hx : x ∈ D.interior e) (hx' : x ∈ D.interior e') (h : k e = k e') :
          e = e' := by
        by_contra hne
        exact disjoint_left.1 (hd e e' hne h) hx hx'
      induction z using Sym2.ind with | _ e e' => ?_
      induction z' using Sym2.ind with | _ f f' => ?_
      rw [mk_mem_crossings] at hz hz'
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [huniq hz.2.1 hz'.2.1 h1, huniq hz.2.2 hz'.2.2 h2]
      · rw [huniq hz.2.1 hz'.2.2 h1, huniq hz.2.2 hz'.2.1 h2, Sym2.eq_swap]
  refine h1.trans ((encard_le_mul_encard_of_fibers (S := T) (k := s) (A := {z | ¬ z.IsDiag})
    (fun p hp => hp.1) (toFinite _) fun z hz => ?_).trans_eq ?_)
  · induction z using Sym2.ind with | _ i j => ?_
    refine le_trans (encard_le_encard ?_) (hs i j fun h => hz (Sym2.mk_isDiag_iff.2 h))
    exact fun x (hx : (s(i, j), x) ∈ T) =>
      ⟨hx.2 i (Sym2.mem_mk_left _ _), hx.2 j (Sym2.mem_mk_right _ _)⟩
  · rw [encard_eq_ncard_of_finite, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := κ),
      ← Sym2.card_subtype_not_diag, ← Nat.card_eq_fintype_card]
    rfl

/-- **The number of crossing pairs of arcs of given curves**: under the conditions of
`TopComb.Incidences.CrossingDrawing.crossingCount_le_of_curves` at most `s C(m, 2)` pairs of edges
cross. -/
theorem ncard_crossingPairs_le_of_curves {κ : Type*} [Finite κ] (D : CrossingDrawing ends X)
    (k : E → κ) (C : κ → Set X) (hC : ∀ e, D.interior e ⊆ C (k e))
    (hd : ∀ e e', e ≠ e' → k e = k e' → Disjoint (D.interior e) (D.interior e')) {s : ℕ}
    (hs : ∀ i j, i ≠ j → (C i ∩ C j).encard ≤ s) :
    D.crossingPairs.ncard ≤ s * (Nat.card κ).choose 2 :=
  ENat.toNat_le_of_le_natCast ((encard_crossingPairs_le.trans
    (D.crossingCount_le_of_curves k C hC hd hs)).trans_eq (by push_cast; rfl))

end CrossingDrawing

/-- A set with more than two elements contains three different elements. -/
theorem exists_three_of_two_lt_encard {α : Type*} {S : Set α} (h : 2 < S.encard) :
    ∃ x y z, x ∈ S ∧ y ∈ S ∧ z ∈ S ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨T, hT, hT3⟩ := exists_subset_encard_eq (s := S) (k := 3)
    (le_of_eq_of_le (by norm_num) (Order.add_one_le_of_lt h))
  obtain ⟨x, y, z, h1, h2, h3, rfl⟩ := encard_eq_three.1 hT3
  exact ⟨x, y, z, hT (by simp), hT (by simp), hT (by simp), h1, h2, h3⟩

/-- Two different circles in the Euclidean plane have at most two common points. -/
theorem encard_sphere_inter_sphere_le_two {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ}
    (h : (c, r) ≠ (c', r')) : (Metric.sphere c r ∩ Metric.sphere c' r').encard ≤ 2 := by
  by_cases hc : c = c'
  · subst hc
    have : Metric.sphere c r ∩ Metric.sphere c r' = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => h ?_
      rw [← Metric.mem_sphere.1 hx.1, Metric.mem_sphere.1 hx.2]
    simp [this]
  · by_contra! hS
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := exists_three_of_two_lt_encard hS
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hc hxy
      hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 with h | h
    · exact hxz h.symm
    · exact hyz h.symm

/-! ### Vertices on a line and arcs of parabolas -/

/-- The point of the real parameter `x` on the parabola through `a` and `b` with coefficient `c`. -/
def parabolaPoint (a b c x : ℝ) : ℂ :=
  ⟨x, c * ((x - a) * (b - x))⟩

theorem mul_pos_of_mem_openSegment {a b x : ℝ} (hx : x ∈ openSegment ℝ a b) (hab : a ≠ b) :
    0 < (x - a) * (b - x) := by
  rw [openSegment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 : (AffineMap.lineMap a b t - a) * (b - AffineMap.lineMap a b t) =
      t * (1 - t) * (b - a) ^ 2 := by
    rw [AffineMap.lineMap_apply_ring']
    ring
  rw [h1]
  have := sub_pos.2 ht.2
  have := ht.1
  have := sub_ne_zero.2 hab.symm
  positivity

/-- **The drawing with arcs of parabolas** of a multigraph without loops: the vertices are points
of the real line in `ℂ`, and the edge `e` with the ends `a`, `b` is the arc of the parabola
`y = c e (x - a) (b - x)` above the line. -/
@[simps point]
def parabolaDrawing (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (p : V → ℝ)
    (hp : Function.Injective p) (c : E → ℝ) (hc : ∀ e, 0 < c e) : CrossingDrawing ends ℂ where
  point v := (p v : ℂ)
  arc e := ⟨fun t => parabolaPoint (p (ends e).out.1) (p (ends e).out.2) (c e)
    (AffineMap.lineMap (p (ends e).out.1) (p (ends e).out.2) (t : ℝ)), by
      have h (x : ℝ) : parabolaPoint (p (ends e).out.1) (p (ends e).out.2) (c e) x =
          x + (c e * ((x - p (ends e).out.1) * (p (ends e).out.2 - x)) : ℝ) * Complex.I :=
        Complex.mk_eq_add_mul_I _ _
      simp only [h, AffineMap.lineMap_apply_ring']
      fun_prop⟩
  point_injective := Complex.ofReal_injective.comp hp
  arc_ends e := by
    have h1 : s((ends e).out.1, (ends e).out.2) = ends e := Quot.out_eq _
    conv_rhs => rw [← h1]
    simp [parabolaPoint, Complex.ext_iff]
  arc_injOn e t _ t' _ h := by
    have h1 : s((ends e).out.1, (ends e).out.2) = ends e := Quot.out_eq _
    have h2 : (ends e).out.1 ≠ (ends e).out.2 := fun h => hloop e (h1 ▸ Sym2.mk_isDiag_iff.2 h)
    exact Subtype.ext (AffineMap.lineMap_injective ℝ (hp.ne h2) (congrArg Complex.re h))
  arc_ne_point e t ht v h := by
    have h1 : s((ends e).out.1, (ends e).out.2) = ends e := Quot.out_eq _
    have h2 : (ends e).out.1 ≠ (ends e).out.2 := fun h => hloop e (h1 ▸ Sym2.mk_isDiag_iff.2 h)
    have h3 : AffineMap.lineMap (p (ends e).out.1) (p (ends e).out.2) (t : ℝ) ∈
        openSegment ℝ (p (ends e).out.1) (p (ends e).out.2) :=
      image_lineMap_Ioo (p (ends e).out.1) _ ▸ mem_image_of_mem _ ht
    exact (mul_pos (hc e) (mul_pos_of_mem_openSegment h3 (hp.ne h2))).ne'
      ((congrArg Complex.im h).trans (Complex.ofReal_im _))

section Parabola

variable {hloop : ∀ e, ¬ (ends e).IsDiag} {p : V → ℝ} {hp : Function.Injective p} {c : E → ℝ}
  {hc : ∀ e, 0 < c e}

theorem mem_interior_parabolaDrawing {e : E} {z : ℂ}
    (hz : z ∈ (parabolaDrawing ends hloop p hp c hc).interior e) :
    ∃ a b, ends e = s(a, b) ∧ z.re ∈ openSegment ℝ (p a) (p b) ∧
      z = parabolaPoint (p a) (p b) (c e) z.re := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨_, _, (Quot.out_eq (ends e)).symm, ?_, rfl⟩
  exact image_lineMap_Ioo (p (ends e).out.1) (p (ends e).out.2) ▸ mem_image_of_mem _ ht

/-- Two different arcs have at most two crossings. -/
theorem encard_inter_parabolaDrawing_le {e e' : E} (hce : c e ≠ c e') :
    ((parabolaDrawing ends hloop p hp c hc).interior e ∩
      (parabolaDrawing ends hloop p hp c hc).interior e').encard ≤ 2 := by
  by_contra! hS
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := exists_three_of_two_lt_encard hS
  -- the abscissas are zeros of a quadratic polynomial
  let a := p (ends e).out.1
  let b := p (ends e).out.2
  let a' := p (ends e').out.1
  let b' := p (ends e').out.2
  have key {z : ℂ} (hz : z ∈ (parabolaDrawing ends hloop p hp c hc).interior e ∩
      (parabolaDrawing ends hloop p hp c hc).interior e') :
      z = parabolaPoint a b (c e) z.re ∧
        c e * ((z.re - a) * (b - z.re)) = c e' * ((z.re - a') * (b' - z.re)) := by
    obtain ⟨⟨t, -, rfl⟩, ⟨t', -, h⟩⟩ := hz
    refine ⟨rfl, ?_⟩
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    change AffineMap.lineMap a' b' (t' : ℝ) = AffineMap.lineMap a b (t : ℝ) at h1
    change c e' * ((AffineMap.lineMap a' b' (t' : ℝ) - a') *
      (b' - AffineMap.lineMap a' b' (t' : ℝ)))
      = c e * ((AffineMap.lineMap a b (t : ℝ) - a) * (b - AffineMap.lineMap a b (t : ℝ))) at h2
    rw [h1] at h2
    exact h2.symm
  have hre {z z' : ℂ} (hz : z = parabolaPoint a b (c e) z.re)
      (hz' : z' = parabolaPoint a b (c e) z'.re) (hne : z ≠ z') : z.re - z'.re ≠ 0 := fun h =>
    hne (by rw [hz, hz', sub_eq_zero.1 h])
  obtain ⟨hx1, hx2⟩ := key hx
  obtain ⟨hy1, hy2⟩ := key hy
  obtain ⟨hz1, hz2⟩ := key hz
  have h1 : (x.re - y.re) * ((c e' - c e) * (x.re + y.re) +
      (c e * (a + b) - c e' * (a' + b'))) = 0 := by linear_combination hx2 - hy2
  have h2 : (x.re - z.re) * ((c e' - c e) * (x.re + z.re) +
      (c e * (a + b) - c e' * (a' + b'))) = 0 := by linear_combination hx2 - hz2
  have h3 := (mul_eq_zero.1 h1).resolve_left (hre hx1 hy1 hxy)
  have h4 := (mul_eq_zero.1 h2).resolve_left (hre hx1 hz1 hxz)
  have h5 : (c e' - c e) * (y.re - z.re) = 0 := by linear_combination h3 - h4
  exact (mul_ne_zero (sub_ne_zero.2 hce.symm) (hre hy1 hz1 hyz)) h5

end Parabola

/-- **An upper bound for the crossing number.** Let the vertices of a finite multigraph without
loops be different real numbers `p v`, and let `J e` be sets that contain the open intervals between
the ends of the edges `e`. If `P` contains all pairs of different edges for which these sets have a
common point, then the crossing number is at most `2 #P`. -/
theorem crossingNumber_le_two_mul_card [Finite E] (hloop : ∀ e, ¬ (ends e).IsDiag) (p : V → ℝ)
    (hp : Function.Injective p) (J : E → Set ℝ)
    (hJ : ∀ e a b, ends e = s(a, b) → openSegment ℝ (p a) (p b) ⊆ J e) (P : Finset (Sym2 E))
    (hP : ∀ e e', e ≠ e' → (J e ∩ J e').Nonempty → s(e, e') ∈ P) :
    crossingNumber ends ≤ 2 * P.card := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin E
  let c : E → ℝ := fun e => (f e : ℕ) + 1
  have hc (e : E) : 0 < c e := by positivity
  have hcinj : Function.Injective c := fun e e' h => f.injective (Fin.ext (by
    have h : ((f e : ℕ) : ℝ) + 1 = (f e' : ℕ) + 1 := h
    exact_mod_cast add_right_cancel h))
  let D := parabolaDrawing ends hloop p hp c hc
  refine (crossingNumber_le (Homeomorph.refl ℂ) D).trans
    ((D.crossingCount_le_mul fun e e' h => encard_inter_parabolaDrawing_le (hcinj.ne h)).trans ?_)
  rw [← encard_coe_eq_coe_finsetCard]
  refine mul_le_mul_right (encard_le_encard fun z hz => ?_) _
  induction z using Sym2.ind with | _ e e' => ?_
  obtain ⟨hne, z, h, h'⟩ := hz
  obtain ⟨a, b, he, hab, -⟩ := mem_interior_parabolaDrawing h
  obtain ⟨a', b', he', hab', -⟩ := mem_interior_parabolaDrawing h'
  exact hP e e' hne ⟨z.re, hJ e a b he hab, hJ e' a' b' he' hab'⟩

variable [Finite V] [Finite E]

/-- **The crossing number of a finite multigraph without loops** with `e` edges is at most
`2 C(e, 2)`. -/
theorem crossingNumber_le_choose (hloop : ∀ e, ¬ (ends e).IsDiag) :
    crossingNumber ends ≤ 2 * ((Nat.card E).choose 2 : ℕ) := by
  classical
  have := Fintype.ofFinite E
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin V
  refine (crossingNumber_le_two_mul_card hloop (fun v => ((f v : ℕ) : ℝ))
    (Nat.cast_injective.comp (Fin.val_injective.comp f.injective)) (fun _ => univ)
    (fun _ _ _ _ => subset_univ _) (Finset.univ.filter fun z => ¬ z.IsDiag) fun e e' h _ => by
      simpa using h).trans_eq ?_
  rw [Nat.card_eq_fintype_card, ← Sym2.card_subtype_not_diag, Fintype.card_subtype]

/-- **The crossing number of a finite multigraph without loops is finite.** -/
theorem crossingNumber_ne_top (hloop : ∀ e, ¬ (ends e).IsDiag) : crossingNumber ends ≠ ⊤ :=
  ne_top_of_le_ne_top (by exact_mod_cast ENat.natCast_ne_top _) (crossingNumber_le_choose hloop)

theorem pairCrossingNumber_ne_top (hloop : ∀ e, ¬ (ends e).IsDiag) : pairCrossingNumber ends ≠ ⊤ :=
  ne_top_of_le_ne_top (crossingNumber_ne_top hloop) (pairCrossingNumber_le_crossingNumber ends)

theorem independentCrossingNumber_ne_top (hloop : ∀ e, ¬ (ends e).IsDiag) :
    independentCrossingNumber ends ≠ ⊤ :=
  ne_top_of_le_ne_top (crossingNumber_ne_top hloop)
    (independentCrossingNumber_le_crossingNumber ends)

omit [Finite E] in
/-- **The crossing number of a finite simple graph is finite.** -/
theorem graphCrossingNumber_ne_top (G : SimpleGraph V) : graphCrossingNumber G ≠ ⊤ :=
  crossingNumber_ne_top fun e => G.not_isDiag_of_mem_edgeSet e.2

/-! ### The crossing lemma with quotients -/

/-- **The crossing lemma for multigraphs** without loops and with at most `m` edges between two
vertices, for the independent crossing number `c`: `e³ / (64 m v²) - m² v ≤ c`. -/
theorem div_sub_le_toNat_independentCrossingNumber (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ}
    (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) :
    (Nat.card E : ℝ) ^ 3 / (64 * m * (Nat.card V : ℝ) ^ 2) - (m : ℝ) ^ 2 * Nat.card V ≤
      (independentCrossingNumber ends).toNat := by
  have h1 := card_pow_three_le_independentCrossingNumber_of_multiplicity hloop hm
  rw [← ENat.natCast_toNat (independentCrossingNumber_ne_top hloop)] at h1
  rw [sub_le_iff_le_add]
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  rw [mul_comm]
  exact_mod_cast h1

/-- **The crossing lemma for multigraphs** without loops and with at most `m` edges between two
vertices: `e³ / (64 m v²) - m² v ≤ cr`. -/
theorem div_sub_le_toNat_crossingNumber (hloop : ∀ e, ¬ (ends e).IsDiag) {m : ℕ}
    (hm : ∀ z, (ends ⁻¹' {z}).ncard ≤ m) :
    (Nat.card E : ℝ) ^ 3 / (64 * m * (Nat.card V : ℝ) ^ 2) - (m : ℝ) ^ 2 * Nat.card V ≤
      (crossingNumber ends).toNat :=
  (div_sub_le_toNat_independentCrossingNumber hloop hm).trans (Nat.cast_le.2
    (ENat.toNat_le_toNat (independentCrossingNumber_le_crossingNumber ends)
      (crossingNumber_ne_top hloop)))

omit [Finite E] in
/-- **The crossing lemma for simple graphs**: `|E|³ / (64 |V|²) - |V| ≤ cr(G)`. -/
theorem div_sub_le_toNat_graphCrossingNumber (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) ^ 3 / (64 * (Nat.card V : ℝ) ^ 2) - Nat.card V ≤
      (graphCrossingNumber G).toNat := by
  have := div_sub_le_toNat_crossingNumber (ends := (Subtype.val : G.edgeSet → Sym2 V))
    (fun e => G.not_isDiag_of_mem_edgeSet e.2) (ncard_preimage_ends_le_one Subtype.val_injective)
  rw [Nat.card_coe_set_eq] at this
  simpa [graphCrossingNumber] using this

/-! ### Parallel edges -/

/-- **A multigraph with two vertices and any number of parallel edges** has crossing number `0`. -/
theorem crossingNumber_parallel_edges (E : Type*) [Finite E] :
    crossingNumber (fun _ : E => s((0 : Fin 2), 1)) = 0 := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin E
  let c : E → ℝ := fun e => (f e : ℕ) + 1
  let D := parabolaDrawing (fun _ : E => s((0 : Fin 2), 1)) (fun _ h => by simp at h)
    (fun i => ((i : ℕ) : ℝ)) (Nat.cast_injective.comp Fin.val_injective) c fun e => by positivity
  have key {e : E} {z : ℂ} (hz : z ∈ D.interior e) :
      0 < z.re * (1 - z.re) ∧ z.im = c e * (z.re * (1 - z.re)) := by
    obtain ⟨a, b, h, hx, hz⟩ := mem_interior_parabolaDrawing hz
    have him := congrArg Complex.im hz
    change z.im = c e * ((z.re - (a : ℕ)) * ((b : ℕ) - z.re)) at him
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 := mul_pos_of_mem_openSegment hx (by simp)
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero] at h1 him
      exact ⟨h1, him⟩
    · have h1 := mul_pos_of_mem_openSegment hx (by simp)
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] at h1 him
      exact ⟨by linarith, by rw [him]; ring⟩
  rw [← nonpos_iff_eq_zero]
  refine (crossingNumber_le (Homeomorph.refl ℂ) D).trans_eq ?_
  rw [CrossingDrawing.crossingCount, encard_eq_zero]
  refine eq_empty_of_forall_notMem fun ⟨z, x⟩ hz => ?_
  induction z using Sym2.ind with | _ e e' => ?_
  obtain ⟨hne, hx, hx'⟩ := CrossingDrawing.mk_mem_crossings.1 hz
  have h1 := mul_right_cancel₀ (key hx).1.ne' ((key hx).2.symm.trans (key hx').2)
  have h2 : ((f e : ℕ) : ℝ) + 1 = (f e' : ℕ) + 1 := h1
  exact hne (f.injective (Fin.ext (by exact_mod_cast add_right_cancel h2)))

end TopComb.Incidences
