module

public import TopComb.Combinatorics.CircularChromatic
public import TopComb.Nerve.MycielskiSuspension

@[expose] public section

/-!
# Wide colorings and the graphs that classify them

A coloring of a graph is `s`-wide if no walk of odd length less than `2s` joins two vertices of the
same color; for `s = 1` these are the proper colorings, and for `s = 2` the colorings for which the
neighborhood of every color class is independent (`TopComb.IsWideColoring`; A. Gyárfás, T. Jensen
and M. Stiebitz, G. Simonyi and G. Tardos).

* `TopComb.wideColoringGraph s t`: the graph `W(s, t)`, whose vertices are the vectors in
  `{0, …, s}ᵗ` with exactly one coordinate `0` and some coordinate `1`, adjacent if all pairs of
  coordinates are consecutive or both `s`. Its coloring by the place of the coordinate `0` is
  `s`-wide (`TopComb.isWideColoring_wideColoringGraph`), and every `s`-wide `t`-coloring of a graph
  without isolated vertices comes from a homomorphism to `W(s, t)` (`TopComb.IsWideColoring.toHom`).
* `TopComb.IsWideColoring.mycielskiGraph`: an `s`-wide `t`-coloring of `G` extends to an `s`-wide
  `(t + 1)`-coloring of the generalized Mycielski graph with `4s` levels.
* `TopComb.nonempty_hom_circularCompleteGraph`: for `2mq < p` there is a homomorphism from
  `W(s, 2m + 1)` to the circular complete graph `K_{p/q}` for some `s`.
* `TopComb.localColoringGraph n r`: the graph `U(n, r)` of P. Erdős, Z. Füredi, A. Hajnal,
  P. Komjáth, V. Rödl and Á. Seress, which classifies the colorings with `n` colors for which every
  closed neighborhood has at most `r` colors. A graph with a `3`-wide `(2m + 1)`-coloring has a
  homomorphism to `U(2m + 2, m + 2)` (`TopComb.IsWideColoring.nonempty_hom_localColoringGraph`).

## References

* G. Simonyi, G. Tardos, *Local chromatic number, Ky Fan's theorem, and circular colorings*,
  Combinatorica 26 (2006), 587–626, arXiv:math/0407075.
* G. Simonyi, G. Tardos, *Colorful subgraphs in Kneser-like graphs*, European J. Combin. 28 (2007),
  2188–2200, arXiv:math/0512019.
-/

open Finset

namespace TopComb

variable {V C : Type*} {G : SimpleGraph V} {s t : ℕ}

/-- A coloring is `s`-wide if the ends of every walk of odd length less than `2s` have different
colors. -/
def IsWideColoring (G : SimpleGraph V) (s : ℕ) (c : V → C) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), Odd p.length → p.length < 2 * s → c u ≠ c v

namespace IsWideColoring

theorem mono {c : V → C} (h : IsWideColoring G s c) (hst : t ≤ s) : IsWideColoring G t c :=
  fun _ _ p hp hlt => h p hp (by omega)

theorem ne_of_adj {c : V → C} (h : IsWideColoring G s c) (hs : 1 ≤ s) {u v : V}
    (huv : G.Adj u v) : c u ≠ c v :=
  h huv.toWalk (by simp) (by simp; omega)

/-- An `s`-wide coloring with `s ≥ 1` is proper. -/
def toColoring {c : V → C} (h : IsWideColoring G s c) (hs : 1 ≤ s) : G.Coloring C :=
  SimpleGraph.Coloring.mk c fun huv => h.ne_of_adj hs huv

end IsWideColoring

/-! ### Generalized Mycielski graphs -/

namespace Mycielski

variable {r : ℕ}

/-- The height of a vertex of `M_r(G)`: `r` for `z`, and `r - 1 - i` for `(v, i)`. -/
def height (p : Option (V × Fin r)) : ℕ := Option.elim p r fun q => r - 1 - q.2

theorem height_none : height (none : Option (V × Fin r)) = r := rfl

theorem height_some (v : V) (i : Fin r) : height (some (v, i)) = r - 1 - i := rfl

theorem height_adj {a b : Option (V × Fin r)} (h : (mycielskiGraph r G).Adj a b) :
    height a + 1 = height b ∨ height b + 1 = height a ∨ (height a = 0 ∧ height b = 0) := by
  rcases a with _ | ⟨u, i⟩ <;> rcases b with _ | ⟨v, j⟩
  · exact h.elim
  · have h1 : j.val = 0 := h
    have := j.2
    simp only [height_none, height_some]
    omega
  · have h1 : i.val = 0 := h
    have := i.2
    simp only [height_none, height_some]
    omega
  · have h1 : i.val + 1 = j.val ∨ j.val + 1 = i.val ∨ (i.val + 1 = r ∧ j.val + 1 = r) := h.2
    have := i.2
    have := j.2
    simp only [height_some]
    omega

/-- The heights of the ends of a walk differ at most by its length, and the parity of the length is
that of the sum of the heights, unless the walk is long enough to visit the height `0`. -/
theorem height_walk {a b : Option (V × Fin r)} (p : (mycielskiGraph r G).Walk a b) :
    height a ≤ height b + p.length ∧ height b ≤ height a + p.length ∧
      (p.length % 2 = (height a + height b) % 2 ∨ height a + height b + 1 ≤ p.length) := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil]; omega
  | cons h p ih =>
    have := height_adj h
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- A walk of `M_r(G)` projects to a walk of `G` of the same length, unless it is long enough to
visit the vertex `z`. -/
theorem project_walk {a b : Option (V × Fin r)} (p : (mycielskiGraph r G).Walk a b) :
    (∃ v i w j, a = some (v, i) ∧ b = some (w, j) ∧ ∃ q : G.Walk v w, q.length = p.length) ∨
      2 * r ≤ height a + height b + p.length := by
  induction p with
  | @nil a =>
    rcases a with _ | ⟨v, i⟩
    · right
      rw [height_none]
      omega
    · exact Or.inl ⟨v, i, v, i, rfl, rfl, .nil, rfl⟩
  | @cons a a' b h p ih =>
    have h1 := height_adj h
    have h2 := height_walk p
    rw [SimpleGraph.Walk.length_cons]
    rcases a with _ | ⟨u, k⟩
    · right
      rw [height_none] at h1 ⊢
      rcases ih with ⟨v, i, w, j, rfl, rfl, -⟩ | ih
      · have := i.2
        rw [height_some] at h1 h2
        omega
      · omega
    · rcases ih with ⟨v, i, w, j, rfl, rfl, q, hq⟩ | ih
      · exact Or.inl ⟨u, k, w, j, rfl, rfl, .cons h.1 q, by simp [hq]⟩
      · right
        omega

end Mycielski

open Mycielski in
/-- The extension of a coloring `c` of `G` to `M_{4s}(G)`: the vertex `z` and the vertices of even
height at least `2s` get a further color, and `(v, i)` gets the color of `v` otherwise. -/
def wideExtension (s : ℕ) (c : V → Fin t) (p : Option (V × Fin (4 * s))) : Fin (t + 1) :=
  Option.elim p (Fin.last t) fun q =>
    if 2 * s ≤ height (some q) ∧ height (some q) % 2 = 0 then Fin.last t else (c q.1).castSucc

open Mycielski in
/-- **Wide colorings of generalized Mycielski graphs** (Gyárfás, Jensen and Stiebitz; Simonyi and
Tardos): the extension of an `s`-wide coloring of `G` with `t` colors is an `s`-wide coloring of
`M_{4s}(G)` with `t + 1` colors. -/
theorem IsWideColoring.mycielskiGraph {c : V → Fin t} (h : IsWideColoring G s c) :
    IsWideColoring (mycielskiGraph (4 * s) G) s (wideExtension s c) := by
  have hlast {a : Option (V × Fin (4 * s))} (ha : wideExtension s c a = Fin.last t) :
      2 * s ≤ height a ∧ height a % 2 = 0 := by
    rcases a with _ | q
    · rw [height_none]
      omega
    · by_contra hcon
      have : wideExtension s c (some q) = (c q.1).castSucc := ite_eq_right hcon
      exact (Fin.castSucc_lt_last _).ne (this.symm.trans ha)
  have hold {a : Option (V × Fin (4 * s))} (ha : wideExtension s c a ≠ Fin.last t) :
      ¬ (2 * s ≤ height a ∧ height a % 2 = 0) ∧
        ∀ v i, a = some (v, i) → wideExtension s c a = (c v).castSucc := by
    rcases a with _ | q
    · exact (ha rfl).elim
    · have hcon : ¬ (2 * s ≤ height (some q) ∧ height (some q) % 2 = 0) := fun hcon =>
        ha (ite_eq_left hcon)
      refine ⟨hcon, ?_⟩
      rintro v i ⟨rfl⟩
      exact ite_eq_right hcon
  intro a b p hp hlt hab
  obtain ⟨h1, h2, h3⟩ := height_walk p
  obtain ⟨k, hk⟩ := hp
  by_cases ha : wideExtension s c a = Fin.last t
  · have h4 := hlast ha
    have h5 := hlast (hab ▸ ha)
    omega
  · have h4 := hold ha
    have h5 := hold (hab ▸ ha)
    rcases project_walk p with ⟨v, i, w, j, rfl, rfl, q, hq⟩ | h6
    · refine h q (hq ▸ ⟨k, hk⟩) (hq ▸ hlt) (Fin.castSucc_injective _ ?_)
      rw [← h4.2 v i rfl, ← h5.2 w j rfl, hab]
    · have h7 : height a ≤ 4 * s := by
        rcases a with _ | ⟨v, i⟩
        · exact le_rfl
        · rw [height_some]
          omega
      have h8 : height b ≤ 4 * s := by
        rcases b with _ | ⟨v, i⟩
        · exact le_rfl
        · rw [height_some]
          omega
      have h9 := h4.1
      have h10 := h5.1
      omega

/-! ### The graphs `W(s, t)` -/

/-- The vertices of `W(s, t)`: the vectors in `{0, …, s}ᵗ` with exactly one coordinate `0` and some
coordinate `1`. -/
abbrev WideVector (s t : ℕ) : Type :=
  {x : Fin t → Fin (s + 1) // (∃! i, (x i).val = 0) ∧ ∃ j, (x j).val = 1}

noncomputable instance (s t : ℕ) : Fintype (WideVector s t) := Fintype.ofFinite _

/-- The graph `W(s, t)` of Simonyi and Tardos (arXiv:math/0512019, Definition 4): two vectors are
adjacent if in every place their coordinates are consecutive or both `s`. -/
def wideColoringGraph (s t : ℕ) : SimpleGraph (WideVector s t) where
  Adj x y := ∀ i, (x.val i).val + 1 = (y.val i).val ∨ (y.val i).val + 1 = (x.val i).val ∨
    ((x.val i).val = s ∧ (y.val i).val = s)
  symm := ⟨fun x y h i => by have := h i; omega⟩
  loopless := ⟨fun x h => by
    obtain ⟨⟨i, hi, -⟩, j, hj⟩ := x.property
    have := h i
    have := (x.val j).2
    omega⟩

/-- The color of a vertex of `W(s, t)`: the place of its coordinate `0`. -/
noncomputable def wideColoringGraphColor (x : WideVector s t) : Fin t :=
  x.property.1.choose

theorem wideColoringGraphColor_eq_iff {x : WideVector s t} {i : Fin t} :
    wideColoringGraphColor x = i ↔ (x.val i).val = 0 :=
  ⟨fun h => h ▸ x.property.1.choose_spec.1, fun h => (x.property.1.choose_spec.2 i h).symm⟩

/-- A coordinate of the ends of a walk in `W(s, t)`: the parity of the length of the walk is that of
the sum of the two values, unless the walk is long enough to have a vertex with the value `s`. -/
theorem wideColoringGraph_walk {x y : WideVector s t} (p : (wideColoringGraph s t).Walk x y)
    (i : Fin t) :
    (x.val i).val ≤ (y.val i).val + p.length ∧ (y.val i).val ≤ (x.val i).val + p.length ∧
      (p.length % 2 = ((x.val i).val + (y.val i).val) % 2 ∨
        2 * s + 1 ≤ (x.val i).val + (y.val i).val + p.length) := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil]; omega
  | cons h p ih =>
    have := h i
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- The coloring of `W(s, t)` by the place of the coordinate `0` is `s`-wide. -/
theorem isWideColoring_wideColoringGraph (s t : ℕ) :
    IsWideColoring (wideColoringGraph s t) s wideColoringGraphColor := by
  intro x y p hp hlt hxy
  have h1 := wideColoringGraphColor_eq_iff.1 (rfl : wideColoringGraphColor x = _)
  have h2 := wideColoringGraphColor_eq_iff.1 hxy.symm
  have key := wideColoringGraph_walk p (wideColoringGraphColor x)
  rw [h1, h2] at key
  obtain ⟨k, hk⟩ := hp
  omega

namespace IsWideColoring

variable {c : V → Fin t}

/-- The least length of a walk from `v` to a vertex of color `j`, cut off at `s`. -/
noncomputable def colorDist (G : SimpleGraph V) (s : ℕ) (c : V → Fin t) (v : V) (j : Fin t) : ℕ :=
  sInf ({n | ∃ w, c w = j ∧ ∃ p : G.Walk v w, p.length = n} ∪ {s})

theorem colorDist_le (v : V) (j : Fin t) : colorDist G s c v j ≤ s :=
  Nat.sInf_le (Or.inr rfl)

theorem colorDist_le_length {v w : V} (p : G.Walk v w) : colorDist G s c v (c w) ≤ p.length :=
  Nat.sInf_le (Or.inl ⟨w, rfl, p, rfl⟩)

theorem exists_walk {v : V} {j : Fin t} (h : colorDist G s c v j < s) :
    ∃ w, c w = j ∧ ∃ p : G.Walk v w, p.length = colorDist G s c v j := by
  have := Nat.sInf_mem (s := {n | ∃ w, c w = j ∧ ∃ p : G.Walk v w, p.length = n} ∪ {s})
    ⟨s, Or.inr rfl⟩
  exact this.resolve_right h.ne

theorem colorDist_le_succ {v w : V} (h : G.Adj v w) (j : Fin t) :
    colorDist G s c v j ≤ colorDist G s c w j + 1 := by
  rcases (colorDist_le (G := G) (s := s) (c := c) w j).lt_or_eq with h1 | h1
  · obtain ⟨u, rfl, p, hp⟩ := exists_walk h1
    exact (colorDist_le_length (p.cons h)).trans_eq (by rw [SimpleGraph.Walk.length_cons, hp])
  · rw [h1]
    exact (colorDist_le v j).trans (Nat.le_succ s)

theorem colorDist_adj (hc : IsWideColoring G s c) {v w : V} (h : G.Adj v w) (j : Fin t) :
    colorDist G s c v j + 1 = colorDist G s c w j ∨
      colorDist G s c w j + 1 = colorDist G s c v j ∨
        (colorDist G s c v j = s ∧ colorDist G s c w j = s) := by
  have h1 := colorDist_le_succ (s := s) (c := c) h j
  have h2 := colorDist_le_succ (s := s) (c := c) h.symm j
  by_cases h3 : colorDist G s c v j = colorDist G s c w j
  · right; right
    by_contra h4
    have h5 := colorDist_le (G := G) (s := s) (c := c) v j
    obtain ⟨a, ha, p, hp⟩ := exists_walk (G := G) (s := s) (c := c) (v := v) (j := j) (by omega)
    obtain ⟨b, hb, q, hq⟩ := exists_walk (G := G) (s := s) (c := c) (v := w) (j := j) (by omega)
    have h6 : (p.reverse.append (q.cons h)).length = 2 * colorDist G s c v j + 1 := by
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        SimpleGraph.Walk.length_cons]
      omega
    exact hc (p.reverse.append (q.cons h)) (h6 ▸ ⟨_, rfl⟩) (by omega) (ha.trans hb.symm)
  · omega

theorem colorDist_eq_zero_iff (hs : 1 ≤ s) {v : V} {j : Fin t} :
    colorDist G s c v j = 0 ↔ c v = j := by
  constructor
  · intro h
    obtain ⟨w, hw, p, hp⟩ := exists_walk (G := G) (s := s) (c := c) (v := v) (j := j) (by omega)
    rw [h] at hp
    rwa [SimpleGraph.Walk.eq_of_length_eq_zero hp]
  · rintro rfl
    exact Nat.le_zero.1 (colorDist_le_length (.nil : G.Walk v v))

/-- An `s`-wide coloring with `t` colors of a graph without isolated vertices gives a homomorphism
to `W(s, t)`: the coordinates of the image of `v` are the distances to the color classes, cut off
at `s`. -/
noncomputable def toHom (hc : IsWideColoring G s c) (hs : 1 ≤ s) (hG : ∀ v, ∃ w, G.Adj v w) :
    G →g wideColoringGraph s t where
  toFun v := ⟨fun j => ⟨colorDist G s c v j, Nat.lt_succ_of_le (colorDist_le v j)⟩,
    ⟨c v, (colorDist_eq_zero_iff hs).2 rfl, fun _ hj => ((colorDist_eq_zero_iff hs).1 hj).symm⟩, by
      obtain ⟨w, hw⟩ := hG v
      have h1 : colorDist G s c v (c w) ≤ 1 := colorDist_le_length hw.toWalk
      have h2 : colorDist G s c v (c w) ≠ 0 := fun h0 =>
        hc.ne_of_adj hs hw ((colorDist_eq_zero_iff hs).1 h0)
      exact ⟨c w, by dsimp only; omega⟩⟩
  map_rel' h := fun j => hc.colorDist_adj h j

end IsWideColoring

/-! ### Circular complete graphs -/

private theorem floor_sub {a b : ℝ} {p q : ℕ} (ha : 0 ≤ a) (h1 : a + q ≤ b)
    (h2 : b + q ≤ a + p) : ⌊a⌋₊ + q ≤ ⌊b⌋₊ ∧ ⌊b⌋₊ + q ≤ ⌊a⌋₊ + p := by
  have hb : 0 ≤ b := ha.trans ((le_add_of_nonneg_right (Nat.cast_nonneg q)).trans h1)
  exact ⟨(Nat.floor_add_natCast ha q).symm.trans_le (Nat.floor_le_floor h1),
    (Nat.floor_add_natCast hb q).symm.trans_le
      ((Nat.floor_le_floor h2).trans_eq (Nat.floor_add_natCast ha p))⟩

/-- For `2mq < p` and large `s` there is a homomorphism from `W(s, 2m + 1)` to the circular complete
graph `K_{p/q}` (Simonyi and Tardos, arXiv:math/0407075: circular colorings from wide colorings with
an odd number of colors). With `q < σ` and `2mσ < p`, a vertex of the last color goes to `0`. A
vertex of color `j < 2m` at distance `l ≥ 1` from the last color class goes to `(j + 1)σ` if `j + l`
is odd and to a point of `[jσ, (j + 1)σ]` that moves from the left end to the right end with growing
`l` if `j + l` is even. -/
theorem nonempty_hom_circularCompleteGraph {p q m : ℕ} (hq : 1 ≤ q) (hm : 1 ≤ m)
    (h : 2 * m * q < p) :
    ∃ s, 1 ≤ s ∧ Nonempty (wideColoringGraph s (2 * m + 1) →g circularCompleteGraph p q) := by
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have hp : (2 * m * q : ℝ) < p := by exact_mod_cast h
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : ℝ, q < σ ∧ 2 * m * σ < p := by
    obtain ⟨σ, h1, h2⟩ := exists_between (show (q : ℝ) < p / (2 * m) by
      rw [lt_div_iff₀ hm']; linarith)
    exact ⟨σ, h1, by rw [lt_div_iff₀ hm'] at h2; linarith⟩
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hσ0 : 0 < σ := hq0.trans_lt hσ1
  set η := σ - q with hη
  have hη0 : 0 < η := sub_pos.2 hσ1
  obtain ⟨N, hN⟩ := exists_nat_ge (σ / η)
  rw [div_le_iff₀ hη0] at hN
  refine ⟨N + 1, by omega, ?_⟩
  -- the point in the interval `[jσ, (j + 1)σ]`
  let b (l : ℕ) : ℝ := min σ (((l : ℝ) - 1) * η)
  have hb1 : b 1 = 0 := by simp [b, hσ0.le]
  have hbN : b (N + 1) = σ := by simp [b, hN]
  have hbσ (l) : b l ≤ σ := min_le_left _ _
  have hb0 {l} (hl : 1 ≤ l) : 0 ≤ b l := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hl
    exact le_min hσ0.le (mul_nonneg (by linarith) hη0.le)
  have hbs (l) : b l ≤ b (l + 1) ∧ b (l + 1) ≤ b l + η := by
    constructor
    · refine min_le_min_left _ (mul_le_mul_of_nonneg_right ?_ hη0.le)
      push_cast
      linarith
    · change min _ _ ≤ min _ _ + _
      rw [← min_add_add_right]
      refine min_le_min (by linarith) (le_of_eq ?_)
      push_cast
      ring
  let B (j l : ℕ) : ℝ := if (j + l) % 2 = 1 then σ else b l
  have hB (j l) (hl : 1 ≤ l) : 0 ≤ B j l ∧ B j l ≤ σ := by
    dsimp only [B]
    split_ifs
    · exact ⟨hσ0.le, le_rfl⟩
    · exact ⟨hb0 hl, hbσ l⟩
  -- the differences of the points of adjacent vertices with colors `j < k < 2m`
  have hdiff {j k l l' : ℕ} (hjk : j < k) (hk : k < 2 * m) (hl : 1 ≤ l) (hl' : 1 ≤ l')
      (hll : l + 1 = l' ∨ l' + 1 = l ∨ (l = N + 1 ∧ l' = N + 1)) :
      (j * σ + B j l) + q ≤ k * σ + B k l' ∧ (k * σ + B k l') + q ≤ (j * σ + B j l) + p := by
    have h1 := hB j l hl
    have h2 := hB k l' hl'
    have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    by_cases hodd : (j + k) % 2 = 1
    · have h4 : |B k l' - B j l| ≤ η := by
        rcases hll with rfl | rfl | ⟨rfl, rfl⟩
        · have h5 := hbs l
          dsimp only [B]
          rw [abs_le]
          split_ifs <;> first | (constructor <;> linarith) | (exfalso; omega)
        · have h5 := hbs l'
          dsimp only [B]
          rw [abs_le]
          split_ifs <;> first | (constructor <;> linarith) | (exfalso; omega)
        · simp only [B, hbN, ite_self, sub_self, abs_zero]
          exact hη0.le
      rw [abs_le] at h4
      have h6 : (k : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hk
      have h7 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      constructor
      · nlinarith
      · nlinarith
    · have h4 : (j : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : j + 2 ≤ k)
      have h6 : (k : ℝ) + 2 ≤ 2 * m + j := by exact_mod_cast (by omega : k + 2 ≤ 2 * m + j)
      constructor
      · nlinarith
      · nlinarith
  -- the differences from `0` of the points of the neighbors of a vertex of the last color
  have hzero {j : ℕ} (hj : j < 2 * m) :
      (0 : ℝ) + q ≤ j * σ + B j 1 ∧ (j * σ + B j 1) + q ≤ 0 + p := by
    dsimp only [B]
    split_ifs with h1
    · have h2 : (j : ℝ) + 2 ≤ 2 * m := by exact_mod_cast (by omega : j + 2 ≤ 2 * m)
      have h3 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      constructor <;> nlinarith
    · have h2 : (j : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hj
      have h3 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      rw [hb1]
      constructor <;> nlinarith
  -- the map
  let z := Fin.last (2 * m)
  let F (x : WideVector (N + 1) (2 * m + 1)) : ℝ :=
    if (x.val z).val = 0 then 0 else
      (wideColoringGraphColor x).val * σ + B (wideColoringGraphColor x).val (x.val z).val
  have hcol {x : WideVector (N + 1) (2 * m + 1)} (hx : (x.val z).val ≠ 0) :
      (wideColoringGraphColor x).val < 2 * m :=
    Fin.val_lt_last fun h0 => hx (wideColoringGraphColor_eq_iff.1 h0)
  have hF0 (x) : 0 ≤ F x := by
    dsimp only [F]
    split_ifs with hx
    · exact le_rfl
    · have := hB (wideColoringGraphColor x).val _ (Nat.one_le_iff_ne_zero.2 hx)
      positivity [this.1]
  have hFp (x) : F x < p := by
    dsimp only [F]
    split_ifs with hx
    · exact (mul_nonneg hm'.le hσ0.le).trans_lt hσ2
    · have h1 := hB (wideColoringGraphColor x).val _ (Nat.one_le_iff_ne_zero.2 hx)
      have h2 : ((wideColoringGraphColor x).val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hcol hx
      nlinarith
  have key {x y} (hxy : (wideColoringGraph (N + 1) (2 * m + 1)).Adj x y) :
      (F x + q ≤ F y ∧ F y + q ≤ F x + p) ∨ (F y + q ≤ F x ∧ F x + q ≤ F y + p) := by
    have hz := hxy z
    by_cases hx : (x.val z).val = 0
    · have hy : (y.val z).val = 1 := by omega
      have h1 := hzero (hcol (x := y) (by omega))
      left
      simpa only [F, hx, hy, ite_true, one_ne_zero, ite_false] using h1
    · by_cases hy : (y.val z).val = 0
      · have hx' : (x.val z).val = 1 := by omega
        have h1 := hzero (hcol (x := x) (by omega))
        right
        simpa only [F, hx', hy, ite_true, one_ne_zero, ite_false] using h1
      · have hne : (wideColoringGraphColor x).val ≠ (wideColoringGraphColor y).val := fun h0 =>
          (isWideColoring_wideColoringGraph _ _).ne_of_adj (by omega) hxy (Fin.ext h0)
        have h1 := Nat.one_le_iff_ne_zero.2 hx
        have h2 := Nat.one_le_iff_ne_zero.2 hy
        simp only [F, hx, hy, ite_false]
        rcases lt_or_gt_of_ne hne with h3 | h3
        · exact Or.inl (hdiff h3 (hcol hy) h1 h2 hz)
        · exact Or.inr (hdiff h3 (hcol hx) h2 h1 (by omega))
  refine ⟨⟨fun x => ⟨⌊F x⌋₊, (Nat.floor_lt (hF0 x)).2 (hFp x)⟩, fun {x y} hxy => ?_⟩⟩
  rw [circularCompleteGraph_adj_iff hq, le_abs, abs_le]
  rcases key hxy with h1 | h1
  · have := floor_sub (hF0 x) h1.1 h1.2
    dsimp only
    omega
  · have := floor_sub (hF0 y) h1.1 h1.2
    dsimp only
    omega

/-! ### Local colorings -/

/-- The graph `U(n, r)` (Erdős, Füredi, Hajnal, Komjáth, Rödl and Seress): the vertices are the
pairs of `i ∈ [n]` and a set `A ⊆ [n]` with `r - 1` elements and `i ∉ A`; the pairs `(i, A)` and
`(j, B)` are adjacent if `i ∈ B` and `j ∈ A`. -/
def localColoringGraph (n r : ℕ) :
    SimpleGraph {p : Fin n × Finset (Fin n) // p.1 ∉ p.2 ∧ p.2.card + 1 = r} where
  Adj p q := p.val.1 ∈ q.val.2 ∧ q.val.1 ∈ p.val.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun p h => p.property.1 h.1⟩

/-- For `r ≤ n` the graph `U(n + 1, r)` has a proper coloring with `n` colors. -/
theorem colorable_localColoringGraph {n r : ℕ} (hr : r ≤ n) :
    (localColoringGraph (n + 1) r).Colorable n := by
  -- a color different from the last one that is not in `A`
  have hex (A : Finset (Fin (n + 1))) (hA : A.card + 1 = r) : ∃ a : Fin n, a.castSucc ∉ A := by
    by_contra! hcon
    have : (univ.map Fin.castSuccEmb : Finset (Fin (n + 1))) ⊆ A := by
      intro x hx
      obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact hcon a
    have := card_le_card this
    rw [card_map, card_univ, Fintype.card_fin] at this
    omega
  choose f hf using hex
  classical
  refine ⟨SimpleGraph.Coloring.mk (fun p => if h : p.val.1 = Fin.last n then
    f p.val.2 p.property.2 else p.val.1.castPred h) fun {p q} hpq heq => ?_⟩
  split_ifs at heq with h1 h2 h2
  · exact p.property.1 ((h1.trans h2.symm) ▸ hpq.2)
  · refine hf _ p.property.2 ?_
    rw [heq, Fin.castSucc_castPred]
    exact hpq.2
  · refine hf _ q.property.2 ?_
    rw [← heq, Fin.castSucc_castPred]
    exact hpq.1
  · have h3 : p.val.1 = q.val.1 := Fin.castPred_inj.1 heq
    exact p.property.1 (h3 ▸ hpq.2)

/-- **Local colorings from wide colorings** (Simonyi and Tardos, arXiv:math/0407075): a graph with a
`3`-wide coloring with `2m + 1` colors has a homomorphism to `U(2m + 2, m + 2)`. All neighbors of
the vertices with more than `m` colors in their neighborhood get one further color. Two adjacent
vertices do not both get it: they would be neighbors of two vertices whose neighborhoods have more
than `m` of the `2m + 1` colors each, but the coloring is `3`-wide, so these neighborhoods have no
common color. -/
theorem IsWideColoring.nonempty_hom_localColoringGraph {m : ℕ} {c : V → Fin (2 * m + 1)}
    (hc : IsWideColoring G 3 c) :
    Nonempty (G →g localColoringGraph (2 * m + 2) (m + 2)) := by
  classical
  -- the colors in the neighborhood of a vertex
  let S (v : V) : Finset (Fin (2 * m + 1)) := univ.filter fun j => ∃ w, G.Adj v w ∧ c w = j
  let R (u : V) : Prop := ∃ v, G.Adj u v ∧ m + 1 ≤ (S v).card
  have hR {u u'} (h : G.Adj u u') : ¬ (R u ∧ R u') := by
    rintro ⟨⟨v, hv, hvS⟩, ⟨v', hv', hvS'⟩⟩
    have hd : Disjoint (S v) (S v') := by
      refine disjoint_left.2 fun j hj hj' => ?_
      obtain ⟨-, a, ha, rfl⟩ := mem_filter.1 hj
      obtain ⟨-, a', ha', hcol⟩ := mem_filter.1 hj'
      refine hc (.cons ha.symm (.cons hv.symm (.cons h (.cons hv' (.cons ha' .nil))))) ?_ ?_
        hcol.symm
      · exact ⟨2, rfl⟩
      · change 5 < 2 * 3
        omega
    have := card_le_univ (S v ∪ S v')
    rw [card_union_of_disjoint hd, Fintype.card_fin] at this
    omega
  let c' (u : V) : Fin (2 * m + 2) := if R u then Fin.last _ else (c u).castSucc
  have hc' {u u'} (h : G.Adj u u') : c' u ≠ c' u' := by
    dsimp only [c']
    split_ifs with h1 h2 h2
    · exact (hR h ⟨h1, h2⟩).elim
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact fun h0 => hc.ne_of_adj (by omega) h (Fin.castSucc_injective _ h0)
  let T (v : V) : Finset (Fin (2 * m + 2)) := univ.filter fun j => ∃ w, G.Adj v w ∧ c' w = j
  have hT (v) : (T v).card ≤ m + 1 := by
    by_cases hv : m + 1 ≤ (S v).card
    · have : T v ⊆ {Fin.last _} := by
        intro j hj
        obtain ⟨-, w, hw, rfl⟩ := mem_filter.1 hj
        exact mem_singleton.2 (ite_eq_left ⟨v, hw.symm, hv⟩)
      exact (card_le_card this).trans (by simp)
    · have : T v ⊆ insert (Fin.last _) ((S v).map Fin.castSuccEmb) := by
        intro j hj
        obtain ⟨-, w, hw, rfl⟩ := mem_filter.1 hj
        by_cases hw' : R w
        · exact mem_insert.2 (Or.inl (ite_eq_left hw'))
        · refine mem_insert_of_mem (mem_map.2 ⟨c w, mem_filter.2 ⟨mem_univ _, w, hw, rfl⟩, ?_⟩)
          exact (ite_eq_right hw').symm
      refine (card_le_card this).trans ((card_insert_le _ _).trans ?_)
      rw [card_map]
      omega
  have hA (v) : ∃ A, T v ⊆ A ∧ A ⊆ univ.erase (c' v) ∧ A.card = m + 1 := by
    refine exists_subsuperset_card_eq (fun j hj => mem_erase.2 ⟨?_, mem_univ _⟩) (hT v) ?_
    · obtain ⟨-, w, hw, rfl⟩ := mem_filter.1 hj
      exact (hc' hw).symm
    · rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
  choose A hTA hAc hAm using hA
  exact ⟨⟨fun v => ⟨(c' v, A v), fun h => (mem_erase.1 (hAc v h)).1 rfl, by rw [hAm]⟩,
    fun {v w} h => ⟨hTA w (mem_filter.2 ⟨mem_univ _, v, h.symm, rfl⟩),
      hTA v (mem_filter.2 ⟨mem_univ _, w, h, rfl⟩)⟩⟩⟩

end TopComb
