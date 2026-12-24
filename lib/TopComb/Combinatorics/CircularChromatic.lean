module

public import Mathlib.Analysis.Complex.Angle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TopComb.Combinatorics.FractionalChromatic
public import TopComb.Index.CircularColoring

/-!
# Circular colourings: circle graphs, finite circular graphs and `χ(G) - 1 < χ_c(G) ≤ χ(G)`

`TopComb.IsCircularColoring G r f` and the circular chromatic number
`TopComb.circularChromaticNumber G` are defined in `TopComb.Index.CircularColoring`, with points on
a circle of circumference `π`. This file describes them by graph homomorphisms.

* `circleGraph r`: the graph `R_r` on the unit vectors of the plane, adjacent if their angle is at
  least `2π / r`. For `r > 0` the `r`-circular colourings of `G` are the homomorphisms `G → R_r`
  (`nonempty_hom_circleGraph_iff`), so `χ_c(G)` is the infimum of these `r`
  (`circularChromaticNumber_eq_sInf_circleGraph`).
* `circularCompleteGraph n k`: the graph `R_{n,k}` on `n` points, with `x` and `y` adjacent if
  `k ≤ |x - y| ≤ n - k`; also known as the circular complete graph or the rational complete graph
  `K_{n/k}`. The infimum of `n / k` over the homomorphisms `G → R_{n,k}` is `χ_c(G)` for every graph
  `G` (`circularChromaticNumber_eq_sInf_circularCompleteGraph`).
* `IsCircularColoring.colorable_ceil`: an `r`-circular colouring gives a colouring with `⌈r⌉`
  colours.
* `exists_isCircularColoring_eq`: for a finite graph with an edge the infimum is a minimum. Hence
  `χ(G) = ⌈χ_c(G)⌉` (`chromaticNumber_eq_ceil`), that is, `χ(G) - 1 < χ_c(G) ≤ χ(G)`.
* `fractionalChromaticNumber_le_circularChromaticNumber`: `χ_f(G) ≤ χ_c(G)`, from a homomorphism
  `R_{n,k} → KG(n, k)`. Both numbers are `n / k` for the graph `R_{n,k}` with `n ≥ 2k`
  (`fractionalChromaticNumber_circularCompleteGraph`,
  `circularChromaticNumber_circularCompleteGraph`).
* Examples: `R_{2k,k}` is a perfect matching, `R_{2k+1,k}` a cycle, `R_{n,1}` is complete and
  `R_{n,2}` is the complement of a cycle.

For a graph without edges every `r > 0` admits a circular colouring, so the value of
`circularChromaticNumber` is `0`; statements that need an edge assume `G ≠ ⊥`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 17.2.3, pp. 300–301.
* A. Vince, *Star chromatic number*, J. Graph Theory 12 (1988), 551–559.
* X. Zhu, *Circular chromatic number: a survey*, Discrete Math. 229 (2001), 371–410.
-/

@[expose] public section

noncomputable section

open Real SimpleGraph

namespace TopComb

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : ℝ} {n k : ℕ}

/-! ### Functoriality -/

/-- The composition of a homomorphism with an `r`-circular colouring is an `r`-circular
colouring. -/
theorem IsCircularColoring.comp {f : W → AddCircle π} (hf : IsCircularColoring H r f)
    (φ : G →g H) : IsCircularColoring G r (f ∘ φ) :=
  fun _ _ h => hf _ _ (φ.map_rel h)

/-- `χ_c(G) ≤ r` for a graph with an `r`-circular colouring. -/
theorem IsCircularColoring.circularChromaticNumber_le (hr : 0 < r) {f : V → AddCircle π}
    (hf : IsCircularColoring G r f) : circularChromaticNumber G ≤ r :=
  csInf_le ⟨0, fun _ hr => hr.1.le⟩ ⟨hr, f, hf⟩

/-- The circular chromatic number is nonnegative. -/
theorem circularChromaticNumber_nonneg (G : SimpleGraph V) : 0 ≤ circularChromaticNumber G :=
  Real.sInf_nonneg fun _ h => h.1.le

/-- A graph with a colouring by finitely many colours has a circular colouring. -/
theorem circularColorings_nonempty (h : G.Colorable n) :
    {r : ℝ | 0 < r ∧ ∃ f : V → AddCircle π, IsCircularColoring G r f}.Nonempty := by
  obtain ⟨c⟩ := h.mono n.le_succ
  exact ⟨(n + 1 : ℕ), by positivity, _, isCircularColoring_of_coloring c⟩

/-- The circular chromatic number is monotone under homomorphisms to graphs with finite chromatic
number. -/
theorem circularChromaticNumber_le_of_hom (φ : G →g H) (h : H.Colorable n) :
    circularChromaticNumber G ≤ circularChromaticNumber H :=
  csInf_le_csInf ⟨0, fun _ hr => hr.1.le⟩ (circularColorings_nonempty h)
    fun _ ⟨hr, _, hf⟩ => ⟨hr, _, hf.comp φ⟩

/-! ### The circle graphs -/

/-- The graph `R_r` on the unit vectors of the plane `ℂ`: two different vectors are adjacent if
their angle, a number in `[0, π]`, is at least `2π / r`. -/
def circleGraph (r : ℝ) : SimpleGraph Circle where
  Adj x y := x ≠ y ∧ 2 * π / r ≤ InnerProductGeometry.angle (x : ℂ) y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [InnerProductGeometry.angle_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For `r > 0`, two unit vectors are adjacent in `R_r` if and only if their angle is at least
`2π / r`. -/
theorem circleGraph_adj_iff (hr : 0 < r) {x y : Circle} :
    (circleGraph r).Adj x y ↔ 2 * π / r ≤ InnerProductGeometry.angle (x : ℂ) y := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rintro rfl
  rw [InnerProductGeometry.angle_self x.coe_ne_zero] at h
  exact absurd h (not_le.2 (by positivity))

/-- The angle of two points of the unit circle is twice their distance in `ℝ/πℤ`. -/
theorem angle_toCircle (a b : AddCircle π) :
    InnerProductGeometry.angle (a.toCircle : ℂ) b.toCircle = 2 * dist a b := by
  induction a using QuotientAddGroup.induction_on with | H x => ?_
  induction b using QuotientAddGroup.induction_on with | H y => ?_
  have h (x : ℝ) : ((AddCircle.toCircle (x : AddCircle π) : Circle) : ℂ) =
      Complex.exp ((2 * x : ℝ) * Complex.I) := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, mul_div_assoc, div_self pi_ne_zero, mul_one]
  rw [h, h, Complex.angle_exp_exp, dist_eq_norm, ← AddCircle.coe_sub]
  set u := toIocMod two_pi_pos (-π) (2 * x - 2 * y) with hu
  have hmem : u ∈ Set.Ioc (-π) (-π + 2 * π) := toIocMod_mem_Ioc _ _ _
  have e : x - y = u / 2 + toIocDiv two_pi_pos (-π) (2 * x - 2 * y) • π := by
    have := toIocMod_add_toIocDiv_zsmul two_pi_pos (-π) (2 * x - 2 * y)
    rw [← hu, zsmul_eq_mul] at this
    rw [zsmul_eq_mul]
    linarith
  have h2 : ((x - y : ℝ) : AddCircle π) = (u / 2 : ℝ) := by
    rw [e, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  rw [h2, (AddCircle.norm_coe_eq_abs_iff π pi_ne_zero).2, abs_div, abs_two]
  · ring
  · rw [abs_div, abs_two, abs_of_pos pi_pos]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨hmem.1.le, ?_⟩) two_pos.le
    linarith [hmem.2]

/-- For `r > 0`, a map `f` to the circle `ℝ/πℤ` is an `r`-circular colouring if and only if the
corresponding map to the unit circle is a homomorphism to `R_r`. -/
theorem isCircularColoring_iff_circleGraph (hr : 0 < r) {f : V → AddCircle π} :
    IsCircularColoring G r f ↔
      ∀ v w, G.Adj v w → (circleGraph r).Adj (f v).toCircle (f w).toCircle := by
  refine forall₂_congr fun v w => imp_congr_right fun _ => ?_
  rw [circleGraph_adj_iff hr, angle_toCircle, mul_div_assoc]
  exact (mul_le_mul_iff_of_pos_left two_pos).symm

/-- For `r > 0`, a graph has an `r`-circular colouring if and only if it has a homomorphism to the
circle graph `R_r`. -/
theorem nonempty_hom_circleGraph_iff (hr : 0 < r) :
    Nonempty (G →g circleGraph r) ↔ ∃ f : V → AddCircle π, IsCircularColoring G r f := by
  constructor
  · rintro ⟨φ⟩
    let e := AddCircle.homeomorphCircle pi_ne_zero
    refine ⟨fun v => e.symm (φ v), (isCircularColoring_iff_circleGraph hr).2 fun v w h => ?_⟩
    rw [← AddCircle.homeomorphCircle_apply pi_ne_zero,
      ← AddCircle.homeomorphCircle_apply pi_ne_zero,
      e.apply_symm_apply, e.apply_symm_apply]
    exact φ.map_rel h
  · rintro ⟨f, hf⟩
    exact ⟨⟨fun v => (f v).toCircle, fun h => (isCircularColoring_iff_circleGraph hr).1 hf _ _ h⟩⟩

/-- The circular chromatic number is the infimum of the `r > 0` with a homomorphism `G → R_r`. -/
theorem circularChromaticNumber_eq_sInf_circleGraph (G : SimpleGraph V) :
    circularChromaticNumber G = sInf {r : ℝ | 0 < r ∧ Nonempty (G →g circleGraph r)} := by
  unfold circularChromaticNumber
  congr 1
  ext r
  exact and_congr_right fun hr => (nonempty_hom_circleGraph_iff hr).symm

/-- For a graph with an edge, the infimum may be taken over `r ≥ 2`. -/
theorem circularChromaticNumber_eq_sInf_two_le (h : G ≠ ⊥) :
    circularChromaticNumber G = sInf {r : ℝ | 2 ≤ r ∧ Nonempty (G →g circleGraph r)} := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 h
  rw [circularChromaticNumber_eq_sInf_circleGraph]
  congr 1
  ext r
  constructor
  · rintro ⟨hr, hφ⟩
    obtain ⟨f, hf⟩ := (nonempty_hom_circleGraph_iff hr).1 hφ
    exact ⟨two_le_of_isCircularColoring hr hf hvw, hφ⟩
  · rintro ⟨hr, hφ⟩
    exact ⟨two_pos.trans_le hr, hφ⟩

/-- `χ_c(G) ≥ 2` for a graph with an edge and finite chromatic number. -/
theorem two_le_circularChromaticNumber (h : G ≠ ⊥) (hc : G.Colorable n) :
    2 ≤ circularChromaticNumber G := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 h
  exact le_csInf (circularColorings_nonempty hc)
    fun r ⟨hr, f, hf⟩ => two_le_of_isCircularColoring hr hf hvw

/-! ### Cutting the circle -/

/-- Every point of `ℝ/πℤ` has a representative in `[0, π)`. -/
theorem exists_mem_Ico_coe_eq (a : AddCircle π) : ∃ x ∈ Set.Ico 0 π, (x : AddCircle π) = a := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨toIcoMod pi_pos 0 x, by simpa using toIcoMod_mem_Ico pi_pos 0 x, ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul pi_pos 0 x
  conv_rhs => rw [show QuotientAddGroup.mk x = (x : AddCircle π) from rfl, ← this]
  rw [AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

/-- An `r`-circular colouring in real coordinates: a map `X : V → [0, n)` such that at adjacent
vertices `n / r ≤ |X v - X w| ≤ n - n / r`. The circle is scaled to circumference `n`. -/
theorem IsCircularColoring.exists_real (hr : 0 < r) {f : V → AddCircle π}
    (hf : IsCircularColoring G r f) {c : ℝ} (hc : 0 < c) : ∃ X : V → ℝ,
      (∀ v, 0 ≤ X v ∧ X v < c) ∧
        ∀ v w, G.Adj v w → c / r ≤ |X v - X w| ∧ |X v - X w| ≤ c - c / r := by
  choose x hx hxf using fun v => exists_mem_Ico_coe_eq (f v)
  have hs : 0 < c / π := div_pos hc pi_pos
  have hπ : π * (c / π) = c := by field_simp
  have hπr : π / r * (c / π) = c / r := by field_simp
  refine ⟨fun v => x v * (c / π), fun v => ⟨mul_nonneg (hx v).1 hs.le, ?_⟩, fun v w h => ?_⟩
  · calc x v * (c / π) < π * (c / π) := mul_lt_mul_of_pos_right (hx v).2 hs
      _ = c := hπ
  · have hd := hf v w h
    rw [dist_eq_norm, ← hxf, ← hxf, ← AddCircle.coe_sub] at hd
    have h0 := hd.trans (CircularColoring.norm_coe_le_abs_sub (x v - x w) 0)
    have h1 := hd.trans (CircularColoring.norm_coe_le_abs_sub (x v - x w) 1)
    have h2 := hd.trans (CircularColoring.norm_coe_le_abs_sub (x v - x w) (-1))
    simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
      sub_neg_eq_add] at h0 h1 h2
    have hv := hx v
    have hw := hx w
    rw [Set.mem_Ico] at hv hw
    rw [abs_of_neg (by linarith)] at h1
    rw [abs_of_pos (by linarith)] at h2
    rw [← sub_mul, abs_mul, abs_of_pos hs, ← hπr]
    refine ⟨mul_le_mul_of_nonneg_right h0 hs.le, ?_⟩
    calc |x v - x w| * (c / π) ≤ (π - π / r) * (c / π) :=
          mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hs.le
      _ = c - π / r * (c / π) := by rw [sub_mul, hπ]

/-- Cutting the circle into `⌈r⌉` arcs: a graph with an `r`-circular colouring has a colouring with
`⌈r⌉` colours. -/
theorem IsCircularColoring.colorable_ceil (hr : 0 < r) {f : V → AddCircle π}
    (hf : IsCircularColoring G r f) : G.Colorable ⌈r⌉₊ := by
  obtain ⟨X, hX, hadj⟩ := hf.exists_real hr hr
  have hlt (v : V) : ⌊X v⌋₊ < ⌈r⌉₊ := by
    have h := (Nat.floor_le (hX v).1).trans_lt ((hX v).2.trans_le (Nat.le_ceil r))
    exact_mod_cast h
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨⌊X v⌋₊, hlt v⟩) fun {v w} h he => ?_⟩
  have he' : ⌊X v⌋₊ = ⌊X w⌋₊ := congrArg Fin.val he
  have h1 := (hadj v w h).1
  rw [div_self hr.ne'] at h1
  have a1 := Nat.floor_le (hX v).1
  have a2 := Nat.lt_floor_add_one (X v)
  have a3 := Nat.floor_le (hX w).1
  have a4 := Nat.lt_floor_add_one (X w)
  rw [he'] at a1 a2
  exact absurd h1 (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))

/-! ### The infimum is attained for finite graphs -/

/-- For a finite graph with an edge the infimum in the definition of the circular chromatic number
is attained: `G` has a `χ_c(G)`-circular colouring. -/
theorem exists_isCircularColoring_eq [Finite V] (h : G ≠ ⊥) :
    ∃ f : V → AddCircle π, IsCircularColoring G (circularChromaticNumber G) f := by
  have := Fintype.ofFinite V
  have : Fact (0 < π) := ⟨pi_pos⟩
  obtain ⟨v₀, w₀, hvw⟩ := ne_bot_iff_exists_adj.1 h
  obtain ⟨B, hB, f₀, hf₀⟩ := circularColorings_nonempty G.colorable_of_fintype
  let K : Set (ℝ × (V → AddCircle π)) := (Set.Icc 2 B ×ˢ Set.univ) ∩
    {p | ∀ v w, G.Adj v w → π ≤ dist (p.2 v) (p.2 w) * p.1}
  have hK : IsCompact K := by
    refine (isCompact_Icc.prod isCompact_univ).inter_right ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun w => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const <| (((continuous_apply v).comp continuous_snd).dist
      ((continuous_apply w).comp continuous_snd)).mul continuous_fst
  have hmem {r : ℝ} (hr : 0 < r) (hrB : r ≤ B) {f : V → AddCircle π}
      (hf : IsCircularColoring G r f) : (r, f) ∈ K :=
    ⟨⟨⟨two_le_of_isCircularColoring hr hf hvw, hrB⟩, trivial⟩, fun v w h =>
      (div_le_iff₀ hr).1 (hf v w h)⟩
  obtain ⟨⟨r, f⟩, hrf, hmin⟩ := hK.exists_isMinOn ⟨_, hmem hB le_rfl hf₀⟩
    continuous_fst.continuousOn
  have hr : 0 < r := two_pos.trans_le hrf.1.1.1
  have hf : IsCircularColoring G r f := fun v w h => (div_le_iff₀ hr).2 (hrf.2 v w h)
  have e : circularChromaticNumber G = r := by
    refine le_antisymm (hf.circularChromaticNumber_le hr) (le_csInf ⟨B, hB, f₀, hf₀⟩ ?_)
    rintro s ⟨hs, g, hg⟩
    rcases le_total s B with hsB | hsB
    · exact hmin (hmem hs hsB hg)
    · exact hrf.1.1.2.trans hsB
  rw [e]
  exact ⟨f, hf⟩

/-- **`χ(G) = ⌈χ_c(G)⌉`** for a finite graph with an edge. -/
theorem chromaticNumber_eq_ceil [Finite V] (h : G ≠ ⊥) :
    G.chromaticNumber = (⌈circularChromaticNumber G⌉₊ : ℕ) := by
  have := Fintype.ofFinite V
  have h2 := two_le_circularChromaticNumber h G.colorable_of_fintype
  obtain ⟨f, hf⟩ := exists_isCircularColoring_eq h
  refine le_antisymm (hf.colorable_ceil (two_pos.trans_le h2)).chromaticNumber_le
    (le_iInf₂ fun m (hm : G.Colorable m) => ?_)
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    obtain ⟨v, -, -⟩ := ne_bot_iff_exists_adj.1 h
    rw [h0, colorable_zero_iff] at hm
    exact hm.elim v
  exact_mod_cast Nat.ceil_le.2 (circularChromaticNumber_le_of_colorable hm hm0)

/-- **`χ(G) - 1 < χ_c(G) ≤ χ(G)`** for a finite graph with an edge, where `χ(G) = m`. -/
theorem sub_one_lt_circularChromaticNumber_and_le [Finite V] (h : G ≠ ⊥) {m : ℕ}
    (hm : G.chromaticNumber = m) :
    (m : ℝ) - 1 < circularChromaticNumber G ∧ circularChromaticNumber G ≤ m := by
  rw [chromaticNumber_eq_ceil h] at hm
  have hm' : ⌈circularChromaticNumber G⌉₊ = m := by exact_mod_cast hm
  have h1 := Nat.ceil_lt_add_one (circularChromaticNumber_nonneg G)
  rw [hm'] at h1
  exact ⟨by linarith, hm' ▸ Nat.le_ceil _⟩

/-! ### The finite circular graphs -/

/-- The graph `R_{n,k}` on `n` points: `x` and `y` are adjacent if `x ≠ y` and
`k ≤ |x - y| ≤ n - k`. -/
def circularCompleteGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ k ≤ ((x : ℤ) - y).natAbs ∧ ((x : ℤ) - y).natAbs + k ≤ n
  symm := ⟨fun x y h => ⟨h.1.symm, by omega, by omega⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n k : ℕ) : DecidableRel (circularCompleteGraph n k).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The adjacency relation of `R_{n,k}`, as in the definition. -/
theorem circularCompleteGraph_adj {x y : Fin n} : (circularCompleteGraph n k).Adj x y ↔
    x ≠ y ∧ k ≤ ((x : ℤ) - y).natAbs ∧ ((x : ℤ) - y).natAbs + k ≤ n := Iff.rfl

/-- For `k ≥ 1`, two points of `R_{n,k}` are adjacent if and only if `k ≤ |x - y| ≤ n - k`. -/
theorem circularCompleteGraph_adj_iff (hk : 1 ≤ k) {x y : Fin n} :
    (circularCompleteGraph n k).Adj x y ↔
      (k : ℤ) ≤ |(x : ℤ) - y| ∧ |(x : ℤ) - y| ≤ (n : ℤ) - k := by
  rw [circularCompleteGraph_adj, Int.abs_eq_natAbs]
  constructor
  · omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by omega, by omega⟩
    rintro rfl
    simp only [sub_self, Int.natAbs_zero] at h1
    omega

/-- The graph `R_{n,k}` has edges only for `n ≥ 2k`. -/
theorem two_mul_le_of_circularCompleteGraph_adj {x y : Fin n}
    (h : (circularCompleteGraph n k).Adj x y) : 2 * k ≤ n := by
  rw [circularCompleteGraph_adj] at h
  omega

/-- Equally spaced points: a homomorphism `G → R_{n,k}` gives an `n / k`-circular colouring. -/
theorem isCircularColoring_of_hom (φ : G →g circularCompleteGraph n k) :
    IsCircularColoring G (n / k) (fun v => (((φ v : ℕ) : ℤ) * (π / n) : ℝ)) := by
  intro v w h
  have hn : 0 < n := (φ v).pos
  have h' := circularCompleteGraph_adj.1 (φ.map_rel h)
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have e : (((φ v : ℕ) : ℤ) : ℝ) * (π / n) - (((φ w : ℕ) : ℤ) : ℝ) * (π / n) =
      ((((φ v : ℕ) : ℤ) - ((φ w : ℕ) : ℤ) : ℤ) : ℝ) * (π / n) := by push_cast; ring
  rw [e, div_div_eq_mul_div, mul_comm π]
  refine CircularColoring.le_norm_coe_int_mul hn fun t => ?_
  have h1 := (φ v).isLt
  have h2 := (φ w).isLt
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have : t * (n : ℤ) ≤ -n := by nlinarith
    generalize t * (n : ℤ) = s at this ⊢
    omega
  · omega
  · have : (n : ℤ) ≤ t * n := by nlinarith
    generalize t * (n : ℤ) = s at this ⊢
    omega

/-- Rounding down: an `r`-circular colouring gives a homomorphism `G → R_{n,k}` if
`1 ≤ k ≤ n / r`. -/
theorem IsCircularColoring.nonempty_hom (hr : 0 < r) {f : V → AddCircle π}
    (hf : IsCircularColoring G r f) (hn : 0 < n) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ n / r) :
    Nonempty (G →g circularCompleteGraph n k) := by
  obtain ⟨X, hX, hadj⟩ := hf.exists_real hr (Nat.cast_pos.2 hn)
  have hlt (v : V) : ⌊X v⌋₊ < n := (Nat.floor_lt (hX v).1).2 (hX v).2
  -- the case that `X v` is at least `X w`
  have key {v w : V} (h : G.Adj v w) (hle : X w ≤ X v) :
      ⌊X w⌋₊ + k ≤ ⌊X v⌋₊ ∧ ⌊X v⌋₊ + k ≤ ⌊X w⌋₊ + n := by
    obtain ⟨h1, h2⟩ := hadj v w h
    rw [abs_of_nonneg (sub_nonneg.2 hle)] at h1 h2
    constructor
    · rw [← Nat.floor_add_natCast (hX w).1]
      exact Nat.floor_mono (by linarith)
    · rw [← Nat.floor_add_natCast (hX w).1, ← Nat.floor_add_natCast (hX v).1]
      exact Nat.floor_mono (by linarith)
  refine ⟨⟨fun v => ⟨⌊X v⌋₊, hlt v⟩, fun {v w} h => circularCompleteGraph_adj.2 ⟨?_, ?_⟩⟩⟩
  · rw [Ne, Fin.mk.injEq]
    rcases le_total (X w) (X v) with hle | hle
    · have := key h hle
      omega
    · have := key h.symm hle
      omega
  · rcases le_total (X w) (X v) with hle | hle
    · have := key h hle
      simp only
      omega
    · have := key h.symm hle
      simp only
      omega

/-- `χ_c(G) ≤ n / k` for a homomorphism `G → R_{n,k}`. -/
theorem circularChromaticNumber_le_of_hom_circularCompleteGraph (hk : 1 ≤ k)
    (φ : G →g circularCompleteGraph n k) : circularChromaticNumber G ≤ n / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rcases n.eq_zero_or_pos with rfl | hn
  · -- `G` has no vertices
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [Nat.cast_zero, zero_div, zero_add]
    exact IsCircularColoring.circularChromaticNumber_le hε (f := fun _ => 0)
      fun v => (φ v).elim0
  · exact (isCircularColoring_of_hom φ).circularChromaticNumber_le
      (div_pos (by exact_mod_cast hn) hk')

/-- If `G` has an `r`-circular colouring, there are homomorphisms `G → R_{n,k}` with `n / k`
arbitrarily close to `r` or smaller. -/
theorem IsCircularColoring.exists_hom_circularCompleteGraph (hr : 0 < r) {f : V → AddCircle π}
    (hf : IsCircularColoring G r f) {ε : ℝ} (hε : 0 < ε) : ∃ n k : ℕ, 1 ≤ k ∧
      Nonempty (G →g circularCompleteGraph n k) ∧ (n / k : ℝ) ≤ r + ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max r (r * (r + ε) / ε))
  have hn1 : r < n := (le_max_left _ _).trans_lt hn
  have hn2 : r * (r + ε) < n * ε := (div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn)
  have hn0 : (0 : ℝ) < n := hr.trans hn1
  have hk1 : 1 ≤ ⌊(n : ℝ) / r⌋₊ := Nat.le_floor (by
    rw [Nat.cast_one, le_div_iff₀ hr, one_mul]; exact hn1.le)
  have hk0 : (0 : ℝ) < ⌊(n : ℝ) / r⌋₊ := by exact_mod_cast hk1
  refine ⟨n, ⌊(n : ℝ) / r⌋₊, hk1, hf.nonempty_hom hr (by exact_mod_cast hn0) hk1
    (Nat.floor_le (by positivity)), ?_⟩
  rw [div_le_iff₀ hk0]
  have h1 : (n : ℝ) < (⌊(n : ℝ) / r⌋₊ + 1) * r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one _)
  generalize (⌊(n : ℝ) / r⌋₊ : ℝ) = x at h1 hk0 ⊢
  refine le_of_mul_le_mul_right ?_ hr
  nlinarith [mul_lt_mul_of_pos_left h1 (add_pos hr hε)]

/-- **The circular chromatic number by finite graphs**: `χ_c(G)` is the infimum of `n / k` over the
homomorphisms `G → R_{n,k}` with `k ≥ 1`, for every graph `G`. -/
theorem circularChromaticNumber_eq_sInf_circularCompleteGraph (G : SimpleGraph V) :
    circularChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧
      Nonempty (G →g circularCompleteGraph n k) ∧ x = n / k} := by
  set S := {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ Nonempty (G →g circularCompleteGraph n k) ∧ x = n / k}
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨n, k, -, -, rfl⟩; positivity⟩
  rcases Set.eq_empty_or_nonempty {r : ℝ | 0 < r ∧ ∃ f : V → AddCircle π, IsCircularColoring G r f}
    with h0 | h0
  · have hS : S = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨n, k, hk, ⟨φ⟩, rfl⟩
      obtain ⟨r, hr⟩ := circularColorings_nonempty (n := n) (G := G) ⟨⟨φ, fun h => (φ.map_rel h).1⟩⟩
      exact Set.eq_empty_iff_forall_notMem.1 h0 r hr
    rw [hS, circularChromaticNumber, h0]
  refine le_antisymm (le_csInf ?_ ?_) (le_csInf h0 ?_)
  · obtain ⟨r, hr, f, hf⟩ := h0
    obtain ⟨n, k, hk, hφ, -⟩ := hf.exists_hom_circularCompleteGraph hr one_pos
    exact ⟨_, n, k, hk, hφ, rfl⟩
  · rintro _ ⟨n, k, hk, ⟨φ⟩, rfl⟩
    exact circularChromaticNumber_le_of_hom_circularCompleteGraph hk φ
  · rintro r ⟨hr, f, hf⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, k, hk, hφ, hle⟩ := hf.exists_hom_circularCompleteGraph hr hε
    exact (csInf_le hbdd ⟨n, k, hk, hφ, rfl⟩).trans hle

/-- For a graph with an edge, the infimum may be taken over the pairs with `n ≥ 2k`. -/
theorem circularChromaticNumber_eq_sInf_two_mul_le (h : G ≠ ⊥) :
    circularChromaticNumber G = sInf {x : ℝ | ∃ n k : ℕ, 1 ≤ k ∧ 2 * k ≤ n ∧
      Nonempty (G →g circularCompleteGraph n k) ∧ x = n / k} := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 h
  rw [circularChromaticNumber_eq_sInf_circularCompleteGraph]
  congr 1
  ext x
  exact ⟨fun ⟨n, k, hk, hφ, hx⟩ =>
      ⟨n, k, hk, two_mul_le_of_circularCompleteGraph_adj (hφ.some.map_rel hvw), hφ, hx⟩,
    fun ⟨n, k, hk, _, hφ, hx⟩ => ⟨n, k, hk, hφ, hx⟩⟩

/-! ### Comparison with the fractional chromatic number -/

/-- For `n ≥ k ≥ 1` there is a homomorphism `R_{n,k} → KG(n, k)`: the point `x` goes to the cyclic
interval `{x, x + 1, …, x + k - 1}` modulo `n`. -/
def circularToKneser (hk : 1 ≤ k) (hn : k ≤ n) :
    circularCompleteGraph n k →g kneserGraph (Fin n) k where
  toFun x := ⟨Finset.univ.image fun i : Fin k => ⟨(x + i) % n, Nat.mod_lt _ x.pos⟩, by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    have h : (x + i : ℕ) % n = (x + j) % n := congrArg Fin.val hij
    exact Fin.ext ((Nat.ModEq.add_left_cancel' _ h).eq_of_lt_of_lt (i.2.trans_le hn)
      (j.2.trans_le hn))⟩
  map_rel' {x y} h := by
    rw [circularCompleteGraph_adj] at h
    refine (kneserGraph_adj_iff_disjoint hk _ _).2 (Finset.disjoint_left.2 fun z hx hy => ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, -, hij⟩ := Finset.mem_image.1 hy
    have h1 : (y + j : ℕ) % n = (x + i) % n := congrArg Fin.val hij
    have hx := x.2
    have hy := y.2
    have hi := i.2
    have hj := j.2
    have hmod (a : ℕ) (ha : a < 2 * n) : a % n = if a < n then a else a - n := by
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod _ (by omega), hmod _ (by omega)] at h1
    split_ifs at h1 <;> omega

/-- **`χ_f(G) ≤ χ_c(G)`** for a graph with an edge and finite chromatic number. -/
theorem fractionalChromaticNumber_le_circularChromaticNumber (h : G ≠ ⊥) {m : ℕ}
    (hc : G.Colorable m) : fractionalChromaticNumber G ≤ circularChromaticNumber G := by
  rw [circularChromaticNumber_eq_sInf_two_mul_le h]
  refine le_csInf ?_ ?_
  · obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 h
    obtain ⟨r, hr, f, hf⟩ := circularColorings_nonempty hc
    obtain ⟨n, k, hk, ⟨φ⟩, -⟩ := hf.exists_hom_circularCompleteGraph hr one_pos
    exact ⟨_, n, k, hk, two_mul_le_of_circularCompleteGraph_adj (φ.map_rel hvw), ⟨φ⟩, rfl⟩
  · rintro _ ⟨n, k, hk, hn, ⟨φ⟩, rfl⟩
    exact fractionalChromaticNumber_le hk ((circularToKneser hk (by omega)).comp φ)

/-- For `n ≥ 2k ≥ 2`, an independent set of `R_{n,k}` has at most `k` elements. -/
theorem indepNum_circularCompleteGraph_le (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    (circularCompleteGraph n k).indepNum ≤ k := by
  obtain ⟨s, hs⟩ := (circularCompleteGraph n k).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the distances from the smallest element are less than `k` or greater than `n - k`
  have hmin (x) (hx : x ∈ s) : (s.min' hne : ℕ) ≤ x := s.min'_le x hx
  have ha := s.min'_mem hne
  set a := s.min' hne
  have hI {x y : Fin n} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
      ¬ (k ≤ ((x : ℤ) - y).natAbs ∧ ((x : ℤ) - y).natAbs + k ≤ n) :=
    fun h => hs.isIndepSet hx hy hxy ⟨hxy, h⟩
  have key (x) (hx : x ∈ s) : (x : ℕ) - a < k ∨ n < x - a + k := by
    rcases eq_or_ne x a with rfl | hxa
    · left; omega
    · have h1 := hI hx ha hxa
      have h2 := hmin x hx
      omega
  calc s.card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn
          (fun x => if (x : ℕ) - a < k then (x : ℕ) - a else x - a + k - n) ?_ ?_
        · intro x hx
          have h1 := key x hx
          have h2 := x.2
          simp only [Finset.coe_range, Set.mem_Iio]
          split_ifs <;> omega
        · intro x hx y hy hxy
          have h1 := key x hx
          have h2 := key y hy
          have h3 := hmin x hx
          have h4 := hmin y hy
          by_contra hne
          have h5 := hI hx hy hne
          have h6 : (x : ℕ) ≠ y := fun h => hne (Fin.ext h)
          simp only at hxy
          split_ifs at hxy <;> omega
    _ = k := Finset.card_range k

/-- The graph `R_{n,k}` has an edge for `n ≥ 2k ≥ 2`. -/
theorem circularCompleteGraph_ne_bot (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    circularCompleteGraph n k ≠ ⊥ := by
  refine ne_bot_iff_exists_adj.2 ⟨⟨0, by omega⟩, ⟨k, by omega⟩, ?_⟩
  rw [circularCompleteGraph_adj, Ne, Fin.mk.injEq]
  simp only
  omega

/-- `χ_f(R_{n,k}) = n / k` for `n ≥ 2k ≥ 2`. -/
theorem fractionalChromaticNumber_circularCompleteGraph (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    fractionalChromaticNumber (circularCompleteGraph n k) = n / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine le_antisymm (fractionalChromaticNumber_le hk (circularToKneser hk (by omega))) ?_
  rw [div_le_iff₀ hk', mul_comm]
  have h := card_le_indepNum_mul_fractionalChromaticNumber (circularCompleteGraph n k)
  rw [Fintype.card_fin] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast indepNum_circularCompleteGraph_le hk hn)
    (fractionalChromaticNumber_nonneg _))

/-- **`χ_c(R_{n,k}) = n / k`** for `n ≥ 2k ≥ 2`. -/
theorem circularChromaticNumber_circularCompleteGraph (hk : 1 ≤ k) (hn : 2 * k ≤ n) :
    circularChromaticNumber (circularCompleteGraph n k) = n / k :=
  le_antisymm (circularChromaticNumber_le_of_hom_circularCompleteGraph hk Hom.id) <|
    (fractionalChromaticNumber_circularCompleteGraph hk hn).symm.le.trans <|
      fractionalChromaticNumber_le_circularChromaticNumber (circularCompleteGraph_ne_bot hk hn)
        (colorable_of_fintype _)

/-- A homomorphism `R_{n,k} → R_{n',k'}` exists only if `n / k ≤ n' / k'`. -/
theorem div_le_div_of_hom_circularCompleteGraph {n' k' : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hk' : 1 ≤ k') (φ : circularCompleteGraph n k →g circularCompleteGraph n' k') :
    (n / k : ℝ) ≤ n' / k' :=
  circularChromaticNumber_circularCompleteGraph hk hn ▸
    circularChromaticNumber_le_of_hom_circularCompleteGraph hk' φ

/-! ### Examples of finite circular graphs -/

/-- `R_{2k,k}` is a perfect matching: `x` is adjacent only to `x ± k`. -/
theorem isPerfectMatching_circularCompleteGraph (hk : 1 ≤ k) :
    (⊤ : (circularCompleteGraph (2 * k) k).Subgraph).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have hx := x.2
  simp only [Subgraph.top_adj, circularCompleteGraph_adj, Ne, Fin.ext_iff]
  rcases lt_or_ge (x : ℕ) k with h | h
  · refine ⟨⟨x + k, by omega⟩, by simp only; omega, fun y hy => Fin.ext ?_⟩
    have := y.2
    simp only at hy ⊢
    omega
  · refine ⟨⟨x - k, by omega⟩, by simp only; omega, fun y hy => Fin.ext ?_⟩
    have := y.2
    simp only at hy ⊢
    omega

/-- Adjacency in the cycle on `n ≥ 2` points: the difference is `±1` or `±(n - 1)`. -/
theorem cycleGraph_adj_iff_natAbs (hn : 2 ≤ n) {x y : Fin n} : (cycleGraph n).Adj x y ↔
    ((x : ℤ) - y).natAbs = 1 ∨ ((x : ℤ) - y).natAbs = n - 1 := by
  have hx := x.2
  have hy := y.2
  have key (a b : Fin n) : (a - b).val = if (b : ℕ) ≤ a then (a : ℕ) - b else n + a - b := by
    split_ifs with h
    · exact Fin.sub_val_of_le h
    · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
      omega
  rw [cycleGraph_adj', key, key]
  split_ifs <;> omega

/-- `R_{2k+1,k}` is a cycle with `2k + 1` vertices, for `k ≥ 1`: the map `x ↦ 2x` modulo `2k + 1` is
an isomorphism. -/
def circularCompleteGraphIsoCycle (hk : 1 ≤ k) :
    circularCompleteGraph (2 * k + 1) k ≃g cycleGraph (2 * k + 1) where
  toEquiv := Equiv.ofBijective (fun x : Fin (2 * k + 1) =>
      (⟨if (x : ℕ) ≤ k then 2 * x else 2 * x - (2 * k + 1), by split_ifs <;> omega⟩ :
        Fin (2 * k + 1))) <| Finite.injective_iff_bijective.1 fun x y h => by
    have hx := x.2
    have hy := y.2
    rw [Fin.mk.injEq] at h
    refine Fin.ext ?_
    split_ifs at h <;> omega
  map_rel_iff' {x y} := by
    have hx := x.2
    have hy := y.2
    rw [cycleGraph_adj_iff_natAbs (by omega), circularCompleteGraph_adj, Ne, Fin.ext_iff]
    simp only [Equiv.ofBijective_apply]
    split_ifs <;> omega

/-- `R_{n,1}` is the complete graph. -/
theorem circularCompleteGraph_one (n : ℕ) : circularCompleteGraph n 1 = ⊤ := by
  ext x y
  have hx := x.2
  have hy := y.2
  rw [circularCompleteGraph_adj, top_adj, Ne, Fin.ext_iff]
  omega

/-- `R_{n,2}` is the complement of the cycle with `n` vertices. -/
theorem circularCompleteGraph_two (n : ℕ) : circularCompleteGraph n 2 = (cycleGraph n)ᶜ := by
  ext x y
  have hx := x.2
  have hy := y.2
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : x = y := Fin.ext (by omega)
    simp [this]
  rw [circularCompleteGraph_adj, compl_adj, cycleGraph_adj_iff_natAbs hn, Ne, Fin.ext_iff]
  omega

end TopComb
