module

public import TopComb.Homotopy.Cube
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# The game of Hex and Brouwer's fixed point theorem

D. Gale introduced a game of Hex for `d` players on a board of dimension `d`. The board is the set
of the points `z` with coordinates in `{0, …, k}`. Two points are adjacent if they differ by at most
one in every coordinate, and if one of them is at least as large as the other in every coordinate.
The players take turns to mark points of the board. The player with the number `i` wants to connect
the side `z_i = 0` with the side `z_i = k` by a path of points with the own mark. For `d = 2` this
is the game of Hex in the plane. The game has no draw if and only if on every completely marked
board some player has such a path.

Gale proved that this statement for a dimension `d` and Brouwer's fixed point theorem in the
dimension `d` imply each other. Here both implications are proved for every `d`, and none of them
uses that one of the two theorems holds.

* From Hex to Brouwer: let `f` be a map of the cube that moves every point by at least `ε`. Take a
  fine board in the cube, and mark a point `z` with a coordinate `i` that `f` changes by at least
  `ε`. The sign of the change is constant on the paths of the player `i`, but on the two sides of
  the cube the signs are different.
* From Brouwer to Hex: let no player have a path. The points `z` of the board have continuous weight
  functions such that at every point of the cube the points with positive weights are pairwise
  adjacent, and there is at least one. Move the points of the cube in the direction of the
  coordinate `i` for the weights of the points that the player `i` can reach from the side
  `z_i = 0`, and in the opposite direction for the weights of the other points of this player. A
  fixed point is impossible.

## Main statements

* `HexBoard`, `HexAdj`, `HexWins`: the board, adjacency, and the paths of the players.
* `exists_fixedPoint_of_hex`: **Hex implies Brouwer** for the cube.
* `exists_hexWins_of_fixedPoint`: **Brouwer implies Hex**.
* `hex_iff_brouwer`: the equivalence with Brouwer's theorem for the ball.

## References

* D. Gale, *The game of Hex and the Brouwer fixed-point theorem*, Amer. Math. Monthly 86 (1979),
  818–827.
* A. Björner, *Topological methods*, in: Handbook of Combinatorics (R. L. Graham, M. Grötschel,
  L. Lovász, eds.), Elsevier, 1995, pp. 1819–1872, Section 13.
-/

@[expose] public section

open Set Function Metric unitInterval

namespace TopComb.BorsukUlamForms

/-! ### The board -/

/-- The points of the board of the game of Hex of dimension `d` with the side length `k`. -/
abbrev HexBoard (d k : ℕ) : Type := Fin d → Fin (k + 1)

variable {d k : ℕ}

/-- Two points of the board are adjacent if one of them arises from the other by adding `0` or `1`
to every coordinate. -/
def HexAdj (z w : HexBoard d k) : Prop :=
  (∀ i, (z i : ℕ) ≤ w i ∧ (w i : ℕ) ≤ z i + 1) ∨ ∀ i, (w i : ℕ) ≤ z i ∧ (z i : ℕ) ≤ w i + 1

/-- Two points are adjacent and have the mark of the player `i`. -/
def HexStep (L : HexBoard d k → Fin d) (i : Fin d) (z w : HexBoard d k) : Prop :=
  HexAdj z w ∧ L z = i ∧ L w = i

/-- **A winning path**: in the marking `L` of the board the player with the number `i` has a path of
adjacent points with the own mark from the side `z_i = 0` to the side `z_i = k`. -/
def HexWins (L : HexBoard d k → Fin d) (i : Fin d) : Prop :=
  ∃ x y, x i = 0 ∧ y i = Fin.last k ∧ L x = i ∧ Relation.ReflTransGen (HexStep L i) x y

/-! ### From Hex to Brouwer -/

/-- A map of the cube has points that it moves by less than `ε`, if the game of Hex has no draw. -/
theorem exists_dist_lt_of_hex
    (hex : ∀ (k : ℕ) (L : HexBoard d k → Fin d), ∃ i, HexWins L i)
    {f : (Fin d → I) → Fin d → I} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, dist (f x) x < ε := by
  by_contra! h
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ hε)
  let p : HexBoard d (k + 1) → Fin d → I := fun z i =>
    ⟨(z i : ℕ) / ((k + 1 : ℕ) : ℝ), by positivity, by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.lt_succ_iff.1 (z i).2⟩
  have hL : ∀ z, ∃ i, ε ≤ |(f (p z) i : ℝ) - p z i| := by
    intro z
    by_contra! h'
    exact not_lt.2 (h (p z)) ((dist_pi_lt_iff hε).2 h')
  choose L hL using hL
  obtain ⟨i, x, y, hx, hy, hLx, hxy⟩ := hex (k + 1) L
  have hadj {z w : HexBoard d (k + 1)} (hzw : HexAdj z w) (j : Fin d) :
      |(p z j : ℝ) - p w j| ≤ 1 / ((k : ℝ) + 1) := by
    have h0 : (0 : ℝ) < k + 1 := by positivity
    change |((z j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - ((w j : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)| ≤ _
    push_cast
    rw [← sub_div, abs_div, abs_of_pos h0]
    refine div_le_div_of_nonneg_right ?_ h0.le
    rw [abs_le]
    rcases hzw with h | h <;> obtain ⟨h1, h2⟩ := h j <;>
      constructor <;> rify at h1 h2 <;> linarith
  have key : ∀ z, Relation.ReflTransGen (HexStep L i) x z →
      L z = i ∧ ε ≤ (f (p z) i : ℝ) - p z i := by
    intro z hz
    induction hz with
    | refl =>
      refine ⟨hLx, ?_⟩
      have h1 := hL x
      have h2 : (p x (L x) : ℝ) = 0 := by simp [p, hLx, hx]
      rw [h2, sub_zero, abs_of_nonneg (f (p x) (L x)).2.1] at h1
      rw [← hLx, h2, sub_zero]
      exact h1
    | tail _ hzw ih =>
      obtain ⟨hzw, -, hw⟩ := hzw
      rename_i z w _
      refine ⟨hw, ?_⟩
      have h1 := hL w
      rw [hw] at h1
      have h2 := lt_of_le_of_lt (hadj hzw i) hk
      have h3 : dist (p z) (p w) < δ := (dist_pi_lt_iff hδ).2 fun j =>
        (lt_of_le_of_lt (hadj hzw j) hk).trans_le (min_le_left _ _)
      have h4 : |(f (p z) i : ℝ) - f (p w) i| < ε := (dist_pi_lt_iff hε).1 (hfδ h3) i
      have h5 := abs_lt.1 (h2.trans_le (min_le_right _ _))
      have h6 := abs_lt.1 h4
      rcases le_abs.1 h1 with h7 | h7
      · exact h7
      · linarith [ih.2]
  have h1 := (key y hxy).2
  have h2 : (p y i : ℝ) = 1 := by
    simp only [p, hy, Fin.val_last]
    exact div_self (by positivity)
  linarith [(f (p y) i).2.2]

/-- **Hex implies Brouwer's theorem** (D. Gale): if the game of Hex of dimension `d` has no draw on
all boards, then every map of the cube of dimension `d` to itself has a fixed point. -/
theorem exists_fixedPoint_of_hex
    (hex : ∀ (k : ℕ) (L : HexBoard d k → Fin d), ∃ i, HexWins L i)
    {f : (Fin d → I) → Fin d → I} (hf : Continuous f) : ∃ x, f x = x := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hf.dist continuous_id).continuousOn
  refine ⟨x, dist_le_zero.1 (not_lt.1 fun h => ?_)⟩
  obtain ⟨y, hy⟩ := exists_dist_lt_of_hex hex hf h
  exact not_lt.2 (hx (mem_univ y)) hy

/-! ### Weights of the points of the board -/

/-- The weight of the point `z` of the board at a point `y`. -/
noncomputable def hexWeight (z : HexBoard d k) (y : Fin d → ℝ) : ℝ :=
  (∏ i, max 0 (1 - |y i - (z i : ℕ)|)) *
    ∏ i, ∏ j, max 0 (1 - ((y i - (z i : ℕ)) + ((z j : ℕ) - y j)))

theorem continuous_hexWeight (z : HexBoard d k) : Continuous (hexWeight z) := by
  refine (continuous_finsetProd _ fun i _ => ?_).mul
    (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_)
  · exact continuous_const.max (continuous_const.sub
      ((continuous_apply i).sub continuous_const).abs)
  · exact continuous_const.max (continuous_const.sub
      (((continuous_apply i).sub continuous_const).add (continuous_const.sub (continuous_apply j))))

theorem hexWeight_nonneg (z : HexBoard d k) (y : Fin d → ℝ) : 0 ≤ hexWeight z y :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => le_max_left _ _)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => le_max_left _ _)

theorem hexWeight_ne_zero_iff {z : HexBoard d k} {y : Fin d → ℝ} :
    hexWeight z y ≠ 0 ↔ (∀ i, |y i - (z i : ℕ)| < 1) ∧
      ∀ i j, (y i - (z i : ℕ)) + ((z j : ℕ) - y j) < 1 := by
  have h (a : ℝ) : max 0 (1 - a) ≠ 0 ↔ a < 1 := by
    rw [← sub_pos (a := (1 : ℝ))]
    exact ⟨fun h => not_le.1 fun h' => h (max_eq_left h'), fun h => (lt_max_of_lt_right h).ne'⟩
  simp only [hexWeight, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, h]

/-- Points with positive weights at the same point are adjacent. -/
theorem hexAdj_of_hexWeight_ne_zero {z w : HexBoard d k} {y : Fin d → ℝ} (hz : hexWeight z y ≠ 0)
    (hw : hexWeight w y ≠ 0) : HexAdj z w := by
  rw [hexWeight_ne_zero_iff] at hz hw
  have h1 (i) : (w i : ℕ) ≤ z i + 1 ∧ (z i : ℕ) ≤ w i + 1 := by
    have a := abs_lt.1 (hz.1 i)
    have b := abs_lt.1 (hw.1 i)
    constructor <;> refine Nat.lt_succ_iff.1 ?_ <;> rify <;> linarith
  by_cases h : ∀ i, (z i : ℕ) ≤ w i
  · exact .inl fun i => ⟨h i, (h1 i).1⟩
  · obtain ⟨j, hj⟩ := not_forall.1 h
    refine .inr fun i => ⟨not_lt.1 fun hi => ?_, (h1 i).2⟩
    have a := hz.2 i j
    have b := hw.2 j i
    replace hj : (w j : ℕ) + 1 ≤ z j := not_le.1 hj
    replace hi : (z i : ℕ) + 1 ≤ w i := hi
    rify at hi hj
    linarith

/-- Every point of the cube has a point of the board with a positive weight. -/
theorem exists_hexWeight_ne_zero {y : Fin d → ℝ} (h0 : ∀ i, 0 ≤ y i) (h1 : ∀ i, y i ≤ k) :
    ∃ z : HexBoard d k, hexWeight z y ≠ 0 := by
  refine ⟨fun i => ⟨⌊y i⌋₊, Nat.lt_succ_iff.2 (Nat.floor_le_of_le (h1 i))⟩,
    hexWeight_ne_zero_iff.2 ⟨fun i => ?_, fun i j => ?_⟩⟩
  · have a := Nat.floor_le (h0 i)
    have b := Nat.lt_floor_add_one (y i)
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  · have a := Nat.lt_floor_add_one (y i)
    have b := Nat.floor_le (h0 j)
    change y i - ⌊y i⌋₊ + (⌊y j⌋₊ - y j) < 1
    linarith

/-! ### From Brouwer to Hex -/

/-- **Brouwer's theorem implies Hex** (D. Gale): if every map of the cube of dimension `d` to itself
has a fixed point, then the game of Hex of dimension `d` has no draw. -/
theorem exists_hexWins_of_fixedPoint
    (brouwer : ∀ f : (Fin d → I) → Fin d → I, Continuous f → ∃ x, f x = x)
    (L : HexBoard d k → Fin d) : ∃ i, HexWins L i := by
  classical
  by_contra! hno
  let R : HexBoard d k → Prop := fun z =>
    ∃ x, x (L z) = 0 ∧ L x = L z ∧ Relation.ReflTransGen (HexStep L (L z)) x z
  have hR0 (z) (hz : ¬R z) : z (L z) ≠ 0 := fun h => hz ⟨z, h, rfl, .refl⟩
  have hR1 (z) (hz : R z) : z (L z) ≠ Fin.last k := fun h =>
    let ⟨x, h1, h2, h3⟩ := hz
    hno (L z) ⟨x, z, h1, h, h2, h3⟩
  have hadj {z w} (hzw : HexAdj z w) (h : L z = L w) (hz : R z) : R w := by
    obtain ⟨x, h1, h2, h3⟩ := hz
    refine ⟨x, h ▸ h1, h2.trans h, ?_⟩
    rw [h] at h3
    exact h3.tail ⟨hzw, h, rfl⟩
  let s : HexBoard d k → ℝ := fun z => if R z then 1 else -1
  let g : (Fin d → ℝ) → Fin d → ℝ := fun y i =>
    ∑ z with L z = i, hexWeight z y * s z
  have hg : Continuous g := continuous_pi fun i => continuous_finsetSum _ fun z _ =>
    (continuous_hexWeight z).mul continuous_const
  let m : (Fin d → I) → Fin d → ℝ := fun x i => k * (x i : ℝ)
  have hm : Continuous m := continuous_pi fun i =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))
  obtain ⟨x, hx⟩ := brouwer (fun x i => projIcc 0 1 zero_le_one (x i + g (m x) i))
    (continuous_pi fun i => continuous_projIcc.comp
      ((continuous_subtype_val.comp (continuous_apply i)).add
        ((continuous_apply i).comp (hg.comp hm))))
  obtain ⟨z, hz⟩ := exists_hexWeight_ne_zero (k := k) (y := m x)
    (fun i => mul_nonneg (Nat.cast_nonneg _) (x i).2.1)
    (fun i => mul_le_of_le_one_right (Nat.cast_nonneg _) (x i).2.2)
  have hzp : 0 < hexWeight z (m x) := (hexWeight_nonneg _ _).lt_of_ne' hz
  have hxz : max 0 (min 1 ((x (L z) : ℝ) + g (m x) (L z))) = x (L z) :=
    congrArg Subtype.val (congrFun hx (L z))
  have h01 := (x (L z)).2
  have hz1 := abs_lt.1 ((hexWeight_ne_zero_iff.1 hz).1 (L z))
  change -1 < (k : ℝ) * x (L z) - _ ∧ (k : ℝ) * x (L z) - _ < 1 at hz1
  have hterm (w) (hw : w ∈ Finset.univ.filter (L · = L z)) :
      hexWeight w (m x) * s w = hexWeight w (m x) * s z := by
    by_cases h : hexWeight w (m x) = 0
    · rw [h, zero_mul, zero_mul]
    · have hLw : L w = L z := (Finset.mem_filter.1 hw).2
      have : R w ↔ R z := ⟨hadj (hexAdj_of_hexWeight_ne_zero h hz) hLw,
        hadj (hexAdj_of_hexWeight_ne_zero hz h) hLw.symm⟩
      simp only [s, this]
  have hgz : g (m x) (L z) = (∑ w with L w = L z, hexWeight w (m x)) * s z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hterm
  have hpos : 0 < ∑ w with L w = L z, hexWeight w (m x) :=
    Finset.sum_pos' (fun w _ => hexWeight_nonneg _ _) ⟨z, by simp, hzp⟩
  by_cases h : R z
  · simp only [s, h, ite_true, mul_one] at hgz
    have h2 : (x (L z) : ℝ) = 1 := by
      by_contra h3
      have h4 := lt_of_le_of_ne h01.2 h3
      have : (x (L z) : ℝ) < max 0 (min 1 ((x (L z) : ℝ) + g (m x) (L z))) :=
        lt_max_of_lt_right (lt_min h4 (by linarith))
      exact this.ne' hxz
    refine hR1 z h (Fin.ext (le_antisymm (Nat.lt_succ_iff.1 (z (L z)).2) ?_))
    rw [h2] at hz1
    refine Nat.lt_succ_iff.1 ?_
    rw [Fin.val_last]
    rify
    linarith [hz1.2]
  · simp only [s, h, ite_false, mul_neg, mul_one] at hgz
    have h2 : (x (L z) : ℝ) = 0 := by
      by_contra h3
      have h4 := lt_of_le_of_ne h01.1 (Ne.symm h3)
      have : max 0 (min 1 ((x (L z) : ℝ) + g (m x) (L z))) < (x (L z) : ℝ) :=
        max_lt h4 (min_lt_of_right_lt (by linarith))
      exact this.ne hxz
    refine hR0 z h (Fin.ext (Nat.lt_one_iff.1 ?_))
    rw [h2] at hz1
    rify
    linarith [hz1.1]

/-! ### The ball -/

/-- The cube is homeomorphic to the ball. -/
theorem nonempty_cube_homeomorph_closedBall (d : ℕ) :
    Nonempty ((Fin d → I) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  let L := (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let P : Set (EuclideanSpace ℝ (Fin d)) := L ⁻¹' univ.pi fun _ => Icc 0 1
  have hc : Convex ℝ P := (convex_pi fun _ _ => convex_Icc 0 1).linear_preimage
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap
  have hK : IsCompact P := L.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc)
  have hi : (interior P).Nonempty := by
    rw [← L.preimage_interior, interior_pi_set finite_univ]
    refine ⟨L.symm fun _ => 1 / 2, fun i _ => ?_⟩
    rw [L.apply_symm_apply, interior_Icc]
    norm_num
  obtain ⟨h, -⟩ := exists_homeomorph_closedBall_of_convex hc hK hi
  let e : (Fin d → I) ≃ₜ P :=
    { toFun := fun x => ⟨L.symm fun i => x i, fun i _ => by
        rw [L.apply_symm_apply]
        exact (x i).2⟩
      invFun := fun x i => ⟨L x i, x.2 i trivial⟩
      left_inv := fun x => funext fun i => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk (L.symm.continuous.comp
        (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))) _
      continuous_invFun := continuous_pi fun i => Continuous.subtype_mk
        ((continuous_apply i).comp (L.continuous.comp continuous_subtype_val)) _ }
  exact ⟨e.trans h⟩

/-- **Hex and Brouwer's theorem** (D. Gale; Björner, *Topological methods*, Section 13): for every
`d`, every map of the ball of dimension `d` to itself has a fixed point if and only if on every
completely marked board of the game of Hex of dimension `d` some player has a winning path. -/
theorem hex_iff_brouwer (d : ℕ) :
    (∀ f : closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 →
        closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, Continuous f → ∃ x, f x = x) ↔
      ∀ (k : ℕ) (L : HexBoard d k → Fin d), ∃ i, HexWins L i := by
  obtain ⟨e⟩ := nonempty_cube_homeomorph_closedBall d
  constructor
  · intro h k L
    refine exists_hexWins_of_fixedPoint (fun f hf => ?_) L
    obtain ⟨x, hx⟩ := h (e ∘ f ∘ e.symm) (e.continuous.comp (hf.comp e.symm.continuous))
    exact ⟨e.symm x, e.injective (by simpa using hx)⟩
  · intro h f hf
    obtain ⟨x, hx⟩ := exists_fixedPoint_of_hex h (f := e.symm ∘ f ∘ e)
      (e.symm.continuous.comp (hf.comp e.continuous))
    exact ⟨e x, e.symm.injective (by simpa using hx)⟩

end TopComb.BorsukUlamForms
