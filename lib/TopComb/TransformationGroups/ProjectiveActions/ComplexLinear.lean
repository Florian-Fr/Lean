module

public import Mathlib.Analysis.Real.Pi.Irrational
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Basic
public import TopComb.BorelCech.CircleProjectiveCharts
public import TopComb.TransformationGroups.ProjectiveActions.CoordinateSubspaces

/-!
# Linear actions on real and complex projective spaces

* `TopComb.realSignMap`: the involution `(x₀ : ⋯ : x_h) ↦ (s₀ x₀ : ⋯ : s_h x_h)`, `s_i = ±1`, of
  `ℝPʰ`; `TopComb.nonempty_fixed_realSignMap`: its fixed point set is the disjoint union of a
  projective space for each of the signs that occur;
* `TopComb.linearComplexAction`: the action
  `z (z₀ : ⋯ : z_h) = (z^{a₀} z₀ : ⋯ : z^{a_h} z_h)` of the circle on `ℂPʰ`;
* `TopComb.nonempty_fixedPoints_linearComplexAction`: the fixed point set of the group of the
  `m`-th roots of unity is the disjoint union of the projective spaces `ℂP^{n_c - 1}`, where `c`
  runs through the values of `a_i mod m` and `n_c` is the number of the `i` with this value;
* `TopComb.nonempty_fixedPoints_circle_linearComplexAction`: the same for the circle and the values
  of `a_i`;
* `TopComb.conjugationMap`, `TopComb.nonempty_fixed_conjugationMap`: the complex conjugation of
  `ℂPʰ` and its fixed point set `ℝPʰ`.

Reference: G. E. Bredon, *Introduction to Compact Transformation Groups*, Section VII.4 (p. 388).
-/

@[expose] public section

noncomputable section

open Metric Set Topology Function MulAction
open TauCeti (RealProjectiveSpace ComplexProjectiveSpace)

namespace TopComb

/-! ### Real projective spaces -/

section Real

variable {h : ℕ} (s : Fin (h + 1) → ℤˣ)

/-- **The linear involutions of `ℝPʰ`**: `(x₀ : ⋯ : x_h) ↦ (s₀ x₀ : ⋯ : s_h x_h)`, `s_i = ±1`. -/
def realSignMap : RealProjectiveSpace h → RealProjectiveSpace h :=
  RealProjectiveSpace.lift h (fun x => RealProjectiveSpace.mk h
    (coordMap (fun i v => (((s i : ℤˣ) : ℤ) : ℝ) * v) (fun i v => by
      rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi]) x)) fun x =>
    (RealProjectiveSpace.mk_eq_mk_iff h _ _).2 (Or.inr (Subtype.ext (PiLp.ext fun i =>
      mul_neg _ _)))

theorem realSignMap_mk (x : sphere (0 : EuclideanSpace ℝ (Fin (h + 1))) 1) :
    realSignMap s (RealProjectiveSpace.mk h x) = RealProjectiveSpace.mk h
      (coordMap (fun i v => (((s i : ℤˣ) : ℤ) : ℝ) * v) (fun i v => by
        rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi]) x) :=
  RealProjectiveSpace.lift_mk h _ _ x

theorem continuous_realSignMap : Continuous (realSignMap s) := by
  have h1 := continuous_coordMap (T := Unit) (f := fun _ i v => (((s i : ℤˣ) : ℤ) : ℝ) * v)
    (fun _ i v => by rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi])
    fun i => continuous_const.mul continuous_snd
  exact (RealProjectiveSpace.isQuotientMap_mk h).continuous_iff.2
    (((RealProjectiveSpace.continuous_mk h).comp (h1.comp (Continuous.prodMk_right ()))).congr
      fun x => (realSignMap_mk s x).symm)

theorem involutive_realSignMap : Involutive (realSignMap s) := fun p => by
  obtain ⟨x, rfl⟩ := RealProjectiveSpace.mk_surjective h p
  rw [realSignMap_mk, realSignMap_mk]
  refine congrArg _ (Subtype.ext (PiLp.ext fun i => ?_))
  rw [coordMap_apply, coordMap_apply]
  rcases Int.units_eq_one_or (s i) with hi | hi <;> simp [hi]

/-- A point of `ℝPʰ` is fixed if and only if its nonzero coordinates have the same sign `s_i`. -/
theorem realSignMap_mk_eq_self_iff (x : sphere (0 : EuclideanSpace ℝ (Fin (h + 1))) 1) :
    realSignMap s (RealProjectiveSpace.mk h x) = RealProjectiveSpace.mk h x ↔
      ∃ c ∈ range s, ∀ i, s i ≠ c → x.1 i = 0 := by
  rw [realSignMap_mk, RealProjectiveSpace.mk_eq_mk_iff, Subtype.ext_iff, Subtype.ext_iff,
    PiLp.ext_iff, PiLp.ext_iff]
  constructor
  · intro hx
    obtain ⟨i₀, h₀⟩ := exists_coordinate_ne_zero x
    refine ⟨s i₀, mem_range_self _, fun i hi => ?_⟩
    rcases hx with hx | hx <;>
    · have h1 := hx i
      have h2 := hx i₀
      change (((s i : ℤˣ) : ℤ) : ℝ) * x.1 i = _ at h1
      change (((s i₀ : ℤˣ) : ℤ) : ℝ) * x.1 i₀ = _ at h2
      rcases Int.units_eq_one_or (s i) with h3 | h3 <;>
        rcases Int.units_eq_one_or (s i₀) with h4 | h4 <;>
        first
        | exact absurd (h3.trans h4.symm) hi
        | (rw [h3] at h1; rw [h4] at h2; simp at h1 h2
           first | linarith | (exfalso; exact h₀ (by linarith)))
  · rintro ⟨c, -, hx⟩
    refine (Int.units_eq_one_or c).imp (fun hc i => ?_) fun hc i => ?_
    all_goals
      change (((s i : ℤˣ) : ℤ) : ℝ) * x.1 i = _
      by_cases hi : s i = c
      · rw [hi, hc]
        simp
      · rw [hx i hi]
        simp [hx i hi]

/-- **The fixed point sets of the linear involutions of `ℝPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 388): the fixed point set of
`(x₀ : ⋯ : x_h) ↦ (s₀ x₀ : ⋯ : s_h x_h)`, `s_i = ±1`, is the disjoint union of the spaces
`ℝP^{n_c - 1}`, where `c` runs through the signs that occur, and `n_c` is the number of the `i` with
`s_i = c`. -/
theorem nonempty_fixed_realSignMap :
    Nonempty ({p | realSignMap s p = p} ≃ₜ
      Σ c : range s, RealProjectiveSpace (Nat.card {i // s i = c} - 1)) := by
  have hf : ∀ (_ : Fin (h + 1)) (v : ℝ), ‖v‖ = ‖v‖ := fun _ _ => rfl
  have h0 : ∀ y y', RealProjectiveSpace.mk h y = RealProjectiveSpace.mk h y' →
      ∀ i, y.1 i ≠ 0 → y'.1 i ≠ 0 := fun y y' hy i hi h0 => hi (by
    rcases (RealProjectiveSpace.mk_eq_mk_iff h y y').1 hy with rfl | rfl
    · exact h0
    · exact (congrArg Neg.neg h0).trans neg_zero)
  obtain ⟨g, hg, hgi, hr⟩ := exists_pieces_map (κ := s) (f := fun _ v => v) hf
    (RealProjectiveSpace.continuous_mk h) h0
    RealProjectiveSpace.isQuotientMap_mk (fun _ => continuous_id) (fun c n E x x' => by
      rw [RealProjectiveSpace.mk_eq_mk_iff, RealProjectiveSpace.mk_eq_mk_iff, Subtype.ext_iff,
        Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff, PiLp.ext_iff, PiLp.ext_iff,
        PiLp.ext_iff, PiLp.ext_iff]
      exact or_congr (placeExtend_eq_iff E hf (φ := id) (ψ := id) rfl (fun _ _ => rfl)
        (fun _ _ _ h => h) x x') (placeExtend_eq_iff E hf (φ := Neg.neg) (ψ := Neg.neg) neg_zero
          (fun _ _ => rfl) (fun _ _ _ h => h) x x')) (j := id) injective_id
  refine ⟨(homeomorphRangeEq g hg hgi (hr.trans (Set.ext fun p => ?_))).symm⟩
  obtain ⟨y, rfl⟩ := RealProjectiveSpace.mk_surjective h p
  refine (mem_iUnion_pieces_iff h0 id hf (fun _ _ => rfl) y).trans
    (Subtype.exists.trans ?_)
  exact (exists_congr fun c => exists_prop).trans (realSignMap_mk_eq_self_iff s y).symm

end Real

/-! ### Complex projective spaces -/

section Generators

/-- **Generators of the closed subgroups of the circle**: for every `m ≥ 0` the group of the `z`
with `z ^ m = 1` contains an element `g` such that `g ^ n = 1` only for the multiples `n` of `m`.
For `m = 0` the group is the circle. -/
theorem exists_circleRoots_zpow_eq_one_iff (m : ℕ) :
    ∃ g ∈ Cech.circleRoots m, ∀ n : ℤ, g ^ n = 1 ↔ (m : ℤ) ∣ n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨Circle.exp 1, Cech.mem_circleRoots.2 (pow_zero _), fun n => ?_⟩
    rw [Int.natCast_zero, zero_dvd_iff, ← Circle.exp_zsmul, zsmul_one]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
      by_contra hn
      have hk0 : (k : ℝ) ≠ 0 := by
        rintro h0
        rw [h0, zero_mul] at hk
        exact hn (by exact_mod_cast hk)
      refine irrational_pi ⟨n / (2 * k), ?_⟩
      push_cast
      field_simp
      linarith
    · rintro rfl
      simp
  · obtain ⟨g, hg⟩ := Cech.exists_orderOf_eq_circle hm.ne'
    refine ⟨g, Cech.mem_circleRoots.2 (hg ▸ pow_orderOf_eq_one g), fun n => ?_⟩
    rw [← hg]
    exact orderOf_dvd_iff_zpow_eq_one.symm

/-- The powers with exponents that are equal modulo `m` agree on the `m`-th roots of unity. -/
theorem zpow_eq_of_mem_circleRoots {m : ℕ} {z : Circle} (hz : z ∈ Cech.circleRoots m) {a b : ℤ}
    (h : (a : ZMod m) = b) : z ^ a = z ^ b := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b m).1 h
  rw [show b = a + m * k by omega, zpow_add, zpow_mul, zpow_natCast, Cech.mem_circleRoots.1 hz,
    one_zpow, mul_one]

end Generators

section Complex

variable {h : ℕ} (a : Fin (h + 1) → ℤ)

/-- The map `(z₀, …, z_h) ↦ (z^{a₀} z₀, …, z^{a_h} z_h)` of the unit sphere of `ℂʰ⁺¹`. -/
def circleScale (z : Circle) : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1 →
    sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1 :=
  coordMap (fun i v => ((z ^ a i : Circle) : ℂ) * v) fun i v => by
    rw [norm_mul, Circle.norm_coe, one_mul]

theorem circleScale_apply (z : Circle) (x : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1)
    (i : Fin (h + 1)) : (circleScale a z x).1 i = ((z ^ a i : Circle) : ℂ) * x.1 i :=
  rfl

/-- **The linear actions of the circle on `ℂPʰ`** (Bredon, *Introduction to Compact Transformation
Groups*, Section VII.4, p. 388): `z (z₀ : ⋯ : z_h) = (z^{a₀} z₀ : ⋯ : z^{a_h} z_h)`, for integers
`a₀, …, a_h`. -/
@[reducible] def linearComplexAction : MulAction Circle (ComplexProjectiveSpace h) where
  smul z := ComplexProjectiveSpace.lift h (fun x => ComplexProjectiveSpace.mk h (circleScale a z x))
    fun c x => (ComplexProjectiveSpace.mk_eq_mk_iff h _ _).2 ⟨c, Subtype.ext (PiLp.ext fun i =>
      mul_left_comm _ _ _)⟩
  one_smul p := by
    obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective h p
    refine (ComplexProjectiveSpace.lift_mk h _ _ x).trans (congrArg _ (Subtype.ext
      (PiLp.ext fun i => ?_)))
    rw [circleScale_apply, one_zpow, Circle.coe_one, one_mul]
  mul_smul z w p := by
    obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective h p
    refine (ComplexProjectiveSpace.lift_mk h _ _ x).trans (Eq.symm ?_)
    refine (congrArg (ComplexProjectiveSpace.lift h _ _)
      (ComplexProjectiveSpace.lift_mk h _ _ x)).trans ?_
    refine (ComplexProjectiveSpace.lift_mk h _ _ _).trans (congrArg _ (Subtype.ext
      (PiLp.ext fun i => ?_)))
    rw [circleScale_apply, circleScale_apply, circleScale_apply, mul_zpow, Circle.coe_mul,
      mul_assoc]

theorem linearComplexAction_smul_mk (z : Circle)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1) :
    letI := linearComplexAction a
    z • ComplexProjectiveSpace.mk h x = ComplexProjectiveSpace.mk h (circleScale a z x) :=
  ComplexProjectiveSpace.lift_mk h _ _ x

/-- The linear actions of the circle on `ℂPʰ` are continuous. -/
theorem continuousSMul_linearComplexAction :
    letI := linearComplexAction a
    ContinuousSMul Circle (ComplexProjectiveSpace h) := by
  let _ := linearComplexAction a
  refine ⟨((IsOpenQuotientMap.id (X := Circle)).prodMap
    (ComplexProjectiveSpace.isOpenQuotientMap_mk h)).isQuotientMap.continuous_iff.2 ?_⟩
  have hc : ∀ n : ℤ, Continuous fun z : Circle => ((z ^ n : Circle) : ℂ) := fun n =>
    (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ)).comp (continuous_zpow n)
  have h1 := continuous_coordMap (h := h) (T := Circle)
    (f := fun z i v => ((z ^ a i : Circle) : ℂ) * v)
    (fun z i v => by rw [norm_mul, Circle.norm_coe, one_mul]) fun i =>
      ((hc (a i)).comp continuous_fst).mul continuous_snd
  exact ((ComplexProjectiveSpace.continuous_mk h).comp h1).congr fun p =>
    (linearComplexAction_smul_mk a p.1 p.2).symm

/-- The points of a line of `ℂʰ⁺¹` have the same nonzero coordinates. -/
theorem complexProjective_ne_zero {n : ℕ} (y y' : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)
    (hy : ComplexProjectiveSpace.mk n y = ComplexProjectiveSpace.mk n y') (i : Fin (n + 1))
    (hi : y.1 i ≠ 0) : y'.1 i ≠ 0 := fun h0 => hi (by
  obtain ⟨c, rfl⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff n y y').1 hy
  change (c : ℂ) * y'.1 i = 0
  rw [h0, mul_zero])

/-- **The fixed points of the `m`-th roots of unity**: a point of `ℂPʰ` is fixed if and only if the
numbers `a_i` of its nonzero coordinates agree modulo `m`. -/
theorem mk_mem_fixedPoints_linearComplexAction (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1) :
    letI := linearComplexAction a
    ComplexProjectiveSpace.mk h x ∈ fixedPoints (Cech.circleRoots m) (ComplexProjectiveSpace h) ↔
      ∃ c ∈ range fun i => (a i : ZMod m), ∀ i, (a i : ZMod m) ≠ c → x.1 i = 0 := by
  let _ := linearComplexAction a
  constructor
  · intro hx
    obtain ⟨g, hg, hgn⟩ := exists_circleRoots_zpow_eq_one_iff m
    obtain ⟨i₀, h₀⟩ := exists_coordinate_ne_zero x
    refine ⟨a i₀, ⟨i₀, rfl⟩, fun i hi => ?_⟩
    obtain ⟨c, hc⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff h _ _).1
      ((linearComplexAction_smul_mk a g x).symm.trans (hx ⟨g, hg⟩))
    have h1 : ∀ i, (c : ℂ) * x.1 i = ((g ^ a i : Circle) : ℂ) * x.1 i := fun i =>
      congrArg (fun y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1 => y.1 i) hc
    by_contra hne
    have h2 : g ^ a i = g ^ a i₀ := Circle.ext ((mul_right_cancel₀ hne (h1 i)).symm.trans
      (mul_right_cancel₀ h₀ (h1 i₀)))
    refine hi ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 ((hgn _).1 ?_))
    rw [zpow_sub, h2, mul_inv_cancel]
  · rintro ⟨_, ⟨i₀, rfl⟩, hx⟩ ⟨z, hz⟩
    refine (linearComplexAction_smul_mk a z x).trans ((ComplexProjectiveSpace.mk_eq_mk_iff h _ _).2
      ⟨⟨((z ^ a i₀ : Circle) : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
        Subtype.ext (PiLp.ext fun i => ?_)⟩)
    change ((z ^ a i₀ : Circle) : ℂ) * x.1 i = ((z ^ a i : Circle) : ℂ) * x.1 i
    by_cases hi : (a i : ZMod m) = a i₀
    · rw [zpow_eq_of_mem_circleRoots hz hi]
    · rw [hx i hi, mul_zero, mul_zero]

/-- **The disjoint unions of the complex projective spaces of the coordinate subspaces**: for a
function `κ` on the places, the points of `ℂPʰ` whose nonzero coordinates have the same value of `κ`
form the disjoint union of the spaces `ℂP^{n_c - 1}` for the values `c` of `κ`. -/
theorem nonempty_complexPieces {K : Type*} [DecidableEq K] (κ : Fin (h + 1) → K)
    {F : Set (ComplexProjectiveSpace h)} (hF : ∀ x, ComplexProjectiveSpace.mk h x ∈ F ↔
      ∃ c ∈ range κ, ∀ i, κ i ≠ c → x.1 i = 0) :
    Nonempty (F ≃ₜ Σ c : range κ, ComplexProjectiveSpace (Nat.card {i // κ i = c} - 1)) := by
  have hf : ∀ (_ : Fin (h + 1)) (v : ℂ), ‖v‖ = ‖v‖ := fun _ _ => rfl
  obtain ⟨g, hg, hgi, hr⟩ := exists_pieces_map (κ := κ) (f := fun _ v => v) hf
    (ComplexProjectiveSpace.continuous_mk h) complexProjective_ne_zero
    (fun n => (ComplexProjectiveSpace.isOpenQuotientMap_mk n).isQuotientMap)
    (fun _ => continuous_id) (fun c n E x x' => by
      rw [ComplexProjectiveSpace.mk_eq_mk_iff, ComplexProjectiveSpace.mk_eq_mk_iff]
      refine exists_congr fun u => ?_
      rw [eq_comm, Subtype.ext_iff, PiLp.ext_iff, eq_comm (a := u • x'), Subtype.ext_iff,
        PiLp.ext_iff]
      exact placeExtend_eq_iff E hf (φ := fun v => (u : ℂ) * v) (ψ := fun v => (u : ℂ) * v)
        (mul_zero _) (fun _ _ => rfl) (fun _ _ _ h => h) x x') (j := id) injective_id
  refine ⟨(homeomorphRangeEq g hg hgi (hr.trans (Set.ext fun p => ?_))).symm⟩
  obtain ⟨y, rfl⟩ := ComplexProjectiveSpace.mk_surjective h p
  refine (mem_iUnion_pieces_iff complexProjective_ne_zero id hf (fun _ _ => rfl) y).trans
    (Subtype.exists.trans ?_)
  exact (exists_congr fun c => exists_prop).trans (hF y).symm

/-- **The fixed point sets of the linear actions on `ℂPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 388): the fixed point set of the group of the `m`-th roots
of unity is the disjoint union of the spaces `ℂP^{n_c - 1}`, where `c` runs through the values of
`a_i mod m` and `n_c` is the number of the `i` with `a_i ≡ c mod m`. For `m = 0` the group is the
circle. -/
theorem nonempty_fixedPoints_linearComplexAction (m : ℕ) :
    letI := linearComplexAction a
    Nonempty (fixedPoints (Cech.circleRoots m) (ComplexProjectiveSpace h) ≃ₜ
      Σ c : range fun i => (a i : ZMod m),
        ComplexProjectiveSpace (Nat.card {i // (a i : ZMod m) = c} - 1)) :=
  let _ := linearComplexAction a
  nonempty_complexPieces _ (mk_mem_fixedPoints_linearComplexAction a m)

/-- The fixed points of a circle action are the fixed points of the group of all `z` with
`z ^ 0 = 1`. -/
theorem fixedPoints_circleRoots_zero {X : Type*} [MulAction Circle X] :
    fixedPoints (Cech.circleRoots 0) X = fixedPoints Circle X :=
  Set.ext fun _ => ⟨fun hx z => hx ⟨z, Cech.mem_circleRoots.2 (pow_zero z)⟩, fun hx z => hx z⟩

/-- **The fixed point sets of the linear circle actions on `ℂPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.4, p. 388): the disjoint union of the spaces `ℂP^{n_c - 1}`,
where `c` runs through the values of `a_i` and `n_c` is the number of the `i` with `a_i = c`. -/
theorem nonempty_fixedPoints_circle_linearComplexAction :
    letI := linearComplexAction a
    Nonempty (fixedPoints Circle (ComplexProjectiveSpace h) ≃ₜ
      Σ c : range a, ComplexProjectiveSpace (Nat.card {i // a i = c} - 1)) := by
  let _ := linearComplexAction a
  refine nonempty_complexPieces a fun x => ?_
  rw [← fixedPoints_circleRoots_zero]
  exact mk_mem_fixedPoints_linearComplexAction a 0 x

end Complex

/-! ### The complex conjugation -/

section Conjugation

variable (h : ℕ)

/-- The numbering of all places. -/
def allPlaces : Fin (h + 1) ≃ {i : Fin (h + 1) // (fun _ => () : Fin (h + 1) → Unit) i = ()} :=
  (Equiv.subtypeUnivEquiv fun _ => rfl).symm

/-- **The complex conjugation** `(z₀ : ⋯ : z_h) ↦ (z̄₀ : ⋯ : z̄_h)` of `ℂPʰ`. -/
def conjugationMap : ComplexProjectiveSpace h → ComplexProjectiveSpace h :=
  ComplexProjectiveSpace.lift h (fun x => ComplexProjectiveSpace.mk h
    (coordMap (fun _ v => star v) (fun _ v => norm_star v) x)) fun c x =>
      (ComplexProjectiveSpace.mk_eq_mk_iff h _ _).2 ⟨⟨star (c : ℂ), mem_sphere_zero_iff_norm.2
        ((norm_star _).trans (mem_sphere_zero_iff_norm.1 c.2))⟩, Subtype.ext (PiLp.ext fun i =>
          (star_mul' (c : ℂ) (x.1 i)).symm)⟩

theorem conjugationMap_mk (x : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1) :
    conjugationMap h (ComplexProjectiveSpace.mk h x) = ComplexProjectiveSpace.mk h
      (coordMap (fun _ v => star v) (fun _ v => norm_star v) x) :=
  ComplexProjectiveSpace.lift_mk h _ _ x

theorem continuous_conjugationMap : Continuous (conjugationMap h) := by
  have h1 := continuous_coordMap (h := h) (T := Unit) (A := ℂ) (f := fun _ _ v => star v)
    (fun _ _ v => norm_star v) fun i => continuous_snd.star
  exact (ComplexProjectiveSpace.isOpenQuotientMap_mk h).isQuotientMap.continuous_iff.2
    (((ComplexProjectiveSpace.continuous_mk h).comp (h1.comp (Continuous.prodMk_right ()))).congr
      fun x => (conjugationMap_mk h x).symm)

theorem involutive_conjugationMap : Involutive (conjugationMap h) := fun p => by
  obtain ⟨x, rfl⟩ := ComplexProjectiveSpace.mk_surjective h p
  rw [conjugationMap_mk, conjugationMap_mk]
  exact congrArg _ (Subtype.ext (PiLp.ext fun i => star_star (x.1 i)))

theorem norm_ofReal_coordinate (_ : Fin (h + 1)) (v : ℝ) : ‖(v : ℂ)‖ = ‖v‖ :=
  Complex.norm_real v

/-- The point of `ℂPʰ` with given real coordinates. -/
def realPoint (x : sphere (0 : EuclideanSpace ℝ (Fin (h + 1))) 1) : ComplexProjectiveSpace h :=
  ComplexProjectiveSpace.mk h (placeExtend (allPlaces h) (norm_ofReal_coordinate h) x)

theorem realPoint_eq_iff (x x' : sphere (0 : EuclideanSpace ℝ (Fin (h + 1))) 1) :
    realPoint h x = realPoint h x' ↔ RealProjectiveSpace.mk h x = RealProjectiveSpace.mk h x' := by
  have key : ∀ r : ℝ, (∀ i, (placeExtend (allPlaces h) (norm_ofReal_coordinate h) x).1 i =
      (r : ℂ) * (placeExtend (allPlaces h) (norm_ofReal_coordinate h) x').1 i) ↔
        ∀ j, x.1 j = r * x'.1 j := fun r =>
    placeExtend_eq_iff (allPlaces h) (norm_ofReal_coordinate h) (φ := fun v => (r : ℂ) * v)
      (ψ := fun v => r * v) (mul_zero _) (fun _ _ => Complex.ofReal_mul _ _)
      (fun _ => Complex.ofReal_injective) x x'
  rw [realPoint, realPoint, ComplexProjectiveSpace.mk_eq_mk_iff, RealProjectiveSpace.mk_eq_mk_iff,
    Subtype.ext_iff, Subtype.ext_iff, PiLp.ext_iff, PiLp.ext_iff]
  constructor
  · rintro ⟨c, hc⟩
    have h1 : ∀ j, (x.1 j : ℂ) = (c : ℂ) * x'.1 j := fun j => by
      have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1 =>
        y.1 (allPlaces h j).1) hc
      change (c : ℂ) * (placeExtend (allPlaces h) (norm_ofReal_coordinate h) x').1 _ = _ at h2
      rw [placeExtend_apply, placeExtend_apply] at h2
      exact h2.symm
    obtain ⟨j₀, h₀⟩ := exists_coordinate_ne_zero x'
    have hr : (c : ℂ) = ((x.1 j₀ / x'.1 j₀ : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, h1 j₀, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 h₀)]
    have hn : |x.1 j₀ / x'.1 j₀| = 1 := by
      have h2 := mem_sphere_zero_iff_norm.1 c.2
      rwa [hr, Complex.norm_real] at h2
    have h3 : ∀ j, x.1 j = (x.1 j₀ / x'.1 j₀) * x'.1 j := fun j => by
      have h2 := h1 j
      rw [hr] at h2
      exact_mod_cast h2
    refine ((abs_eq zero_le_one).1 hn).imp (fun h4 j => ?_) fun h4 j => ?_
    · rw [h3 j, h4, one_mul]
    · rw [h3 j, h4, neg_one_mul]
      rfl
  · rintro (h1 | h1)
    · refine ⟨1, ?_⟩
      rw [one_smul]
      exact Subtype.ext (PiLp.ext fun i => (((key 1).2 fun j => by rw [h1 j, one_mul]) i).trans
        (by rw [Complex.ofReal_one, one_mul])).symm
    · refine ⟨⟨-1, by simp⟩, Subtype.ext (PiLp.ext fun i => Eq.symm ?_)⟩
      refine (((key (-1)).2 fun j => (h1 j).trans (neg_one_mul _).symm) i).trans ?_
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      rfl

/-- The fixed points of the complex conjugation are the points with real coordinates. -/
theorem range_realPoint :
    range (realPoint h) = {p | conjugationMap h p = p} := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨x, rfl⟩
    refine (conjugationMap_mk h _).trans (congrArg _ (Subtype.ext (PiLp.ext fun i => ?_)))
    have h1 := placeExtend_apply (allPlaces h) (norm_ofReal_coordinate h) x i
    change star _ = _
    exact (congrArg star h1).trans ((Complex.conj_ofReal _).trans h1.symm)
  · obtain ⟨y, rfl⟩ := ComplexProjectiveSpace.mk_surjective h p
    obtain ⟨c, hc⟩ := (ComplexProjectiveSpace.mk_eq_mk_iff h _ _).1
      ((conjugationMap_mk h y).symm.trans hp)
    have h1 : ∀ i, (c : ℂ) * y.1 i = star (y.1 i) := fun i =>
      congrArg (fun y : sphere (0 : EuclideanSpace ℂ (Fin (h + 1))) 1 => y.1 i) hc
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (c : ℂ) two_pos
    have hun : ‖u‖ = 1 := by
      have h2 := congrArg norm hu
      rw [norm_pow, mem_sphere_zero_iff_norm.1 c.2] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 h2
    have huu : star u * u = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hun]
      norm_num
    let v : sphere (0 : ℂ) 1 := ⟨u, mem_sphere_zero_iff_norm.2 hun⟩
    obtain ⟨x, hx⟩ := exists_placeExtend_eq (allPlaces h) (norm_ofReal_coordinate h) (v • y)
      (fun i hi => absurd rfl hi) fun i => by
        refine ⟨(u * y.1 i).re, (Complex.conj_eq_iff_re.1 ?_)⟩
        change star (u * y.1 i) = u * y.1 i
        rw [star_mul', ← h1, ← hu]
        linear_combination (u * y.1 i) * huu
    exact ⟨x, (congrArg _ hx).trans (ComplexProjectiveSpace.mk_smul h v y)⟩

/-- **The fixed point set of the complex conjugation of `ℂPʰ`** is `ℝPʰ` (Bredon, *Introduction to
Compact Transformation Groups*, Section VII.4, p. 388). -/
theorem nonempty_fixed_conjugationMap :
    Nonempty ({p | conjugationMap h p = p} ≃ₜ RealProjectiveSpace h) :=
  ⟨(quotientHomeomorphRangeEq (RealProjectiveSpace.isQuotientMap_mk h) (realPoint h)
    ((ComplexProjectiveSpace.continuous_mk h).comp (continuous_placeExtend _ _ fun _ =>
      Complex.continuous_ofReal)) (realPoint_eq_iff h) (range_realPoint h)).symm⟩

end Conjugation

end TopComb
