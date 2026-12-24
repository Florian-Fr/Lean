module

public import Mathlib.Analysis.Quaternion
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.Topology.QuaternionicProjectiveSpace.Homogeneous
public import TopComb.Cech.Finitistic
public import TopComb.CechBorel.QuaternionicPrime

/-!
# Linear actions on quaternionic projective space and the reduced power `P¹`

Let `p` be an odd prime and `m = (p - 1) / 2`. The cyclic group of order `p` acts on `ℚPʰ`, `h ≥ m`,
by `(q₀ : ⋯ : q_h) ↦ (ζ q₀ : ζ² q₁ : ⋯ : ζᵐ q_{m-1} : q_m : ⋯ : q_h)` with `ζ` a primitive `p`-th
root of unity. The fixed set has `m + 1 = (p + 1) / 2` components: the points `e₀, …, e_{m-1}` and
the subspace `q₀ = ⋯ = q_{m-1} = 0` (`CechBorel.card_components_diagonal`).

With the relations between the components and the reduced power `P¹` of
`TopComb.CechBorel.QuaternionicComponents` this gives: if `h ≥ (p + 1) / 2`, then `P¹` does not
vanish on `Ȟ⁴(ℚPʰ; ℤ_p)` (`CechBorel.exists_ringPower_ne_zero`). This is the property of `X = ℚPʰ`
used in Theorems VII.3.4 and VII.3.6 of G. E. Bredon, *Introduction to Compact Transformation
Groups* (Academic Press, 1972), pp. 385–387.
-/

@[expose] public section

noncomputable section

open Metric MulAction MulOpposite TauCeti TopComb.Smith
open scoped Quaternion RightActions Matrix

universe u

namespace TopComb.CechBorel

section Diagonal

variable {h : ℕ} (q : Fin (h + 1) → ℍ) (hq : ∀ i, ‖q i‖ = 1)

/-- The unitary diagonal matrix with the entries `q i`. -/
def diagonalUnitary : unitary (Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ) :=
  ⟨Matrix.diagonal q, by
    have h1 : ∀ i, star (q i) * q i = 1 := fun i => by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
        Quaternion.coe_one]
    have h2 : ∀ i, q i * star (q i) = 1 := fun i => by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq, one_mul,
        Quaternion.coe_one]
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact ⟨(congrArg _ (funext h1)).trans Matrix.diagonal_one,
      (congrArg _ (funext h2)).trans Matrix.diagonal_one⟩⟩

theorem diagonalUnitary_smul_apply (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1)
    (i : Fin (h + 1)) : (diagonalUnitary q hq • x).1 i = q i * x.1 i := by
  rw [coe_quaternionUnitary_smul_sphere, quaternionUnitaryIsometry_apply]
  exact Matrix.mulVec_diagonal q (WithLp.ofLp x.1) i

/-- **The fixed points of a diagonal matrix**: `[x]` is fixed if and only if there is a unit
quaternion `u` with `xᵢ u = qᵢ xᵢ` for all `i`. -/
theorem diagonalUnitary_smul_mk_eq_iff (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1) :
    diagonalUnitary q hq • QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h x ↔
      ∃ u : sphere (0 : ℍ) 1, ∀ i, x.1 i * u.1 = q i * x.1 i := by
  rw [QuaternionicProjectiveSpace.smul_mk, QuaternionicProjectiveSpace.mk_eq_mk_iff]
  refine exists_congr fun u => ?_
  rw [Subtype.ext_iff, PiLp.ext_iff]
  refine forall_congr' fun i => ?_
  rw [diagonalUnitary_smul_apply]
  rfl

/-- The real part of a quaternion is invariant under conjugation. -/
theorem quaternion_re_eq {x u r : ℍ} (hx : x ≠ 0) (h : x * u = r * x) : u.re = r.re := by
  have h1 : ∀ a b : ℍ, (a * b).re = (b * a).re := fun a b => by
    rw [Quaternion.re_mul, Quaternion.re_mul]
    ring
  have h2 : r = x * u * x⁻¹ := by rw [h, mul_inv_cancel_right₀ hx]
  rw [h2, h1, inv_mul_cancel_left₀ hx]

/-- The continuous function `[x] ↦ ∑ᵢ Re(qᵢ) |xᵢ|²` on `ℚPʰ`. -/
def weightedNorm (r : Fin (h + 1) → ℝ) : QuaternionicProjectiveSpace h → ℝ :=
  QuaternionicProjectiveSpace.lift h (fun x => ∑ i, r i * ‖x.1 i‖ ^ 2) fun u x => by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (x <• u).1 i = x.1 i * u.1 := rfl
    rw [h1, norm_mul, mem_sphere_zero_iff_norm.1 u.2, mul_one]

theorem weightedNorm_mk (r : Fin (h + 1) → ℝ)
    (x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1) :
    weightedNorm r (QuaternionicProjectiveSpace.mk h x) = ∑ i, r i * ‖x.1 i‖ ^ 2 :=
  QuaternionicProjectiveSpace.lift_mk h _ _ x

theorem continuous_weightedNorm (r : Fin (h + 1) → ℝ) : Continuous (weightedNorm r) := by
  rw [(QuaternionicProjectiveSpace.isOpenQuotientMap_mk h).isQuotientMap.continuous_iff]
  refine (?_ : Continuous fun x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1 =>
    ∑ i, r i * ‖x.1 i‖ ^ 2).congr fun x =>
      (weightedNorm_mk r x).symm
  fun_prop

/-- On a fixed point `[x]` the function has the value `Re(qⱼ)` for every `j` with `xⱼ ≠ 0`. -/
theorem weightedNorm_eq {x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1} {u : ℍ}
    (hu : ∀ i, x.1 i * u = q i * x.1 i) {j : Fin (h + 1)} (hj : x.1 j ≠ 0) :
    weightedNorm (fun i => (q i).re) (QuaternionicProjectiveSpace.mk h x) = (q j).re := by
  have h1 : ∀ i, (q i).re * ‖x.1 i‖ ^ 2 = (q j).re * ‖x.1 i‖ ^ 2 := fun i => by
    by_cases hi : x.1 i = 0
    · rw [hi, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
    · rw [← quaternion_re_eq hi (hu i), ← quaternion_re_eq hj (hu j)]
  rw [weightedNorm_mk]
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2,
    mem_sphere_zero_iff_norm.1 x.2, one_pow, mul_one]

/-- The unit vector `eⱼ`. -/
def unitVector (j : Fin (h + 1)) : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1 :=
  ⟨WithLp.toLp 2 (Pi.single j 1), by simp⟩

theorem unitVector_apply_self (j : Fin (h + 1)) : (unitVector j).1 j = 1 :=
  Pi.single_eq_same j 1

theorem unitVector_apply_ne {i j : Fin (h + 1)} (hij : i ≠ j) : (unitVector j).1 i = 0 :=
  Pi.single_eq_of_ne hij 1

theorem unitVector_fixed (j : Fin (h + 1)) :
    diagonalUnitary q hq • QuaternionicProjectiveSpace.mk h (unitVector j) =
      QuaternionicProjectiveSpace.mk h (unitVector j) := by
  refine (diagonalUnitary_smul_mk_eq_iff q hq _).2
    ⟨⟨q j, mem_sphere_zero_iff_norm.2 (hq j)⟩, fun i => ?_⟩
  by_cases hij : i = j
  · rw [hij, unitVector_apply_self, one_mul, mul_one]
  · rw [unitVector_apply_ne hij, zero_mul, mul_zero]

/-- A unit vector with only one nonzero coordinate `xⱼ` represents the point `eⱼ`. -/
theorem mk_eq_mk_unitVector {x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1} {j : Fin (h + 1)}
    (hx : ∀ i ≠ j, x.1 i = 0) :
    QuaternionicProjectiveSpace.mk h x = QuaternionicProjectiveSpace.mk h (unitVector j) := by
  have h1 : ‖x.1 j‖ = 1 := by
    have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin (h + 1) ↦ ℍ) x.1
    rw [mem_sphere_zero_iff_norm.1 x.2, Finset.sum_eq_single j (fun i _ hi => by
      rw [hx i hi, norm_zero, zero_pow two_ne_zero]) (fun h => absurd (Finset.mem_univ j) h),
      one_pow] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2.symm
  refine (QuaternionicProjectiveSpace.mk_eq_mk_iff h _ _).2
    ⟨⟨x.1 j, mem_sphere_zero_iff_norm.2 h1⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  change (unitVector j).1 i * x.1 j = x.1 i
  by_cases hij : i = j
  · rw [hij, unitVector_apply_self, one_mul]
  · rw [unitVector_apply_ne hij, zero_mul, hx i hij]

/-- The unit vectors with vanishing coordinates `xᵢ`, `i < m`, form a connected set, `m ≤ h`. -/
theorem isPreconnected_coordinate {m : ℕ} (hm : m ≤ h) :
    IsPreconnected {x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1 |
      ∀ i : Fin (h + 1), (i : ℕ) < m → x.1 i = 0} := by
  let W : Submodule ℝ (PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) :=
    { carrier := {x | ∀ i : Fin (h + 1), (i : ℕ) < m → x i = 0}
      add_mem' := fun {a b} ha hb i hi => by
        rw [PiLp.add_apply, ha i hi, hb i hi, add_zero]
      zero_mem' := fun i _ => rfl
      smul_mem' := fun c x hx i hi => by rw [PiLp.smul_apply, hx i hi, smul_zero] }
  have hrank : 1 < Module.rank ℝ W := by
    let k : Fin (h + 1) := ⟨m, by omega⟩
    let g : ℍ →ₗ[ℝ] W :=
      { toFun := fun a => ⟨WithLp.toLp 2 (Pi.single (M := fun _ : Fin (h + 1) => ℍ) k a),
          fun i hi => Pi.single_eq_of_ne (M := fun _ : Fin (h + 1) => ℍ)
            (fun hij => by rw [hij] at hi; exact absurd hi (lt_irrefl _)) a⟩
        map_add' := fun a b => Subtype.ext (PiLp.ext fun i =>
          congrFun (Pi.single_add (f := fun _ : Fin (h + 1) => ℍ) k a b) i)
        map_smul' := fun c a => Subtype.ext (PiLp.ext fun i =>
          congrFun (Pi.single_smul (f := fun _ : Fin (h + 1) => ℍ) k c a) i) }
    have hg : Function.Injective g := fun a b hab => by
      have h1 : (g a).1 k = (g b).1 k := by rw [hab]
      exact (Pi.single_eq_same (M := fun _ : Fin (h + 1) => ℍ) k a).symm.trans
        (h1.trans (Pi.single_eq_same (M := fun _ : Fin (h + 1) => ℍ) k b))
    refine lt_of_lt_of_le ?_ (LinearMap.rank_le_of_injective g hg)
    rw [Quaternion.rank_eq_four]
    norm_num
  have h1 := (isPreconnected_sphere hrank (0 : W) 1).image
    (Subtype.val : W → PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) continuous_subtype_val.continuousOn
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine (congrArg IsPreconnected (Set.ext fun x => ⟨?_, ?_⟩)).mp h1
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨w.1, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hw)⟩, w.2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y.1, hy⟩, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 y.2), rfl⟩

variable {X : Type u} [TopologicalSpace X] (e : X ≃ₜ QuaternionicProjectiveSpace h) {m : ℕ}

/-- **The components of the fixed set of a diagonal matrix.** Let `m ≤ h`, let `qᵢ = 1` for `i ≥ m`,
and let the real parts of `q₀, …, q_m` be different. Then the fixed set of the diagonal matrix with
the entries `qᵢ` on `ℚPʰ` has `m + 1` components. -/
theorem card_components_diagonal (hm : m ≤ h) (hone : ∀ i : Fin (h + 1), m ≤ i → q i = 1)
    (hre : ∀ i j : Fin (h + 1), (q i).re = (q j).re → i = j ∨ m ≤ i ∧ m ≤ j) :
    Nat.card (ConnectedComponents {x : X | diagonalUnitary q hq • e x = e x}) = m + 1 := by
  let F : Set X := {x : X | diagonalUnitary q hq • e x = e x}
  let k : Fin (m + 1) → Fin (h + 1) := fun j => ⟨j, by omega⟩
  let c₀ : Fin (h + 1) → F := fun j =>
    ⟨e.symm (QuaternionicProjectiveSpace.mk h (unitVector j)), by
      change diagonalUnitary q hq • e (e.symm _) = e (e.symm _)
      rw [e.apply_symm_apply]
      exact unitVector_fixed q hq j⟩
  let c : Fin (m + 1) → ConnectedComponents F := fun j => ConnectedComponents.mk (c₀ (k j))
  -- the values of the function on the fixed set
  let φ : F → ℝ := fun x => weightedNorm (fun i => (q i).re) (e x)
  have hφ : Continuous φ :=
    (continuous_weightedNorm _).comp (e.continuous.comp continuous_subtype_val)
  have hval : ∀ x : F, ∃ i, φ x = (q i).re := by
    intro x
    obtain ⟨y, hy⟩ := QuaternionicProjectiveSpace.mk_surjective h (e x)
    have hx : diagonalUnitary q hq • e x = e x := x.2
    rw [← hy] at hx
    obtain ⟨u, hu⟩ := (diagonalUnitary_smul_mk_eq_iff q hq y).1 hx
    have hy0 : ∃ j, y.1 j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : y.1 = 0 := PiLp.ext hcon
      have h2 := mem_sphere_zero_iff_norm.1 y.2
      rw [h1, norm_zero] at h2
      exact zero_ne_one h2
    obtain ⟨j, hj⟩ := hy0
    exact ⟨j, (congrArg _ hy.symm).trans (weightedNorm_eq q hu hj)⟩
  have hc₀ : ∀ j, φ (c₀ j) = (q j).re := fun j => by
    refine (congrArg _ (e.apply_symm_apply _)).trans
      (weightedNorm_eq q (u := q j) (j := j) (fun i => ?_) ?_)
    · by_cases hij : i = j
      · rw [hij, unitVector_apply_self, one_mul, mul_one]
      · rw [unitVector_apply_ne hij, zero_mul, mul_zero]
    · rw [unitVector_apply_self]
      exact one_ne_zero
  have hinj : Function.Injective c := by
    intro i j hij
    have h1 : c₀ (k j) ∈ connectedComponent (c₀ (k i)) :=
      connectedComponent_eq_iff_mem.1 (ConnectedComponents.coe_eq_coe.1 hij).symm
    have h2 : (φ '' connectedComponent (c₀ (k i))).Subsingleton := by
      have h3 : (φ '' connectedComponent (c₀ (k i))).Finite :=
        (Set.finite_range fun i => (q i).re).subset (by
          rintro _ ⟨x, -, rfl⟩
          obtain ⟨i, hi⟩ := hval x
          exact ⟨i, hi.symm⟩)
      have := h3.to_subtype
      exact (isPreconnected_connectedComponent.image φ
        hφ.continuousOn).isDiscrete_iff_subsingleton.1 ⟨inferInstance⟩
    have h3 := h2 ⟨_, mem_connectedComponent, hc₀ (k i)⟩ ⟨_, h1, hc₀ (k j)⟩
    rcases hre _ _ h3 with h4 | ⟨h4, h5⟩
    · have h5 : (k i : ℕ) = k j := congrArg Fin.val h4
      exact Fin.ext h5
    · have h6 : m ≤ (i : ℕ) := h4
      have h7 : m ≤ (j : ℕ) := h5
      exact Fin.ext (by omega)
  have hsurj : Function.Surjective c := by
    intro C
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    obtain ⟨y, hy⟩ := QuaternionicProjectiveSpace.mk_surjective h (e x)
    have hx : diagonalUnitary q hq • e x = e x := x.2
    rw [← hy] at hx
    obtain ⟨u, hu⟩ := (diagonalUnitary_smul_mk_eq_iff q hq y).1 hx
    have hxy : (x : X) = e.symm (QuaternionicProjectiveSpace.mk h y) := by
      rw [hy, e.symm_apply_apply]
    have key : ∀ i j, y.1 i ≠ 0 → y.1 j ≠ 0 → i = j ∨ m ≤ i ∧ m ≤ j := fun i j hi hj =>
      hre i j ((quaternion_re_eq hi (hu i)).symm.trans (quaternion_re_eq hj (hu j)))
    by_cases hlow : ∃ i : Fin (h + 1), (i : ℕ) < m ∧ y.1 i ≠ 0
    · obtain ⟨i, him, hi⟩ := hlow
      refine ⟨⟨i, by omega⟩, congrArg _ (Subtype.ext ?_)⟩
      rw [hxy]
      refine congrArg e.symm (mk_eq_mk_unitVector fun j hj => ?_).symm
      by_contra h0
      rcases key j i h0 hi with h1 | ⟨-, h1⟩
      · exact hj h1
      · exact absurd h1 (not_le.2 him)
    · push Not at hlow
      refine ⟨⟨m, by omega⟩, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      let T := {x : sphere (0 : PiLp 2 fun _ : Fin (h + 1) ↦ ℍ) 1 |
        ∀ i : Fin (h + 1), (i : ℕ) < m → x.1 i = 0}
      have hT : ∀ z ∈ T, diagonalUnitary q hq • e (e.symm (QuaternionicProjectiveSpace.mk h z)) =
          e (e.symm (QuaternionicProjectiveSpace.mk h z)) := by
        intro z hz
        rw [e.apply_symm_apply]
        refine (diagonalUnitary_smul_mk_eq_iff q hq z).2 ⟨1, fun i => ?_⟩
        rcases lt_or_ge (i : ℕ) m with hi | hi
        · rw [hz i hi, zero_mul, mul_zero]
        · rw [hone i hi, one_mul]
          exact mul_one _
      have hTc : PreconnectedSpace T :=
        isPreconnected_iff_preconnectedSpace.1 (isPreconnected_coordinate hm)
      let g : T → F := fun z => ⟨e.symm (QuaternionicProjectiveSpace.mk h z.1), hT z.1 z.2⟩
      have hg : Continuous g := (e.symm.continuous.comp
        ((QuaternionicProjectiveSpace.continuous_mk h).comp continuous_subtype_val)).subtype_mk _
      have h1 : IsPreconnected (Set.range g) := isPreconnected_range hg
      refine h1.subset_connectedComponent (x := x) ?_ ?_
      · exact ⟨⟨y, hlow⟩, Subtype.ext hxy.symm⟩
      · refine ⟨⟨unitVector (k ⟨m, by omega⟩), fun i hi => unitVector_apply_ne fun hij => ?_⟩, rfl⟩
        rw [hij] at hi
        exact absurd hi (lt_irrefl _)
  rw [← Nat.card_congr (Equiv.ofBijective c ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end Diagonal

section Linear

/-- The exponents `1, 2, …, m, 0, …, 0`. -/
def linearExponent (m i : ℕ) : ℕ := if i < m then i + 1 else 0

theorem linearExponent_le (m i : ℕ) : linearExponent m i ≤ m := by
  unfold linearExponent
  split_ifs <;> omega

theorem linearExponent_eq {m i j : ℕ} (h : linearExponent m i = linearExponent m j) :
    i = j ∨ m ≤ i ∧ m ≤ j := by
  unfold linearExponent at h
  split_ifs at h <;> omega

/-- The entries `ζ^{e_i}` with `ζ = exp(2πi/p)` and the exponents `1, …, m, 0, …, 0`. -/
def linearEntry (p m : ℕ) {h : ℕ} (i : Fin (h + 1)) : ℍ :=
  Quaternion.coeComplex (Complex.exp (2 * Real.pi * Complex.I / p) ^ linearExponent m i)

theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ)‖ = ‖z‖ := by
  have h1 : ‖(z : ℍ)‖ * ‖(z : ℍ)‖ = ‖z‖ * ‖z‖ := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
    simp only [Quaternion.re_coeComplex, Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex,
      Quaternion.imK_coeComplex]
    ring
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 h1

theorem norm_linearEntry (p m : ℕ) {h : ℕ} (i : Fin (h + 1)) :
    ‖linearEntry p m i‖ = 1 := by
  rw [linearEntry, norm_coeComplex, norm_pow]
  have h1 : 2 * Real.pi * Complex.I / (p : ℂ) = ((2 * Real.pi / p : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem linearEntry_re (p m : ℕ) {h : ℕ} (i : Fin (h + 1)) :
    (linearEntry p m i).re = Real.cos (linearExponent m i * (2 * Real.pi / p)) := by
  rw [linearEntry, Quaternion.re_coeComplex, ← Complex.exp_nat_mul]
  have h1 : (linearExponent m i : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
      ((linearExponent m i * (2 * Real.pi / p) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h1, Complex.exp_ofReal_mul_I_re]

theorem linearEntry_of_le (p : ℕ) {m h : ℕ} {i : Fin (h + 1)} (hi : m ≤ i) :
    linearEntry p m i = 1 := by
  rw [linearEntry, linearExponent, ite_eq_right (not_lt.2 hi), pow_zero]
  exact Quaternion.coeComplex_one

theorem linearEntry_injOn {p m : ℕ} (hp : p = 2 * m + 1) {h : ℕ} {i j : Fin (h + 1)}
    (hij : (linearEntry p m i).re = (linearEntry p m j).re) : i = j ∨ m ≤ i ∧ m ≤ j := by
  rw [linearEntry_re, linearEntry_re] at hij
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hmem : ∀ n : ℕ, n ≤ m → (n : ℝ) * (2 * Real.pi / p) ∈ Set.Icc 0 Real.pi := fun n hn => by
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ hp0]
    have h1 : (2 * n : ℝ) ≤ p := by exact_mod_cast (by omega : 2 * n ≤ p)
    nlinarith [Real.pi_pos]
  have h1 := Real.injOn_cos (hmem _ (linearExponent_le m i)) (hmem _ (linearExponent_le m j)) hij
  have h2 : (2 * Real.pi / p : ℝ) ≠ 0 := by positivity
  have h3 : linearExponent m i = linearExponent m j := by exact_mod_cast mul_right_cancel₀ h2 h1
  exact (linearExponent_eq h3).imp_left fun h => Fin.ext h

theorem linearEntry_pow {p : ℕ} (hp : p ≠ 0) (m : ℕ) {h : ℕ} (i : Fin (h + 1)) :
    linearEntry p m i ^ p = 1 := by
  have h1 : ∀ (z : ℂ) (n : ℕ), (Quaternion.coeComplex z) ^ n = Quaternion.coeComplex (z ^ n) :=
    fun z n => (map_pow Quaternion.ofComplex z n).symm
  rw [linearEntry, h1, ← pow_mul, mul_comm (linearExponent m i) p, pow_mul,
    (Complex.isPrimitiveRoot_exp p hp).pow_eq_one, one_pow]
  exact Quaternion.coeComplex_one

/-- The diagonal matrix of the linear action. -/
def linearMatrix (p m h : ℕ) : unitary (Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ) :=
  diagonalUnitary (linearEntry p m) (norm_linearEntry p m)

theorem orderOf_linearMatrix {p m : ℕ} [Fact p.Prime] (h : ℕ) (hm : 1 ≤ m) :
    orderOf (linearMatrix p m h) = p := by
  have hp := (Fact.out : p.Prime)
  refine orderOf_eq_prime (Subtype.ext ?_) fun h1 => ?_
  · refine (Matrix.diagonal_pow _ p).trans ((congrArg _ (funext fun i => ?_)).trans
      Matrix.diagonal_one)
    exact linearEntry_pow hp.ne_zero m i
  · have h2 := congrArg (fun M => (M : Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ) 0 0)
      (congrArg Subtype.val h1)
    have h3 : linearEntry p m (0 : Fin (h + 1)) = 1 :=
      (Matrix.diagonal_apply_eq _ _).symm.trans (h2.trans (Matrix.one_apply_eq _))
    rw [linearEntry, linearExponent, ite_eq_left (show ((0 : Fin (h + 1)) : ℕ) < m from hm)] at h3
    have h4 : (Complex.exp (2 * Real.pi * Complex.I / p) ^ (((0 : Fin (h + 1)) : ℕ) + 1)) = 1 :=
      Complex.ext (congrArg QuaternionAlgebra.re h3) (congrArg QuaternionAlgebra.imI h3)
    exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt (by simpa using h4)

variable {X : Type u} [TopologicalSpace X]

/-- If an action of a group of odd prime order `p` on `X ∼_p Pʰ(4)`, `h ≥ (p + 1) / 2`, has a fixed
set with exactly `(p + 1) / 2` components, then `P¹` does not vanish on `Ȟ⁴(X; ℤ_p)`. -/
theorem exists_ringPower_ne_zero_of_card {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G]
    [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (hG : Nat.card G = p) (hX : Cech.Finitistic X) {h : ℕ} (hh : (p + 1) / 2 ≤ h)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4)
    (hcard : Nat.card (ConnectedComponents (fixedPoints G X)) = (p + 1) / 2) :
    ∃ x : Cech.CohomologyGroup (ZMod p) X 4,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x) ≠ 0 := by
  have hp' := (Fact.out : p.Prime).two_le
  have hF : (fixedPoints G X).Nonempty := by
    by_contra h0
    have h1 := (finite_components_of_eq_empty (Set.not_nonempty_iff_eq_empty.1 h0) 0).2
    omega
  obtain ⟨a, f, v, h', n', R⟩ := exists_quaternionicRelations hp hG hX hP hF
  refine ⟨a, fun h0 => ?_⟩
  have h1 := R.power
  rw [h0] at h1
  have h2 := (smul_eq_zero.1 h1.symm).resolve_right (generator_pow_ne_zero R.generator hh)
  have h3 := R.card_eq_of_coeff_eq_zero hp h2 hcard.ge
  omega

/-- The fixed set of the cyclic group generated by a unitary matrix `A`, acting on a space
homeomorphic to `ℚPʰ`. -/
theorem fixedPoints_zpowers {h : ℕ} (e : X ≃ₜ QuaternionicProjectiveSpace h)
    (A : unitary (Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ)) :
    letI := e.toEquiv.mulAction (Subgroup.zpowers A)
    fixedPoints (Subgroup.zpowers A) X = {x : X | A • e x = e x} := by
  let _ := e.toEquiv.mulAction (Subgroup.zpowers A)
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · have h1 := congrArg e (hx ⟨A, Subgroup.mem_zpowers _⟩)
    exact (e.apply_symm_apply _).symm.trans h1
  · rintro hx ⟨g, hg⟩
    have h1 : g ∈ stabilizer (unitary (Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ)) (e x) :=
      (Subgroup.zpowers_le.2 hx) hg
    exact (congrArg e.symm h1).trans (e.symm_apply_apply x)

/-- The transported action of the cyclic group generated by `A` is continuous. -/
theorem continuousConstSMul_zpowers {h : ℕ} (e : X ≃ₜ QuaternionicProjectiveSpace h)
    (A : unitary (Matrix (Fin (h + 1)) (Fin (h + 1)) ℍ)) :
    @ContinuousConstSMul (Subgroup.zpowers A) X _
      (e.toEquiv.mulAction (Subgroup.zpowers A)).toSMul :=
  let _ := e.toEquiv.mulAction (Subgroup.zpowers A)
  { continuous_const_smul := by
      rintro ⟨g, hg⟩
      have h1 : Continuous fun y : QuaternionicProjectiveSpace h => g • y := continuous_const_smul g
      exact e.symm.continuous.comp (h1.comp e.continuous) }

/-- **`P¹` does not vanish on `Ȟ⁴(ℚPʰ; ℤ_p)`** if `p` is odd and `h ≥ (p + 1) / 2`: the linear
action has `(p + 1) / 2` components, which is less than the total rank `h + 1`, and the relations
between the components and `P¹` exclude `P¹ = 0`. The cohomology ring enters as the hypothesis
`X ∼_p Pʰ(4)` of the theorems in which the statement is used. -/
theorem exists_ringPower_ne_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {h : ℕ}
    (hh : (p + 1) / 2 ≤ h) (e : X ≃ₜ QuaternionicProjectiveSpace h)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4) :
    ∃ x : Cech.CohomologyGroup (ZMod p) X 4,
      Cech.ringPower 1 (DirectSum.of (Cech.CohomologyGroup (ZMod p) X) 4 x) ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := (Fact.out : p.Prime).odd_of_ne_two hp
  have hm1 : 1 ≤ m := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hm2 : (p + 1) / 2 = m + 1 := by omega
  have : CompactSpace X := e.symm.compactSpace
  have : T2Space X := e.symm.t2Space
  let _ := e.toEquiv.mulAction (Subgroup.zpowers (linearMatrix p m h))
  have := continuousConstSMul_zpowers e (linearMatrix p m h)
  refine exists_ringPower_ne_zero_of_card (G := Subgroup.zpowers (linearMatrix p m h)) hp
    ((Nat.card_zpowers _).trans (orderOf_linearMatrix h hm1)) (Cech.finitistic_of_compactSpace) hh
      hP ?_
  rw [fixedPoints_zpowers e (linearMatrix p m h), hm2]
  exact card_components_diagonal _ _ e (by omega) (fun i hi => linearEntry_of_le p hi)
    fun i j hij => linearEntry_injOn hm hij

/-- **The number of components of the fixed set for `X = ℚPʰ`** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.3.4, p. 385): every action of a group of odd prime order `p` has
at most `(p + 1) / 2` components of the fixed set. -/
theorem card_components_le_of_homeomorph {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {G : Type} [Group G]
    [MulAction G X] [ContinuousConstSMul G X] (hG : Nat.card G = p) {h : ℕ}
    (e : X ≃ₜ QuaternionicProjectiveSpace h)
    (hP : Cech.IsCohomologyProjectiveSpace (ZMod p) X h 4) :
    Finite (ConnectedComponents (fixedPoints G X)) ∧
      Nat.card (ConnectedComponents (fixedPoints G X)) ≤ (p + 1) / 2 := by
  have : CompactSpace X := e.symm.compactSpace
  have : T2Space X := e.symm.t2Space
  rcases Nat.lt_or_ge h ((p + 1) / 2) with hh | hh
  · obtain ⟨h1, h2⟩ := card_components_le_succ (G := G) hp hG Cech.finitistic_of_compactSpace hP
    exact ⟨h1, h2.trans hh⟩
  · exact card_components_le hp hG Cech.finitistic_of_compactSpace hP
      (Or.inr (exists_ringPower_ne_zero hp hh e hP))

end Linear

end TopComb.CechBorel
