module

public import TopComb.BorsukUlam
public import TopComb.Connectivity.Bridge
public import TopComb.Dimension.Sphere
public import TopComb.LensSpace.WeightSphere
public import TopComb.Volovikov.FreeRepresentation
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Equally spaced points of a great circle with equal values

Let `f : S^m → ℝ^d` be continuous and let `p` be a prime. If `m` is large enough, then there are
`p` equally spaced points of a great circle of `S^m` at which `f` takes the same value.

* `exists_isEquallySpaced_of_odd`: for odd `p` it suffices that `d (p - 1) / 2 + 1 ≤ m`. For `p = 3`
  this is the bound `d + 1 ≤ m` of C.-T. Yang, *On maps from spheres to euclidean spaces*, Amer. J.
  Math. 79 (1957), 725–732.
* `exists_isEquallySpaced_two`: for `p = 2` it suffices that `m ≥ 1` and `d ≤ m`. This is the
  Borsuk–Ulam theorem.
* `exists_isEquallySpaced`: for every prime `p` it suffices that `d (p - 1) + 1 ≤ m`. The form with
  spherical distances, `exists_greatCircle_angle_le`, is Theorem 3.6 of P. Soberón, S. Zerbib,
  *Improved Tverberg theorems for certain families of polytopes* (arXiv:2404.11533).

## The proof for odd primes

Extend `f` to a continuous map `F : ℝ^{m+1} → ℝ^d`. The group `ℤ/p` acts on the unit sphere
`S^{2m+1}` of `ℂ^{m+1}` by multiplication with the `p`-th roots of unity `ω^j`. Consider the map
`testMap` that sends `z` to the pair of

* the tuple `(F (√2 Re (ω^j z)))_j` minus its mean, a point of the space `balanced p d` of all
  `w : ℤ/p → ℝ^d` with `∑_j w_j = 0`;
* the complex number `∑_k z_k²`.

It is equivariant for the representation `circleRep`, which shifts the tuples and acts on `ℂ` by the
character `ω²`. As `p` is an odd prime, this representation is free away from `0`. Its real
dimension is `d (p - 1) + 2`, and `S^{2m+1}` is `2m`-connected, so by Dold's theorem
(`TopComb.exists_eq_zero_of_freeRepresentation`) the map has a zero `z` if `d (p - 1) + 2 ≤ 2m + 1`.
The condition `∑_k z_k² = 0` says that the real part and the imaginary part of `z` are orthogonal
and of the same length `1/√2`. So the points `√2 Re (ω^j z)` lie on the unit sphere, are equally
spaced on a great circle, and have the same value under `f`.
-/

@[expose] public section

noncomputable section

open Finset Module Metric Real
open scoped InnerProductSpace

namespace TopComb.PolytopeTverberg

open Examples

/-! ### Equally spaced points -/

/-- The points `x 0, …, x (p - 1)` of the unit sphere `S^m` are equally spaced on a great circle:
there are orthogonal unit vectors `u` and `v` with `x j = cos (2 π j / p) u + sin (2 π j / p) v`. -/
def IsEquallySpaced {p m : ℕ} (x : Fin p → Sphere m) : Prop :=
  ∃ u v : Sphere m, ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ = 0 ∧
    ∀ j, (x j : EuclideanSpace ℝ (Fin (m + 1))) =
      cos (2 * π * (j : ℕ) / p) • (u : EuclideanSpace ℝ (Fin (m + 1))) +
        sin (2 * π * (j : ℕ) / p) • (v : EuclideanSpace ℝ (Fin (m + 1)))

/-- Equally spaced points lie in a plane through the origin, that is, on a great circle. -/
theorem IsEquallySpaced.exists_plane {p m : ℕ} {x : Fin p → Sphere m} (hx : IsEquallySpaced x) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))), finrank ℝ W = 2 ∧
      ∀ j, (x j : EuclideanSpace ℝ (Fin (m + 1))) ∈ W := by
  obtain ⟨u, v, huv, hx⟩ := hx
  have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere v
  have ho : Orthonormal ℝ ![(u : EuclideanSpace ℝ (Fin (m + 1))), v] := by
    rw [orthonormal_vecCons_iff]
    simp [hu, hv, huv]
  refine ⟨Submodule.span ℝ (Set.range ![(u : EuclideanSpace ℝ (Fin (m + 1))), v]), ?_, fun j => ?_⟩
  · simpa using finrank_span_eq_card ho.linearIndependent
  · rw [hx j]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- `cos t ≤ cos a` if `t` lies between `a` and `2 π - a`. -/
private theorem cos_le_cos_of_mem {a t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ 2 * π - a) :
    cos t ≤ cos a := by
  rcases le_total t π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi ha h h1
  · rw [← cos_two_pi_sub t]
    exact cos_le_cos_of_nonneg_of_le_pi ha (by linarith) (by linarith)

/-- The spherical distance of two of `p` equally spaced points is at least `2 π / p`. -/
theorem IsEquallySpaced.le_angle {p m : ℕ} {x : Fin p → Sphere m} (hx : IsEquallySpaced x)
    {i j : Fin p} (hij : i ≠ j) :
    2 * π / p ≤ InnerProductGeometry.angle (x i : EuclideanSpace ℝ (Fin (m + 1))) (x j) := by
  wlog hlt : j < i generalizing i j
  · rw [InnerProductGeometry.angle_comm]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij)
  obtain ⟨u, v, huv, hx⟩ := hx
  have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere v
  have hin : ⟪(x i : EuclideanSpace ℝ (Fin (m + 1))), x j⟫_ℝ =
      cos (2 * π * (i : ℕ) / p - 2 * π * (j : ℕ) / p) := by
    rw [hx i, hx j, cos_sub]
    simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huv,
      real_inner_comm, hu, hv]
    ring
  have hlt' : (j : ℕ) + 1 ≤ i := hlt
  have hip : (i : ℕ) + 1 ≤ p := i.2
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast hlt'
  have h2 : ((i : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hip
  have h3 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) < p := by linarith
  have h4 : (2 : ℝ) ≤ p := by linarith
  have hsub : 2 * π * (i : ℕ) / p - 2 * π * (j : ℕ) / p =
      2 * π / p * ((i : ℕ) - (j : ℕ) : ℝ) := by ring
  have h5 : 2 * π / p * p = 2 * π := by field_simp
  have h6 : 0 ≤ 2 * π / p := by positivity
  rw [InnerProductGeometry.angle, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, div_one,
    hin, hsub]
  have h7 : 2 * π / p ≤ π := by
    rw [div_le_iff₀ hp]
    nlinarith [pi_pos]
  calc 2 * π / p = arccos (cos (2 * π / p)) := (arccos_cos h6 h7).symm
    _ ≤ _ := arccos_le_arccos (cos_le_cos_of_mem h6 (by nlinarith) (by nlinarith))

/-! ### The representation -/

/-- The tuples `w : ℤ/p → ℝ^d` with `∑_j w_j = 0`. -/
def balanced (p d : ℕ) [NeZero p] : Submodule ℝ (ZMod p → Fin d → ℝ) :=
  LinearMap.ker (∑ j, LinearMap.proj j)

variable {p d m : ℕ} [NeZero p]

theorem mem_balanced {w : ZMod p → Fin d → ℝ} : w ∈ balanced p d ↔ ∑ j, w j = 0 := by
  simp [balanced]

theorem finrank_balanced (p d : ℕ) [NeZero p] : finrank ℝ (balanced p d) = d * (p - 1) := by
  have hs : Function.Surjective (∑ j, LinearMap.proj j : (ZMod p → Fin d → ℝ) →ₗ[ℝ] _) := by
    intro y
    refine ⟨Pi.single 0 y, ?_⟩
    simp
  have h := LinearMap.finrank_range_add_finrank_ker
    (∑ j, LinearMap.proj j : (ZMod p → Fin d → ℝ) →ₗ[ℝ] _)
  rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
  simp only [Module.finrank_pi_fintype, Module.finrank_self, sum_const, card_univ, ZMod.card,
    Fintype.card_fin, smul_eq_mul, mul_one] at h
  change d + finrank ℝ (balanced p d) = p * d at h
  rw [Nat.mul_sub, mul_one, mul_comm d p]
  omega

theorem sum_shift {M : Type*} [AddCommMonoid M] (w : ZMod p → M) (a : ZMod p) :
    ∑ j, w (j + a) = ∑ j, w j :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- The action of `ℤ/p` on `balanced p d × ℂ` by the shift of the tuples and by the character
`ω²`. -/
def circleRep (p d : ℕ) [NeZero p] :
    Representation ℝ (Multiplicative (ZMod p)) (balanced p d × ℂ) where
  toFun a :=
    { toFun v := (⟨fun j => v.1.1 (j + a.toAdd), by
          exact mem_balanced.2 ((sum_shift v.1.1 a.toAdd).trans (mem_balanced.1 v.1.2))⟩,
        ZMod.toCircle (2 * a.toAdd) * v.2)
      map_add' v w := by ext <;> simp [mul_add]
      map_smul' c v := by ext <;> simp [mul_left_comm] }
  map_one' := LinearMap.ext fun v => Prod.ext (Subtype.ext (funext fun j => by simp)) (by simp)
  map_mul' a b := LinearMap.ext fun v => Prod.ext
    (Subtype.ext (funext fun j => by simp [add_assoc]))
    (by simp [mul_add, AddChar.map_add_eq_mul, mul_assoc])

theorem circleRep_fst (a : Multiplicative (ZMod p)) (v : balanced p d × ℂ) (j : ZMod p) :
    (circleRep p d a v).1.1 j = v.1.1 (j + a.toAdd) := rfl

theorem circleRep_snd (a : Multiplicative (ZMod p)) (v : balanced p d × ℂ) :
    (circleRep p d a v).2 = ZMod.toCircle (2 * a.toAdd) * v.2 := rfl

/-- For an odd prime `p` the action on `balanced p d × ℂ` is free away from `0`. -/
theorem circleRep_free (hp : p.Prime) (hp2 : p ≠ 2) (a : Multiplicative (ZMod p))
    (v : balanced p d × ℂ) (hv : v ≠ 0) (h : circleRep p d a v = v) : a = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra ha
  have ha' : a.toAdd ≠ 0 := fun h0 => ha (Multiplicative.toAdd.injective h0)
  apply hv
  have h1 : v.1 = 0 := by
    have hshift : ∀ j, v.1.1 (j + a.toAdd) = v.1.1 j := fun j => by
      rw [← circleRep_fst, h]
    have hmul : ∀ n : ℕ, v.1.1 (n * a.toAdd) = v.1.1 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hshift, ih]
    have hconst : ∀ j, v.1.1 j = v.1.1 0 := fun j => by
      have h2 := hmul (j * (a.toAdd)⁻¹).val
      rwa [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ ha', mul_one] at h2
    have hsum := mem_balanced.1 v.1.2
    rw [sum_congr rfl fun j _ => hconst j, sum_const, card_univ, ZMod.card] at hsum
    have h0 : v.1.1 0 = 0 := (smul_eq_zero.1 hsum).resolve_left hp.ne_zero
    exact Subtype.ext (funext fun j => (hconst j).trans h0)
  have h2 : v.2 = 0 := by
    have h3 := congrArg Prod.snd h
    rw [circleRep_snd] at h3
    by_contra hv2
    have h4 : (ZMod.toCircle (2 * a.toAdd) : ℂ) = 1 :=
      mul_right_cancel₀ hv2 (h3.trans (one_mul _).symm)
    have h5 : ZMod.toCircle (2 * a.toAdd) = ZMod.toCircle (0 : ZMod p) := by
      rw [AddChar.map_zero_eq_one]
      exact Circle.ext h4
    have h6 := ZMod.injective_toCircle h5
    have h7 : (2 : ZMod p) ≠ 0 := by
      intro h8
      have h9 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h8
      rw [ZMod.natCast_eq_zero_iff] at h9
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h9)
    exact (mul_ne_zero h7 ha') h6
  exact Prod.ext h1 h2

/-! ### The test map -/

/-- The unit sphere of `ℂ^{m+1}` with the action of `ℤ/p` by multiplication with `ω`. -/
abbrev RootSphere (p m : ℕ) : Type := WeightSphere p (fun _ : Fin (m + 1) => (1 : ZMod p))

/-- The point `√2 Re (ω^j z)` of `ℝ^{m+1}`. -/
def realPoint (j : ZMod p) (z : RootSphere p m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i => √2 * (ZMod.toCircle j * z.coord i : ℂ).re

omit [NeZero p] in
theorem continuous_coord_apply (i : Fin (m + 1)) :
    Continuous fun z : RootSphere p m => z.coord i :=
  (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin (m + 1)) →L[ℂ] ℂ).continuous.comp
    WeightSphere.continuous_coord

theorem continuous_realPoint (j : ZMod p) :
    Continuous (realPoint j : RootSphere p m → EuclideanSpace ℝ (Fin (m + 1))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  exact continuous_const.mul
    (Complex.continuous_re.comp (continuous_const.mul (continuous_coord_apply i)))

theorem realPoint_smul (a : Multiplicative (ZMod p)) (j : ZMod p) (z : RootSphere p m) :
    realPoint j (a • z) = realPoint (j + a.toAdd) z := by
  ext i
  simp only [realPoint, WeightSphere.coord_smul, one_mul, AddChar.map_add_eq_mul, Circle.coe_mul,
    mul_assoc]

/-- The values of `F` at the points `√2 Re (ω^j z)` minus their mean, and the number `∑ z_k²`. -/
def testMap (F : EuclideanSpace ℝ (Fin (m + 1)) → Fin d → ℝ) (z : RootSphere p m) :
    balanced p d × ℂ :=
  (⟨fun j => F (realPoint j z) - (p : ℝ)⁻¹ • ∑ k, F (realPoint k z), by
    have hp : (p : ℝ) ≠ 0 := NeZero.ne _
    rw [mem_balanced, sum_sub_distrib, sum_const, card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_inv_cancel₀ hp, one_smul, sub_self]⟩, ∑ i, z.coord i ^ 2)

theorem continuous_testMap {F : EuclideanSpace ℝ (Fin (m + 1)) → Fin d → ℝ} (hF : Continuous F) :
    Continuous (testMap F : RootSphere p m → balanced p d × ℂ) := by
  have h1 : ∀ j, Continuous fun z : RootSphere p m => F (realPoint j z) :=
    fun j => hF.comp (continuous_realPoint j)
  have h2 : Continuous fun z : RootSphere p m => ∑ k, F (realPoint k z) :=
    continuous_finsetSum _ fun k _ => h1 k
  refine .prodMk (.subtype_mk (continuous_pi fun j => ?_) _) ?_
  · exact (h1 j).sub (h2.const_smul (p : ℝ)⁻¹)
  · exact continuous_finsetSum _ fun i _ => (continuous_coord_apply i).pow 2

theorem testMap_smul (F : EuclideanSpace ℝ (Fin (m + 1)) → Fin d → ℝ)
    (a : Multiplicative (ZMod p)) (z : RootSphere p m) :
    testMap F (a • z) = circleRep p d a (testMap F z) := by
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) ?_
  · rw [circleRep_fst]
    simp only [testMap, realPoint_smul]
    rw [sum_shift fun k => F (realPoint k z)]
  · rw [circleRep_snd]
    simp only [testMap, WeightSphere.coord_smul, one_mul, mul_pow, ← mul_sum]
    rw [two_mul, AddChar.map_add_eq_mul, Circle.coe_mul, sq]

/-! ### The main theorems -/

/-- A point `z` of the unit sphere of `ℂ^{m+1}` with `∑ z_k² = 0` gives orthogonal unit vectors
`u = √2 Re z` and `v = - √2 Im z`. -/
private theorem exists_orthonormal_of_sum_sq_eq_zero (z : RootSphere p m)
    (hz : ∑ i, z.coord i ^ 2 = 0) :
    ∃ u v : Sphere m, ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ = 0 ∧
      ∀ j : ℕ, realPoint (j : ZMod p) z =
        cos (2 * π * j / p) • (u : EuclideanSpace ℝ (Fin (m + 1))) +
          sin (2 * π * j / p) • (v : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hre : ∑ i, (z.coord i).re ^ 2 - ∑ i, (z.coord i).im ^ 2 = 0 := by
    have := congrArg Complex.re hz
    simpa [sq, sum_sub_distrib] using this
  have him : ∑ i, (z.coord i).re * (z.coord i).im = 0 := by
    have h := congrArg Complex.im hz
    simp only [sq, Complex.im_sum, Complex.mul_im, Complex.zero_im] at h
    have h2 : ∑ i, ((z.coord i).re * (z.coord i).im + (z.coord i).im * (z.coord i).re) =
        2 * ∑ i, (z.coord i).re * (z.coord i).im := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hno : ∑ i, (z.coord i).re ^ 2 + ∑ i, (z.coord i).im ^ 2 = 1 := by
    have h := z.norm_coord
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow] at h
    rw [← h, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  refine ⟨⟨WithLp.toLp 2 fun i => √2 * (z.coord i).re, ?_⟩,
    ⟨WithLp.toLp 2 fun i => -(√2 * (z.coord i).im), ?_⟩, ?_, fun j => ?_⟩
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [norm_eq_abs, sq_abs, mul_pow, h2, ← mul_sum]
    linarith
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [norm_eq_abs, sq_abs, neg_sq, mul_pow, h2, ← mul_sum]
    linarith
  · simp only [PiLp.inner_apply]
    calc ∑ i, ⟪√2 * (z.coord i).re, -(√2 * (z.coord i).im)⟫_ℝ
        = -(√2 ^ 2) * ∑ i, (z.coord i).re * (z.coord i).im := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp only [RCLike.inner_apply, conj_trivial]
          ring
      _ = 0 := by rw [him, mul_zero]
  · ext i
    have he : ((ZMod.toCircle (j : ZMod p) : Circle) : ℂ) =
        cos (2 * π * j / p) + sin (2 * π * j / p) * Complex.I := by
      rw [ZMod.toCircle_natCast, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
      congr 1
      push_cast
      ring
    simp only [realPoint, he, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    ring

/-- **Equal values on equally spaced points of a great circle.** Let `p` be an odd prime and let
`f : S^m → ℝ^d` be continuous with `m ≥ d (p - 1) / 2 + 1`. Then there are `p` equally spaced points
of a great circle of `S^m` at which `f` takes the same value. This is Theorem 3.6 of
arXiv:2404.11533 with about half of the dimension `d (p - 1) + 1` stated there. For `p = 3` the
bound is `m ≥ d + 1`, as in a theorem of C.-T. Yang (Amer. J. Math. 79 (1957), 725–732). -/
theorem exists_isEquallySpaced_of_odd {p d m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : d * (p - 1) / 2 + 1 ≤ m) {f : Sphere m → Fin d → ℝ} (hf : Continuous f) :
    ∃ x : Fin p → Sphere m, IsEquallySpaced x ∧ ∀ i j, f (x i) = f (x j) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hcl := isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ε := 1)
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' hcl.isClosedEmbedding_subtypeVal ⟨f, hf⟩
  have hF' : ∀ x : Sphere m, F x = f x := fun x => congrFun hF x
  have hdim : finrank ℝ (balanced p d × ℂ) ≤ 2 * m + 1 := by
    rw [finrank_prod, finrank_balanced, Complex.finrank_real_complex]
    omega
  have hconn : TopologicalSpace.IsNConnected (2 * m) (RootSphere p m) := by
    refine isConnBelow_succ_iff_isNConnected'.1
      (isConnBelow_sphere_of_finrank (V := EuclideanSpace ℂ (Fin (m + 1))) ?_)
    rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
    omega
  obtain ⟨z, hz⟩ := exists_eq_zero_of_freeRepresentation (circleRep p d) (circleRep_free hp hp2)
    hdim hconn (continuous_testMap F.continuous) (testMap_smul F)
  obtain ⟨u, v, huv, hpt⟩ := exists_orthonormal_of_sum_sq_eq_zero z (congrArg Prod.snd hz)
  have hval : ∀ j, F (realPoint j z) = (p : ℝ)⁻¹ • ∑ k, F (realPoint k z) := fun j =>
    sub_eq_zero.1 (congrFun (congrArg Subtype.val (congrArg Prod.fst hz)) j)
  have hu : ‖(u : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere u
  have hv : ‖(v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere v
  have hmem : ∀ j : ℕ,
      realPoint (j : ZMod p) z ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    intro j
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, hpt j,
      norm_add_sq_real, norm_smul, norm_smul, hu, hv, inner_smul_left, inner_smul_right, huv]
    simp [cos_sq_add_sin_sq]
  refine ⟨fun j => ⟨realPoint ((j : ℕ) : ZMod p) z, hmem j⟩, ⟨u, v, huv, fun j => hpt j⟩,
    fun i j => ?_⟩
  rw [← hF', ← hF']
  exact (hval _).trans (hval _).symm

/-- **The case `p = 2`.** If `1 ≤ m` and `d ≤ m`, then a continuous map `f : S^m → ℝ^d` takes the
same value at two antipodal points, by the Borsuk–Ulam theorem. -/
theorem exists_isEquallySpaced_two {d m : ℕ} (hm : 1 ≤ m) (hd : d ≤ m)
    {f : Sphere m → Fin d → ℝ} (hf : Continuous f) :
    ∃ x : Fin 2 → Sphere m, IsEquallySpaced x ∧ ∀ i j, f (x i) = f (x j) := by
  obtain ⟨u, hu⟩ := BorsukUlam.exists_antipodal_eq hd hf
  obtain ⟨v, hv, huv⟩ : ∃ v : EuclideanSpace ℝ (Fin (m + 1)), ‖v‖ = 1 ∧
      ⟪(u : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ = 0 := by
    have hlt : finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin (m + 1)))) <
        finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
      rw [finrank_euclideanSpace_fin, finrank_span_singleton (ne_zero_of_mem_unit_sphere u)]
      omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := (ℝ ∙ (u : EuclideanSpace ℝ (Fin (m + 1))))ᗮ) (fun h => by
        rw [Submodule.orthogonal_eq_bot_iff] at h
        rw [h, finrank_top] at hlt
        exact hlt.false)
    refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm (𝕜 := ℝ) hw0, ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.1 hw, mul_zero]
  refine ⟨![u, -u], ⟨u, ⟨v, by simpa using hv⟩, huv, fun j => ?_⟩, fun i j => ?_⟩
  · fin_cases j
    · simp
    · have h : 2 * π / 2 = π := by ring
      simp [h]
  · fin_cases i <;> fin_cases j <;> simp [hu]

/-- **Equal values on equally spaced points of a great circle**, for every prime `p` and
`m ≥ d (p - 1) + 1` (Theorem 3.6 of arXiv:2404.11533, for equally spaced points). -/
theorem exists_isEquallySpaced {p d m : ℕ} (hp : p.Prime) (hm : d * (p - 1) + 1 ≤ m)
    {f : Sphere m → Fin d → ℝ} (hf : Continuous f) :
    ∃ x : Fin p → Sphere m, IsEquallySpaced x ∧ ∀ i j, f (x i) = f (x j) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact exists_isEquallySpaced_two (by omega) (by omega) hf
  · exact exists_isEquallySpaced_of_odd hp hp2 (by omega) hf

/-- **Theorem 3.6 of arXiv:2404.11533.** Let `p` be a prime and let `f : S^m → ℝ^d` be continuous
with `m ≥ d (p - 1) + 1`. Then there are `p` points of a great circle of `S^m` with pairwise
spherical distance at least `2 π / p` and with the same value under `f`. -/
theorem exists_greatCircle_angle_le {p d m : ℕ} (hp : p.Prime) (hm : d * (p - 1) + 1 ≤ m)
    {f : Sphere m → Fin d → ℝ} (hf : Continuous f) :
    ∃ x : Fin p → Sphere m,
      (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))), finrank ℝ W = 2 ∧
        ∀ j, (x j : EuclideanSpace ℝ (Fin (m + 1))) ∈ W) ∧
      (∀ i j, i ≠ j →
        2 * π / p ≤ InnerProductGeometry.angle (x i : EuclideanSpace ℝ (Fin (m + 1))) (x j)) ∧
      ∀ i j, f (x i) = f (x j) := by
  obtain ⟨x, hx, hfx⟩ := exists_isEquallySpaced hp hm hf
  exact ⟨x, hx.exists_plane, fun _ _ h => hx.le_angle h, hfx⟩

end TopComb.PolytopeTverberg
