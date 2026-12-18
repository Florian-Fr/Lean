module

public import IntersectionPatterns.ScrewWindows
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fibre simplex of the solid torus

For `t = 2p + e + 2` with `e ∈ {0, 1}` (the parity of `t`), the fibre of the solid torus
`K ≅ B^{t-2} × S¹` of Example 4.9 of arXiv:1607.01003 is modelled on a simplex with
`M = t - 1 = 2p + e + 1` vertices in `ℂ^p × ℝ^e`: the vertex of an integer `j` is
`(e^{2πi (k+1) j / M})_{k < p}`, together with `(-1)^j` if `e = 1`. These are the discrete Fourier
coordinates of the `M`-th roots of unity, so the vertices are affinely independent
(`affineIndependent_bv`) and their barycentre is the origin. The rotations `rot s` turn the `k`-th
complex coordinate by the angle `2π (k+1) s / M`. If `e = 0` or `n` is even, `rot (n q)` permutes
the vertices (`vtxPt_add_mul`), hence preserves the simplex `B` and commutes with the radial
homeomorphism `fibHomeo` from `B` onto the closed unit ball (sup norm).
-/

@[expose] public section

noncomputable section

open Complex Set Finset Metric

open scoped Pointwise

namespace IntersectionPatterns

namespace SolidTorus

variable (p e : ℕ)

instance : NeZero (2 * p + e + 1) := ⟨by omega⟩

/-- The fibre model `ℂ^p × ℝ^e`, with the sup norm. -/
abbrev Fib := (Fin p → ℂ) × (Fin e → ℝ)

/-- The angle `2π (k + 1) u / (2p + e + 1)`. -/
def ang (k : Fin p) (u : ℝ) : ℝ := 2 * Real.pi * ((k : ℝ) + 1) * u / (2 * p + e + 1)

/-- The phase `e^{2πi (k + 1) u / (2p + e + 1)}`. -/
def phase (k : Fin p) (u : ℝ) : ℂ := exp ((ang p e k u : ℂ) * I)

variable {p e}

theorem norm_phase (k : Fin p) (u : ℝ) : ‖phase p e k u‖ = 1 := norm_exp_ofReal_mul_I _

theorem phase_add (k : Fin p) (u v : ℝ) : phase p e k (u + v) = phase p e k u * phase p e k v := by
  rw [phase, phase, phase, ← exp_add]
  congr 1
  simp only [ang]
  push_cast
  ring

theorem phase_zero (k : Fin p) : phase p e k 0 = 1 := by simp [phase, ang]

theorem phase_period (k : Fin p) (u : ℝ) : phase p e k (u + (2 * p + e + 1)) = phase p e k u := by
  rw [phase_add]
  have : phase p e k (2 * p + e + 1) = 1 := by
    rw [phase, ← exp_nat_mul_two_pi_mul_I ((k : ℕ) + 1)]
    congr 1
    simp only [ang]
    have : (2 * (p : ℂ) + e + 1) ≠ 0 := by
      have : (2 * (p : ℝ) + e + 1) ≠ 0 := by positivity
      exact_mod_cast this
    push_cast
    field_simp
  rw [this, mul_one]

theorem continuous_phase (k : Fin p) : Continuous (phase p e k) := by
  unfold phase ang
  fun_prop

variable (p e) in
/-- The fibre vertex of the integer `j`. -/
def vtxPt (j : ℤ) : Fib p e := (fun k => phase p e k j, fun _ => (-1 : ℝ) ^ j)

variable (p e) in
/-- The rotation by `s`: the `k`-th complex coordinate is multiplied by `phase p e k s`. -/
def rot (s : ℝ) : Fib p e →ₗ[ℝ] Fib p e where
  toFun w := (fun k => phase p e k s * w.1 k, w.2)
  map_add' w w' := by
    refine Prod.ext (funext fun k => ?_) rfl
    simp [mul_add]
  map_smul' c w := by
    refine Prod.ext (funext fun k => ?_) rfl
    simp only [Prod.smul_fst, Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
    ring

@[simp]
theorem rot_apply (s : ℝ) (w : Fib p e) : rot p e s w = (fun k => phase p e k s * w.1 k, w.2) := rfl

theorem rot_add (s s' : ℝ) (w : Fib p e) : rot p e (s + s') w = rot p e s (rot p e s' w) := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [phase_add, mul_assoc]

theorem rot_zero (w : Fib p e) : rot p e 0 w = w := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [phase_zero]

theorem rot_neg_rot (s : ℝ) (w : Fib p e) : rot p e (-s) (rot p e s w) = w := by
  rw [← rot_add, neg_add_cancel, rot_zero]

theorem rot_rot_neg (s : ℝ) (w : Fib p e) : rot p e s (rot p e (-s) w) = w := by
  rw [← rot_add, add_neg_cancel, rot_zero]

theorem norm_rot_le (s : ℝ) (w : Fib p e) : ‖rot p e s w‖ ≤ ‖w‖ := by
  rw [norm_prod_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun k => ?_, norm_snd_le w⟩
  simp only [rot_apply, norm_mul, norm_phase, one_mul]
  exact (norm_le_pi_norm w.1 k).trans (norm_fst_le w)

theorem norm_rot (s : ℝ) (w : Fib p e) : ‖rot p e s w‖ = ‖w‖ := by
  refine le_antisymm (norm_rot_le s w) ?_
  calc ‖w‖ = ‖rot p e (-s) (rot p e s w)‖ := by rw [rot_neg_rot]
    _ ≤ ‖rot p e s w‖ := norm_rot_le _ _

theorem continuous_rot : Continuous fun q : ℝ × Fib p e => rot p e q.1 q.2 := by
  simp only [rot_apply]
  refine Continuous.prodMk (continuous_pi fun k => ?_) (continuous_snd.comp continuous_snd)
  exact ((continuous_phase k).comp continuous_fst).mul
    ((continuous_apply k).comp (continuous_fst.comp continuous_snd))

theorem rot_vtxPt (s : ℝ) (j : ℤ) :
    rot p e s (vtxPt p e j) = (fun k => phase p e k (j + s), fun _ => (-1 : ℝ) ^ j) := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [vtxPt, phase_add, mul_comm]

/-- If `e = 0` or `n` is even, the rotation by `n q` carries the vertex of `j` to the vertex of
`j + n q`. -/
theorem vtxPt_add_mul {n : ℕ} (hn : e = 0 ∨ Even n) (j q : ℤ) :
    vtxPt p e (j + n * q) = rot p e (n * q) (vtxPt p e j) := by
  rw [rot_vtxPt]
  refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · simp [vtxPt]
  · rcases hn with rfl | hn
    · exact i.elim0
    have he : Even ((n : ℤ) * q) := ((Int.even_natCast n).mpr hn).mul_right q
    simp only [vtxPt]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), he.neg_one_zpow, mul_one]

variable [Fact (e ≤ 1)]

theorem vtxPt_add_period (j : ℤ) : vtxPt p e (j + (2 * p + e + 1)) = vtxPt p e j := by
  refine Prod.ext (funext fun k => ?_) (funext fun i => ?_)
  · simp only [vtxPt]
    push_cast
    exact phase_period k j
  · have he1 : e = 1 := by have := i.isLt; have := (Fact.out : e ≤ 1); omega
    have he : Even ((2 * p + e + 1 : ℤ)) := ⟨p + 1, by rw [he1]; ring⟩
    simp only [vtxPt]
    rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), he.neg_one_zpow, mul_one]

theorem vtxPt_add_mul_period (j q : ℤ) : vtxPt p e (j + (2 * p + e + 1) * q) = vtxPt p e j := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [mul_add, mul_one, ← add_assoc, vtxPt_add_period, ih]
  | pred q ih =>
    rw [← ih, show j + (2 * p + e + 1) * (-(q : ℤ)) =
      (j + (2 * p + e + 1) * (-(q : ℤ) - 1)) + (2 * p + e + 1)
      by ring, vtxPt_add_period]

variable (p e) in
/-- The fibre vertices indexed by residues modulo `2p + e + 1`. -/
def bv (i : ZMod (2 * p + e + 1)) : Fib p e := vtxPt p e (i.val : ℤ)

theorem vtxPt_eq_bv (j : ℤ) : vtxPt p e j = bv p e (j : ZMod (2 * p + e + 1)) := by
  rw [bv, ZMod.val_intCast]
  conv_lhs => rw [← Int.emod_add_mul_ediv j (2 * p + e + 1)]
  push_cast
  exact vtxPt_add_mul_period _ _

theorem range_bv : range (bv p e) = range (vtxPt p e) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, (vtxPt_eq_bv j).symm⟩

variable (p e) in
/-- The primitive root of unity `e^{2πi / (2p + e + 1)}`. -/
def zeta : ℂ := exp (2 * Real.pi * I / ((2 * p + e + 1 : ℕ) : ℂ))

omit [Fact (e ≤ 1)] in
theorem isPrimitiveRoot_zeta : IsPrimitiveRoot (zeta p e) (2 * p + e + 1) :=
  Complex.isPrimitiveRoot_exp _ (by omega)

omit [Fact (e ≤ 1)] in
theorem two_mul_add_two_ne_zero : ((2 * p + e + 1 : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (by omega : 2 * p + e + 1 ≠ 0)

omit [Fact (e ≤ 1)] in
theorem phase_natCast (k : Fin p) (i : ℕ) : phase p e k i = zeta p e ^ (((k : ℕ) + 1) * i) := by
  have h := two_mul_add_two_ne_zero (p := p) (e := e)
  rw [zeta, ← exp_nat_mul]
  unfold phase ang
  congr 1
  push_cast at h ⊢
  field_simp

omit [Fact (e ≤ 1)] in
theorem zeta_pow_half (he : e = 1) : zeta p e ^ (p + 1) = -1 := by
  subst he
  rw [zeta, ← exp_nat_mul, ← exp_pi_mul_I,
    show ((2 * p + 1 + 1 : ℕ) : ℂ) = 2 * ((p + 1 : ℕ) : ℂ) by push_cast; ring]
  have : ((p + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero p)
  congr 1
  field_simp

omit [Fact (e ≤ 1)] in
theorem norm_zeta_pow (m : ℕ) : ‖zeta p e ^ m‖ = 1 := by
  rw [norm_pow, zeta, show (2 * (Real.pi : ℂ) * I / ((2 * p + e + 1 : ℕ) : ℂ)) =
    ((2 * Real.pi / (2 * p + e + 1 : ℕ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I,
    one_pow]

/-- The sum of the fibre vertices is zero. -/
theorem sum_bv : ∑ i, bv p e i = 0 := by
  have hζ := isPrimitiveRoot_zeta (p := p) (e := e)
  refine Prod.ext (funext fun k => ?_) ?_
  · simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_zero, Pi.zero_apply]
    have hx : zeta p e ^ ((k : ℕ) + 1) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
    have hxM : (zeta p e ^ ((k : ℕ) + 1)) ^ (2 * p + e + 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have := Fin.sum_univ_eq_sum_range (fun i => (zeta p e ^ ((k : ℕ) + 1)) ^ i) (2 * p + e + 1)
    simp only [bv, vtxPt]
    rw [show (∑ i : ZMod (2 * p + e + 1), phase p e k ((i.val : ℤ) : ℝ)) =
      ∑ i : Fin (2 * p + e + 1), (zeta p e ^ ((k : ℕ) + 1)) ^ (i : ℕ) from Finset.sum_congr rfl
        fun i _ => by rw [← pow_mul, ← phase_natCast]; rfl, this, geom_sum_eq hx, hxM, sub_self,
      zero_div]
  · funext l
    have he1 : e = 1 := by have := l.isLt; have := (Fact.out : e ≤ 1); omega
    simp only [Prod.snd_sum, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply, bv, vtxPt]
    have := Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) (2 * p + e + 1)
    rw [show (∑ i : ZMod (2 * p + e + 1), (-1 : ℝ) ^ ((i.val : ℤ))) =
      ∑ i : Fin (2 * p + e + 1), (-1 : ℝ) ^ (i : ℕ) from
      Finset.sum_congr rfl fun i _ => by rw [zpow_natCast]; rfl, this,
      geom_sum_eq (by norm_num) (2 * p + e + 1), Even.neg_one_pow ⟨p + 1, by omega⟩]
    norm_num

omit [Fact (e ≤ 1)] in
/-- Discrete Fourier inversion for real weights: if all Fourier coefficients vanish, the weights
vanish. -/
theorem eq_zero_of_dft {M : ℕ} [NeZero M] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (w : ZMod M → ℝ)
    (h : ∀ f < M, ∑ i, (w i : ℂ) * ζ ^ (f * i.val) = 0) (l : ZMod M) : w l = 0 := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne M)
  have horth : ∀ i : ZMod M,
      ∑ f ∈ range M, (ζ ^ i.val * (ζ ^ l.val)⁻¹) ^ f = if i = l then (M : ℂ) else 0 := by
    intro i
    split_ifs with hil
    · subst hil
      simp [mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
    · have hx : ζ ^ i.val * (ζ ^ l.val)⁻¹ ≠ 1 := by
        intro h1
        rw [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h1
        exact hil (ZMod.val_injective M (hζ.pow_inj (ZMod.val_lt i) (ZMod.val_lt l) h1))
      rw [geom_sum_eq hx, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i.val, mul_comm l.val,
        pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, inv_one, mul_one, sub_self, zero_div]
  have key : ∑ f ∈ range M, ((ζ ^ l.val)⁻¹) ^ f * ∑ i, (w i : ℂ) * ζ ^ (f * i.val) =
      (M : ℂ) * w l := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i : ZMod M, ∑ f ∈ range M, ((ζ ^ l.val)⁻¹) ^ f * ((w i : ℂ) * ζ ^ (f * i.val)) =
        (w i : ℂ) * (if i = l then (M : ℂ) else 0) := by
      intro i
      rw [← horth i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [mul_pow, ← pow_mul ζ i.val f, mul_comm i.val f]
      ring
    rw [Finset.sum_congr rfl fun i _ => this i]
    simp [mul_comm]
  have hzero : ∑ f ∈ range M, ((ζ ^ l.val)⁻¹) ^ f * ∑ i, (w i : ℂ) * ζ ^ (f * i.val) = 0 :=
    Finset.sum_eq_zero fun f hf => by rw [h f (mem_range.mp hf), mul_zero]
  rw [key] at hzero
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  exact_mod_cast (mul_eq_zero.mp hzero).resolve_left hM

/-- The fibre vertices are affinely independent. -/
theorem affineIndependent_bv : AffineIndependent ℝ (bv p e) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hw
  have hsum : ∑ i, w i • bv p e i = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 (0 : Fib p e),
      Finset.weightedVSubOfPoint_apply] at hw
    simpa using hw
  have hζ := isPrimitiveRoot_zeta (p := p) (e := e)
  have F0 : ∀ f, f ≤ p + e → ∑ i, (w i : ℂ) * zeta p e ^ (f * i.val) = 0 := by
    intro f hf
    rcases Nat.eq_zero_or_pos f with rfl | hfpos
    · simp only [zero_mul, pow_zero, mul_one]
      exact_mod_cast hw0
    rcases (show f - 1 < p ∨ (f = p + 1 ∧ e = 1) by have := (Fact.out : e ≤ 1); omega) with
      hlt | ⟨rfl, he1⟩
    · have := congrArg (fun y : Fib p e => y.1 ⟨f - 1, hlt⟩) hsum
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, Prod.fst_zero,
        Pi.zero_apply, bv, vtxPt, Complex.real_smul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (((i.val : ℤ)) : ℝ) = ((i.val : ℕ) : ℝ) by push_cast; rfl, phase_natCast]
      congr 2
      rw [Nat.sub_add_cancel hfpos]
    · have := congrArg (fun y : Fib p e => y.2 ⟨0, by omega⟩) hsum
      simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, Prod.snd_zero,
        Pi.zero_apply, bv, vtxPt, smul_eq_mul] at this
      have h2 : ∑ i, (w i : ℂ) * ((-1 : ℝ) ^ ((i.val : ℤ)) : ℝ) = 0 := by exact_mod_cast this
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_mul, zeta_pow_half he1, zpow_natCast]
      push_cast
      rfl
  have F1 : ∀ f < 2 * p + e + 1, ∑ i, (w i : ℂ) * zeta p e ^ (f * i.val) = 0 := by
    intro f hf
    by_cases h : f ≤ p + e
    · exact F0 f h
    have hg := F0 (2 * p + e + 1 - f) (by omega)
    have hconj : ∑ i, (w i : ℂ) * zeta p e ^ (f * i.val) =
        starRingEnd ℂ (∑ i, (w i : ℂ) * zeta p e ^ ((2 * p + e + 1 - f) * i.val)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, conj_ofReal]
      congr 1
      have hnorm := norm_zeta_pow (p := p) (e := e) ((2 * p + e + 1 - f) * i.val)
      rw [← Complex.inv_eq_conj hnorm]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_add, ← add_mul, Nat.add_sub_cancel' hf.le, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hconj, hg, map_zero]
  intro l
  exact eq_zero_of_dft hζ w F1 l

omit [Fact (e ≤ 1)] in
theorem finrank_fib : Module.finrank ℝ (Fib p e) = 2 * p + e := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]
  ring

variable (p e) in
/-- The fibre vertices as an affine basis of `ℂ^p × ℝ^e` (for `e ≤ 1`). -/
def basis : AffineBasis (ZMod (2 * p + e + 1)) ℝ (Fib p e) :=
  ⟨bv p e, affineIndependent_bv,
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one affineIndependent_bv).2
      (by rw [ZMod.card, finrank_fib])⟩

@[simp]
theorem coe_basis : ⇑(basis p e) = bv p e := rfl

variable (p e) in
/-- The fibre simplex: the convex hull of the fibre vertices. -/
def B : Set (Fib p e) := convexHull ℝ (range (vtxPt p e))

theorem B_eq : B p e = convexHull ℝ (range (basis p e)) := by
  rw [coe_basis, range_bv]
  rfl

theorem zero_mem_interior_B : (0 : Fib p e) ∈ interior (B p e) := by
  rw [B_eq, AffineBasis.interior_convexHull]
  intro i
  have hp : (0 : ℝ) < 2 * p + e + 1 := by positivity
  have hw : ∑ _i : ZMod (2 * p + e + 1), (1 / (2 * p + e + 1 : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast
    field_simp
  have h0 : (0 : Fib p e) =
      Finset.univ.affineCombination ℝ (basis p e) (fun _ => 1 / (2 * p + e + 1 : ℝ)) := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, ← Finset.smul_sum, coe_basis,
      sum_bv, smul_zero]
  rw [h0, AffineBasis.coord_apply_combination_of_mem _ (mem_univ i) hw]
  positivity

omit [Fact (e ≤ 1)] in
theorem convex_B : Convex ℝ (B p e) := convex_convexHull ℝ _

theorem isCompact_B : IsCompact (B p e) := by
  rw [B, ← range_bv]
  exact (Set.finite_range (bv p e)).isCompact_convexHull ℝ

theorem B_mem_nhds : B p e ∈ nhds (0 : Fib p e) :=
  mem_interior_iff_mem_nhds.mp zero_mem_interior_B

omit [Fact (e ≤ 1)] in
theorem rot_injective (s : ℝ) : Function.Injective (rot p e s) := fun a b h => by
  have := congrArg (rot p e (-s)) h
  rwa [rot_neg_rot, rot_neg_rot] at this

omit [Fact (e ≤ 1)] in
/-- If `e = 0` or `n` is even, the rotation by `n q` preserves the fibre simplex. -/
theorem rot_image_B {n : ℕ} (hn : e = 0 ∨ Even n) (q : ℤ) : rot p e (n * q) '' B p e = B p e := by
  rw [B, LinearMap.image_convexHull]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j + n * q, by rw [vtxPt_add_mul hn]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨vtxPt p e (j - n * q), ⟨_, rfl⟩, ?_⟩
    rw [← vtxPt_add_mul hn, sub_add_cancel]

omit [Fact (e ≤ 1)] in
theorem gauge_rot {n : ℕ} (hn : e = 0 ∨ Even n) (q : ℤ) (y : Fib p e) :
    gauge (B p e) (rot p e (n * q) y) = gauge (B p e) y := by
  have key : ∀ r : ℝ, (rot p e (n * q) y ∈ r • B p e ↔ y ∈ r • B p e) := by
    intro r
    conv_lhs => rw [← rot_image_B hn q, ← image_smul_set]
    exact (rot_injective _).mem_set_image
  simp only [gauge, key]

variable (p e) in
/-- The radial homeomorphism of `ℂ^p × ℝ^e` carrying the fibre simplex onto the closed unit ball. -/
def fibHomeo : Fib p e ≃ₜ Fib p e :=
  gaugeRescaleHomeomorph (B p e) (ball 0 1) convex_B B_mem_nhds
    (NormedSpace.isVonNBounded_of_isBounded _ isCompact_B.isBounded) (convex_ball 0 1)
    (ball_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_ball _ _ _)

theorem fibHomeo_apply (y : Fib p e) : fibHomeo p e y = gaugeRescale (B p e) (ball 0 1) y := rfl

theorem image_fibHomeo : fibHomeo p e '' B p e = closedBall 0 1 := by
  have := image_gaugeRescaleHomeomorph_closure (convex_B (p := p) (e := e)) B_mem_nhds
    (NormedSpace.isVonNBounded_of_isBounded _ isCompact_B.isBounded) (convex_ball 0 1)
    (ball_mem_nhds 0 one_pos) (NormedSpace.isVonNBounded_ball _ _ _)
  rwa [isCompact_B.isClosed.closure_eq, closure_ball 0 one_ne_zero] at this

/-- If `e = 0` or `n` is even, the radial homeomorphism commutes with the rotation by `n q`. -/
theorem fibHomeo_rot {n : ℕ} (hn : e = 0 ∨ Even n) (q : ℤ) (y : Fib p e) :
    fibHomeo p e (rot p e (n * q) y) = rot p e (n * q) (fibHomeo p e y) := by
  simp only [fibHomeo_apply, gaugeRescale, gauge_rot hn, gauge_ball zero_le_one, norm_rot,
    map_smul]

end SolidTorus

end IntersectionPatterns
