module

public import ZeroSumRamsey.Chessboard
public import TopComb.Necklace.ColoredCyclic

/-!
# Lemma 5.3 of arXiv:2310.17065

`lemma_5_3`: for `p` prime, every continuous `ℤ/p`-equivariant map `Δ_{p−1,p} → ∂Δ_{p−1}` is
surjective, where `ℤ/p` shifts the `p` columns of the chessboard and the coordinates of
`ℝ^{ℤ/p} ⊇ Δ_{p−1}`.

The proof uses the cyclic Blagojević–Matschke–Ziegler theorem in join form
(`TopComb.Necklace.exists_zero_of_cyclicMap_bmzJoin` with one color block): every `ℤ/p`-map
`Δ_{p−1,p} * [p] → W_p` has a zero, where the join `Δ_{p−1,p} * [p]` is the rainbow deleted join of
the BMZ coloring of `p` vertices (one color class of `p − 1` vertices, the rows, and one singleton).
Suppose `f` misses `y ∈ ∂Δ_{p−1}`, and let `b` be the barycenter. A point of the join is
`(1 − t) x + t c` with `x ∈ Δ_{p−1,p}` and `c ∈ [p]`; the map
`(1 − t) x + t c ↦ (1 − t) (f(x) − b) − t (y + c − b)` is `ℤ/p`-equivariant. At a zero, `f(x) − b`
and `y + c − b` point in the same direction from the interior point `b`, so `f(x) = y + c` (a ray
from `b` leaves the simplex once), and `f(x − c) = y`, a contradiction. The paper's proof uses
the equivariant Hopf theorem instead; this argument also covers `p = 2`.
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

namespace Lemma53

variable {p : ℕ}

/-- The size of the color class of rows in the BMZ coloring with one color block. -/
abbrev M (p : ℕ) : ℕ := (p - 1) * (0 + 1)

theorem M_eq (p : ℕ) : M p = p - 1 := by simp [M]

/-- The vertex of the BMZ domain belonging to row `i`. -/
def rowV (i : Fin (p - 1)) : Fin (M p + 1) :=
  ⟨i.val, by have := i.isLt; rw [M_eq]; omega⟩

/-- The singleton color class of the BMZ domain. -/
def lastV : Fin (M p + 1) := Fin.last _

theorem rowV_injective : Function.Injective (rowV (p := p)) :=
  fun i j h => Fin.ext (by simpa [rowV] using congrArg Fin.val h)

theorem rowV_ne_lastV (i : Fin (p - 1)) : rowV i ≠ lastV := by
  intro h
  have := congrArg Fin.val h
  simp only [rowV, lastV, Fin.val_last] at this
  have := i.isLt
  rw [M_eq] at *
  omega

/-- Every vertex is a row vertex or the singleton. -/
theorem sum_vertices (g : Fin (M p + 1) → ℝ) : ∑ v, g v = ∑ i, g (rowV i) + g lastV := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  exact Fintype.sum_equiv (finCongr (M_eq p)) _ _ fun j => congrArg g (Fin.ext rfl)

/-- The BMZ coloring is constant on the rows. -/
theorem bmzCol_rowV (i j : Fin (p - 1)) : bmzCol p 0 (rowV i) = bmzCol p 0 (rowV j) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold bmzCol
  rw [dite_eq_left (by simp [rowV]), dite_eq_left (by simp [rowV])]
  ext
  simp only [rowV]
  rw [Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj]

/-! ### Points of the join, indexed by `ℤ/p` -/

variable [Fact p.Prime]

/-- The conditions on a point `Z` of the join `Δ_{p−1,p} * [p]`, with parts indexed by `ℤ/p`:
nonnegative, total mass one, disjoint parts, and at most one row in each part. -/
structure Good (Z : ZMod p → Fin (M p + 1) → ℝ) : Prop where
  nonneg : ∀ c v, 0 ≤ Z c v
  sum_eq : ∑ c, ∑ v, Z c v = 1
  disj : ∀ c c' v, c ≠ c' → Z c v ≠ 0 → Z c' v = 0
  row : ∀ c i i', Z c (rowV i) ≠ 0 → Z c (rowV i') ≠ 0 → i = i'

/-- The part of `Z` in `Δ_{p−1,p}`, not normalized. -/
def rest (Z : ZMod p → Fin (M p + 1) → ℝ) : Fin (p - 1) × ZMod p → ℝ :=
  fun v => Z v.2 (rowV v.1)

/-- The mass of `Z` in `Δ_{p−1,p}`. -/
def mass (Z : ZMod p → Fin (M p + 1) → ℝ) : ℝ := ∑ v, rest Z v

/-- The equivariant test map
`(1 − t) x + t c ↦ (1 − t) (f(x) − b) − ∑_c t_c (y + c − b)`. -/
def test (f : (Fin (p - 1) × ZMod p → ℝ) → ZMod p → ℝ) (y : ZMod p → ℝ)
    (Z : ZMod p → Fin (M p + 1) → ℝ) : ZMod p → ℝ :=
  mass Z • f ((mass Z)⁻¹ • rest Z) - mass Z • simplexBarycenter (ZMod p) -
    ∑ c, Z c lastV • (shiftFun c y - simplexBarycenter (ZMod p))

theorem mass_nonneg {Z : ZMod p → Fin (M p + 1) → ℝ} (hZ : Good Z) : 0 ≤ mass Z :=
  sum_nonneg fun _ _ => hZ.nonneg _ _

theorem mass_add_sum_last {Z : ZMod p → Fin (M p + 1) → ℝ} (hZ : Good Z) :
    mass Z + ∑ c, Z c lastV = 1 := by
  rw [← hZ.sum_eq]
  simp only [mass, rest]
  rw [Fintype.sum_prod_type, sum_comm, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => (sum_vertices (Z c)).symm

theorem rest_mem {Z : ZMod p → Fin (M p + 1) → ℝ} (hZ : Good Z) (hs : mass Z ≠ 0) :
    (mass Z)⁻¹ • rest Z ∈ chessboardSpace (Fin (p - 1)) (ZMod p) := by
  have hs' : 0 < mass Z := lt_of_le_of_ne (mass_nonneg hZ) (Ne.symm hs)
  refine mem_chessboardSpace_of (fun v => ?_) ?_ (fun v w hv hw h => ?_) (fun v w hv hw h => ?_)
  · exact mul_nonneg (inv_nonneg.2 hs'.le) (hZ.nonneg _ _)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs
  · simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hv hw
    by_contra hvw
    have hc : v.2 ≠ w.2 := fun h' => hvw (Prod.ext h h')
    have := hZ.disj v.2 w.2 (rowV v.1) hc hv.2
    rw [h] at this
    exact hw.2 this
  · simp only [Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hv hw
    have hw2 : Z v.2 (rowV w.1) ≠ 0 := by rw [h]; exact hw.2
    exact Prod.ext (hZ.row v.2 v.1 w.1 hv.2 hw2) h

/-! ### Equivariance -/

theorem good_shift {Z : ZMod p → Fin (M p + 1) → ℝ} (hZ : Good Z) (a : ZMod p) :
    Good (fun c => Z (c - a)) := by
  refine ⟨fun c v => hZ.nonneg _ _, ?_, fun c c' v hcc' => hZ.disj _ _ v (by simpa using hcc'),
    fun c => hZ.row _⟩
  rw [← hZ.sum_eq]
  exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

theorem rest_shift (Z : ZMod p → Fin (M p + 1) → ℝ) (a : ZMod p) :
    rest (fun c => Z (c - a)) = colShift a (rest Z) :=
  rfl

theorem mass_shift (Z : ZMod p → Fin (M p + 1) → ℝ) (a : ZMod p) :
    mass (fun c => Z (c - a)) = mass Z := by
  rw [mass, rest_shift, mass]
  exact Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.subRight a)) _ _ fun _ => rfl

theorem shiftFun_sub (a : ZMod p) (u v : ZMod p → ℝ) :
    shiftFun a (u - v) = shiftFun a u - shiftFun a v :=
  rfl

theorem shiftFun_smul (a : ZMod p) (c : ℝ) (u : ZMod p → ℝ) :
    shiftFun a (c • u) = c • shiftFun a u :=
  rfl

theorem shiftFun_sum (a : ZMod p) (u : ZMod p → ZMod p → ℝ) :
    shiftFun a (∑ c, u c) = ∑ c, shiftFun a (u c) := by
  funext b
  simp [shiftFun, Finset.sum_apply]

theorem test_shift (f : (Fin (p - 1) × ZMod p → ℝ) → ZMod p → ℝ)
    (heq : ∀ a, ∀ x ∈ chessboardSpace (Fin (p - 1)) (ZMod p),
      f (colShift a x) = shiftFun a (f x))
    (y : ZMod p → ℝ) {Z : ZMod p → Fin (M p + 1) → ℝ} (hZ : Good Z) (a : ZMod p) :
    test f y (fun c => Z (c - a)) = shiftFun a (test f y Z) := by
  rw [test, test, mass_shift, rest_shift, shiftFun_sub, shiftFun_sub, shiftFun_smul,
    shiftFun_smul, shiftFun_simplexBarycenter, shiftFun_sum]
  congr 1
  · congr 1
    by_cases hs : mass Z = 0
    · rw [hs, zero_smul, zero_smul]
    · congr 1
      rw [show (mass Z)⁻¹ • colShift a (rest Z) = colShift a ((mass Z)⁻¹ • rest Z) from rfl,
        heq a _ (rest_mem hZ hs)]
  · refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun c => ?_
    simp only [Equiv.subRight_apply, shiftFun_sub, shiftFun_smul, shiftFun_simplexBarycenter]
    rw [← shiftFun_add, add_sub_cancel]

/-! ### The sum of the test map -/

theorem sum_test (f : (Fin (p - 1) × ZMod p → ℝ) → ZMod p → ℝ)
    (hmaps : Set.MapsTo f (chessboardSpace (Fin (p - 1)) (ZMod p)) (simplexBoundary (ZMod p)))
    {y : ZMod p → ℝ} (hy : y ∈ simplexBoundary (ZMod p)) {Z : ZMod p → Fin (M p + 1) → ℝ}
    (hZ : Good Z) : ∑ c, test f y Z c = 0 := by
  have hf1 : mass Z * ∑ c, f ((mass Z)⁻¹ • rest Z) c = mass Z := by
    by_cases hs : mass Z = 0
    · rw [hs, zero_mul]
    · rw [(hmaps (rest_mem hZ hs)).1.2, mul_one]
  simp only [test, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_sub_distrib,
    ← mul_sum, sum_simplexBarycenter, mul_one, hf1, sub_self, zero_sub, neg_eq_zero]
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  rw [← mul_sum, sum_sub_distrib, sum_shiftFun, hy.1.2, sum_simplexBarycenter, sub_self, mul_zero]

/-! ### Zeros of the test map -/

/-- A ray from the barycenter meets the boundary of the simplex once: if
`s (u − b) = t (v − b)` with `u, v ∈ ∂Δ`, `s > 0` and `t ≥ 0`, then `u = v`. -/
theorem eq_of_smul_sub_barycenter {A : Type*} [Fintype A] [Nonempty A] {u v : A → ℝ}
    (hu : u ∈ simplexBoundary A) (hv : v ∈ simplexBoundary A) {s t : ℝ} (hs : 0 < s)
    (ht : 0 ≤ t) (h : s • (u - simplexBarycenter A) = t • (v - simplexBarycenter A)) : u = v := by
  obtain ⟨⟨hu0, -⟩, j, hj⟩ := hu
  obtain ⟨⟨hv0, -⟩, i, hi⟩ := hv
  have hb : ∀ a, 0 < simplexBarycenter A a := simplexBarycenter_pos
  have hi' := congrFun h i
  have hj' := congrFun h j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hi, hj] at hi' hj'
  have hbi := hb i
  have hbj : simplexBarycenter A j = simplexBarycenter A i := rfl
  rw [hbj] at hj'
  have h1 : t ≤ s := by nlinarith [mul_nonneg hs.le (hu0 i)]
  have h2 : s ≤ t := by nlinarith [mul_nonneg ht (hv0 j)]
  have hst : s = t := le_antisymm h2 h1
  subst hst
  have := smul_right_injective (A → ℝ) hs.ne' h
  simpa using this

/-! ### Continuity of the cone term -/

/-- The cone term `s(x) f(x / s(x))`, with `s(x) = ∑ w(x)`, is continuous on `S` if `f` is
continuous and bounded by `1` on `D` and `w(x)/s(x) ∈ D` for `x ∈ S` with `s(x) ≠ 0`: at points
with `s(x) = 0` it tends to `0`. -/
theorem continuousOn_cone {ι X E : Type*} [Fintype ι] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set X} {D : Set (ι → ℝ)} {w : X → ι → ℝ}
    (hw : Continuous w) (hgood : ∀ x ∈ S, ∑ v, w x v ≠ 0 → (∑ v, w x v)⁻¹ • w x ∈ D)
    {f : (ι → ℝ) → E} (hf : ContinuousOn f D) (hb : ∀ x ∈ D, ‖f x‖ ≤ 1) :
    ContinuousOn (fun x => (∑ v, w x v) • f ((∑ v, w x v)⁻¹ • w x)) S := by
  intro x hx
  have hs : Continuous fun x => ∑ v, w x v :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp hw
  by_cases h0 : ∑ v, w x v = 0
  · rw [ContinuousWithinAt, h0, zero_smul]
    refine squeeze_zero_norm' (a := fun x => |∑ v, w x v|) ?_ ?_
    · refine eventually_nhdsWithin_of_forall fun x' hx' => ?_
      by_cases h1 : ∑ v, w x' v = 0
      · simp [h1]
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb _ (hgood x' hx' h1))
    · have := ((continuous_abs.comp hs).tendsto x).mono_left (nhdsWithin_le_nhds (s := S))
      simpa [Function.comp_def, h0] using this
  · have hin : ContinuousWithinAt (fun x => (∑ v, w x v)⁻¹ • w x) S x :=
      ((hs.continuousAt.inv₀ h0).smul hw.continuousAt).continuousWithinAt
    have hpre : (fun x => (∑ v, w x v)⁻¹ • w x) ⁻¹' D ∈ nhdsWithin x S :=
      mem_nhdsWithin.2 ⟨{x' | ∑ v, w x' v ≠ 0}, isOpen_ne_fun hs continuous_const, h0,
        fun x' hx' => hgood x' hx'.2 hx'.1⟩
    have hcomp : ContinuousWithinAt (fun x => f ((∑ v, w x v)⁻¹ • w x)) S x :=
      ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin (g := f) (hf _ (hgood x hx h0)) hin hpre
    exact hs.continuousWithinAt.smul hcomp

/-- Points of the simplex have sup norm at most `1`. -/
theorem norm_le_one_of_mem_simplex {A : Type*} [Fintype A] {y : A → ℝ}
    (hy : y ∈ simplex A) : ‖y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hy.1 a], coord_le_one hy a⟩

end Lemma53

open Lemma53 in
/-- **Lemma 5.3** of arXiv:2310.17065: for `p` prime, every continuous `ℤ/p`-equivariant map
`f : Δ_{p−1,p} → ∂Δ_{p−1}` is surjective. Here `ℤ/p` acts by shifting the `p` columns of the
`(p − 1) × p` chessboard and the coordinates of `ℝ^{ℤ/p}`. The paper states this for `p ≥ 3`; the
statement holds for `p = 2` as well. -/
theorem lemma_5_3 {p : ℕ} [hp : Fact p.Prime] (f : (Fin (p - 1) × ZMod p → ℝ) → ZMod p → ℝ)
    (hf : ContinuousOn f (chessboardSpace (Fin (p - 1)) (ZMod p)))
    (hmaps : Set.MapsTo f (chessboardSpace (Fin (p - 1)) (ZMod p)) (simplexBoundary (ZMod p)))
    (heq : ∀ a, ∀ x ∈ chessboardSpace (Fin (p - 1)) (ZMod p),
      f (colShift a x) = shiftFun a (f x)) :
    Set.SurjOn f (chessboardSpace (Fin (p - 1)) (ZMod p)) (simplexBoundary (ZMod p)) := by
  intro y hy
  by_contra hny
  have hmiss : ∀ x ∈ chessboardSpace (Fin (p - 1)) (ZMod p), f x ≠ y :=
    fun x hx h => hny ⟨x, hx, h⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let ε : Fin p ≃ ZMod p := (ZMod.finEquiv p).toEquiv
  have hε : ∀ k, ε ((finRotate p).symm k) = ε k - 1 := by
    intro k
    simp [ε, finRotate_symm_apply]
  have hε' : ∀ c, (finRotate p).symm (ε.symm c) = ε.symm (c - 1) := by
    intro c
    apply ε.injective
    rw [hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  -- the parts of the join indexed by `ℤ/p`
  let toZ : (Fin p → Fin (M p + 1) → ℝ) → ZMod p → Fin (M p + 1) → ℝ :=
    fun z c => z (ε.symm c)
  have hgood : ∀ z ∈ Necklace.rainbowJoin p (bmzCol p 0), Good (toZ z) := by
    intro z hz
    refine ⟨fun c v => hz.1.1 _ _, ?_, fun c c' v hcc' hv => ?_, fun c i i' hi hi' => ?_⟩
    · rw [← hz.1.2.1]
      exact Fintype.sum_equiv ε.symm _ _ fun _ => rfl
    · have hd := hz.1.2.2 (ε.symm c) (ε.symm c') (ε.symm.injective.ne hcc')
      rw [disjoint_supp_iff] at hd
      have := hd v
      exact (mul_eq_zero.1 this).resolve_left hv
    · exact rowV_injective (hz.2 (ε.symm c) (mem_supp.2 hi) (mem_supp.2 hi')
        (bmzCol_rowV i i'))
  let g : (Fin p → Fin (M p + 1) → ℝ) → Fin p → Fin (0 + 1) → ℝ :=
    fun z k _ => test f y (toZ z) (ε k)
  have hbound : ∀ x ∈ chessboardSpace (Fin (p - 1)) (ZMod p), ‖f x‖ ≤ 1 :=
    fun x hx => norm_le_one_of_mem_simplex (hmaps hx).1
  have hgc : ContinuousOn g (Necklace.rainbowJoin p (bmzCol p 0)) := by
    have hrest : Continuous fun z : Fin p → Fin (M p + 1) → ℝ => rest (toZ z) :=
      continuous_pi fun v => (continuous_apply _).comp (continuous_apply _)
    have hcone := continuousOn_cone (S := Necklace.rainbowJoin p (bmzCol p 0)) hrest
      (fun z hz hs => rest_mem (hgood z hz) hs) hf hbound
    have hmass : Continuous fun z : Fin p → Fin (M p + 1) → ℝ => mass (toZ z) :=
      continuous_finsetSum _ fun v _ => (continuous_apply v).comp hrest
    have hlast : Continuous fun z : Fin p → Fin (M p + 1) → ℝ =>
        ∑ c, toZ z c lastV • (shiftFun c y - simplexBarycenter (ZMod p)) :=
      continuous_finsetSum _ fun c _ => by simp only [toZ]; fun_prop
    have htest : ContinuousOn (fun z => test f y (toZ z)) (Necklace.rainbowJoin p (bmzCol p 0)) :=
      (hcone.sub (hmass.smul continuous_const).continuousOn).sub hlast.continuousOn
    exact continuousOn_pi.2 fun k => continuousOn_pi.2 fun _ =>
      (continuous_apply (ε k)).comp_continuousOn htest
  have hgm : Set.MapsTo g (Necklace.rainbowJoin p (bmzCol p 0)) (W p (0 + 1)) := by
    intro z hz
    funext j
    simp only [g, Finset.sum_apply, Pi.zero_apply]
    rw [Fintype.sum_equiv ε _ (test f y (toZ z)) fun _ => rfl]
    exact sum_test f hmaps hy (hgood z hz)
  have hge : ∀ z ∈ Necklace.rainbowJoin p (bmzCol p 0),
      g (tupAct (finRotate p) z) = tupAct (finRotate p) (g z) := by
    intro z hz
    have hZ : toZ (tupAct (finRotate p) z) = fun c => toZ z (c - 1) := by
      funext c
      simp only [toZ, tupAct_apply, hε']
    funext k j
    simp only [g, tupAct_apply, hZ, test_shift f heq y (hgood z hz), hε]
    rfl
  obtain ⟨z, hz, hz0⟩ := Necklace.exists_zero_of_cyclicMap_bmzJoin hp.out 0 g hgc hgm hge
  have hZ := hgood z hz
  set Z := toZ z with hZdef
  have hT : test f y Z = 0 := by
    funext c
    have := congrFun (congrFun hz0 (ε.symm c)) 0
    simpa [g, Equiv.apply_symm_apply] using this
  -- at most one part meets the singleton color class
  obtain ⟨c0, hc0⟩ : ∃ c0, ∀ c, c ≠ c0 → Z c lastV = 0 := by
    by_cases h : ∃ c, Z c lastV ≠ 0
    · obtain ⟨c0, hc0⟩ := h
      exact ⟨c0, fun c hc => hZ.disj c0 c lastV (Ne.symm hc) hc0⟩
    · push Not at h
      exact ⟨0, fun c _ => h c⟩
  have hsum1 : ∑ c, Z c lastV • (shiftFun c y - simplexBarycenter (ZMod p)) =
      Z c0 lastV • (shiftFun c0 y - simplexBarycenter (ZMod p)) :=
    sum_eq_single c0 (fun c _ hc => by rw [hc0 c hc, zero_smul]) (by simp)
  have hsum2 : mass Z + Z c0 lastV = 1 := by
    rw [← mass_add_sum_last hZ, sum_eq_single c0 (fun c _ hc => hc0 c hc) (by simp)]
  have hv : shiftFun c0 y ∈ simplexBoundary (ZMod p) := shiftFun_mem_simplexBoundary c0 hy
  rw [test, hsum1, sub_eq_zero, ← smul_sub] at hT
  by_cases hs : mass Z = 0
  · rw [hs, zero_smul] at hT
    have h1 : Z c0 lastV = 1 := by linarith
    rw [h1, one_smul, eq_comm, sub_eq_zero] at hT
    exact simplexBarycenter_not_mem_simplexBoundary (hT ▸ hv)
  · have hs' : 0 < mass Z := lt_of_le_of_ne (mass_nonneg hZ) (Ne.symm hs)
    have hx := rest_mem hZ hs
    have hF := eq_of_smul_sub_barycenter (hmaps hx) hv hs' (hZ.nonneg _ _) hT
    refine hmiss _ (colShift_mem_chessboardSpace (-c0) hx) ?_
    rw [heq _ _ hx, hF, ← shiftFun_add, neg_add_cancel, shiftFun_zero]

end ZeroSumRamsey

end
