module

public import TopComb.StiefelWhitney.SphereBundle
public import TopComb.StiefelWhitney.Multiples
public import TopComb.StiefelWhitney.CanonicalLine
public import TopComb.Index.TwistedProducts
public import TopComb.Index.Products.Spheres
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# The height of the orthogonal groups with the involution `g ↦ -g`

Let `N = 2^r m` with `m` odd. The orthogonal group `O(N)`, and for `r ≥ 1` the group `SO(N)`, is a
free `ℤ/2`-space with the involution `g ↦ -g`. Its Stiefel–Whitney height is `2^r - 1`: the class
`x ∈ H¹(PSO(N); 𝔽₂)` of the double cover `SO(N) → PSO(N)` satisfies `x^{2^r - 1} ≠ 0` and
`x^{2^r} = 0`.

* `TopComb.AntipodalO N`, `TopComb.AntipodalSO n`: the groups `O(N)` and `SO(2n)` with this
  involution;
* `TopComb.ht_antipodalO`, `TopComb.ht_antipodalSO`: the heights;
* `TopComb.Z2.HeightGE.of_orthonormal_sections`: the lower bound from a frame of the pullback of the
  multiple `N σ` of the canonical line bundle over `ℝP^k`;
* `TopComb.AntipodalO.exists_trivialization`: the bundle `N L` over `PO(N)` is trivial.

This is Proposition A.1 of M. C. Crabb, *On Borsuk–Ulam theorems and convex sets*, Mathematika 69
(2023), 366–370, arXiv:2108.10705. For the lower bound let `k + 1 = 2^r`. The Stiefel–Whitney
classes `C(N, i) xⁱ` of `N σ` over `ℝP^k` are zero for `i > 0`. So the pullback of `x` to the frame
bundle of `N σ` has the same height, and the double cover of the frame bundle has an odd map to
`O(N)`.
-/

noncomputable section

open Topology Module Set
open scoped RealInnerProductSpace
open TopComb.Examples TopComb.Height TopComb.Height.DoubleCover
open TopComb.Geometry TopComb.Products TopComb.Z2
open TopComb.Postnikov (pull)

namespace TopComb

/-! ### The spaces -/

/-- The orthogonal group `O(N)` with the involution `g ↦ -g`. -/
def AntipodalO (N : ℕ) : Type := Matrix.orthogonalGroup (Fin N) ℝ

namespace AntipodalO

variable {N : ℕ}

instance : TopologicalSpace (AntipodalO N) :=
  inferInstanceAs (TopologicalSpace (Matrix.orthogonalGroup (Fin N) ℝ))

instance : T2Space (AntipodalO N) :=
  inferInstanceAs (T2Space (Matrix.orthogonalGroup (Fin N) ℝ))

/-- The matrix of a point of `AntipodalO N`. -/
def mat (g : AntipodalO N) : Matrix (Fin N) (Fin N) ℝ := g.1

theorem continuous_mat : Continuous (mat : AntipodalO N → _) := continuous_subtype_val

theorem ext_mat {g h : AntipodalO N} (H : g.mat = h.mat) : g = h := Subtype.ext H

theorem transpose_mul_mat (g : AntipodalO N) : g.mat.transpose * g.mat = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 g.2

/-- A matrix with `gᵀ g = 1` as a point of `AntipodalO N`. -/
def of (g : Matrix (Fin N) (Fin N) ℝ) (h : g.transpose * g = 1) : AntipodalO N :=
  ⟨g, (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).2 h⟩

/-- The involution `g ↦ -g`. -/
def neg (g : AntipodalO N) : AntipodalO N := of (-g.mat) (by
  rw [Matrix.transpose_neg, neg_mul_neg, g.transpose_mul_mat])

theorem neg_involutive : Function.Involutive (neg (N := N)) := fun g => ext_mat (neg_neg g.mat)

instance : MulAction ℤˣ (AntipodalO N) := Z2.ofInvolution neg neg_involutive

@[simp] theorem mat_neg_one_smul (g : AntipodalO N) : ((-1 : ℤˣ) • g).mat = -g.mat :=
  congrArg mat (Z2.ofInvolution_neg_one_smul neg_involutive g)

instance : ContinuousConstSMul ℤˣ (AntipodalO N) :=
  Z2.continuousConstSMul_ofInvolution neg_involutive (continuous_mat.neg.subtype_mk _)

instance [NeZero N] : IsCancelSMul ℤˣ (AntipodalO N) :=
  Z2.isCancelSMul_ofInvolution neg_involutive fun g h => by
    have h1 : g.mat = 0 := by
      ext i j
      exact self_eq_neg.1 (congrFun (congrFun (congrArg mat h).symm i) j)
    have h2 := g.transpose_mul_mat
    rw [h1, mul_zero] at h2
    exact zero_ne_one h2

/-- The first column, a unit vector. -/
def firstVec (k : ℕ) : C(AntipodalO (k + 1), EuclideanSpace ℝ (Fin (k + 1))) :=
  ⟨fun g => WithLp.toLp 2 fun i => g.mat i 0, (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => continuous_mat.matrix_elem i 0)⟩

theorem norm_firstVec {k : ℕ} (g : AntipodalO (k + 1)) : ‖firstVec k g‖ = 1 := by
  have h := congrFun (congrFun g.transpose_mul_mat 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, one_pow, ← h]
  exact Finset.sum_congr rfl fun i _ => sq _

theorem firstVec_neg_one_smul {k : ℕ} (g : AntipodalO (k + 1)) :
    firstVec k ((-1 : ℤˣ) • g) = -firstVec k g :=
  PiLp.ext fun i => congrFun (congrFun (mat_neg_one_smul g) i) 0

/-- The first column as an equivariant map to the sphere. -/
def firstColumn (k : ℕ) : EquivariantMap ℤˣ (AntipodalO (k + 1)) (Sphere k) where
  toFun g := ⟨firstVec k g, mem_sphere_zero_iff_norm.2 (norm_firstVec g)⟩
  continuous_toFun := (firstVec k).continuous.subtype_mk _
  map_smul' t g := by
    rcases Int.units_eq_one_or t with h | h
    · subst h
      exact Subtype.ext (by simp only [one_smul])
    · subst h
      refine Subtype.ext ((firstVec_neg_one_smul g).trans ?_)
      rw [TauCeti.Sphere.neg_one_smul]
      rfl

end AntipodalO

/-- The group `SO(2n)` with the involution `g ↦ -g`. -/
def AntipodalSO (n : ℕ) : Type := {g : AntipodalO (2 * n) // g.mat.det = 1}

namespace AntipodalSO

variable {n : ℕ}

instance : TopologicalSpace (AntipodalSO n) := inferInstanceAs (TopologicalSpace {_g // _})

instance : T2Space (AntipodalSO n) := inferInstanceAs (T2Space {_g // _})

/-- The inclusion `SO(N) → O(N)`. -/
def toO (g : AntipodalSO n) : AntipodalO (2 * n) := g.1

theorem continuous_toO : Continuous (toO : AntipodalSO n → _) := continuous_subtype_val

theorem det_neg_mat (g : AntipodalO (2 * n)) : (-g.mat).det = g.mat.det := by
  rw [Matrix.det_neg, Fintype.card_fin, (even_two_mul n).neg_one_pow,
    one_mul]

/-- The involution `g ↦ -g`. -/
def neg (g : AntipodalSO n) : AntipodalSO n := ⟨(-1 : ℤˣ) • g.toO, by
  rw [AntipodalO.mat_neg_one_smul, det_neg_mat]
  exact g.2⟩

theorem neg_involutive : Function.Involutive (neg (n := n)) := fun g =>
  Subtype.ext (Z2.neg_one_smul_neg_one_smul g.toO)

instance : MulAction ℤˣ (AntipodalSO n) := Z2.ofInvolution neg neg_involutive

@[simp] theorem toO_neg_one_smul (g : AntipodalSO n) :
    ((-1 : ℤˣ) • g).toO = (-1 : ℤˣ) • g.toO :=
  congrArg toO (Z2.ofInvolution_neg_one_smul neg_involutive g)

instance : ContinuousConstSMul ℤˣ (AntipodalSO n) :=
  Z2.continuousConstSMul_ofInvolution neg_involutive
    ((continuous_toO.const_smul (-1 : ℤˣ)).subtype_mk _)

instance [NeZero n] : IsCancelSMul ℤˣ (AntipodalSO n) :=
  Z2.isCancelSMul_ofInvolution neg_involutive fun g h =>
    Z2.neg_one_smul_ne g.toO (congrArg toO h)

/-- The inclusion as an equivariant map. -/
def inclusion (n : ℕ) : EquivariantMap ℤˣ (AntipodalSO n) (AntipodalO (2 * n)) where
  toFun := toO
  continuous_toFun := continuous_toO
  map_smul' t g := by
    rcases Int.units_eq_one_or t with rfl | rfl
    · simp only [one_smul]
    · exact toO_neg_one_smul g

variable [NeZero n]

/-- The matrix `g diag(det g, 1, …, 1)`, for the retraction of `O(N)` onto `SO(N)`. -/
def twistMat (g : AntipodalO (2 * n)) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  g.mat * Matrix.diagonal (Function.update 1 0 g.mat.det)

omit [NeZero n] in
theorem det_mat_mul_self (g : AntipodalO (2 * n)) : g.mat.det * g.mat.det = 1 := by
  have h := congrArg Matrix.det g.transpose_mul_mat
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h

/-- The equivariant retraction `O(N) → SO(N)`, `g ↦ g diag(det g, 1, …, 1)`. -/
def retraction (n : ℕ) [NeZero n] : EquivariantMap ℤˣ (AntipodalO (2 * n)) (AntipodalSO n) where
  toFun g := ⟨.of (twistMat g) (by
      rw [twistMat, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc g.mat.transpose, g.transpose_mul_mat, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      by_cases h : i = 0
      · subst h
        simp [det_mat_mul_self]
      · simp [h]), by
      change (g.mat * _).det = 1
      rw [Matrix.det_mul, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp [det_mat_mul_self]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact AntipodalO.continuous_mat.matrix_mul (Continuous.matrix_diagonal
      (continuous_const.update 0 AntipodalO.continuous_mat.matrix_det))
  map_smul' t g := by
    rcases Int.units_eq_one_or t with rfl | rfl
    · simp only [one_smul]
    · refine Subtype.ext ?_
      change _ = ((-1 : ℤˣ) • (_ : AntipodalSO n)).toO
      rw [toO_neg_one_smul]
      refine AntipodalO.ext_mat ?_
      rw [AntipodalO.mat_neg_one_smul]
      change ((-1 : ℤˣ) • g).mat * _ = -(g.mat * _)
      rw [AntipodalO.mat_neg_one_smul, det_neg_mat, neg_mul]

end AntipodalSO

/-! ### The heights -/

open ProjectionBundle

/-- The binomial coefficient `C(2^r m, i)` is even for `0 < i < 2^r`. -/
theorem two_dvd_choose_two_pow_mul (r m : ℕ) {i : ℕ} (hi : 0 < i) (h : i < 2 ^ r) :
    2 ∣ (2 ^ r * m).choose i := by
  by_contra h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rcases m.eq_zero_or_pos with rfl | hm
  · simp at h2
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ r * m ≠ 0 by positivity)
  have h3 := Nat.add_one_mul_choose_eq N j
  rw [← Nat.succ_eq_add_one N, ← hN] at h3
  have h4 : 2 ^ r ∣ (2 ^ r * m).choose (j + 1) * (j + 1) := h3 ▸ (Nat.dvd_mul_right _ m).mul_right _
  have h5 := (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).pow_left r).dvd_of_dvd_mul_left
    h4
  exact absurd (Nat.le_of_dvd hi h5) (not_le.2 h)

/-- The binomial coefficient `C(2^r m, 2^r)` is odd for odd `m`. -/
theorem odd_choose_two_pow_mul (r : ℕ) {m : ℕ} (hm : Odd m) : Odd ((2 ^ r * m).choose (2 ^ r)) := by
  induction r with
  | zero => simpa using hm
  | succ r ih =>
    have h : ∀ a, 2 ^ (r + 1) * a = 2 * (2 ^ r * a) := fun a => by ring
    have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 ^ (r + 1) * m)
      (k := 2 ^ (r + 1) * 1)
    rw [h, h, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos,
      Nat.mul_div_cancel_left _ two_pos, Nat.choose_self, one_mul, mul_one, ← h, ← mul_one (2 * _),
      mul_assoc, ← h, mul_one] at h1
    exact Nat.odd_iff.2 (Eq.trans h1 (Nat.odd_iff.1 ih))

/-- The multiple `N σ` of the canonical line bundle over `ℝP^k` has trivial Stiefel–Whitney classes
if `k + 1 = 2^r` and `N = 2^r m`. -/
theorem sw_copies_canonicalLine_eq_zero {k r : ℕ} (h : k + 1 = 2 ^ r) (m : ℕ) {i : ℕ} (hi : 0 < i) :
    ((hasRank_canonicalLine k).copies (2 ^ r * m)).sw i = 0 := by
  rw [(hasRank_canonicalLine k).sw_copies_line, sw_canonicalLine]
  rcases lt_or_ge i (k + 1) with h1 | h1
  · rw [(ZMod.natCast_eq_zero_iff _ _).2 (two_dvd_choose_two_pow_mul r m hi (h ▸ h1)), zero_smul]
  · refine smul_eq_zero_of_right _ (cls_injective i ?_)
    have h2 : cls 1 (antipodalClass k) ^ (k + 1) = 0 := by
      rw [← cls_mono, mono_antipodalClass_succ, map_zero]
    rw [cls_mono, map_zero, ← Nat.sub_add_cancel h1, pow_add, h2, mul_zero]

/-- Let `f : B → ℝP^k` be injective on `H*(-; 𝔽₂)`, and suppose that the pullback of the multiple
`N σ` of the canonical line bundle has `N` orthonormal sections. Then `O(N)` with the involution
`g ↦ -g` has height at least `k`: over the double cover of `B` the sections are the columns of
`s ⊗ g` for an orthogonal matrix `g`, where `s` is the point of the sphere. -/
theorem Z2.HeightGE.of_orthonormal_sections {B : Type} [TopologicalSpace B] {k N : ℕ} [NeZero N]
    (f : C(B, RP k)) (s : Fin N → C(B, PiLp 2 fun _ : Fin N => EuclideanSpace ℝ (Fin (k + 1))))
    (hf : Function.Injective (pullRing f)) (hs : ∀ b, Orthonormal ℝ fun i => s i b)
    (hsE : ∀ b i, s i b ∈ ((canonicalLine k).copies N).fiber (f b)) :
    HeightGE (AntipodalO N) k := by
  let A := ConnectedCover.Pull (antipodal_principal k) f
  let b : C(A, B) := ConnectedCover.Pull.fst (antipodal_principal k) f
  let u : C(A, Sphere k) := ConnectedCover.Pull.snd (antipodal_principal k) f
  have hb : IsQuotientCoveringMap b ℤˣ := ConnectedCover.Pull.quotient (antipodal_principal k) f
  have hbu : ∀ a, f (b a) = projection k (u a) := fun a => a.2
  let c (a : A) (i j : Fin N) : ℝ := ⟪(s j (b a) : Fin N → EuclideanSpace ℝ (Fin (k + 1))) i,
    sphereVec k (u a)⟫
  have hc : ∀ a i j, (s j (b a)) i = c a i j • sphereVec k (u a) := fun a i j => by
    have h1 := mem_fiber_copies.1 (hsE (b a) j) i
    rw [hbu, canonicalLine, fiber_lineBundle] at h1
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h1
    have h2 : c a i j = t := by
      change ⟪_, _⟫ = t
      rw [← ht, inner_smul_left, real_inner_self_eq_norm_sq, norm_sphereVec]
      simp
    rw [h2, ht]
  have horth : ∀ a, (Matrix.of (c a)).transpose * Matrix.of (c a) = 1 := fun a => by
    ext j l
    have h1 := orthonormal_iff_ite.1 (hs (b a)) j l
    rw [PiLp.inner_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, hc, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_sphereVec]
    simp
  have hcont : Continuous fun a => Matrix.of (c a) := continuous_matrix fun i j =>
    (((PiLp.continuous_apply 2 _ i).comp ((s j).continuous.comp b.continuous)).inner
      ((sphereVec k).continuous.comp u.continuous))
  let φ : EquivariantMap ℤˣ A (AntipodalO N) :=
    { toFun a := .of (Matrix.of (c a)) (horth a)
      continuous_toFun := hcont.subtype_mk _
      map_smul' t a := by
        rcases Int.units_eq_one_or t with rfl | rfl
        · simp only [one_smul]
        · refine AntipodalO.ext_mat ?_
          rw [AntipodalO.mat_neg_one_smul]
          ext i j
          change ⟪(s j (b ((-1 : ℤˣ) • a))) i, sphereVec k (u ((-1 : ℤˣ) • a))⟫ = -c a i j
          have h1 : b ((-1 : ℤˣ) • a) = b a := hb.map_smul _
          have h2 : u ((-1 : ℤˣ) • a) = (-1 : ℤˣ) • u a := rfl
          rw [h1, h2, sphereVec_neg_one_smul, inner_neg_right] }
  have hw : pull f Height.R 1 (antipodalClass k) = w₁ hb :=
    w₁_natural hb (antipodal_principal k) u f (fun a => (hbu a).symm) fun _ => rfl
  have hmono : Height.mono (w₁ hb) k ≠ 0 := fun h => by
    rw [← hw, ← pull_mono] at h
    refine mono_antipodalClass_ne_zero k (cls_injective k (hf ?_))
    rw [pullRing_cls, h, map_zero, map_zero, map_zero]
  refine HeightGE.map ((heightGE_iff_of_cover hb).2 ⟨?_, fun j hj h => hmono ?_⟩) φ
  · have : Nonempty B := by
      by_contra hB
      have : IsEmpty B := not_nonempty_iff.1 hB
      have := subsingleton_hRing (X := B)
      exact mono_antipodalClass_ne_zero k (cls_injective k (hf (Subsingleton.elim _ _)))
    obtain ⟨y⟩ := this
    exact ⟨(hb.surjective y).choose⟩
  · refine cls_injective k ?_
    have h1 : cls 1 (w₁ hb) ^ (j + 1) = 0 := by
      rw [← cls_mono]
      exact (congrArg _ h).trans (map_zero _)
    rw [cls_mono, map_zero]
    exact pow_eq_zero_of_le hj h1

/-- The lower bound for the height of `O(2^r m)` with the involution `g ↦ -g`. -/
theorem Z2.heightGE_antipodalO (r m : ℕ) [NeZero m] :
    HeightGE (AntipodalO (2 ^ r * m)) (2 ^ r - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ r = k + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  have hr := (hasRank_canonicalLine k).copies (2 ^ r * m)
  obtain ⟨B, _, f, s, hf, hs, hsE⟩ := hr.exists_orthonormal_sections
    fun i hi => sw_copies_canonicalLine_eq_zero hk.symm m hi
  let e : Fin (2 ^ r * m) ≃ Fin (2 ^ r * m * 1) := finCongr (mul_one _).symm
  have h := HeightGE.of_orthonormal_sections f (fun i => s (e i)) hf
    (fun b => (hs b).comp _ e.injective) fun b i => hsE b (e i)
  rwa [show k = 2 ^ r - 1 by omega] at h

/-- The bundle `N L` over `PO(N)`, for the line bundle `L` of the double cover `O(N) → PO(N)`, is
trivial: `(tᵢ u)ᵢ ↦ g t`, for the first column `u` of `g`. -/
theorem AntipodalO.exists_trivialization (k : ℕ)
    (hp : IsQuotientCoveringMap (orbitMap (AntipodalO (k + 1))) ℤˣ) :
    Nonempty (FiberMap (.id _)
      ((lineBundle hp (firstVec k) norm_firstVec firstVec_neg_one_smul).copies (k + 1))
      (trivial (Orbits (AntipodalO (k + 1))) (EuclideanSpace ℝ (Fin (k + 1))))) := by
  let P := PiLp 2 fun _ : Fin (k + 1) => EuclideanSpace ℝ (Fin (k + 1))
  let u (g : AntipodalO (k + 1)) : EuclideanSpace ℝ (Fin (k + 1)) := firstVec k g
  have hu : ∀ g, u ((-1 : ℤˣ) • g) = -u g := firstVec_neg_one_smul
  have huc : Continuous u := (firstVec k).continuous
  let T (g : AntipodalO (k + 1)) : P →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun v := WithLp.toLp 2 (g.mat.mulVec fun i => ⟪u g, v i⟫)
        map_add' v w := congrArg (WithLp.toLp 2) (Eq.trans
          (congrArg _ (funext fun i => inner_add_right _ _ _)) (Matrix.mulVec_add _ _ _))
        map_smul' c v := congrArg (WithLp.toLp 2) (Eq.trans
          (congrArg _ (funext fun i => real_inner_smul_right _ _ _))
          (Matrix.mulVec_smul g.mat c fun i => ⟪u g, v i⟫)) }
  have hTa : ∀ g v, T g v = WithLp.toLp 2 (g.mat.mulVec fun i => ⟪u g, v i⟫) := fun _ _ => rfl
  have hTc : Continuous T := continuous_clm_apply.2 fun v => (PiLp.continuous_toLp 2 _).comp
    (continuous_mat.matrix_mulVec (continuous_pi fun i => huc.inner continuous_const))
  have hTe : ∀ g, T ((-1 : ℤˣ) • g) = T g := fun g => by
    ext v : 1
    rw [hTa, hTa, mat_neg_one_smul, hu]
    congr 1
    rw [show (fun i => ⟪-u g, v i⟫) = -fun i => ⟪u g, v i⟫ from
      funext fun i => inner_neg_left _ _, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  have hfac : Function.FactorsThrough (⟨T, hTc⟩ : C(AntipodalO (k + 1), _))
      (orbitMap (AntipodalO (k + 1))) := fun a b h => by
    rcases (apply_eq_iff hp).1 h with rfl | rfl
    · rfl
    · exact hTe b
  have hlift : ∀ g, hp.toIsQuotientMap.lift _ hfac (orbitMap _ g) = T g :=
    DFunLike.congr_fun (hp.toIsQuotientMap.lift_comp _ hfac)
  refine ⟨.toTrivial _ (hp.toIsQuotientMap.lift _ hfac) (hp.surjective.forall.2 fun g v hv h => ?_)⟩
  rw [hlift, hTa] at h
  have h1 : (fun i => ⟪u g, v i⟫) = 0 := by
    have h2 := congrArg (g.mat.transpose.mulVec) (WithLp.toLp_injective 2 (h.trans rfl :
      WithLp.toLp 2 (g.mat.mulVec fun i => ⟪u g, v i⟫) = WithLp.toLp 2 0))
    rwa [Matrix.mulVec_mulVec, g.transpose_mul_mat, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  refine PiLp.ext fun i => ?_
  have h3 := mem_fiber_copies.1 hv i
  rw [fiber_lineBundle] at h3
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h3
  have h4 : ⟪u g, v i⟫ = 0 := congrFun h1 i
  have h5 : t = 0 := by
    rw [← ht] at h4
    change ⟪u g, t • u g⟫ = 0 at h4
    rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_firstVec, one_pow, mul_one] at h4
  rw [← ht, h5, zero_smul]
  rfl

/-- The upper bound for the height of `O(2^r m)`, for odd `m`: the bundle `N L` over `PO(N)` is
trivial, so `C(N, 2^r) x^{2^r} = 0`. -/
theorem Z2.heightLE_antipodalO (r : ℕ) {m : ℕ} (hm : Odd m) :
    HeightLE (AntipodalO (2 ^ r * m)) (2 ^ r - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ r * m = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (by positivity) hm.pos.ne')
  have hodd := odd_choose_two_pow_mul r hm
  rw [hk] at hodd ⊢
  intro hp
  obtain ⟨φ⟩ := AntipodalO.exists_trivialization k hp
  have ht : (trivial (Orbits (AntipodalO (k + 1))) (EuclideanSpace ℝ (Fin (k + 1)))).HasRank
      ((k + 1) * 1) := fun x => by
    rw [fiber_trivial, finrank_top, finrank_euclideanSpace_fin, mul_one]
  have h1 := HasRank.sw_eq_of_fiberMap ((hasRank_lineBundle hp _ _ _).copies (k + 1)) ht φ (2 ^ r)
  rw [ht.sw_trivial (by positivity), (hasRank_lineBundle hp _ _ _).sw_copies_line,
    sw_lineBundle, ZMod.natCast_eq_one_iff_odd.2 hodd, one_smul] at h1
  obtain ⟨j, hj⟩ : ∃ j, 2 ^ r = j + 1 := Nat.exists_eq_succ_of_ne_zero (by positivity)
  rw [hj] at h1 ⊢
  exact h1

/-- **Proposition A.1 of arXiv:2108.10705** for the orthogonal group: for `N = 2^r m` with `m` odd
the class `x` of the double cover `O(N) → PO(N)` satisfies `x^{2^r - 1} ≠ 0` and `x^{2^r} = 0`, that
is, `O(N)` with the involution `g ↦ -g` has height `2^r - 1`. -/
theorem ht_antipodalO (r : ℕ) {m : ℕ} (hm : Odd m) :
    Z2.ht (AntipodalO (2 ^ r * m)) = (2 ^ r - 1 : ℕ) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  exact le_antisymm (Z2.ht_le_iff.2 (Z2.heightLE_antipodalO r hm))
    (Z2.heightGE_antipodalO r m).le_ht

/-- The lower bound for the height of `SO(2^{r+1} m)` with the involution `g ↦ -g`. -/
theorem Z2.heightGE_antipodalSO (r m : ℕ) [NeZero m] :
    HeightGE (AntipodalSO (2 ^ r * m)) (2 ^ (r + 1) - 1) := by
  have h := Z2.heightGE_antipodalO (r + 1) m
  rw [show 2 ^ (r + 1) * m = 2 * (2 ^ r * m) by ring] at h
  exact h.map (AntipodalSO.retraction (2 ^ r * m))

/-- **Proposition A.1 of arXiv:2108.10705** for the special orthogonal group: for `N = 2^{r+1} m`
with `m` odd the class `x` of the double cover `SO(N) → PSO(N)` satisfies `x^{2^{r+1} - 1} ≠ 0` and
`x^{2^{r+1}} = 0`, that is, `SO(N)` with the involution `g ↦ -g` has height `2^{r+1} - 1`. -/
theorem ht_antipodalSO (r : ℕ) {m : ℕ} (hm : Odd m) :
    Z2.ht (AntipodalSO (2 ^ r * m)) = (2 ^ (r + 1) - 1 : ℕ) := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  have h := ht_antipodalO (r + 1) hm
  rw [show 2 ^ (r + 1) * m = 2 * (2 ^ r * m) by ring] at h
  exact le_antisymm ((Z2.ht_le_of_equivariantMap (AntipodalSO.inclusion _)).trans h.le)
    (Z2.heightGE_antipodalSO r m).le_ht

end TopComb
