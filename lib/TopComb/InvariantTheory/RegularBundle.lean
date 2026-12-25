module

public import TopComb.InvariantTheory.DicksonModTwo
public import TopComb.StiefelWhitney.CanonicalLine
public import TopComb.StiefelWhitney.Twist
public import TopComb.StiefelWhitney.Whitney

@[expose] public section

/-!
# The Stiefel–Whitney classes of the regular representation of `(ℤ/2)^m`

Let `L_0, …, L_{m-1}` be real line bundles over a space `X`, each given by a double cover and an
odd map from it to a sphere (`LineCover`), with classes `x_i = w₁(L_i) ∈ H¹(X; 𝔽₂)`. The regular
representation of `(ℤ/2)^m` is the tensor product of the regular representations `1 ⊕ σ` of the
factors, so that the vector bundle over `X` that belongs to it is `⨂ᵢ (1 ⊕ L_i)`, the sum of the
tensor products of the `2^m` subfamilies. It is defined by `R_0 = 1` and
`R_{m+1} = R_m ⊕ R_m ⊗ L_m` (`regularBundle`).

* `swPoly_regularBundle`: the polynomial `∑ wᵢ T^{2^m - i}` of `R_m` is `∏_c (T + ∑ᵢ cᵢ xᵢ)`;
* `totalSW_regularBundle`: `w(R_m) = d_{m,m}(x) + d_{m,m-1}(x) + ⋯ + d_{m,0}(x)`, where the
  `d_{m,i}` are the Dickson invariants and `d_{m,m} = 1`;
* `sw_regularBundle`, `sw_regularBundle_eq_zero`: `w_{2^m - 2^i}(R_m) = d_{m,i}(x)` for `i ≤ m`, and
  the classes of all other degrees are zero.

* `totalSW_regularBundle_projective`: the case `X = (ℝP^k)^m` with the canonical line bundles of the
  factors.

Theorem 7.15 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2*, arXiv:2004.12350, is the case of the
classifying space `(ℝP^∞)^m`. The bundles here have finite-dimensional ambient spaces, and
`(ℝP^k)^m` takes the place of the classifying space.
-/

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples _root_.TopComb.Geometry

namespace TopComb.InvariantTheory

/-- A real line bundle over `X`, given by a double cover `p : A → X` and an odd map from `A` to the
unit sphere of `ℝ^n`. -/
structure LineCover (X : Type) [TopologicalSpace X] where
  /-- The total space of the double cover. -/
  A : Type
  [top : TopologicalSpace A]
  [act : MulAction ℤˣ A]
  /-- The double cover. -/
  p : C(A, X)
  isCover : IsQuotientCoveringMap p ℤˣ
  /-- The dimension of the space that contains the fibres. -/
  n : ℕ
  /-- The odd map. -/
  g : C(A, EuclideanSpace ℝ (Fin n))
  norm_g : ∀ a, ‖g a‖ = 1
  odd_g : ∀ a, g ((-1 : ℤˣ) • a) = -g a

attribute [instance] LineCover.top LineCover.act

/-- A vector bundle of constant rank, given as a family of projections of an inner product
space. -/
structure RankedBundle (X : Type) [TopologicalSpace X] where
  /-- The space that contains the fibres. -/
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finite : FiniteDimensional ℝ V]
  /-- The bundle. -/
  E : ProjectionBundle X V
  /-- The rank. -/
  r : ℕ
  hasRank : E.HasRank r

attribute [instance] RankedBundle.normed RankedBundle.inner RankedBundle.finite

variable {X : Type} [TopologicalSpace X]

/-- The class `w₁(L)` in the cohomology ring. -/
def LineCover.cl (L : LineCover X) : HRing X := cls 1 (w₁ L.isCover)

/-- The bundle `E ⊕ E ⊗ L = E ⊗ (1 ⊕ L)`. -/
def RankedBundle.double (E : RankedBundle X) (L : LineCover X) : RankedBundle X where
  V := WithLp 2 (E.V × PiLp 2 (fun _ : Fin L.n => E.V))
  E := E.E.sum (E.E.twist L.isCover L.g L.norm_g L.odd_g)
  r := E.r + E.r
  hasRank := E.hasRank.sum (E.hasRank.twist L.isCover L.g L.norm_g L.odd_g)

theorem RankedBundle.swPoly_double (E : RankedBundle X) (L : LineCover X) :
    (E.double L).hasRank.swPoly =
      E.hasRank.swPoly * E.hasRank.swPoly.comp (Polynomial.X + Polynomial.C L.cl) := by
  have h := E.hasRank.swPoly_sum (E.hasRank.twist L.isCover L.g L.norm_g L.odd_g)
  rw [E.hasRank.swPoly_twist] at h
  exact h

/-- **The bundle of the regular representation of `(ℤ/2)^m`** for `m` line bundles: `R_0` is the
trivial line bundle and `R_{m+1} = R_m ⊕ R_m ⊗ L_m`. -/
def regularBundle : ∀ {m : ℕ}, (Fin m → LineCover X) → RankedBundle X
  | 0, _ =>
    { V := ℝ
      E := .trivial X ℝ
      r := 1
      hasRank := fun x => by rw [ProjectionBundle.fiber_trivial, finrank_top, finrank_self] }
  | _ + 1, L => (regularBundle (Fin.init L)).double (L (Fin.last _))

theorem rank_regularBundle {m : ℕ} (L : Fin m → LineCover X) : (regularBundle L).r = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (regularBundle (Fin.init L)).r + (regularBundle (Fin.init L)).r = _
    rw [ih, pow_succ, mul_two]

/-- **The polynomial `∑ wᵢ T^{2^m - i}` of the bundle of the regular representation** is the product
of the `T + ℓ(x)` over all linear forms `ℓ` over `𝔽₂` in `m` variables. -/
theorem swPoly_regularBundle {m : ℕ} (L : Fin m → LineCover X) :
    (regularBundle L).hasRank.swPoly =
      ∏ c : Fin m → ZMod 2, (Polynomial.X + Polynomial.C (∑ i, c i • (L i).cl)) := by
  induction m with
  | zero =>
    refine (ProjectionBundle.HasRank.swPoly_trivial (regularBundle L).hasRank).trans ?_
    change Polynomial.X ^ 1 = _
    simp
  | succ m ih =>
    refine (RankedBundle.swPoly_double _ _).trans ?_
    rw [ih, Polynomial.prod_comp, ← Equiv.prod_comp (Fin.snocEquiv fun _ => ZMod 2),
      Fintype.prod_prod_type, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.prod_pair (by decide)]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => ?_)
      (Finset.prod_congr rfl fun c _ => ?_)
    · simp [Fin.sum_univ_castSucc, Fin.init]
    · simp [Fin.sum_univ_castSucc, Fin.init, add_assoc, add_comm]

/-- The polynomial `∑ wᵢ T^{2^m - i}` of the bundle of the regular representation is
`∑ᵢ d_{m,i}(x) T^{2^i}`. -/
theorem swPoly_regularBundle_eq_sum {m : ℕ} (L : Fin m → LineCover X) :
    (regularBundle L).hasRank.swPoly = ∑ i ∈ Finset.range (m + 1),
      Polynomial.C (MvPolynomial.aeval (fun j => (L j).cl)
        (dicksonInvariant (Fin m) (ZMod 2) i)) * Polynomial.X ^ 2 ^ i := by
  have h := congrArg (Polynomial.map ((MvPolynomial.aeval fun j => (L j).cl :
    MvPolynomial (Fin m) (ZMod 2) →ₐ[ZMod 2] HRing X) : _ →+* HRing X))
      (ModTwo.prod_X_add_linForm m)
  rw [swPoly_regularBundle]
  simpa [Polynomial.map_prod, Polynomial.map_sum, linForm] using h

/-- **The total Stiefel–Whitney class of the regular representation** of `(ℤ/2)^m` is the sum of the
Dickson invariants `d_{m,0}, …, d_{m,m-1}` and `d_{m,m} = 1` in the classes of the line bundles
(Theorem 7.15 of arXiv:2004.12350). -/
theorem totalSW_regularBundle {m : ℕ} (L : Fin m → LineCover X) :
    (regularBundle L).hasRank.totalSW = 1 + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun j => (L j).cl) (dicksonInvariant (Fin m) (ZMod 2) i) := by
  rw [← ProjectionBundle.HasRank.eval_one_swPoly, swPoly_regularBundle_eq_sum,
    Polynomial.eval_finsetSum, Finset.sum_range_succ, ModTwo.dicksonInvariant_self, add_comm]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one, one_pow, mul_one, map_one]

private theorem coeff_swPoly_regularBundle {m : ℕ} (L : Fin m → LineCover X) (k : ℕ) :
    (regularBundle L).hasRank.swPoly.coeff k = ∑ i ∈ Finset.range (m + 1),
      if k = 2 ^ i then MvPolynomial.aeval (fun j => (L j).cl)
        (dicksonInvariant (Fin m) (ZMod 2) i) else 0 := by
  simp only [swPoly_regularBundle_eq_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]

private theorem cls_sw_regularBundle {m : ℕ} (L : Fin m → LineCover X) {k n : ℕ}
    (h : k + n = 2 ^ m) : cls n ((regularBundle L).hasRank.sw n) =
      (regularBundle L).hasRank.swPoly.coeff k := by
  have hr := rank_regularBundle L
  obtain rfl : n = (regularBundle L).r - k := by omega
  exact ((regularBundle L).hasRank.coeff_swPoly (by omega)).symm

/-- The class of degree `2^m - 2^i` of the regular representation is the Dickson invariant
`d_{m,i}`. -/
theorem sw_regularBundle {m : ℕ} (L : Fin m → LineCover X) {i : ℕ} (hi : i ≤ m) :
    cls (2 ^ m - 2 ^ i) ((regularBundle L).hasRank.sw (2 ^ m - 2 ^ i)) =
      MvPolynomial.aeval (fun j => (L j).cl) (dicksonInvariant (Fin m) (ZMod 2) i) := by
  rw [cls_sw_regularBundle L (Nat.add_sub_cancel' (Nat.pow_le_pow_right two_pos hi)),
    coeff_swPoly_regularBundle, Finset.sum_eq_single i, ite_eq_left rfl]
  · exact fun j _ hj => ite_eq_right fun h => hj (Nat.pow_right_injective le_rfl h).symm
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h

/-- The Stiefel–Whitney classes of the regular representation of `(ℤ/2)^m` vanish in all degrees
that are not of the form `2^m - 2^i` with `i ≤ m`. -/
theorem sw_regularBundle_eq_zero {m n : ℕ} (L : Fin m → LineCover X)
    (hn : ∀ i ≤ m, n ≠ 2 ^ m - 2 ^ i) : (regularBundle L).hasRank.sw n = 0 := by
  have hr := rank_regularBundle L
  rcases lt_or_ge (2 ^ m) n with h | h
  · exact (regularBundle L).hasRank.sw_eq_zero (hr ▸ h)
  refine cls_injective n ?_
  rw [cls_sw_regularBundle L (Nat.sub_add_cancel h), coeff_swPoly_regularBundle,
    Finset.sum_eq_zero, map_zero]
  intro i hi
  have hi' := Finset.mem_range_succ_iff.1 hi
  have h2 := Nat.pow_le_pow_right (n := 2) two_pos hi'
  exact ite_eq_right fun h3 => hn i hi' (by omega)

/-! ### Products of projective spaces -/

/-- The canonical line bundle over `ℝP^k`. -/
def LineCover.canonical (k : ℕ) : LineCover (RP k) where
  A := Sphere k
  p := projection k
  isCover := antipodal_principal k
  n := k + 1
  g := ProjectionBundle.sphereVec k
  norm_g := ProjectionBundle.norm_sphereVec
  odd_g := ProjectionBundle.sphereVec_neg_one_smul

theorem LineCover.cl_canonical (k : ℕ) : (canonical k).cl = cls 1 (antipodalClass k) := rfl

/-- The pullback of a line bundle. -/
def LineCover.pullback {Y : Type} [TopologicalSpace Y] (L : LineCover X) (f : C(Y, X)) :
    LineCover Y where
  A := ConnectedCover.Pull L.isCover f
  p := ConnectedCover.Pull.fst L.isCover f
  isCover := ConnectedCover.Pull.quotient L.isCover f
  n := L.n
  g := L.g.comp (ConnectedCover.Pull.snd L.isCover f)
  norm_g _ := L.norm_g _
  odd_g _ := L.odd_g _

theorem LineCover.cl_pullback {Y : Type} [TopologicalSpace Y] (L : LineCover X) (f : C(Y, X)) :
    (L.pullback f).cl = pullRing f L.cl := by
  rw [cl, cl, pullRing_cls]
  exact congrArg (cls 1) (w₁_natural (ConnectedCover.Pull.quotient L.isCover f) L.isCover
    (ConnectedCover.Pull.snd L.isCover f) f (fun a => a.2.symm) fun _ => rfl).symm

/-- **The regular representation of `(ℤ/2)^m` over `(ℝP^k)^m`**: its total Stiefel–Whitney class is
the sum of the Dickson invariants in the generators of the cohomology of the factors. -/
theorem totalSW_regularBundle_projective (m k : ℕ) :
    (regularBundle fun j : Fin m => (LineCover.canonical k).pullback
      (.eval j : C(Fin m → RP k, RP k))).hasRank.totalSW =
      1 + ∑ i ∈ Finset.range m, MvPolynomial.aeval
        (fun j => pullRing (.eval j : C(Fin m → RP k, RP k)) (cls 1 (antipodalClass k)))
          (dicksonInvariant (Fin m) (ZMod 2) i) := by
  simp only [totalSW_regularBundle, LineCover.cl_pullback, LineCover.cl_canonical]

end TopComb.InvariantTheory
