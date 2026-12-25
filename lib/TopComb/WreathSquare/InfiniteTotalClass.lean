module

public import TopComb.WreathSquare.InfiniteBundle
public import TopComb.WreathSquare.TotalClass

/-!
# The classes of the wreath square over the infinite sphere

Let `E` be a real vector bundle of rank `n` over a space `X`, and let `S²E` be the bundle over
`InfiniteWreathSquare X = (X × X × S^∞)/±` with fibre `E_x ⊕ E_y` over `[x, y, s]`.

* `InfiniteWreathSquare.normPower`: the power operation `P(a) ∈ H²ʲ((X × X × S^∞)/±; 𝔽₂)` of a
  class `a ∈ Hʲ(X; 𝔽₂)`, for every space `X`: the norm of the pullback of `a` along
  `(x, y, s) ↦ x`. It restricts to `P(a)` on `(X × X × S^k)/±` for all `k`, and it is the class
  `InfiniteWreathSquare.powerOp` if the groups `Hⁱ(X; 𝔽₂)` are finite dimensional
  (`InfiniteWreathSquare.powerOp_eq_normPower`);
* `InfiniteWreathSquare.transferClass`: the transfer `T(b)` of the pullback of `b ∈ H*(X × X; 𝔽₂)`;
* `ProjectionBundle.HasRank.totalSW_infiniteWreath`: **the total Stiefel–Whitney class**
  `w(S²E) = ∑_{r < s ≤ n} T(w_r(E) × w_s(E)) + ∑_{r ≤ n} P(w_r(E)) (1 + f)^{n-r}`, where `f` is the
  class of the double cover;
* `ProjectionBundle.HasRank.totalSW_infiniteWreath_line`: the case `n = 1`,
  `w(S²E) = 1 + f + T(1 × w₁(E)) + P(w₁(E))`;
* `ProjectionBundle.HasRank.sw_infiniteWreath_top`: `w_{2n}(S²E) = P(w_n(E))`, and
  `ProjectionBundle.HasRank.sw_infiniteWreath_top_ne_zero`: this class is not zero if `w_n(E) ≠ 0`.

If the groups `Hⁱ(X; 𝔽₂)` are finite dimensional, a class of `(X × X × S^∞)/±` is determined by its
restrictions to `(X × X × S^k)/±`, `k ≥ 0`, and the formula follows from the one for spheres of
finite dimension. Every bundle is the pullback of the universal bundle over a Grassmannian, whose
cohomology groups are finite dimensional, and both sides are natural.

Source: P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant
cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Theorem 7.16 and Corollary 7.18.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height TopComb.Height.DoubleCover
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

/-! ### The classes `P(a)` and `T(b)` -/

namespace InfiniteWreathSquare

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k n j : ℕ}

/-- The first coordinate `X × X × S^∞ → X`. -/
def Cover.first (X : Type) [TopologicalSpace X] : C(Cover X, X) :=
  (ContinuousMap.fst : C(X × X, X)).comp (Cover.toProd X)

/-- **The power operation** `P : Hʲ(X; 𝔽₂) → H²ʲ((X × X × S^∞)/±; 𝔽₂)`, for every space `X`: the
norm of the pullback of a class along the first coordinate `X × X × S^∞ → X`. -/
def normPower (a : H X j) : H (InfiniteWreathSquare X) (2 * j) :=
  norm isQuotientCoveringMap_mk j (pull (Cover.first X) R j a)

theorem ofFinite_neg_one_smul (p : WreathSquare.Cover X k) :
    Cover.ofFinite X k ((-1 : ℤˣ) • p) = (-1 : ℤˣ) • Cover.ofFinite X k p :=
  congrArg (fun t ↦ ((p.2.1, p.1, t) : X × X × InfiniteSphere)) (InfiniteSphere.ofSphere_neg p.2.2)

/-- The class `P(a)` restricts to `P(a)` on `(X × X × S^k)/±`. -/
@[simp] theorem pull_ofFinite_normPower (k : ℕ) (a : H X j) :
    pull (ofFinite X k) R (2 * j) (normPower a) = WreathSquare.powerOp k a := by
  rw [normPower, WreathSquare.powerOp, ← norm_natural WreathSquare.isQuotientCoveringMap_mk
    isQuotientCoveringMap_mk (Cover.ofFinite X k) (ofFinite X k)
    (fun p ↦ (ofFinite_mk p.1 p.2.1 p.2.2).symm) ofFinite_neg_one_smul, ← pull_comp]
  rfl

/-- **Naturality** of the power operation. -/
@[simp] theorem pull_map_normPower (g : C(X, Y)) (a : H Y j) :
    pull (map g) R (2 * j) (normPower a) = normPower (pull g R j a) := by
  rw [normPower, normPower, ← norm_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk
    (Cover.map g) (map g) (fun p ↦ (map_mk g p).symm) (fun _ ↦ rfl), ← pull_comp, ← pull_comp]
  rfl

/-- The restriction of `P(a)` to a fibre `X × X` is `a × a`. -/
@[simp] theorem pull_fibre_normPower (s : InfiniteSphere) (a : H X j) :
    pull (fibre X s) R (2 * j) (normPower a) = cross (two_mul j).symm a a := by
  obtain ⟨t⟩ := sphere_nonempty 0
  rw [Postnikov.pull_homotopic (fibre_homotopic s (InfiniteSphere.ofSphere 0 t)),
    ← ofFinite_comp_fibre, pull_comp, pull_ofFinite_normPower, WreathSquare.pull_fibre_powerOp]

/-- `P(a) ≠ 0` for `a ≠ 0`. -/
theorem normPower_ne_zero {a : H X j} (ha : a ≠ 0) : normPower a ≠ 0 := fun h ↦ by
  have h1 := pull_fibre_normPower (Classical.arbitrary InfiniteSphere) a
  rw [h, map_zero] at h1
  exact cross_ne_zero _ ha ha h1.symm

@[simp] theorem normPower_zero : normPower (0 : H X j) = 0 := by
  rw [normPower, map_zero, DoubleCover.norm_zero]

/-- `P(1) = 1`. -/
theorem normPower_one (X : Type) [TopologicalSpace X] : normPower (one X) = one _ := by
  rw [normPower, pull_one]
  exact DoubleCover.norm_one _

/-- If the cohomology groups of `X` are finite dimensional, then this is the class that is
determined by its restrictions to `(X × X × S^k)/±`, `k ≥ 0`. -/
theorem powerOp_eq_normPower (hX : ∀ p, Module.Finite F (H X p)) (a : H X j) :
    powerOp a = normPower a :=
  (bijective_pull_ofFinite hX (Nat.lt_succ_self (2 * j))).injective
    ((pull_ofFinite_powerOp hX _ a).trans (pull_ofFinite_normPower _ a).symm)

/-- **The class `T(b)`**: the transfer of the pullback of `b ∈ H*(X × X; 𝔽₂)` to
`X × X × S^∞`. -/
def transferClass (X : Type) [TopologicalSpace X] :
    HRing (X × X) →ₗ[F] HRing (InfiniteWreathSquare X) :=
  transferRing isQuotientCoveringMap_mk ∘ₗ pullLinear (Cover.toProd X)

theorem transferClass_apply (b : HRing (X × X)) : transferClass X b =
    transferRing isQuotientCoveringMap_mk (pullRing (Cover.toProd X) b) := rfl

theorem transferClass_cls (b : H (X × X) n) : transferClass X (cls n b) =
    cls n (transfer isQuotientCoveringMap_mk n (pull (Cover.toProd X) R n b)) := by
  rw [transferClass_apply, pullRing_cls, transferRing_cls]

theorem pullRing_ofFinite_transferClass (k : ℕ) (b : HRing (X × X)) :
    pullRing (ofFinite X k) (transferClass X b) = WreathSquare.transferProd X k b := by
  change _ = transferRing _ (WreathSquare.coverClass X k 0 b)
  rw [transferClass_apply, ← transferRing_natural WreathSquare.isQuotientCoveringMap_mk
    isQuotientCoveringMap_mk (Cover.ofFinite X k) (ofFinite X k)
    (fun p ↦ (ofFinite_mk p.1 p.2.1 p.2.2).symm) ofFinite_neg_one_smul, ← pullRing_comp,
    WreathSquare.coverClass_zero]
  rfl

theorem pullRing_map_transferClass (g : C(X, Y)) (b : HRing (Y × Y)) :
    pullRing (map g) (transferClass Y b) = transferClass X (pullRing (g.prodMap g) b) := by
  rw [transferClass_apply, transferClass_apply, ← transferRing_natural isQuotientCoveringMap_mk
    isQuotientCoveringMap_mk (Cover.map g) (map g) (fun p ↦ (map_mk g p).symm) (fun _ ↦ rfl),
    ← pullRing_comp, ← pullRing_comp]
  rfl

theorem pull_map_firstClass (g : C(X, Y)) : pull (map g) R 1 (firstClass Y) = firstClass X := by
  have h : (toProjective Y).comp (map g) = toProjective X := ContinuousMap.ext fun q ↦ by
    obtain ⟨p, rfl⟩ := isOpenQuotientMap_mk.surjective q
    rw [ContinuousMap.comp_apply, map_mk, toProjective_mk, toProjective_mk]
    rfl
  rw [firstClass, ← pull_comp, h, firstClass]

/-- **Detection on the finite stages.** Let the groups `Hⁱ(X; 𝔽₂)` be finite dimensional. An element
of `H*((X × X × S^∞)/±; 𝔽₂)` is determined by its restrictions to `(X × X × S^k)/±`, `k ≥ 0`. -/
theorem eq_of_pullRing_ofFinite (hX : ∀ p, Module.Finite F (H X p))
    {x y : HRing (InfiniteWreathSquare X)}
    (h : ∀ k, pullRing (ofFinite X k) x = pullRing (ofFinite X k) y) : x = y :=
  DFinsupp.ext fun n ↦ (bijective_pull_ofFinite hX (Nat.lt_succ_self n)).injective (by
    rw [← pullRing_apply, ← pullRing_apply, h])

/-! ### The formula -/

/-- The class `∑_{r < s ≤ n} T(a_r × a_s) + ∑_{r ≤ n} P(a_r) (1 + f)^{n-r}` of
`(X × X × S^∞)/±`, for a family of classes `a_i ∈ Hⁱ(X; 𝔽₂)`. -/
def classSum (n : ℕ) (a : ∀ i, H X i) : HRing (InfiniteWreathSquare X) :=
  ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
      transferClass X (crossRing (cls r (a r)) (cls s (a s))) +
    ∑ r ∈ Finset.range (n + 1),
      cls (2 * r) (normPower (a r)) * (1 + cls 1 (firstClass X)) ^ (n - r)

theorem pullRing_ofFinite_classSum (k n : ℕ) (a : ∀ i, H X i) :
    pullRing (ofFinite X k) (classSum n a) = WreathSquare.classSum k n a := by
  rw [classSum, WreathSquare.classSum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ pullRing_ofFinite_transferClass k _
  · rw [map_mul, map_pow, map_add, map_one, pullRing_cls, pullRing_cls, pull_ofFinite_normPower,
      pull_ofFinite_firstClass]

theorem pullRing_map_classSum (g : C(X, Y)) (n : ℕ) (a : ∀ i, H Y i) :
    pullRing (map g) (classSum n a) = classSum n fun i ↦ pull g R i (a i) := by
  rw [classSum, classSum, map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ ↦ ?_) (Finset.sum_congr rfl fun r _ ↦ ?_)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [pullRing_map_transferClass, pullRing_prodMap_crossRing, pullRing_cls,
      pullRing_cls]
  · rw [map_mul, map_pow, map_add, map_one, pullRing_cls, pullRing_cls, pull_map_normPower,
      pull_map_firstClass]

end InfiniteWreathSquare

namespace ProjectionBundle

open InfiniteWreathSquare

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {E : ProjectionBundle X V} {n : ℕ}

/-- **The total Stiefel–Whitney class of the wreath square** (Theorem 7.16 of arXiv:2004.12350). For
a real vector bundle `E` of rank `n` over a space `X`,
`w(S²E) = ∑_{0 ≤ r < s ≤ n} T(w_r(E) × w_s(E)) + ∑_{0 ≤ r ≤ n} P(w_r(E)) (1 + f)^{n-r}`
in `H*((X × X × S^∞)/±; 𝔽₂)`, where `f` is the class of the double cover, `T` its transfer and `P`
the power operation. -/
theorem HasRank.totalSW_infiniteWreath (hr : E.HasRank n) :
    hr.infiniteWreath.totalSW =
      ∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
          transferClass X (crossRing (cls r (hr.sw r)) (cls s (hr.sw s))) +
        ∑ r ∈ Finset.range (n + 1),
          cls (2 * r) (normPower (hr.sw r)) * (1 + cls 1 (firstClass X)) ^ (n - r) := by
  have hU : (universal V n).HasRank n := hasRank_universal
  have h : hU.infiniteWreath.totalSW = classSum n hU.sw :=
    eq_of_pullRing_ofFinite (Grassmannian.finite_cohomology n) fun k ↦ by
      rw [hU.pullRing_ofFinite_totalSW, hU.totalSW_wreath, pullRing_ofFinite_classSum]
      rfl
  have h1 := congrArg (pullRing (map hr.classify)) h
  have h3 : (fun i ↦ pull hr.classify R i (hU.sw i)) = hr.sw :=
    funext fun i ↦ hr.pull_sw hU hr.toUniversal i
  rw [hr.pullRing_map_totalSW_infiniteWreath hU hr.toUniversal, pullRing_map_classSum, h3] at h1
  exact h1

/-- **The wreath square of a line bundle** (the case `n = 1` of Theorem 7.16 of arXiv:2004.12350):
`w(S²E) = 1 + f + T(1 × w₁(E)) + P(w₁(E))`. -/
theorem HasRank.totalSW_infiniteWreath_line (hr : E.HasRank 1) :
    hr.infiniteWreath.totalSW = 1 + cls 1 (firstClass X) +
      transferClass X (crossRing 1 (cls 1 (hr.sw 1))) + cls (2 * 1) (normPower (hr.sw 1)) := by
  have h3 : (cls 0 (hr.sw 0) : HRing X) = 1 := cls_one
  have h4 : (cls (2 * 0) (normPower (hr.sw 0)) : HRing (InfiniteWreathSquare X)) = 1 :=
    (congrArg (cls (2 * 0)) (normPower_one X)).trans cls_one
  rw [hr.totalSW_infiniteWreath]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h3, h4, one_mul, Nat.sub_zero,
    pow_one, Nat.sub_self, pow_zero, mul_one]
  rw [← add_assoc, add_comm (transferClass X _)]

/-- The component of degree `2n` in Theorem 7.16. -/
theorem HasRank.sw_infiniteWreath_top (hr : E.HasRank n) :
    hr.infiniteWreath.sw (2 * n) = normPower (hr.sw n) := by
  have hU : (universal V n).HasRank n := hasRank_universal
  have h : hU.infiniteWreath.sw (2 * n) = normPower (hU.sw n) :=
    (bijective_pull_ofFinite (Grassmannian.finite_cohomology n)
      (Nat.lt_succ_self (2 * n))).injective (by
        rw [hU.pull_ofFinite_sw, hU.sw_wreath_top, pull_ofFinite_normPower])
  have h1 := congrArg (pull (map hr.classify) R (2 * n)) h
  rwa [hr.infiniteWreath.pull_sw hU.infiniteWreath (infiniteWreathMap hr.toUniversal),
    pull_map_normPower, hr.pull_sw hU hr.toUniversal] at h1

/-- **Corollary 7.18 of arXiv:2004.12350**: if `w_n(E) ≠ 0` for a bundle `E` of rank `n`, then
`w_{2n}(S²E) ≠ 0`. -/
theorem HasRank.sw_infiniteWreath_top_ne_zero (hr : E.HasRank n) (h : hr.sw n ≠ 0) :
    hr.infiniteWreath.sw (2 * n) ≠ 0 := by
  rw [hr.sw_infiniteWreath_top]
  exact normPower_ne_zero h

/-- For a bundle `E` of rank `n` the class `w_{2n}(S²E)` vanishes if and only if `w_n(E)` does. -/
theorem HasRank.sw_infiniteWreath_top_eq_zero_iff (hr : E.HasRank n) :
    hr.infiniteWreath.sw (2 * n) = 0 ↔ hr.sw n = 0 := by
  refine ⟨fun h ↦ by_contra fun h1 ↦ hr.sw_infiniteWreath_top_ne_zero h1 h, fun h ↦ ?_⟩
  rw [hr.sw_infiniteWreath_top, h, normPower_zero]

end ProjectionBundle

end TopComb
