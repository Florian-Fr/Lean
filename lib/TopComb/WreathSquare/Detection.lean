module

public import TopComb.WreathSquare.AdditiveDegrees
public import TopComb.WreathSquare.PowerDiagonal
public import TopComb.Cohomology.Projective.Detection
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Classes of `(X × X × S^k)/±` are detected on a fibre and on the diagonal

Let `X` be a space with finite dimensional cohomology groups `Hⁱ(X; 𝔽₂)`, `W = WreathSquare X k`.

**Theorem** (`eq_zero_of_pull_fibre_of_pull_diagonal`). For `n < k`, a class in `Hⁿ(W; 𝔽₂)` that
restricts to zero on a fibre `X × X` of `W → ℝP^k` and on the diagonal `X × ℝP^k` is zero.

Proof. In degrees `n < k` the projection `X × X × S^k → X × X` is an isomorphism in cohomology, so
the pullback of the class to `X × X × S^k` is zero. By the additive basis the class is a sum of
elements `P(v_i) f^{n - 2 d_i}` with `2 d_i < n`, where the classes `v_i ∈ H^{d_i}(X)` are part of a
basis. If the smallest degree of the `v_i` in the sum is `d`, then the coefficient of `t^{n - d}` in
the restriction of the sum to the diagonal is the sum of the `v_i` of degree `d`, since the
restriction of `P(v)` is `t^{|v|} v + ⋯` with a remainder of smaller degree in `t`.

* `pull_ext_of_fibre_of_diagonal`: two classes of degree `n < k` with the same restrictions agree.
* `eq_zero_of_compatible`: families of classes `x_k ∈ Hⁿ(WreathSquare X k; 𝔽₂)` compatible with the
  inclusions `WreathSquare X k → WreathSquare X (k + 1)`.

The method is that of N. E. Steenrod and D. B. A. Epstein, *Cohomology operations* (1962), Chapter
VII, and of Section 3 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

namespace TopComb

open Topology Examples Module
open TopComb.Postnikov (pull pull_comp pull_id)

namespace Height

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The powers `1, a, …, a^k` of a class of degree one with `a^k ≠ 0` are linearly independent. -/
theorem linearIndependent_cls_pow {a : H X 1} {k : ℕ} (h : mono a k ≠ 0) :
    LinearIndependent F fun j : Fin (k + 1) ↦ (cls 1 a : HRing X) ^ (j : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h1 : (∑ i, g i • (cls 1 a : HRing X) ^ (i : ℕ)) j = g j • mono a j := by
    rw [DirectSum.sum_apply, Finset.sum_eq_single j]
    · rw [← cls_mono, DirectSum.smul_apply, cls_apply_same]
    · intro i _ hij
      rw [← cls_mono, DirectSum.smul_apply, cls_apply_ne (fun h ↦ hij (Fin.ext h.symm)), smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have h2 : mono a j ≠ 0 := by
    intro h0
    refine h (cls_injective k ?_)
    rw [cls_mono, ← Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2), pow_add, ← cls_mono, h0, map_zero,
      zero_mul, map_zero]
  rw [hg] at h1
  exact (smul_eq_zero.mp h1.symm).resolve_right h2

/-- **Coefficients in `H*(X × Y)`.** For a basis `b` of `H*(X; 𝔽₂)` and linearly independent classes
`u_j` of `H*(Y; 𝔽₂)` there is a linear form on `H*(X × Y; 𝔽₂)` whose value on `∑ x_j × u_j` is the
coefficient of `b_i` in `x_j`, for given `i` and `j`. -/
theorem exists_coefficient (hY : ∀ p, Module.Finite F (H Y p)) {I J : Type*} [DecidableEq J]
    (b : Basis I F (HRing X)) {u : J → HRing Y} (hu : LinearIndependent F u) (i : I) (j : J) :
    ∃ l : HRing (X × Y) →ₗ[F] F, ∀ x j', l (crossRing x (u j')) =
      if j' = j then b.repr x i else 0 := by
  classical
  let c := Basis.extend hu.linearIndepOn_id
  let ε (j : J) : hu.linearIndepOn_id.extend (Set.subset_univ _) :=
    ⟨u j, hu.linearIndepOn_id.subset_extend _ ⟨j, rfl⟩⟩
  have hε : Function.Injective ε := fun j j' h ↦ hu.injective (congrArg Subtype.val h)
  have hc (j) : c (ε j) = u j := Basis.extend_apply_self _ _
  let B := crossBasis hY b c
  refine ⟨Finsupp.lapply (i, ε j) ∘ₗ B.repr.toLinearMap, fun x j' ↦ ?_⟩
  change B.repr (crossRing x (u j')) (i, ε j) = _
  have hx : x ∈ Submodule.span F (Set.range b) := b.span_eq ▸ Submodule.mem_top
  have hadd (y z : HRing X) :
      crossRing (y + z) (u j') = crossRing y (u j') + crossRing z (u j') := by
    rw [crossRing, map_add, add_mul]
    rfl
  induction hx using Submodule.span_induction with
  | zero =>
    have h0 : crossRing (0 : HRing X) (u j') = 0 := by rw [crossRing, map_zero, zero_mul]
    rw [h0, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, ite_self]
  | add y z _ _ hy hz =>
    rw [hadd, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hy, hz]
    split_ifs
    · rfl
    · exact add_zero _
  | smul r y _ hy =>
    rcases bit r with rfl | rfl
    · have h0 : crossRing (0 : HRing X) (u j') = 0 := by rw [crossRing, map_zero, zero_mul]
      rw [zero_smul, h0, map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, ite_self]
    · rwa [one_smul]
  | mem y hy =>
    obtain ⟨i', rfl⟩ := hy
    rw [← hc, ← crossBasis_apply hY b c, Basis.repr_self, Basis.repr_self, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases hj : j' = j
    · subst hj
      simp only [Prod.mk.injEq, and_true, ite_true]
    · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj (hε (Prod.mk_inj.mp h).2)]

end Height

namespace WreathSquare

open Height Height.DoubleCover IsSwapSequence

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-! ### The cohomology of `ℝP^k` -/

theorem finite_cohomology_projective (k p : ℕ) : Module.Finite F (H (RP k) p) := by
  obtain ⟨s⟩ := sphere_nonempty 0
  have h0 (i : ℕ) : Module.Finite F (H Unit i) :=
    have := finite_sphere 0 i
    Module.Finite.of_injective (pull (.const (Sphere 0) () : C(Sphere 0, Unit)) R i).hom
      (Function.LeftInverse.injective (g := pull (.const Unit s) R i) fun a ↦ by
        rw [← pull_comp]
        exact pull_id a)
  have := finite_cohomology (k := k) h0 p
  exact Module.Finite.equiv (pullEquiv (homeomorphProjective Unit k) p).symm

/-- The powers `1, t, …, t^k` of the generator `t ∈ H¹(ℝP^k; 𝔽₂)` are linearly independent. -/
theorem linearIndependent_antipodalClass_pow (k : ℕ) : LinearIndependent F
    fun j : Fin (k + 1) ↦ (cls 1 (Geometry.antipodalClass k) : HRing (RP k)) ^ (j : ℕ) := by
  refine linearIndependent_cls_pow ?_
  rw [← transfer_sphereClass]
  intro h
  have h1 := transfer_sphereClass k
  rw [h] at h1
  cases k with
  | zero =>
    have : Nonempty (RP 0) := (sphere_nonempty 0).map (projection 0)
    exact Height.one_ne_zero h1.symm
  | succ k => exact (Geometry.antipodal_power_iff (k + 1) k).mpr (Nat.lt_succ_self k) h1.symm

/-! ### Degrees less than `k` -/

theorem exists_coverClass_cls (e : Fin 2) {n : ℕ} (b : H (X × X) n) :
    ∃ a, coverClass X k e (cls n b) = cls (n + e * k) a := by
  fin_cases e
  · refine ⟨(coverClass X k 0 (cls n b) : HRing _) (n + 0 * k), ?_⟩
    change coverClass X k 0 _ = cls (n + 0 * k) _
    rw [coverClass_zero, pullRing_cls, ← cls_congr (show n = n + 0 * k by omega), cls_apply_same]
  · change ∃ a, coverClass X k 1 _ = cls (n + 1 * k) a
    rw [coverClass_one, pullRing_cls, pullRing_cls, cls_mul (show n + k = n + 1 * k by omega)]
    exact ⟨_, rfl⟩

/-- A class of degree `n < k` of `X × X × S^k` is the pullback of its restriction to a slice. -/
theorem Cover.pull_toProd_pull_slice (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k)
    (s : Sphere k) (y : H (Cover X k) n) :
    pull Cover.toProd R n (pull (Cover.slice X s) R n y) = y := by
  let b := homogeneousBasis (X := X) fun p ↦ finBasis F (H X p)
  let B := coverBasis (k := k) (by omega) hX b
  let d (q : ((Σ p, Fin (finrank F (H X p))) × Σ p, Fin (finrank F (H X p))) × Fin 2) : ℕ :=
    q.1.1.1 + q.1.2.1 + q.2 * k
  have hB (i j) (e : Fin 2) : B ((i, j), e) = coverClass X k e (cls (i.1 + j.1)
      (cross rfl (finBasis F (H X i.1) i.2) (finBasis F (H X j.1) j.2))) := by
    rw [coverBasis_apply, homogeneousBasis_apply, homogeneousBasis_apply, crossRing_cls rfl]
  have h0 (z : H (X × X) n) :
      pull Cover.toProd R n (pull (Cover.slice X s) R n (pull (Cover.toProd (k := k)) R n z)) =
        pull (Cover.toProd (k := k)) R n z := by
    rw [← pull_comp (Cover.slice X s)]
    exact congrArg _ (pull_id z)
  have h1 (q) : ∃ a, B q = cls (d q) a := by
    obtain ⟨⟨i, j⟩, e⟩ := q
    rw [hB]
    exact exists_coverClass_cls e _
  let φ : H (Cover X k) n →ₗ[F] H (Cover X k) n :=
    (pull Cover.toProd R n).hom ∘ₗ (pull (Cover.slice X s) R n).hom
  suffices h : φ = LinearMap.id from LinearMap.congr_fun h y
  refine (degreeBasis B h1 n).ext fun q ↦ ?_
  obtain ⟨⟨⟨i, j⟩, e⟩, hq⟩ := q
  have he : e = 0 := by
    by_contra he
    obtain rfl : e = 1 := by omega
    have : i.1 + j.1 + 1 * k = n := hq
    omega
  subst he
  obtain rfl : i.1 + j.1 = n := by
    have : i.1 + j.1 + 0 * k = n := hq
    omega
  rw [degreeBasis_apply, hB, coverClass_zero, pullRing_cls, cls_apply_same]
  exact h0 _

/-- A class of degree `n < k` of `WreathSquare X k` that restricts to zero on a fibre `X × X` is
mapped to zero in the cohomology of `X × X × S^k`. -/
theorem pull_mk_eq_zero_of_pull_fibre (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k)
    (s : Sphere k) {x : H (WreathSquare X k) n} (hx : pull (fibre X s) R n x = 0) :
    pull mk R n x = 0 := by
  rw [← Cover.pull_toProd_pull_slice hX hn s (pull mk R n x), ← pull_comp (Cover.slice X s) mk]
  exact (congrArg _ hx).trans (map_zero _)

/-! ### The theorem -/

/-- `δ^*(P(v) f^j)` in terms of the products of the classes `Sqⁱ v` and of the powers of `t`. -/
theorem pullRing_diagonal_powerOp_mul_pow {j : ℕ} (a : H X j) (m : ℕ) :
    pullRing (diagonal X k) (cls (2 * j) (powerOp k a) * cls 1 (firstClass X k) ^ m) =
      ∑ i ∈ Finset.range (j + 1), crossRing (cls (j + i) (sq i a))
        (cls 1 (Geometry.antipodalClass k) ^ (j - i + m)) := by
  rw [map_mul, map_pow, pullRing_diagonal_powerOp, pullRing_cls (diagonal X k) 1,
    pull_diagonal_firstClass, ← pullRing_cls, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [crossRing, map_pow, pow_add]
  ring

/-- Multiples of `f` of degree at most `k` are determined by their restriction to the diagonal. This
is the version with a given homogeneous basis of `H*(X; 𝔽₂)`. -/
theorem firstClass_mul_eq_zero_of_basis {I : Type*} [LinearOrder I]
    (hX : ∀ p, Module.Finite F (H X p)) {d : I → ℕ} {v : ∀ i, H X (d i)} (b : Basis I F (HRing X))
    (hb : ∀ i, b i = cls (d i) (v i)) {m : ℕ} (hm : m < k) (y : H (WreathSquare X k) m)
    (h : pullRing (diagonal X k) (cls 1 (firstClass X k) * cls m y) = 0) :
    cls 1 (firstClass X k) * cls m y = 0 := by
  classical
  have hk : 1 ≤ k := by omega
  let W := powerBasis hk hX b hb
  have hW (s) : ∃ a, W s = cls (basisDegree d k s) a := exists_powerBasis_eq_cls hk hX b hb s
  let B := degreeBasis W hW m
  have := finite_cohomology (k := k) hX m
  have hfin : Finite {s // basisDegree d k s = m} := Module.Finite.finite_basis B
  have := Fintype.ofFinite {s // basisDegree d k s = m}
  let c := B.repr y
  have hy : cls m y = ∑ s, c s • W s.1 := by
    conv_lhs => rw [← B.sum_repr y, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, cls_degreeBasis]
  have hy' : cls 1 (firstClass X k) * cls m y = ∑ s, c s • (cls 1 (firstClass X k) * W s.1) := by
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ mul_smul_comm _ _ _
  have hinr (q : Pairs I) (e : Fin 2) : cls 1 (firstClass X k) * W (.inr (q, e)) = 0 := by
    rw [powerBasis_inr, firstClass_mul_transferClass]
  have hinl (i : I) (j : Fin (k + 1)) : cls 1 (firstClass X k) * W (.inl (i, j)) =
      cls (2 * d i) (powerOp k (v i)) * cls 1 (firstClass X k) ^ (j + 1 : ℕ) := by
    rw [powerBasis_inl, pow_succ]
    ring
  -- it is enough that the coefficients of the elements `P(v_i) f^j` are zero
  suffices hc : ∀ D (s : {s // basisDegree d k s = m}) i j, s.1 = .inl (i, j) → d i = D → c s = 0 by
    rw [hy']
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    obtain ⟨⟨i, j⟩ | ⟨q, e⟩, hs⟩ := s
    · rw [hc _ ⟨.inl (i, j), hs⟩ i j rfl rfl, zero_smul]
    · rw [hinr, smul_zero]
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    rintro ⟨s₀, hd₀⟩ i₀ j₀ rfl hD
    have hd₀' : 2 * d i₀ + (j₀ : ℕ) = m := hd₀
    -- the coefficient of `v_{i₀} ⊗ t^{m + 1 - D}`
    obtain ⟨l, hl⟩ := exists_coefficient (finite_cohomology_projective k) b
      (linearIndependent_antipodalClass_pow k) i₀ ⟨m + 1 - D, by omega⟩
    have hl' (x : HRing X) (e : ℕ) (he : e ≤ k) :
        l (crossRing x (cls 1 (Geometry.antipodalClass k) ^ e)) =
          if e = m + 1 - D then b.repr x i₀ else 0 := by
      have := hl x ⟨e, by omega⟩
      simpa only [Fin.mk.injEq] using this
    have key (i : I) (j : Fin (k + 1)) (hi : 2 * d i + (j : ℕ) = m) (hDi : D ≤ d i) :
        l (pullRing (diagonal X k) (cls 1 (firstClass X k) * W (.inl (i, j)))) =
          if i = i₀ then 1 else 0 := by
      have hv : (cls (d i + 0) (sq 0 (v i)) : HRing X) = b i :=
        (congrArg (cls (d i)) (sq_zero_eq (v i))).trans (hb i).symm
      rw [hinl, pullRing_diagonal_powerOp_mul_pow, map_sum, Finset.sum_eq_single 0]
      · rw [hl' _ _ (by omega), hv, Basis.repr_self, Finsupp.single_apply]
        by_cases h0 : i = i₀
        · subst h0
          rw [ite_eq_left rfl, ite_eq_left (by omega)]
        · rw [ite_eq_right h0, ite_self]
      · intro r hr hr0
        have := Finset.mem_range.mp hr
        rw [hl' _ _ (by omega), ite_eq_right (by omega)]
      · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim
    have h1 := congrArg l h
    rw [hy', map_sum, map_sum, map_zero, Finset.sum_eq_single ⟨.inl (i₀, j₀), hd₀⟩] at h1
    · rw [← pullLinear_apply, map_smul, map_smul, pullLinear_apply, key i₀ j₀ hd₀' hD.ge,
        ite_eq_left rfl, smul_eq_mul, mul_one] at h1
      exact h1
    · rintro ⟨⟨i, j⟩ | ⟨q, e⟩, hs⟩ - hne
      · have hs' : 2 * d i + (j : ℕ) = m := hs
        rcases lt_or_ge (d i) D with hi | hi
        · rw [ih _ hi ⟨.inl (i, j), hs⟩ i j rfl rfl, zero_smul, map_zero, map_zero]
        · rw [← pullLinear_apply, map_smul, map_smul, pullLinear_apply, key i j hs' hi,
            ite_eq_right, smul_zero]
          rintro rfl
          exact hne (Subtype.ext (congrArg (fun j ↦ Sum.inl (i, j)) (Fin.ext (by omega))))
      · rw [hinr, smul_zero, map_zero, map_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **Detection on the diagonal.** Multiples of `f` of degree at most `k` of `WreathSquare X k` are
determined by their restriction to the diagonal. -/
theorem firstClass_mul_eq_zero_of_pull_diagonal (hX : ∀ p, Module.Finite F (H X p)) {m : ℕ}
    (hm : m < k) (y : H (WreathSquare X k) m)
    (h : pullRing (diagonal X k) (cls 1 (firstClass X k) * cls m y) = 0) :
    cls 1 (firstClass X k) * cls m y = 0 :=
  @firstClass_mul_eq_zero_of_basis X _ k _ (IsWellOrder.linearOrder WellOrderingRel) hX
    Sigma.fst _ (homogeneousBasis fun p ↦ finBasis F (H X p)) (homogeneousBasis_apply _) m hm y h

/-- **Detection on a fibre and on the diagonal.** Let the groups `Hⁱ(X; 𝔽₂)` be finite dimensional.
A class of `(X × X × S^k)/±` of degree `n < k` that restricts to zero on a fibre `X × X` and on the
diagonal `X × ℝP^k` is zero. -/
theorem eq_zero_of_pull_fibre_of_pull_diagonal (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k)
    (s : Sphere k) {x : H (WreathSquare X k) n} (hfibre : pull (fibre X s) R n x = 0)
    (hdiagonal : pull (diagonal X k) R n x = 0) : x = 0 := by
  have h := pull_mk_eq_zero_of_pull_fibre hX hn s hfibre
  cases n with
  | zero => exact pull_injective_zero isQuotientCoveringMap_mk h
  | succ m =>
    obtain ⟨y, hy⟩ := exists_w₁_cup_eq isQuotientCoveringMap_mk (add_comm 1 m) h
    have h1 : cls (m + 1) x = cls 1 (firstClass X k) * cls m y := by
      rw [cls_mul (add_comm 1 m)]
      exact congrArg _ hy.symm
    refine cls_injective _ ?_
    rw [map_zero, h1]
    refine firstClass_mul_eq_zero_of_pull_diagonal hX (by omega) y ?_
    rw [← h1, pullRing_cls, hdiagonal, map_zero]

/-- Two classes of `(X × X × S^k)/±` of degree `n < k` with the same restrictions to a fibre and to
the diagonal are equal. -/
theorem pull_ext_of_fibre_of_diagonal (hX : ∀ p, Module.Finite F (H X p)) (hn : n < k)
    (s : Sphere k) {x y : H (WreathSquare X k) n}
    (hfibre : pull (fibre X s) R n x = pull (fibre X s) R n y)
    (hdiagonal : pull (diagonal X k) R n x = pull (diagonal X k) R n y) : x = y := by
  refine sub_eq_zero.mp (eq_zero_of_pull_fibre_of_pull_diagonal hX hn s ?_ ?_)
  · rw [map_sub, hfibre, sub_self]
  · rw [map_sub, hdiagonal, sub_self]

/-- If a property of the numbers `k` holds for all `k > n`, and for `k` if it holds for `k + 1`,
then it holds for all `k`. -/
theorem forall_of_forall_lt {p : ℕ → Prop} (n : ℕ) (h : ∀ k, n < k → p k)
    (hs : ∀ k, p (k + 1) → p k) (k : ℕ) : p k := by
  have h1 (l : ℕ) : p (k + l) → p k := by
    induction l with
    | zero => exact id
    | succ l ih => exact fun h ↦ ih (hs _ h)
  exact h1 (n + 1) (h _ (by omega))

/-- **Compatible families.** Classes `x_k ∈ Hⁿ(WreathSquare X k; 𝔽₂)` that are compatible with the
inclusions `WreathSquare X k → WreathSquare X (k + 1)` are zero, if they restrict to zero on the
fibres and on the diagonals for `k > n`. -/
theorem eq_zero_of_compatible (hX : ∀ p, Module.Finite F (H X p))
    (x : ∀ k, H (WreathSquare X k) n) (hx : ∀ k, pull (inclusion X k) R n (x (k + 1)) = x k)
    (hfibre : ∀ k, n < k → ∃ s, pull (fibre X s) R n (x k) = 0)
    (hdiagonal : ∀ k, n < k → pull (diagonal X k) R n (x k) = 0) (k : ℕ) : x k = 0 := by
  refine forall_of_forall_lt (p := fun k ↦ x k = 0) n (fun k hk ↦ ?_) (fun k h ↦ ?_) k
  · obtain ⟨s, hs⟩ := hfibre k hk
    exact eq_zero_of_pull_fibre_of_pull_diagonal hX hk s hs (hdiagonal k hk)
  · rw [← hx, h, map_zero]

end WreathSquare

end TopComb
