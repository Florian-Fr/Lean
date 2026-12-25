module

public import TopComb.WreathSquare.Bundle
public import TopComb.WreathSquare.Diagonal

/-!
# The classes of the wreath square of a bundle on the diagonal

Let `E` be a vector bundle of rank `r` over `X`, given as a family of projections, let `S²E` be its
wreath square over `WreathSquare X k = (X × X × S^k)/±`, and let `f` be the class of the double
cover. Along the diagonal `δ : X × ℝP^k → WreathSquare X k` the bundle `S²E` restricts to
`E ⊕ E ⊗ σ`, so that, with the generator `t` of `H¹(ℝP^k; 𝔽₂)`,

`δ^* w(S²E) = w(E) · ∑ w_i(E) (1 + t)^{r-i}` (`HasRank.pullRing_diagonal_totalSW_wreath`).

Suppose that `Hⁱ(X; 𝔽₂) = 0` for `i > n`. The normalized class `u(E) = w(S²E) (1 + f)^{n-r}`
(`HasRank.normalizedSW`) does not change if a trivial bundle is added to `E`, in the following
sense: its restriction `δ^* u(E) = w(E) · ∑_{i ≤ n} w_i(E) (1 + t)^{n-i}` does not depend on `r`
(`HasRank.pullRing_diagonal_normalizedSW`), and its components of degree greater than `2n` vanish
(`HasRank.pull_diagonal_normalizedSW_eq_zero`). On a fibre `X × X` the class `u(E)` is
`w(E) × w(E)`, and its component of degree `2n` is `w_n(E) × w_n(E)`
(`HasRank.pull_fibre_normalizedSW`).

`WreathSquare.one_add_pow_mul_apply`: if the components of `z` of degree greater than `2n` vanish,
then the component of `(1 + f)^m z` of degree `k + 2n` is `C(m, k) f^k z_{2n}`.
-/

@[expose] public section

noncomputable section

open Topology Module
open TopComb.Height TopComb.Height.DoubleCover TopComb.Examples
open TopComb.Postnikov (pull pull_comp pull_id)

namespace TopComb

/-! ### Degrees in the cohomology ring -/

namespace Height

variable {X : Type} [TopologicalSpace X]

/-- If the components of `z` of degree greater than `a` and those of `z'` of degree greater than `b`
vanish, then so do the components of `z z'` of degree greater than `a + b`. -/
theorem mul_apply_eq_zero {z z' : HRing X} {a b : ℕ} (hz : ∀ i, a < i → z i = 0)
    (hz' : ∀ i, b < i → z' i = 0) {i : ℕ} (hi : a + b < i) : (z * z') i = 0 := by
  rw [mul_apply_antidiagonal]
  refine Finset.sum_eq_zero fun p _ => ?_
  have h := Finset.mem_antidiagonal.1 p.2
  rcases lt_or_ge a p.1.1 with h1 | h1
  · rw [hz _ h1, map_zero, LinearMap.zero_apply]
  · rw [hz' _ (by omega), map_zero]

/-- The components of `(1 + a)^m` of degree greater than `m` vanish, for a class `a` of degree
one. -/
theorem one_add_cls_pow_apply_eq_zero (a : H X 1) (m : ℕ) :
    ∀ i, m < i → ((1 + cls 1 a) ^ m : HRing X) i = 0 := by
  induction m with
  | zero =>
    intro i hi
    rw [pow_zero, ← cls_one]
    exact cls_apply_ne hi.ne' _
  | succ m ih =>
    intro i hi
    rw [pow_succ]
    refine mul_apply_eq_zero ih (fun j hj => ?_) hi
    rw [DirectSum.add_apply, ← cls_one, cls_apply_ne (by omega), cls_apply_ne hj.ne', add_zero]

/-- The class `1 + a` is a unit if a power of the class `a` of degree one vanishes. -/
def oneAddUnit (a : H X 1) (h : IsNilpotent (cls 1 a : HRing X)) : (HRing X)ˣ :=
  h.isUnit_one_add.unit

@[simp] theorem coe_oneAddUnit (a : H X 1) (h : IsNilpotent (cls 1 a : HRing X)) :
    (oneAddUnit a h : HRing X) = 1 + cls 1 a := rfl

theorem isNilpotent_cls {a : H X 1} {m : ℕ} (h : mono a m = 0) :
    IsNilpotent (cls 1 a : HRing X) := ⟨m, by rw [← cls_mono, h, map_zero]⟩

theorem isNilpotent_cls_pull {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {a : H X 1}
    (h : IsNilpotent (cls 1 a : HRing X)) : IsNilpotent (cls 1 (pull g R 1 a) : HRing Y) := by
  rw [← pullRing_cls]
  exact h.map (pullRing g)

/-- Naturality of the powers of `1 + a`, for integral exponents. -/
theorem pullRing_oneAddUnit_zpow {Y : Type} [TopologicalSpace Y] (g : C(Y, X)) {a : H X 1}
    {b : H Y 1} (h : IsNilpotent (cls 1 a : HRing X)) (h' : IsNilpotent (cls 1 b : HRing Y))
    (hab : pull g R 1 a = b) (z : ℤ) :
    pullRing g (oneAddUnit a h ^ z : (HRing X)ˣ) = (oneAddUnit b h' ^ z : (HRing Y)ˣ) := by
  have h1 : Units.map (pullRing g : HRing X →* HRing Y) (oneAddUnit a h) = oneAddUnit b h' :=
    Units.ext (by
      change pullRing g (1 + cls 1 a) = 1 + cls 1 b
      rw [map_add, map_one, pullRing_cls, hab])
  rw [← h1, ← map_zpow]
  rfl

end Height

/-! ### The restriction of the wreath square to the diagonal -/

namespace ProjectionBundle

open WreathSquare

section Diagonal

variable {X V : Type} [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (E : ProjectionBundle X V) (k : ℕ)

/-- The double cover `X × S^k → X × ℝP^k`, as a pullback of the antipodal cover. -/
abbrev DiagonalCover (X : Type) [TopologicalSpace X] (k : ℕ) : Type :=
  ConnectedCover.Pull (Geometry.antipodal_principal k) (.snd : C(X × RP k, RP k))

/-- The class of the double cover `X × S^k → X × ℝP^k`: the pullback `t` of the generator of
`H¹(ℝP^k; 𝔽₂)`. -/
def diagonalClass (X : Type) [TopologicalSpace X] (k : ℕ) : H (X × RP k) 1 :=
  pull (.snd : C(X × RP k, RP k)) R 1 (Geometry.antipodalClass k)

theorem w₁_diagonalCover (X : Type) [TopologicalSpace X] (k : ℕ) :
    w₁ (ConnectedCover.Pull.quotient (Geometry.antipodal_principal k)
      (.snd : C(X × RP k, RP k))) = diagonalClass X k :=
  (w₁_natural (ConnectedCover.Pull.quotient _ _) (Geometry.antipodal_principal k)
    (ConnectedCover.Pull.snd _ _) (.snd : C(X × RP k, RP k)) (fun a => a.2.symm)
      fun _ => rfl).symm

/-- The bundle `E ⊗ σ` over `X × ℝP^k`, where `σ` is the canonical line bundle of `ℝP^k`. -/
def diagonalTwist : ProjectionBundle (X × RP k) (PiLp 2 (fun _ : Fin (k + 1) => V)) :=
  (E.pullback .fst).twist (ConnectedCover.Pull.quotient (Geometry.antipodal_principal k)
      (.snd : C(X × RP k, RP k)))
    ((sphereVec k).comp (ConnectedCover.Pull.snd _ _)) (fun _ => norm_sphereVec _)
    fun _ => sphereVec_neg_one_smul _

theorem mem_fiber_diagonalTwist {E : ProjectionBundle X V} {k : ℕ} {x : X} {s : Sphere k}
    {w : PiLp 2 (fun _ : Fin (k + 1) => V)} :
    w ∈ (E.diagonalTwist k).fiber (x, projection k s) ↔
      ∃ v ∈ E.fiber x, tensorVec V (sphereVec k s) v = w :=
  mem_fiber_twist (E.pullback .fst) (ConnectedCover.Pull.quotient _ _) _ _ _
    (a := (⟨((x, projection k s), s), rfl⟩ : DiagonalCover X k))

variable {E} in
theorem HasRank.diagonalTwist {r : ℕ} (hr : E.HasRank r) : (E.diagonalTwist k).HasRank r :=
  (hr.pullback .fst).twist _ _ _ _

/-- **The restriction of `S²E` to the diagonal** is `E ⊕ E ⊗ σ`: the two bundles over `X × ℝP^k`
have the same fibres. -/
def diagonalMap : FiberMap (diagonal X k)
    ((E.pullback (.fst : C(X × RP k, X))).sum (E.diagonalTwist k)) (E.wreath k) where
  op := .const _ (.id ℝ _)
  mem := by
    rintro ⟨x, q⟩ v hv
    obtain ⟨s, rfl⟩ := exists_projection q
    obtain ⟨h1, h2⟩ := (mem_fiber_sum _).1 hv
    obtain ⟨b, hb, h2⟩ := mem_fiber_diagonalTwist.1 h2
    rw [diagonal_projection]
    have ha : v.fst ∈ E.fiber x := h1
    refine (E.mem_fiber_wreath k).2 ⟨WithLp.toLp 2 ((√2)⁻¹ • (v.fst + b), (√2)⁻¹ • (v.fst - b)),
      mem_fiber_wreathCover.2 ⟨(E.fiber x).smul_mem _ (add_mem ha hb),
        (E.fiber x).smul_mem _ (sub_mem ha hb)⟩, ?_⟩
    have h : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 2⁻¹ := by
      rw [← sq, inv_pow, Real.sq_sqrt zero_le_two]
    have h3 : ∀ w, wreathOps X V k (x, x, s) w = wreathOp V (sphereVec k s) w := fun _ => rfl
    refine (h3 _).trans ?_
    rw [wreathOp_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change (√2)⁻¹ • ((√2)⁻¹ • (v.fst + b) + (√2)⁻¹ • (v.fst - b)) = v.fst
      rw [← smul_add, smul_smul, h]
      module
    · refine Eq.trans (congrArg (tensorVec V (sphereVec k s)) ?_) h2
      change (√2)⁻¹ • ((√2)⁻¹ • (v.fst + b) - (√2)⁻¹ • (v.fst - b)) = b
      rw [← smul_sub, smul_smul, h]
      module
  inj _ _ _ h := h

variable {E} {r : ℕ}

/-- **The class of the wreath square on the diagonal**:
`δ^* w(S²E) = w(E) · ∑ w_i(E) (1 + t)^{r-i}`. -/
theorem HasRank.pullRing_diagonal_totalSW_wreath (hr : E.HasRank r) :
    pullRing (diagonal X k) (hr.wreath k).totalSW =
      pullRing (.fst : C(X × RP k, X)) hr.totalSW * ∑ i ∈ Finset.range (r + 1),
        pullRing (.fst : C(X × RP k, X)) (cls i (hr.sw i)) *
          (1 + cls 1 (diagonalClass X k)) ^ (r - i) := by
  rw [((hr.pullback .fst).sum (hr.diagonalTwist k)).pullRing_totalSW (hr.wreath k)
    (E.diagonalMap k), (hr.pullback .fst).totalSW_sum (hr.diagonalTwist k),
    (hr.pullback .fst).pullRing_totalSW hr (.ofPullback E .fst)]
  refine congrArg _ (((hr.pullback .fst).totalSW_twist _ _ _ _).trans ?_)
  rw [w₁_diagonalCover]
  exact Finset.sum_congr rfl fun i _ => by rw [pullRing_cls, hr.sw_pullback]

end Diagonal

/-! ### The normalized class -/

section Normalized

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {E : ProjectionBundle X V} {r : ℕ}

theorem isNilpotent_firstClass (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsNilpotent (cls 1 (firstClass X k) : HRing (WreathSquare X k)) :=
  isNilpotent_cls (mono_firstClass_eq_zero X k)

theorem isNilpotent_diagonalClass (X : Type) [TopologicalSpace X] (k : ℕ) :
    IsNilpotent (cls 1 (diagonalClass X k) : HRing (X × RP k)) := by
  rw [diagonalClass, ← pull_diagonal_firstClass]
  exact isNilpotent_cls_pull _ (isNilpotent_firstClass X k)

/-- **The normalized class** `u(E) = w(S²E) (1 + f)^{n-r}` of a bundle `E` of rank `r`, where `f` is
the class of the double cover. The exponent may be negative, as `f` is nilpotent. -/
def HasRank.normalizedSW (hr : E.HasRank r) (n k : ℕ) : HRing (WreathSquare X k) :=
  (hr.wreath k).totalSW *
    (oneAddUnit _ (isNilpotent_firstClass X k) ^ ((n : ℤ) - r) : (HRing (WreathSquare X k))ˣ)

/-- `w(S²E) (1 + f)^c = u(E) (1 + f)^m` if `m + n = r + c`. -/
theorem HasRank.totalSW_wreath_mul_pow (hr : E.HasRank r) {n c m : ℕ} (h : m + n = r + c) (k : ℕ) :
    (hr.wreath k).totalSW * (1 + cls 1 (firstClass X k)) ^ c =
      hr.normalizedSW n k * (1 + cls 1 (firstClass X k)) ^ m := by
  rw [normalizedSW, mul_assoc, ← coe_oneAddUnit _ (isNilpotent_firstClass X k),
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← zpow_natCast, ← zpow_natCast, ← zpow_add]
  congr 4
  omega

/-- Naturality of the normalized class. -/
theorem HasRank.pullRing_normalizedSW {E' : ProjectionBundle Y W} (hr : E.HasRank r)
    (hr' : E'.HasRank r) {g : C(X, Y)} (φ : FiberMap g E E') {k l : ℕ}
    (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) (n : ℕ) :
    pullRing (mapOdd g ι hι) (hr'.normalizedSW n l) = hr.normalizedSW n k := by
  rw [normalizedSW, map_mul, hr.pullRing_totalSW_wreath hr' φ,
    pullRing_oneAddUnit_zpow _ _ (isNilpotent_firstClass X k) (pull_mapOdd_firstClass g ι hι)]
  rfl

/-- The normalized classes are compatible with odd maps of spheres. -/
theorem HasRank.pullRing_mapSphere_normalizedSW (hr : E.HasRank r) {k l : ℕ}
    (ι : C(Sphere k, Sphere l)) (hι : ∀ s, ι (-s) = -ι s) (n : ℕ) :
    pullRing (mapSphere X ι hι) (hr.normalizedSW n l) = hr.normalizedSW n k :=
  hr.pullRing_normalizedSW hr (.id E) ι hι n

/-- The normalized classes are compatible with the inclusions given by the equators. -/
theorem HasRank.pull_inclusion_normalizedSW (hr : E.HasRank r) (n k j : ℕ) :
    pull (inclusion X k) R j (hr.normalizedSW n (k + 1) j) = hr.normalizedSW n k j := by
  rw [← pullRing_apply]
  exact congrArg (fun z : HRing _ => z j) (hr.pullRing_mapSphere_normalizedSW _ equator_neg n)

/-- **The normalized class on the diagonal.** If `Hⁱ(X; 𝔽₂) = 0` for `i > n`, then
`δ^* u(E) = w(E) · ∑_{i ≤ n} w_i(E) (1 + t)^{n-i}`. -/
theorem HasRank.pullRing_diagonal_normalizedSW (hr : E.HasRank r) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H X i)) (k : ℕ) :
    pullRing (diagonal X k) (hr.normalizedSW n k) =
      pullRing (.fst : C(X × RP k, X)) hr.totalSW * ∑ i ∈ Finset.range (n + 1),
        pullRing (.fst : C(X × RP k, X)) (cls i (hr.sw i)) *
          (1 + cls 1 (diagonalClass X k)) ^ (n - i) := by
  set U := oneAddUnit _ (isNilpotent_diagonalClass X k)
  let a : ℕ → HRing (X × RP k) := fun i => pullRing .fst (cls i (hr.sw i))
  have key : ∀ m ≤ n + r, (∀ i, m < i → a i = 0) → (∑ i ∈ Finset.range (m + 1),
      a i * (1 + cls 1 (diagonalClass X k)) ^ (m - i)) * (U ^ ((n : ℤ) - m) : (HRing _)ˣ) =
        ∑ i ∈ Finset.range (n + r + 1), a i * (U ^ ((n : ℤ) - i) : (HRing (X × RP k))ˣ) := by
    intro m hm h0
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))
      fun i _ hi => by rw [h0 i (by simpa using hi), zero_mul]]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 : (1 + cls 1 (diagonalClass X k) : HRing (X × RP k)) = U := rfl
    have h3 : ((m - i : ℕ) : ℤ) + ((n : ℤ) - m) = (n : ℤ) - i := by omega
    rw [h1, ← Units.val_pow_eq_pow_val, mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add, h3]
  have hr0 : ∀ i, r < i → a i = 0 := fun i hi => by
    change pullRing _ (cls i (hr.sw i)) = 0
    rw [hr.sw_eq_zero hi, map_zero, map_zero]
  have hn0 : ∀ i, n < i → a i = 0 := fun i hi => by
    have := hX i hi
    change pullRing _ (cls i (hr.sw i)) = 0
    rw [Subsingleton.elim (hr.sw i) 0, map_zero, map_zero]
  rw [normalizedSW, map_mul, hr.pullRing_diagonal_totalSW_wreath, mul_assoc,
    pullRing_oneAddUnit_zpow _ _ (isNilpotent_diagonalClass X k) (pull_diagonal_firstClass X k)]
  have h2 := (key r (Nat.le_add_left r n) hr0).trans (key n (Nat.le_add_right n r) hn0).symm
  rw [sub_self, zpow_zero, Units.val_one, mul_one] at h2
  exact congrArg _ h2

/-- **Degrees of the normalized class on the diagonal.** If `Hⁱ(X; 𝔽₂) = 0` for `i > n`, then the
components of `δ^* u(E)` of degree greater than `2n` vanish. -/
theorem HasRank.pull_diagonal_normalizedSW_eq_zero (hr : E.HasRank r) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H X i)) (k : ℕ) {j : ℕ} (hj : 2 * n < j) :
    pull (diagonal X k) R j (hr.normalizedSW n k j) = 0 := by
  rw [← pullRing_apply, hr.pullRing_diagonal_normalizedSW hX]
  refine mul_apply_eq_zero (a := n) (b := n) (fun i hi => ?_) (fun i hi => ?_) (by omega)
  · have := hX i hi
    rw [pullRing_apply, Subsingleton.elim (hr.totalSW i) 0, map_zero]
  · rw [DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    refine mul_apply_eq_zero (a := m) (b := n - m) (fun i hi => ?_)
      (one_add_cls_pow_apply_eq_zero _ _) (by omega)
    rw [pullRing_cls, cls_apply_ne hi.ne']

/-- On a fibre `X × X` the normalized class is `w(E) × w(E)`. -/
theorem HasRank.pullRing_fibre_normalizedSW (hr : E.HasRank r) (n : ℕ) {k : ℕ} (s : Sphere k) :
    pullRing (fibre X s) (hr.normalizedSW n k) =
      pullRing (.fst : C(X × X, X)) hr.totalSW * pullRing (.snd : C(X × X, X)) hr.totalSW := by
  have h0 : IsNilpotent (cls 1 (0 : H (X × X) 1) : HRing (X × X)) := by
    rw [map_zero]
    exact IsNilpotent.zero
  have h1 : oneAddUnit _ h0 = 1 := Units.ext (by
    rw [coe_oneAddUnit, map_zero, add_zero, Units.val_one])
  rw [normalizedSW, map_mul, hr.pullRing_fibre_totalSW_wreath,
    pullRing_oneAddUnit_zpow _ _ h0 (pull_fibre_firstClass s), h1, one_zpow, Units.val_one, mul_one]

/-- **The component of degree `2n` of the normalized class** restricts to `w_n(E) × w_n(E)` on a
fibre `X × X`, if `Hⁱ(X; 𝔽₂) = 0` for `i > n`. -/
theorem HasRank.pull_fibre_normalizedSW (hr : E.HasRank r) {n : ℕ}
    (hX : ∀ i, n < i → Subsingleton (H X i)) {k : ℕ} (s : Sphere k) :
    pull (fibre X s) R (2 * n) (hr.normalizedSW n k (2 * n)) =
      cross (two_mul n).symm (hr.sw n) (hr.sw n) := by
  rw [← pullRing_apply, hr.pullRing_fibre_normalizedSW, mul_apply_antidiagonal,
    Finset.sum_eq_single ⟨(n, n), Finset.mem_antidiagonal.2 (two_mul n).symm⟩]
  · rw [pullRing_apply, pullRing_apply, totalSW_apply]
    rfl
  · rintro ⟨⟨a, b⟩, hab⟩ _ hne
    have h := Finset.mem_antidiagonal.1 hab
    rcases lt_or_ge n a with h1 | h1
    · have := hX a h1
      rw [pullRing_apply, Subsingleton.elim (hr.totalSW a) 0, map_zero, map_zero,
        LinearMap.zero_apply]
    · have h2 : n < b := by
        by_contra! h2
        exact hne (Subtype.ext (Prod.ext (by simp only at h ⊢; omega) (by simp only at h ⊢; omega)))
      have := hX b h2
      rw [pullRing_apply _ _ b, Subsingleton.elim (hr.totalSW b) 0, map_zero, map_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end Normalized

end ProjectionBundle

/-! ### Multiplication with powers of `1 + f` -/

/-- If the components of `z` of degree greater than `2n` vanish, then the component of `(1 + f)^m z`
of degree `k + 2n` is `C(m, k) f^k z_{2n}`. -/
theorem WreathSquare.one_add_pow_mul_apply {X : Type} [TopologicalSpace X] {k n q : ℕ}
    {z : HRing (WreathSquare X k)} (hz : ∀ j, 2 * n < j → z j = 0) (m : ℕ) (h : k + 2 * n = q) :
    ((1 + cls 1 (firstClass X k)) ^ m * z) q =
      (m.choose k : F) • cup h (mono (firstClass X k) k) (z (2 * n)) := by
  have h1 : ∀ i, (cls 1 (firstClass X k) ^ i * 1 ^ (m - i) * (m.choose i : HRing _)) =
      cls i ((m.choose i : F) • mono (firstClass X k) i) := fun i => by
    rw [one_pow, mul_one, ← cls_mono, map_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]
  have h2 : ∀ i, i ≠ k → (z * cls i ((m.choose i : F) • mono (firstClass X k) i)) q = 0 := by
    intro i hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [mul_cls_apply, dite_eq_left (by omega), hz _ (by omega), map_zero, LinearMap.zero_apply]
    · rw [mono_firstClass_eq_zero_of_lt X hi, smul_zero, map_zero, mul_zero]
      rfl
  have h3 : (z * cls k ((m.choose k : F) • mono (firstClass X k) k)) q =
      (m.choose k : F) • cup h (mono (firstClass X k) k) (z (2 * n)) := by
    have h4 : z * cls k ((m.choose k : F) • mono (firstClass X k) k) =
        cls k ((m.choose k : F) • mono (firstClass X k) k) * z := mul_comm _ _
    rw [h4, mul_apply_antidiagonal, Finset.sum_eq_single
      ⟨(k, 2 * n), Finset.mem_antidiagonal.2 h⟩]
    · rw [cls_apply_same, map_smul, LinearMap.smul_apply]
    · rintro ⟨⟨a, b⟩, hab⟩ _ hne
      have ha : a ≠ k := by
        rintro rfl
        have := Finset.mem_antidiagonal.1 hab
        exact hne (Subtype.ext (Prod.ext rfl (by simp only at this ⊢; omega)))
      rw [cls_apply_ne ha, map_zero, LinearMap.zero_apply]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [mul_comm, add_comm (1 : HRing _), add_pow, Finset.sum_congr rfl fun i _ => h1 i,
    Finset.mul_sum, DFinsupp.finsetSum_apply]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k fun i _ hi => h2 i hi, h3]
    exact fun h => absurd (Finset.mem_range.2 (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (not_le.1 hk), Nat.cast_zero, zero_smul]
    exact Finset.sum_eq_zero fun i hi => h2 i (by have := Finset.mem_range.1 hi; omega)

end TopComb
