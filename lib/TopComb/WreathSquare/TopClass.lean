module

public import TopComb.WreathSquare.Cohomology
public import TopComb.Cohomology.ModTwo.CrossSquare
import TopComb.Index.SphereDegree

@[expose] public section

/-!
# The top class of `(X × X × S^k)/±`

Let `X` be a space with `Hⁱ(X; 𝔽₂) = 0` for `i > n`, let `W = WreathSquare X k` be the orbit space
of `X × X × S^k` under `(x, y, s) ↦ (y, x, -s)`, and `f = firstClass X k ∈ H¹(W; 𝔽₂)`.

**Theorem** (`mono_cup_ne_zero`). If `u ∈ H^{2n}(W; 𝔽₂)` restricts to `a × a` on a fibre `X × X`,
for a class `a ≠ 0` in `Hⁿ(X; 𝔽₂)`, then `f^k ⌣ u ≠ 0` in `H^{2n+k}(W; 𝔽₂)`.

The proof is by induction on `k`, along the equator `S^k ⊂ S^{k+1}`. If `f^{k+1} ⌣ u = 0`, the
transfer sequence gives `f^k ⌣ u = tr y` with `y ∈ H^{2n+k}(X × X × S^{k+1})`. The restriction of
`y` to `X × X × S^k` is the pullback of a class `b ∈ H^{2n+k}(X × X)`, because the equator can be
contracted in `S^{k+1}`. For `k > 0` this group is zero, so `f^k ⌣ u` restricts to zero on
`WreathSquare X k`, against the induction hypothesis. For `k = 0` the restriction to a fibre gives
`a × a = b + τ^* b`, where `τ` exchanges the two factors, against `Height.cross_self_ne_add_swap`.

If in addition the groups `Hⁱ(X; 𝔽₂)` are finite dimensional and `dim Hⁿ(X; 𝔽₂) = 1`, then
`f^k ⌣ u` is the only nonzero class of degree `2n + k` (`eq_mono_cup_of_ne_zero`).

The theorem is the nonvanishing used in the computation of characteristic classes of wreath
squares of vector bundles in P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M.
Ziegler, *Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350, Remark
6.8.
-/

noncomputable section

namespace TopComb.WreathSquare

open Height Height.DoubleCover Topology Examples Module CategoryTheory
open TopComb.Postnikov (pull pull_comp pull_homotopic pull_id)

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

/-- The restriction of a class of `WreathSquare X k` to a fibre does not depend on the fibre if it
is invariant under the exchange of the factors; this holds for `a × a`. -/
theorem pull_fibre_eq_cross_self {a : H X n} {u : H (WreathSquare X k) (2 * n)} {s : Sphere k}
    (hu : pull (fibre X s) R (2 * n) u = cross (two_mul n).symm a a) (t : Sphere k) :
    pull (fibre X t) R (2 * n) u = cross (two_mul n).symm a a := by
  cases k with
  | zero =>
    rcases sphereZero_eq_or_eq_neg t s with rfl | rfl
    · exact hu
    · rw [fibre_neg, pull_comp, hu, pull_swap_cross]
  | succ k => rw [← hu, pull_homotopic (fibre_homotopic t s)]

/-- The equator inclusion `S^k → S^{k+1}` is an odd map. -/
private theorem equator_neg (s : Sphere k) :
    SphereDegree.equator k (-s) = -SphereDegree.equator k s := by
  apply Subtype.ext
  ext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [SphereDegree.equatorVec_apply_last]
  · simp [SphereDegree.equatorVec_apply_castSucc]

/-- The restriction of a class of `X × X × S^{k+1}` to `X × X × S^k` comes from `X × X`. -/
private theorem exists_pull_equator (j : ℕ) (y : H (Cover X (k + 1)) j) :
    ∃ b : H (X × X) j, pull (Cover.map (.id X) (SphereDegree.equator k)) R j y =
      pull (Cover.toProd (X := X) (k := k)) R j b := by
  refine ⟨pull (Cover.slice X (SphereDegree.pole (k + 1))) R j y, ?_⟩
  rw [← pull_comp]
  have h : (Cover.map (.id X) (SphereDegree.equator k)).Homotopic
      ((Cover.slice X (SphereDegree.pole (k + 1))).comp Cover.toProd) := by
    let K := SphereDegree.equatorHomotopy k
    refine ⟨⟨⟨fun p : unitInterval × X × X × Sphere k ↦
      ((p.2.1, p.2.2.1, K (p.1, p.2.2.2)) : X × X × Sphere (k + 1)), by fun_prop⟩,
      fun p ↦ ?_, fun p ↦ ?_⟩⟩
    · exact congrArg (fun t ↦ ((p.1, p.2.1, t) : X × X × Sphere (k + 1))) (K.apply_zero p.2.2)
    · exact congrArg (fun t ↦ ((p.1, p.2.1, t) : X × X × Sphere (k + 1))) (K.apply_one p.2.2)
  rw [pull_homotopic h]

/-- The transfer of a class pulled back from `X × X` restricts to `b + τ^* b` on a fibre. -/
theorem pull_fibre_transfer_toProd (j : ℕ) (b : H (X × X) j) (s : Sphere k) :
    pull (fibre X s) R j (transfer isQuotientCoveringMap_mk j (pull Cover.toProd R j b)) =
      b + pull .prodSwap R j b := by
  rw [fibre_eq_comp, pull_comp, pull_transfer, map_add, ← pull_comp, ← pull_comp, ← pull_comp]
  exact congrArg₂ (· + ·) (pull_id b) rfl

/-- **The top class of `(X × X × S^k)/±`.** Let `Hⁱ(X; 𝔽₂) = 0` for `i > n`, and let `u` be a
class of degree `2n` of `W = WreathSquare X k` whose restriction to a fibre `X × X` is `a × a` for
a class `a ≠ 0` in `Hⁿ(X; 𝔽₂)`. Then `f^k ⌣ u ≠ 0`, where `f ∈ H¹(W; 𝔽₂)` is the class of the
double cover. -/
theorem mono_cup_ne_zero (hX : ∀ i, n < i → Subsingleton (H X i)) {a : H X n} (ha : a ≠ 0)
    {u : H (WreathSquare X k) (2 * n)} {s : Sphere k}
    (hu : pull (fibre X s) R (2 * n) u = cross (two_mul n).symm a a) {m : ℕ}
    (h : k + 2 * n = m) : cup h (mono (firstClass X k) k) u ≠ 0 := by
  induction k generalizing m with
  | zero =>
    obtain rfl : m = 2 * n := by omega
    intro h0
    have h1 : u = 0 := (cup_one_left h u).symm.trans h0
    rw [h1, map_zero] at hu
    exact cross_ne_zero _ ha ha hu.symm
  | succ k ih =>
    intro h0
    obtain ⟨j, hj⟩ : ∃ j, k + 2 * n = j := ⟨_, rfl⟩
    have hm : 1 + j = m := by omega
    rw [mono_succ] at h0
    have h1 := ((TopCat.of (WreathSquare X (k + 1))).singularCup_assoc_unit F
      (show 1 + k = k + 1 by omega) h hj hm (firstClass X (k + 1))
      (mono (firstClass X (k + 1)) k) u).symm.trans h0
    obtain ⟨y, hy⟩ := (w₁_cup_eq_zero_iff isQuotientCoveringMap_mk hm _).mp h1
    obtain ⟨b, hb⟩ := exists_pull_equator j y
    let e := mapSphere X (SphereDegree.equator k) equator_neg
    obtain ⟨t⟩ := sphere_nonempty k
    -- the restriction `u'` of `u` to the smaller space again restricts to `a × a`
    have hu' : pull (fibre X t) R (2 * n) (pull e R (2 * n) u) = cross (two_mul n).symm a a := by
      rw [← pull_comp, mapSphere_comp_fibre]
      exact pull_fibre_eq_cross_self hu _
    -- and `f^k ⌣ u'` is the transfer of the pullback of `b`
    have key : cup hj (mono (firstClass X k) k) (pull e R (2 * n) u) =
        transfer isQuotientCoveringMap_mk j (pull Cover.toProd R j b) := by
      rw [← hb]
      refine Eq.trans ?_ (transfer_natural isQuotientCoveringMap_mk isQuotientCoveringMap_mk
        (Cover.map (.id X) (SphereDegree.equator k)) e
        (fun p ↦ (mapSphere_mk _ equator_neg p.1 p.2.1 p.2.2).symm)
        (Cover.map_neg_one_smul _ equator_neg) j y).symm
      rw [hy]
      refine Eq.trans ?_ (pull_cup e hj (mono (firstClass X (k + 1)) k) u).symm
      rw [pull_mono, pull_mapSphere_firstClass]
    cases k with
    | zero =>
      obtain rfl : j = 2 * n := by omega
      have h2 := (cup_one_left hj (pull e R (2 * n) u)).symm.trans key
      rw [h2, pull_fibre_transfer_toProd] at hu'
      exact cross_self_ne_add_swap _ ha b hu'.symm
    | succ k =>
      have := subsingleton_prod hX hX (show n + n < j by omega)
      refine ih hu' hj (key.trans ?_)
      rw [Subsingleton.elim b 0, map_zero, map_zero]

/-- **Uniqueness of the top class.** If moreover the groups `Hⁱ(X; 𝔽₂)` are finite dimensional and
`dim Hⁿ(X; 𝔽₂) = 1`, then `f^k ⌣ u` is the only nonzero class of `WreathSquare X k` of degree
`2n + k`. -/
theorem eq_mono_cup_of_ne_zero (hX : ∀ i, n < i → Subsingleton (H X i))
    (hfin : ∀ i, Module.Finite F (H X i)) (h1 : finrank F (H X n) = 1) {a : H X n} (ha : a ≠ 0)
    {u : H (WreathSquare X k) (2 * n)} {s : Sphere k}
    (hu : pull (fibre X s) R (2 * n) u = cross (two_mul n).symm a a) {m : ℕ}
    (h : k + 2 * n = m) {v : H (WreathSquare X k) m} (hv : v ≠ 0) :
    v = cup h (mono (firstClass X k) k) u := by
  obtain rfl : m = 2 * n + k := by omega
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (finrank_cohomology_top (k := k) hX hfin h1)
    (mono_cup_ne_zero hX ha hu h) v
  rcases bit c with rfl | rfl
  · exact absurd (hc.symm.trans (zero_smul _ _)) hv
  · exact hc.symm.trans (one_smul _ _)

end TopComb.WreathSquare
