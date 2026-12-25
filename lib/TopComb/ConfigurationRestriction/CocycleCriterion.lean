module

public import TopComb.ConfigurationRestriction.ConditionalInjectivity
public import TopComb.ConfigurationRestriction.SplitCocycles

/-!
# A criterion for the injectivity in terms of cocycles

Let `d = k + 1 ≥ 2`, let `N + 1 = 2^{m+1}` and let `c` be the gap in the middle of the `N + 1`
points. The criterion of `ConditionalInjectivity` has as premise a bound for the dimension of the
kernel of `μ_s^*`. By `finrank_ker_add_le` this kernel is bounded by the dimensions of the spaces
`splitCocycles d c j` of the cocycles that are zero on all `l : Fin N → Fin d` with `l c = 0`,
modulo coboundaries.

* `finrank_ker_pullLinear_splitMap_le`: the bound for the kernel in the whole cohomology ring;
* `pull_orbitSphereEpicycles_injective_of_cocycles`: if these dimensions have a sum of at most
  `C(m + k, m + 1)` for all `m`, then `ρ_m` is injective in mod-2 cohomology for all `m`.

The premise of the second statement is a statement about the finite matrices `coboundary d N j`.

See Section 4 of P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück and G. M. Ziegler,
*Equivariant cohomology of configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

@[expose] public section

noncomputable section

open Module
open TopComb.Height
open TopComb.Geometry (UnorderedEuclidean)
open TopComb.Postnikov (pull)
open TopComb.ConfigurationCells

namespace TopComb.ConfigurationRestriction

variable {k a b N : ℕ} {c : Fin N}

/-- The dimension of the space of the cocycles of degree `j + 1` that are zero on all `l` with
`l c = 0`, modulo the coboundaries among them. -/
def splitRank (d : ℕ) (c : Fin N) (j : ℕ) : ℕ :=
  finrank F (splitCocycles d c (j + 1)) -
    finrank F ↥(splitCocycles d c (j + 1) ⊓ LinearMap.range (coboundary d N j))

theorem finrank_ker_le_splitRank (h : a + b = N + 1) (hc : c.1 + 1 = a) (i : ℕ) :
    finrank F (LinearMap.ker (pull (splitMap k h) R (i + 1)).hom) ≤ splitRank (k + 1) c i :=
  Nat.le_sub_of_add_le (finrank_ker_add_le h hc i)

/-- **The kernel in the whole cohomology ring.** -/
theorem finrank_ker_pullLinear_splitMap_le (h : a + b = N + 1) (hc : c.1 + 1 = a) :
    finrank F (LinearMap.ker (pullLinear (splitMap k h))) ≤
      ∑ i ∈ Finset.range (N * k), splitRank (k + 1) c i := by
  let K (i : ℕ) := LinearMap.ker (pull (splitMap k h) R (i + 1)).hom
  let φ : (∀ i : Fin (N * k), K i) →ₗ[F] HRing (UnorderedEuclidean (k + 1) (N + 1)) :=
    ∑ i : Fin (N * k), ((cls ((i : ℕ) + 1)).comp (K i).subtype).comp (LinearMap.proj i)
  have hle : LinearMap.ker (pullLinear (splitMap k h)) ≤ LinearMap.range φ := by
    intro x hx
    have hx' (j : ℕ) : pull (splitMap k h) R j (x j) = 0 := by
      rw [← pullRing_apply]
      exact congrArg (fun y : HRing _ ↦ y j) hx
    refine ⟨fun i ↦ ⟨x (i + 1), hx' (i + 1)⟩, DFinsupp.ext fun j ↦ ?_⟩
    have h1 : φ (fun i ↦ ⟨x (i + 1), hx' (i + 1)⟩) =
        ∑ i : Fin (N * k), cls ((i : ℕ) + 1) (x (i + 1)) := by
      simp only [φ, LinearMap.sum_apply]
      rfl
    rw [h1]
    refine (DFinsupp.finsetSum_apply _ _ _).trans ?_
    cases j with
    | zero =>
      rw [eq_zero_of_pull_splitMap_zero h (hx' 0)]
      exact Finset.sum_eq_zero fun i _ ↦ cls_apply_ne (Nat.succ_ne_zero _).symm _
    | succ j =>
      by_cases hj : j < N * k
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (N * k))]
        · exact cls_apply_same _ _
        · exact fun i _ h ↦ cls_apply_ne
            (fun h' ↦ h (Fin.ext (Nat.succ_injective h').symm)) _
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      · have : Subsingleton (H (UnorderedEuclidean (k + 1) (N + 1)) (j + 1)) :=
          subsingleton_unordered (by rw [Nat.add_sub_cancel]; omega)
        exact Subsingleton.elim _ _
  refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le φ).trans ?_)
  rw [finrank_pi_fintype, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_le_sum fun i _ ↦ finrank_ker_le_splitRank h hc i

/-- **A criterion in terms of cocycles.** Let `d = k + 1 ≥ 2`. Suppose that for all `m`, for
`N + 1 = 2^{m+1}` and the middle gap `c`, the cocycles of positive degree that are zero on all
`l : Fin N → Fin d` with `l c = 0` form, modulo coboundaries, a space of total dimension at most
`C(m + k, m + 1)`. Then `ρ_m` is injective in mod-2 cohomology for all `m`. -/
theorem pull_orbitSphereEpicycles_injective_of_cocycles {ε : ℝ} (hk : 1 ≤ k) (h0 : 0 < ε)
    (h1 : ε < 1 / 3) (hZ : ∀ (m N : ℕ) (c : Fin N), N + 1 = 2 ^ (m + 1) → c.1 + 1 = 2 ^ m →
      ∑ i ∈ Finset.range (N * k), splitRank (k + 1) c i ≤ (m + k).choose (m + 1)) (m i : ℕ) :
    Function.Injective (pull (orbitSphereEpicycles k h0 h1 m) R i) := by
  refine pull_orbitSphereEpicycles_injective_of_finrank_le hk h0 h1 (leftPole k) (fun m ↦ ?_) m i
  have key {n : ℕ} (h : 2 ^ m + 2 ^ m = n) (hn : n = 2 ^ (m + 1)) : finrank F (LinearMap.ker
      (pullLinear ((castMap (k + 1) h).comp (spherePairAt k (2 ^ m) (2 ^ m) (leftPole k))))) ≤
        (m + k).choose (m + 1) := by
    have h2 := Nat.one_le_two_pow (n := m)
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    let c : Fin N := ⟨2 ^ m - 1, by omega⟩
    have hc : c.1 + 1 = 2 ^ m := Nat.sub_add_cancel h2
    exact (finrank_ker_pullLinear_splitMap_le h hc).trans (hZ m N c hn hc)
  exact key _ rfl

end TopComb.ConfigurationRestriction
