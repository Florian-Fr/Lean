module

public import TopComb.OddMaps.BukhCox.RealMUB
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

/-!
# A Kerdock set and `4^m / 2 + 1` real mutually unbiased bases of `ℝ^{4^m}`

Let `F = GF(2^n)` with `n` odd, `Tr : F → ZMod 2` its trace, and `V = F × ZMod 2`, a space of
dimension `n + 1`. For `γ ∈ F` the form
`B_γ((x, a), (y, b)) = Tr(γ²xy) + Tr(γx) Tr(γy) + a Tr(γy) + b Tr(γx)`
is alternating, and `B_γ + B_δ` has trivial radical for `γ ≠ δ`: a vector `(x, a)` in its radical
has `Tr(γx) = Tr(δx)` and `(γ + δ) x ∈ {0, 1}`, and `(γ + δ) x = 1` would give
`Tr(γx) + Tr(δx) = Tr 1 = 1` since `n` is odd. These `2^n` forms are a Kerdock set.

With quadratic functions refining them (`exists_quadratic_refinement`) and the pairing
`⟨(a, s), (x, t)⟩ = Tr(ax) + st`, the Cameron–Seidel construction (`RealMUB.lean`) gives
`2^{2m-1} + 1` mutually unbiased orthonormal bases of `ℝ^{4^m}` for `n = 2m - 1`, the real
mutually unbiased bases used in Section 3 of Bukh–Cox, arXiv:1803.02949.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TopComb.OddMaps.BukhCox.Kerdock

variable {n : ℕ}

/-- The trace of `GF(2^n)` over `ZMod 2`. -/
abbrev tr (n : ℕ) : GaloisField 2 n →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (GaloisField 2 n)

theorem tr_sq (w : GaloisField 2 n) : tr n (w ^ 2) = tr n w := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquiv (ZMod 2) (GaloisField 2 n) 2) w
  simpa [ZMod.card] using h

theorem tr_algebraMap_mul (c : ZMod 2) (w : GaloisField 2 n) :
    tr n (algebraMap (ZMod 2) (GaloisField 2 n) c * w) = c * tr n w := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

theorem tr_one (hn : Odd n) : tr n 1 = 1 := by
  have h := Algebra.trace_algebraMap (R := ZMod 2) (S := GaloisField 2 n) 1
  rw [map_one, GaloisField.finrank 2 (Nat.pos_of_ne_zero (fun h => by simp [h] at hn)).ne',
    nsmul_eq_mul, mul_one] at h
  rw [h, ZMod.natCast_eq_one_iff_odd]
  exact hn

theorem tr_nondegenerate {w : GaloisField 2 n} (hw : ∀ y, tr n (w * y) = 0) : w = 0 :=
  (traceForm_nondegenerate (ZMod 2) (GaloisField 2 n)).1 w fun y => by
    simpa [Algebra.traceForm_apply] using hw y

theorem zmod_two_mul_self (t : ZMod 2) : t * t = t := by
  rcases zmod_two_cases t with rfl | rfl <;> rfl

theorem zmod_two_eq_of_add_eq_zero {s t : ZMod 2} (h : s + t = 0) : s = t := by
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, h]

/-- The space `F × ZMod 2` of dimension `n + 1`. -/
abbrev Space (n : ℕ) := GaloisField 2 n × ZMod 2

/-- The alternating form `B_γ` of the Kerdock set. -/
def form (γ : GaloisField 2 n) : Space n →ₗ[ZMod 2] Space n →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2)
    (fun u v => tr n (γ ^ 2 * u.1 * v.1) + tr n (γ * u.1) * tr n (γ * v.1) +
      u.2 * tr n (γ * v.1) + v.2 * tr n (γ * u.1))
    (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, map_smul,
        smul_eq_mul]
      ring)
    (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add, mul_add, add_mul, map_add]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul,
        smul_eq_mul]
      ring)

theorem form_apply (γ : GaloisField 2 n) (u v : Space n) :
    form γ u v = tr n (γ ^ 2 * u.1 * v.1) + tr n (γ * u.1) * tr n (γ * v.1) +
      u.2 * tr n (γ * v.1) + v.2 * tr n (γ * u.1) := rfl

theorem form_self (γ : GaloisField 2 n) (v : Space n) : form γ v v = 0 := by
  obtain ⟨x, a⟩ := v
  have h1 : γ ^ 2 * x * x = (γ * x) ^ 2 := by ring
  rw [form_apply, h1, tr_sq, zmod_two_mul_self, ZModModule.add_self, zero_add,
    ZModModule.add_self]

/-- **The Kerdock property** (Section 3 / Theorem 21 of arXiv:1803.02949). For `n` odd and
`γ ≠ δ`, the form `B_γ + B_δ` has trivial radical. -/
theorem form_add_nondegenerate (hn : Odd n) {γ δ : GaloisField 2 n} (hγδ : γ ≠ δ)
    (z : Space n) (hz : z ≠ 0) : ∃ v, (form γ + form δ) v z ≠ 0 := by
  by_contra! H
  obtain ⟨x, a⟩ := z
  have h1 := H (0, 1)
  simp only [LinearMap.add_apply, form_apply, mul_zero, zero_mul, map_zero, one_mul,
    add_zero, zero_add] at h1
  set t := tr n (γ * x) with ht
  have hδ : tr n (δ * x) = t := (zmod_two_eq_of_add_eq_zero h1).symm
  have hsum : γ + δ ≠ 0 := fun h => hγδ (by
    rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, h])
  set c : GaloisField 2 n := algebraMap (ZMod 2) (GaloisField 2 n) (t + a) with hc
  have hw : ∀ y, tr n (((γ + δ) ^ 2 * x + c * (γ + δ)) * y) = 0 := by
    intro y
    have h2 := H (y, 0)
    simp only [LinearMap.add_apply, form_apply, zero_mul, add_zero, ← ht, hδ] at h2
    have e : ((γ + δ) ^ 2 * x + c * (γ + δ)) * y =
        (γ ^ 2 * y * x + δ ^ 2 * y * x) + c * (γ * y + δ * y) := by
      rw [CharTwo.add_sq]; ring
    rw [e, map_add, map_add, hc, tr_algebraMap_mul, map_add]
    linear_combination h2
  have hw0 := tr_nondegenerate hw
  have hx : (γ + δ) * x = c := by
    have h3 : (γ + δ) * ((γ + δ) * x + c) = 0 := by rw [← hw0]; ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hsum
    rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, h4]
  rcases zmod_two_cases (t + a) with h0 | h0
  · rw [hc, h0, map_zero] at hx
    have hx0 : x = 0 := (mul_eq_zero.1 hx).resolve_left hsum
    have ht0 : t = 0 := by rw [ht, hx0, mul_zero, map_zero]
    rw [ht0, zero_add] at h0
    exact hz (by rw [hx0, h0]; rfl)
  · rw [hc, h0, map_one] at hx
    have h5 : tr n ((γ + δ) * x) = t + t := by rw [add_mul, map_add, ← ht, hδ]
    rw [hx, tr_one hn, ZModModule.add_self] at h5
    exact one_ne_zero h5

/-- The pairing `⟨(a, s), (x, t)⟩ = Tr(ax) + st` on `F × ZMod 2`. -/
def pair (n : ℕ) : Space n →ₗ[ZMod 2] Space n →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun u v => tr n (u.1 * v.1) + u.2 * v.2)
    (fun u u' v => by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul, smul_eq_mul]; ring)

theorem pair_nondegenerate (c : Space n) (hc : c ≠ 0) : ∃ x, pair n c x ≠ 0 := by
  obtain ⟨w, s⟩ := c
  by_cases hw : w = 0
  · subst hw
    have hs : s ≠ 0 := fun h => hc (by rw [h]; rfl)
    exact ⟨(0, 1), by simpa [pair] using hs⟩
  · by_contra! H
    exact hw (tr_nondegenerate fun y => by simpa [pair] using H (y, 0))

/-- **Real mutually unbiased bases (Cameron–Seidel)** (Section 3 / Theorem 21 of
arXiv:1803.02949). For `m ≥ 1` there are `2^{2m-1} + 1` mutually unbiased orthonormal bases of
`ℝ^{4^m}`. -/
theorem exists_mutuallyUnbiased (m : ℕ) (hm : 1 ≤ m) :
    ∃ B : Fin (2 ^ (2 * m - 1) + 1) → OrthonormalBasis (Fin (4 ^ m)) ℝ
      (EuclideanSpace ℝ (Fin (4 ^ m))), IsMutuallyUnbiased B := by
  classical
  let n := 2 * m - 1
  have hn : Odd n := ⟨m - 1, by omega⟩
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hF : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n (by omega)]
  let Q : GaloisField 2 n → Space n → ZMod 2 := fun γ =>
    Classical.choose (exists_quadratic_refinement (form γ) (form_self γ))
  have hQ : ∀ γ x z, Q γ (x + z) = Q γ x + Q γ z + form γ x z := fun γ =>
    Classical.choose_spec (exists_quadratic_refinement (form γ) (form_self γ))
  refine exists_mutuallyUnbiased_of_quadratic (pair_nondegenerate (n := n)) Q form hQ
    (fun γ δ h z hz => form_add_nondegenerate hn h z hz) ?_ (by rw [hF])
  rw [Fintype.card_prod, hF, ZMod.card, ← pow_succ, show n + 1 = 2 * m by omega, pow_mul]
  norm_num

end TopComb.OddMaps.BukhCox.Kerdock
