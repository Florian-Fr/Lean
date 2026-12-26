module

public import TopComb.CliffordClasses.LineClasses
public import TopComb.CliffordClasses.LineSplitting

/-!
# Clifford bundles with a vacuum section

Let `E` be a complex vector bundle and `H` a Clifford bundle for the underlying real bundle. A
**vacuum section** is a section `h` of `H` of length one with `Γ h = h` and `a(v) h = 0` for all
`v`. If `E` is an orthogonal sum of line bundles with the first Chern classes `y₁, …, yₙ` and `H`
has the rank `2ⁿ`, such a section identifies `H` with the exterior algebra of `E`.

* `CliffordBundle.IsVacuum`: vacuum sections;
* `CliffordBundle.IsVacuum.isClass`: **the normalized class** is `∏ (e^{yᵢ t} - 1)/(yᵢ t)`.
-/

@[expose] public section

noncomputable section

open Matrix Module PowerSeries
open scoped ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TopComb.CliffordBundle

open KTheory ProjectionBundle ComplexProjectionBundle

variable {B V ι κ : Type} [TopologicalSpace B] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype ι] {E L : ComplexProjectionBundle B V} {H : CliffordBundle ℂ E.realify ι}

variable (H) in
/-- **Vacuum sections**: even sections of length one that are annihilated by all operators
`a(v)`. -/
structure IsVacuum (h : C(B, Matrix ι Unit ℂ)) : Prop where
  norm : ∀ x, (h x)ᴴ * h x = 1
  gr : ∀ x, H.gr x * h x = h x
  ann : ∀ x v, (H.cre x v)ᴴ * h x = 0

namespace IsVacuum

variable {h : C(B, Matrix ι Unit ℂ)} (hh : IsVacuum H h)
include hh

theorem pr (x : B) : H.pr x * h x = h x := by
  rw [← H.gr_mul_gr, Matrix.mul_assoc, hh.gr, hh.gr]

variable [Fintype κ] (b : OrthonormalBasis κ ℂ V)

theorem vacuum (L : ComplexProjectionBundle B V) (x : B) : H.vacuum b L x * h x = h x := by
  rw [CliffordBundle.vacuum, Matrix.sub_mul, hh.pr, number, Matrix.sum_mul]
  refine sub_eq_self.2 (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [Matrix.mul_assoc, hh.ann, Matrix.mul_zero]

/-- A vacuum section lies in the Clifford bundle of the complement of a line bundle. -/
theorem splitOff (hL : L.HasRank 1) (h₀ : ∀ x, L.fiber x ≤ E.fiber x) :
    IsVacuum (H.splitOff b hL h₀) h where
  norm := hh.norm
  gr x := by
    change H.gr x * H.vacuum b L x * h x = h x
    rw [Matrix.mul_assoc, hh.vacuum, hh.gr]
  ann x v := by
    have h₁ : (H.splitOff b hL h₀).cre x v =
        H.cre x ((E.diff L h₀).pr x v) * H.vacuum b L x := by
      rw [cre_apply, cre_apply, splitOff_cl, splitOff_cl, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.smul_mul, map_smul]
    rw [h₁, conjTranspose_mul, vacuum_conjTranspose hL h₀, Matrix.mul_assoc, hh.ann,
      Matrix.mul_zero]

omit [Fintype κ] in
/-- If the trace of the projections is one, `H` is spanned by the vacuum section. -/
theorem pr_eq (ht : ∀ x, (H.pr x).trace = 1) (x : B) : h x * (h x)ᴴ = H.pr x := by
  have h₁ : (h x)ᴴ * H.pr x = (h x)ᴴ := by
    rw [← H.pr_conjTranspose, ← conjTranspose_mul, hh.pr]
  have h₂ : (H.pr x - h x * (h x)ᴴ)ᴴ * (H.pr x - h x * (h x)ᴴ) = H.pr x - h x * (h x)ᴴ := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, H.pr_conjTranspose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, H.pr_mul_pr, ← Matrix.mul_assoc, hh.pr,
      Matrix.mul_assoc, h₁, Matrix.mul_assoc, ← Matrix.mul_assoc _ (h x), hh.norm, Matrix.one_mul]
    abel
  have h₃ : (H.pr x - h x * (h x)ᴴ).trace = 0 := by
    rw [trace_sub, ht, Matrix.trace_mul_comm, hh.norm, trace_one, Fintype.card_unit, Nat.cast_one,
      sub_self]
  rw [← h₂, trace_conjTranspose_mul_self_eq_zero_iff] at h₃
  exact (sub_eq_zero.1 h₃).symm

variable [DecidableEq ι] [DecidableEq κ]

/-- The class of the data of a Clifford bundle that is spanned by a vacuum section is one if the
height is positive. -/
theorem toK_eq_one {X : Type} [TopologicalSpace X] [CompactSpace X]
    (ht : ∀ x, (H.pr x).trace = 1) {g : C(X, B)} {v : C(X, V)} {p : C(X, ℝ)}
    (hp : ∀ x, 0 < p x ^ 2 + ‖E.realify.pr (g x) (v x)‖ ^ 2) (hp' : ∀ x, 0 < p x) :
    (H.oddFamily g v p hp).toK = 1 := by
  have h₁ (x : B) : H.gr x = H.pr x := by
    rw [← H.gr_mul_pr, ← hh.pr_eq ht, ← Matrix.mul_assoc, hh.gr]
  rw [OddFamily.toK_of_ht_pos _ hp']
  have h₂ : (H.oddFamily g v p hp).minus.toK = 0 := by
    rw [← IdemFamily.toK_zero (Z := X) (ι := ι)]
    refine congrArg _ (IdemFamily.ext fun x ↦ ?_)
    rw [OddFamily.minus_apply]
    change (2⁻¹ : ℝ) • (H.pr (g x) + -H.gr (g x)) = 0
    rw [h₁, add_neg_cancel, smul_zero]
  rw [h₂, sub_zero]
  refine IdemFamily.toK_eq_one _ (h.comp g) (fun x ↦ hh.norm _) fun x ↦ ?_
  rw [OddFamily.neg_minus_apply]
  change h (g x) * (h (g x))ᴴ = (2⁻¹ : ℝ) • (H.pr (g x) + H.gr (g x))
  rw [h₁, hh.pr_eq ht]
  module

omit hh in
/-- **The class of a Clifford bundle of rank two** with a vacuum section for a line bundle. -/
theorem symbol_eq [CompactSpace B] [FiniteDimensional ℂ V] {H : CliffordBundle ℂ L.realify ι}
    (hh : IsVacuum H h) (hL : L.HasRank 1) (ht : ∀ x, (H.pr x).trace = 2) :
    H.symbol = (lineModule b L hL).symbol := by
  have : FiniteDimensional ℝ V := .complexToReal V
  have hh' := hh.splitOff b hL fun x ↦ le_refl _
  have ht' (x) : ((H.splitOff b hL fun x ↦ le_refl _).pr x).trace = 1 := by
    have h₁ := trace_splitOff (H := H) (b := b) hL (fun x ↦ le_refl _) x
    rw [ht] at h₁
    exact mul_left_cancel₀ two_ne_zero (h₁.symm.trans (mul_one 2).symm)
  have hp (x : L.realify.Cap) : 0 < (1 : C(L.realify.Cap, ℝ)) x ^ 2 +
      ‖(L.diff L fun x ↦ le_refl _).realify.pr (Cap.toBase _ x)
        ((0 : C(L.realify.Cap, V)) x)‖ ^ 2 := by
    change 0 < (1 : ℝ) ^ 2 + _
    positivity
  have h₁ := (splitIso (H := H) (b := b) hL fun x ↦ le_refl _).toK_mul_toK
    (g := Cap.toBase _) (v := 0) (w := ⟨Cap.fst, Cap.continuous_fst⟩)
    (p := 1) (q := ⟨Cap.ht, Cap.continuous_ht⟩) (fun x ↦ map_zero _) (fun x ↦ x.pr_fst) hp
    cap_pos (vw := ⟨Cap.fst, Cap.continuous_fst⟩) (fun x ↦ (zero_add _).symm)
    (pq := ⟨Cap.ht, Cap.continuous_ht⟩) (fun x ↦ (min_eq_right ?_).symm) cap_pos
  · rw [hh'.toK_eq_one ht' hp fun x ↦ one_pos, one_mul] at h₁
    exact h₁.symm
  · change x.ht ≤ 1
    have h₂ := x.norm_sq
    nlinarith [sq_nonneg ‖x.fst‖, sq_nonneg (x.ht - 1)]

omit hh in
/-- **The normalized class of a Clifford bundle with a vacuum section.** If `E` is an orthogonal sum
of `n > 0` line bundles with the first Chern classes `yᵢ` and `H` has the rank `2ⁿ`, the normalized
class is `∏ (e^{yᵢ t} - 1)/(yᵢ t)`. -/
theorem isClass (K : Type) [Field K] [CharZero K] [CompactSpace B] [ConnectedSpace B]
    [FiniteDimensional ℂ V] {n : ℕ} {L : Fin (n + 1) → ComplexProjectionBundle B V}
    (hE : IsLineSum E L) (hh : IsVacuum H h) (ht : ∀ x, (H.pr x).trace = 2 ^ (n + 1))
    [ConnectedSpace E.realify.Cap] :
    IsClass H (n + 1) (∏ i, lineSeries ((hE.hasRank_one i).evenChern K 1)) := by
  have : FiniteDimensional ℝ V := .complexToReal V
  let b := stdOrthonormalBasis ℂ V
  induction n generalizing E with
  | zero =>
    obtain rfl : E = L 0 := ComplexProjectionBundle.ext_fiber fun x ↦ by
      have h₁ : E.pr x = (L 0).pr x := ContinuousLinearMap.ext fun v ↦ by
        rw [hE.pr_eq, Fin.sum_univ_one]
      change (E.pr x).range = ((L 0).pr x).range
      rw [h₁]
    have h₁ := isClass_lineModule (K := K) b (L 0) (hE.hasRank_one 0)
    rw [Fin.prod_univ_one]
    unfold IsClass at h₁ ⊢
    rwa [hh.symbol_eq b (hE.hasRank_one 0) fun x ↦ by rw [ht, pow_one]]
  | succ n ih =>
    have h₀ := hE.fiber_le 0
    have hL := hE.hasRank_one 0
    have hE' : IsLineSum (E.diff (L 0) h₀) fun i ↦ L i.succ :=
      ⟨hE.tail, fun i ↦ hE.hasRank_one i.succ⟩
    have hr' : (E.diff (L 0) h₀).HasRank (n + 1) := by
      simpa using hE'.hasRank hE'.hasRank_one
    have hr : E.HasRank (n + 1 + 1) := by
      simpa using hE.hasRank hE.hasRank_one
    have := hr'.connectedSpace_cap n.succ_pos
    have := hL.connectedSpace_cap one_pos
    have ht' (x) : ((H.splitOff b hL h₀).pr x).trace = 2 ^ (n + 1) := by
      have h₁ := trace_splitOff (H := H) (b := b) hL h₀ x
      rw [ht, pow_succ'] at h₁
      exact mul_left_cancel₀ two_ne_zero h₁.symm
    have h₁ := ih hE' (hh.splitOff b hL h₀) ht'
    have h₂ := (splitIso (H := H) (b := b) hL h₀).isClass hr'.realify n.succ_pos hL.realify one_pos
      hr.realify h₁ (isClass_lineModule (K := K) b (L 0) hL)
    rwa [Fin.prod_univ_succ, mul_comm]

end IsVacuum

end TopComb.CliffordBundle
