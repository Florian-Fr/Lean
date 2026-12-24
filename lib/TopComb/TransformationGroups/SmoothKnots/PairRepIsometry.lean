module

public import TopComb.TransformationGroups.KnotSpaceClass
public import TopComb.TransformationGroups.KnotSpaceRep

/-!
# The representation of `O(n)` on `ℂⁿ` up to isometry

* `TopComb.IsPairRep.exists_isometry`: an orthogonal representation of `O(n)`, `n ≥ 2`, of
  dimension `2 n` without nonzero fixed vectors, all of whose isotropy groups are isotropy groups of
  pairs of vectors of `ℝⁿ`, is isometric to `ℂⁿ = ℝⁿ × ℝⁿ`.
* `TopComb.exists_smul_basePair_eq_of_inner`: the points `u ∈ ℂⁿ` with
  `⟨u, g u⟩ = ⟨b, g b⟩` for all `g`, where `b = (e₀, e₁)`, are the points of the orbit of `b`.
-/

@[expose] public section

noncomputable section

open Set Function MulAction Matrix Module
open scoped RealInnerProductSpace

namespace TopComb

variable {n : ℕ} (hn : 2 ≤ n)

/-- The real inner product of `ℂⁿ = ℝⁿ × ℝⁿ`. -/
def pairInner (z w : FramePair n) : ℝ := ⟪z.1, w.1⟫ + ⟪z.2, w.2⟫

theorem pairInner_self (z : FramePair n) : pairInner z z = (pairGram z).1 := by
  simp only [pairInner, pairGram, real_inner_self_eq_norm_sq]

theorem pairInner_smul_smul (g : orthogonalGroup (Fin n) ℝ) (z w : FramePair n) :
    pairInner (g • z) (g • w) = pairInner z w := by
  simp only [pairInner, Prod.smul_fst, Prod.smul_snd, inner_orthogonalGroup_smul]

theorem eq_zero_of_pairInner_self {z : FramePair n} (h : pairInner z z = 0) : z = 0 := by
  simp only [pairInner, real_inner_self_eq_norm_sq] at h
  have h1 : ‖z.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have h2 : ‖z.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  exact Prod.ext (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1))
    (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))

/-- **The orbit of `(e₀, e₁)`** consists of the pairs `u` with `⟨u, g u⟩ = ⟨b, g b⟩` for all `g`,
where `b = (e₀, e₁)`. -/
theorem exists_smul_basePair_eq_of_inner {u : FramePair n}
    (h : ∀ g : orthogonalGroup (Fin n) ℝ,
      pairInner u (g • u) = pairInner (basePair hn) (g • basePair hn)) :
    ∃ g : orthogonalGroup (Fin n) ℝ, g • basePair hn = u := by
  have h1 : pairInner u u = 2 := by
    have h2 := h 1
    rw [one_smul, one_smul, pairInner_self (basePair hn), pairGram_basePair] at h2
    exact h2
  -- the reflections in the hyperplanes orthogonal to unit vectors
  have h2 : ∀ w : EuclideanSpace ℝ (Fin n), ⟪w, u.1⟫ ^ 2 + ⟪w, u.2⟫ ^ 2 =
      ⟪w, sigmaE0 hn⟫ ^ 2 + ⟪w, sigmaE1 hn⟫ ^ 2 := fun w ↦ by
    obtain ⟨g, r, -, hw⟩ := exists_eq_smul_sigmaE0 hn w
    set e := g • sigmaE0 hn
    have he : ‖e‖ = 1 := by rw [norm_orthogonalGroup_smul, norm_sigmaE0]
    obtain ⟨s, hs⟩ := exists_smul_reflection he
    have h3 : ∀ x : EuclideanSpace ℝ (Fin n), ⟪x, s • x⟫ = ⟪x, x⟫ - 2 * ⟪e, x⟫ ^ 2 := fun x ↦ by
      rw [show s • x = x - (2 * ⟪e, x⟫) • e by rw [← hs x, sub_sub_cancel], inner_sub_right,
        real_inner_smul_right, real_inner_comm e x]
      ring
    have h4 := h s
    have h5 : pairInner u (s • u) = pairInner u u - 2 * (⟪e, u.1⟫ ^ 2 + ⟪e, u.2⟫ ^ 2) := by
      simp only [pairInner, Prod.smul_fst, Prod.smul_snd, h3]
      ring
    have h6 : pairInner (basePair hn) (s • basePair hn) =
        2 - 2 * (⟪e, sigmaE0 hn⟫ ^ 2 + ⟪e, sigmaE1 hn⟫ ^ 2) := by
      rw [basePair_eq]
      simp only [pairInner, Prod.smul_fst, Prod.smul_snd, h3, inner_sigmaE0_self,
        inner_sigmaE1_self]
      ring
    rw [h5, h6, h1] at h4
    rw [hw]
    simp only [real_inner_smul_left]
    linear_combination (-(r ^ 2) / 2) * h4
  refine exists_smul_eq_of_pairGram_eq ?_
  rw [pairGram_basePair]
  have hsum : ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 2 := by
    simpa only [pairInner, real_inner_self_eq_norm_sq] using h1
  have ha := h2 u.1
  have hb := h2 u.2
  have hc := h2 (sigmaE0 hn)
  have hd := h2 (sigmaE1 hn)
  rw [inner_sigmaE0_self, inner_sigmaE0_sigmaE1] at hc
  rw [inner_sigmaE1_self, inner_sigmaE1_sigmaE0] at hd
  rw [real_inner_self_eq_norm_sq, real_inner_comm (sigmaE0 hn), real_inner_comm (sigmaE1 hn)] at ha
  rw [real_inner_self_eq_norm_sq, real_inner_comm (sigmaE0 hn), real_inner_comm (sigmaE1 hn),
    real_inner_comm u.1 u.2] at hb
  have hi : ⟪u.1, u.2⟫ = 0 := by
    nlinarith [sq_nonneg (‖u.1‖ ^ 2 - ‖u.2‖ ^ 2), sq_nonneg ⟪u.1, u.2⟫]
  have hn : ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2 = 0 := by
    rw [hi] at ha hb
    nlinarith [sq_nonneg (‖u.1‖ ^ 2 - ‖u.2‖ ^ 2)]
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp only [pairGram]; linarith
  · simp only [pairGram, Complex.zero_re]; linarith
  · simp only [pairGram, Complex.zero_im, hi, mul_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ρ : orthogonalGroup (Fin n) ℝ →* (V →L[ℝ] V)} (hV : IsPairRep ρ)
  (hρ : ∀ v, Continuous fun g => ρ g v) (hi : ∀ g v w, ⟪ρ g v, ρ g w⟫ = ⟪v, w⟫)

include hi in
omit [FiniteDimensional ℝ V] in
/-- **Schur's lemma** for equivariant linear maps of `ℝⁿ`: `⟨f x, f' y⟩ = ⟨x, y⟩ ⟨f e₀, f' e₀⟩`. -/
theorem inner_equivariant_eq {f f' : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] V}
    (hf : ∀ (g : orthogonalGroup (Fin n) ℝ) x, f (g • x) = ρ g (f x))
    (hf' : ∀ (g : orthogonalGroup (Fin n) ℝ) x, f' (g • x) = ρ g (f' x))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪f x, f' y⟫ = ⟪x, y⟫ * ⟪f (sigmaE0 hn), f' (sigmaE0 hn)⟫ := by
  -- vectors orthogonal to `e₀`
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), ⟪sigmaE0 hn, w⟫ = 0 →
      ⟪f (sigmaE0 hn), f' w⟫ = 0 := fun w hw ↦ by
    obtain ⟨g, r, -, hr⟩ := exists_eq_smul_sigmaE0 hn w
    set e := g • sigmaE0 hn
    have he : ‖e‖ = 1 := by rw [norm_orthogonalGroup_smul, norm_sigmaE0]
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hr, zero_smul, map_zero, inner_zero_right]
    obtain ⟨s, hs⟩ := exists_smul_reflection he
    have h2 : s • sigmaE0 hn = sigmaE0 hn := by
      have h3 := hs (sigmaE0 hn)
      have h4 : ⟪e, sigmaE0 hn⟫ = 0 := by
        rw [hr, real_inner_smul_right, real_inner_comm] at hw
        exact (mul_eq_zero.1 hw).resolve_left hr0
      rw [h4, mul_zero, zero_smul, sub_eq_zero] at h3
      exact h3.symm
    have h3 : s • e = -e := by
      have h4 := hs e
      rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one, two_smul] at h4
      have h5 : s • e = e - (e + e) := by rw [← h4, sub_sub_cancel]
      rw [h5]; abel
    have h4 := hi s (f (sigmaE0 hn)) (f' e)
    rw [← hf, ← hf', h2, h3, map_neg, inner_neg_right] at h4
    rw [hr, map_smul, real_inner_smul_right, show ⟪f (sigmaE0 hn), f' e⟫ = 0 by linarith,
      mul_zero]
  have h2 : ∀ y, ⟪f (sigmaE0 hn), f' y⟫ =
      ⟪sigmaE0 hn, y⟫ * ⟪f (sigmaE0 hn), f' (sigmaE0 hn)⟫ := fun y ↦ by
    have h3 := h1 (y - ⟪sigmaE0 hn, y⟫ • sigmaE0 hn) (by
      rw [inner_sub_right, real_inner_smul_right, inner_sigmaE0_self, mul_one, sub_self])
    rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, sub_eq_zero] at h3
    exact h3
  obtain ⟨g, r, -, hr⟩ := exists_eq_smul_sigmaE0 hn x
  obtain ⟨y, rfl⟩ := MulAction.surjective g y
  rw [hr, map_smul, real_inner_smul_left, real_inner_smul_left, inner_orthogonalGroup_smul, hf,
    hf', hi, h2, mul_assoc]

include hn hV hρ hi in
/-- **The representation `ℂⁿ`.** An orthogonal representation of `O(n)` of dimension `2 n` without
nonzero fixed vectors, all of whose isotropy groups are isotropy groups of pairs of vectors of `ℝⁿ`,
is isometric to `ℂⁿ`. -/
theorem IsPairRep.exists_isometry (hdim : finrank ℝ V = 2 * n)
    (hfix : ∀ v, (∀ g, ρ g v = v) → v = 0) :
    ∃ P : FramePair n ≃ₗ[ℝ] V, (∀ (g : orthogonalGroup (Fin n) ℝ) z, P (g • z) = ρ g (P z)) ∧
      ∀ z w, ⟪P z, P w⟫ = pairInner z w := by
  let b := stdOrthonormalBasis ℝ (oddVectors hn ρ)
  choose f hf hf' using fun i ↦ hV.exists_map hn hρ (b i).2
  have hdE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  -- there are at least two odd vectors
  have h2 : 2 ≤ finrank ℝ (oddVectors hn ρ) := by
    let L : (Fin (finrank ℝ (oddVectors hn ρ)) → EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] V :=
      ∑ i, f i ∘ₗ LinearMap.proj i
    have hL : ∀ x, L x = ∑ i, f i (x i) := fun x ↦ by simp [L]
    have htop : LinearMap.range L = ⊤ := by
      refine hV.eq_top hn hi ?_ (fun u hu ↦ ?_) fun v hv ↦ ?_
      · rintro g _ ⟨x, rfl⟩
        refine ⟨fun i ↦ g • x i, ?_⟩
        rw [hL, hL, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hf' i g _
      · rw [hfix u hu]
        exact Submodule.zero_mem _
      · refine ⟨fun i ↦ b.repr ⟨v, hv⟩ i • sigmaE0 hn, ?_⟩
        rw [hL]
        have h3 := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
        rw [Submodule.coe_sum] at h3
        simp only [map_smul, hf]
        exact h3
    have h3 := LinearMap.finrank_range_le L
    rw [htop, finrank_top, hdim, finrank_pi_fintype] at h3
    simp only [hdE, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    exact Nat.le_of_mul_le_mul_right h3 (by omega)
  let i₀ : Fin (finrank ℝ (oddVectors hn ρ)) := ⟨0, by omega⟩
  let i₁ : Fin (finrank ℝ (oddVectors hn ρ)) := ⟨1, by omega⟩
  have hb : ∀ i j x y, ⟪f i x, f j y⟫ = ⟪x, y⟫ * if i = j then 1 else 0 := fun i j x y ↦ by
    rw [inner_equivariant_eq hn hi (hf' i) (hf' j), hf, hf]
    exact congrArg (⟪x, y⟫ * ·) (b.inner_eq_ite i j)
  have h01 : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let P : FramePair n →ₗ[ℝ] V := (f i₀).coprod (f i₁)
  have hP : ∀ z w, ⟪P z, P w⟫ = pairInner z w := fun z w ↦ by
    change ⟪f i₀ z.1 + f i₁ z.2, f i₀ w.1 + f i₁ w.2⟫ = _
    rw [inner_add_left, inner_add_right, inner_add_right, hb, hb, hb, hb, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_right h01, ite_eq_right h01.symm, pairInner]
    ring
  have hPi : Injective P := (injective_iff_map_eq_zero P).2 fun z hz ↦
    eq_zero_of_pairInner_self (by rw [← hP, hz, inner_zero_left])
  have hdP : finrank ℝ (FramePair n) = finrank ℝ V := by
    rw [hdim, finrank_prod, hdE]; ring
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq P hPi hdP, fun g z ↦ ?_, hP⟩
  change f i₀ (g • z.1) + f i₁ (g • z.2) = ρ g (f i₀ z.1 + f i₁ z.2)
  rw [hf', hf', map_add]

end TopComb
