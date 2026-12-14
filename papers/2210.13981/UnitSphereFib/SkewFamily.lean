module

public import UnitSphereFib.Lemma23
public import TopComb.Adams.OddGL

@[expose] public section

/-!
# Continuous families of pairwise skew affine planes (Ovsienko–Tabachnikov, local step)

Let `Q(s)` be affine `n`-planes in `ℝ^{2n+1}`, with points `a(s) ∈ Q(s)`, parametrized by the
points `s` of a ball in an affine `(n + 1)`-plane `s₀ + K`, such that `a(s)` and the orthogonal
projection `P(s)` onto the direction `D(s)` of `Q(s)` depend continuously on `s`, and the planes
`Q(s)`, `Q(s')` are skew for `s ≠ s'`. Then `n ∈ {0, 1, 3, 7}`
(`eq_zero_or_one_or_three_or_seven_of_skew`). This is the local step of the necessity part of
Ovsienko–Tabachnikov's theorem on fibrations with flat fibers (*On fibrations with flat fibers*,
Bull. Lond. Math. Soc. 45 (2013), §4.1).

Write `P₀ = P(s₀)`, `D₀ = D(s₀)` and `N₀ = D₀ᗮ`, of dimension `n + 1`. For `s` near `s₀` the
operator `R(s) = P₀ P(s) P₀ + (1 − P₀)` is invertible, and `G(s) = P(s) R(s)⁻¹ P₀` maps `ξ ∈ D₀`
to the point of `D(s)` above `ξ`: `P₀ G(s) = P₀` (`mul_graphOp`). So `Q(s)` is the graph
`{ξ + B(s) ξ + y(s)}` over `D₀`, with `B(s) ξ = G(s) ξ − ξ ∈ N₀` and `y(s) = a(s) − G(s) a(s)`,
the point of `Q(s)` in `N₀`. Ovsienko–Tabachnikov's lemma: for `s ≠ s'` the linear map
`(ξ, t) ↦ (G(s) − G(s')) ξ + t (y(s) − y(s'))` from `D₀ × ℝ` to `N₀` is injective (a zero with
`t ≠ 0` is a common point of `Q(s)` and `Q(s')`, one with `t = 0` a common direction). In bases of
`D₀ × ℝ` and `N₀` this is an invertible `(n + 1) × (n + 1)` matrix `A(s, s')` with
`A(s', s) = −A(s, s')`, continuous in `(s, s')`. For a linear isometry `ι` of `ℝ^{n+1}` onto `K`
and small `δ > 0`, `u ↦ A(s₀ + δ ι u, s₀ − δ ι u)` is an odd continuous family `Sⁿ → GL_{n+1}(ℝ)`,
so `n + 1 ∈ {1, 2, 4, 8}` (`TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL`).
-/

noncomputable section

open Set Module Metric Filter
open scoped Topology RealInnerProductSpace

namespace UnitSphereFib

namespace SkewFamily

section Ring

variable {A : Type*} [Ring A]

/-- The operator `P₀ P P₀ + (1 − P₀)`. -/
def compressOp (P₀ P : A) : A := P₀ * P * P₀ + (1 - P₀)

/-- The graph operator `P (P₀ P P₀ + (1 − P₀))⁻¹ P₀`. -/
def graphOp (P₀ P : A) : A := P * Ring.inverse (compressOp P₀ P) * P₀

theorem compressOp_self {P₀ : A} (h : P₀ * P₀ = P₀) : compressOp P₀ P₀ = 1 := by
  rw [compressOp, h, h]; abel

/-- For an idempotent `P₀` and an invertible `P₀ P P₀ + (1 − P₀)`, `P₀ G = P₀` for the graph
operator `G`. -/
theorem mul_graphOp {P₀ P : A} (h : P₀ * P₀ = P₀) (hu : IsUnit (compressOp P₀ P)) :
    P₀ * graphOp P₀ P = P₀ := by
  set R := compressOp P₀ P with hRdef
  set Ri := Ring.inverse R
  have h1 : Ri * R = 1 := Ring.inverse_mul_cancel R hu
  have h2 : R * Ri = 1 := Ring.mul_inverse_cancel R hu
  have hRP : R * P₀ = P₀ * P * P₀ := by
    rw [hRdef, compressOp, add_mul, sub_mul, one_mul, h, mul_assoc (P₀ * P), h, sub_self,
      add_zero]
  have hPR : P₀ * R = P₀ * P * P₀ := by
    rw [hRdef, compressOp, mul_add, mul_sub, mul_one, h, ← mul_assoc, ← mul_assoc, h, sub_self,
      add_zero]
  have hc : P₀ * Ri = Ri * P₀ := by
    calc P₀ * Ri = Ri * R * P₀ * Ri := by rw [h1, one_mul]
      _ = Ri * (R * P₀) * Ri := by simp only [mul_assoc]
      _ = Ri * (P₀ * R) * Ri := by rw [hRP, hPR]
      _ = Ri * P₀ * (R * Ri) := by simp only [mul_assoc]
      _ = Ri * P₀ := by rw [h2, mul_one]
  calc P₀ * graphOp P₀ P = P₀ * P * (Ri * (P₀ * P₀)) := by
        rw [graphOp, h]; simp only [mul_assoc]; rfl
    _ = P₀ * P * P₀ * Ri * P₀ := by rw [← mul_assoc Ri, ← hc]; simp only [mul_assoc]
    _ = R * (P₀ * Ri) * P₀ := by rw [← hRP]; simp only [mul_assoc]
    _ = R * Ri * (P₀ * P₀) := by rw [hc]; simp only [mul_assoc]
    _ = P₀ := by rw [h2, one_mul, h]

end Ring

variable {n : ℕ}

/-- The matrix `A(s, s')` of `(ξ, t) ↦ (G(s) − G(s')) ξ + t (y(s) − y(s'))` in the vectors `b j`
(a basis of `D₀` followed by a unit vector `w₀ ∈ N₀`) and an orthonormal basis `f` of `N₀`. -/
def mat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {N : Submodule ℝ V}
    (f : OrthonormalBasis (Fin (n + 1)) ℝ N) (b : Fin (n + 1) → V) (w₀ : V)
    (G : V → V →L[ℝ] V) (y : V → V) (s s' : V) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => ⟪(f i : V), (G s - G s') (b j)⟫ + ⟪w₀, b j⟫ * ⟪(f i : V), y s - y s'⟫

theorem mat_swap {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : Submodule ℝ V} (f : OrthonormalBasis (Fin (n + 1)) ℝ N) (b : Fin (n + 1) → V)
    (w₀ : V) (G : V → V →L[ℝ] V) (y : V → V) (s s' : V) :
    mat f b w₀ G y s' s = -mat f b w₀ G y s s' := by
  ext i j
  simp only [mat, Matrix.of_apply, Matrix.neg_apply]
  rw [← neg_sub (G s), ← neg_sub (y s), neg_apply, inner_neg_right,
    inner_neg_right]
  ring

theorem mat_mulVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {N : Submodule ℝ V} (f : OrthonormalBasis (Fin (n + 1)) ℝ N) (b : Fin (n + 1) → V)
    (w₀ : V) (G : V → V →L[ℝ] V) (y : V → V) (s s' : V) (c : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    Matrix.mulVec (mat f b w₀ G y s s') c i = ⟪(f i : V), (G s - G s') (∑ j, c j • b j) +
      ⟪w₀, ∑ j, c j • b j⟫ • (y s - y s')⟫ := by
  simp only [Matrix.mulVec, dotProduct, mat, Matrix.of_apply, map_sum, map_smul, inner_add_right,
    inner_sum, inner_smul_right, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The local step of Ovsienko–Tabachnikov in a Euclidean space `V` of dimension `2n + 1`. -/
theorem eq_zero_or_one_or_three_or_seven_of_skew_aux (hV : finrank ℝ V = 2 * n + 1)
    (K : Submodule ℝ V) (hK : finrank ℝ K = n + 1) (s₀ : V) {ε : ℝ} (hε : 0 < ε)
    (Q : V → AffineSubspace ℝ V) (a : V → V)
    (hdim : ∀ s, s - s₀ ∈ K → dist s s₀ < ε → finrank ℝ (Q s).direction = n)
    (ha : ∀ s, s - s₀ ∈ K → dist s s₀ < ε → a s ∈ Q s)
    (hac : ContinuousOn a {s | s - s₀ ∈ K ∧ dist s s₀ < ε})
    (hPc : ContinuousOn (fun s => ((Q s).direction.starProjection : V →L[ℝ] V))
      {s | s - s₀ ∈ K ∧ dist s s₀ < ε})
    (hskew : ∀ s s', s - s₀ ∈ K → dist s s₀ < ε → s' - s₀ ∈ K → dist s' s₀ < ε → s ≠ s' →
      Disjoint (Q s : Set V) (Q s') ∧ (Q s).direction ⊓ (Q s').direction = ⊥) :
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 := by
  set S := {s : V | s - s₀ ∈ K ∧ dist s s₀ < ε} with hSdef
  have hs₀ : s₀ ∈ S := ⟨by rw [sub_self]; exact K.zero_mem, by rw [dist_self]; exact hε⟩
  set P : V → V →L[ℝ] V := fun s => (Q s).direction.starProjection with hPdef
  set D₀ := (Q s₀).direction
  set P₀ := P s₀ with hP₀def
  have hidem : P₀ * P₀ = P₀ := D₀.isIdempotentElem_starProjection
  -- invertibility of `R(s)` near `s₀`
  set R : V → V →L[ℝ] V := fun s => compressOp P₀ (P s) with hRdef
  have hRc : ContinuousOn R S :=
    ((continuousOn_const.mul hPc).mul continuousOn_const).add continuousOn_const
  have hR₀ : R s₀ = 1 := compressOp_self hidem
  obtain ⟨ρ, hρ, hρR⟩ := Metric.mem_nhdsWithin_iff.1 ((hRc s₀ hs₀).preimage_mem_nhdsWithin
    (Units.isOpen.mem_nhds (by rw [hR₀]; exact isUnit_one)))
  set S' := {s : V | s - s₀ ∈ K ∧ dist s s₀ < min ε ρ} with hS'def
  have hS'S : S' ⊆ S := fun s hs => ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hRu : ∀ s ∈ S', IsUnit (R s) := fun s hs =>
    hρR ⟨mem_ball.2 (hs.2.trans_le (min_le_right _ _)), hS'S hs⟩
  -- the graph operators `G(s)` and the points `y(s)`
  set G : V → V →L[ℝ] V := fun s => graphOp P₀ (P s) with hGdef
  have hPG : ∀ s ∈ S', P₀ * G s = P₀ := fun s hs => mul_graphOp hidem (hRu s hs)
  have hPGv : ∀ s ∈ S', ∀ v, P₀ (G s v) = P₀ v := fun s hs v =>
    congrArg (fun T : V →L[ℝ] V => T v) (hPG s hs)
  have hGmem : ∀ s v, G s v ∈ (Q s).direction := fun s v =>
    (Q s).direction.starProjection_apply_mem _
  have hGc : ContinuousOn G S' := by
    have hinv : ContinuousOn (fun s => Ring.inverse (R s)) S' := fun s hs => by
      have h := NormedRing.inverse_continuousAt (hRu s hs).unit
      rw [IsUnit.unit_spec] at h
      exact h.comp_continuousWithinAt ((hRc.mono hS'S) s hs)
    exact ((hPc.mono hS'S).mul hinv).mul continuousOn_const
  set y : V → V := fun s => a s - G s (a s) with hydef
  have hyc : ContinuousOn y S' := (hac.mono hS'S).sub (hGc.clm_apply (hac.mono hS'S))
  have hyQ : ∀ s ∈ S', y s ∈ Q s := fun s hs => by
    have h := AffineSubspace.vadd_mem_of_mem_direction ((Q s).direction.neg_mem (hGmem s (a s)))
      (ha s (hS'S hs).1 (hS'S hs).2)
    rwa [vadd_eq_add, neg_add_eq_sub] at h
  have hP₀y : ∀ s ∈ S', P₀ (y s) = 0 := fun s hs => by
    simp only [hydef, map_sub, hPGv s hs, sub_self]
  -- Ovsienko–Tabachnikov's lemma
  have hOT : ∀ s ∈ S', ∀ s' ∈ S', s ≠ s' → ∀ (v : V) (t : ℝ),
      (G s - G s') v + t • (y s - y s') = 0 → P₀ v = 0 ∧ t = 0 := by
    intro s hs s' hs' hne v t h
    have hsk := hskew s s' (hS'S hs).1 (hS'S hs).2 (hS'S hs').1 (hS'S hs').2 hne
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, sub_apply, sub_eq_zero] at h
      have h1 : G s v ∈ (Q s).direction ⊓ (Q s').direction := ⟨hGmem s v, h ▸ hGmem s' v⟩
      rw [hsk.2, Submodule.mem_bot] at h1
      refine ⟨?_, rfl⟩
      rw [← hPGv s hs v, h1, map_zero]
    · exfalso
      have hp : t⁻¹ • G s v +ᵥ y s ∈ Q s :=
        AffineSubspace.vadd_mem_of_mem_direction ((Q s).direction.smul_mem _ (hGmem s v))
          (hyQ s hs)
      have hp' : t⁻¹ • G s' v +ᵥ y s' ∈ Q s' :=
        AffineSubspace.vadd_mem_of_mem_direction ((Q s').direction.smul_mem _ (hGmem s' v))
          (hyQ s' hs')
      have heq : t⁻¹ • G s v +ᵥ y s = t⁻¹ • G s' v +ᵥ y s' := by
        have h' := congrArg (fun w => t⁻¹ • w) h
        simp only [smul_add, smul_smul, inv_mul_cancel₀ ht, one_smul, smul_zero,
          sub_apply, smul_sub] at h'
        rw [vadd_eq_add, vadd_eq_add, ← sub_eq_zero, ← h']
        abel
      exact Set.disjoint_left.1 hsk.1 hp (heq ▸ hp')
  -- bases of `D₀`, of `N₀ = D₀ᗮ` and of `K`
  have hD : finrank ℝ D₀ = n := hdim s₀ hs₀.1 hs₀.2
  have hN : finrank ℝ D₀ᗮ = n + 1 := by
    have h := D₀.finrank_add_finrank_orthogonal
    rw [hD, hV] at h
    omega
  set f := (stdOrthonormalBasis ℝ D₀ᗮ).reindex (finCongr hN)
  set dB := Module.finBasisOfFinrankEq ℝ D₀ hD
  set w₀ : V := (f 0 : V)
  have hw₀N : w₀ ∈ D₀ᗮ := (f 0).2
  have hw₀1 : ⟪w₀, w₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖w₀‖ = 1 from f.orthonormal.1 0, one_pow]
  set b : Fin (n + 1) → V := Fin.snoc (α := fun _ => V) (fun j => (dB j : V)) w₀
  set kB := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  set ι : Euc (n + 1) → V := fun u => ((kB.repr.symm u : K) : V) with hιdef
  have hιc : Continuous ι := continuous_subtype_val.comp kB.repr.symm.continuous
  have hιK : ∀ u, ι u ∈ K := fun u => (kB.repr.symm u).2
  have hιn : ∀ u, ‖ι u‖ = ‖u‖ := fun u => by
    exact kB.repr.symm.norm_map u
  have hιneg : ∀ u, ι (-u) = -ι u := fun u => by simp [hιdef]
  -- the matrices are invertible
  have hdet : ∀ s ∈ S', ∀ s' ∈ S', s ≠ s' → (mat f b w₀ G y s s').det ≠ 0 := by
    intro s hs s' hs' hne hdet
    obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    apply hc
    set v := ∑ j, c j • b j with hvdef
    set w := (G s - G s') v + ⟪w₀, v⟫ • (y s - y s') with hwdef
    have hwN : w ∈ D₀ᗮ := by
      refine (D₀.starProjection_apply_eq_zero_iff).1 ?_
      change P₀ w = 0
      simp only [hwdef, map_add, map_smul, map_sub, sub_apply, hPGv s hs,
        hPGv s' hs',
        hP₀y s hs, hP₀y s' hs', sub_self, smul_zero, add_zero]
    have hw0 : w = 0 := by
      have hrepr : f.repr ⟨w, hwN⟩ = 0 := by
        ext i
        have h := congrFun hMc i
        rw [mat_mulVec] at h
        simp only [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner, PiLp.zero_apply]
        exact h
      simpa using hrepr
    obtain ⟨hPv, hev⟩ := hOT s hs s' hs' hne v _ hw0
    have hvsplit : v = ∑ j : Fin n, c (Fin.castSucc j) • (dB j : V) + c (Fin.last n) • w₀ := by
      rw [hvdef, Fin.sum_univ_castSucc]
      simp [b]
    have hlast : c (Fin.last n) = 0 := by
      have hs0 : ∑ j : Fin n, ⟪w₀, c (Fin.castSucc j) • (dB j : V)⟫ = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [inner_smul_right, D₀.inner_left_of_mem_orthogonal (dB j).2 hw₀N, mul_zero]
      rwa [hvsplit, inner_add_right, inner_sum, hs0, zero_add, inner_smul_right, hw₀1,
        mul_one] at hev
    have hinit : ∀ j : Fin n, c (Fin.castSucc j) = 0 := by
      have h0 : ((∑ j : Fin n, c (Fin.castSucc j) • dB j : D₀) : V) = 0 := by
        rw [hvsplit, map_add, map_sum, map_smul,
          (D₀.starProjection_apply_eq_zero_iff).2 hw₀N, smul_zero, add_zero] at hPv
        have hP₀d : ∀ j, P₀ (dB j : V) = dB j := fun j =>
          Submodule.starProjection_eq_self_iff.2 (dB j).2
        simp only [map_smul, hP₀d] at hPv
        simpa using hPv
      have h0' : ∑ j : Fin n, c (Fin.castSucc j) • dB j = 0 := by exact_mod_cast h0
      exact Fintype.linearIndependent_iff.1 dB.linearIndependent _ h0'
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact hlast
    · exact hinit j
  -- the odd family on `Sⁿ`
  set δ := min ε ρ / 2 with hδdef
  have hδ : 0 < δ := half_pos (lt_min hε hρ)
  set sp : Euc (n + 1) → V := fun u => s₀ + δ • ι u with hspdef
  have hspc : Continuous sp := continuous_const.add (continuous_const.smul hιc)
  have hspS : ∀ u : Euc (n + 1), ‖u‖ = 1 → sp u ∈ S' := fun u hu => by
    refine ⟨?_, ?_⟩
    · simp only [hspdef, add_sub_cancel_left]; exact K.smul_mem _ (hιK u)
    · rw [dist_eq_norm]
      simp only [hspdef, add_sub_cancel_left, norm_smul, hιn, hu, Real.norm_eq_abs,
        abs_of_pos hδ, mul_one]
      exact half_lt_self (lt_min hε hρ)
  have hspne : ∀ u : Euc (n + 1), ‖u‖ = 1 → sp u ≠ sp (-u) := fun u hu h => by
    simp only [hspdef, hιneg, smul_neg, add_right_inj] at h
    have h2 : (2 * δ) • ι u = 0 := by rw [mul_smul, two_smul]; nth_rw 2 [h]; simp
    rw [smul_eq_zero] at h2
    rcases h2 with h2 | h2
    · linarith
    · rw [← norm_eq_zero, hιn, hu] at h2; exact one_ne_zero h2
  have hGs : ∀ g : Euc (n + 1) → Euc (n + 1), Continuous g →
      (∀ u : Euc (n + 1), ‖u‖ = 1 → ‖g u‖ = 1) →
      Continuous fun u : TopComb.Examples.Sphere n => G (sp (g u.1)) := fun g hg hg1 =>
    hGc.comp_continuous (hspc.comp (hg.comp continuous_subtype_val))
      fun u => hspS _ (hg1 _ (mem_sphere_zero_iff_norm.1 u.2))
  have hys : ∀ g : Euc (n + 1) → Euc (n + 1), Continuous g →
      (∀ u : Euc (n + 1), ‖u‖ = 1 → ‖g u‖ = 1) →
      Continuous fun u : TopComb.Examples.Sphere n => y (sp (g u.1)) := fun g hg hg1 =>
    hyc.comp_continuous (hspc.comp (hg.comp continuous_subtype_val))
      fun u => hspS _ (hg1 _ (mem_sphere_zero_iff_norm.1 u.2))
  have hid1 : ∀ u : Euc (n + 1), ‖u‖ = 1 → ‖id u‖ = 1 := fun _ h => h
  have hneg1 : ∀ u : Euc (n + 1), ‖u‖ = 1 → ‖-u‖ = 1 := fun _ h => by rw [norm_neg, h]
  let M : TopComb.Adams.OddGL ℝ n (n + 1) :=
    { toFun := ⟨fun u => mat f b w₀ G y (sp u.1) (sp (-u.1)), continuous_matrix fun i j =>
        (continuous_const.inner (((hGs id continuous_id hid1).sub
          (hGs _ continuous_neg hneg1)).clm_apply continuous_const)).add
        (continuous_const.mul (continuous_const.inner ((hys id continuous_id hid1).sub
          (hys _ continuous_neg hneg1))))⟩
      det_ne_zero := fun u => by
        have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
        exact hdet _ (hspS _ hu) _ (hspS _ (hneg1 _ hu)) (hspne _ hu)
      map_neg := fun u => by
        change mat f b w₀ G y (sp (-u).1) (sp (-(-u).1)) = -mat f b w₀ G y (sp u.1) (sp (-u.1))
        rw [coe_neg_sphere, neg_neg, mat_swap] }
  have h := TopComb.Adams.eq_one_or_two_or_four_or_eight_of_oddGL (Nat.succ_pos n) M
  omega

end SkewFamily

open SkewFamily

/-- **Ovsienko–Tabachnikov, local step.** Let `Q(s)` be affine `n`-planes in `ℝ^{2n+1}` and
`a(s) ∈ Q(s)`, for `s` in the ball of radius `ε` about `s₀` in an affine `(n + 1)`-plane
`s₀ + K`, such that `a(s)` and the orthogonal projection onto the direction of `Q(s)` depend
continuously on `s`, and `Q(s)`, `Q(s')` are skew for `s ≠ s'`. Then `n ∈ {0, 1, 3, 7}`. -/
theorem eq_zero_or_one_or_three_or_seven_of_skew {n : ℕ} (K : Submodule ℝ (Euc (2 * n + 1)))
    (hK : Module.finrank ℝ K = n + 1) (s₀ : Euc (2 * n + 1)) {ε : ℝ} (hε : 0 < ε)
    (Q : Euc (2 * n + 1) → AffineSubspace ℝ (Euc (2 * n + 1)))
    (a : Euc (2 * n + 1) → Euc (2 * n + 1))
    (hdim : ∀ s, s - s₀ ∈ K → dist s s₀ < ε → Module.finrank ℝ (Q s).direction = n)
    (ha : ∀ s, s - s₀ ∈ K → dist s s₀ < ε → a s ∈ Q s)
    (hac : ContinuousOn a {s | s - s₀ ∈ K ∧ dist s s₀ < ε})
    (hPc : ContinuousOn (fun s => ((Q s).direction.starProjection :
      Euc (2 * n + 1) →L[ℝ] Euc (2 * n + 1))) {s | s - s₀ ∈ K ∧ dist s s₀ < ε})
    (hskew : ∀ s s', s - s₀ ∈ K → dist s s₀ < ε → s' - s₀ ∈ K → dist s' s₀ < ε → s ≠ s' →
      AreSkew (Q s) (Q s')) :
    n = 0 ∨ n = 1 ∨ n = 3 ∨ n = 7 :=
  eq_zero_or_one_or_three_or_seven_of_skew_aux (finrank_euclideanSpace_fin) K hK s₀ hε Q a hdim
    ha hac hPc hskew

end UnitSphereFib
