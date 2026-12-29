module

public import TopComb.TopologicalPach.SignedMultipartiteCore
public import TauCeti.AlgebraicTopology.SimplicialSet.Cochains.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Overlap with a small singular fundamental cycle

The overlap argument uses only the chain-to-cochain map, the number of faces of
each target simplex, and a fundamental cycle. Consequently it also works on a
family of small singular simplices, closed under taking faces. This avoids
triangulating the target manifold.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory HomologicalComplex TauCeti
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion

variable {α : Type*} [Fintype α] [LinearOrder α]
variable {K : Type} [Field K]

/-- Summation over target faces (zero in degree zero). -/
def signedTargetFaceSum {V : ℕ → Type*} {A : Type*} [AddCommGroup A]
    (bdy : ∀ i, V (i+1) → Fin (i+2) → V i) (g : ∀ i, V i → A)
    (i : ℕ) : V i → A :=
  match i with
  | 0 => fun _ => 0
  | i+1 => fun t => ∑ v, (-1 : ℤ)^v.val • g i (bdy i t v)

theorem signedTargetFaceSum_sq {V : ℕ → Type*}
    (bdy : ∀ i, V (i+1) → Fin (i+2) → V i)
    (hdd : ∀ i (z : V i → K) (t : V (i+2)),
      ∑ v : Fin (i+3), (-1 : ℤ)^v.val •
        ∑ w : Fin (i+2), (-1 : ℤ)^w.val • z (bdy i (bdy (i+1) t v) w) = 0)
    (g : ∀ i, V i → K) (i : ℕ) (t : V i) :
    signedTargetFaceSum bdy (signedTargetFaceSum bdy g) i t = 0 := by
  rcases i with _ | _ | i
  · rfl
  · simp [signedTargetFaceSum]
  · exact hdd i (g i) t

/-- The overlap induction for small singular simplices. The target may be
infinite; only the cycle `F` and each simplex's face set enter the sums. -/
theorem exists_large_signed_singular_vertex_intersection
    {S : Set (Finset α)} {N : FaceNorm α} {d : ℕ}
    {V : ℕ → Type*}
    (bdy : ∀ i, V (i+1) → Fin (i+2) → V i)
    (hdd : ∀ i (z : V i → K) (t : V (i+2)),
      ∑ v : Fin (i+3), (-1 : ℤ)^v.val •
        ∑ w : Fin (i+2), (-1 : ℤ)^w.val • z (bdy i (bdy (i+1) t v) w) = 0)
    (hN : N.norm S 1 1 = 1)
    {L θ μ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hcof : ∀ n, 1 ≤ n → n ≤ d → SignedCofilling K N S n L)
    (hvan : ∀ n, 1 ≤ n → n ≤ d → SignedCohomologyVanishes K S n)
    (I : ∀ i, V i → Finset α → K)
    (hchain : ∀ i < d, ∀ t : V (i+1), ∀ s ∈ S, #s = d+1-i →
      signedCobd K (I (i+1) t) s = signedTargetFaceSum bdy I (i+1) t s)
    (hvertices : ∀ t : V 0, IsSignedCoboundary S (d + 1) (I 0 t))
    (hsmall : ∀ i, 1 ≤ i → i ≤ d → ∀ t : V i,
      signedNorm N S (d + 1 - i) (I i t) ≤ θ)
    (F : Finset (V d)) (c : V d → K)
    (hcycle : ∀ g : ∀ i, V i → K,
      ∑ t ∈ F, c t * signedTargetFaceSum bdy g d t = 0)
    (hdegree : ∀ s ∈ S, #s = 1 →
      ∑ t ∈ F, c t * I d t s ≠ 0)
    (hconst : max 1 ((d + 1 : ℝ) * L) ^ d * (μ + d * θ) < 1) :
    ∃ t : V 0, μ < signedNorm N S (d + 1) (I 0 t) := by
  classical
  by_contra! hno
  set B : ℝ := max 1 ((d + 1 : ℝ) * L) with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  let r : ℕ → ℝ := fun i => B ^ i * (μ + i * θ)
  have hr0 : ∀ i, 0 ≤ r i := fun i => by positivity
  have hrlt : ∀ i ≤ d, r i < 1 := by
    intro i hi
    refine lt_of_le_of_lt ?_ hconst
    have : (i : ℝ) ≤ d := by exact_mod_cast hi
    exact mul_le_mul (pow_le_pow_right₀ hB1 hi) (by gcongr) (by positivity) (by positivity)
  have hrsucc : ∀ i, θ + (d + 1 : ℝ) * (L * r i) ≤ r (i + 1) := by
    intro i
    have h1 : (d + 1 : ℝ) * (L * r i) ≤ B * r i := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hr0 i)
    have h2 : θ ≤ B ^ (i + 1) * θ := le_mul_of_one_le_left hθ (one_le_pow₀ hB1)
    calc
      _ ≤ B ^ (i + 1) * θ + B * r i := add_le_add h2 h1
      _ = _ := by simp only [r, pow_succ]; push_cast; ring
  have key : ∀ i ≤ d, ∃ g : ∀ k, V k → Finset α → K,
      ∀ t : V i,
        IsSignedCoboundary S (d + 1 - i) (I i t - signedTargetFaceSum bdy g i t) ∧
        signedNorm N S (d + 1 - i) (I i t - signedTargetFaceSum bdy g i t) ≤ r i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, fun t => ?_⟩
      simp only [Nat.sub_zero, signedTargetFaceSum, sub_zero]
      exact ⟨hvertices t, (hno t).trans (by simp [r])⟩
    | succ i ih =>
      intro hi
      obtain ⟨g', hg'⟩ := ih (by omega)
      set j := d - i with hj
      have hj1 : 1 ≤ j := by omega
      have hjd : j ≤ d := by omega
      have hij : d + 1 - i = j + 1 := by omega
      rw [hij] at hg'
      have hfill : ∀ (k : ℕ) (u : V k), ∃ x : Finset α → K, k = i →
          (∀ s ∈ S, #s = j + 1 →
            signedCobd K x s = (I k u - signedTargetFaceSum bdy g' k u) s) ∧
          signedNorm N S j x ≤ L * r i := by
        intro k u
        by_cases hu : k = i
        · subst k
          obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg' u
          obtain ⟨x, hx1, hx2⟩ := hcof j hj1 hjd ψ
          refine ⟨x, fun _ => ⟨fun s hs hsc => (hx1 s hs hsc).trans (hψ s hs hsc).symm,
            hx2.trans (mul_le_mul_of_nonneg_left ?_ hL)⟩⟩
          rw [← signedNorm_congr N hψ]
          exact hnorm
        · exact ⟨0, fun h => absurd h hu⟩
      choose g hg using hfill
      refine ⟨g, fun t => ?_⟩
      have hsize : d + 1 - (i + 1) = j := by omega
      rw [hsize]
      have hnorm : signedNorm N S j (I (i+1) t - signedTargetFaceSum bdy g (i+1) t) ≤ r (i + 1) := by
        rw [sub_eq_add_neg]
        refine ((signedNorm_add_le N _ _).trans (add_le_add ?_ ?_)).trans (hrsucc i)
        · have h := hsmall (i+1) (by omega) (by omega) t
          rwa [hsize] at h
        · rw [signedNorm_neg]
          change signedNorm N S j (∑ v, (-1 : ℤ)^v.val • g i (bdy i t v)) ≤ _
          refine (signedNorm_sum_le N _ _).trans ?_
          calc
            ∑ v : Fin (i+2), signedNorm N S j ((-1 : ℤ)^v.val • g i (bdy i t v)) ≤ ∑ _v : Fin (i+2), L * r i := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg, Int.cast_one,
                signedNorm_smul N (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))]
              exact (hg i (bdy i t v) rfl).2
            _ = (i+2 : ℝ) * (L * r i) := by simp
            _ ≤ (d+1 : ℝ) * (L * r i) := by
              have : (i+2 : ℝ) ≤ d+1 := by exact_mod_cast (show i+2 ≤ d+1 by omega)
              exact mul_le_mul_of_nonneg_right this (mul_nonneg hL (hr0 i))
      refine ⟨hvan j hj1 hjd _ ?_, hnorm⟩
      intro s hs hsc
      change signedCobd K (I (i+1) t - ∑ v, (-1 : ℤ)^v.val • g i (bdy i t v)) s = 0
      rw [map_sub, Pi.sub_apply, map_sum, Finset.sum_apply,
        hchain i (by omega) t s hs (by omega)]
      simp only [signedTargetFaceSum, Finset.sum_apply, Pi.smul_apply, map_zsmul]
      rw [← Finset.sum_sub_distrib]
      simp only [← zsmul_sub]
      have h1 : ∀ v : Fin (i+2), I i (bdy i t v) s - signedCobd K (g i (bdy i t v)) s =
          signedTargetFaceSum bdy g' i (bdy i t v) s := by
        intro v
        rw [(hg i (bdy i t v) rfl).1 s hs hsc, Pi.sub_apply, sub_sub_cancel]
      simp_rw [h1]
      have hsum : ∑ v : Fin (i+2), (-1 : ℤ)^v.val • signedTargetFaceSum bdy g' i (bdy i t v) s =
          signedTargetFaceSum bdy (signedTargetFaceSum bdy (fun k u => g' k u s)) (i+1) t := by
        cases i <;> simp [signedTargetFaceSum, Finset.sum_apply]
      rw [hsum]
      exact signedTargetFaceSum_sq bdy hdd _ _ _
  obtain ⟨g, hg⟩ := key d le_rfl
  simp only [Nat.add_sub_cancel_left] at hg
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, #x = 1 := by
    by_contra! hnone
    rw [N.norm_eq_zero fun s hs hsc => absurd hsc (hnone s hs)] at hN
    exact zero_ne_one hN
  have hzero : ∀ t : V d, (I d t - signedTargetFaceSum bdy g d t) x = 0 := by
    intro t
    obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg t
    have hψ' : ∀ s ∈ S, #s = 1 → (I d t - signedTargetFaceSum bdy g d t) s = ψ ∅ := by
      intro s hs hsc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hsc
      rw [hψ _ hs hsc, signedCobd_apply]
      simp [SetChain.sgn, SetChain.pos, Finset.filter_singleton]
    rw [hψ' x hx hxc]
    by_contra hne
    rw [signedNorm_congr N (ψ := fun _ => ψ ∅) hψ',
      signedNorm_const_nonzero N hne, hN] at hnorm
    exact absurd hnorm (not_le.2 (hrlt d le_rfl))
  have hsum : ∑ t ∈ F, c t * (I d t - signedTargetFaceSum bdy g d t) x = 0 :=
    Finset.sum_eq_zero fun t _ => by rw [hzero t, mul_zero]
  simp only [Pi.sub_apply, mul_sub] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have he : ∀ t : V d, signedTargetFaceSum bdy g d t x =
      signedTargetFaceSum bdy (fun k u => g k u x) d t := by
    cases d <;> simp [signedTargetFaceSum, Finset.sum_apply]
  rw [show ∑ t ∈ F, c t * signedTargetFaceSum bdy g d t x =
      ∑ t ∈ F, c t * signedTargetFaceSum bdy (fun k u => g k u x) d t from
    Finset.sum_congr rfl fun t _ => by rw [he t], hcycle _, sub_zero] at hsum
  exact hdegree x hx hxc hsum

end TopComb.TopologicalPach
