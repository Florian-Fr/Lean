module

public import TopComb.TopologicalPach.ManifoldSingularOverlap

/-!
# The relative overlap induction

In the relative chain-cochain overlap argument, target simplices in a
subcomplex have identically zero intersection cochains. Their fillers
may be chosen zero. Consequently the evaluation of the target boundary
against the final homotopy vanishes on a relative fundamental cycle.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory HomologicalComplex TauCeti
open scoped Simplicial

namespace TopComb.TopologicalPach

open Expansion
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The overlap induction for small singular simplices. The target may be
infinite; only the cycle `F` and each simplex's face set enter the sums. -/
theorem exists_large_relative_singular_vertex_intersection
    {S : Set (Finset α)} {N : FaceNorm α} {d : ℕ}
    {V : ℕ → Type*}
    (bdy : ∀ i, V (i+1) → Fin (i+2) → V i)
    (hdd : ∀ i (z : V i → ZMod 2) (t : V (i+2)),
      ∑ v : Fin (i+3), ∑ w : Fin (i+2), z (bdy i (bdy (i+1) t v) w) = 0)
    (A : ∀ i, Set (V i))
    (hA : ∀ i (t : V (i+1)), t ∈ A (i+1) → ∀ v, bdy i t v ∈ A i)
    (hN : N.norm S 1 1 = 1)
    {L θ μ : ℝ} (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hcof : ∀ n, 1 ≤ n → n ≤ d → IsCofilling N S n L)
    (hvan : ∀ n, 1 ≤ n → n ≤ d → CohomologyVanishes S n)
    (I : ∀ i, V i → Finset α → ZMod 2)
    (hI : ∀ i (t : V i), t ∈ A i → I i t = 0)
    (hchain : ∀ i < d, ∀ t : V (i+1), ∀ s ∈ S, #s = d+1-i →
      cobdTwo (I (i+1) t) s = ∑ v, I i (bdy i t v) s)
    (hvertices : ∀ t : V 0, IsCoboundary S (d + 1) (I 0 t))
    (hsmall : ∀ i, 1 ≤ i → i ≤ d → ∀ t : V i,
      N.norm S (d + 1 - i) (I i t) ≤ θ)
    (F : Finset (V d))
    (hcycle : ∀ g : ∀ i, V i → ZMod 2,
      (∀ i (t : V i), t ∈ A i → g i t = 0) →
      ∑ t ∈ F, targetFaceSum bdy g d t = 0)
    (hdegree : ∀ s ∈ S, #s = 1 →
      ∑ t ∈ F, I d t s = 1)
    (hconst : max 1 ((d + 1 : ℝ) * L) ^ d * (μ + d * θ) < 1) :
    ∃ t : V 0, μ < N.norm S (d + 1) (I 0 t) := by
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
  have key : ∀ i ≤ d, ∃ g : ∀ k, V k → Finset α → ZMod 2,
      (∀ k (t : V k), t ∈ A k → g k t = 0) ∧
      ∀ t : V i,
        IsCoboundary S (d + 1 - i) (I i t + targetFaceSum bdy g i t) ∧
        N.norm S (d + 1 - i) (I i t + targetFaceSum bdy g i t) ≤ r i := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨0, fun _ _ _ => rfl, fun t => ?_⟩
      simp only [Nat.sub_zero, targetFaceSum, add_zero]
      exact ⟨hvertices t, (hno t).trans (by simp [r])⟩
    | succ i ih =>
      intro hi
      obtain ⟨g', hg'A, hg'⟩ := ih (by omega)
      set j := d - i with hj
      have hj1 : 1 ≤ j := by omega
      have hjd : j ≤ d := by omega
      have hij : d + 1 - i = j + 1 := by omega
      rw [hij] at hg'
      have hfill : ∀ (k : ℕ) (u : V k), ∃ x : Finset α → ZMod 2, (u ∈ A k → x = 0) ∧ (k = i →
          (∀ s ∈ S, #s = j + 1 →
            cobdTwo x s = (I k u + targetFaceSum bdy g' k u) s) ∧
          N.norm S j x ≤ L * r i) := by
        intro k u
        by_cases hAu : u ∈ A k
        · refine ⟨0, fun _ => rfl, fun hk => ?_⟩
          subst k
          refine ⟨fun s hs hsc => ?_, ?_⟩
          · rw [hI i u hAu, zero_add]
            have hsum : targetFaceSum bdy g' i u = 0 := by
              cases i with
              | zero => rfl
              | succ i =>
                change ∑ v, g' i (bdy i u v) = 0
                exact Finset.sum_eq_zero fun v _ => hg'A i _ (hA i u hAu v)
            rw [hsum, map_zero]
          · change N.norm S j (fun _ => 0) ≤ L * r i
            rw [N.norm_eq_zero (fun s hs hsc => rfl)]
            exact mul_nonneg hL (hr0 i)
        by_cases hu : k = i
        · subst k
          obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg' u
          obtain ⟨x, hx1, hx2⟩ := hcof j hj1 hjd ψ
          refine ⟨x, fun h => absurd h hAu, fun _ => ⟨fun s hs hsc => (hx1 s hs hsc).trans (hψ s hs hsc).symm,
            hx2.trans (mul_le_mul_of_nonneg_left ?_ hL)⟩⟩
          rw [← N.norm_congr hψ]
          exact hnorm
        · exact ⟨0, fun _ => rfl, fun h => absurd h hu⟩
      choose g hg using hfill
      refine ⟨g, fun k t ht => (hg k t).1 ht, fun t => ?_⟩
      have hsize : d + 1 - (i + 1) = j := by omega
      rw [hsize]
      have hnorm : N.norm S j (I (i+1) t + targetFaceSum bdy g (i+1) t) ≤ r (i + 1) := by
        refine ((N.norm_add_le _ _).trans (add_le_add ?_ ?_)).trans (hrsucc i)
        · have h := hsmall (i+1) (by omega) (by omega) t
          rwa [hsize] at h
        · change N.norm S j (∑ v, g i (bdy i t v)) ≤ _
          refine (N.norm_sum_le _ _).trans ?_
          calc
            ∑ v : Fin (i+2), N.norm S j (g i (bdy i t v)) ≤ ∑ _v : Fin (i+2), L * r i :=
              Finset.sum_le_sum fun v _ => ((hg i (bdy i t v)).2 rfl).2
            _ = (i+2 : ℝ) * (L * r i) := by simp
            _ ≤ (d+1 : ℝ) * (L * r i) := by
              have : (i+2 : ℝ) ≤ d+1 := by exact_mod_cast (show i+2 ≤ d+1 by omega)
              exact mul_le_mul_of_nonneg_right this (mul_nonneg hL (hr0 i))
      refine ⟨hvan j hj1 hjd _ ?_, hnorm⟩
      intro s hs hsc
      change cobdTwo (I (i+1) t + ∑ v, g i (bdy i t v)) s = 0
      rw [map_add, Pi.add_apply, map_sum, Finset.sum_apply,
        hchain i (by omega) t s hs (by omega), ← Finset.sum_add_distrib]
      have h1 : ∀ v : Fin (i+2), I i (bdy i t v) s + cobdTwo (g i (bdy i t v)) s =
          targetFaceSum bdy g' i (bdy i t v) s := by
        intro v
        rw [((hg i (bdy i t v)).2 rfl).1 s hs hsc, Pi.add_apply, ← add_assoc,
          show I i (bdy i t v) s + I i (bdy i t v) s = 0 from CharTwo.add_self_eq_zero _, zero_add]
      simp_rw [h1]
      have hsum : ∑ v : Fin (i+2), targetFaceSum bdy g' i (bdy i t v) s =
          targetFaceSum bdy (targetFaceSum bdy (fun k u => g' k u s)) (i+1) t := by
        cases i <;> simp [targetFaceSum, Finset.sum_apply]
      rw [hsum]
      exact targetFaceSum_sq bdy hdd _ _ _
  obtain ⟨g, hgA, hg⟩ := key d le_rfl
  simp only [Nat.add_sub_cancel_left] at hg
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, #x = 1 := by
    by_contra! hnone
    rw [N.norm_eq_zero fun s hs hsc => absurd hsc (hnone s hs)] at hN
    exact zero_ne_one hN
  have hzero : ∀ t : V d, (I d t + targetFaceSum bdy g d t) x = 0 := by
    intro t
    obtain ⟨⟨ψ, hψ⟩, hnorm⟩ := hg t
    have hψ' : ∀ s ∈ S, #s = 1 → (I d t + targetFaceSum bdy g d t) s = ψ ∅ := by
      intro s hs hsc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hsc
      rw [hψ _ hs hsc, cobdTwo_apply]
      simp
    rw [hψ' x hx hxc]
    by_contra hne
    have h1 : ψ ∅ = 1 := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hne
    rw [N.norm_congr (ψ := 1) fun s hs hsc => (hψ' s hs hsc).trans h1, hN] at hnorm
    exact absurd hnorm (not_le.2 (hrlt d le_rfl))
  have hsum : ∑ t ∈ F, (I d t + targetFaceSum bdy g d t) x = 0 :=
    Finset.sum_eq_zero fun t _ => hzero t
  simp only [Pi.add_apply] at hsum
  rw [Finset.sum_add_distrib] at hsum
  rw [hdegree x hx hxc] at hsum
  have he : ∀ t : V d, targetFaceSum bdy g d t x =
      targetFaceSum bdy (fun k u => g k u x) d t := by
    cases d <;> simp [targetFaceSum, Finset.sum_apply]
  rw [Finset.sum_congr rfl fun t _ => he t, hcycle _ (fun k t ht => congrFun (hgA k t ht) x), add_zero] at hsum
  exact one_ne_zero hsum

end TopComb.TopologicalPach
