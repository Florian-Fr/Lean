import SphericalRips.RipsSpecCardinal

/-!
# Reversing a lift (Lemma `lem:apex`) and stressed sets on a circle (Lemma `lem:circle`)

Manuscript, Lemma `lem:apex`: if a point `x` of a stressed support at `arccos(-α)` is tight to all
other points `yᵢ = -α x + √(1-α²) uᵢ`, then the `uᵢ` carry the restricted stress at
`arccos(-α')`, `α' = α/(1-α)`, with positive stressed degrees (`apex_lemma`).

Manuscript, Lemma `lem:circle`: the stressed support of a stationary configuration on `S¹` of
diameter `D < π` is a regular `p`-gon with `p` odd and `D = u_p = π - π/p`
(`circle_classification`).
-/

noncomputable section

open Finset Real
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## Lemma `lem:apex` -/

section Apex

variable {m : ℕ}

/-- The projection `u = (y + α x)/√(1-α²)` of a point `y` tight to the apex `x`. -/
def apexProj (α : ℝ) (x y : Eu m) : Eu m := (1 / √(1 - α ^ 2)) • (y + α • x)

/-- Its inverse `y = -α x + √(1-α²) u`. -/
def apexLift (α : ℝ) (x u : Eu m) : Eu m := -α • x + √(1 - α ^ 2) • u

theorem apexLift_apexProj {α : ℝ} (hα : α ^ 2 < 1) (x y : Eu m) :
    apexLift α x (apexProj α x y) = y := by
  have hs : √(1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [apexLift, apexProj]
  rw [smul_smul, mul_one_div_cancel hs, one_smul, neg_smul]; abel

theorem apexProj_apexLift {α : ℝ} (hα : α ^ 2 < 1) (x u : Eu m) :
    apexProj α x (apexLift α x u) = u := by
  have hs : √(1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp only [apexLift, apexProj]
  rw [show -α • x + √(1 - α ^ 2) • u + α • x = √(1 - α ^ 2) • u by rw [neg_smul]; abel,
    smul_smul,
    one_div_mul_cancel hs, one_smul]

theorem inner_apexProj_apex {α : ℝ} {x y : Eu m} (hx : ‖x‖ = 1) (hxy : ⟪x, y⟫ = -α) :
    ⟪apexProj α x y, x⟫ = 0 := by
  rw [apexProj, real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hx, real_inner_comm, hxy]; ring

theorem inner_apexProj {α : ℝ} (hα : α ^ 2 < 1) {x y z : Eu m} (hx : ‖x‖ = 1)
    (hxy : ⟪x, y⟫ = -α) (hxz : ⟪x, z⟫ = -α) :
    ⟪apexProj α x y, apexProj α x z⟫ = (⟪y, z⟫ - α ^ 2) / (1 - α ^ 2) := by
  have hs2 : √(1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt (by linarith)
  have hs : √(1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  rw [apexProj, apexProj, real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
    real_inner_comm x y, hxy, hxz]
  have hc : (1 / √(1 - α ^ 2)) * (1 / √(1 - α ^ 2)) = 1 / (1 - α ^ 2) := by
    rw [div_mul_div_comm, one_mul, ← sq, hs2]
  rw [← mul_assoc, hc]
  have : (1 : ℝ) - α ^ 2 ≠ 0 := by nlinarith
  field_simp; ring

/-- **Lemma `lem:apex`.** Let `S` be a positively stressed set at pair bound `-α`, `0 < α < 1`,
and `x ∈ S` tight to every other point. Then the projections `u = (y + α x)/√(1-α²)` of the
other points are unit vectors orthogonal to `x` forming a positively stressed set at pair bound
`-α/(1-α)`, and `y = -α x + √(1-α²) u`. -/
theorem apex_lemma {S : Finset (Eu m)} {α : ℝ} (hS : IsStressedSet S α) (hα0 : 0 < α)
    (hα1 : α < 1) {x : Eu m} (hx : x ∈ S) (htight : ∀ y ∈ S, y ≠ x → ⟪x, y⟫ = -α) :
    IsStressedSet ((S.erase x).image (apexProj α x)) (α / (1 - α)) ∧
      (∀ y ∈ S.erase x, ⟪apexProj α x y, x⟫ = 0) ∧
      Set.InjOn (apexProj α x) (S.erase x) ∧
      ∀ y ∈ S.erase x, apexLift α x (apexProj α x y) = y := by
  classical
  have hα2 : α ^ 2 < 1 := by nlinarith
  have h1α : 0 < 1 - α := by linarith
  obtain ⟨hne, hunit, hpair, W, hW0, hWt, hWeq, hWdeg, hWsym⟩ := hS
  have hxn : ‖x‖ = 1 := hunit x hx
  have hinv := apexLift_apexProj (m := m) hα2 x
  have hinj : Set.InjOn (apexProj α x) (S.erase x) := by
    intro y _ z _ e; rw [← hinv y, ← hinv z, e]
  have ht : ∀ y ∈ S.erase x, ⟪x, y⟫ = -α := fun y hy =>
    htight y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
  refine ⟨?_, fun y hy => inner_apexProj_apex hxn (ht y hy), hinj, fun y _ => hinv y⟩
  set U := (S.erase x).image (apexProj α x) with hU
  set α' := α / (1 - α) with hα'
  -- every point of `S` other than `x` is tight to `x`, so `S.erase x` is nonempty
  obtain ⟨y0, hy0⟩ : (S.erase x).Nonempty := by
    obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero (hWdeg x hx).ne'
    obtain ⟨huS, hxu, -⟩ := hWt x u hu
    exact ⟨u, mem_erase.mpr ⟨Ne.symm hxu, huS⟩⟩
  -- the degree identity at a point `y ≠ x`
  have hdeg : ∀ y ∈ S.erase x,
      W y x = α / (1 - α) * ∑ z ∈ S.erase x, W y z ∧
      ∑ z ∈ S, W y z = (∑ z ∈ S.erase x, W y z) / (1 - α) := by
    intro y hy
    have hyS := mem_of_mem_erase hy
    have e := congrArg (fun v => ⟪v, x⟫) (hWeq y hyS)
    simp only [sum_inner, real_inner_smul_left] at e
    rw [← add_sum_erase S _ hx, real_inner_self_eq_norm_sq, hxn, real_inner_comm,
      ht y hy, ← add_sum_erase S _ hx] at e
    have e2 : ∑ z ∈ S.erase x, W y z * ⟪z, x⟫ = ∑ z ∈ S.erase x, W y z * (-α) :=
      sum_congr rfl fun z hz => by rw [real_inner_comm, ht z hz]
    rw [e2, ← sum_mul] at e
    have hsplit : ∑ z ∈ S, W y z = W y x + ∑ z ∈ S.erase x, W y z := (add_sum_erase S _ hx).symm
    constructor
    · field_simp; nlinarith
    · rw [hsplit]; field_simp; nlinarith
  refine ⟨⟨apexProj α x y0, mem_image_of_mem _ hy0⟩, ?_, ?_, ?_⟩
  · -- unit vectors
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    apply norm_eq_one_of_sq
    rw [← real_inner_self_eq_norm_sq, inner_apexProj hα2 hxn (ht y hy) (ht y hy),
      real_inner_self_eq_norm_sq, hunit y (mem_of_mem_erase hy)]
    have : (1 : ℝ) - α ^ 2 ≠ 0 := by nlinarith
    field_simp
  · -- pair bound
    intro u hu v hv huv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hyz : y ≠ z := fun e => huv (e ▸ rfl)
    rw [inner_apexProj hα2 hxn (ht y hy) (ht z hz), hα', le_div_iff₀ (by nlinarith)]
    have := hpair y (mem_of_mem_erase hy) z (mem_of_mem_erase hz) hyz
    have e : -(α / (1 - α)) * (1 - α ^ 2) = -α - α ^ 2 := by field_simp; ring
    linarith
  · -- the restricted stress
    have hpl := apexProj_apexLift (m := m) hα2 x
    set W' : Eu m → Eu m → ℝ := fun u v =>
      if apexLift α x u ∈ S.erase x ∧ apexLift α x v ∈ S.erase x then
        W (apexLift α x u) (apexLift α x v) else 0 with hW'
    have hW'proj : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x,
        W' (apexProj α x y) (apexProj α x z) = W y z := by
      intro y hy z hz; simp only [hW', hinv, hy, hz, and_self, ↓reduceIte]
    have hreidx : ∀ y ∈ S.erase x, ∀ g : Eu m → Eu m,
        ∑ v ∈ U, W' (apexProj α x y) v • g v =
          ∑ z ∈ S.erase x, W y z • g (apexProj α x z) := by
      intro y hy g
      rw [hU, sum_image hinj]
      exact sum_congr rfl fun z hz => by rw [hW'proj y hy z hz]
    have hreidx' : ∀ y ∈ S.erase x,
        ∑ v ∈ U, W' (apexProj α x y) v = ∑ z ∈ S.erase x, W y z := by
      intro y hy
      rw [hU, sum_image hinj]
      exact sum_congr rfl fun z hz => by rw [hW'proj y hy z hz]
    refine ⟨W', fun u v => by simp only [hW']; split_ifs <;> simp [hW0],
      fun u v h => ?_, fun u hu => ?_, fun u hu => ?_, fun u v => ?_⟩
    · simp only [hW'] at h
      split_ifs at h with hc
      · obtain ⟨-, hne', htt⟩ := hWt _ _ h
        refine ⟨?_, fun e => hne' (by rw [e]), ?_⟩
        · rw [← hpl v]; exact mem_image_of_mem _ hc.2
        · rw [← hpl u, ← hpl v, inner_apexProj hα2 hxn (ht _ hc.1) (ht _ hc.2), htt, hα']
          have : (1 : ℝ) - α ^ 2 ≠ 0 := by nlinarith
          have : (1 : ℝ) - α ≠ 0 := by linarith
          field_simp; ring
      · exact absurd rfl h
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      have hyS := mem_of_mem_erase hy
      obtain ⟨hWx, hh⟩ := hdeg y hy
      set h' := ∑ z ∈ S.erase x, W y z with hh'
      have hsum := hreidx y hy id
      simp only [id] at hsum
      rw [hsum, hreidx' y hy]
      have hA : ∑ z ∈ S.erase x, W y z • z = (-α * (h' / (1 - α))) • y - W y x • x := by
        have := hWeq y hyS
        rw [← add_sum_erase S _ hx, hh] at this
        rw [← this]; abel
      have hterm : ∑ z ∈ S.erase x, W y z • apexProj α x z =
          (1 / √(1 - α ^ 2)) • (∑ z ∈ S.erase x, W y z • z) +
            ((1 / √(1 - α ^ 2)) * α * h') • x := by
        rw [smul_sum, hh', mul_sum, sum_smul, ← sum_add_distrib]
        exact sum_congr rfl fun z _ => by simp only [apexProj]; module
      rw [hterm, hA, hWx, apexProj, hα']
      match_scalars <;> field_simp <;> ring
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
      rw [hreidx' y hy]
      have hpos := hWdeg y (mem_of_mem_erase hy)
      rw [(hdeg y hy).2] at hpos
      exact (div_pos_iff_of_pos_right h1α).mp hpos
    · simp only [hW']
      split_ifs with h1 h2 h2
      · exact hWsym _ _
      · exact absurd ⟨h1.2, h1.1⟩ h2
      · exact absurd ⟨h2.2, h2.1⟩ h1
      · rfl

end Apex

end SphericalRips
