module

public import TopComb.MW.PLB.Basic

@[expose] public section

/-!
# Collar absorption

Let `F` and `Ft` be proper families joined on the boundary spheres by a homotopy `β` of maps of
spheres into the sphere, without boundary `r`-fold points at any time. Then a solution of local
disjunction for `Ft` gives one for `F` (`ldSol_of_collar`): shrink the solution into the half
cube and fill the collar `{½ ≤ ‖x‖ ≤ 1}` radially by the boundary homotopy,
`x ↦ ‖x‖ • β (2 - 2‖x‖) (x / ‖x‖)`. An `r`-fold point in the collar would have equal norms (each
value is `‖x‖` times a point of the sphere, and each ray from `0` meets the sphere once), hence
be a boundary `r`-fold point of `β` at one time.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4

variable {r d : ℕ} {n : Fin r → ℕ}

/-- The collared family: the solution `S` shrunk into the half cube, and the boundary homotopy
`β` radially in the collar. -/
def collarFam (S : CubeFamily r d n) (β : ℝ → CubeFamily r d n) : CubeFamily r d n :=
  fun i x => if ‖x‖ ≤ 1 / 2 then (1 / 2 : ℝ) • S i ((2 : ℝ) • x)
    else ‖x‖ • β (2 - 2 * ‖x‖) i (‖x‖⁻¹ • x)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem two_smul_mem_closedBall {x : E} (hx : ‖x‖ ≤ 1 / 2) : (2 : ℝ) • x ∈ closedBall (0 : E) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul]; norm_num; linarith

theorem inv_norm_smul_mem_sphere {x : E} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem two_smul_mem_sphere_iff {x : E} : (2 : ℝ) • x ∈ sphere (0 : E) 1 ↔ ‖x‖ = 1 / 2 := by
  rw [mem_sphere_zero_iff_norm, norm_smul]; norm_num; constructor <;> intro h <;> linarith

end

variable {S F Ft : CubeFamily r d n} {β : ℝ → CubeFamily r d n}

/-- Hypotheses on the boundary homotopy. -/
structure CollarData (F Ft : CubeFamily r d n) (β : ℝ → CubeFamily r d n) : Prop where
  cont : ∀ i, ContinuousOn (fun p : ℝ × (Fin (n i) → ℝ) => β p.1 i p.2) (Icc 0 1 ×ˢ sphere 0 1)
  sph : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, MapsTo (β t i) (sphere 0 1) (sphere 0 1)
  zero : ∀ i, EqOn (β 0 i) (F i) (sphere 0 1)
  one : ∀ i, EqOn (β 1 i) (Ft i) (sphere 0 1)
  free : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : CubeSp n, (∀ i, x i ∈ sphere (0 : Fin (n i) → ℝ) 1) →
    ∃ i j, β t i (x i) ≠ β t j (x j)

theorem collarFam_of_le {i : Fin r} {x : Fin (n i) → ℝ} (hx : ‖x‖ ≤ 1 / 2) :
    collarFam S β i x = (1 / 2 : ℝ) • S i ((2 : ℝ) • x) := by
  simp only [collarFam, hx, ↓reduceIte]

theorem collarFam_of_lt {i : Fin r} {x : Fin (n i) → ℝ} (hx : 1 / 2 < ‖x‖) :
    collarFam S β i x = ‖x‖ • β (2 - 2 * ‖x‖) i (‖x‖⁻¹ • x) := by
  simp only [collarFam, not_le.2 hx, ↓reduceIte]

/-- In the collar (including radius `½`), the collared family is the radial formula. -/
theorem collarFam_of_mem_collar (hD : CollarData F Ft β) {S : CubeFamily r d n}
    (hS : ∀ i, EqOn (S i) (Ft i) (sphere 0 1)) {i : Fin r} {x : Fin (n i) → ℝ}
    (hx : x ∈ collar (Fin (n i) → ℝ)) :
    collarFam S β i x = ‖x‖ • β (2 - 2 * ‖x‖) i (‖x‖⁻¹ • x) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [collarFam_of_le h.ge, ← h]
    have hx0 : x ≠ 0 := by rintro rfl; norm_num at h
    have h2 : (2 : ℝ) • x ∈ sphere (0 : Fin (n i) → ℝ) 1 := two_smul_mem_sphere_iff.2 h.symm
    rw [hS i h2, ← hD.one i h2, show (2 : ℝ) - 2 * (1 / 2) = 1 by norm_num,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  · exact collarFam_of_lt h

theorem norm_collar_val (hD : CollarData F Ft β) {i : Fin r} {x : Fin (n i) → ℝ}
    (hx : x ∈ collar (Fin (n i) → ℝ)) :
    ‖‖x‖ • β (2 - 2 * ‖x‖) i (‖x‖⁻¹ • x)‖ = ‖x‖ := by
  have hx0 : x ≠ 0 := by rintro rfl; have := hx.1; norm_num at this
  have ht : 2 - 2 * ‖x‖ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have := hD.sph _ ht i (inv_norm_smul_mem_sphere hx0)
  rw [mem_sphere_zero_iff_norm] at this
  rw [norm_smul, norm_norm, this, mul_one]

theorem continuousOn_collarFam (hD : CollarData F Ft β) (hS : IsProperFamily S)
    (hSb : ∀ i, EqOn (S i) (Ft i) (sphere 0 1)) (i : Fin r) :
    ContinuousOn (collarFam S β i) (Cube (n i)) := by
  rw [Cube, closedBall_eq_union_collar]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall isClosed_collar
  · have hc : ContinuousOn (fun x : Fin (n i) → ℝ => (1 / 2 : ℝ) • S i ((2 : ℝ) • x))
        (closedBall 0 (1 / 2)) :=
      ContinuousOn.const_smul (c := (1 / 2 : ℝ)) (g := fun x : Fin (n i) → ℝ => S i ((2 : ℝ) • x))
        ((hS i).1.comp (continuous_const_smul (2 : ℝ)).continuousOn fun x hx =>
          two_smul_mem_closedBall (mem_closedBall_zero_iff.1 hx))
    exact hc.congr fun x hx => collarFam_of_le (mem_closedBall_zero_iff.1 hx)
  · have hm : MapsTo (fun x : Fin (n i) → ℝ => (2 - 2 * ‖x‖, ‖x‖⁻¹ • x))
        (collar (Fin (n i) → ℝ)) (Icc 0 1 ×ˢ sphere 0 1) := fun x hx => by
      have hx0 : x ≠ 0 := by rintro rfl; have := hx.1; norm_num at this
      exact ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, inv_norm_smul_mem_sphere hx0⟩
    have hnz : ∀ x ∈ collar (Fin (n i) → ℝ), ‖x‖ ≠ 0 := fun x hx h => by
      have := hx.1; rw [h] at this; norm_num at this
    have hpc : ContinuousOn (fun x : Fin (n i) → ℝ => (2 - 2 * ‖x‖, ‖x‖⁻¹ • x))
        (collar (Fin (n i) → ℝ)) :=
      (continuous_const.sub (continuous_const.mul continuous_norm)).continuousOn.prodMk
        ((continuous_norm.continuousOn.inv₀ hnz).smul continuousOn_id)
    have hc := continuous_norm.continuousOn.smul ((hD.cont i).comp hpc hm)
    exact hc.congr fun x hx => collarFam_of_mem_collar hD hSb hx

theorem collarFam_mem_ball_half {S : CubeFamily r d n} (hS : IsProperFamily S) {i : Fin r}
    {x : Fin (n i) → ℝ} (hx : ‖x‖ ≤ 1 / 2) : ‖collarFam S β i x‖ ≤ 1 / 2 := by
  rw [collarFam_of_le hx, norm_smul]
  have := mem_closedBall_zero_iff.1 ((hS i).2.1 (two_smul_mem_closedBall hx))
  norm_num; linarith

/-- **Collar absorption.** -/
theorem ldSol_of_collar (hD : CollarData F Ft β)
    (h : LDSol (FamilyClass.all r d) Ft) : LDSol (FamilyClass.all r d) F := by
  obtain ⟨S, hS, -, hSb, hfree⟩ := h
  have hcol : ∀ i (x : Fin (n i) → ℝ), x ∈ Cube (n i) → 1 / 2 ≤ ‖x‖ →
      x ∈ collar (Fin (n i) → ℝ) := fun i x hx h => ⟨h, mem_closedBall_zero_iff.1 hx⟩
  refine ⟨collarFam S β, fun i => ⟨continuousOn_collarFam hD hS hSb i, fun x hx => ?_,
    fun x hx => ?_⟩, trivial, fun i x hx => ?_, fun x hx => ?_⟩
  · rcases le_or_gt ‖x‖ (1 / 2) with h | h
    · exact mem_closedBall_zero_iff.2 ((collarFam_mem_ball_half hS h).trans (by norm_num))
    · rw [mem_closedBall_zero_iff, collarFam_of_mem_collar hD hSb (hcol i x hx h.le),
        norm_collar_val hD (hcol i x hx h.le)]
      exact mem_closedBall_zero_iff.1 hx
  · rcases le_or_gt ‖x‖ (1 / 2) with h | h
    · have h1 := collarFam_mem_ball_half (β := β) hS h
      constructor
      · intro hs; rw [mem_sphere_zero_iff_norm] at hs; linarith
      · intro hs; rw [mem_sphere_zero_iff_norm] at hs; linarith
    · rw [collarFam_of_mem_collar hD hSb (hcol i x hx h.le), mem_sphere_zero_iff_norm,
        norm_collar_val hD (hcol i x hx h.le), mem_sphere_zero_iff_norm]
  · have h1 : (1 : ℝ) / 2 < ‖x‖ := by rw [mem_sphere_zero_iff_norm.1 hx]; norm_num
    rw [collarFam_of_lt h1, mem_sphere_zero_iff_norm.1 hx]
    simp only [inv_one, one_smul, mul_one, sub_self]
    exact hD.zero i hx
  · -- `r`-fold freeness
    by_contra hall
    push Not at hall
    have hxc : ∀ i, x i ∈ Cube (n i) := mem_cube_of_mem_cubeProd hx
    by_cases hsmall : ∀ i, ‖x i‖ < 1 / 2
    · -- all in the inner part: an `r`-fold point of `S`
      have h2 : (2 : ℝ) • x ∈ CubeProd n := by
        rw [CubeProd, mem_closedBall_zero_iff, norm_smul]
        rcases isEmpty_or_nonempty (Fin r) with hr | hr
        · rw [Subsingleton.elim x 0]; simp
        · have : ‖x‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => (hsmall i).le
          norm_num; linarith
      obtain ⟨i, j, hij⟩ := hfree _ h2
      apply hij
      have e := hall i j
      rw [collarFam_of_le (hsmall i).le, collarFam_of_le (hsmall j).le] at e
      exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) e
    · push Not at hsmall
      obtain ⟨k, hk⟩ := hsmall
      -- the common value has norm `‖x k‖ ≥ ½`, so every point lies in the collar
      have hval : ∀ i, ‖collarFam S β i (x i)‖ = ‖x k‖ := fun i => by
        rw [hall i k, collarFam_of_mem_collar hD hSb (hcol k _ (hxc k) hk),
          norm_collar_val hD (hcol k _ (hxc k) hk)]
      have hge : ∀ i, 1 / 2 ≤ ‖x i‖ := fun i => by
        by_contra hlt
        push Not at hlt
        have := collarFam_mem_ball_half (β := β) hS hlt.le
        rw [hval i] at this
        have h' : ‖x k‖ = 1 / 2 := le_antisymm this hk
        have hS2 : (1 / 2 : ℝ) • S i ((2 : ℝ) • x i) = collarFam S β i (x i) :=
          (collarFam_of_le hlt.le).symm
        have hn : ‖S i ((2 : ℝ) • x i)‖ = 1 := by
          have := hval i; rw [← hS2, norm_smul, h'] at this; norm_num at this; linarith
        have hin : (2 : ℝ) • x i ∉ sphere (0 : Fin (n i) → ℝ) 1 := by
          rw [two_smul_mem_sphere_iff]; exact ne_of_lt hlt
        exact hin (((hS i).2.2 _ (two_smul_mem_closedBall hlt.le)).1
          (mem_sphere_zero_iff_norm.2 hn))
      have hxi : ∀ i, x i ∈ collar (Fin (n i) → ℝ) := fun i => hcol i _ (hxc i) (hge i)
      have hnorm : ∀ i, ‖x i‖ = ‖x k‖ := fun i => by
        rw [← norm_collar_val hD (hxi i), ← collarFam_of_mem_collar hD hSb (hxi i), hval i]
      have hρ : 0 < ‖x k‖ := by linarith [hge k]
      have ht : 2 - 2 * ‖x k‖ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(hxi k).2], by linarith [hge k]⟩
      obtain ⟨i, j, hij⟩ := hD.free _ ht (fun i => ‖x i‖⁻¹ • x i) fun i =>
        inv_norm_smul_mem_sphere (fun h0 => by have := hge i; rw [h0, norm_zero] at this; norm_num at this)
      apply hij
      have e := hall i j
      rw [collarFam_of_mem_collar hD hSb (hxi i), collarFam_of_mem_collar hD hSb (hxi j),
        hnorm i, hnorm j] at e
      rw [hnorm i, hnorm j]
      exact smul_right_injective _ hρ.ne' e

end TopComb.MW.L4
