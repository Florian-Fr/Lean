module

public import TopComb.MW.PLB.Statements

@[expose] public section

/-!
# Boundary tuples of the cut-down family are off the diagonal (for `CutDownStmt`)

The last clause of `CutDownStmt` is formal: if `φ` is injective on `V`, maps `Z = ⋂ Mᵢ` into the
open ball, and the family `gᵢ = φ ∘ aᵢ` is proper with `aᵢ (Cube) ⊆ V ∩ Mᵢ`, then
`(g₁ u₁, …, g_q u_q)` is not on the diagonal when some `uᵢ` is on the boundary sphere: a diagonal
value `φ z` would have `z ∈ ⋂ Mᵢ = Z`, hence lie in the open ball, but `gᵢ uᵢ` is on the sphere.
-/

noncomputable section

open Set Metric

namespace TopComb.MW.L4.CutDown

/-- A point of the unit sphere of a finite product (sup norm) has a coordinate on the unit
sphere. -/
theorem exists_norm_eq_one {q : ℕ} {m : Fin q → ℕ} {x : CubeSp m} (hx : x ∈ CubeProdBd m) :
    ∃ i, ‖x i‖ = 1 := by
  rw [mem_sphere_zero_iff_norm] at hx
  by_contra h
  push Not at h
  have hlt : ‖x‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i =>
    lt_of_le_of_ne (hx ▸ norm_le_pi_norm x i) (h i)
  exact hlt.ne hx

/-- **Boundary tuples are off the diagonal** (the last clause of `CutDownStmt`). -/
theorem tup_mapsTo_offDiag {q s : ℕ} {m : Fin q → ℕ} {V : Set (Fin s → ℝ)}
    {M : Fin q → Set (Fin s → ℝ)} {φ : (Fin s → ℝ) → Fin s → ℝ}
    {a : ∀ i, (Fin (m i) → ℝ) → Fin s → ℝ} (hφ : InjOn φ V)
    (hZ : MapsTo φ (⋂ i, M i) (ball 0 1)) (ha : ∀ i, MapsTo (a i) (Cube (m i)) (V ∩ M i))
    (hp : IsProperFamily (fun i => φ ∘ a i)) :
    MapsTo (tup fun i => φ ∘ a i) (CubeProdBd m) (OffDiag q s (Cube s)) := by
  intro x hx
  have hxi : ∀ i, x i ∈ Cube (m i) := fun i => mem_closedBall_zero_iff.2
    ((norm_le_pi_norm x i).trans (mem_sphere_zero_iff_norm.1 hx).le)
  refine ⟨fun i => (hp i).2.1 (hxi i), ?_⟩
  obtain ⟨i₀, hi₀⟩ := exists_norm_eq_one hx
  by_contra hne
  push Not at hne
  have hsph : φ (a i₀ (x i₀)) ∈ sphere (0 : Fin s → ℝ) 1 :=
    ((hp i₀).2.2 (x i₀) (hxi i₀)).2 (mem_sphere_zero_iff_norm.2 hi₀)
  have heq : ∀ j, a j (x j) = a i₀ (x i₀) := fun j =>
    hφ (ha j (hxi j)).1 (ha i₀ (hxi i₀)).1 (hne j i₀)
  have hmem : a i₀ (x i₀) ∈ ⋂ i, M i := mem_iInter.2 fun j => heq j ▸ (ha j (hxi j)).2
  have hb := hZ hmem
  rw [mem_ball_zero_iff] at hb
  rw [mem_sphere_zero_iff_norm] at hsph
  exact hb.ne hsph

end TopComb.MW.L4.CutDown
