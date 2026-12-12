module

public import TopComb.Obstruction.GenericValues
public import TopComb.Obstruction.SubgroupDefs

@[expose] public section

/-!
# Generic lattice values equivariant for a permutation subgroup

Subgroup averaging preserves prescribed equivariant samples. On the orbit-free carriers of
product cells its values can be independently prescribed, so determinant conditions give a
dense family of regular perturbations. This supplies the subgroup version of the approximation
used for Lemma 4.3 of arXiv:1806.02484.
-/

noncomputable section

open Finset Matrix
open scoped Classical

namespace TopComb.Obstruction.SubgroupData

variable {N m d : ℕ}

/-- The symmetrization of values at the lattice points. -/
def symL (G : Subgroup (Equiv.Perm (Fin (m + 1)))) :
    ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) →ₗ[ℝ]
    ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) where
  toFun Z c := ∑ π : G,
    actE (π : Equiv.Perm (Fin (m + 1))) (Z (lact (π : Equiv.Perm (Fin (m + 1)))⁻¹ c))
  map_add' Z Z' := by
    funext c
    simp [map_add, sum_add_distrib]
  map_smul' a Z := by
    funext c
    simp [map_smul, smul_sum]

variable (G : Subgroup (Equiv.Perm (Fin (m + 1))))

theorem symL_apply (Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (c : Fin ((m + 1) * N + 1) → ℤ) :
    symL G Z c = ∑ π : G,
      actE (π : Equiv.Perm (Fin (m + 1))) (Z (lact (π : Equiv.Perm (Fin (m + 1)))⁻¹ c)) := rfl

/-- The symmetrized values are equivariant. -/
theorem symL_lact (Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (σ : G) (c : Fin ((m + 1) * N + 1) → ℤ) :
    symL G Z (lact (σ : Equiv.Perm (Fin (m + 1))) c) =
      actE (σ : Equiv.Perm (Fin (m + 1))) (symL G Z c) := by
  rw [symL_apply, symL_apply, map_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft σ) _).symm.trans (sum_congr rfl fun ρ _ => ?_)
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul]
  rw [actE_mul, LinearMap.comp_apply, _root_.mul_inv_rev, lact_mul,
    ← lact_mul (σ : Equiv.Perm (Fin (m + 1)))⁻¹ (σ : Equiv.Perm (Fin (m + 1))),
    inv_mul_cancel, lact_one]

theorem continuous_symL_apply (c : Fin ((m + 1) * N + 1) → ℤ) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ => symL G Z c := by
  simp only [symL_apply]
  exact continuous_finsetSum _ fun π _ =>
    (LinearMap.continuous_of_finiteDimensional
      (actE (π : Equiv.Perm (Fin (m + 1))))).comp (continuous_apply _)

/-- On an orbit-free set the symmetrized values are free. -/
theorem symL_ite {S : Finset (Fin ((m + 1) * N + 1) → ℤ)} (hS : OrbitFree S)
    (w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) {c : Fin ((m + 1) * N + 1) → ℤ}
    (hc : c ∈ S) : symL G (fun c => if c ∈ S then w c else 0) c = w c := by
  rw [symL_apply, Finset.sum_eq_single 1]
  · simp [lact_one, hc, actE_one]
  · intro π _ hπ
    have : lact π⁻¹ c ∉ S := fun h =>
      hπ (Subtype.ext (inv_eq_one.1 (hS c hc _ h (π : Equiv.Perm (Fin (m + 1)))⁻¹ rfl)))
    simp [this]
  · simp

/-! ### Density -/

section Dense

variable (S : Finset (Fin ((m + 1) * N + 1) → ℤ))

theorem continuous_det_linMat (hk : #S ≤ m * d) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ =>
      (linMat (symL G Z) S hk).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [linMat, of_apply]
  exact (continuous_apply _).comp (continuous_symL_apply G _)

theorem continuous_det_affMat (hk : #S = m * d + 1) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ =>
      (affMat (symL G Z) S hk).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [affMat, of_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_symL_apply G _)
  · exact continuous_const

variable {S}

theorem dense_det_linMat (hS : OrbitFree S) (hk : #S ≤ m * d) :
    Dense {Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ |
      (linMat (symL G Z) S hk).det ≠ 0} := by
  set w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ := fun c =>
    if hc : c ∈ S then Pi.single (Fin.castLE hk (S.equivFin ⟨c, hc⟩)) 1 else 0 with hw
  refine PLApprox.dense_det_ne_zero (fun Z => linMat (symL G Z) S hk) (fun y₀ y₁ τ i j => ?_)
    (y₁ := fun c => if c ∈ S then w c else 0) ?_
  · simp only [linMat, of_apply, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
  · have hM : linMat (symL G fun c => if c ∈ S then w c else 0) S hk = 1 := by
      ext i j
      simp only [linMat, of_apply]
      rw [symL_ite G hS w (S.equivFin.symm j).2]
      simp [hw, Matrix.one_apply, Pi.single_apply]
    rw [hM, det_one]
    exact one_ne_zero

theorem dense_det_affMat (hS : OrbitFree S) (hk : #S = m * d + 1) :
    Dense {Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ |
      (affMat (symL G Z) S hk).det ≠ 0} := by
  set w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ := fun c =>
    if hc : c ∈ S then
      (if h : ((S.equivFin ⟨c, hc⟩ : Fin #S) : ℕ) < m * d then Pi.single ⟨_, h⟩ 1 else 0)
    else 0 with hw
  refine PLApprox.dense_det_ne_zero (fun Z => affMat (symL G Z) S hk) (fun y₀ y₁ τ i j => ?_)
    (y₁ := fun c => if c ∈ S then w c else 0) ?_
  · simp only [affMat, of_apply]
    split_ifs
    · simp only [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
    · ring
  · set M := affMat (symL G fun c => if c ∈ S then w c else 0) S hk with hMdef
    have hentry : ∀ i j : Fin (m * d + 1), M i j =
        if (i : ℕ) < m * d then (if (j : ℕ) = i then 1 else 0) else 1 := by
      intro i j
      rw [hMdef]
      simp only [affMat, of_apply]
      by_cases hi : (i : ℕ) < m * d
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        rw [symL_ite G hS w (S.equivFin.symm (Fin.cast hk.symm j)).2]
        simp only [hw, Finset.coe_mem, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply,
          Fin.val_cast]
        by_cases hji : (j : ℕ) = i
        · simp only [hji, hi, ↓reduceDIte, ↓reduceIte, Pi.single_eq_same]
        · by_cases hj : (j : ℕ) < m * d
          · simp only [hj, hji, ↓reduceDIte, ↓reduceIte, Pi.single_apply, Fin.mk.injEq]
            simp [Ne.symm hji]
          · simp [hj, hji]
      · simp [hi]
    have hlow : M.IsLowerTriangular := by
      intro i j hij
      simp only [OrderDual.toDual_lt_toDual] at hij
      rw [hentry]
      have : (i : ℕ) < j := hij
      split_ifs with h1 h2
      · omega
      · rfl
      · omega
    rw [det_of_isLowerTriangular M hlow]
    refine prod_ne_zero_iff.2 fun i _ => ?_
    rw [hentry]
    simp

end Dense

/-- Generic equivariant values. For a finite family of orbit-free sets with at most `md + 1`
points each, there are symmetrized values `symL G Z`, as close as wanted to `symL G Z₀` on a finite
set `P`, that are independent on every set of the family. This is the perturbation used for
Lemma 4.3 of arXiv:1806.02484. -/
theorem exists_generic (𝒮 : Finset (Finset (Fin ((m + 1) * N + 1) → ℤ)))
    (h𝒮 : ∀ S ∈ 𝒮, OrbitFree S) (Z₀ : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (P : Finset (Fin ((m + 1) * N + 1) → ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ,
      (∀ c ∈ P, ‖symL G Z c - symL G Z₀ c‖ < ε) ∧ ∀ S ∈ 𝒮, GenOK (symL G Z) S := by
  classical
  set O : Finset (Fin ((m + 1) * N + 1) → ℤ) →
      Set ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) := fun S =>
    {Z | (∀ hk : #S ≤ m * d, (linMat (symL G Z) S hk).det ≠ 0) ∧
      ∀ hk : #S = m * d + 1, (affMat (symL G Z) S hk).det ≠ 0} with hO
  have hOeq : ∀ S, O S = (if hk : #S ≤ m * d then {Z | (linMat (symL G Z) S hk).det ≠ 0}
      else if hk' : #S = m * d + 1 then {Z | (affMat (symL G Z) S hk').det ≠ 0} else Set.univ) := by
    intro S
    ext Z
    simp only [hO, Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · exact ⟨fun h => h.1 h1, fun h => ⟨fun _ => h, fun hk => absurd hk (by omega)⟩⟩
    · exact ⟨fun h => h.2 h2, fun h => ⟨fun hk => absurd hk h1, fun _ => h⟩⟩
    · exact ⟨fun _ => trivial, fun _ => ⟨fun hk => absurd hk h1, fun hk => absurd hk h2⟩⟩
  have hopen : ∀ S ∈ 𝒮, IsOpen (O S) := by
    intro S _
    rw [hOeq]
    split_ifs with h1 h2
    · exact isOpen_ne.preimage (continuous_det_linMat G S h1)
    · exact isOpen_ne.preimage (continuous_det_affMat G S h2)
    · exact isOpen_univ
  have hdense : ∀ S ∈ 𝒮, Dense (O S) := by
    intro S hS
    rw [hOeq]
    split_ifs with h1 h2
    · exact dense_det_linMat G (h𝒮 S hS) h1
    · exact dense_det_affMat G (h𝒮 S hS) h2
    · exact dense_univ
  have hD := PLApprox.dense_biInter_finset 𝒮 hopen hdense
  set B : Set ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) :=
    {Z | ∀ c ∈ P, ‖symL G Z c - symL G Z₀ c‖ < ε} with hB
  have hBopen : IsOpen B := by
    have : B = ⋂ c ∈ P, {Z | ‖symL G Z c - symL G Z₀ c‖ < ε} := by
      ext Z
      simp [hB]
    rw [this]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_lt ((continuous_symL_apply G c).sub continuous_const).norm continuous_const
  obtain ⟨Z, hZB, hZD⟩ := hD.inter_open_nonempty B hBopen ⟨Z₀, fun c _ => by simpa using hε⟩
  refine ⟨Z, hZB, fun S hS => ?_⟩
  have hZ : Z ∈ O S := Set.mem_iInter₂.1 hZD S hS
  exact genOK_of_det hZ.1 hZ.2

end TopComb.Obstruction.SubgroupData
