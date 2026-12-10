module

public import AdmissiblePrescribable.Obstruction.Degree
public import AdmissiblePrescribable.Obstruction.Lattice
public import AdmissiblePrescribable.PLApprox.Generic

@[expose] public section

/-!
# Generic equivariant values at the lattice points

Values at the lattice points of `[0,1] × Δ_N^{m+1}` are made equivariant by symmetrization:
`symL Z c = ∑_π actE π (Z (π⁻¹ • c))` satisfies `symL Z (π • c) = actE π (symL Z c)`
(`symL_lact`). On a set `S` of lattice points without two points of one orbit (`OrbitFree`), the
values of `symL Z` are free (`symL_ite`). Hence, for a finite family of such sets with at most
`md + 1` elements each, the values `symL Z` on `S` are linearly independent (`#S ≤ md`) and
affinely independent (`#S = md + 1`) for `Z` in a dense open set (`exists_generic`).
-/

noncomputable section

open Finset Matrix

namespace AdmissiblePrescribable

namespace Obstruction

/-! ### The action on lattice points -/

section Action

variable {r N : ℕ}

theorem bperm_one : bperm (N := N) (1 : Equiv.Perm (Fin r)) = 1 := by
  refine Equiv.ext fun a => ?_
  rcases idx_cases a with rfl | ⟨k, i, rfl⟩ <;> simp

theorem bperm_mul (π ρ : Equiv.Perm (Fin r)) : bperm (N := N) (π * ρ) = bperm π * bperm ρ := by
  refine Equiv.ext fun a => ?_
  rcases idx_cases a with rfl | ⟨k, i, rfl⟩ <;> simp [Equiv.Perm.mul_apply]

theorem lact_one (c : Fin (r * N + 1) → ℤ) : lact (1 : Equiv.Perm (Fin r)) c = c := by
  funext a
  simp only [lact, Function.comp_apply]
  rw [show (1 : Equiv.Perm (Fin r)).symm = 1 from rfl, bperm_one]
  rfl

theorem lact_mul (π ρ : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    lact (π * ρ) c = lact π (lact ρ c) := by
  funext a
  simp only [lact, Function.comp_apply]
  rw [show (π * ρ).symm = ρ.symm * π.symm from rfl, bperm_mul, Equiv.Perm.mul_apply]

theorem lpt_lact (m : ℕ) (π : Equiv.Perm (Fin r)) (c : Fin (r * N + 1) → ℤ) :
    lpt m (lact π c) = ((lpt m c).1, tupAct π (lpt m c).2) := by
  refine Prod.ext (ltime_lact m π c) ?_
  funext k
  simp [lpt, tupAct]

end Action

variable {N m d : ℕ}

/-! ### Symmetrization -/

/-- The symmetrization of values at the lattice points. -/
def symL : ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) →ₗ[ℝ]
    ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) where
  toFun Z c := ∑ π : Equiv.Perm (Fin (m + 1)), actE π (Z (lact π⁻¹ c))
  map_add' Z Z' := by
    funext c
    simp [map_add, sum_add_distrib]
  map_smul' a Z := by
    funext c
    simp [map_smul, smul_sum]

theorem symL_apply (Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (c : Fin ((m + 1) * N + 1) → ℤ) :
    symL Z c = ∑ π : Equiv.Perm (Fin (m + 1)), actE π (Z (lact π⁻¹ c)) := rfl

/-- **The symmetrized values are equivariant.** -/
theorem symL_lact (Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (σ : Equiv.Perm (Fin (m + 1))) (c : Fin ((m + 1) * N + 1) → ℤ) :
    symL Z (lact σ c) = actE σ (symL Z c) := by
  rw [symL_apply, symL_apply, map_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft σ) _).symm.trans (sum_congr rfl fun ρ _ => ?_)
  simp only [Equiv.coe_mulLeft]
  rw [actE_mul, LinearMap.comp_apply, _root_.mul_inv_rev, lact_mul, ← lact_mul σ⁻¹ σ, inv_mul_cancel,
    lact_one]

theorem continuous_symL_apply (c : Fin ((m + 1) * N + 1) → ℤ) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ => symL Z c := by
  simp only [symL_apply]
  exact continuous_finsetSum _ fun π _ =>
    (LinearMap.continuous_of_finiteDimensional (actE π)).comp (continuous_apply _)

/-- No two points of `S` lie in one orbit, and the stabilizers are trivial. -/
def OrbitFree (S : Finset (Fin ((m + 1) * N + 1) → ℤ)) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, ∀ π : Equiv.Perm (Fin (m + 1)), lact π c = c' → π = 1

/-- **On an orbit-free set the symmetrized values are free.** -/
theorem symL_ite {S : Finset (Fin ((m + 1) * N + 1) → ℤ)} (hS : OrbitFree S)
    (w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) {c : Fin ((m + 1) * N + 1) → ℤ}
    (hc : c ∈ S) : symL (fun c => if c ∈ S then w c else 0) c = w c := by
  rw [symL_apply, Finset.sum_eq_single 1]
  · simp [lact_one, hc, actE_one]
  · intro π _ hπ
    have : lact π⁻¹ c ∉ S := fun h => hπ (inv_eq_one.1 (hS c hc _ h π⁻¹ rfl))
    simp [this]
  · simp

/-! ### Independence from determinants -/

/-- The values are independent on `S` in the sense needed for the zeros of the interpolation. -/
def GenOK (Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (S : Finset (Fin ((m + 1) * N + 1) → ℤ)) : Prop :=
  (#S ≤ m * d → LinearIndependent ℝ fun c : S => Y c) ∧
    (#S = m * d + 1 → AffineIndependent ℝ fun c : S => Y c)

/-- The first `#S` coordinates of the values on `S`. -/
def linMat (Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (S : Finset (Fin ((m + 1) * N + 1) → ℤ)) (hk : #S ≤ m * d) : Matrix (Fin #S) (Fin #S) ℝ :=
  Matrix.of fun i j => Y (S.equivFin.symm j) (Fin.castLE hk i)

theorem linearIndependent_of_det_linMat {Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ}
    {S : Finset (Fin ((m + 1) * N + 1) → ℤ)} (hk : #S ≤ m * d) (h : (linMat Y S hk).det ≠ 0) :
    LinearIndependent ℝ fun c : S => Y c := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  have hv : linMat Y S hk *ᵥ (g ∘ S.equivFin.symm) = 0 := by
    funext i
    have h1 := congrFun hg (Fin.castLE hk i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← S.equivFin.symm.sum_comp] at h1
    simp only [mulVec, dotProduct, linMat, of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← h1]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have := congrFun (eq_zero_of_mulVec_eq_zero h hv) (S.equivFin c)
  simpa using this

/-- The values on `S`, `#S = md + 1`, with a row of ones. -/
def affMat (Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (S : Finset (Fin ((m + 1) * N + 1) → ℤ)) (hk : #S = m * d + 1) :
    Matrix (Fin (m * d + 1)) (Fin (m * d + 1)) ℝ :=
  Matrix.of fun i j =>
    if h : (i : ℕ) < m * d then Y (S.equivFin.symm (Fin.cast hk.symm j)) ⟨i, h⟩ else 1

theorem affineIndependent_of_det_affMat {Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ}
    {S : Finset (Fin ((m + 1) * N + 1) → ℤ)} (hk : #S = m * d + 1) (h : (affMat Y S hk).det ≠ 0) :
    AffineIndependent ℝ fun c : S => Y c := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs c
  rw [weightedVSub_eq_linear_combination _ hw] at hs
  set e : Fin (m * d + 1) ≃ S := (finCongr hk.symm).trans S.equivFin.symm with he
  have hv : affMat Y S hk *ᵥ (w ∘ e) = 0 := by
    funext i
    simp only [mulVec, dotProduct, affMat, of_apply, Function.comp_apply, Pi.zero_apply]
    split_ifs with hi
    · have h1 := congrFun hs ⟨i, hi⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [← e.sum_comp] at h1
      rw [← h1]
      exact sum_congr rfl fun j _ => mul_comm _ _
    · simp only [one_mul]
      rw [e.sum_comp w]
      exact hw
  have := congrFun (eq_zero_of_mulVec_eq_zero h hv) (e.symm c)
  simpa using this

theorem genOK_of_det {Y : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ}
    {S : Finset (Fin ((m + 1) * N + 1) → ℤ)}
    (h1 : ∀ hk : #S ≤ m * d, (linMat Y S hk).det ≠ 0)
    (h2 : ∀ hk : #S = m * d + 1, (affMat Y S hk).det ≠ 0) : GenOK Y S :=
  ⟨fun hk => linearIndependent_of_det_linMat hk (h1 hk),
    fun hk => affineIndependent_of_det_affMat hk (h2 hk)⟩

/-! ### Density -/

section Dense

variable (S : Finset (Fin ((m + 1) * N + 1) → ℤ))

theorem continuous_det_linMat (hk : #S ≤ m * d) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ =>
      (linMat (symL Z) S hk).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [linMat, of_apply]
  exact (continuous_apply _).comp (continuous_symL_apply _)

theorem continuous_det_affMat (hk : #S = m * d + 1) :
    Continuous fun Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ =>
      (affMat (symL Z) S hk).det := by
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [affMat, of_apply]
  split_ifs
  · exact (continuous_apply _).comp (continuous_symL_apply _)
  · exact continuous_const

variable {S}

theorem dense_det_linMat (hS : OrbitFree S) (hk : #S ≤ m * d) :
    Dense {Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ | (linMat (symL Z) S hk).det ≠ 0} := by
  set w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ := fun c =>
    if hc : c ∈ S then Pi.single (Fin.castLE hk (S.equivFin ⟨c, hc⟩)) 1 else 0 with hw
  refine PLApprox.dense_det_ne_zero (fun Z => linMat (symL Z) S hk) (fun y₀ y₁ τ i j => ?_)
    (y₁ := fun c => if c ∈ S then w c else 0) ?_
  · simp only [linMat, of_apply, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
  · have hM : linMat (symL fun c => if c ∈ S then w c else 0) S hk = 1 := by
      ext i j
      simp only [linMat, of_apply]
      rw [symL_ite hS w (S.equivFin.symm j).2]
      simp [hw, Matrix.one_apply, Pi.single_apply]
    rw [hM, det_one]
    exact one_ne_zero

theorem dense_det_affMat (hS : OrbitFree S) (hk : #S = m * d + 1) :
    Dense {Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ | (affMat (symL Z) S hk).det ≠ 0} := by
  set w : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ := fun c =>
    if hc : c ∈ S then
      (if h : ((S.equivFin ⟨c, hc⟩ : Fin #S) : ℕ) < m * d then Pi.single ⟨_, h⟩ 1 else 0)
    else 0 with hw
  refine PLApprox.dense_det_ne_zero (fun Z => affMat (symL Z) S hk) (fun y₀ y₁ τ i j => ?_)
    (y₁ := fun c => if c ∈ S then w c else 0) ?_
  · simp only [affMat, of_apply]
    split_ifs
    · simp only [map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
    · ring
  · set M := affMat (symL fun c => if c ∈ S then w c else 0) S hk with hMdef
    have hentry : ∀ i j : Fin (m * d + 1), M i j =
        if (i : ℕ) < m * d then (if (j : ℕ) = i then 1 else 0) else 1 := by
      intro i j
      rw [hMdef]
      simp only [affMat, of_apply]
      by_cases hi : (i : ℕ) < m * d
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        rw [symL_ite hS w (S.equivFin.symm (Fin.cast hk.symm j)).2]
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

/-- **Generic equivariant values.** For a finite family of orbit-free sets with at most `md + 1`
points each, there are symmetrized values `symL Z`, as close as wanted to `symL Z₀` on a finite
set `P`, that are independent on every set of the family. -/
theorem exists_generic (𝒮 : Finset (Finset (Fin ((m + 1) * N + 1) → ℤ)))
    (h𝒮 : ∀ S ∈ 𝒮, OrbitFree S) (Z₀ : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ)
    (P : Finset (Fin ((m + 1) * N + 1) → ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Z : (Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ,
      (∀ c ∈ P, ‖symL Z c - symL Z₀ c‖ < ε) ∧ ∀ S ∈ 𝒮, GenOK (symL Z) S := by
  classical
  set O : Finset (Fin ((m + 1) * N + 1) → ℤ) →
      Set ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) := fun S =>
    {Z | (∀ hk : #S ≤ m * d, (linMat (symL Z) S hk).det ≠ 0) ∧
      ∀ hk : #S = m * d + 1, (affMat (symL Z) S hk).det ≠ 0} with hO
  have hOeq : ∀ S, O S = (if hk : #S ≤ m * d then {Z | (linMat (symL Z) S hk).det ≠ 0}
      else if hk' : #S = m * d + 1 then {Z | (affMat (symL Z) S hk').det ≠ 0} else Set.univ) := by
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
    · exact isOpen_ne.preimage (continuous_det_linMat S h1)
    · exact isOpen_ne.preimage (continuous_det_affMat S h2)
    · exact isOpen_univ
  have hdense : ∀ S ∈ 𝒮, Dense (O S) := by
    intro S hS
    rw [hOeq]
    split_ifs with h1 h2
    · exact dense_det_linMat (h𝒮 S hS) h1
    · exact dense_det_affMat (h𝒮 S hS) h2
    · exact dense_univ
  have hD := PLApprox.dense_biInter_finset 𝒮 hopen hdense
  set B : Set ((Fin ((m + 1) * N + 1) → ℤ) → Fin (m * d) → ℝ) :=
    {Z | ∀ c ∈ P, ‖symL Z c - symL Z₀ c‖ < ε} with hB
  have hBopen : IsOpen B := by
    have : B = ⋂ c ∈ P, {Z | ‖symL Z c - symL Z₀ c‖ < ε} := by
      ext Z
      simp [hB]
    rw [this]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_lt ((continuous_symL_apply c).sub continuous_const).norm continuous_const
  obtain ⟨Z, hZB, hZD⟩ := hD.inter_open_nonempty B hBopen ⟨Z₀, fun c _ => by simpa using hε⟩
  refine ⟨Z, hZB, fun S hS => ?_⟩
  have hZ : Z ∈ O S := Set.mem_iInter₂.1 hZD S hS
  exact genOK_of_det hZ.1 hZ.2

end Obstruction

end AdmissiblePrescribable

end
