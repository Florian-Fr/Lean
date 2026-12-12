module

public import TopComb.PhaseRetrieval.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.Lattice.Nat

/-!
# Minimal numbers and maximal dimensions for positive phase retrieval

The minimum `pPlus r = p₊(r)` and the maximum `rho m = ρ(m)` of arXiv:2609.26723, Sections 2
and 3. Both are attained.

From the formalization of arXiv:2609.26723 (`papers/2609.26723`).
-/

@[expose] public section

namespace TopComb.PhaseRetrieval

open Matrix

/-- There are no coordinates to distinguish in dimension zero. -/
theorem prpsd_zero_dimension (m : ℕ) : PRPSD m 0 := by
  refine ⟨fun _ => 0, fun _ => Matrix.PosSemidef.zero, ?_⟩
  intro x y _
  exact Or.inl (Subsingleton.elim y x)

/-- Extra zero measurements preserve positive semidefinite phase retrieval. -/
theorem PRPSD.mono_measurements {m m' r : ℕ} (h : PRPSD m r) (hm : m ≤ m') :
    PRPSD m' r := by
  classical
  obtain ⟨A, hA, hPR⟩ := h
  let B : Fin m' → Matrix (Fin r) (Fin r) ℝ := fun i =>
    if hi : i.val < m then A ⟨i.val, hi⟩ else 0
  refine ⟨B, ?_, ?_⟩
  · intro i
    dsimp [B]
    split_ifs with hi
    · exact hA _
    · exact Matrix.PosSemidef.zero
  · intro x y hxy
    apply hPR x y
    intro i
    simpa [B] using hxy (Fin.castLE hm i)

theorem PRPSD.succ {m r : ℕ} (h : PRPSD m r) : PRPSD (m + 1) r :=
  h.mono_measurements (Nat.le_succ m)

/-- Restriction to a coordinate subspace preserves phase retrieval. -/
theorem PRPSD.mono_dimension {m r s : ℕ} (h : PRPSD m r) (hs : s ≤ r) :
    PRPSD m s := by
  classical
  obtain ⟨A, hA, hPR⟩ := h
  let B : Matrix (Fin r) (Fin s) ℝ := fun i j => if i.val = j.val then 1 else 0
  have hBapply (x : Fin s → ℝ) (j : Fin s) :
      (B *ᵥ x) (Fin.castLE hs j) = x j := by
    simp [B, Matrix.mulVec, dotProduct, ← Fin.ext_iff]
  have hB : Function.Injective B.mulVec := by
    intro x y hxy
    ext j
    have hj := congrFun hxy (Fin.castLE hs j)
    simpa only [hBapply] using hj
  refine ⟨fun i => Bᵀ * A i * B, ?_, hPR.compress B hB⟩
  intro i
  simpa using (hA i).conjTranspose_mul_mul_same B

/-- Nonsingularity forces at least as many measurements as coordinates. -/
theorem PRPSD.dimension_le {m r : ℕ} (h : PRPSD m r) : r ≤ m := by
  obtain ⟨A, hA, hPR⟩ := h
  cases r with
  | zero => exact Nat.zero_le m
  | succ r =>
    let u : Fin (r + 1) → ℝ := fun _ => 1
    have hu : u ≠ 0 := by
      intro hz
      have hz0 := congrFun hz 0
      norm_num [u] at hz0
    have hN := hPR.nonsingular (fun i =>
      Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)
    let M : Matrix (Fin m) (Fin (r + 1)) ℝ := fun i => A i *ᵥ u
    have hinj : Function.Injective M.mulVecLin := hN.mulVec_injective
      (fun i => Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian) hu
    simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- A single positive measurement suffices on the real line. -/
theorem prpsd_one_one : PRPSD 1 1 := by
  refine ⟨fun _ => 1, fun _ => Matrix.PosSemidef.one, ?_⟩
  apply Nonsingular.doesPR _ (fun _ => Matrix.isSymm_one)
  intro u v huv
  have h0 : u 0 * v 0 = 0 := by simpa [dotProduct] using huv 0
  rcases mul_eq_zero.mp h0 with hu | hv
  · left
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    simpa only [hj, Pi.zero_apply] using hu
  · right
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    simpa only [hj, Pi.zero_apply] using hv

theorem prpsd_one_dimension {m : ℕ} (hm : 1 ≤ m) : PRPSD m 1 :=
  prpsd_one_one.mono_measurements hm

section Existence

variable {κ : Type*} [Fintype κ]

omit [Fintype κ] in
/-- The rank-one matrix `w wᵀ` of the square of a linear measurement is positive semidefinite. -/
theorem vecMulVec_self_posSemidef (w : κ → ℝ) : (vecMulVec w w).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star w

/-- The bilinear form of `w wᵀ` is the product of the two linear measurements. -/
theorem dotProduct_vecMulVec_self_mulVec (w u v : κ → ℝ) :
    u ⬝ᵥ (vecMulVec w w *ᵥ v) = (u ⬝ᵥ w) * (w ⬝ᵥ v) := by
  simp only [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul]

/-- Coordinate squares and squares of coordinate sums form a finite positive
phase retrieval family. -/
theorem exists_rankOne_family :
    ∃ A : (κ ⊕ κ × κ) → Matrix κ κ ℝ,
      (∀ i, (A i).PosSemidef) ∧ DoesPR A := by
  classical
  let e (j : κ) : κ → ℝ := Pi.single j 1
  let A : (κ ⊕ κ × κ) → Matrix κ κ ℝ :=
    Sum.elim (fun j => vecMulVec (e j) (e j))
      (fun p => vecMulVec (e p.1 + e p.2) (e p.1 + e p.2))
  have hA : ∀ i, (A i).PosSemidef := by
    rintro (j | p)
    · exact vecMulVec_self_posSemidef _
    · exact vecMulVec_self_posSemidef _
  refine ⟨A, hA, Nonsingular.doesPR ?_ (fun i =>
    Matrix.isHermitian_iff_isSymm.mp (hA i).isHermitian)⟩
  intro u v huv
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  have hd (j : κ) : u j * v j = 0 := by
    have h := huv (Sum.inl j)
    rw [show A (Sum.inl j) = vecMulVec (e j) (e j) from rfl,
      dotProduct_vecMulVec_self_mulVec] at h
    simpa [e] using h
  have hvk : v k = 0 := (mul_eq_zero.mp (hd k)).resolve_left hk
  ext j
  have hp : (u k + u j) * (v k + v j) = 0 := by
    have h := huv (Sum.inr (k, j))
    rw [show A (Sum.inr (k, j)) = vecMulVec (e k + e j) (e k + e j) from rfl,
      dotProduct_vecMulVec_self_mulVec] at h
    simpa [e, dotProduct_add, add_dotProduct] using h
  rw [hvk, zero_add, add_mul, hd j, add_zero] at hp
  exact (mul_eq_zero.mp hp).resolve_left hk

end Existence

/-- The set defining the minimal number of measurements is nonempty. -/
theorem exists_prpsd (r : ℕ) : ∃ m, PRPSD m r := by
  classical
  obtain ⟨A, hA, hPR⟩ := exists_rankOne_family (κ := Fin r)
  let e := (Fintype.equivFin (Fin r ⊕ Fin r × Fin r)).symm
  refine ⟨Fintype.card (Fin r ⊕ Fin r × Fin r), A ∘ e, fun i => hA (e i), ?_⟩
  exact hPR.comp_surjective e.surjective

/-- The least number of positive semidefinite phase retrieval measurements. -/
noncomputable def pPlus (r : ℕ) : ℕ := sInf {m | PRPSD m r}

/-- The largest positive dimension admitting `m` positive semidefinite phase
retrieval measurements, with value zero if no such dimension exists. -/
noncomputable def rho (m : ℕ) : ℕ := sSup {r | 1 ≤ r ∧ PRPSD m r}

theorem prpsd_pPlus (r : ℕ) : PRPSD (pPlus r) r :=
  csInf_mem (s := {m | PRPSD m r}) (exists_prpsd r)

theorem pPlus_le {m r : ℕ} (h : PRPSD m r) : pPlus r ≤ m := csInf_le' h

theorem pPlus_isLeast (r : ℕ) : IsLeast {m | PRPSD m r} (pPlus r) :=
  ⟨prpsd_pPlus r, fun _ h => pPlus_le h⟩

/-- The same minimum is attained among positive definite measurements. -/
theorem pPlus_posDef_isLeast (r : ℕ) :
    IsLeast {m | ∃ A : Fin m → Matrix (Fin r) (Fin r) ℝ,
      (∀ i, (A i).PosDef) ∧ DoesPR A} (pPlus r) :=
  ⟨(prpsd_pPlus r).exists_posDef, fun _ h =>
    pPlus_le (prpsd_iff_exists_posDef.mpr h)⟩

theorem pPlus_le_iff {m r : ℕ} : pPlus r ≤ m ↔ PRPSD m r :=
  ⟨fun h => (prpsd_pPlus r).mono_measurements h, pPlus_le⟩

theorem dimension_le_pPlus (r : ℕ) : r ≤ pPlus r := (prpsd_pPlus r).dimension_le

@[simp] theorem pPlus_zero : pPlus 0 = 0 :=
  Nat.le_zero.mp (pPlus_le (prpsd_zero_dimension 0))

@[simp] theorem pPlus_one : pPlus 1 = 1 :=
  le_antisymm (pPlus_le prpsd_one_one) (dimension_le_pPlus 1)

theorem rho_set_bddAbove (m : ℕ) : BddAbove {r | 1 ≤ r ∧ PRPSD m r} :=
  ⟨m, fun _ hr => hr.2.dimension_le⟩

theorem rho_le (m : ℕ) : rho m ≤ m := csSup_le' (fun _ hr => hr.2.dimension_le)

@[simp] theorem rho_zero : rho 0 = 0 := Nat.le_zero.mp (rho_le 0)

theorem le_rho {m r : ℕ} (hr : 1 ≤ r) (h : PRPSD m r) : r ≤ rho m :=
  le_csSup (rho_set_bddAbove m) ⟨hr, h⟩

theorem rho_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ rho m :=
  le_rho le_rfl (prpsd_one_dimension hm)

theorem prpsd_rho {m : ℕ} (hm : 1 ≤ m) : PRPSD m (rho m) :=
  (Nat.sSup_mem (s := {r | 1 ≤ r ∧ PRPSD m r})
    ⟨1, le_rfl, prpsd_one_dimension hm⟩ (rho_set_bddAbove m)).2

theorem rho_isGreatest {m : ℕ} (hm : 1 ≤ m) :
    IsGreatest {r | 1 ≤ r ∧ PRPSD m r} (rho m) :=
  ⟨⟨rho_pos hm, prpsd_rho hm⟩, fun _ hr => le_rho hr.1 hr.2⟩

theorem not_prpsd_of_rho_lt {m r : ℕ} (h : rho m < r) : ¬ PRPSD m r := by
  intro hPR
  exact (Nat.not_le_of_lt h) (le_rho (by omega) hPR)

theorem prpsd_iff_le_rho {m r : ℕ} (hm : 1 ≤ m) : PRPSD m r ↔ r ≤ rho m := by
  constructor
  · intro h
    by_cases hr : r = 0
    · simp [hr]
    · exact le_rho (by omega) h
  · intro hr
    exact (prpsd_rho hm).mono_dimension hr

end TopComb.PhaseRetrieval
