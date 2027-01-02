import SphericalRips.RipsThresholdCycle
import SphericalRips.RipsThresholdAlg
import SphericalRips.RipsThresholdSpectral
import SphericalRips.RipsScales
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Pentagon threshold: Proposition `prop:pentstress`, inequality form

Manuscript `SphericalRips.tex`, Section `sec:pentagon`.  For a positively stressed
configuration `X` of `d + 3` points of `S^{d-1}` with pair bound `-α`, `α < 1/(d-1)`, whose
balancing polytope has at least five distinct vertices:

* the stress matrix `M` (off-diagonal `wᵢⱼ`, diagonal `α hᵢ`) factors as `M = L K Lᵀ` with a
  symmetric `3 × 3` matrix `K` (`stress_factor`), because its columns are dependences of `X`;
* `K`, hence `M`, is positive semidefinite (`stress_nonneg`), by the sign computation on the
  non-tight odd cycle (`nonneg_of_oddCycle`; manuscript: `det K > 0` and exclusion of
  signature `(1,2)`);
* writing `M` as a Gram matrix, `1ᵀM1 = (1 + 1/α) tr M` and the spectral bounds of
  `RipsThresholdSpectral` give that the cycle has length five and
  `1 + 1/α ≤ q - 5 + √5`, that is `1 ≤ (d - 3 + √5) α` (`PosStressSupport.pentstress`).

Departure from the manuscript: the value `α = α*` in the manuscript is obtained at the end of
the equality analysis (`1ᵀB⁺1 = √5 + d - 2`).  For the inequality `α ≥ α*` the five-cycle
bound already suffices, so the kernel-block structure off the cycle and the Moore–Penrose
computation are not needed here; they only enter the equality case (uniqueness of `X*_d`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

open Finset Real Matrix
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x : ι → Eu d} {α : ℝ} {w : ι → ι → ℝ}

/-- The stress matrix `M` of Proposition `prop:pentstress`. -/
def stressMat (α : ℝ) (w : ι → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => w i j + if i = j then α * ∑ k, w i k else 0

theorem PosStressSupport.stressMat_symm (hS : PosStressSupport x α w) (i j : ι) :
    stressMat α w i j = stressMat α w j i := by
  unfold stressMat
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', hS.stress.1 i j]

theorem PosStressSupport.stressMat_col (hS : PosStressSupport x α w) (i j : ι) :
    stressMat α w i j = col α w j i := by
  rw [hS.stressMat_symm]; unfold stressMat col
  by_cases h : j = i
  · subst h; simp
  · have h' : i ≠ j := Ne.symm h
    simp [h, h']

theorem PosStressSupport.stressMat_bal (hS : PosStressSupport x α w) (j : ι) :
    ∑ i, stressMat α w i j • x i = 0 := by
  simp only [hS.stressMat_col]; exact hS.col_bal j

/-- The space of linear dependences of `X`. -/
def depSpace (x : ι → Eu d) : Submodule ℝ (ι → ℝ) := LinearMap.ker (Fintype.linearCombination ℝ x)

theorem mem_depSpace {v : ι → ℝ} : v ∈ depSpace x ↔ ∑ i, v i • x i = 0 := by
  simp [depSpace, Fintype.linearCombination_apply]

theorem BandConfig.three_le_finrank_dep (hB : BandConfig x α) :
    3 ≤ Module.finrank ℝ (depSpace x) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination ℝ x)
  have h2 : Module.finrank ℝ (LinearMap.range (Fintype.linearCombination ℝ x)) ≤ d := by
    have := Submodule.finrank_le (LinearMap.range (Fintype.linearCombination ℝ x))
    rwa [finrank_euclideanSpace_fin] at this
  rw [Module.finrank_fintype_fun_eq_card, hB.card] at h1
  change _ ≤ Module.finrank ℝ (LinearMap.ker (Fintype.linearCombination ℝ x))
  omega

/-- Three coordinates that are injective on the dependences give a basis of coordinate
functions. -/
theorem BandConfig.exists_basis3 (hB : BandConfig x α) (I : Fin 3 → ι)
    (hI : ∀ v ∈ depSpace x, (∀ a, v (I a) = 0) → v = 0) :
    ∃ f : Fin 3 → ι → ℝ, (∀ a, f a ∈ depSpace x) ∧
      ∀ v ∈ depSpace x, v = ∑ a, v (I a) • f a := by
  let φ : depSpace x →ₗ[ℝ] (Fin 3 → ℝ) :=
    (LinearMap.pi fun a => LinearMap.proj (I a)).comp (depSpace x).subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (hI v v.2 fun a => by simpa [φ] using congrFun hv a)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have heq : Module.finrank ℝ (depSpace x) = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [Module.finrank_fin_fun]; have := hB.three_le_finrank_dep; omega
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj
  choose g hg using fun a : Fin 3 => hsurj (Pi.single a 1)
  refine ⟨fun a => (g a : ι → ℝ), fun a => (g a).2, fun v hv => ?_⟩
  have hmem : v - ∑ a, v (I a) • (g a : ι → ℝ) ∈ depSpace x :=
    sub_mem hv (sum_mem fun a _ => Submodule.smul_mem _ _ (g a).2)
  have hval : ∀ a b, (g a : ι → ℝ) (I b) = if b = a then 1 else 0 := by
    intro a b
    have := congrFun (hg a) b
    simp only [φ, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      Submodule.subtype_apply] at this
    rw [this, Pi.single_apply]
  have := hI _ hmem fun b => by
    simp [Finset.sum_apply, hval, Finset.sum_ite_eq]
  exact (sub_eq_zero.mp this)

/-- **The factorization `M = L K Lᵀ`** with `K` the principal `3 × 3` block of `M` at three
coordinates that are injective on the dependences. -/
theorem PosStressSupport.stress_factor (hS : PosStressSupport x α w) (I : Fin 3 → ι)
    (hI : ∀ v ∈ depSpace x, (∀ a, v (I a) = 0) → v = 0) :
    ∃ L : ι → V3, ∀ i j, stressMat α w i j =
      L i ⬝ᵥ ((Matrix.of fun a b => stressMat α w (I a) (I b)) *ᵥ L j) := by
  obtain ⟨f, hf, hrep⟩ := hS.exists_basis3 I hI
  refine ⟨fun i => (fun a => f a i : V3), fun i j => ?_⟩
  have hcol : ∀ j, (fun i => stressMat α w i j) ∈ depSpace x := fun j => by
    rw [mem_depSpace]; exact hS.stressMat_bal j
  have e1 := congrFun (hrep _ (hcol j)) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e1
  rw [e1]
  simp only [dotProduct, mulVec, of_apply]
  refine sum_congr rfl fun a _ => ?_
  have e2 := congrFun (hrep _ (hcol (I a))) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e2
  rw [hS.stressMat_symm (I a) j, e2, sum_mul, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [hS.stressMat_symm (I b) (I a)]; ring

/-- A Gram representation of a positive semidefinite real symmetric matrix. -/
theorem exists_gram_of_nonneg (M : Matrix ι ι ℝ) (hsym : ∀ i j, M i j = M j i)
    (hpsd : ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (M *ᵥ y)) :
    ∃ (n : ℕ) (h : ι → EuclideanSpace ℝ (Fin n)), ∀ i j, ⟪h i, h j⟫ = M i j := by
  have hP : M.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun y => by simpa using hpsd y⟩
    ext i j; simp [conjTranspose_apply, hsym i j]
  obtain ⟨n, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hP
  refine ⟨n, fun i => WithLp.toLp 2 (fun r => v r i), fun i j => ?_⟩
  rw [hv]
  simp only [PiLp.inner_apply, Matrix.sum_apply, vecMulVec_apply, star_trivial]
  refine sum_congr rfl fun r _ => ?_
  simp [mul_comm]

/-- **Proposition `prop:pentstress`, inequality form.**  A positively stressed configuration of
`d + 3` points in the band whose balancing polytope has five distinct vertices satisfies
`1 ≤ (d - 3 + √5) α`; the variations and the zero coordinates of all vertices are carried by a
non-tight five-cycle. -/
theorem PosStressSupport.pentstress (hS : PosStressSupport x α w) (hV : FiveVertices x) :
    1 ≤ ((d : ℝ) - 3 + √5) * α ∧
      ∃ u : ℕ → ι, (∀ a b, u a = u b ↔ a % 5 = b % 5) ∧ (∀ t, NT x α (u t) (u (t + 1))) ∧
        (∀ v ∈ V0 x, ∀ i, (∀ t, u t ≠ i) → v i = 0) ∧
        (∀ p, IsVertex x p → ∀ a, p a = 0 → ∃ t, u t = a) := by
  obtain ⟨m, u, hodd, hm5, hiff, hNT, hinjU, hS0, hzero⟩ := hS.exists_cycle hV
  have : NeZero m := ⟨by omega⟩
  set c : ZMod m → ι := fun t => u t.val with hcdef
  have hc_add : ∀ (t : ZMod m) (k : ℕ), c (t + k) = u (t.val + k) := by
    intro t k
    simp only [hcdef]; rw [hiff]
    have : (t + (k : ZMod m)) = ((t.val + k : ℕ) : ZMod m) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast, Nat.mod_mod]
  have hc_inj : Function.Injective c := by
    intro s t hst
    simp only [hcdef, hiff, Nat.mod_eq_of_lt (ZMod.val_lt s),
      Nat.mod_eq_of_lt (ZMod.val_lt t)] at hst
    exact ZMod.val_injective m hst
  have hNTc : ∀ t, NT x α (c t) (c (t + 1)) := by
    intro t; have := hc_add t 1; rw [Nat.cast_one] at this; rw [this]; exact hNT t.val
  have h2 : (2 : ZMod m) ≠ 0 := by
    have := zmod_natCast_ne_zero (m := m) hm5 (k := 2) (by omega) (by omega)
    exact_mod_cast this
  have hZS : ∀ t i, ZS w (c t) i → i = c (t + 1) ∨ i = c (t - 1) := by
    intro t i hi
    have h1 := hS.ZS_of_NT (hNTc t)
    have h2' : ZS w (c t) (c (t - 1)) := by
      have := (hNTc (t - 1)).symm; rw [sub_add_cancel] at this; exact hS.ZS_of_NT this
    have hne : c (t + 1) ≠ c (t - 1) := fun e => h2 (by
      have := hc_inj e; linear_combination this)
    exact hS.ZS_mem_pair h1 h2' hne hi
  have hMoff : ∀ i j, i ≠ j → stressMat α w i j = w i j := fun i j hij => by
    simp [stressMat, hij]
  have hMdiag : ∀ i, stressMat α w i i = α * ∑ k, w i k := fun i => by
    simp [stressMat, hS.w_self]
  -- three coordinates injective on the dependences
  set I : Fin 3 → ι := ![c (-1), c 0, c 1] with hIdef
  have hI : ∀ v ∈ depSpace x, (∀ a, v (I a) = 0) → v = 0 := by
    intro v hv hvI
    set b : ι → ℝ := fun j => col α w (c 0) j / ∑ k, col α w (c 0) k with hb
    have hsp := hS.col_sum_pos (c 0)
    have hbal : Balanced x b := by
      refine ⟨fun j => div_nonneg (hS.col_nonneg _ _) hsp.le, ?_, ?_⟩
      · rw [← sum_div, div_self hsp.ne']
      · simp only [hb, div_eq_inv_mul, ← smul_smul, ← smul_sum, hS.col_bal, smul_zero]
    have hcol0 : ∀ j, NT x α (c 0) j → b j = 0 := by
      intro j hj
      have hj' : j ≠ c 0 := hj.1.symm
      simp [hb, col, hS.w_eq_zero_of_NT hj, hj']
    have hm1 : c (-1) ≠ c 1 := fun e => h2 (by have := hc_inj e; linear_combination -this)
    have hNTm : NT x α (c 0) (c (-1)) := by
      have := (hNTc (-1)).symm; rwa [neg_add_cancel] at this
    have hNT1 : NT x α (c 0) (c 1) := by have := hNTc 0; rwa [zero_add] at this
    set sv := ∑ i, v i
    have hv' : v - sv • b ∈ V0 x := by
      rw [mem_V0]; rw [mem_depSpace] at hv
      constructor
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, sum_sub_distrib, hv,
          mul_smul, ← smul_sum, hbal.2.2, smul_zero, sub_zero]
      · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
          hbal.2.1, mul_one, sub_self, sv]
    have h0 := hS.eq_zero_of_vertex hbal hm1 (hcol0 _ hNTm) (hcol0 _ hNT1) hv'
      (by simp [show v (c (-1)) = 0 from hvI 0, hcol0 _ hNTm])
      (by simp [show v (c 1) = 0 from hvI 2, hcol0 _ hNT1])
    have hveq : v = sv • b := sub_eq_zero.mp h0
    have hb0 : 0 < b (c 0) := by
      simp only [hb, col, hS.w_self, zero_add, ite_true]
      exact div_pos (mul_pos hS.pos (hS.deg _)) hsp
    have hsv : sv = 0 := by
      have := congrFun hveq (c 0)
      rw [show v (c 0) = 0 from hvI 1] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hb0.ne'
    rw [hveq, hsv, zero_smul]
  obtain ⟨L, hL⟩ := hS.stress_factor I hI
  set K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => stressMat α w (I a) (I b) with hK
  have hKs : Kᵀ = K := by ext a b; simp [hK, hS.stressMat_symm]
  have hKnn := nonneg_of_oddCycle hodd hm5 hKs (fun t => L (c t))
    (fun t => by
      rw [← hL, hMoff _ _ (hNTc t).1.symm]; exact hS.w_eq_zero_of_NT (hNTc t).symm)
    (fun s t hs ht => by
      rw [← hL]
      by_cases hst : s = t
      · subst hst; rw [hMdiag]; exact mul_pos hS.pos (hS.deg _)
      · have hne : c s ≠ c t := fun e => hst (hc_inj e)
        rw [hMoff _ _ hne, hS.stress.1]
        have hnz : w (c t) (c s) ≠ 0 := by
          intro h0
          rcases hZS t (c s) ⟨hne.symm, h0⟩ with e | e
          · exact hs (hc_inj e)
          · exact ht (by rw [hc_inj e]; ring)
        exact lt_of_le_of_ne (hS.stress.2.1 _ _) (Ne.symm hnz))
  -- `M = L K Lᵀ` is positive semidefinite
  set Lm : Matrix ι (Fin 3) ℝ := Matrix.of fun i a => L i a with hLm
  have hMf : stressMat α w = Lm * K * Lmᵀ := by
    ext i j; rw [mul_mul_apply, transpose_transpose, hL]; rfl
  have hpsd : ∀ y : ι → ℝ, 0 ≤ y ⬝ᵥ (stressMat α w *ᵥ y) := by
    intro y
    rw [hMf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    exact hKnn _
  obtain ⟨n, h, hh⟩ := exists_gram_of_nonneg (stressMat α w) hS.stressMat_symm hpsd
  -- the two traces
  set D := ∑ i, ∑ k, w i k with hD
  have hDpos : 0 < D := by
    have ⟨i⟩ : Nonempty ι := by rw [← Fintype.card_pos_iff, hS.card]; omega
    exact sum_pos (fun i _ => hS.deg i) ⟨i, mem_univ _⟩
  have hsum1 : ‖∑ i, h i‖ ^ 2 = (1 + α) * D := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum, hh, hS.stressMat_col]
    rw [sum_comm]
    simp only [col_sum, ← mul_sum]
    rfl
  have hsum2 : ∑ i, ‖h i‖ ^ 2 = α * D := by
    simp only [← real_inner_self_eq_norm_sq, hh, hMdiag, ← mul_sum]
    rfl
  have hq : (Fintype.card ι : ℝ) = d + 3 := by rw [hS.card]; push_cast; ring
  have horth : ∀ t, ⟪h (u t), h (u (t + 1))⟫ = 0 := fun t => by
    rw [hh, hMoff _ _ (hNT t).1]; exact hS.w_eq_zero_of_NT (hNT t)
  have hband := hS.band
  rcases (by omega : m = 5 ∨ 6 ≤ m) with hm | hm
  · -- the five-cycle
    subst hm
    have hb := norm_sum_sq_le_of_C5 h (fun k : Fin 5 => u k)
      (fun a b e => Fin.ext (by
        have := (hiff _ _).mp e
        rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this))
      (fun k => by
        have e : u ((k + 1 : Fin 5) : ℕ) = u ((k : ℕ) + 1) := by
          rw [hiff, Fin.val_add, Fin.val_one, Nat.mod_mod]
        show ⟪h (u k), h (u ((k + 1 : Fin 5) : ℕ))⟫ = 0
        rw [e]; exact horth k)
    rw [hsum1, hsum2, hq] at hb
    refine ⟨?_, u, hiff, hNT, hS0, hzero⟩
    have : (1 + α) ≤ ((d : ℝ) + 3 - 5 + √5) * α :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact hb) hDpos
    linarith
  · -- three disjoint non-tight pairs
    exfalso
    have hb := norm_sum_sq_le_of_matching h (fun k : Fin 6 => u k)
      (fun a b e => Fin.ext (by
        have := (hiff _ _).mp e
        rwa [Nat.mod_eq_of_lt (by omega : (a : ℕ) < m),
          Nat.mod_eq_of_lt (by omega : (b : ℕ) < m)] at this))
      (horth 0) (horth 2) (horth 4)
    rw [hsum1, hsum2, hq] at hb
    have : (1 + α) ≤ ((d : ℝ) + 3 - 3) * α :=
      le_of_mul_le_mul_right (by rw [mul_assoc]; exact hb) hDpos
    nlinarith

end SphericalRips
