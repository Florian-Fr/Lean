import SphericalRips.RipsSymPyramid
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The symmetry group of the critical pentagon configuration `X^*_d`

`X^*_d ⊂ S^n` (`d = n + 1 = k + 2`) is the regular pentagon lifted `k = d - 2` times
(`crit k`). We index it by `ZMod 5 ⊕ Fin k` (ring ⊕ apices; `critM`, same point set as
`crit k`) and compute its Gram matrix (`inner_critM`): `1` on the diagonal, `β_k` on the five
non-tight ring pairs `{a, a ± 1}`, and `-α*` on every other pair. As in the proof of
`prop:nopent`, every permutation preserving the Gram matrix is realized by a unique orthogonal
map, and these permutations are exactly the automorphisms of the pentagon times arbitrary
permutations of the apices, so

* `critSymmEquiv : DihedralGroup 5 × Equiv.Perm (Fin k) ≃* symmGroup (critM k)`: the orthogonal
  symmetry group of `X^*_d` is `D₅ × S_{d-2}`, acting on the ring and on the apices;
* `isoDet_critSymmEquiv`: the determinant of the symmetry `(g, π)` is `sign(g) · sign(π)`, where a
  reflection of the ring is the reflection in the two-plane of the centred ring and a transposition
  of two apices is the reflection in the hyperplane orthogonal to their difference;
* `critSymmEquiv_mem_plus_iff`: `G⁺` consists of the `(g, π)` with `sign g = sign π`; hence
  for `d = 3` it is the rotation group `C₅` of the ring (`critSymmPlus_one`), for `d ≥ 4` it
  contains a reflection of the ring composed with a transposition of two apices
  (`critSymm_refl_swap_mem_plus`, the orientation-reversal of `P_*` in `lem:Qhom`/`eq:relH2`),
  and for `d ≥ 5` it contains the three-cycle of three apices fixing the ring
  (`critSymm_threeCycle_mem_plus`, used for `d = 5, 6` in `prop:Yhom`);
* `exists_critSymm_det_neg`: `X^*_d` is preserved by a map of determinant `-1` (hypothesis of
  `lem:attach` in the proof of `thm:second`).
-/

noncomputable section

open Real Finset DihedralGroup
open scoped RealInnerProductSpace

namespace SphericalRips

/-! ## The configuration indexed by ring ⊕ apices -/

/-- Reindexing for one more lift: the new apex is `inr (Fin.last k)`. -/
def critIdxSucc (k : ℕ) : ZMod 5 ⊕ Fin (k + 1) → Option (ZMod 5 ⊕ Fin k)
  | .inl a => some (.inl a)
  | .inr j => Fin.lastCases none (fun j' => some (.inr j')) j

theorem critIdxSucc_surjective (k : ℕ) : Function.Surjective (critIdxSucc k) := by
  intro o
  rcases o with _ | (a | j)
  · exact ⟨.inr (Fin.last k), by simp [critIdxSucc]⟩
  · exact ⟨.inl a, rfl⟩
  · exact ⟨.inr j.castSucc, by simp [critIdxSucc]⟩

/-- `X^*_{k+2}` with labels `ZMod 5 ⊕ Fin k` (ring ⊕ apices). -/
def critM : (k : ℕ) → ZMod 5 ⊕ Fin k → Eu (k + 2)
  | 0 => Sum.elim (polyM 5) (fun j => j.elim0)
  | k + 1 => fun I => lift (critA (k + 1)) (critM k) (critIdxSucc k I)

theorem critM_succ_inl (k : ℕ) (a : ZMod 5) :
    critM (k + 1) (.inl a) = lift (critA (k + 1)) (critM k) (some (.inl a)) := rfl

theorem critM_succ_last (k : ℕ) :
    critM (k + 1) (.inr (Fin.last k)) = lift (critA (k + 1)) (critM k) none := by
  simp [critM, critIdxSucc]

theorem critM_succ_castSucc (k : ℕ) (j : Fin k) :
    critM (k + 1) (.inr j.castSucc) = lift (critA (k + 1)) (critM k) (some (.inr j)) := by
  simp [critM, critIdxSucc]

theorem range_critM : ∀ k, Set.range (critM k) = Set.range (crit k)
  | 0 => by
    show Set.range (critM 0) = Set.range (poly 5)
    rw [← range_polyM]
    ext v; constructor
    · rintro ⟨I, rfl⟩; rcases I with a | j
      · exact ⟨a, rfl⟩
      · exact j.elim0
    · rintro ⟨a, rfl⟩; exact ⟨.inl a, rfl⟩
  | k + 1 => by
    have : Set.range (critM (k + 1)) = Set.range (lift (critA (k + 1)) (critM k)) := by
      ext v; constructor
      · rintro ⟨I, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨o, rfl⟩
        obtain ⟨I, rfl⟩ := critIdxSucc_surjective k o
        exact ⟨I, rfl⟩
    rw [this, range_lift_congr _ (range_critM k)]
    rfl

/-! ## The Gram matrix -/

/-- Ring adjacency in the pentagon (the non-tight pairs). -/
def ringAdj (a b : ZMod 5) : Prop := a - b = 1 ∨ a - b = -1

instance (a b : ZMod 5) : Decidable (ringAdj a b) := by unfold ringAdj; infer_instance

/-- The inner product of two adjacent ring points of `X^*_{k+2}`. -/
def critBeta : ℕ → ℝ
  | 0 => cos (2 * π / 5)
  | k + 1 => (1 - critA (k + 1) ^ 2) * critBeta k + critA (k + 1) ^ 2

/-- The Gram matrix of `X^*_{k+2}`. -/
def critGram (k : ℕ) : ZMod 5 ⊕ Fin k → ZMod 5 ⊕ Fin k → ℝ
  | .inl a, .inl b => if a = b then 1 else if ringAdj a b then critBeta k else -critA k
  | .inr i, .inr j => if i = j then 1 else -critA k
  | _, _ => -critA k

theorem critA_zero : critA 0 = cos (π / 5) := rfl

theorem critA_sq_lt_one (k : ℕ) : critA k ^ 2 < 1 := by
  cases k with
  | zero =>
    rw [critA_zero]
    have h1 := cos_pi_div_lt_one (p := 5) (by norm_num)
    have h0 : 0 < cos (π / 5) := by
      apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
    push_cast at h1; nlinarith
  | succ k =>
    have := critA_lt_one k; have := critA_pos (k + 1); nlinarith

theorem lift_tight_step (k : ℕ) :
    (1 - critA (k + 1) ^ 2) * (-critA k) + critA (k + 1) ^ 2 = -critA (k + 1) := by
  linear_combination (critA (k + 1) + 1) * critA_rel k

theorem critBeta_bounds : ∀ k, -critA k < critBeta k ∧ critBeta k < 1
  | 0 => by
    rw [critBeta, critA_zero]
    have h0 : 0 < cos (2 * π / 5) := by
      apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
    have h1 : 0 < cos (π / 5) := by
      apply cos_pos_of_mem_Ioo; constructor <;> linarith [pi_pos]
    have h2 : cos (2 * π / 5) < 1 := by
      have := cos_pi_div_lt_one (p := 5) (by norm_num)
      have e : cos (2 * π / 5) < cos (π / 5) := by
        apply cos_lt_cos_of_nonneg_of_le_pi_div_two <;> linarith [pi_pos]
      push_cast at this; linarith
    exact ⟨by linarith, h2⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := critBeta_bounds k
    have hs := critA_sq_lt_one (k + 1)
    have hstep := lift_tight_step k
    rw [critBeta]
    constructor
    · rw [← hstep]; nlinarith
    · nlinarith

theorem ringAdj_symm {a b : ZMod 5} (h : ringAdj a b) : ringAdj b a := by
  unfold ringAdj at *; rcases h with h | h
  · right; linear_combination -h
  · left; linear_combination -h

/-- The pentagon Gram matrix. -/
theorem inner_polyM_five (a b : ZMod 5) :
    ⟪polyM 5 a, polyM 5 b⟫ = if a = b then 1 else if ringAdj a b then cos (2 * π / 5)
      else -cos (π / 5) := by
  -- rotate `a` to `0`
  have hrot : ⟪polyM 5 a, polyM 5 b⟫ = ⟪polyM 5 0, polyM 5 (b - a)⟫ := by
    have := dihedralPerm_mem_gramPerms (p := 5) (r (-a)) a b
    simp only [dihedralPerm_apply, dihedralFun_r] at this
    rw [← this]; congr 2 <;> ring_nf
  have hneg : ∀ d : ZMod 5, ⟪polyM 5 0, polyM 5 (-d)⟫ = ⟪polyM 5 0, polyM 5 d⟫ := by
    intro d
    have := dihedralPerm_mem_gramPerms (p := 5) (sr 0) 0 d
    simp only [dihedralPerm_apply, dihedralFun_sr, neg_zero, sub_zero, zero_sub] at this
    exact this
  have h1 : ⟪polyM 5 0, polyM 5 1⟫ = cos (2 * π / 5) := by
    have := inner_polyM_add_one (p := 5) 0
    rw [zero_add, real_inner_comm] at this; exact_mod_cast this
  have h2 : ⟪polyM 5 0, polyM 5 2⟫ = -cos (π / 5) := by
    have e := inner_polyM_intCast (p := 5) 0 2
    push_cast at e
    rw [e, show 2 * π * (0 - 2) / 5 = -(π - π / 5) by ring, cos_neg, cos_pi_sub]
  have h0 : ⟪polyM 5 0, polyM 5 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, polyM_unit, one_pow]
  rw [hrot]
  have key : ∀ d : ZMod 5, d = 0 ∨ d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by decide
  have hab : ∀ a b : ZMod 5, (a = b ↔ b - a = 0) ∧ (ringAdj a b ↔ (b - a = 1 ∨ b - a = -1)) := by
    decide
  obtain ⟨e1, e2⟩ := hab a b
  rcases key (b - a) with h | h | h | h | h <;> rw [h] at e1 e2 ⊢
  · have he : a = b := e1.mpr rfl
    simp only [he, ite_true, h0]
  · have hne : ¬ a = b := fun e => absurd (e1.mp e) (by decide)
    have hadj : ringAdj a b := e2.mpr (Or.inl rfl)
    simp only [hne, hadj, ite_false, ite_true, h1]
  · have hne : ¬ a = b := fun e => absurd (e1.mp e) (by decide)
    have hadj : ringAdj a b := e2.mpr (Or.inr rfl)
    simp only [hne, hadj, ite_false, ite_true, hneg, h1]
  · have hne : ¬ a = b := fun e => absurd (e1.mp e) (by decide)
    have hadj : ¬ ringAdj a b := fun e => absurd (e2.mp e) (by decide)
    simp only [hne, hadj, ite_false, h2]
  · have hne : ¬ a = b := fun e => absurd (e1.mp e) (by decide)
    have hadj : ¬ ringAdj a b := fun e => absurd (e2.mp e) (by decide)
    simp only [hne, hadj, ite_false, hneg, h2]

theorem inner_critM : ∀ (k : ℕ) (I J : ZMod 5 ⊕ Fin k),
    ⟪critM k I, critM k J⟫ = critGram k I J
  | 0, I, J => by
    rcases I with a | i
    · rcases J with b | j
      · exact inner_polyM_five a b
      · exact j.elim0
    · exact i.elim0
  | k + 1, I, J => by
    have hs : critA (k + 1) ^ 2 ≤ 1 := (critA_sq_lt_one (k + 1)).le
    have hstep := lift_tight_step k
    have ih := inner_critM k
    have hself : ∀ P : ZMod 5 ⊕ Fin k, critGram k P P = 1 := by
      intro P; rcases P with a | i <;> simp [critGram]
    rcases I with a | i <;> rcases J with b | j
    · rw [critM_succ_inl, critM_succ_inl, inner_lift_some_some _ hs, ih]
      simp only [critGram, critBeta]
      split_ifs <;> first | ring1 | linear_combination hstep
    · cases j using Fin.lastCases with
      | last =>
        rw [critM_succ_inl, critM_succ_last, inner_lift_some_none]; simp [critGram]
      | cast j =>
        rw [critM_succ_inl, critM_succ_castSucc, inner_lift_some_some _ hs, ih]
        simp only [critGram]; linarith
    · cases i using Fin.lastCases with
      | last =>
        rw [critM_succ_inl, critM_succ_last, inner_lift_none_some]; simp [critGram]
      | cast i =>
        rw [critM_succ_inl, critM_succ_castSucc, inner_lift_some_some _ hs, ih]
        simp only [critGram]; linarith
    · cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last =>
          rw [critM_succ_last, lift_none, inner_app]; simp [critGram]
        | cast j =>
          rw [critM_succ_last, critM_succ_castSucc, inner_lift_none_some]
          simp [critGram, (Fin.castSucc_lt_last j).ne']
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          rw [critM_succ_last, critM_succ_castSucc, inner_lift_some_none]
          simp [critGram, (Fin.castSucc_lt_last i).ne]
        | cast j =>
          rw [critM_succ_castSucc, critM_succ_castSucc, inner_lift_some_some _ hs, ih]
          simp only [critGram, Fin.castSucc_inj]
          split_ifs <;> first | ring1 | linear_combination hstep

theorem critGram_self (k : ℕ) (I : ZMod 5 ⊕ Fin k) : critGram k I I = 1 := by
  rcases I with a | i <;> simp [critGram]

theorem critGram_lt_one (k : ℕ) {I J : ZMod 5 ⊕ Fin k} (h : I ≠ J) : critGram k I J < 1 := by
  obtain ⟨hb1, hb2⟩ := critBeta_bounds k
  have ha := critA_pos k
  rcases I with a | i <;> rcases J with b | j <;> simp only [critGram]
  · have : a ≠ b := fun e => h (by rw [e])
    simp only [this, ite_false]; split_ifs <;> linarith
  · linarith
  · linarith
  · have : i ≠ j := fun e => h (by rw [e])
    simp only [this, ite_false]; linarith

theorem critM_unit (k : ℕ) : IsUnit (critM k) := by
  intro I
  apply norm_eq_one_of_sq
  rw [← real_inner_self_eq_norm_sq, inner_critM, critGram_self]

theorem critM_injective (k : ℕ) : Function.Injective (critM k) := by
  intro I J h
  by_contra hne
  have := critGram_lt_one k hne
  rw [← inner_critM, h, real_inner_self_eq_norm_sq, critM_unit, one_pow] at this
  exact lt_irrefl _ this

/-- The ring points `1, -1` and the apices of `X^*_{k+2}` form a basis. -/
theorem span_critM_basis (k : ℕ) :
    Submodule.span ℝ (Set.range (Sum.elim (fun i : Fin 2 => critM k (.inl (![1, -1] i)))
      (fun j : Fin k => critM k (.inr j)))) = ⊤ := by
  classical
  have ha := critA_pos k
  have hsq := critA_sq_lt_one k
  refine span_eq_top_of_inner_const (c := -critA k) ?_ ?_ (by linarith) ?_ (by simp; ring)
  · intro I
    rcases I with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      rw [inner_critM, critGram_self]
  · intro I J hIJ
    rcases I with i | i <;> rcases J with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr,
      inner_critM, critGram]
    · have hij : i ≠ j := fun e => hIJ (by rw [e])
      have h1 : (1 : ZMod 5) ≠ -1 := by decide
      have h1' : (-1 : ZMod 5) ≠ 1 := by decide
      have h2 : ¬ ringAdj 1 (-1) := by decide
      have h3 : ¬ ringAdj (-1) 1 := by decide
      fin_cases i <;> fin_cases j <;> simp_all
    · have hij : i ≠ j := fun e => hIJ (by rw [e])
      simp [hij]
  · -- `1 - (k + 1) α* ≠ 0`
    rw [critA_eq]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have h5 : (2 : ℝ) < √5 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : (0 : ℝ) < (k : ℝ) - 1 + √5 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    intro h
    have e : (1 : ℝ) + (2 + k - 1) * -(1 / (k - 1 + √5)) = (√5 - 2) / (k - 1 + √5) := by
      field_simp; ring
    rw [e, div_eq_zero_iff] at h
    rcases h with h | h <;> linarith

theorem span_critM (k : ℕ) : Submodule.span ℝ (Set.range (critM k)) = ⊤ := by
  rw [eq_top_iff, ← span_critM_basis k]
  apply Submodule.span_mono
  rintro _ ⟨I, rfl⟩
  rcases I with i | j <;> exact ⟨_, rfl⟩

/-! ## The symmetry group `D₅ × S_{d-2}` -/

/-- `D₅ × S_k` acting on ring ⊕ apices. -/
def critPerm (k : ℕ) : DihedralGroup 5 × Equiv.Perm (Fin k) →* Equiv.Perm (ZMod 5 ⊕ Fin k) :=
  (Equiv.Perm.sumCongrHom (ZMod 5) (Fin k)).comp ((dihedralPerm 5).prodMap (MonoidHom.id _))

@[simp] theorem critPerm_inl {k : ℕ} (g : DihedralGroup 5 × Equiv.Perm (Fin k)) (a : ZMod 5) :
    critPerm k g (.inl a) = .inl (dihedralFun g.1 a) := rfl

@[simp] theorem critPerm_inr {k : ℕ} (g : DihedralGroup 5 × Equiv.Perm (Fin k)) (j : Fin k) :
    critPerm k g (.inr j) = .inr (g.2 j) := rfl

theorem critPerm_injective (k : ℕ) : Function.Injective (critPerm k) := by
  refine Equiv.Perm.sumCongrHom_injective.comp ?_
  rw [MonoidHom.coe_prodMap]
  exact (dihedralPerm_injective (by norm_num)).prodMap fun _ _ h => h

theorem ringAdj_dihedral (g : DihedralGroup 5) (a b : ZMod 5) :
    ringAdj (dihedralFun g a) (dihedralFun g b) ↔ ringAdj a b := by
  rcases g with c | c
  · have : a + c - (b + c) = a - b := by ring
    simp only [ringAdj, dihedralFun_r, this]
  · have : -c - a - (-c - b) = -(a - b) := by ring
    simp only [ringAdj, dihedralFun_sr, this, neg_eq_iff_eq_neg, neg_neg]
    tauto

theorem critGram_critPerm (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k))
    (I J : ZMod 5 ⊕ Fin k) :
    critGram k (critPerm k g I) (critPerm k g J) = critGram k I J := by
  have hinj : Function.Injective (dihedralFun g.1) := (dihedralPerm 5 g.1).injective
  rcases I with a | i <;> rcases J with b | j <;>
    simp only [critPerm_inl, critPerm_inr, critGram, hinj.eq_iff, ringAdj_dihedral,
      g.2.injective.eq_iff]

theorem range_critPerm (k : ℕ) : (critPerm k).range = gramPerms (critM k) := by
  ext σ
  constructor
  · rintro ⟨g, rfl⟩ I J
    rw [inner_critM, inner_critM]; exact critGram_critPerm k g I J
  · intro hσ
    have hG : ∀ I J, critGram k (σ I) (σ J) = critGram k I J := by
      intro I J; rw [← inner_critM, ← inner_critM]; exact hσ I J
    obtain ⟨hb1, hb2⟩ := critBeta_bounds k
    have hadj1 : ∀ a : ZMod 5, critGram k (.inl a) (.inl (a + 1)) = critBeta k := by
      intro a
      have h1 : ¬ a = a + 1 := by
        intro h; have : (1 : ZMod 5) = 0 := by linear_combination -h
        exact absurd this (by decide)
      have h2 : ringAdj a (a + 1) := Or.inr (by ring)
      simp only [critGram, h1, h2, ite_false, ite_true]
    -- ring points go to ring points
    have hmaps : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      rcases hσa : σ (.inl a) with b | j
      · exact ⟨b, rfl⟩
      · exfalso
        have h := hG (.inl a) (.inl (a + 1))
        rw [hadj1, hσa] at h
        rcases hc : σ (.inl (a + 1)) with c | l <;> rw [hc] at h <;> simp only [critGram] at h
        · linarith
        · split_ifs at h <;> linarith
    obtain ⟨⟨τ, pe⟩, hτπ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    have hσl : ∀ a, σ (.inl a) = .inl (τ a) := fun a => by
      rw [← hτπ]; rfl
    have hσr : ∀ j, σ (.inr j) = .inr (pe j) := fun j => by
      rw [← hτπ]; rfl
    -- the ring permutation is a pentagon automorphism
    obtain ⟨g, hg⟩ := exists_dihedralPerm_eq_of_adj (p := 5) (by norm_num) τ fun a => by
      have h := hG (.inl a) (.inl (a + 1))
      rw [hadj1, hσl, hσl] at h
      simp only [critGram] at h
      split_ifs at h with h1 h2
      · linarith
      · rcases h2 with h2 | h2
        · right; linear_combination -h2
        · left; linear_combination -h2
      · linarith
    refine ⟨(g, pe), Equiv.ext fun I => ?_⟩
    rcases I with a | j
    · rw [critPerm_inl, hσl, ← hg]; rfl
    · rw [critPerm_inr, hσr]

/-- **The symmetry group of `X^*_d` is `D₅ × S_{d-2}`**, acting on the ring and on the apices
(proof of `prop:nopent`). -/
def critSymmEquiv (k : ℕ) : DihedralGroup 5 × Equiv.Perm (Fin k) ≃* symmGroup (critM k) :=
  symmEquivOf (critM_injective k) (span_critM k) (critPerm k) (critPerm_injective k)
    (range_critPerm k)

theorem critSymmEquiv_apply (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k))
    (I : ZMod 5 ⊕ Fin k) :
    (critSymmEquiv k g : OrthEu (k + 2)) (critM k I) = critM k (critPerm k g I) :=
  symmEquivOf_apply _ _ _ _ _ g I

theorem symmGroup_crit_eq (k : ℕ) : symmGroup (crit k) = symmGroup (critM k) :=
  symmGroup_congr (range_critM k).symm

theorem symmGroupPlus_crit_eq (k : ℕ) : symmGroupPlus (crit k) = symmGroupPlus (critM k) :=
  symmGroupPlus_congr (range_critM k).symm

/-- The determinant as a homomorphism on `D₅ × S_k`. -/
def critDet (k : ℕ) : DihedralGroup 5 × Equiv.Perm (Fin k) →* ℝ :=
  (isoDet (k + 2)).comp ((symmGroup (critM k)).subtype.comp (critSymmEquiv k).toMonoidHom)

theorem critDet_apply (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    critDet k g = isoDet (k + 2) (critSymmEquiv k g) := rfl

/-- A reflection of the ring is the reflection in the two-plane of the centred ring. -/
theorem critDet_sr (k : ℕ) : critDet k (sr 0, 1) = -1 := by
  rw [critDet_apply]
  have hap := critSymmEquiv_apply k (sr 0, 1)
  have hA := critA_pos k
  have h10 : critGram k (.inl 1) (.inl 0) = critBeta k := by
    simp only [critGram, show ¬ (1 : ZMod 5) = 0 by decide, show ringAdj 1 0 by decide,
      ite_false, ite_true]
  have h40 : critGram k (.inl (-1)) (.inl 0) = critBeta k := by
    simp only [critGram, show ¬ (-1 : ZMod 5) = 0 by decide, show ringAdj (-1) 0 by decide,
      ite_false, ite_true]
  apply isoDet_eq_neg_one_of_swap (u := critM k (.inl 1)) (v := critM k (.inl (-1)))
    (T := insert (critM k (.inl 0)) (Set.range fun j => critM k (.inr j)))
  · intro h
    have := Sum.inl_injective (critM_injective k h)
    exact absurd this (by decide)
  · rw [critM_unit, critM_unit]
  · rw [hap]; simp
  · rw [hap]; simp
  · rintro w (rfl | ⟨j, rfl⟩)
    · refine ⟨by rw [hap]; simp, ?_⟩
      rw [inner_sub_left, inner_critM, inner_critM, h10, h40, sub_self]
    · refine ⟨by rw [hap]; simp, ?_⟩
      rw [inner_sub_left, inner_critM, inner_critM]; simp [critGram]
  · rw [eq_top_iff, ← span_critM_basis k]
    apply Submodule.span_mono
    rintro _ ⟨I, rfl⟩
    rcases I with i | j
    · fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

/-- A transposition of two apices is the reflection in the hyperplane orthogonal to their
difference. -/
theorem critDet_swap (k : ℕ) {a b : Fin k} (hab : a ≠ b) :
    critDet k (1, Equiv.swap a b) = -1 := by
  rw [critDet_apply]
  have hap := critSymmEquiv_apply k (1, Equiv.swap a b)
  apply isoDet_eq_neg_one_of_swap (u := critM k (.inr a)) (v := critM k (.inr b))
    (T := {w | ∃ I, I ≠ .inr a ∧ I ≠ .inr b ∧ critM k I = w})
  · intro h; exact hab (Sum.inr_injective (critM_injective k h))
  · rw [critM_unit, critM_unit]
  · rw [hap]; simp
  · rw [hap]; simp
  · rintro w ⟨I, hIa, hIb, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hap]
      rcases I with c | j
      · simp [dihedralFun_one]
      · simp only [critPerm_inr]
        rw [Equiv.swap_apply_of_ne_of_ne (fun e => hIa (by rw [e]))
          (fun e => hIb (by rw [e]))]
    · rw [inner_sub_left, inner_critM, inner_critM]
      rcases I with c | j
      · simp [critGram]
      · have hja : ¬ a = j := fun e => hIa (by rw [e])
        have hjb : ¬ b = j := fun e => hIb (by rw [e])
        simp [critGram, hja, hjb]
  · rw [eq_top_iff, ← span_critM k]
    apply Submodule.span_mono
    rintro _ ⟨I, rfl⟩
    by_cases hIa : I = .inr a
    · rw [hIa]; exact Set.mem_insert _ _
    by_cases hIb : I = .inr b
    · rw [hIb]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨I, hIa, hIb, rfl⟩)

/-- **Determinants of the symmetries of `X^*_d`**: `det(g, π) = sign(g) · sign(π)`. -/
theorem isoDet_critSymmEquiv (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    isoDet (k + 2) (critSymmEquiv k g) =
      ((dihedralSign 5 g.1 : ℤ) : ℝ) * ((Equiv.Perm.sign g.2 : ℤ) : ℝ) := by
  rw [← critDet_apply]
  obtain ⟨d, pe⟩ := g
  have hsplit : critDet k (d, pe) = critDet k (d, 1) * critDet k (1, pe) := by
    rw [← map_mul]; simp
  rw [hsplit]
  congr 1
  · exact dihedral_hom_eq_sign (by decide) ((critDet k).comp (MonoidHom.inl _ _))
      (by simpa using critDet_sr k) d
  · clear hsplit
    induction pe using Equiv.Perm.swap_induction_on with
    | one => show critDet k 1 = _; rw [map_one]; simp
    | swap_mul f x y hxy ih =>
      have : ((1 : DihedralGroup 5), Equiv.swap x y * f) = (1, Equiv.swap x y) * (1, f) := by
        simp
      rw [this, map_mul, ih, critDet_swap k hxy, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
      push_cast; ring

theorem units_int_cast_mul_eq_one_iff (u v : ℤˣ) :
    ((u : ℤ) : ℝ) * ((v : ℤ) : ℝ) = 1 ↔ u = v := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    norm_num

/-- **The orientation-preserving subgroup `G⁺`** of `X^*_d` consists of the symmetries
`(g, π)` with `sign g = sign π`. -/
theorem critSymmEquiv_mem_plus_iff (k : ℕ) (g : DihedralGroup 5 × Equiv.Perm (Fin k)) :
    (critSymmEquiv k g : OrthEu (k + 2)) ∈ symmGroupPlus (critM k) ↔
      dihedralSign 5 g.1 = Equiv.Perm.sign g.2 := by
  rw [mem_symmGroupPlus, isoDet_critSymmEquiv, units_int_cast_mul_eq_one_iff]
  exact ⟨fun h => h.2, fun h => ⟨(critSymmEquiv k g).2, h⟩⟩

/-- `X^*_d` is preserved by an orthogonal map of determinant `-1` (a reflection of the ring). -/
theorem exists_critSymm_det_neg (k : ℕ) : ∃ g ∈ symmGroup (crit k), isoDet (k + 2) g = -1 :=
  ⟨critSymmEquiv k (sr 0, 1), by rw [symmGroup_crit_eq]; exact (critSymmEquiv k _).2,
    by rw [← critDet_apply, critDet_sr]⟩

/-- For `d = 3` (`k = 1`), `G⁺` is the rotation group of the ring: every element of `G⁺` acts
on the ring by a rotation, which preserves the orientation of `P_*`. -/
theorem critSymmPlus_one (g : DihedralGroup 5 × Equiv.Perm (Fin 1)) :
    (critSymmEquiv 1 g : OrthEu 3) ∈ symmGroupPlus (critM 1) ↔ ∃ a, g.1 = r a := by
  rw [critSymmEquiv_mem_plus_iff, Subsingleton.elim g.2 1, Equiv.Perm.sign_one]
  rcases g.1 with a | a
  · simp
  · simp only [dihedralSign_sr]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨b, hb⟩; cases hb

/-- For `d = 3`, `G⁺ ≅ C₅`. -/
def critSymmPlusEquivOne : Multiplicative (ZMod 5) ≃* symmGroupPlus (critM 1) :=
  plusEquivOfDihedral ((MulEquiv.prodUnique).symm.trans (critSymmEquiv 1)) fun g => by
    have := isoDet_critSymmEquiv 1 ((MulEquiv.prodUnique
      (M := DihedralGroup 5) (N := Equiv.Perm (Fin 1))).symm g)
    have e1 : ((MulEquiv.prodUnique (M := DihedralGroup 5) (N := Equiv.Perm (Fin 1))).symm g).1
        = g := rfl
    have e2 : ((MulEquiv.prodUnique (M := DihedralGroup 5) (N := Equiv.Perm (Fin 1))).symm g).2
        = 1 := Subsingleton.elim _ _
    rw [MulEquiv.trans_apply, this, e1, e2, Equiv.Perm.sign_one]
    simp

/-- For `d ≥ 4` (`k ≥ 2`), a reflection of the ring composed with a transposition of two apices
lies in `G⁺`; it reverses the orientation of the ring, hence of `P_*` (`eq:relH2`). -/
theorem critSymm_refl_swap_mem_plus (k : ℕ) {a b : Fin k} (hab : a ≠ b) (c : ZMod 5) :
    (critSymmEquiv k (sr c, Equiv.swap a b) : OrthEu (k + 2)) ∈ symmGroupPlus (critM k) := by
  rw [critSymmEquiv_mem_plus_iff]; simp [Equiv.Perm.sign_swap hab]

/-- For `d ≥ 5` (`k ≥ 3`), a three-cycle of apices, fixing the ring pointwise, lies in `G⁺`
(proof of `prop:Yhom`, `d = 5, 6`). -/
theorem critSymm_threeCycle_mem_plus (k : ℕ) {pe : Equiv.Perm (Fin k)} (hπ : pe.IsThreeCycle) :
    (critSymmEquiv k (1, pe) : OrthEu (k + 2)) ∈ symmGroupPlus (critM k) ∧
      ∀ a, (critSymmEquiv k (1, pe) : OrthEu (k + 2)) (critM k (.inl a)) = critM k (.inl a) := by
  refine ⟨?_, fun a => ?_⟩
  · rw [critSymmEquiv_mem_plus_iff, hπ.sign]; rfl
  · rw [critSymmEquiv_apply, critPerm_inl, dihedralFun_one]

end SphericalRips
