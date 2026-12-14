module

public import TopComb.Combinatorics.GrayCodeTable
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Canonical Gray codes

For arXiv:1509.02959 (P. V. M. Blagojević, F. Frick, A. Haase, G. M. Ziegler, *Hyperplane mass
partitions via relative equivariant obstruction theory*), Section 4: the symmetric group `S_k`
permutes the rows of the Gray codes from `0` freely, and each orbit contains exactly one code
whose rows first become `1` in the order `0, 1, …, k − 1`. This reduces the counts of equiparting
matrices to tuples whose first code is of this form.

* `firstOne g r`: the first index at which row `r` of `g` is `1`; `IsCanonical g`: `firstOne g`
  is strictly increasing.
* `permCode σ g`: the code `g` with its rows relabelled by `σ`;
  `transitions_permCode`: its transition counts are those of `g` relabelled.
* `canonProdPermEquiv`: the Gray codes from `0` are in bijection with the pairs of a canonical
  code and a permutation of the rows; `sum_grayCodeFromZero_eq_sum_canonical`.
* `numEquiparting_eq_card_canonical`: for `j ≥ 1`, `N(j, k, d)` is the number of `j`-tuples of
  Gray codes from `0` with canonical first code whose transition counts sum to a vector with one
  entry `d − ℓ` and all others `d`.
* `numEquiparting_succ_eq_tableSum`: the same count as an iterated sum against a histogram of
  the canonical codes and a convolution power of the histogram of all codes from `0`.
-/

@[expose] public section

open Finset Function
open scoped Nat

namespace TopComb.GrayCode

open TopComb.MassPartition

variable {j k : ℕ}

/-- The first index at which row `r` of `g` is `1` (`0` if there is none). -/
noncomputable def firstOne (g : Fin (2 ^ k) → Fin k → ZMod 2) (r : Fin k) : ℕ :=
  sInf {i | ∃ h : i < 2 ^ k, g ⟨i, h⟩ r ≠ 0}

/-- A code is canonical if its rows first become `1` in the order `0, 1, …, k − 1`. -/
def IsCanonical (g : Fin (2 ^ k) → Fin k → ZMod 2) : Prop := StrictMono (firstOne g)

noncomputable instance (g : Fin (2 ^ k) → Fin k → ZMod 2) : Decidable (IsCanonical g) :=
  Classical.dec _

theorem exists_ne_zero_row (g : GrayCodeFromZero k) (r : Fin k) :
    ∃ i : Fin (2 ^ k), g.1 i r ≠ 0 := by
  obtain ⟨i, hi⟩ := g.2.1.1.2 (Pi.single r 1)
  exact ⟨i, by simp [hi]⟩

theorem firstOne_spec (g : GrayCodeFromZero k) (r : Fin k) :
    ∃ h : firstOne g.1 r < 2 ^ k, g.1 ⟨firstOne g.1 r, h⟩ r ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_ne_zero_row g r
  exact Nat.sInf_mem (s := {i | ∃ h : i < 2 ^ k, g.1 ⟨i, h⟩ r ≠ 0}) ⟨i.1, i.2, hi⟩

theorem firstOne_le {g : Fin (2 ^ k) → Fin k → ZMod 2} {r : Fin k} {i : Fin (2 ^ k)}
    (h : g i r ≠ 0) : firstOne g r ≤ i :=
  Nat.sInf_le ⟨i.2, h⟩

theorem eq_zero_of_lt_firstOne {g : Fin (2 ^ k) → Fin k → ZMod 2} {r : Fin k} {i : Fin (2 ^ k)}
    (h : (i : ℕ) < firstOne g r) : g i r = 0 := by
  by_contra h'
  exact absurd (firstOne_le h') (not_le.2 h)

theorem firstOne_pos (g : GrayCodeFromZero k) (r : Fin k) : 0 < firstOne g.1 r := by
  obtain ⟨h, hne⟩ := firstOne_spec g r
  refine Nat.pos_of_ne_zero fun h0 => hne ?_
  have : (⟨firstOne g.1 r, h⟩ : Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos k⟩ := Fin.ext h0
  rw [this, g.2.2]; rfl

theorem firstOne_injective (g : GrayCodeFromZero k) : Injective (firstOne g.1) := by
  intro r r' hrr'
  obtain ⟨h, hne⟩ := firstOne_spec g r
  have hpos := firstOne_pos g r
  set f := firstOne g.1 r with hf
  have hlt : f - 1 + 1 < 2 ^ k := by omega
  obtain ⟨s, hs⟩ := (hammingDist_eq_one_iff _ _).1 (g.2.1.2 ⟨f - 1, by omega⟩ hlt)
  have key : ∀ t : Fin k, firstOne g.1 t = f → t = s := by
    intro t ht
    obtain ⟨h', hne'⟩ := firstOne_spec g t
    have h0 : g.1 ⟨f - 1, by omega⟩ t = 0 := eq_zero_of_lt_firstOne (by simp; omega)
    have h1 : g.1 ⟨f - 1 + 1, hlt⟩ t ≠ 0 := by
      have : (⟨f - 1 + 1, hlt⟩ : Fin (2 ^ k)) = ⟨firstOne g.1 t, h'⟩ := Fin.ext (by simp; omega)
      rw [this]; exact hne'
    by_contra hts
    apply h1
    rw [hs]; simp [hts, h0]
  exact (key r rfl).trans (key r' hrr'.symm).symm

/-- Relabelling the rows of a code from `0` by `σ`. -/
def permCode (σ : Equiv.Perm (Fin k)) (g : GrayCodeFromZero k) : GrayCodeFromZero k :=
  ⟨Wk.perm σ • g.1, g.2.1.smul _, by
    funext r
    simpa [Pi.smul_apply, wk_smul_apply, Wk.perm] using congrFun g.2.2 (σ.symm r)⟩

@[simp] theorem permCode_apply (σ : Equiv.Perm (Fin k)) (g : GrayCodeFromZero k) (i : Fin (2 ^ k))
    (r : Fin k) : (permCode σ g).1 i r = g.1 i (σ.symm r) := by
  simp [permCode, Pi.smul_apply, wk_smul_apply, Wk.perm]

theorem permCode_mul (σ τ : Equiv.Perm (Fin k)) (g : GrayCodeFromZero k) :
    permCode σ (permCode τ g) = permCode (σ * τ) g := by
  ext i r; simp [Equiv.Perm.mul_def]

theorem permCode_one (g : GrayCodeFromZero k) : permCode 1 g = g := by
  ext i r; simp

theorem firstOne_permCode (σ : Equiv.Perm (Fin k)) (g : GrayCodeFromZero k) :
    firstOne (permCode σ g).1 = firstOne g.1 ∘ σ.symm := by
  funext r
  simp [firstOne]

theorem transitions_permCode (σ : Equiv.Perm (Fin k)) (g : GrayCodeFromZero k) (r : Fin k) :
    transitions (permCode σ g).1 r = transitions g.1 (σ.symm r) :=
  transitions_smul (Wk.perm σ) g.1 r

theorem eq_one_of_isCanonical {g : GrayCodeFromZero k} {σ : Equiv.Perm (Fin k)}
    (hg : IsCanonical g.1) (hσ : IsCanonical (permCode σ g).1) : σ = 1 := by
  rw [IsCanonical, firstOne_permCode] at hσ
  have := Tuple.unique_monotone (σ := 1) (τ := σ.symm) (f := firstOne g.1) hg.monotone hσ.monotone
  have h2 : ∀ r, σ.symm r = r := fun r => (hg.injective (congrFun this r)).symm
  ext r
  have := h2 (σ r)
  simp at this
  simp [← this]

/-- The relabelling of the rows that makes a code canonical. -/
noncomputable def canonPerm (g : GrayCodeFromZero k) : Equiv.Perm (Fin k) :=
  Tuple.sort (firstOne g.1)

theorem isCanonical_permCode_canonPerm (g : GrayCodeFromZero k) :
    IsCanonical (permCode (canonPerm g)⁻¹ g).1 := by
  rw [IsCanonical, firstOne_permCode]
  have hm := Tuple.monotone_sort (firstOne g.1)
  have : firstOne g.1 ∘ (canonPerm g)⁻¹.symm = firstOne g.1 ∘ Tuple.sort (firstOne g.1) := rfl
  rw [this]
  exact hm.strictMono_of_injective ((firstOne_injective g).comp (Equiv.injective _))

theorem permCode_canonPerm (g : GrayCodeFromZero k) :
    permCode (canonPerm g) (permCode (canonPerm g)⁻¹ g) = g := by
  rw [permCode_mul, mul_inv_cancel, permCode_one]

theorem canonPerm_permCode {c : GrayCodeFromZero k} (hc : IsCanonical c.1)
    (σ : Equiv.Perm (Fin k)) : canonPerm (permCode σ c) = σ := by
  have h := isCanonical_permCode_canonPerm (permCode σ c)
  rw [permCode_mul] at h
  exact inv_mul_eq_one.1 (eq_one_of_isCanonical hc h)

theorem isEquipartingCount_comp_perm {d ℓ : ℕ} (v : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    IsEquipartingCount d ℓ (v ∘ σ) ↔ IsEquipartingCount d ℓ v := by
  have key : ∀ (v : Fin k → ℕ) (σ : Equiv.Perm (Fin k)),
      IsEquipartingCount d ℓ (v ∘ σ) → IsEquipartingCount d ℓ v := by
    rintro v σ ⟨r, hr, hr'⟩
    refine ⟨σ r, hr, fun r'' h => ?_⟩
    have := hr' (σ.symm r'') (fun h' => h (by rw [← h', Equiv.apply_symm_apply]))
    simpa using this
  refine ⟨key v σ, fun h => key (v ∘ σ) σ.symm ?_⟩
  have : (v ∘ σ) ∘ σ.symm = v := by funext r; simp
  rwa [this]

/-- Splitting off the relabelling of the rows that makes the first code canonical. -/
noncomputable def canonTupleEquiv (hj : 0 < j) (P : (Fin k → ℕ) → Prop)
    (hP : ∀ (v : Fin k → ℕ) (σ : Equiv.Perm (Fin k)), P (v ∘ σ) ↔ P v) :
    {t : Fin j → GrayCodeFromZero k //
        IsCanonical (t ⟨0, hj⟩).1 ∧ P (fun r => ∑ i, transitions (t i).1 r)} ×
      Equiv.Perm (Fin k) ≃
    {t : Fin j → GrayCodeFromZero k // P (fun r => ∑ i, transitions (t i).1 r)} where
  toFun p := ⟨fun i => permCode p.2 (p.1.1 i), by
    have := (hP (fun r => ∑ i, transitions (p.1.1 i).1 r) p.2.symm).2 p.1.2.2
    simpa [transitions_permCode, Function.comp_def] using this⟩
  invFun t := ⟨⟨fun i => permCode (canonPerm (t.1 ⟨0, hj⟩))⁻¹ (t.1 i),
      isCanonical_permCode_canonPerm _, by
        have := (hP (fun r => ∑ i, transitions (t.1 i).1 r) (canonPerm (t.1 ⟨0, hj⟩))).2 t.2
        simpa [transitions_permCode, Function.comp_def, Equiv.Perm.inv_def] using this⟩,
    canonPerm (t.1 ⟨0, hj⟩)⟩
  left_inv p := by
    obtain ⟨⟨t, hc, ht⟩, σ⟩ := p
    have : canonPerm (permCode σ (t ⟨0, hj⟩)) = σ := canonPerm_permCode hc σ
    ext i : 3
    · simp only [this, permCode_mul, inv_mul_cancel, permCode_one]
    · simp only [this]
  right_inv t := by
    ext i : 2
    simp only [permCode_mul, mul_inv_cancel, permCode_one]

/-- For `j ≥ 1`, `N(j, k, d)` counts the `j`-tuples of Gray codes from `0` with canonical first
code whose transition counts sum to a vector with one entry `d − ℓ` and all others `d`. -/
theorem numEquiparting_eq_card_canonical (hj : 0 < j) (d ℓ : ℕ) :
    numEquiparting j k d ℓ = Nat.card {t : Fin j → GrayCodeFromZero k //
      IsCanonical (t ⟨0, hj⟩).1 ∧
        IsEquipartingCount d ℓ (fun r => ∑ i, transitions (t i).1 r)} := by
  have h := numEquiparting_mul_factorial (k := k) hj d ℓ
  rw [← Nat.card_eq_fintype_card,
    ← Nat.card_congr (canonTupleEquiv hj _ isEquipartingCount_comp_perm),
    Nat.card_prod, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h

/-- The Gray codes from `0` are the relabellings of the canonical ones, each in exactly one way. -/
noncomputable def canonProdPermEquiv (k : ℕ) :
    {c : GrayCodeFromZero k // IsCanonical c.1} × Equiv.Perm (Fin k) ≃ GrayCodeFromZero k where
  toFun p := permCode p.2 p.1.1
  invFun g := (⟨permCode (canonPerm g)⁻¹ g, isCanonical_permCode_canonPerm g⟩, canonPerm g)
  left_inv p := by
    obtain ⟨⟨c, hc⟩, σ⟩ := p
    have : canonPerm (permCode σ c) = σ := canonPerm_permCode hc σ
    ext : 2
    · simp only [this, permCode_mul, inv_mul_cancel, permCode_one]
    · simp only [this]
  right_inv g := permCode_canonPerm g

theorem sum_grayCodeFromZero_eq_sum_canonical {M : Type*} [AddCommMonoid M]
    (F : (Fin k → ℕ) → M) :
    ∑ g : GrayCodeFromZero k, F (fun r => transitions g.1 r) =
      ∑ c : {c : GrayCodeFromZero k // IsCanonical c.1}, ∑ σ : Equiv.Perm (Fin k),
        F (fun r => transitions c.1.1 (σ.symm r)) := by
  rw [← (canonProdPermEquiv k).sum_comp, Fintype.sum_prod_type]
  simp [canonProdPermEquiv, transitions_permCode]

/-- `N(n + 1, k, d)` as an iterated sum against histograms `H₀` of the canonical Gray codes from
`0` and `H` of all Gray codes from `0`. -/
theorem numEquiparting_succ_eq_tableSum {n B d : ℕ} (ℓ : ℕ) {H₀ H : List (ℕ × ℕ)}
    (h₀ : ∀ G, tableSum H₀ G =
      ∑ c : {c : GrayCodeFromZero k // IsCanonical c.1},
        G (encodeVec B fun r => transitions c.1.1 r))
    (h : ∀ G, tableSum H G = ∑ g : GrayCodeFromZero k, G (encodeVec B fun r => transitions g.1 r))
    (hB : (n + 1) * 2 ^ k < B) (hd : d < B) :
    numEquiparting (n + 1) k d ℓ =
      tableSum H₀ (fun u => tableSum (powT H n) (fun w => eqIndicator k B d ℓ (u + w))) := by
  classical
  rw [numEquiparting_eq_card_canonical (Nat.succ_pos n), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, h₀,
    ← Finset.sum_subtype (univ.filter fun c : GrayCodeFromZero k => IsCanonical c.1) (by simp)
      (fun c : GrayCodeFromZero k => tableSum (powT H n) fun w =>
        eqIndicator k B d ℓ ((encodeVec B fun r => transitions c.1 r) + w)),
    Finset.sum_filter, ← (Fin.consEquiv fun _ => GrayCodeFromZero k).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [tableSum_powT _ h n]
  by_cases hc : IsCanonical c.1
  · simp only [hc, ite_true]
    refine Finset.sum_congr rfl fun t _ => ?_
    set T : Fin (n + 1) → GrayCodeFromZero k := Fin.cons c t with hT
    have hv : ∀ r, (∑ i, transitions (T i).1 r) < B := by
      intro r
      calc (∑ i, transitions (T i).1 r)
          ≤ ∑ _i : Fin (n + 1), 2 ^ k := Finset.sum_le_sum fun i _ => transitions_le _ r
        _ = (n + 1) * 2 ^ k := by simp
        _ < B := hB
    have hsum : ((encodeVec B fun r => transitions c.1 r) +
        ∑ i, encodeVec B fun r => transitions (t i).1 r) =
        encodeVec B fun r => ∑ i, transitions (T i).1 r := by
      rw [show (fun r => ∑ i, transitions (T i).1 r) = ∑ i, fun r => transitions (T i).1 r by
            funext r; simp [Finset.sum_apply], encodeVec_sum, Fin.sum_univ_succ]
      simp only [hT, Fin.cons_zero, Fin.cons_succ]
    rw [hsum, eqIndicator_encodeVec hv hd]
    simp [Fin.consEquiv, hc, hT]
  · simp [hc, Fin.consEquiv]

end TopComb.GrayCode
