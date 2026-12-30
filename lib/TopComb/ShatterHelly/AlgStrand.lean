module

public import TopComb.ShatterHelly.AlgModule

/-!
# The Koszul complex of all variables

For the forms `x_1, …, x_n` the Koszul complex of a diagram is graded by exponent vectors: the
component of a family at the set `I` and the exponent vector `a` has the total exponent vector
`a + e_I`. The file proves that the homology can be treated separately in each total exponent
vector (`acyclic_kos_var`), and that it vanishes in those with an entry at least two
(`exists_of_two_le`). In particular it vanishes in the internal degrees greater than `n`.
-/

@[expose] public section

open Finset

namespace TopComb.ShatterHelly

open TopComb.AlgebraicHelly TopComb.AlgebraicHelly.SubchainDiagram

universe u v

variable {K : Type u} [Field K] {n : ℕ}
variable {E : ℕ → Type v} [∀ q, AddCommGroup (E q)] [∀ q, Module K (E q)]
variable {bd : ∀ q, E (q + 1) →ₗ[K] E q}

/-- The exponent vector `a + e_I`. -/
def tot (I : Finset ℕ) (a : Fin n → ℕ) : Fin n → ℕ := fun k => a k + if (k : ℕ) ∈ I then 1 else 0

theorem tot_apply (I : Finset ℕ) (a : Fin n → ℕ) (k : Fin n) :
    tot I a k = a k + if (k : ℕ) ∈ I then 1 else 0 := rfl

theorem tot_erase {I : Finset ℕ} (a : Fin n → ℕ) {i : Fin n} (hi : (i : ℕ) ∈ I) :
    tot (I.erase i) (a + Pi.single i 1) = tot I a := by
  funext k
  rcases eq_or_ne k i with rfl | h
  · simp [tot, hi]
  · simp [tot, h, Fin.val_inj]

theorem sum_tot {I : Finset ℕ} (hI : I ⊆ range n) (a : Fin n → ℕ) :
    ∑ k, tot I a k = ∑ k, a k + I.card := by
  simp only [tot, sum_add_distrib, sum_boole, Nat.cast_id]
  congr 1
  refine card_bij (fun k _ => (k : ℕ)) (by simp) (by simp [Fin.val_inj]) fun i hi => ?_
  have := hI hi
  exact ⟨⟨i, by simpa using this⟩, by simpa using hi, rfl⟩

/-- The families of exponent-graded chains that belong to the Koszul complex of the variables. -/
abbrev Fam (n : ℕ) (E : ℕ → Type v) := Finset ℕ → (Fin n → ℕ) → ∀ q, E q

variable (hbd : ∀ q x, bd q (bd (q + 1) x) = 0) (V : Diagram n bd)
  {𝒮 : Set (Finset (Fin n))} (h𝒮 : 𝒮.OrdConnected)

/-- The differential of a family for the forms given by the variables. -/
noncomputable def varD (bd : ∀ q, E (q + 1) →ₗ[K] E q) (v : Fam n E) (I : Finset ℕ)
    (a : Fin n → ℕ) (q : ℕ) : E q :=
  (-1 : K) ^ I.card • bd q (v I a (q + 1)) +
    ∑ i : Fin n, if (i : ℕ) ∈ I then
      kosSign K i I • v (I.erase i) (a + Pi.single i 1) q else 0

theorem famD_var (v : Fam n E) {I : Finset ℕ} (hI : I ⊆ range n) {a : Fin n → ℕ}
    (ha : msupp a ∈ 𝒮) (q : ℕ) :
    (show (Fin n → ℕ) → ∀ q, E q from
      famD (base hbd V 𝒮 h𝒮) (varForm K n) v I) a q = varD bd v I a q := by
  have h1 : (show (Fin n → ℕ) → ∀ q, E q from
      famD (base hbd V 𝒮 h𝒮) (varForm K n) v I) = (-1 : K) ^ I.card • baseD n bd (v I) +
        ∑ i ∈ I, kosSign K i I • baseAct E 𝒮 (varForm K n i) (v (I.erase i)) := rfl
  rw [h1, varD]
  simp only [Pi.add_apply, Pi.smul_apply, baseD_apply, Finset.sum_apply]
  congr 1
  rw [← sum_filter]
  symm
  refine sum_bij (fun k _ => (k : ℕ)) (by simp) (by simp [Fin.val_inj]) (fun i hi => ?_) ?_
  · have := hI hi
    exact ⟨⟨i, by simpa using this⟩, by simpa using hi, rfl⟩
  · intro k _
    rw [baseAct_varForm _ _ _ ha]

theorem famD_var_of_notMem (v : Fam n E) {I : Finset ℕ} {h j : ℤ} (hv : v I ∈ baseG V 𝒮 h j)
    {a : Fin n → ℕ} (ha : msupp a ∉ 𝒮) (q : ℕ) :
    (show (Fin n → ℕ) → ∀ q, E q from
      famD (base hbd V 𝒮 h𝒮) (varForm K n) v I) a q = 0 := by
  have h1 : (show (Fin n → ℕ) → ∀ q, E q from
      famD (base hbd V 𝒮 h𝒮) (varForm K n) v I) = (-1 : K) ^ I.card • baseD n bd (v I) +
        ∑ i ∈ I, kosSign K i I • baseAct E 𝒮 (varForm K n i) (v (I.erase i)) := rfl
  rw [h1]
  simp only [Pi.add_apply, Pi.smul_apply, baseD_apply, Finset.sum_apply]
  rw [eq_zero_of_mem_baseG hv _ ha, map_zero, smul_zero, zero_add]
  exact sum_eq_zero fun i _ => by rw [baseAct_of_notMem _ _ _ ha, smul_zero]

/-- The homology of the Koszul complex of the variables in internal degree `j` vanishes if it does
in each total exponent vector `b` of degree `j`. -/
theorem acyclic_kos_var {h j : ℤ}
    (H : ∀ b : Fin n → ℕ, ((∑ i, b i : ℕ) : ℤ) = j → ∀ v : Fam n E,
      (∀ I, v I ∈ baseG V 𝒮 (h + I.card) (j - I.card)) →
      (∀ I ⊆ range n, ∀ a, msupp a ∈ 𝒮 → ∀ q, varD bd v I a q = 0) →
      ∃ u : Fam n E, (∀ I ⊆ range n, u I ∈ baseG V 𝒮 (h + 1 + I.card) (j - I.card)) ∧
        ∀ I ⊆ range n, ∀ a, msupp a ∈ 𝒮 → tot I a = b → ∀ q, varD bd u I a q = v I a q) :
    (kos (varForm K n) n (base hbd V 𝒮 h𝒮)).Acyclic h j := by
  classical
  refine acyclic_kos_of_family fun v hv hD => ?_
  have hv' : ∀ I, v I ∈ baseG V 𝒮 (h + I.card) (j - I.card) := hv
  have hD' : ∀ I ⊆ range n, ∀ a, msupp a ∈ 𝒮 → ∀ q, varD bd v I a q = 0 := by
    intro I hI a ha q
    rw [← famD_var hbd V h𝒮 v hI ha]
    have := hD I hI
    exact congrFun (congrFun this a) q
  choose! U hU1 hU2 using fun b hb => H b hb v hv' hD'
  let u : Fam n E := fun I a =>
    if ((∑ i, tot I a i : ℕ) : ℤ) = j then U (tot I a) I a else 0
  have hu : ∀ I ⊆ range n, u I ∈ baseG V 𝒮 (h + 1 + I.card) (j - I.card) := by
    intro I hI a q
    by_cases h1 : ((∑ i, tot I a i : ℕ) : ℤ) = j
    · simp only [u, ite_eq_left h1]
      exact hU1 _ h1 I hI a q
    · simp only [u, ite_eq_right h1]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
  refine ⟨u, hu, fun I hI => ?_⟩
  funext a q
  by_cases ha : msupp a ∈ 𝒮
  · refine (famD_var hbd V h𝒮 u hI ha q).trans ?_
    by_cases h1 : ((∑ i, tot I a i : ℕ) : ℤ) = j
    · rw [← hU2 _ h1 I hI a ha rfl q, varD, varD]
      congr 1
      · simp only [u, ite_eq_left h1]
      · refine sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · simp only [u, tot_erase a hi, ite_eq_left h1]
        · rfl
    · have h2 : v I a q = 0 := by
        by_contra h2
        have := ((hv' I a q).2 h2).2.1
        rw [sum_tot hI] at h1
        push_cast at h1 this
        omega
      rw [h2, varD]
      simp only [u, ite_eq_right h1]
      refine (add_eq_left.mpr (sum_eq_zero fun i _ => ?_)).trans (by simp)
      split_ifs with hi h3
      · rw [tot_erase a hi] at h3
        exact absurd h3 h1
      · simp
      · rfl
  · refine (famD_var_of_notMem hbd V h𝒮 u (hu I hI) ha q).trans ?_
    exact (eq_zero_of_mem_baseG (hv' I) q ha).symm

theorem msupp_sub_single {a : Fin n → ℕ} {i : Fin n} (h : 2 ≤ a i) :
    msupp (a - Pi.single i 1) = msupp a := by
  ext k
  rcases eq_or_ne k i with rfl | h1
  · simp only [mem_msupp, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [h1]

theorem sub_add_single {a : Fin n → ℕ} {i : Fin n} (h : 1 ≤ a i) :
    a - Pi.single i 1 + Pi.single i 1 = a := by
  funext k
  rcases eq_or_ne k i with rfl | h1
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [h1]

theorem add_single_sub (a : Fin n → ℕ) (i : Fin n) :
    a + Pi.single i 1 - Pi.single i 1 = a := by
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Nat.add_sub_cancel]

include V in
/-- The homology of the Koszul complex of the variables vanishes in a total exponent vector with
an entry at least two: multiplication by the corresponding variable is invertible there. -/
theorem exists_of_two_le {h j : ℤ} (b : Fin n → ℕ) (i : Fin n) (hi : 2 ≤ b i) (v : Fam n E)
    (hv : ∀ I, v I ∈ baseG V 𝒮 (h + I.card) (j - I.card))
    (hD : ∀ I ⊆ range n, ∀ a, msupp a ∈ 𝒮 → ∀ q, varD bd v I a q = 0) :
    ∃ u : Fam n E, (∀ I ⊆ range n, u I ∈ baseG V 𝒮 (h + 1 + I.card) (j - I.card)) ∧
      ∀ I ⊆ range n, ∀ a, msupp a ∈ 𝒮 → tot I a = b → ∀ q, varD bd u I a q = v I a q := by
  classical
  let u : Fam n E := fun I a => if (i : ℕ) ∈ I ∨ a i < 2 then 0 else
    kosSign K i (insert (i : ℕ) I) • v (insert (i : ℕ) I) (a - Pi.single i 1)
  refine ⟨u, fun I _ a q => ?_, fun I hI a ha hab q => ?_⟩
  · by_cases h1 : (i : ℕ) ∈ I ∨ a i < 2
    · simp only [u, ite_eq_left h1]
      exact ⟨zero_mem _, fun h => (h rfl).elim⟩
    · simp only [u, ite_eq_right h1, Pi.smul_apply]
      obtain ⟨h2, h3⟩ := not_or.mp h1
      have h4 := hv (insert (i : ℕ) I) (a - Pi.single i 1) q
      rw [msupp_sub_single (not_lt.mp h3), card_insert_of_notMem h2] at h4
      refine ⟨Submodule.smul_mem _ _ h4.1, fun h5 => ?_⟩
      obtain ⟨h6, h7, h8⟩ := h4.2 fun h6 => h5 (by rw [h6, smul_zero])
      have h9 := sum_add_single (a - Pi.single i 1) i
      rw [sub_add_single (by omega)] at h9
      refine ⟨by push_cast at h6; omega, ?_, h8⟩
      rw [h9]
      push_cast at h7 ⊢
      omega
  · by_cases h1 : (i : ℕ) ∈ I
    · have h2 : u I a = 0 := by simp only [u, h1, true_or, ite_true]
      rw [varD, h2, Pi.zero_apply, map_zero, smul_zero, zero_add, sum_eq_single i]
      · have h3 : ¬ ((i : ℕ) ∈ I.erase i ∨ (a + Pi.single i 1 : Fin n → ℕ) i < 2) := by
          have := congrFun hab i
          simp only [tot, h1, ite_true] at this
          simp only [mem_erase, ne_eq, not_true, false_and, false_or, Pi.add_apply,
            Pi.single_eq_same]
          omega
        rw [ite_eq_left h1]
        simp only [u, ite_eq_right h3, Pi.smul_apply]
        rw [insert_erase h1, smul_smul, kosSign_mul_self, one_smul, add_single_sub]
      · intro k _ hk
        split_ifs with h3
        · have h4 : (i : ℕ) ∈ I.erase k := mem_erase.mpr ⟨by
            rw [ne_eq, Fin.val_inj]; exact hk.symm, h1⟩
          simp only [u, h4, true_or, ite_true, Pi.zero_apply, smul_zero]
        · rfl
      · simp
    · have h2 : 2 ≤ a i := by
        have := congrFun hab i
        simp only [tot, h1, ite_false, add_zero] at this
        omega
      have hu : u I a = kosSign K i (insert (i : ℕ) I) •
          v (insert (i : ℕ) I) (a - Pi.single i 1) := by
        simp only [u, h1, false_or, not_lt.mpr h2, ite_false]
      have key := hD (insert (i : ℕ) I) (insert_subset (by simp) hI) (a - Pi.single i 1)
        (by rwa [msupp_sub_single h2]) q
      rw [varD, card_insert_of_notMem h1, ← add_sum_erase _ _ (mem_univ i),
        ite_eq_left (mem_insert_self _ _), erase_insert h1, sub_add_single (by omega)] at key
      rw [varD, hu, ← add_sum_erase _ _ (mem_univ i), ite_eq_right h1, zero_add]
      have hsum : (∑ k ∈ univ.erase i, if (k : ℕ) ∈ I then
          kosSign K k I • u (I.erase k) (a + Pi.single k 1) q else 0) =
          -(kosSign K i (insert (i : ℕ) I) • ∑ k ∈ univ.erase i,
            if (k : ℕ) ∈ insert (i : ℕ) I then kosSign K k (insert (i : ℕ) I) •
              v ((insert (i : ℕ) I).erase k) (a - Pi.single i 1 + Pi.single k 1) q else 0) := by
        rw [smul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun k hk => ?_
        have hki : k ≠ i := ne_of_mem_erase hk
        have hki' : (k : ℕ) ≠ i := fun h => hki (Fin.ext h)
        by_cases h3 : (k : ℕ) ∈ I
        · have h4 : ¬ ((i : ℕ) ∈ I.erase k ∨ (a + Pi.single k 1 : Fin n → ℕ) i < 2) := by
            simp only [mem_erase, h1, and_false, false_or, Pi.add_apply]
            omega
          rw [ite_eq_left h3, ite_eq_left (mem_insert_of_mem h3)]
          simp only [u, ite_eq_right h4, Pi.smul_apply]
          rw [smul_smul, smul_smul, kosSign_exchange h1 h3, neg_smul, neg_neg,
            erase_insert_of_ne hki'.symm]
          congr 2
          funext r
          rcases eq_or_ne r i with rfl | h5
          · simp [hki.symm]
          · simp [h5]
        · rw [ite_eq_right h3, ite_eq_right (by simp [h3, hki']), smul_zero, neg_zero]
      rw [hsum, Pi.smul_apply, map_smul, ← smul_neg, smul_comm, ← smul_add]
      have h3 : (-1 : K) ^ I.card • bd q (v (insert (i : ℕ) I) (a - Pi.single i 1) (q + 1)) +
          -∑ k ∈ univ.erase i, (if (k : ℕ) ∈ insert (i : ℕ) I then
            kosSign K k (insert (i : ℕ) I) •
              v ((insert (i : ℕ) I).erase k) (a - Pi.single i 1 + Pi.single k 1) q else 0) =
          kosSign K i (insert (i : ℕ) I) • v I a q := by
        rw [pow_succ, mul_neg_one, neg_smul, neg_add_eq_zero] at key
        rw [key]
        abel
      rw [h3, smul_smul, kosSign_mul_self, one_smul]

/-- The homology of the Koszul complex of all variables vanishes in the internal degrees greater
than their number. -/
theorem acyclic_kos_var_of_lt {h j : ℤ} (hj : (n : ℤ) < j) :
    (kos (varForm K n) n (base hbd V 𝒮 h𝒮)).Acyclic h j := by
  refine acyclic_kos_var hbd V h𝒮 fun b hb v hv hD => ?_
  obtain ⟨i, hi⟩ : ∃ i, 2 ≤ b i := by
    by_contra! H
    have : ∑ i, b i ≤ ∑ _i : Fin n, 1 := sum_le_sum fun i _ => by have := H i; omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  exact exists_of_two_le V b i hi v hv hD

end TopComb.ShatterHelly
