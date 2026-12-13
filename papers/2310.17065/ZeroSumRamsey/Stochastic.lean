module

public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.GroupTheory.Perm.Support

/-!
# Lemma 3.2 and Proposition 3.3

* `lemma_3_2`: a doubly stochastic matrix has a permutation `π` with `a_{i π(i)} > 0` for all
  `i`; from the Birkhoff–von Neumann decomposition (`exists_eq_sum_perm_of_mem_doublyStochastic`).
* `proposition_3_3`: if `g` and `h` are two orderings of the same `m`-element subset of a group,
  then the quotients `g_i⁻¹ h_i` have product `1` in a suitable order. The formal proof inducts on
  the support of the permutation `τ` with `h = g ∘ τ`, as the printed induction does
  (`exists_list_prod_inv_mul_eq_one`): composing with a transposition removes one point from the
  support, and the removed quotient is reinserted after its predecessor in the cycle.
-/

@[expose] public section

noncomputable section

open Finset

namespace ZeroSumRamsey

/-- Lemma 3.2 for doubly stochastic matrices indexed by any finite type. -/
theorem exists_perm_pos_of_mem_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A ∈ doublyStochastic ℝ n) :
    ∃ π : Equiv.Perm n, ∀ i, 0 < A i (π i) := by
  obtain ⟨w, hw0, hw1, hwA⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra h
    push Not at h
    have : ∑ σ, w σ ≤ 0 := Finset.sum_nonpos fun σ _ => h σ
    linarith
  refine ⟨σ, fun i => ?_⟩
  rw [← hwA, Matrix.sum_apply]
  have hterm : ∀ τ : Equiv.Perm n, 0 ≤ (w τ • τ.permMatrix ℝ) i (σ i) := by
    intro τ
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (hw0 τ) (by
      simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
      split_ifs <;> norm_num)
  calc 0 < (w σ • σ.permMatrix ℝ) i (σ i) := by
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hσ]
    _ ≤ ∑ τ, (w τ • τ.permMatrix ℝ) i (σ i) :=
        Finset.single_le_sum (fun τ _ => hterm τ) (mem_univ σ)

/-- **Lemma 3.2.** A doubly stochastic `n × n` matrix has a permutation `π` with `a_{i π(i)} > 0`
for every `i`. -/
theorem lemma_3_2 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, 0 < A i (π i) :=
  exists_perm_pos_of_mem_doublyStochastic hA

section Telescoping

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem prod_map_filter_ne {M : Type*} [Monoid M] (f : ι → M) (m : ι) (hf : f m = 1)
    (l : List ι) : ((l.filter (· ≠ m)).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ihl =>
    by_cases ha : a = m
    · subst ha
      rw [List.filter_cons_of_neg (by simp), List.map_cons, List.prod_cons, hf, one_mul, ihl]
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      simp only [List.map_cons, List.prod_cons]
      rw [ihl]

/-- For a permutation `τ` of a finite set and `g : ι → G`, the quotients `g_i⁻¹ g_{τ i}` have
product `1` in some order of `ι` (the core of Proposition 3.3). -/
theorem exists_list_prod_inv_mul_eq_one (g : ι → G) (τ : Equiv.Perm ι) :
    ∃ l : List ι, l.Nodup ∧ (∀ i, i ∈ l) ∧ (l.map fun i => (g i)⁻¹ * g (τ i)).prod = 1 := by
  induction hk : τ.support.card using Nat.strong_induction_on generalizing τ with
  | _ k ih =>
  by_cases hτ : τ = 1
  · subst hτ
    exact ⟨univ.toList, nodup_toList _, fun i => by simp,
      List.prod_eq_one fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        simp⟩
  obtain ⟨m, hm⟩ : ∃ m, τ m ≠ m := by
    by_contra h
    push Not at h
    exact hτ (Equiv.ext h)
  -- `τ' = (m τm) τ` fixes `m` and sends `q = τ⁻¹ m` to `τ m`; elsewhere it agrees with `τ`.
  set τ' := Equiv.swap m (τ m) * τ with hτ'
  have hlt : τ'.support.card < k := hk ▸ Equiv.Perm.card_support_swap_mul hm
  obtain ⟨l', hnd', hall', hprod'⟩ := ih _ hlt τ' rfl
  set q := τ.symm m with hq
  have hτq : τ q = m := by simp [hq]
  have hqm : q ≠ m := fun h => hm (by simpa [h] using hτq)
  have hτ'm : τ' m = m := by simp [hτ']
  have hτ'q : τ' q = τ m := by simp [hτ', hτq]
  have hτ'k : ∀ j, j ≠ m → j ≠ q → τ' j = τ j := by
    intro j hjm hjq
    simp only [hτ', Equiv.Perm.mul_apply]
    refine Equiv.swap_apply_of_ne_of_ne (fun h => hjq ?_) (fun h => hjm (τ.injective h))
    rw [hq, ← h, Equiv.symm_apply_apply]
  let x : ι → G := fun j => (g j)⁻¹ * g (τ j)
  let x' : ι → G := fun j => (g j)⁻¹ * g (τ' j)
  -- Remove `m` (with `x' m = 1`) from `l'`.
  have hfilter : ∀ l : List ι, ((l.filter (· ≠ m)).map x').prod = (l.map x').prod :=
    prod_map_filter_ne x' m (by simp [x', hτ'm])
  set L := l'.filter (· ≠ m) with hL
  have hLnd : L.Nodup := hnd'.filter _
  have hmL : m ∉ L := by simp [hL]
  have hqL : q ∈ L := by simp [hL, hall' q, hqm]
  have hLprod : (L.map x').prod = 1 := by rw [hfilter, hprod']
  obtain ⟨A, B, hAB⟩ := List.append_of_mem hqL
  rw [hAB] at hLnd hmL hLprod
  have hqA : q ∉ A := fun h => by
    have := (List.nodup_append.mp hLnd).2.2 q h q (by simp)
    exact this rfl
  have hqB : q ∉ B := fun h => (List.nodup_cons.mp (List.nodup_append.mp hLnd).2.1).1 h
  have hxA : A.map x = A.map x' := List.map_congr_left fun j hj =>
    by simp only [x, x', hτ'k j (fun h => hmL (List.mem_append_left _ (h ▸ hj)))
      (fun h => hqA (h ▸ hj))]
  have hxB : B.map x = B.map x' := List.map_congr_left fun j hj =>
    by simp only [x, x', hτ'k j (fun h => hmL (List.mem_append_right _ (List.mem_cons_of_mem _
      (h ▸ hj)))) (fun h => hqB (h ▸ hj))]
  have hxq : x q * x m = x' q := by simp [x, x', hτq, hτ'q, mul_assoc]
  refine ⟨B ++ A ++ [q, m], ?_, ?_, ?_⟩
  · have hperm : (B ++ A ++ [q, m]).Perm ((A ++ q :: B) ++ [m]) := by
      refine List.perm_iff_count.2 fun a => ?_
      simp only [List.count_append, List.count_cons, List.count_nil]
      omega
    refine hperm.nodup_iff.2 (List.nodup_append.2 ⟨hLnd, List.nodup_singleton m, ?_⟩)
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    exact hmL (by rw [← hb, ← hab]; exact ha)
  · intro j
    by_cases hj : j = m
    · simp [hj]
    · have : j ∈ L := by simp [hL, hall' j, hj]
      rw [hAB] at this
      simp only [List.mem_append, List.mem_cons] at this ⊢
      tauto
  · simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one] at hLprod ⊢
    change (B.map x).prod * (A.map x).prod * (x q * x m) = 1
    rw [hxA, hxB, hxq]
    have h := congrArg (fun y => (B.map x').prod * y * (B.map x').prod⁻¹) hLprod
    simp only [mul_one, mul_inv_cancel] at h
    simpa [mul_assoc] using h

end Telescoping

/-- A list without duplicates containing every element of a finite type of size `n` is the list
of values of an equivalence `Fin n ≃ ι`. -/
theorem exists_equiv_ofFn_eq_map {ι α : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hn : Fintype.card ι = n) (l : List ι) (hnd : l.Nodup) (hall : ∀ i, i ∈ l) (x : ι → α) :
    ∃ π : Fin n ≃ ι, List.ofFn (fun k => x (π k)) = l.map x := by
  have hlen : l.length = n := by
    rw [← hn, ← List.toFinset_card_of_nodup hnd, ← Finset.card_univ]
    congr 1
    ext i
    simp [hall]
  refine ⟨(finCongr hlen.symm).trans (hnd.getEquivOfForallMemList l hall), ?_⟩
  apply List.ext_get (by simp [hlen])
  intro k h1 h2
  simp

/-- **Proposition 3.3.** Let `g_1, …, g_m` and `h_1, …, h_m` be two orderings of the same
`m`-element subset of a group and `x_i = g_i⁻¹ h_i`. Then `x_{π(1)} ⋯ x_{π(m)} = 1` for some
permutation `π` of `[m]`. -/
theorem proposition_3_3 {G : Type*} [Group G] {m : ℕ} (g h : Fin m → G)
    (hg : Function.Injective g) (hgh : Set.range g = Set.range h) :
    ∃ π : Equiv.Perm (Fin m), (List.ofFn fun i => (g (π i))⁻¹ * h (π i)).prod = 1 := by
  have hmem : ∀ i, ∃ j, g j = h i := fun i => by
    have : h i ∈ Set.range g := hgh ▸ Set.mem_range_self i
    exact this
  choose τf hτf using hmem
  have hsurj : Function.Surjective τf := by
    intro j
    obtain ⟨i, hi⟩ : g j ∈ Set.range h := hgh ▸ Set.mem_range_self j
    exact ⟨i, hg (by rw [hτf, hi])⟩
  let τ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective τf ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  obtain ⟨l, hnd, hall, hprod⟩ := exists_list_prod_inv_mul_eq_one g τ
  obtain ⟨π, hπ⟩ := exists_equiv_ofFn_eq_map (Fintype.card_fin m) l hnd hall
    (fun i => (g i)⁻¹ * g (τ i))
  refine ⟨π, ?_⟩
  have heq : (fun i => (g (π i))⁻¹ * h (π i)) = fun k => (g (π k))⁻¹ * g (τ (π k)) := by
    funext k
    rw [← hτf (π k)]
    rfl
  rw [heq, hπ, hprod]

end ZeroSumRamsey
