module

public import AdmissiblePrescribable.Prescribable.Inputs

@[expose] public section

/-!
# Colorful partitions with prescribed class sizes ([paper, proof of Thm. 9.2])

If `⌊d/2⌋ ≤ dᵢ ≤ d` and `∑ dᵢ = (r-1)d`, there is a colorful partition of the positions
`0, …, (r-1)(d+1)` into classes of sizes `dᵢ + 1` (`exists_colorful`).

Also the lowering lemma used to reduce admissible tuples to sum `(r-1)d` while keeping
`⌊d/2⌋ ≤ dᵢ` (`exists_le_le_sum_eq`).
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ}

/-- Two-point transitivity of permutations: any two distinct points can be sent to any two
distinct points. -/
theorem exists_perm_apply_apply {α : Type*} [DecidableEq α] {a b a' b' : α} (hab : a ≠ b)
    (hab' : a' ≠ b') : ∃ σ : Equiv.Perm α, σ a = a' ∧ σ b = b' := by
  refine ⟨Equiv.swap a' (Equiv.swap b b' a) * Equiv.swap b b', ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · have h1 : Equiv.swap b b' a ≠ b' := by
      intro h
      apply hab
      exact (Equiv.swap b b').injective (h.trans (Equiv.swap_apply_left b b').symm)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hab'.symm h1.symm]

/-- Every value of a bijection is attained exactly once. -/
theorem card_filter_equiv_eq {α β : Type*} [Fintype α] [DecidableEq β] (g : α ≃ β) (b : β) :
    #{a | g a = b} = 1 :=
  Finset.card_eq_one.2 ⟨g.symm b, by ext a; simp [Equiv.eq_symm_apply]⟩

/-- `window_lt` for `r = s + 1`, stated without the subtraction `s + 1 - 1`. -/
theorem window_lt_succ {s d k j : ℕ} (hk : k < d + 1) (hj : j < s + 1) :
    s * k + j < s * (d + 1) + 1 :=
  window_lt (r := s + 1) hk hj

/-- The inductive core of `exists_colorful`, for `r = s + 1` colors: given multiplicities `m`
with `∑ mᵢ = d` and `2 mᵢ ≤ d + 1`, and a color `f` with `2 m_f ≤ d`, there is a colorful
partition of `{0, …, s(d+1)}` with class sizes `d + 1 - mᵢ` whose last position has color `f`.

(`mᵢ` is the number of the `d` positions shared by two consecutive windows that get color `i`;
the windows are built from left to right.) -/
theorem exists_colorful_aux {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    ∀ (m : Fin (s + 1) → ℕ) (f : Fin (s + 1)), ∑ i, m i = d → (∀ i, 2 * m i ≤ d + 1) →
      2 * m f ≤ d →
      ∃ c : Fin (s * (d + 1) + 1) → Fin (s + 1),
        (∀ k : Fin (d + 1), Function.Bijective fun j : Fin (s + 1) =>
          c ⟨s * k + j, window_lt_succ k.2 j.2⟩) ∧
        (∀ i, #{q | c q = i} + m i = d + 1) ∧ c (Fin.last _) = f := by
  induction d with
  | zero =>
    intro m f hm _ _
    have hm0 : ∀ i, m i = 0 := fun i => by
      have := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    have h : s * (0 + 1) + 1 = s + 1 := by ring
    let g : Fin (s * (0 + 1) + 1) ≃ Fin (s + 1) :=
      (finCongr h).trans (Equiv.swap (Fin.last s) f)
    refine ⟨g, fun k => ?_, fun i => ?_, ?_⟩
    · have hfun : (fun j : Fin (s + 1) => g ⟨s * k + j, window_lt_succ k.2 j.2⟩) =
          Equiv.swap (Fin.last s) f := by
        funext j
        simp only [g, Equiv.trans_apply, finCongr_apply]
        congr 1
        ext
        simp
      rw [hfun]
      exact (Equiv.swap (Fin.last s) f).bijective
    · rw [card_filter_equiv_eq g i, hm0 i]
    · simp [g]
  | succ d ih =>
    intro m' f hm' hle hf
    -- choose the color `j` of the position shared by the last two windows
    obtain ⟨j, hjf, hj0, hjle, hother⟩ : ∃ j, j ≠ f ∧ 0 < m' j ∧ 2 * (m' j - 1) ≤ d ∧
        ∀ i, i ≠ j → 2 * m' i ≤ d + 1 := by
      by_cases h : ∃ i, 2 * m' i = d + 2
      · obtain ⟨i, hi⟩ := h
        refine ⟨i, ?_, by omega, by omega, fun i' hi' => ?_⟩
        · rintro rfl
          omega
        · have h2 : m' i + m' i' ≤ ∑ k, m' k := by
            rw [← Finset.sum_pair hi'.symm]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          have := hle i'
          by_contra hc
          omega
      · push Not at h
        obtain ⟨j, hjf, hj⟩ : ∃ j, j ≠ f ∧ 0 < m' j := by
          by_contra hc
          push Not at hc
          have : ∑ k, m' k = m' f :=
            Finset.sum_eq_single f (fun k _ hk => by have := hc k hk; omega) (by simp)
          omega
        refine ⟨j, hjf, hj, ?_, fun i _ => ?_⟩
        · have := hle j
          have := h j
          omega
        · have := hle i
          have := h i
          omega
    set m : Fin (s + 1) → ℕ := fun i => m' i - if i = j then 1 else 0 with hm_def
    have key : ∀ i, m i + (if i = j then 1 else 0) = m' i := fun i => by
      by_cases hij : i = j
      · subst hij
        simp only [m, ite_eq_left]
        omega
      · simp [m, hij]
    have hmsum : ∑ i, m i = d := by
      have : ∑ i, (m i + if i = j then 1 else 0) = ∑ i, m' i :=
        Finset.sum_congr rfl fun i _ => key i
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at this
      simp only [Finset.mem_univ, ite_true] at this
      omega
    have hmj : m j = m' j - 1 := by simp [m]
    obtain ⟨c, hc, hcount, hlast⟩ := ih m j hmsum (fun i => by
        by_cases hij : i = j
        · subst hij
          omega
        · have := hother i hij
          have := key i
          simp only [hij, ite_false] at this
          omega) (by omega)
    have h0l : (0 : Fin (s + 1)) ≠ Fin.last s := by
      rw [Ne, Fin.ext_iff]
      simp only [Fin.val_zero, Fin.val_last]
      omega
    obtain ⟨σ, hσ0, hσl⟩ := exists_perm_apply_apply h0l hjf
    have hmul : s * (d + 1 + 1) = s * (d + 1) + s := by ring
    let c' : Fin (s * (d + 1 + 1) + 1) → Fin (s + 1) := fun q =>
      if hq : (q : ℕ) ≤ s * (d + 1) then c ⟨q, by omega⟩
      else σ ⟨q - s * (d + 1), by have := q.2; omega⟩
    refine ⟨c', fun k => ?_, fun i => ?_, ?_⟩
    · by_cases hk : (k : ℕ) < d + 1
      · have hfun : (fun jj : Fin (s + 1) => c' ⟨s * k + jj, window_lt_succ k.2 jj.2⟩) =
            fun jj : Fin (s + 1) =>
              c ⟨s * (⟨k, hk⟩ : Fin (d + 1)) + jj, window_lt_succ hk jj.2⟩ := by
          funext jj
          have h1 : s * (k : ℕ) ≤ s * d := Nat.mul_le_mul_left _ (by omega)
          have h2 : s * (d + 1) = s * d + s := by ring
          have h3 := jj.2
          simp only [c']
          rw [dite_eq_left (by omega)]
        rw [hfun]
        exact hc ⟨k, hk⟩
      · have hk' : (k : ℕ) = d + 1 := by omega
        have hfun : (fun jj : Fin (s + 1) => c' ⟨s * k + jj, window_lt_succ k.2 jj.2⟩) = σ := by
          funext jj
          simp only [c', hk']
          by_cases hj0 : (jj : ℕ) = 0
          · rw [dite_eq_left (by omega)]
            have : jj = 0 := Fin.ext hj0
            subst this
            rw [hσ0, ← hlast]
            congr 1
          · rw [dite_eq_right (by omega)]
            congr 1
            ext
            simp
        rw [hfun]
        exact σ.bijective
    · have hA : s * (d + 1 + 1) + 1 = (s * (d + 1) + 1) + s := by ring
      have h1 : ∀ a : Fin (s * (d + 1) + 1), c' (Fin.cast hA.symm (Fin.castAdd s a)) = c a := by
        intro a
        simp only [c', Fin.val_cast, Fin.val_castAdd]
        rw [dite_eq_left (by omega)]
      have h2 : ∀ b : Fin s, c' (Fin.cast hA.symm (Fin.natAdd _ b)) = σ b.succ := by
        intro b
        simp only [c', Fin.val_cast, Fin.val_natAdd]
        rw [dite_eq_right (by omega)]
        congr 1
        ext
        simp only [Fin.val_succ]
        omega
      have hσsum :
          (if σ 0 = i then 1 else 0) + ∑ b : Fin s, (if σ b.succ = i then 1 else 0) = 1 := by
        rw [← Fin.sum_univ_succ (f := fun t => if σ t = i then 1 else 0), ← Finset.card_filter]
        exact card_filter_equiv_eq σ i
      have hcard : #{q | c' q = i} =
          #{q | c q = i} + ∑ b : Fin s, (if σ b.succ = i then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter,
          ← (finCongr hA.symm).sum_comp (fun q => if c' q = i then 1 else 0), Fin.sum_univ_add]
        simp only [finCongr_apply, h1, h2]
      have hci := hcount i
      have hki := key i
      rw [hcard]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true] at hki
        simp only [hσ0, ite_true] at hσsum
        omega
      · have : σ 0 ≠ i := by rw [hσ0]; exact Ne.symm hij
        simp only [hij, ite_false] at hki
        simp only [this, ite_false] at hσsum
        omega
    · simp only [c', Fin.val_last]
      rw [dite_eq_right (by omega)]
      rw [← hσl]
      congr 1
      ext
      simp only [Fin.val_last]
      omega

/-- **Colorful partitions with prescribed sizes** ([paper, proof of Thm. 9.2]): if `r ≥ 2`,
`⌊d/2⌋ ≤ dᵢ ≤ d` and `∑ dᵢ = (r-1)d`, some colorful partition of `{0, …, (r-1)(d+1)}` has
classes of sizes `dᵢ + 1`. -/
theorem exists_colorful (hr : 2 ≤ r) {d : ℕ} {dd : Fin r → ℕ}
    (hdd : ∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) (hsum : ∑ i, dd i = (r - 1) * d) :
    ∃ c : Fin ((r - 1) * (d + 1) + 1) → Fin r, Colorful r d c ∧
      ∀ i, #{k | c k = i} = dd i + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hs : 1 ≤ s := by omega
  simp only [Nat.add_sub_cancel] at hsum
  set m : Fin (s + 1) → ℕ := fun i => d - dd i with hm_def
  have hmsum : ∑ i, m i = d := by
    have h1 : ∑ i, (m i + dd i) = ∑ _i : Fin (s + 1), d :=
      Finset.sum_congr rfl fun i _ => by have := hdd i; simp only [m]; omega
    rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    have h2 : (s + 1) * d = s * d + d := by ring
    omega
  have hm2 : ∀ i, 2 * m i ≤ d + 1 := fun i => by
    have := hdd i
    simp only [m]
    omega
  obtain ⟨f, hf⟩ : ∃ f, 2 * m f ≤ d := by
    by_contra hc
    push Not at hc
    have h1 : ∑ _i : Fin (s + 1), (d + 1) ≤ ∑ i, 2 * m i :=
      Finset.sum_le_sum fun i _ => hc i
    rw [← Finset.mul_sum, hmsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h1
    have h2 : (s + 1) * (d + 1) = s * (d + 1) + d + 1 := by ring
    have h3 : 1 * (d + 1) ≤ s * (d + 1) := Nat.mul_le_mul_right _ hs
    omega
  obtain ⟨c, hc, hcount, -⟩ := exists_colorful_aux hs d m f hmsum hm2 hf
  refine ⟨c, hc, fun i => ?_⟩
  have h1 := hcount i
  have h2 := hdd i
  change #{q | c q = i} = dd i + 1
  simp only [m] at h1
  omega

/-- **Lowering lemma**: between pointwise bounds `L ≤ U` every total between `∑ L` and `∑ U` is
attained. -/
theorem exists_le_le_sum_eq {L U : Fin r → ℕ} (hLU : L ≤ U) {T : ℕ} (hL : ∑ i, L i ≤ T)
    (hU : T ≤ ∑ i, U i) : ∃ e : Fin r → ℕ, L ≤ e ∧ e ≤ U ∧ ∑ i, e i = T := by
  induction r generalizing T with
  | zero =>
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hU ⊢
    omega
  | succ r ih =>
    rw [Fin.sum_univ_succ] at hL hU
    have hsub : ∑ i : Fin r, L i.succ ≤ ∑ i : Fin r, U i.succ :=
      Finset.sum_le_sum fun i _ => hLU i.succ
    set x := max (L 0) (T - ∑ i : Fin r, U i.succ) with hx
    have hx1 : L 0 ≤ x := le_max_left _ _
    have hx2 : T - ∑ i : Fin r, U i.succ ≤ x := le_max_right _ _
    have hx3 : x ≤ U 0 := max_le (hLU 0) (by omega)
    have hx4 : x = L 0 ∨ x = T - ∑ i : Fin r, U i.succ := by
      rcases le_total (L 0) (T - ∑ i : Fin r, U i.succ) with h | h
      · right; exact max_eq_right h
      · left; exact max_eq_left h
    obtain ⟨e, he1, he2, he3⟩ := ih (L := fun i => L i.succ) (U := fun i => U i.succ)
      (fun i => hLU i.succ) (T := T - x) (by rcases hx4 with h | h <;> omega) (by omega)
    refine ⟨Fin.cons x e, fun i => ?_, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx1
      · simpa using he1 i
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx3
      · simpa using he2 i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [he3]
      rcases hx4 with h | h <;> omega

end AdmissiblePrescribable

end
