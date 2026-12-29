module

public import TopComb.FlagPseudomanifolds.Opposite

/-! # Counting faces over a given face

C. A. Athanasiadis, arXiv:0807.4369.
-/

@[expose] public section
noncomputable section
namespace TopComb.FlagPseudomanifolds

open Finset PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex
open scoped Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {n d : ℕ} {T S : Finset ι}

/-- Faces with `m` vertices containing `S`. -/
def supers (K : PreAbstractSimplicialComplex ι) (S : Finset ι) (m : ℕ) :=
  univ.filter fun T => (T = ∅ ∨ T ∈ K) ∧ S ⊆ T ∧ #T = m

theorem mem_supers {m : ℕ} : T ∈ supers K S m ↔
    (T = ∅ ∨ T ∈ K) ∧ S ⊆ T ∧ #T = m := by simp [supers]

theorem mem_supers_pos {m : ℕ} (hm : 0 < m) :
    T ∈ supers K S m ↔ T ∈ K ∧ S ⊆ T ∧ #T = m := by
  rw [mem_supers]
  exact ⟨fun h => ⟨h.1.resolve_left (by rintro rfl; have := h.2.2; simp at this; omega),h.2⟩,
    fun h => ⟨Or.inr h.1,h.2⟩⟩

theorem supers_count (K : PreAbstractSimplicialComplex ι) (S : Finset ι) (m : ℕ) :
    ∑ x ∈ more K S, #(supers K (insert x S) m) = #(supers K S m) * (m - #S) := by
  have he (x) : supers K (insert x S) m = (supers K S m).filter (x ∈ ·) := by
    ext T
    simp only [mem_supers,mem_filter,insert_subset_iff]
    tauto
  simp_rw [he,card_filter]
  rw [sum_comm]
  have h (T) (ht : T ∈ supers K S m) : (more K S).filter (· ∈ T) = T \ S := by
    obtain ⟨ht,hst,_⟩ := mem_supers.mp ht
    ext x
    simp only [mem_filter,mem_more,mem_sdiff]
    refine ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,?_⟩,h.1⟩⟩
    exact down (ht.resolve_left fun he => (notMem_empty x) (he ▸ h.1))
      (insert_subset h.1 hst) (insert_nonempty _ _)
  simp_rw [← card_filter]
  exact sum_const_nat fun T ht => by
    rw [h T ht,card_sdiff_of_subset (mem_supers.mp ht).2.1,(mem_supers.mp ht).2.2]

theorem supers_lower (h : ClosedFlag K d) (hs : S = ∅ ∨ S ∈ K)
    {m p : ℕ} (he : #S + p = m) (hm : m ≤ d) :
    2^p * (d-#S).choose p ≤ #(supers K S m) := by
  induction p generalizing S with
  | zero =>
    have hs' : S ∈ supers K S m := mem_supers.mpr ⟨hs,Subset.rfl,by omega⟩
    simpa using card_pos.mpr (show (supers K S m).Nonempty from ⟨S,hs'⟩)
  | succ p ih =>
    let a := d-#S-1
    have hd : d-#S = a+1 := by unfold a; omega
    have hmore := more_lower h hs
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos p)
    calc
      _ = 2 * (d-#S) * (2^p * a.choose p) := by
        rw [hd,pow_succ,mul_assoc,← Nat.add_one_mul_choose_eq]
        ring
      _ ≤ #(more K S) * (2^p * a.choose p) := Nat.mul_le_mul_right _ hmore
      _ ≤ ∑ x ∈ more K S, #(supers K (insert x S) m) := by
        rw [← smul_eq_mul,← sum_const]
        refine sum_le_sum fun x hx => ?_
        obtain ⟨hx,hx'⟩ := mem_more.mp hx
        have hi := ih (Or.inr hx') (by rw [card_insert_of_notMem hx]; omega)
        rwa [card_insert_of_notMem hx,← Nat.sub_sub] at hi
      _ = _ := by rw [supers_count,show m - #S = p+1 by omega]

/-- Proposition 2.2, including the empty face. -/
theorem face_count (h : ClosedFlag K d) {i : ℕ} (hi : i ≤ d) :
    2^i * d.choose i ≤ #(supers K ∅ i) := by
  simpa using supers_lower h (S := ∅) (.inl rfl) (p := i) (by simp) hi

private theorem choose_lower (p q : ℕ) : q+1 ≤ (p+1+q).choose (p+1) := by
  induction p with
  | zero => simp [add_comm]
  | succ p ih =>
    rw [Nat.succ_add,Nat.choose_succ_succ]
    omega

theorem incidence_lower (h : ClosedFlag K d) (hs : S = ∅ ∨ S ∈ K)
    {m : ℕ} (hlt : #S < m) (hm : m ≤ d) :
    2*(m-#S)*(d-m+1) ≤ #(supers K S m) := by
  let p := m - #S - 1
  have hp : m - #S = p+1 := by unfold p; omega
  apply le_trans _ (supers_lower h hs (p := p+1) (m := m) (by omega) hm)
  apply Nat.mul_le_mul
  · rw [hp,pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := p)))
  · rw [show d-#S = p+1+(d-m) by omega]
    exact choose_lower p _

end TopComb.FlagPseudomanifolds
