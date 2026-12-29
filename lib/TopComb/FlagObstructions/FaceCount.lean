module

public import TopComb.FlagObstructions.Alternating
public import TopComb.FaceNumbers.CohenMacaulay

/-!
# Faces in the top pure skeleton for odd cycles

For a cycle of length `2r+1`, every nonempty face in the top pure skeleton has a unique
starting vertex in step-two order. After this vertex the others are drawn from the following
`r−1` positions. This gives a negative third h-number for `r ≥ 3` and thus rules out the
Cohen–Macaulay property in Theorem 10 of arXiv:0810.0311.
-/

@[expose] public section

open Fin.NatCast
open Finset SimpleGraph PreAbstractSimplicialComplex TopComb.IndCx

namespace TopComb.FlagObstructions

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {n r : ℕ} [NeZero n]
  (e : cycleGraph n ↪g G)

/-- The first vertex of a face in the step-two order belongs to the face. -/
theorem exists_start (hn : 3 ≤ n) (hr : n = 2*r+1)
    {s : Finset V} (hs : s ∈ layer (onCycle e) r) :
    ∃ a : Fin n, e a ∈ s ∧ s ⊆ alternating e a r := by
  obtain ⟨hne,t,ht,hc,hsub⟩ := hs
  obtain ⟨b,rfl⟩ := alternating_odd e hn hr ht hc
  let P (i : ℕ) := i < r ∧ e (b + ((2*i : ℕ) : Fin n)) ∈ s
  have h : ∃ i, P i := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hsub hx)
    exact ⟨i,mem_range.mp hi,hx⟩
  have hi := Nat.find_spec h
  refine ⟨_,hi.2,fun x hx => ?_⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp (hsub hx)
  have hj' := mem_range.mp hj
  have hle := Nat.find_min' h (show P j from ⟨hj',hx⟩)
  refine mem_image.mpr ⟨j - Nat.find h,mem_range.mpr (by omega),?_⟩
  rw [add_assoc,← Nat.cast_add,← Nat.mul_add,Nat.add_sub_of_le hle]

private theorem overlap (hr : n = 2*r+1) {a b : Fin n}
    (ha : e a ∈ alternating e b r) (hb : e b ∈ alternating e a r) : b = a := by
  obtain ⟨i,hi,e₁⟩ := mem_image.mp ha
  obtain ⟨j,hj,e₂⟩ := mem_image.mp hb
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have h₁ := e.injective e₁
  have h₂ := e.injective e₂
  change b + ((2*i:ℕ) : Fin n) = a at h₁
  change a + ((2*j:ℕ) : Fin n) = b at h₂
  rw [← h₂,add_assoc,← Nat.cast_add] at h₁
  have he : ((2*j+2*i:ℕ) : Fin n) = 0 := add_left_cancel (h₁.trans (add_zero _).symm)
  have hh := congrArg Fin.val he
  rw [Fin.val_natCast,Fin.val_zero] at hh
  have hj0 : j = 0 := by
    rcases lt_or_ge (2*j + 2*i) n with hl|hl
    · rw [Nat.mod_eq_of_lt hl] at hh
      omega
    · rw [Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega : 2*j+2*i - n < n)] at hh
      omega
  simpa [hj0] using h₂.symm

omit [NeZero n] in
private theorem finite_layer (r : ℕ) : (layer (onCycle e) r).faces.Finite :=
  ((points e).powerset.finite_toSet).subset fun _ hs =>
    mem_coe.mpr (mem_powerset.mpr ((layer_le _ _ hs).2.1))

/-- Face numbers of the maximum-size layer of an odd cycle, for Theorem 10 of
arXiv:0810.0311. -/
theorem faceCount_odd (hn : 3 ≤ n) (hr : n = 2*r+1) (j : ℕ) :
    (layer (onCycle e) r).faceCount j = n * (r-1).choose j := by
  classical
  let C (a : Fin n) := (alternating e a r).erase (e a)
  let I := univ.sigma (fun a : Fin n => (C a).powersetCard j)
  let K := layer (onCycle e) r
  let L := (finite_layer e r).toFinset.filter (fun s => #s = j+1)
  have hL (s : Finset V) : s ∈ L ↔ s ∈ K ∧ #s = j+1 := by
    simp only [L,K,mem_filter,Set.Finite.mem_toFinset]
    rfl
  have hcard : #I = n * (r-1).choose j := by
    have hc (a : Fin n) : #(C a) = r-1 := by
      unfold C
      rw [card_erase_of_mem (mem_alternating e a (by omega : 0 < r)),
        card_alternating e a (by omega)]
    simp [I,card_sigma,card_powersetCard,hc]
  have hI {a : Fin n} {s : Finset V} :
      (⟨a,s⟩ : Σ _ : Fin n, Finset V) ∈ I ↔ s ⊆ alternating e a r ∧ e a ∉ s ∧ #s = j := by
    simp [I,C,subset_erase,and_assoc]
  rw [faceCount_eq_card_filter (finite_layer e r),← hcard]
  change #L = #I
  symm
  refine card_nbij (fun z => insert (e z.1) z.2) ?_ ?_ ?_
  · rintro ⟨a,s⟩ hs
    obtain ⟨hs,ha,hc⟩ := hI.mp hs
    refine (hL _).mpr ⟨⟨insert_nonempty _ _,alternating e a r,alternating_mem e a hn
      (by omega) (by omega),card_alternating _ _ (by omega),insert_subset
        (mem_alternating _ _ (by omega)) hs⟩,?_⟩
    rw [card_insert_of_notMem ha,hc]
  · rintro ⟨a,s⟩ hs ⟨b,t⟩ ht he
    obtain ⟨hs,ha,-⟩ := hI.mp hs
    obtain ⟨ht,hb,-⟩ := hI.mp ht
    change insert (e a) s = insert (e b) t at he
    have e₁ := insert_subset (mem_alternating e a (by omega : 0 < r)) hs
    have e₂ := insert_subset (mem_alternating e b (by omega : 0 < r)) ht
    have he' : b = a := overlap e hr
      (e₂ (he ▸ mem_insert_self _ _)) (e₁ (he.symm ▸ mem_insert_self _ _))
    subst b
    have h := congrArg (fun u : Finset V => u.erase (e a)) he
    simp only [erase_insert ha,erase_insert hb] at h
    subst t
    rfl
  · intro s hs
    obtain ⟨hs,hc⟩ := (hL _).mp hs
    obtain ⟨a,ha,he⟩ := exists_start e hn hr hs
    refine ⟨⟨a,s.erase (e a)⟩,hI.mpr ⟨(erase_subset _ _).trans he,notMem_erase _ _,?_⟩,
      insert_erase ha⟩
    rw [card_erase_of_mem ha,hc,Nat.add_sub_cancel]

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- The top pure skeleton of the independence complex of an odd cycle on at least
seven vertices is not Cohen–Macaulay over any nontrivial ring. -/
theorem not_cm_odd (hn : 7 ≤ n) (hr : n = 2*r+1) :
    ¬ IsCohenMacaulay R (layer (onCycle e) r) := by
  intro h
  have hn' : 3 ≤ n := by omega
  have hne : layer (onCycle e) r ≠ ⊥ := by
    have hs := alternating_mem e 0 hn' (by omega : 2*r ≤ n) (by omega)
    have hm : alternating e 0 r ∈ layer (onCycle e) r :=
      ⟨hs.1,_,hs,card_alternating _ _ (by omega),Subset.rfl⟩
    exact fun e => notMem_bot (e ▸ hm)
  have hp := FaceNumbers.hNumber_nonneg_of_isCohenMacaulay h
    (finite_layer e r) (layer_pure _ _) hne 3
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),hNumber_eq_sum (by omega : 3 ≤ r)] at hp
  norm_num [sum_range_succ,augFaceCount_zero,augFaceCount_succ,faceCount_odd e hn' hr,
    Nat.choose_one_right] at hp
  have hpos : 0 < (r.choose 3 : ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : 3 ≤ r)
  have hh : (r-2)*(r-1) = 2*(r-1).choose 2 := by
    simpa only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
      Nat.mul_one,Nat.factorial_two,Nat.sub_sub] using
      Nat.descFactorial_eq_factorial_mul_choose (r-1) 2
  have hmul := congrArg (fun a : ℕ => (n:ℤ) * a) hh
  push_cast at hmul
  linarith

end TopComb.FlagObstructions
