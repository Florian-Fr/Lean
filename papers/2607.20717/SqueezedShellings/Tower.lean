module

public import SqueezedShellings.BallOrder

/-!
# Iterating the recursion

Notation 4.9 of arXiv:2607.20717. The length of the tuples is written as `t = s + j`.

* `SqueezedShellings.towerTuple j a`, `SqueezedShellings.towerAntichain j I a`: the tuple of the
  set `F^j` and the antichain `I^j` that arise when the step of Condition 4 of Definition 4.7 is
  applied `j` times.
* `SqueezedShellings.notation_4_9`: the formulas `F^j = φ_{a_{2j}}(F_{[2j+1, 2t]})` and
  `I^j = φ_{a_{2j}}(I(F_{[1, 2j]}))`.
-/

@[expose] public section

open Finset TopComb TopComb.Squeezed

namespace SqueezedShellings

variable {s t : ℕ}

/-- The tuple of the set `F^j`: `F^0 = F` and `F^{j+1} = (F^j)'`, where the prime denotes the
operation in Condition 4 of Definition 4.7. -/
def towerTuple : ∀ j : ℕ, (Fin (s + j) → ℕ) → Fin s → ℕ
  | 0, a => a
  | j + 1, a => towerTuple j (shiftTail (t := s + j) a)

/-- The antichain `I^j` of `B^j = B(I^j) ∖ B(J^j)`: `I^0 = I`, and the step from `j` to `j + 1`
replaces an antichain `I` by `φ_{k+1}(I({k, k + 1}))`, where `k` is the minimum of `F^j`. -/
noncomputable def towerAntichain : ∀ j : ℕ, Finset (Fin (s + j) → ℕ) → (Fin (s + j) → ℕ) →
    Finset (Fin s → ℕ)
  | 0, I, _ => I
  | j + 1, I, a => towerAntichain j (next (t := s + j) (a 0) I) (shiftTail (t := s + j) a)

/-- The vertex `a_{2j}` is the second element of the pair with the number `j`. -/
theorem lastVtx_succ {a : Fin t → ℕ} (ha : IsSpaced a) (p : Fin t) :
    lastVtx (p + 1) a = a p + 1 := by
  refine le_antisymm (Finset.sup_le fun x hx => ?_)
    (Finset.le_sup (f := id) (mem_pre.2 ⟨p, Nat.lt_succ_self _, .inr rfl⟩))
  obtain ⟨q, hq, h⟩ := mem_pre.1 hx
  have := ha.add_le (Fin.le_def.2 (Nat.lt_succ_iff.1 hq))
  change x ≤ _
  omega

theorem lastVtx_zero (a : Fin t → ℕ) : lastVtx 0 a = 0 := by
  rw [lastVtx, show pre 0 a = ∅ from eq_empty_of_forall_notMem fun v hv => by
    obtain ⟨q, hq, -⟩ := mem_pre.1 hv
    exact absurd hq (Nat.not_lt_zero _)]
  rfl

theorem lastVtx_shiftTail {j : ℕ} {a : Fin (s + j + 1) → ℕ} (ha : IsSpaced a)
    (hs : IsSpaced (shiftTail a)) :
    lastVtx (j + 1) a = lastVtx j (shiftTail a) + (a 0 + 1) := by
  cases j with
  | zero => rw [lastVtx_zero, Nat.zero_add (a 0 + 1)]; exact lastVtx_succ ha 0
  | succ j =>
    have h1 := lastVtx_succ hs ⟨j, by omega⟩
    have h2 := lastVtx_succ ha ⟨j + 1, by omega⟩
    have h3 := shiftTail_apply ha ⟨j, by omega⟩
    simp only at h1 h2
    rw [h1, h2, ← show a (Fin.succ ⟨j, by omega⟩) = a ⟨j + 1, by omega⟩ from rfl, ← h3]
    omega

theorem isAdmissible_shiftTail {a : Fin (t + 1) → ℕ} (ha : IsAdmissible a) :
    IsAdmissible (shiftTail a) := by
  rw [← consShift_shiftTail ha.isSpaced] at ha
  exact (isAdmissible_consShift_iff.1 ha).2

theorem towerTuple_eq (j : ℕ) {a : Fin (s + j) → ℕ} (ha : IsAdmissible a) :
    towerTuple j a = fun q => tailFrom j a q - lastVtx j a := by
  induction j with
  | zero => rw [lastVtx_zero]; rfl
  | succ j ih =>
    have hs := isAdmissible_shiftTail (t := s + j) ha
    rw [towerTuple, ih hs, lastVtx_shiftTail ha.isSpaced hs.isSpaced]
    funext q
    have h1 : tailFrom (j + 1) a q = a (Fin.succ (q.addNat j)) := rfl
    rw [h1, ← shiftTail_apply ha.isSpaced]
    change shiftTail a (q.addNat j) - _ = _
    omega

/-- The initial set of `I^j`. -/
theorem mem_ideal_towerAntichain (j : ℕ) {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
    (ha : IsAdmissible a) {c : Fin s → ℕ} : c ∈ ideal (towerAntichain j I a) ↔
      IsAdmissible c ∧ glue j a (fun q => c q + lastVtx j a) ∈ ideal I := by
  induction j with
  | zero =>
    have h : glue 0 a (fun q => c q + lastVtx 0 a) = c := funext fun q => by
      rw [glue, dite_eq_right (Nat.not_lt_zero _), lastVtx_zero]
      rfl
    rw [h, towerAntichain]
    exact ⟨fun h => ⟨(isInitialSet_ideal I).isAdmissible c h, h⟩, And.right⟩
  | succ j ih =>
    have hs := isAdmissible_shiftTail (t := s + j) ha
    rw [towerAntichain, ih hs, ideal_next, mem_slice_iff fun a ha =>
      ((isInitialSet_ideal I).isAdmissible a ha).isSpaced]
    refine and_congr_right fun _ => ?_
    have h : consShift (a 0) (glue j (shiftTail a) fun q => c q + lastVtx j (shiftTail a)) =
        glue (j + 1) a fun q => c q + lastVtx (j + 1) a := by
      funext q
      cases q using Fin.cases with
      | zero => exact (glue_of_lt (j := j + 1) a _ (Nat.succ_pos j)).symm
      | succ q =>
        rw [consShift_succ, lastVtx_shiftTail ha.isSpaced hs.isSpaced, glue, glue]
        by_cases hq : (q : ℕ) < j
        · rw [dite_eq_left hq, dite_eq_left (by rw [Fin.val_succ]; omega),
            shiftTail_apply ha.isSpaced]
        · rw [dite_eq_right hq, dite_eq_right (by rw [Fin.val_succ]; omega), Nat.add_assoc]
          exact congrArg (c · + _) (Fin.ext (by simp only [Fin.val_succ]; omega))
    rw [h]

/-- Antichains of admissible tuples are determined by their initial sets. -/
theorem eq_of_ideal_eq {A B : Finset (Fin t → ℕ)}
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin t → ℕ)))
    (hB : IsAntichain (· ≤ ·) (B : Set (Fin t → ℕ)))
    (hA' : ∀ a ∈ A, IsAdmissible a) (hB' : ∀ b ∈ B, IsAdmissible b) (h : ideal A = ideal B) :
    A = B := by
  have key : ∀ {A B : Finset (Fin t → ℕ)}, IsAntichain (· ≤ ·) (A : Set (Fin t → ℕ)) →
      (∀ a ∈ A, IsAdmissible a) → (∀ b ∈ B, IsAdmissible b) → ideal A = ideal B → A ⊆ B := by
    intro A B hA hA' hB' h a ha
    obtain ⟨-, b, hb, hab⟩ := mem_ideal.1 (h ▸ mem_ideal.2 ⟨hA' a ha, a, ha, le_rfl⟩ : a ∈ ideal B)
    obtain ⟨-, c, hc, hbc⟩ := mem_ideal.1 (h ▸ mem_ideal.2 ⟨hB' b hb, b, hb, le_rfl⟩ : b ∈ ideal A)
    obtain rfl := hA.eq (mem_coe.2 ha) (mem_coe.2 hc) (hab.trans hbc)
    rwa [le_antisymm hab hbc]
  exact (key hA hA' hB' h).antisymm (key hB hB' hA' h.symm)

theorem isAdmissible_of_mem_phi {k : ℕ} {A : Finset (Fin t → ℕ)} (hA : ∀ a ∈ A, IsAdmissible a) :
    ∀ a ∈ phi k A, IsAdmissible a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
  obtain ⟨hx, hx1⟩ := mem_filter.1 hx
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have := (hA x hx).isSpaced i j hij
    have := hx1 i
    omega
  · have := hx1 i
    omega

theorem isAdmissible_of_mem_restrict {M : Finset ℕ} {I : Finset (Fin t → ℕ)} :
    ∀ c ∈ restrict s M I, IsAdmissible c := fun _ hc => (mem_restrict.1 hc).prop.1

theorem isAntichain_towerAntichain (j : ℕ) {I : Finset (Fin (s + j) → ℕ)} (a : Fin (s + j) → ℕ)
    (hI : IsAntichain (· ≤ ·) (I : Set (Fin (s + j) → ℕ))) (hI' : ∀ x ∈ I, IsAdmissible x) :
    IsAntichain (· ≤ ·) (towerAntichain j I a : Set (Fin s → ℕ)) ∧
      ∀ x ∈ towerAntichain j I a, IsAdmissible x := by
  induction j with
  | zero => exact ⟨hI, hI'⟩
  | succ j ih =>
    exact ih (I := next (t := s + j) (a 0) I) _ (isAntichain_phi (isAntichain_restrict _ _ _) _)
      (isAdmissible_of_mem_phi isAdmissible_of_mem_restrict)

/-- **The formulas in Notation 4.9.** Let `I` be an antichain of `𝓕^{[1,n]}_{2t}` and let `F` be an
element of `𝓕^{[1,n]}_{2t}`, `t = s + j`. Then `F^j = φ_{a_{2j}}(F_{[2j+1, 2t]})` and
`I^j = φ_{a_{2j}}(I(F_{[1, 2j]}))`. -/
theorem notation_4_9 {n j : ℕ} {I : Finset (Fin (s + j) → ℕ)} {a : Fin (s + j) → ℕ}
    (hI : I ⊆ family n (s + j)) (hanti : IsAntichain (· ≤ ·) (I : Set (Fin (s + j) → ℕ)))
    (ha : a ∈ family n (s + j)) :
    (towerTuple j a = fun q => tailFrom j a q - lastVtx j a) ∧
      towerAntichain j I a = phi (lastVtx j a) (restrict s (pre j a) I) := by
  have hadm := (mem_family.1 ha).1
  refine ⟨towerTuple_eq j hadm, ?_⟩
  obtain ⟨h1, h2⟩ := isAntichain_towerAntichain j a hanti fun x hx => (mem_family.1 (hI hx)).1
  refine eq_of_ideal_eq h1 (isAntichain_phi (isAntichain_restrict _ _ _) _) h2
    (isAdmissible_of_mem_phi isAdmissible_of_mem_restrict) (Finset.ext fun c => ?_)
  rw [mem_ideal_towerAntichain j hadm, mem_ideal_phi]
  refine and_congr_right fun hc => (mem_ideal_restrict_iff hadm (isAdmissible_add hc _)
    fun q => ?_).symm
  have := hc.one_le q
  omega

end SqueezedShellings
