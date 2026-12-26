module

public import TopComb.Subdivisions.TamariLattice
public import TopComb.Subdivisions.AtomJoins

/-!
# Order complexes and Möbius function of the Tamari lattice

* `independentCovers_tamari`: for triangulations `M ≤ N` no triangulation that covers `M` is below
  the join of other triangulations that cover `M`.
* `contractible_or_sphere_tamari`: **the theorem of Björner and Wachs**. The order complex of each
  nonempty open interval of the Tamari lattice is contractible or homotopy equivalent to a sphere.
* `mu_tamari`: the values of the Möbius function are `0`, `1` and `-1`.
* `nonempty_homotopyEquiv_sphere_tamari`, `mu_bot_top_tamari`: the proper part of the Tamari lattice
  of the triangulations of the `(m + 2)`-gon is homotopy equivalent to a sphere of dimension
  `m - 3`, and `μ(⊥, ⊤) = (-1) ^ (m - 1)`.

## References

* A. Björner, M. Wachs, *Shellable nonpure complexes and posets. II*.
-/

@[expose] public section

open Finset IncidenceAlgebra TopComb.Polytopes TauCeti.AbstractSimplicialComplex
open scoped ContinuousMap

namespace TopComb.Subdivisions

variable {m : ℕ} {M N K : Triangulation m}

theorem bracket_injective : Function.Injective (bracket (m := m)) := (bracketOrderIso m).injective

/-- A triangulation that covers `M` is given by the vertex at which its bracket vector differs from
that of `M`. -/
theorem exists_vertex_of_covBy (h : M ⋖ N) : ∃ b, b ≠ 0 ∧ bracket M b ≤ m ∧
    bracket M b < bracket N b ∧ bracket N b = bracket M (bracket M b) ∧
      ∀ i ≠ b, bracket N i = bracket M i := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, -, -, h1, h2, h3, h4⟩ :=
    IsUpFlip.exists_bracket (covBy_iff_isUpFlip.1 h)
  refine ⟨b, by omega, ?_, by omega, by rw [h1, h2, h3], h4⟩
  by_cases hb : b ≤ m
  · have := (bracket N).le hb
    omega
  · have h5 := (bracket M).eq_succ (not_le.1 hb)
    have h6 := (bracket N).eq_succ (not_le.1 hb)
    omega

/-- The largest bracket vector with the entry `c` at `b`. -/
def BracketVector.capped {b c : ℕ} (hb : b ≠ 0) (_hbc : b < c) (hc : c ≤ m) : BracketVector m where
  toFun i := if b ≤ i ∧ i < c then c else if i ≤ m then m + 1 else i + 1
  lt' i := by split_ifs <;> omega
  le' hi := by split_ifs <;> omega
  zero' := by split_ifs <;> omega
  eq' hi := by split_ifs <;> omega
  nested' hij hj := by split_ifs at * <;> omega

theorem BracketVector.le_capped {b c : ℕ} (hb : b ≠ 0) (hbc : b < c) (hc : c ≤ m) {r : BracketVector m}
    (hr : r b = c) : r ≤ capped hb hbc hc := by
  intro i
  change r i ≤ if b ≤ i ∧ i < c then c else if i ≤ m then m + 1 else i + 1
  split_ifs with h1 h2
  · rcases h1.1.eq_or_lt with rfl | h
    · exact hr.le
    · exact (r.nested h (hr ▸ h1.2)).trans hr.le
  · exact r.le h2
  · exact (r.eq_succ (not_le.1 h2)).le

variable [LocallyFiniteOrder (Triangulation m)]

/-- **The atoms of the intervals of the Tamari lattice are independent.** -/
theorem independentCovers_tamari (M N : Triangulation m) : IndependentCovers M N := by
  intro σ hσ a ha hle
  by_contra haσ
  obtain ⟨b, hb, hbm, hlt, hab, hai⟩ := exists_vertex_of_covBy (mem_covers.1 ha).1
  set c := bracket M b with hc
  let U := (BracketVector.capped hb ((bracket M).lt b) hbm).triangulation
  have hU (K : Triangulation m) (hK : bracket K b = c) : K ≤ U := by
    rw [← bracket_le_iff, bracket_triangulation]
    exact BracketVector.le_capped hb _ hbm hK
  have hJ : joinOver M σ ≤ U := joinOver_le_iff.2 ⟨hU M rfl, fun z hz => hU z ?_⟩
  · have h1 := bracket_le_iff.2 (hle.trans hJ) b
    rw [bracket_triangulation] at h1
    change bracket a b ≤ if b ≤ b ∧ b < c then c else _ at h1
    rw [ite_eq_left ⟨le_rfl, (bracket M).lt b⟩] at h1
    exact hlt.not_ge h1
  · obtain ⟨b', -, -, -, hzb, hzi⟩ := exists_vertex_of_covBy (mem_covers.1 (hσ hz)).1
    refine hzi b fun hbb => haσ ?_
    subst hbb
    have : z = a := bracket_injective (BracketVector.ext (funext fun i => by
      by_cases hi : i = b
      · rw [hi]; exact hzb.trans hab.symm
      · exact (hzi i hi).trans (hai i hi).symm))
    exact this ▸ hz

/-- **The theorem of Björner and Wachs on the Tamari lattice**: a nonempty open interval is
contractible or a sphere up to homotopy. -/
theorem contractible_or_sphere_tamari (h : M < N) (hne : ¬M ⋖ N) :
    ContractibleSpace (orderComplex (Set.Ioo M N)).Realization ∨
      ∃ n, Nonempty ((orderComplex (Set.Ioo M N)).Realization ≃ₕ Examples.Sphere n) := by
  by_cases hy : joinOver M (covers M N) = N
  · refine .inr ⟨#(covers M N) - 2, nonempty_homotopyEquiv_sphere_Ioo h
        (independentCovers_tamari M N) hy ?_⟩
    have h1 := (covers_nonempty h).card_pos
    have h2 : #(covers M N) ≠ 1 := fun h1 => by
      obtain ⟨a, ha⟩ := card_eq_one.1 h1
      have haN := mem_covers.1 (ha ▸ mem_singleton_self a : a ∈ covers M N)
      have : N ≤ a := hy.ge.trans (joinOver_le_iff.2 ⟨haN.1.le, fun b hb => by
        rw [ha, mem_singleton] at hb
        exact hb.le⟩)
      exact hne (le_antisymm haN.2 this ▸ haN.1)
    omega
  · exact .inl (contractibleSpace_Ioo h hy)

/-- **The Möbius function of the Tamari lattice** has the values `0`, `1` and `-1` only. -/
theorem mu_tamari [DecidableEq (Triangulation m)] (h : M ≤ N) :
    mu ℤ M N = 0 ∨ mu ℤ M N = 1 ∨ mu ℤ M N = -1 := by
  by_cases hy : joinOver M (covers M N) = N
  · rw [mu_eq_neg_one_pow h (independentCovers_tamari M N) hy]
    exact .inr (neg_one_pow_eq_or ℤ _)
  · exact .inl (mu_eq_zero h hy)

/-! ### The whole lattice -/

/-- The bracket vector of the triangulation that is obtained from the least triangulation by the
flip that changes the entry at `b`. -/
def BracketVector.atom {b : ℕ} (_hb : b ≠ 0) (hbm : b < m) : BracketVector m where
  toFun i := if i = 0 then m + 1 else if i = b then b + 2 else i + 1
  lt' i := by split_ifs <;> omega
  le' hi := by split_ifs <;> omega
  zero' := by simp
  eq' hi := by split_ifs <;> omega
  nested' hij hj := by split_ifs at * <;> omega

omit [LocallyFiniteOrder (Triangulation m)] in
theorem bracket_bot_apply {i : ℕ} (hi : i ≠ 0) : bracket (⊥ : Triangulation m) i = i + 1 := by
  have h : bracket (⊥ : Triangulation m) = ⊥ := map_bot (bracketOrderIso m)
  rw [h]
  change (if i = 0 then m + 1 else i + 1) = i + 1
  simp [hi]

omit [LocallyFiniteOrder (Triangulation m)] in
theorem bot_covBy_atom {b : ℕ} (hb : b ≠ 0) (hbm : b < m) :
    (⊥ : Triangulation m) ⋖ (BracketVector.atom hb hbm).triangulation := by
  have hval (i : ℕ) : bracket (BracketVector.atom hb hbm).triangulation i =
      if i = 0 then m + 1 else if i = b then b + 2 else i + 1 := by rw [bracket_triangulation]; rfl
  have h0 (K : Triangulation m) : bracket K 0 = m + 1 := (bracket K).zero
  refine ⟨lt_of_le_of_ne bot_le fun h => ?_, fun K hK hKa => ?_⟩
  · have h1 := hval b
    rw [← h, bracket_bot_apply hb, ite_eq_right hb, ite_eq_left rfl] at h1
    omega
  · have hle := bracket_le_iff.2 hKa.le
    by_cases hKb : bracket K b = b + 1
    · refine hK.not_ge (bracket_le_iff.1 fun i => ?_)
      by_cases hi : i = 0
      · rw [hi, h0, h0]
      rw [bracket_bot_apply hi]
      by_cases hib : i = b
      · rw [hib, hKb]
      · have := hle i
        rwa [hval, ite_eq_right hi, ite_eq_right hib] at this
    · refine hKa.not_ge (bracket_le_iff.1 fun i => ?_)
      rw [hval]
      split_ifs with h1 h2
      · rw [h1, h0]
      · have h3 : b < bracket K b := (bracket K).lt b
        have h4 : b + 2 ≤ bracket K b := by
          rcases Nat.lt_or_ge (bracket K b) (b + 2) with h | h
          · exact (hKb (by omega)).elim
          · exact h
        exact h2 ▸ h4
      · exact (bracket K).lt i

theorem card_covers_bot (m : ℕ) [LocallyFiniteOrder (Triangulation m)] :
    #(covers (⊥ : Triangulation m) ⊤) = m - 1 := by
  rw [← Nat.card_Ico 1 m]
  symm
  refine card_bij (fun b hb => (BracketVector.atom (b := b) (Nat.one_le_iff_ne_zero.1 (mem_Ico.1 hb).1)
    (mem_Ico.1 hb).2).triangulation) (fun b hb => mem_covers.2 ⟨bot_covBy_atom _ _, le_top⟩)
    (fun b hb b' hb' h => ?_) fun N hN => ?_
  · have h1 := congrArg (fun K : Triangulation m => bracket K b) h
    simp only [bracket_triangulation] at h1
    change (if b = 0 then m + 1 else if b = b then b + 2 else b + 1) =
      if b = 0 then m + 1 else if b = b' then b' + 2 else b + 1 at h1
    have := (mem_Ico.1 hb).1
    split_ifs at h1 <;> omega
  · obtain ⟨b, hb, hbm, -, hNb, hNi⟩ := exists_vertex_of_covBy (mem_covers.1 hN).1
    rw [bracket_bot_apply hb] at hbm hNb
    rw [bracket_bot_apply (Nat.succ_ne_zero b)] at hNb
    refine ⟨b, mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hb, by omega⟩, bracket_injective ?_⟩
    rw [bracket_triangulation]
    refine BracketVector.ext (funext fun i => ?_)
    change (if i = 0 then m + 1 else if i = b then b + 2 else i + 1) = bracket N i
    split_ifs with h1 h2
    · rw [h1, (bracket N).zero]
    · rw [h2, hNb]
    · rw [hNi i h2, bracket_bot_apply h1]

theorem joinOver_covers_bot (m : ℕ) [LocallyFiniteOrder (Triangulation m)] :
    joinOver (⊥ : Triangulation m) (covers ⊥ ⊤) = ⊤ := by
  refine top_unique (bracket_le_iff.1 fun i => ?_)
  set w := bracket (joinOver (⊥ : Triangulation m) (covers ⊥ ⊤))
  have hw (b : ℕ) (hb : b ≠ 0) (hbm : b < m) : b + 2 ≤ w b := by
    have h := bracket_le_iff.2 (le_joinOver_of_mem (x := ⊥)
      (mem_covers.2 ⟨bot_covBy_atom hb hbm, le_top⟩)) b
    rw [bracket_triangulation] at h
    change (if b = 0 then m + 1 else if b = b then b + 2 else b + 1) ≤ w b at h
    simpa [hb] using h
  by_cases hi : i ≤ m
  · refine ((bracket ⊤).le hi).trans ?_
    by_contra H
    have h1 := w.lt i
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [w.zero] at H
      exact H le_rfl
    have h2 := hw (w i - 1) (by omega) (by omega)
    rcases Nat.lt_or_ge i (w i - 1) with h | h
    · have := w.nested h (by omega)
      omega
    · have h3 : w i - 1 = i := by omega
      rw [h3] at h2
      omega
  · rw [(bracket ⊤).eq_succ (not_le.1 hi), w.eq_succ (not_le.1 hi)]

/-- **The proper part of the Tamari lattice is a sphere up to homotopy**: for the triangulations of
the `(n + 5)`-gon the dimension of the sphere is `n`. -/
theorem nonempty_homotopyEquiv_sphere_tamari (n : ℕ) [LocallyFiniteOrder (Triangulation (n + 3))] :
    Nonempty ((orderComplex (Set.Ioo (⊥ : Triangulation (n + 3)) ⊤)).Realization ≃ₕ
      Examples.Sphere n) := by
  have hc := card_covers_bot (n + 3)
  refine nonempty_homotopyEquiv_sphere_Ioo ?_ (independentCovers_tamari _ _) (joinOver_covers_bot _)
      (by omega)
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #(covers (⊥ : Triangulation (n + 3)) ⊤))
  exact (mem_covers.1 ha).1.lt.trans_le le_top

/-- **The Möbius number of the Tamari lattice** of the triangulations of the `(m + 2)`-gon is
`(-1) ^ (m - 1)`. -/
theorem mu_bot_top_tamari (m : ℕ) [LocallyFiniteOrder (Triangulation m)] [DecidableEq
    (Triangulation m)] :
    mu ℤ (⊥ : Triangulation m) ⊤ = (-1) ^ (m - 1) := by
  rw [mu_eq_neg_one_pow bot_le (independentCovers_tamari _ _) (joinOver_covers_bot m), card_covers_bot]

end TopComb.Subdivisions
