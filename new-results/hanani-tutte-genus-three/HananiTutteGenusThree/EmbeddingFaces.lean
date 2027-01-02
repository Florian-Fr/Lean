import HananiTutteGenusThree.RotationOperations

/-!
# Face cycles under edge deletion: splitting and the colour walk

Start of milestone M2 of the proof of `EmbeddingRotationPrinciple` (see `EmbeddingReduction`).
A rotation state is a pair of permutations `σ` (rotation) and `α` (reversal) of the darts; its
faces are the cycles of `σ * α`. Deleting the edge with darts `a, b = α a` replaces the face
permutation `φ = σ * α` by `isolatePair (φ * swap a b) a b`.

* `not_sameCycle_mul_swap`, `cycleCard_mul_swap_of_sameCycle`: multiplying a permutation by the
  transposition of two different points of one cycle splits this cycle into two, one through
  each point. (The opposite case, merging, is `cycleCard_swap_merge`.)
* `sameCycle_of_colour`: **the colour walk.** If a colouring of the points is invariant under
  `φ` except at `a` and `b`, and `φ` changes the colour at `a`, then `a` and `b` lie in one cycle
  of `φ`. Applied to the face permutation and a colouring of the darts by components, it says
  that the two darts of an edge joining two colour classes lie on one face.
* `delete_faces_of_sameCycle`: deleting a non-loop edge whose two darts lie on one face, with
  both ends of degree at least two, adds exactly one face.
-/

namespace HananiTutteGenusThree.Embedding

open Equiv Equiv.Perm HananiTutteGenusThree.RotationMinor

set_option linter.unusedSectionVars false

variable {D : Type} [Finite D] [DecidableEq D]

/-! ### Splitting a cycle by a transposition -/

/-- If `a ≠ b` lie in one cycle of `p`, then they lie in different cycles of `p * swap a b`:
the points `p b, p² b, …, a` form a set that is invariant under `p * swap a b` and does not
contain `b`. -/
theorem not_sameCycle_mul_swap {p : Perm D} {a b : D} (hab : a ≠ b) (h : p.SameCycle a b) :
    ¬(p * swap a b).SameCycle a b := by
  classical
  have hex : ∃ n : ℕ, (p ^ n) (p b) = a :=
    (sameCycle_apply_left.2 h.symm).exists_nat_pow_eq
  let m := Nat.find hex
  have hm : (p ^ m) (p b) = a := Nat.find_spec hex
  have hmin : ∀ j < m, (p ^ j) (p b) ≠ a := fun j hj => Nat.find_min hex hj
  -- `b` is not among the points `p^j (p b)`, `j ≤ m`.
  have hnb : ∀ j ≤ m, (p ^ j) (p b) ≠ b := by
    intro j hj hjb
    have hper : ∀ i : ℕ, (p ^ (i * (j + 1))) (p b) = p b := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep : (p ^ (j + 1)) (p b) = p b := by
          rw [pow_succ', Perm.mul_apply, hjb]
        rw [Nat.succ_mul, pow_add, Perm.mul_apply, hstep, ih]
    have hmod : (p ^ (m % (j + 1))) (p b) = a := by
      have hsplit : (p ^ m) (p b) = (p ^ (m % (j + 1) + (m / (j + 1)) * (j + 1))) (p b) := by
        rw [Nat.mod_add_div' m (j + 1)]
      rw [← hm, hsplit, pow_add, Perm.mul_apply, hper]
    have hlt : m % (j + 1) < m := by
      have h1 : m % (j + 1) < j + 1 := Nat.mod_lt _ (Nat.succ_pos _)
      rcases Nat.lt_or_ge j m with hjm | hjm
      · omega
      · have hjm' : j = m := le_antisymm hj hjm
        subst hjm'
        exact absurd (hm.symm.trans hjb) hab
    exact hmin _ hlt hmod
  let T : Set D := {x | ∃ j ≤ m, (p ^ j) (p b) = x}
  have haT : a ∈ T := ⟨m, le_rfl, hm⟩
  have hbT : b ∉ T := fun ⟨j, hj, hjb⟩ => hnb j hj hjb
  have hinv : ∀ x ∈ T, (p * swap a b) x ∈ T := by
    rintro x ⟨j, hj, rfl⟩
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have hxa := hmin j hjm
      have hxb := hnb j hj
      refine ⟨j + 1, hjm, ?_⟩
      rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb, pow_succ', Perm.mul_apply]
    · have hjm' : j = m := le_antisymm hj hjm
      subst hjm'
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [hm, Perm.mul_apply, swap_apply_left, pow_zero, one_apply]
  have hpow : ∀ n : ℕ, ((p * swap a b) ^ n) a ∈ T := by
    intro n
    induction n with
    | zero => simpa using haT
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hinv _ ih
  intro hq
  obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
  exact hbT (hn ▸ hpow n)

/-- **Splitting.** Multiplying by the transposition of two different points of one cycle adds a
cycle. -/
theorem cycleCard_mul_swap_of_sameCycle {p : Perm D} {a b : D} (hab : a ≠ b)
    (h : p.SameCycle a b) : cycleCard (p * swap a b) = cycleCard p + 1 := by
  have hm := cycleCard_swap_merge (p * swap a b) a b (not_sameCycle_mul_swap hab h)
  rw [mul_assoc, swap_mul_self, mul_one] at hm
  omega

/-! ### The colour walk -/

/-- **The colour walk.** Let a colouring `κ` be invariant under `φ` at every point other than
`a` and `b`, and let `φ` change the colour at `a`. Then `a` and `b` lie in one cycle of `φ`:
walking from `φ a` along the cycle back to `a`, the colour can only change at `b`. -/
theorem sameCycle_of_colour {C : Type} (φ : Perm D) (κ : D → C) {a b : D}
    (hinv : ∀ x, x ≠ a → x ≠ b → κ (φ x) = κ x) (hch : κ (φ a) ≠ κ a) : φ.SameCycle a b := by
  classical
  by_contra hnot
  have hex : ∃ n : ℕ, (φ ^ n) (φ a) = a :=
    (sameCycle_apply_left.2 (SameCycle.refl φ a)).exists_nat_pow_eq
  let m := Nat.find hex
  have hm : (φ ^ m) (φ a) = a := Nat.find_spec hex
  have hmin : ∀ j < m, (φ ^ j) (φ a) ≠ a := fun j hj => Nat.find_min hex hj
  have hnb : ∀ j : ℕ, (φ ^ j) (φ a) ≠ b := by
    intro j hj
    apply hnot
    refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ, Perm.mul_apply, hj]
  have hcol : ∀ j ≤ m, κ ((φ ^ j) (φ a)) = κ (φ a) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, hinv _ (hmin j (by omega)) (hnb j), ih (by omega)]
  exact hch (by rw [← hcol m le_rfl, hm])

/-! ### Deleting an edge whose darts lie on one face -/

/-- Deleting a non-loop edge `{a, b}` (`α a = b`) whose two darts lie in one face cycle, when
neither end is a leaf, adds one face: the face permutation gains the two fixed points `a, b` and
one more cycle. -/
theorem delete_faces_of_sameCycle (σ α : Perm D) (a b : D) (hab : a ≠ b)
    (hdiff : ¬σ.SameCycle a b) (ha : α a = b) (hb : α b = a) (hsa : σ a ≠ a) (hsb : σ b ≠ b)
    (hface : (σ * α).SameCycle a b) :
    cycleCard (deleteVert σ a b * removeRev α a b) = cycleCard (σ * α) + 3 := by
  have hno : ¬(σ a = b ∧ σ b = a) := fun h =>
    hdiff (h.1 ▸ sameCycle_apply_right.2 (SameCycle.refl σ a))
  have ⟨hfa, hfb⟩ := removeRev_fixed α a b ha hb
  rw [deleteVert, isolatePair_mul _ _ _ _ hfa hfb]
  have hqa : (σ * removeRev α a b) a = σ a := by rw [Perm.mul_apply, hfa]
  have hqb : (σ * removeRev α a b) b = σ b := by rw [Perm.mul_apply, hfb]
  rw [isolatePair_cycleCard hab (hqa ▸ hsa) (hqb ▸ hsb) (by simpa only [hqa, hqb] using hno)]
  rw [removeRev, ← mul_assoc, cycleCard_mul_swap_of_sameCycle hab hface]

/-- Deleting a non-loop edge whose two darts lie in different face cycles, when neither end is
a leaf, removes one face (the two face cycles merge). -/
theorem delete_faces_of_not_sameCycle (σ α : Perm D) (a b : D) (hab : a ≠ b)
    (hdiff : ¬σ.SameCycle a b) (ha : α a = b) (hb : α b = a) (hsa : σ a ≠ a) (hsb : σ b ≠ b)
    (hface : ¬(σ * α).SameCycle a b) :
    cycleCard (deleteVert σ a b * removeRev α a b) + 1 = cycleCard (σ * α) + 2 := by
  have hno : ¬(σ a = b ∧ σ b = a) := fun h =>
    hdiff (h.1 ▸ sameCycle_apply_right.2 (SameCycle.refl σ a))
  have ⟨hfa, hfb⟩ := removeRev_fixed α a b ha hb
  rw [deleteVert, isolatePair_mul _ _ _ _ hfa hfb]
  have hqa : (σ * removeRev α a b) a = σ a := by rw [Perm.mul_apply, hfa]
  have hqb : (σ * removeRev α a b) b = σ b := by rw [Perm.mul_apply, hfb]
  rw [isolatePair_cycleCard hab (hqa ▸ hsa) (hqb ▸ hsb) (by simpa only [hqa, hqb] using hno)]
  have hm := cycleCard_swap_merge (σ * α) a b hface
  rw [removeRev, ← mul_assoc]
  omega

end HananiTutteGenusThree.Embedding
