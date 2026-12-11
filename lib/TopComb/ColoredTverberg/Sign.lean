module

public import TopComb.ColoredTverberg.Orientation
public import TopComb.ColoredTverberg.Cells

@[expose] public section

/-!
# Signs for the BMZ deleted-product cycle

For each ordinary color, `bmzColorSign` is the signed sum of row permutations placing its
ordered vertices in the prescribed rows. On a rainbow cell containing the whole color class,
exactly one permutation contributes: its last value is the unique row missing that color.
This finite-sum definition extends the same sign to arbitrary tuples without choosing owners
for absent vertices.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

/-- The ordinary slots in a permutation of all `r` rows. -/
def bmzSlot (k : Fin (r - 1)) : Fin r := ⟨k.val, by have := k.isLt; omega⟩

@[simp] theorem bmzSlot_val (k : Fin (r - 1)) : (bmzSlot k).val = k.val := rfl

theorem bmzSlot_injective : Function.Injective (bmzSlot (r := r)) := by
  intro k l h
  exact Fin.ext (congrArg (fun i : Fin r => i.val) h)

/-- A row permutation places the ordered vertices of an ordinary color in their rows. -/
def BMZColorAssignment
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (c : Fin (d + 1))
    (β : Equiv.Perm (Fin r)) : Prop :=
  ∀ k : Fin (r - 1), bmzVertex r d c k ∈ μ (β (bmzSlot k))

/-- The signed row permutation of one ordinary color. -/
def bmzColorSign (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (c : Fin (d + 1)) : ℤ := by
  classical
  exact ∑ β : Equiv.Perm (Fin r),
    if BMZColorAssignment μ c β then (Equiv.Perm.sign β : ℤ) else 0

/-- The product of the ordinary color signs. -/
def chessSign (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : ℤ :=
  ∏ c : Fin (d + 1), bmzColorSign r d μ c

/-- The orientation coefficient of a BMZ top cell. -/
def bmzSign (r d : ℕ)
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : ℤ :=
  bmzOrientation μ * chessSign r d μ

/-- The common boundary coefficient at a cell missing the singleton-color vertex. -/
def bmzStarSign (r d : ℕ)
    (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) : ℤ :=
  (-1 : ℤ) ^ ((r - 1) * (d + 1)) * bmzSign r d τ

theorem bmzColorAssignment_tupAct (π β : Equiv.Perm (Fin r))
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (c : Fin (d + 1)) :
    BMZColorAssignment (tupAct π μ) c (π * β) ↔ BMZColorAssignment μ c β := by
  simp [BMZColorAssignment, tupAct_apply, Equiv.Perm.mul_apply]

/-- The chessboard orientation acquires one permutation sign for each ordinary color (S2). -/
theorem bmzColorSign_tupAct (π : Equiv.Perm (Fin r))
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (c : Fin (d + 1)) :
    bmzColorSign r d (tupAct π μ) c = (Equiv.Perm.sign π : ℤ) * bmzColorSign r d μ c := by
  classical
  unfold bmzColorSign
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun β => ?_
  change (Equiv.Perm.sign π : ℤ) *
    (if BMZColorAssignment μ c β then (Equiv.Perm.sign β : ℤ) else 0) =
    if BMZColorAssignment (tupAct π μ) c (π * β) then
      (Equiv.Perm.sign (π * β) : ℤ) else 0
  rw [bmzColorAssignment_tupAct]
  split_ifs <;> simp [Equiv.Perm.sign_mul]

theorem chessSign_tupAct (π : Equiv.Perm (Fin r))
    (μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) :
    chessSign r d (tupAct π μ) = (Equiv.Perm.sign π : ℤ) ^ (d + 1) * chessSign r d μ := by
  simp [chessSign, bmzColorSign_tupAct, prod_mul_distrib]

/-- The BMZ orientation has exactly the obstruction cochain twist (E1). -/
theorem bmzSign_tupAct (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hne : ∀ i, (μ i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) :
    bmzSign r d (tupAct π μ) = twist d π μ * bmzSign r d μ := by
  have hs : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [bmzSign, BMZOrientation.bmzOrientation_tupAct π hne hdisj, chessSign_tupAct,
    pow_succ, bmzSign, twist]
  calc
    _ = ((Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ)) *
      ((Equiv.Perm.sign π : ℤ) ^ d * blockSign (dims μ) π *
        (bmzOrientation μ * chessSign r d μ)) := by ring
    _ = _ := by rw [hs, one_mul]

theorem bmzStarSign_tupAct (π : Equiv.Perm (Fin r))
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hne : ∀ i, (τ i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (τ i) (τ j)) :
    bmzStarSign r d (tupAct π τ) = twist d π τ * bmzStarSign r d τ := by
  simp only [bmzStarSign, bmzSign_tupAct π hne hdisj]
  ring

theorem bmzColorSign_congr
    {μ ν : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))} (c : Fin (d + 1))
    (h : ∀ k i, bmzVertex r d c k ∈ μ i ↔ bmzVertex r d c k ∈ ν i) :
    bmzColorSign r d μ c = bmzColorSign r d ν c := by
  classical
  unfold bmzColorSign
  refine sum_congr rfl fun β _ => ?_
  have he : BMZColorAssignment μ c β ↔ BMZColorAssignment ν c β :=
    forall_congr' fun k => h k _
  rw [he]

theorem bmzColorSign_insert_other
    (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (j : Fin r)
    (u : Fin ((r - 1) * (d + 1) + 1)) (c : Fin (d + 1))
    (hc : bmzCol r d u ≠ c.castSucc) :
    bmzColorSign r d (insertAt τ j u) c = bmzColorSign r d τ c := by
  apply bmzColorSign_congr
  intro k i
  have hne : bmzVertex r d c k ≠ u := by
    intro h
    exact hc (h ▸ bmzCol_bmzVertex r d c k)
  by_cases hi : i = j
  · subst i; simp [insertAt, hne]
  · simp [insertAt, hi]

theorem chessSign_insert_last
    (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (j : Fin r) :
    chessSign r d (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) = chessSign r d τ := by
  unfold chessSign
  refine prod_congr rfl fun c _ => bmzColorSign_insert_other τ j _ c ?_
  rw [bmzCol_last]
  intro h
  have he := congrArg Fin.val h
  have hc := c.isLt
  simp only [Fin.val_last, Fin.val_castSucc] at he
  omega

/-- Each singleton-color coface has the same signed incidence (the termwise form of E3). -/
theorem bmzSign_insert_last_mul_incid
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hne : ∀ i, (τ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (τ i) (τ j))
    (hverts : cellVerts τ = univ.erase (Fin.last ((r - 1) * (d + 1)))) (j : Fin r) :
    bmzSign r d (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) *
      incid (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) j
        (Fin.last ((r - 1) * (d + 1))) = bmzStarSign r d τ := by
  have hu : ∀ i, Fin.last ((r - 1) * (d + 1)) ∉ τ i := by
    intro i hi
    have h := mem_cellVerts.mpr ⟨i, hi⟩
    rw [hverts] at h
    simp at h
  have hfilter : ∀ i, (τ i).filter (· < Fin.last ((r - 1) * (d + 1))) = τ i := by
    intro i
    apply filter_eq_self.2
    intro v hv
    exact lt_of_le_of_ne (Fin.le_last v) (fun he => hu i (he ▸ hv))
  have hsum : (∑ i, ((τ i).filter (· < Fin.last ((r - 1) * (d + 1)))).card) =
      (r - 1) * (d + 1) := by
    simp only [hfilter]
    rw [← card_biUnion (fun i _ k _ hik => hdisj i k hik), ← cellVerts, hverts]
    simp
  rw [bmzSign, chessSign_insert_last]
  calc
    _ = (bmzOrientation (insertAt τ j _) * incid (insertAt τ j _) j _) * chessSign r d τ :=
      by ring
    _ = (-1 : ℤ) ^ (invCount τ + wpos τ + (r - 1) * (d + 1)) * chessSign r d τ := by
      rw [show insertAt τ j _ = Function.update τ j (insert _ (τ j)) from rfl,
        BMZOrientation.insertion_mul_incid hne j _ hu, hsum]
    _ = _ := by simp only [bmzStarSign, bmzSign, bmzOrientation, pow_add]; ring

/-- The sum of singleton-color coface coefficients is `r` times the star coefficient (E3). -/
theorem sum_bmzSign_insert_last_mul_incid
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hne : ∀ i, (τ i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (τ i) (τ j))
    (hverts : cellVerts τ = univ.erase (Fin.last ((r - 1) * (d + 1)))) :
    (∑ j : Fin r, bmzSign r d (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) *
      incid (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) j
        (Fin.last ((r - 1) * (d + 1)))) = (r : ℤ) * bmzStarSign r d τ := by
  simp [bmzSign_insert_last_mul_incid hne hdisj hverts]

/-- A permutation is determined by its values on all ordinary slots. -/
theorem perm_eq_of_bmzSlot_eq (β γ : Equiv.Perm (Fin r))
    (h : ∀ k : Fin (r - 1), β (bmzSlot k) = γ (bmzSlot k)) : β = γ := by
  apply Equiv.ext
  intro x
  by_cases hx : x.val < r - 1
  · exact h ⟨x.val, hx⟩
  · let y : Fin r := β.symm (γ x)
    have hby : β y = γ x := by simp [y]
    have hy : ¬y.val < r - 1 := by
      intro hy
      have hk := h ⟨y.val, hy⟩
      change β y = γ y at hk
      have hyx := γ.injective (hk.symm.trans hby)
      exact hx (hyx ▸ hy)
    have hyx : y = x := Fin.ext (by have := x.isLt; have := y.isLt; omega)
    simpa only [hyx] using hby

/-- Disjoint rows admit at most one row permutation for a fixed ordinary color. -/
theorem bmzColorAssignment_unique
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) {c : Fin (d + 1)}
    {β γ : Equiv.Perm (Fin r)} (hβ : BMZColorAssignment μ c β)
    (hγ : BMZColorAssignment μ c γ) : β = γ := by
  apply perm_eq_of_bmzSlot_eq
  intro k
  by_contra hk
  exact disjoint_left.1 (hdisj _ _ hk) (hβ k) (hγ k)

/-- On a cell with a specified color-row assignment, the finite signed sum is its sign. -/
theorem bmzColorSign_eq_sign_of_assignment
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin r)} (hβ : BMZColorAssignment μ c β) :
    bmzColorSign r d μ c = (Equiv.Perm.sign β : ℤ) := by
  classical
  unfold bmzColorSign
  rw [sum_eq_single β]
  · simp [hβ]
  · intro γ _ hγ
    have hn : ¬BMZColorAssignment μ c γ :=
      fun ha => hγ (bmzColorAssignment_unique hdisj ha hβ)
    simp [hn]
  · simp

theorem bmzColorSign_mul_self_of_assignment
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin r)} (hβ : BMZColorAssignment μ c β) :
    bmzColorSign r d μ c * bmzColorSign r d μ c = 1 := by
  rw [bmzColorSign_eq_sign_of_assignment hdisj hβ]
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem chessSign_mul_self_of_assignments
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    (h : ∀ c, ∃ β, BMZColorAssignment μ c β) :
    chessSign r d μ * chessSign r d μ = 1 := by
  unfold chessSign
  rw [← prod_mul_distrib]
  have ht : ∀ c, bmzColorSign r d μ c * bmzColorSign r d μ c = 1 := by
    intro c
    obtain ⟨β, hβ⟩ := h c
    exact bmzColorSign_mul_self_of_assignment hdisj hβ
  simp only [ht, prod_const_one]

theorem bmzSign_mul_self_of_assignments
    {μ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    (h : ∀ c, ∃ β, BMZColorAssignment μ c β) :
    bmzSign r d μ * bmzSign r d μ = 1 := by
  calc
    _ = (bmzOrientation μ * bmzOrientation μ) *
      (chessSign r d μ * chessSign r d μ) := by unfold bmzSign; ring
    _ = 1 := by rw [bmzOrientation_mul_self, chessSign_mul_self_of_assignments hdisj h]; rfl

end TopComb
