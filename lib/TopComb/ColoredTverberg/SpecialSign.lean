module

public import TopComb.ColoredTverberg.GeneralPosition
public import TopComb.ColoredTverberg.Sign
public import TopComb.ColoredTverberg.Owner

@[expose] public section

/-!
# The constant signed coefficient on special BMZ cells

Between two ordinary factors the inversions split into a fixed number from distinct colors
and the inversions of each color's row permutation. The latter cancel the chessboard sign.
The remaining sign is an explicit power of `-1`.
-/

noncomputable section

open Finset

namespace TopComb

/-- The part of the inversion count contributed by distinct ordinary colors. -/
def bmzCrossConstant (r d : ℕ) : ℕ :=
  ∑ i : Fin (r - 1), ∑ j : Fin (r - 1),
    if i < j then ∑ c : Fin (d + 1), c.val else 0

/-- The common signed coefficient of a special cell. Its finite-sum exponent avoids any
choice of orientation conventions beyond the library's existing product orientation. -/
def bmzKappa (r d : ℕ) : ℤ :=
  (-1) ^ (bmzCrossConstant r d + ∑ i : Fin (r - 1), i.val * d)

theorem bmzKappa_mul_self (r d : ℕ) : bmzKappa r d * bmzKappa r d = 1 := by
  simp [bmzKappa, ← mul_pow]

theorem bmzKappa_eq_one_or_neg_one (r d : ℕ) : bmzKappa r d = 1 ∨ bmzKappa r d = -1 :=
  Int.eq_one_or_neg_one_of_mul_eq_one (bmzKappa_mul_self r d)

namespace BMZSpecialSign

variable {m d : ℕ}
variable {μ : Fin (m + 1) → Finset (Fin (m * (d + 1) + 1))}

theorem row_eq_image (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) (i : Fin m) :
    μ i.castSucc = univ.image (bmzCellVertex h hlast (Fin.castSucc_ne_last i)) := by
  ext v
  constructor
  · intro hv
    obtain ⟨c, hc⟩ := exists_bmzCellVertex_eq hr h hlast (Fin.castSucc_ne_last i) hv
    exact mem_image.mpr ⟨c, mem_univ _, hc⟩
  · rintro hv
    obtain ⟨c, _, rfl⟩ := mem_image.mp hv
    exact bmzCellVertex_mem h hlast (Fin.castSucc_ne_last i) c

theorem crossInv_images {a b N : ℕ} (u : Fin a → Fin (N + 1))
    (v : Fin b → Fin (N + 1)) (hu : Function.Injective u) (hv : Function.Injective v) :
    crossInv (univ.image u) (univ.image v) =
      ∑ i, ∑ j, if v j < u i then 1 else 0 := by
  unfold crossInv
  rw [sum_image (fun i _ j _ hij => hu hij)]
  refine sum_congr rfl fun i _ => ?_
  rw [filter_image, card_image_of_injective _ hv]
  simp

theorem crossInv_rows (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) (i j : Fin m) :
    crossInv (μ i.castSucc) (μ j.castSucc) =
      (∑ c : Fin (d + 1), c.val) +
        ∑ c : Fin (d + 1),
          if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
            bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0 := by
  rw [row_eq_image hr h hlast i, row_eq_image hr h hlast j,
    crossInv_images _ _ (bmzCellVertex_strictMono h hlast (Fin.castSucc_ne_last i)).injective
      (bmzCellVertex_strictMono h hlast (Fin.castSucc_ne_last j)).injective]
  have ht (c e : Fin (d + 1)) :
      (if bmzCellVertex h hlast (Fin.castSucc_ne_last j) e <
          bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0) =
        (if e < c then 1 else 0) +
          (if e = c then
            if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
                bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0
          else 0) := by
    rcases lt_trichotomy e c with hec | rfl | hce
    · have hv : bmzCellVertex h hlast (Fin.castSucc_ne_last j) e <
          bmzCellVertex h hlast (Fin.castSucc_ne_last i) c :=
        bmzCol_lt_imp_lt (by simpa only [bmzCol_bmzCellVertex,
          Fin.castSucc_lt_castSucc_iff] using hec)
      simp [hec, hec.ne, hv]
    · simp
    · have hv : bmzCellVertex h hlast (Fin.castSucc_ne_last i) c <
          bmzCellVertex h hlast (Fin.castSucc_ne_last j) e :=
        bmzCol_lt_imp_lt (by simpa only [bmzCol_bmzCellVertex,
          Fin.castSucc_lt_castSucc_iff] using hce)
      simp [hce.not_gt, hce.ne', hv.not_gt]
  have hcount (c : Fin (d + 1)) : (∑ e : Fin (d + 1), if e < c then 1 else 0) = c.val := by
    have hs : univ.filter (fun e : Fin (d + 1) => e < c) = Iio c := by ext e; simp
    simp [sum_boole, hs]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [sum_congr rfl (fun e _ => ht c e), sum_add_distrib, hcount]
  simp

theorem invCount_rows (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    invCount μ = ∑ i : Fin m, ∑ j : Fin m,
      if i < j then crossInv (μ i.castSucc) (μ j.castSucc) else 0 := by
  have hstar (s : Finset (Fin (m * (d + 1) + 1))) :
      crossInv s {Fin.last (m * (d + 1))} = 0 := by
    unfold crossInv
    apply sum_eq_zero
    intro v _
    simp [Fin.le_last v]
  simp only [invCount, Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, ite_true, hlast, hstar, add_zero]
  have he : ∀ j : Fin (m + 1), ¬Fin.last m < j := fun j => (Fin.le_last j).not_gt
  simp [he]

/-- The inversion count of one ordinary color when its vertices are read by row. -/
def colorInv (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) (c : Fin (d + 1)) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then
    if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
      bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0
    else 0

theorem invCount_eq (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    invCount μ = bmzCrossConstant (m + 1) d + ∑ c, colorInv h hlast c := by
  rw [invCount_rows hlast]
  simp_rw [crossInv_rows hr h hlast, ite_add_zero, sum_add_distrib]
  change bmzCrossConstant (m + 1) d + _ = _
  congr 1
  have ht (i j : Fin m) :
      (if i < j then ∑ c : Fin (d + 1),
        if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
          bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0 else 0) =
      ∑ c : Fin (d + 1), if i < j then
        if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
          bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0 else 0 := by
    split_ifs <;> simp
  simp_rw [ht]
  let F (i j : Fin m) (c : Fin (d + 1)) : ℕ :=
    if i < j then
      if bmzCellVertex h hlast (Fin.castSucc_ne_last j) c <
        bmzCellVertex h hlast (Fin.castSucc_ne_last i) c then 1 else 0
    else 0
  change (∑ i, ∑ j, ∑ c, F i j c) = ∑ c, ∑ i, ∑ j, F i j c
  calc
    _ = ∑ i, ∑ c, ∑ j, F i j c := sum_congr rfl (fun i _ => sum_comm)
    _ = _ := sum_comm

theorem wpos_eq (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    wpos μ = ∑ i : Fin m, i.val * d := by
  simp only [wpos, Fin.sum_univ_castSucc, Fin.val_castSucc, dims, hlast, card_singleton,
    Nat.sub_self, mul_zero, add_zero]
  apply sum_congr rfl
  intro i _
  rw [h.card_of_ne hr hlast (Fin.castSucc_ne_last i)]
  simp

theorem exists_assignment (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (c : Fin (d + 1)) : ∃ β, BMZColorAssignment μ c β := by
  have hfull : cellVerts μ = univ := (isBMZTop_iff (by omega)).mp (h.isCell hr) |>.2
  obtain ⟨β, hβ⟩ := exists_bmzColorPermutation hr h.1 c (by simp [hfull])
  exact ⟨β, hβ⟩

theorem assignment_symm_last
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin (m + 1))} (hβ : BMZColorAssignment μ c β) :
    β.symm (Fin.last m) = Fin.last m := by
  by_contra hn
  obtain ⟨k, hk⟩ := (Fin.eq_castSucc_or_eq_last (β.symm (Fin.last m))).resolve_right hn
  have hrow : β (bmzSlot k) = Fin.last m := by
    change β k.castSucc = Fin.last m
    rw [← hk]
    simp
  have hv := hβ k
  rw [hrow, hlast] at hv
  exact (ne_of_lt (bmzVertex_lt_last (m + 1) d c k)) (mem_singleton.mp hv)

theorem assignment_last
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin (m + 1))} (hβ : BMZColorAssignment μ c β) :
    β (Fin.last m) = Fin.last m := by
  calc
    β (Fin.last m) = β (β.symm (Fin.last m)) :=
      congrArg β (assignment_symm_last hlast hβ).symm
    _ = Fin.last m := β.apply_symm_apply _

theorem vertex_val_of_assignment (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin (m + 1))} (hβ : BMZColorAssignment μ c β) (i : Fin m) :
    (bmzCellVertex h hlast (Fin.castSucc_ne_last i) c).val =
      c.val * m + (β.symm i.castSucc).val := by
  have hne : β.symm i.castSucc ≠ Fin.last m := by
    intro he
    have he' := congrArg β he
    simp only [Equiv.apply_symm_apply, assignment_last hlast hβ] at he'
    exact Fin.castSucc_ne_last i he'
  let k : Fin m := (β.symm i.castSucc).castPred hne
  have hslot : bmzSlot (r := m + 1) k = β.symm i.castSucc := by
    change k.castSucc = β.symm i.castSucc
    exact Fin.castSucc_castPred _ _
  have hv := hβ k
  rw [hslot, Equiv.apply_symm_apply] at hv
  have he : bmzCellVertex h hlast (Fin.castSucc_ne_last i) c = bmzVertex (m + 1) d c k :=
    (h.1.1 i.castSucc).2 (bmzCellVertex_mem h hlast (Fin.castSucc_ne_last i) c) hv (by simp)
  rw [he, bmzVertex_val]
  rfl

theorem vertex_lt_iff_of_assignment (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) {c : Fin (d + 1)}
    {β : Equiv.Perm (Fin (m + 1))} (hβ : BMZColorAssignment μ c β) (i j : Fin m) :
    bmzCellVertex h hlast (Fin.castSucc_ne_last i) c <
        bmzCellVertex h hlast (Fin.castSucc_ne_last j) c ↔
      β.symm i.castSucc < β.symm j.castSucc := by
  change (bmzCellVertex h hlast (Fin.castSucc_ne_last i) c).val <
      (bmzCellVertex h hlast (Fin.castSucc_ne_last j) c).val ↔ _
  rw [vertex_val_of_assignment h hlast hβ, vertex_val_of_assignment h hlast hβ]
  exact Nat.add_lt_add_iff_left

/-- The usual inversion count of a permutation, written as two finite sums. -/
def permInv {n : ℕ} (β : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, ∑ j, if i < j then if β j < β i then 1 else 0 else 0

theorem sign_eq_pow_permInv {n : ℕ} (β : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign β : ℤ) = (-1) ^ permInv β := by
  classical
  symm
  calc
    (-1 : ℤ) ^ permInv β = ∏ i, ∏ j,
        if i < j then if β j < β i then -1 else 1 else 1 := by
      simp only [permInv, ← prod_pow_eq_pow_sum]
      apply prod_congr rfl
      intro i _
      apply prod_congr rfl
      intro j _
      split_ifs <;> norm_num
    _ = (Equiv.Perm.sign β : ℤ) := by
      rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
      push_cast
      apply prod_congr rfl
      intro i _
      rw [show Ioi i = univ.filter (i < ·) by ext j; simp, prod_filter]
      apply prod_congr rfl
      intro j _
      by_cases hij : i < j
      · have hne : β i ≠ β j := β.injective.ne hij.ne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hij, hlt, hlt.not_gt]
        · simp [hij, hgt, hgt.not_gt]
      · simp [hij]

theorem permInv_eq_castSucc {β : Equiv.Perm (Fin (m + 1))}
    (hβ : β (Fin.last m) = Fin.last m) :
    permInv β = ∑ i : Fin m, ∑ j : Fin m,
      if i < j then if β j.castSucc < β i.castSucc then 1 else 0 else 0 := by
  have hnot (i : Fin (m + 1)) : ¬Fin.last m < i := (Fin.le_last i).not_gt
  simp [permInv, Fin.sum_univ_castSucc, hβ, hnot]

theorem bmzColorSign_eq_pow_colorInv (hr : 2 ≤ m + 1)
    (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) (c : Fin (d + 1)) :
    bmzColorSign (m + 1) d μ c = (-1) ^ colorInv h hlast c := by
  obtain ⟨β, hβ⟩ := exists_assignment hr h c
  rw [bmzColorSign_eq_sign_of_assignment h.1.2.1 hβ, ← Equiv.Perm.sign_symm β,
    sign_eq_pow_permInv, permInv_eq_castSucc (assignment_symm_last hlast hβ)]
  congr 1
  simp only [colorInv, vertex_lt_iff_of_assignment h hlast hβ]

theorem neg_one_pow_invCount_eq (hr : 2 ≤ m + 1) (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    (-1 : ℤ) ^ invCount μ = (-1) ^ bmzCrossConstant (m + 1) d * chessSign (m + 1) d μ := by
  rw [invCount_eq hr h hlast, pow_add, ← prod_pow_eq_pow_sum]
  congr 1
  unfold chessSign
  exact prod_congr rfl (fun c _ => (bmzColorSign_eq_pow_colorInv hr h hlast c).symm)

end BMZSpecialSign

/-- Identity S4: the orientation coefficient is constant when the distinguished singleton is
the final factor. -/
theorem bmzSign_of_special_last {m d : ℕ} (hr : 2 ≤ m + 1)
    {μ : Fin (m + 1) → Finset (Fin (m * (d + 1) + 1))}
    (h : IsBMZSpecial (m + 1) d μ)
    (hlast : μ (Fin.last m) = {Fin.last (m * (d + 1))}) :
    bmzSign (m + 1) d μ = bmzKappa (m + 1) d := by
  have hs : chessSign (m + 1) d μ * chessSign (m + 1) d μ = 1 :=
    chessSign_mul_self_of_assignments h.1.2.1 (BMZSpecialSign.exists_assignment hr h)
  rw [bmzSign, bmzOrientation, pow_add, BMZSpecialSign.neg_one_pow_invCount_eq hr h hlast,
    BMZSpecialSign.wpos_eq hr h hlast, bmzKappa, pow_add]
  calc
    _ = ((-1 : ℤ) ^ bmzCrossConstant (m + 1) d *
      (-1) ^ (∑ i : Fin m, i.val * d)) * (chessSign (m + 1) d μ * chessSign (m + 1) d μ) := by
        ring
    _ = _ := by rw [hs, mul_one]; rfl

end TopComb
