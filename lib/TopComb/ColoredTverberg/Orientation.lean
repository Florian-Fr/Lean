module

public import TopComb.PL.Coboundary
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# The change from vertex order to product orientation

The sign `bmzOrientation` compares the increasing vertex order with the product orientation
of a tuple of nonempty faces.  Its insertion formula is the sign calculation used when the
BMZ cycle is paired with the cellular coboundary.
-/

noncomputable section

open Finset

namespace TopComb

variable {r N : ℕ}

/-- Inversions between two blocks in a concatenated vertex sequence. -/
def crossInv (s t : Finset (Fin (N + 1))) : ℕ :=
  ∑ a ∈ s, (t.filter (· < a)).card

/-- Cross-block inversions, when the blocks are concatenated in increasing row order. -/
def invCount (μ : Fin r → Finset (Fin (N + 1))) : ℕ :=
  ∑ i, ∑ j, if i < j then crossInv (μ i) (μ j) else 0

/-- The weighted positions of the product-simplex dimensions. -/
def wpos (μ : Fin r → Finset (Fin (N + 1))) : ℕ :=
  ∑ i, i.val * dims μ i

/-- The shuffle sign with the row-weight correction for product orientations. -/
def bmzOrientation (μ : Fin r → Finset (Fin (N + 1))) : ℤ :=
  (-1) ^ (invCount μ + wpos μ)

theorem bmzOrientation_mul_self (μ : Fin r → Finset (Fin (N + 1))) :
    bmzOrientation μ * bmzOrientation μ = 1 := by
  simp [bmzOrientation, ← mul_pow]

namespace BMZOrientation

theorem neg_one_pow_mul_self (a : ℕ) : (-1 : ℤ) ^ a * (-1) ^ a = 1 :=
  TopComb.neg_one_pow_mul_self a

theorem crossInv_insert_left {s t : Finset (Fin (N + 1))} {u : Fin (N + 1)}
    (hu : u ∉ s) : crossInv (insert u s) t = crossInv s t + (t.filter (· < u)).card := by
  simp [crossInv, hu, Nat.add_comm]

theorem crossInv_insert_right {s t : Finset (Fin (N + 1))} {u : Fin (N + 1)}
    (hu : u ∉ t) : crossInv s (insert u t) = crossInv s t + (s.filter (u < ·)).card := by
  have hterm : ∀ a ∈ s,
      ((insert u t).filter (· < a)).card = (t.filter (· < a)).card + if u < a then 1 else 0 := by
    intro a _
    by_cases h : u < a <;> simp [filter_insert, h, hu, Nat.add_comm]
  simp only [crossInv, sum_congr rfl hterm, sum_add_distrib]
  simp

/-- Insertion only adds inversions involving the inserted vertex. -/
theorem invCount_insert {τ : Fin r → Finset (Fin (N + 1))} (j : Fin r) (u : Fin (N + 1))
    (hu : ∀ i, u ∉ τ i) :
    invCount (Function.update τ j (insert u (τ j))) = invCount τ +
      (∑ i, if i < j then ((τ i).filter (u < ·)).card else 0) +
      ∑ i, if j < i then ((τ i).filter (· < u)).card else 0 := by
  have hterm : ∀ i k : Fin r,
      (if i < k then crossInv ((Function.update τ j (insert u (τ j))) i)
        ((Function.update τ j (insert u (τ j))) k) else 0) =
      (if i < k then crossInv (τ i) (τ k) else 0) +
        (if k = j then if i < j then ((τ i).filter (u < ·)).card else 0 else 0) +
        (if i = j then if j < k then ((τ k).filter (· < u)).card else 0 else 0) := by
    intro i k
    by_cases hi : i = j <;> by_cases hk : k = j
    · subst i; subst k; simp
    · subst i
      by_cases hlt : j < k <;>
        simp [Function.update_of_ne hk, hlt, crossInv_insert_left (hu j)]
    · subst k
      by_cases hlt : i < j <;>
        simp [Function.update_of_ne hi, hlt, crossInv_insert_right (hu j)]
    · simp [hi, hk]
  unfold invCount
  simp_rw [hterm, sum_add_distrib]
  simp

theorem dims_insert {τ : Fin r → Finset (Fin (N + 1))} (j : Fin r) (u : Fin (N + 1))
    (hne : (τ j).Nonempty) (hu : u ∉ τ j) (i : Fin r) :
    dims (Function.update τ j (insert u (τ j))) i = dims τ i + if i = j then 1 else 0 := by
  by_cases hi : i = j
  · subst i
    have hcard := hne.card_pos
    simp only [dims, Function.update_self, card_insert_of_notMem hu, Nat.add_sub_cancel,
      ↓reduceIte]
    omega
  · simp [dims, hi]

theorem wpos_insert {τ : Fin r → Finset (Fin (N + 1))} (j : Fin r) (u : Fin (N + 1))
    (hne : (τ j).Nonempty) (hu : u ∉ τ j) :
    wpos (Function.update τ j (insert u (τ j))) = wpos τ + j.val := by
  unfold wpos
  simp_rw [dims_insert j u hne hu, Nat.mul_add, mul_ite, mul_one, mul_zero,
    sum_add_distrib]
  simp

theorem incid_insert {τ : Fin r → Finset (Fin (N + 1))} (j : Fin r) (u : Fin (N + 1)) :
    incid (Function.update τ j (insert u (τ j))) j u =
      (-1 : ℤ) ^ ((∑ k ∈ univ.filter (· < j), dims τ k) + vpos (τ j) u) := by
  have hsum : (∑ k ∈ univ.filter (· < j),
      dims (Function.update τ j (insert u (τ j))) k) =
      ∑ k ∈ univ.filter (· < j), dims τ k := by
    refine sum_congr rfl fun k hk => ?_
    have hkj : k ≠ j := (mem_filter.1 hk).2.ne
    simp [dims, Function.update_of_ne hkj]
  simp [incid, hsum, vpos, filter_insert]

theorem card_lt_add_card_gt {s : Finset (Fin (N + 1))} {u : Fin (N + 1)} (hu : u ∉ s) :
    (s.filter (· < u)).card + (s.filter (u < ·)).card = s.card := by
  have h : s.filter (fun v => ¬v < u) = s.filter (u < ·) := by
    ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨hv, hn⟩
      exact ⟨hv, lt_of_le_of_ne (le_of_not_gt hn) (fun he => hu (he ▸ hv))⟩
    · rintro ⟨hv, hlt⟩
      exact ⟨hv, hlt.not_gt⟩
  simpa only [h] using card_filter_add_card_filter_not (s := s) (p := (· < u))

theorem before_card_eq {τ : Fin r → Finset (Fin (N + 1))} (j : Fin r)
    (hne : ∀ i, (τ i).Nonempty) :
    (∑ i, if i < j then (τ i).card else 0) =
      (∑ i ∈ univ.filter (· < j), dims τ i) + j.val := by
  have heq : ∀ i : Fin r, (τ i).card = dims τ i + 1 := by
    intro i
    have h := (hne i).card_pos
    simp only [dims]
    omega
  have hfin : (univ.filter (· < j)).card = j.val := by
    rw [show univ.filter (· < j) = Iio j by ext i; simp, Fin.card_Iio]
  rw [← sum_filter]
  simp_rw [heq]
  rw [sum_add_distrib]
  simp [hfin]

/-- The signed incidence of inserting a missing vertex is independent of its new row. -/
theorem insertion_mul_incid {τ : Fin r → Finset (Fin (N + 1))}
    (hne : ∀ i, (τ i).Nonempty) (j : Fin r) (u : Fin (N + 1)) (hu : ∀ i, u ∉ τ i) :
    bmzOrientation (Function.update τ j (insert u (τ j))) *
      incid (Function.update τ j (insert u (τ j))) j u =
      (-1 : ℤ) ^ (invCount τ + wpos τ + ∑ i, ((τ i).filter (· < u)).card) := by
  let A := ∑ i, if i < j then ((τ i).filter (u < ·)).card else 0
  let B := ∑ i, if i < j then ((τ i).filter (· < u)).card else 0
  let C := ∑ i, if j < i then ((τ i).filter (· < u)).card else 0
  let D := ∑ i ∈ univ.filter (· < j), dims τ i
  have hab : B + A = D + j.val := by
    rw [← before_card_eq j hne]
    dsimp [A, B]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i < j <;> simp [h, card_lt_add_card_gt (hu i)]
  have hsum : (∑ i, ((τ i).filter (· < u)).card) = B + vpos (τ j) u + C := by
    have ht : ∀ i : Fin r, ((τ i).filter (· < u)).card =
        (if i < j then ((τ i).filter (· < u)).card else 0) +
        (if i = j then vpos (τ j) u else 0) +
        (if j < i then ((τ i).filter (· < u)).card else 0) := by
      intro i
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp [vpos]
      · simp [h, h.ne', h.not_gt]
    rw [sum_congr rfl (fun i _ => ht i), sum_add_distrib, sum_add_distrib]
    simp [B, C]
  rw [bmzOrientation, invCount_insert j u hu, wpos_insert j u (hne j) (hu j), incid_insert]
  change (-1 : ℤ) ^ (invCount τ + A + C + (wpos τ + j.val)) *
    (-1) ^ (D + vpos (τ j) u) = _
  rw [← pow_add]
  have hexp : invCount τ + A + C + (wpos τ + j.val) + (D + vpos (τ j) u) =
      (invCount τ + wpos τ + ∑ i, ((τ i).filter (· < u)).card) + 2 * A := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

/-! ## Permuting the rows -/

private theorem prod_prod_eq_of_pair {M : Type*} [CommMonoid M] {n : ℕ}
    (F G : Fin n → Fin n → M) (hF : ∀ i, F i i = 1) (hG : ∀ i, G i i = 1)
    (h : ∀ i j, i < j → F i j * F j i = G i j * G j i) :
    ∏ i, ∏ j, F i j = ∏ i, ∏ j, G i j := by
  have key : ∀ H : Fin n → Fin n → M, (∀ i, H i i = 1) →
      ∏ i, ∏ j, H i j = ∏ i, ∏ j, if i < j then H i j * H j i else 1 := by
    intro H hH
    calc ∏ i, ∏ j, H i j
        = ∏ i, ∏ j, ((if i < j then H i j else 1) * (if j < i then H i j else 1)) := by
          refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
          rcases lt_trichotomy i j with hij | rfl | hij
          · simp [hij, hij.not_gt]
          · simp [hH]
          · simp [hij, hij.not_gt]
      _ = (∏ i, ∏ j, if i < j then H i j else 1) *
          ∏ i, ∏ j, if j < i then H i j else 1 := by simp only [prod_mul_distrib]
      _ = (∏ i, ∏ j, if i < j then H i j else 1) *
          ∏ i, ∏ j, if i < j then H j i else 1 := by
          rw [prod_comm (f := fun i j => if j < i then H i j else 1)]
      _ = ∏ i, ∏ j, if i < j then H i j * H j i else 1 := by
          simp only [← prod_mul_distrib]
          refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
          split_ifs <;> simp
  rw [key F hF, key G hG]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split_ifs with hij
  · exact h i j hij
  · rfl

theorem crossInv_transpose (s t : Finset (Fin (N + 1))) :
    crossInv t s = ∑ a ∈ s, (t.filter (a < ·)).card := by
  calc crossInv t s = ∑ b ∈ t, ∑ a ∈ s, if a < b then 1 else 0 := by simp [crossInv]
    _ = ∑ a ∈ s, ∑ b ∈ t, if a < b then 1 else 0 := sum_comm
    _ = _ := by simp

theorem crossInv_add_reverse {s t : Finset (Fin (N + 1))} (h : Disjoint s t) :
    crossInv s t + crossInv t s = s.card * t.card := by
  rw [crossInv_transpose s t, crossInv, ← sum_add_distrib]
  have ht : ∀ a ∈ s, (t.filter (· < a)).card + (t.filter (a < ·)).card = t.card :=
    fun a ha => card_lt_add_card_gt (fun hat => disjoint_left.1 h ha hat)
  rw [sum_congr rfl ht]
  simp

theorem neg_one_pow_crossInv_reverse {s t : Finset (Fin (N + 1))} (h : Disjoint s t) :
    (-1 : ℤ) ^ crossInv t s = (-1) ^ (s.card * t.card) * (-1) ^ crossInv s t := by
  rw [← crossInv_add_reverse h, pow_add]
  calc (-1 : ℤ) ^ crossInv t s =
      ((-1 : ℤ) ^ crossInv s t * (-1) ^ crossInv s t) * (-1) ^ crossInv t s := by
        rw [neg_one_pow_mul_self, one_mul]
    _ = _ := by ring

theorem neg_one_pow_invCount (μ : Fin r → Finset (Fin (N + 1))) :
    (-1 : ℤ) ^ invCount μ = ∏ i, ∏ j, if i < j then (-1) ^ crossInv (μ i) (μ j) else 1 := by
  simp only [invCount, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem neg_one_pow_invCount_tupAct (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin (N + 1))}
    (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) :
    (-1 : ℤ) ^ invCount (tupAct π μ) =
      blockSign (fun i => (μ i).card) π * (-1) ^ invCount μ := by
  have hperm : (-1 : ℤ) ^ invCount (tupAct π μ) =
      ∏ i, ∏ j, if π i < π j then (-1) ^ crossInv (μ i) (μ j) else 1 := by
    rw [neg_one_pow_invCount]
    symm
    refine Fintype.prod_equiv π _ _ fun i => ?_
    refine Fintype.prod_equiv π _ _ fun j => ?_
    simp only [tupAct_apply, Equiv.symm_apply_apply]
  rw [hperm, neg_one_pow_invCount, blockSign]
  simp only [← prod_mul_distrib]
  apply prod_prod_eq_of_pair
  · intro i; simp
  · intro i; simp
  · intro i j hij
    have hne : π i ≠ π j := π.injective.ne hij.ne
    rcases lt_or_gt_of_ne hne with hp | hp
    · simp [hij, hij.not_gt, hp, hp.not_gt]
    · simp [hij, hij.not_gt, hp, hp.not_gt,
        neg_one_pow_crossInv_reverse (hdisj i j hij.ne)]

theorem wpos_tupAct (π : Equiv.Perm (Fin r)) (μ : Fin r → Finset (Fin (N + 1))) :
    wpos (tupAct π μ) = ∑ i, (π i).val * dims μ i := by
  unfold wpos
  symm
  refine Fintype.sum_equiv π _ _ fun i => ?_
  simp [dims, tupAct_apply]

theorem wpos_swap_add {μ : Fin r → Finset (Fin (N + 1))} {a b : Fin r}
    (hab : b.val = a.val + 1) :
    wpos (tupAct (Equiv.swap a b) μ) + dims μ b = wpos μ + dims μ a := by
  have hne : a ≠ b := by intro h; subst b; omega
  have ht : ∀ i : Fin r,
      (Equiv.swap a b i).val * dims μ i +
        (if i = a then a.val * dims μ a else 0) +
        (if i = b then b.val * dims μ b else 0) =
      i.val * dims μ i +
        (if i = a then b.val * dims μ a else 0) +
        (if i = b then a.val * dims μ b else 0) := by
    intro i
    by_cases ha : i = a
    · subst i; simp [hne, Nat.add_comm]
    by_cases hb : i = b
    · subst i; simp [hne.symm, Nat.add_comm]
    · simp [ha, hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  have heq := congrArg (fun f : Fin r → ℕ => ∑ i, f i) (funext ht)
  simp only [sum_add_distrib] at heq
  simp only [sum_ite_eq', mem_univ, ↓reduceIte] at heq
  rw [wpos_tupAct]
  unfold wpos
  nlinarith

theorem neg_one_pow_wpos_swap {μ : Fin r → Finset (Fin (N + 1))} {a b : Fin r}
    (hab : b.val = a.val + 1) :
    (-1 : ℤ) ^ wpos (tupAct (Equiv.swap a b) μ) =
      (-1) ^ (dims μ a + dims μ b) * (-1) ^ wpos μ := by
  have heq := wpos_swap_add (μ := μ) hab
  have h : wpos (tupAct (Equiv.swap a b) μ) + 2 * dims μ b =
      wpos μ + (dims μ a + dims μ b) := by omega
  have hp := congrArg (fun k : ℕ => (-1 : ℤ) ^ k) h
  simpa [pow_add, pow_mul, mul_comm, mul_left_comm, mul_assoc] using hp

theorem bmzOrientation_swap {μ : Fin r → Finset (Fin (N + 1))}
    (hne : ∀ i, (μ i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j))
    {a b : Fin r} (hab : b.val = a.val + 1) :
    bmzOrientation (tupAct (Equiv.swap a b) μ) =
      (-1 : ℤ) * blockSign (dims μ) (Equiv.swap a b) * bmzOrientation μ := by
  have hcard : ∀ i, (μ i).card = dims μ i + 1 := by
    intro i
    have h := (hne i).card_pos
    simp only [dims]
    omega
  rw [bmzOrientation, pow_add, neg_one_pow_invCount_tupAct _ hdisj,
    neg_one_pow_wpos_swap hab, blockSign_swap _ hab, blockSign_swap _ hab,
    hcard a, hcard b, bmzOrientation, pow_add]
  have hp : (-1 : ℤ) ^ ((dims μ a + 1) * (dims μ b + 1)) *
      (-1) ^ (dims μ a + dims μ b) = -((-1) ^ (dims μ a * dims μ b)) := by
    rw [← pow_add]
    have h : (dims μ a + 1) * (dims μ b + 1) + (dims μ a + dims μ b) =
        dims μ a * dims μ b + 1 + 2 * (dims μ a + dims μ b) := by ring
    rw [h, pow_add, pow_add, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℤ) ^ ((dims μ a + 1) * (dims μ b + 1)) *
        (-1) ^ (dims μ a + dims μ b)) *
        ((-1) ^ invCount μ * (-1) ^ wpos μ) := by ring
    _ = _ := by rw [hp]; ring

/-- The product-orientation shuffle under an arbitrary row permutation. -/
theorem bmzOrientation_tupAct (π : Equiv.Perm (Fin r))
    {μ : Fin r → Finset (Fin (N + 1))}
    (hne : ∀ i, (μ i).Nonempty) (hdisj : ∀ i j, i ≠ j → Disjoint (μ i) (μ j)) :
    bmzOrientation (tupAct π μ) =
      (Equiv.Perm.sign π : ℤ) * blockSign (dims μ) π * bmzOrientation μ := by
  cases r with
  | zero =>
    have hπ : π = 1 := Subsingleton.elim _ _
    simp [hπ]
  | succ n =>
    let S : Submonoid (Equiv.Perm (Fin (n + 1))) :=
      { carrier := {π | ∀ μ : Fin (n + 1) → Finset (Fin (N + 1)),
          (∀ i, (μ i).Nonempty) → (∀ i j, i ≠ j → Disjoint (μ i) (μ j)) →
          bmzOrientation (tupAct π μ) =
            (Equiv.Perm.sign π : ℤ) * blockSign (dims μ) π * bmzOrientation μ}
        one_mem' := by intro μ _ _; simp
        mul_mem' := by
          intro π ρ hπ hρ μ hne hdisj
          have hd : ∀ i j, i ≠ j → Disjoint ((tupAct ρ μ) i) ((tupAct ρ μ) j) :=
            fun i j hij => hdisj _ _ (ρ.symm.injective.ne hij)
          rw [tupAct_mul, hπ (tupAct ρ μ) (fun i => hne _) hd, hρ μ hne hdisj,
            dims_tupAct, blockSign_mul, Equiv.Perm.sign_mul]
          push_cast
          ring }
    have hgen : (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ⊆ S := by
      rintro _ ⟨i, rfl⟩ μ hne hdisj
      have hne' : i.castSucc ≠ i.succ := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at this
        omega
      simpa [Equiv.Perm.sign_swap hne'] using bmzOrientation_swap hne hdisj (a := i.castSucc)
        (b := i.succ) rfl
    have htop : (⊤ : Submonoid (Equiv.Perm (Fin (n + 1)))) ≤ S := by
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ n]
      exact Submonoid.closure_le.2 hgen
    exact htop (Submonoid.mem_top π) μ hne hdisj

end BMZOrientation

end TopComb
