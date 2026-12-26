module

public import TopComb.ArtinGroups.HalfTurn

/-!
# The Garside normal form in an Artin group of finite type

Let `(W, S)` be a finite Coxeter system with at least one generator and with the longest element
`w₀`, and let `Δ` be the half turn of its Artin group. This module proves that every element of the
Artin group is in a unique way a product `Δᵏ x₁ x₂ ⋯ x_r`, where `k` is an integer and the `x_j` are
the positive lifts of elements of `W` different from `1` and `w₀`, such that every left descent of
`x_{j+1}` is a right descent of `x_j`. The positive elements have the same normal form with `k = 0`,
where `w₀` is permitted.

## Main definitions

* `IsArtinHead cs x w`: the positive lifts that divide `x` on the left are the ones of the
  beginnings of `w`;
* `IsLeftWeighted cs u v`: every left descent of `v` is a right descent of `u`;
* `IsGarsideList cs L`: a list of elements different from `1`, any two consecutive ones being left
  weighted;
* `garsideProd cs L`: the product of the positive lifts.

## Main results

* `isArtinHead_garsideProd`: the first member of a normal list is the head of the product;
* `existsUnique_isGarsideList`: **the normal form of the positive elements**;
* `existsUnique_garsideNormalForm`: **the normal form of the elements of the Artin group**.

## References

* F. A. Garside, *The braid group and other groups*, Quart. J. Math. Oxford 20 (1969), 235–254.
* E. Brieskorn, K. Saito, *Artin-Gruppen und Coxeter-Gruppen*, Invent. Math. 17 (1972), 245–271.
* D. B. A. Epstein et al., *Word processing in groups*, Jones and Bartlett, 1992, Chapter 9.
-/

@[expose] public section

open TauCeti

namespace TopComb.ArtinGroups

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-! ### Heads -/

/-- The element `w` is **the head** of `x`: the positive lift of `u` divides `x` on the left if and
only if `u` is a beginning of `w`. -/
def IsArtinHead (x : ArtinGroup M) (w : W) : Prop :=
  ∀ u : W, (posLift cs u)⁻¹ * x ∈ positiveElements M ↔
    cs.length u + cs.length (u⁻¹ * w) = cs.length w

variable {cs} in
theorem IsArtinHead.mem {x : ArtinGroup M} {w : W} (h : IsArtinHead cs x w) :
    (posLift cs w)⁻¹ * x ∈ positiveElements M :=
  (h w).2 (by rw [inv_mul_cancel, cs.length_one, add_zero])

variable {cs} in
theorem IsArtinHead.length_le {x : ArtinGroup M} {u w : W} (h : IsArtinHead cs x w)
    (hu : (posLift cs u)⁻¹ * x ∈ positiveElements M) : cs.length u ≤ cs.length w := by
  have := (h u).1 hu
  omega

variable {cs} in
theorem IsArtinHead.unique {x : ArtinGroup M} {u w : W} (h : IsArtinHead cs x w)
    (h' : IsArtinHead cs x u) : u = w := by
  have h1 := (h u).1 h'.mem
  have h2 := h'.length_le h.mem
  exact inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))

variable {cs} in
/-- An element with the head `1` is `1`. -/
theorem IsArtinHead.eq_one {x : ArtinGroup M} (h : IsArtinHead cs x 1)
    (hx : x ∈ positiveElements M) : x = 1 := by
  obtain ⟨ω, rfl⟩ := mem_positiveElements_iff.1 hx
  cases ω with
  | nil => rfl
  | cons i ω =>
    have h1 := h.length_le (u := cs.simple i) (by
      rw [posLift_simple, List.map_cons, List.prod_cons, inv_mul_cancel_left]
      exact prod_gen_mem_positiveElements ω)
    rw [cs.length_simple, cs.length_one] at h1
    omega

theorem isArtinHead_one : IsArtinHead cs 1 1 := fun u => by
  constructor
  · intro h
    rw [mul_one] at h
    have h1 := eq_one_of_mem_of_inv_mem (posLift_mem_positiveElements cs u) h
    rw [posLift_injective cs (h1.trans (posLift_one cs).symm)]
    simp
  · intro h
    rw [cs.length_one, mul_one, cs.length_inv] at h
    have h1 : u = 1 := cs.length_eq_zero_iff.1 (by omega)
    simp [h1, posLift_one]

/-- The pair `(u, v)` is **left weighted**: every left descent of `v` is a right descent
of `u`. -/
def IsLeftWeighted (u v : W) : Prop := ∀ i, cs.IsLeftDescent v i → cs.IsRightDescent u i

/-- **Lists in normal form**: the members are different from `1`, and two consecutive members are
left weighted. -/
def IsGarsideList (L : List W) : Prop := (∀ w ∈ L, w ≠ 1) ∧ L.IsChain (IsLeftWeighted cs)

/-- The product of the positive lifts of a list of elements of the Coxeter group. -/
noncomputable def garsideProd (L : List W) : ArtinGroup M := (L.map (posLift cs)).prod

@[simp] theorem garsideProd_nil : garsideProd cs [] = 1 := rfl

@[simp] theorem garsideProd_cons (w : W) (L : List W) :
    garsideProd cs (w :: L) = posLift cs w * garsideProd cs L := by
  simp [garsideProd]

theorem garsideProd_mem_positiveElements (L : List W) :
    garsideProd cs L ∈ positiveElements M := by
  induction L with
  | nil => exact one_mem _
  | cons w L ih =>
    rw [garsideProd_cons]
    exact mul_mem (posLift_mem_positiveElements cs w) ih

variable [Finite W]

theorem exists_isArtinHead {x : ArtinGroup M} (hx : x ∈ positiveElements M) :
    ∃ w, IsArtinHead cs x w := exists_head cs hx

/-- **The first step of the normal form.** If `v` is the head of `y` and `(u, v)` is left weighted,
then `u` is the head of `u y`. -/
theorem isArtinHead_posLift_mul {y : ArtinGroup M} (hy : y ∈ positiveElements M) {u v : W}
    (hv : IsArtinHead cs y v) (huv : IsLeftWeighted cs u v) :
    IsArtinHead cs (posLift cs u * y) u := by
  obtain ⟨h, hh⟩ := exists_isArtinHead cs (mul_mem (posLift_mem_positiveElements cs u) hy)
  suffices h1 : h = u by rwa [h1] at hh
  have h2 := (hh u).1 (by rwa [inv_mul_cancel_left])
  have h3 : posLift cs h = posLift cs u * posLift cs (u⁻¹ * h) := by
    rw [← posLift_mul _ (by rw [mul_inv_cancel_left]; exact h2.symm), mul_inv_cancel_left]
  have h4 := hh.mem
  rw [h3, mul_inv_rev, mul_assoc, inv_mul_cancel_left, hv] at h4
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one (w := u⁻¹ * h)
    fun h5 => hne (inv_mul_eq_one.1 h5).symm
  have h6 := cs.isLeftDescent_iff.1 hi
  -- the first letter `i` of `u⁻¹ h` is a left descent of `v`
  have h7 : cs.IsLeftDescent v i := by
    have h8 := cs.length_mul_le (cs.simple i * (u⁻¹ * h)) ((u⁻¹ * h)⁻¹ * v)
    rw [mul_assoc, mul_inv_cancel_left] at h8
    unfold CoxeterSystem.IsLeftDescent
    omega
  have h9 := cs.isRightDescent_iff.1 (huv i h7)
  have h10 := cs.length_mul_le (u * cs.simple i) (cs.simple i * (u⁻¹ * h))
  rw [mul_assoc, cs.simple_mul_simple_cancel_left, mul_inv_cancel_left] at h10
  omega

omit [Finite W] in
/-- If `u` is the head of `u y`, and `v` is the head of `y`, then `(u, v)` is left weighted. -/
theorem isLeftWeighted_of_isArtinHead {y : ArtinGroup M} {u v : W}
    (hu : IsArtinHead cs (posLift cs u * y) u) (hv : IsArtinHead cs y v) :
    IsLeftWeighted cs u v := by
  intro i hi
  by_contra h1
  have h2 := cs.not_isRightDescent_iff.1 h1
  have h3 : posLift cs (u * cs.simple i) = posLift cs u * ArtinGroup.gen M i := by
    rw [posLift_mul _ (by rw [h2, cs.length_simple]), posLift_simple]
  have h4 := hu.length_le (u := u * cs.simple i) (by
    rw [h3, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact (gen_inv_mul_mem_iff cs hv i).2 hi)
  omega

/-- **The first member of a normal list is the head** of the product. -/
theorem isArtinHead_garsideProd {w : W} {L : List W} (h : IsGarsideList cs (w :: L)) :
    IsArtinHead cs (garsideProd cs (w :: L)) w := by
  induction L generalizing w with
  | nil =>
    rw [garsideProd_cons]
    exact isArtinHead_posLift_mul cs (one_mem _) (isArtinHead_one cs) fun i hi =>
      absurd hi (cs.not_isLeftDescent_one i)
  | cons v L ih =>
    have h1 := List.isChain_cons_cons.1 h.2
    rw [garsideProd_cons]
    exact isArtinHead_posLift_mul cs (garsideProd_mem_positiveElements cs _)
      (ih ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), h1.2⟩) h1.1

omit [Finite W] in
variable {cs} in
theorem IsGarsideList.tail {w : W} {L : List W} (h : IsGarsideList cs (w :: L)) :
    IsGarsideList cs L :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), h.2.of_cons⟩

/-- A normal list whose product continues a head is continued to a normal list. -/
theorem isGarsideList_cons {w : W} {L : List W} (hw : w ≠ 1) (hL : IsGarsideList cs L)
    (h : IsArtinHead cs (posLift cs w * garsideProd cs L) w) : IsGarsideList cs (w :: L) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hw
    · exact hL.1 x hx
  · cases L with
    | nil => exact .singleton _
    | cons v L =>
      exact List.isChain_cons_cons.2
        ⟨isLeftWeighted_of_isArtinHead cs h (isArtinHead_garsideProd cs hL), hL.2⟩

/-- **Uniqueness of the normal form** of a positive element. -/
theorem IsGarsideList.eq_of_garsideProd_eq {L L' : List W} (h : IsGarsideList cs L)
    (h' : IsGarsideList cs L') (hL : garsideProd cs L = garsideProd cs L') : L = L' := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => rfl
    | cons w L' =>
      have h1 := isArtinHead_garsideProd cs h'
      rw [← hL] at h1
      exact absurd ((isArtinHead_one cs).unique h1) (h'.1 w (by simp))
  | cons w L ih =>
    cases L' with
    | nil =>
      have h1 := isArtinHead_garsideProd cs h
      rw [hL] at h1
      exact absurd ((isArtinHead_one cs).unique h1) (h.1 w (by simp))
    | cons w' L' =>
      have h1 := isArtinHead_garsideProd cs h
      rw [hL] at h1
      obtain rfl := (isArtinHead_garsideProd cs h').unique h1
      rw [garsideProd_cons, garsideProd_cons] at hL
      rw [ih h.tail h'.tail (mul_left_cancel hL)]

theorem exists_isGarsideList {x : ArtinGroup M} (hx : x ∈ positiveElements M) :
    ∃ L, IsGarsideList cs L ∧ garsideProd cs L = x := by
  obtain ⟨n, hn, h0⟩ := exists_exponentSum_eq hx
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨w, hw⟩ := exists_isArtinHead cs hx
    by_cases h1 : w = 1
    · subst h1
      exact ⟨[], ⟨by simp, .nil⟩, (hw.eq_one hx).symm⟩
    · obtain ⟨m, hm, hm0⟩ := exists_exponentSum_eq hw.mem
      have h2 : (m : ℤ) = -(cs.length w : ℤ) + n := by
        rw [map_mul, map_inv, exponentSum_posLift, hn, ← ofAdd_neg, ← ofAdd_add] at hm
        exact (Multiplicative.ofAdd.injective hm).symm
      have h3 : cs.length w ≠ 0 := fun h => h1 (cs.length_eq_zero_iff.1 h)
      obtain ⟨L, hL, hLx⟩ := ih m (by omega) hw.mem hm hm0
      have h4 : posLift cs w * garsideProd cs L = x := by rw [hLx, mul_inv_cancel_left]
      exact ⟨w :: L, isGarsideList_cons cs h1 hL (by rwa [h4]), by rw [garsideProd_cons, h4]⟩

/-- **The normal form of the positive elements** of an Artin group of finite type
(F. A. Garside, E. Brieskorn and K. Saito): every positive element is in a unique way the product
of the positive lifts of a normal list. -/
theorem existsUnique_isGarsideList {x : ArtinGroup M} (hx : x ∈ positiveElements M) :
    ∃! L, IsGarsideList cs L ∧ garsideProd cs L = x := by
  obtain ⟨L, hL, rfl⟩ := exists_isGarsideList cs hx
  exact ⟨L, ⟨hL, rfl⟩, fun L' h => h.1.eq_of_garsideProd_eq cs hL h.2⟩

/-! ### The normal form in the group -/

/-- The longest element is a member of a normal list only if it is the first one. -/
theorem exists_eq_longest_cons {L : List W} (hL : IsGarsideList cs L) (h : longest cs ∈ L) :
    ∃ L', L = longest cs :: L' := by
  induction L with
  | nil => simp at h
  | cons w L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨L, rfl⟩
    · obtain ⟨L', rfl⟩ := ih hL.tail h
      refine ⟨longest cs :: L', ?_⟩
      have h1 := (List.isChain_cons_cons.1 hL.2).1
      have h2 : w⁻¹ = longest cs := eq_longest_of_forall_isLeftDescent cs fun i =>
        cs.isLeftDescent_inv_iff.2 (h1 i ((isLongest_longest cs).isLeftDescent i))
      rw [← inv_inv w, h2, (isLongest_longest cs).inv_eq]

theorem longest_ne_one [Nonempty B] : longest cs ≠ 1 := fun h => by
  have h1 := (isLongest_longest cs).length_le (cs.simple (Classical.arbitrary B))
  rw [h, cs.length_simple, cs.length_one] at h1
  omega

/-- The half turn does not divide the product of a normal list without `w₀`. -/
theorem halfTurn_inv_mul_garsideProd_notMem [Nonempty B] {L : List W} (hL : IsGarsideList cs L)
    (h : longest cs ∉ L) : (halfTurn cs)⁻¹ * garsideProd cs L ∉ positiveElements M := by
  intro h1
  have key : ∀ w, IsArtinHead cs (garsideProd cs L) w → w = longest cs := fun w hw => by
    have h2 := (hw (longest cs)).1 h1
    have h3 := (isLongest_longest cs).length_le w
    exact (inv_mul_eq_one.1 (cs.length_eq_zero_iff.1 (by omega))).symm
  cases L with
  | nil => exact longest_ne_one cs (key 1 (isArtinHead_one cs)).symm
  | cons w L => exact h (by rw [key w (isArtinHead_garsideProd cs hL)]; simp)

theorem halfTurn_pow_inv_mul_garsideProd_notMem [Nonempty B] {L : List W}
    (hL : IsGarsideList cs L) (h : longest cs ∉ L) {n : ℕ} (hn : n ≠ 0) :
    (halfTurn cs ^ n)⁻¹ * garsideProd cs L ∉ positiveElements M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  intro h1
  refine halfTurn_inv_mul_garsideProd_notMem cs hL h ?_
  have h2 : (halfTurn cs)⁻¹ * garsideProd cs L =
      halfTurn cs ^ m * ((halfTurn cs ^ (m + 1))⁻¹ * garsideProd cs L) := by
    rw [pow_succ]
    group
  rw [h2]
  exact mul_mem (pow_mem (halfTurn_mem_positiveElements cs) m) h1

/-- **The Garside normal form** (F. A. Garside, E. Brieskorn and K. Saito, P. Deligne). In an Artin
group of finite type with at least one generator every element is in a unique way a product
`Δᵏ x₁ ⋯ x_r`, where `k` is an integer and the `x_j` are the positive lifts of elements of the
Coxeter group different from `1` and from the longest element, such that every left descent of
`x_{j+1}` is a right descent of `x_j`. -/
theorem existsUnique_garsideNormalForm [Nonempty B] (a : ArtinGroup M) :
    ∃! p : ℤ × List W, (IsGarsideList cs p.2 ∧ longest cs ∉ p.2) ∧
      halfTurn cs ^ p.1 * garsideProd cs p.2 = a := by
  -- the existence, for the products of normal lists
  have h1 : ∀ L : List W, IsGarsideList cs L → ∃ p : ℤ × List W,
      (IsGarsideList cs p.2 ∧ longest cs ∉ p.2) ∧
        halfTurn cs ^ p.1 * garsideProd cs p.2 = garsideProd cs L := by
    intro L hL
    induction L with
    | nil => exact ⟨(0, []), ⟨hL, by simp⟩, by simp⟩
    | cons w L ih =>
      by_cases hw : longest cs ∈ w :: L
      · obtain ⟨L', h2⟩ := exists_eq_longest_cons cs hL hw
        obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 h2
        obtain ⟨⟨k, L''⟩, h3, h4⟩ := ih hL.tail
        refine ⟨(k + 1, L''), h3, ?_⟩
        rw [garsideProd_cons, ← h4, ← mul_assoc]
        congr 1
        change _ = halfTurn cs * halfTurn cs ^ k
        rw [add_comm, zpow_add, zpow_one]
      · exact ⟨(0, w :: L), ⟨hL, hw⟩, by simp⟩
  obtain ⟨n, hn⟩ := exists_halfTurn_sq_pow_mul cs a
  obtain ⟨L, hL, hLa⟩ := exists_isGarsideList cs hn
  obtain ⟨⟨k, L₀⟩, h2, h3⟩ := h1 L hL
  rw [hLa] at h3
  have h4 : halfTurn cs ^ (k - 2 * n) * garsideProd cs L₀ = a := by
    have h5 : k - 2 * n = -(2 * n : ℤ) + k := by ring
    rw [h5, zpow_add, mul_assoc, h3, zpow_neg, zpow_mul, zpow_natCast, zpow_ofNat,
      inv_mul_cancel_left]
  -- the uniqueness
  have key : ∀ (k l : ℤ) (L L' : List W), IsGarsideList cs L' → longest cs ∉ L' →
      halfTurn cs ^ k * garsideProd cs L = halfTurn cs ^ l * garsideProd cs L' → k ≤ l := by
    intro k l L L' hL' h5 h6
    by_contra hlt
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - l by omega)
    refine halfTurn_pow_inv_mul_garsideProd_notMem cs hL' h5 (n := m) (by omega) ?_
    have h7 : (halfTurn cs ^ m)⁻¹ * garsideProd cs L' = garsideProd cs L := by
      rw [inv_mul_eq_iff_eq_mul, ← zpow_natCast, ← hm, sub_eq_neg_add, zpow_add, mul_assoc, h6,
        zpow_neg, inv_mul_cancel_left]
    rw [h7]
    exact garsideProd_mem_positiveElements cs L
  refine ⟨(k - 2 * n, L₀), ⟨h2, h4⟩, ?_⟩
  rintro ⟨l, L'⟩ ⟨⟨h5, h6⟩, h7⟩
  have h8 := h7.trans h4.symm
  have h9 : l = k - 2 * n :=
    le_antisymm (key _ _ _ _ h2.1 h2.2 h8) (key _ _ _ _ h5 h6 h8.symm)
  simp only [h9] at h8 ⊢
  exact congrArg (Prod.mk _) (IsGarsideList.eq_of_garsideProd_eq cs h5 h2.1 (mul_left_cancel h8))

end TopComb.ArtinGroups
