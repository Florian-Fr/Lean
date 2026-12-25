module

public import TopComb.Cohomology.ModTwo.CochainFamilies
public import TopComb.Cohomology.ModTwo.CohomologyRing
public import TopComb.Cohomology.DoubleCover.NormCochains
public import TopComb.Cohomology.SteenrodSquares.Cartan

@[expose] public section

/-!
# Steenrod squares on the groups `Height.H X q`

The Steenrod squares `Height.sq i : H^q(X; 𝔽₂) → H^{q+i}(X; 𝔽₂)` for the cohomology groups over the
field `𝔽₂` that carry the ring structure `Height.HRing X`. As in `Cohomology/Steenrod/Squares.lean`,
where the coefficients form a module over `ℤ`, the class `Sqⁱ[z]` is represented by `z ∪_{q-i} z`
(`sq_famClass`), here for the normalized higher diagonals.

* `sq_add`, `pull_sq`: the squares are additive and natural;
* `sq_zero_eq`: `Sq⁰ = id`; `sq_self`: `Sq^q x = x ⌣ x` on `H^q`; `sq_eq_zero_of_lt`: `Sqⁱ = 0` on
  `H^q` for `i > q`;
* `cls_sq_cup`: the **Cartan formula** `Sqⁱ(a ⌣ b) = ∑_{s + t = i} Sqˢ a ⌣ Sqᵗ b`.

Source: N. E. Steenrod and D. B. A. Epstein, *Cohomology operations* (1962), Chapter I.
-/

noncomputable section

namespace TopComb.Height

open Steenrod (Cochains cobd pullC ndiag cupWith)
open TopComb.Postnikov (pull)
open DoubleCover (singMap)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q r n : ℕ}

/-! ### Classes of sums and squares of families -/

theorem cobd_square (j : ℕ) {z : Cochains (Sing X)} (hz : cobd z = 0) :
    cobd (cupWith ndiag j z z) = 0 := Steenrod.cobd_cupWith_self ndiag ndiag_rel j z hz

/-- Classes of a family in equal degrees. -/
theorem cls_famClass_congr {n m : ℕ} (e : n = m) (c : Cochains (Sing X)) (h : cobd c = 0) :
    cls n (famClass n c h) = cls m (famClass m c h) := by subst e; rfl

/-- The class of a finite sum of families. -/
theorem famClass_sum {ι : Type*} (S : Finset ι) (n : ℕ) (c : ι → Cochains (Sing X))
    (h : ∀ i, cobd (c i) = 0) (h' : cobd (∑ i ∈ S, c i) = 0) :
    famClass n (∑ i ∈ S, c i) h' = ∑ i ∈ S, famClass n (c i) (h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact famClass_zero n rfl _
  | insert i S hi ih =>
    have hS : cobd (∑ i ∈ S, c i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => h i
    refine Eq.trans ?_ (Finset.sum_insert hi).symm
    rw [← ih hS, ← famClass_add n (h i) hS (by rw [map_add, h, hS, add_zero])]
    exact famClass_congr n (by rw [Finset.sum_insert hi]) _ _

/-! ### The squares -/

/-- **The Steenrod square** `Sqⁱ : H^q(X; 𝔽₂) → H^{q+i}(X; 𝔽₂)`. -/
def sq (i : ℕ) (x : H X q) : H X (q + i) :=
  famClass (q + i)
    (cupWith ndiag (q - i) (exists_famClass_eq x).choose (exists_famClass_eq x).choose)
    (cobd_square _ (exists_famClass_eq x).choose_spec.choose_spec.choose)

/-- The class of `z ∪ⱼ z` depends only on the class of `z`. -/
theorem famClass_square_eq (j n : ℕ) {z z' : Cochains (Sing X)} (hz : ∀ m ≠ q, z m = 0)
    (hz' : ∀ m ≠ q, z' m = 0) (h : cobd z = 0) (h' : cobd z' = 0)
    (e : famClass q z h = famClass q z' h') :
    famClass n (cupWith ndiag j z z) (cobd_square j h) =
      famClass n (cupWith ndiag j z' z') (cobd_square j h') := by
  obtain ⟨v, rfl⟩ := exists_cobd_of_famClass_eq hz hz' e
  exact famClass_eq n (Steenrod.cupWith_change ndiag_rel j v h') _ _

/-- **The square of the class of a cocycle** `z` of degree `q` is the class of `z ∪_{q-i} z`. -/
theorem sq_famClass (i : ℕ) {z : Cochains (Sing X)} (hz : ∀ m ≠ q, z m = 0) (h : cobd z = 0) :
    sq i (famClass q z h) =
      famClass (q + i) (cupWith ndiag (q - i) z z) (cobd_square (q - i) h) :=
  famClass_square_eq _ _ (exists_famClass_eq _).choose_spec.choose hz _ h
    (exists_famClass_eq _).choose_spec.choose_spec.choose_spec

/-- **The squares are additive.** -/
theorem sq_add (i : ℕ) (x y : H X q) : sq i (x + y) = sq i x + sq i y := by
  obtain ⟨a, ha, h, rfl⟩ := exists_famClass_eq x
  obtain ⟨b, hb, h', rfl⟩ := exists_famClass_eq y
  have hab : cobd (a + b) = 0 := by rw [map_add, h, h', add_zero]
  have hs : ∀ m ≠ q, (a + b) m = 0 := fun m hm => by
    rw [Pi.add_apply, ha m hm, hb m hm, add_zero]
  rw [← famClass_add q h h' hab, sq_famClass i hs, sq_famClass i ha, sq_famClass i hb,
    ← famClass_add _ _ _ (by rw [map_add, cobd_square _ h, cobd_square _ h', add_zero])]
  exact famClass_eq _ (Steenrod.cupWith_add_self ndiag_rel _ h h') _ _

/-- The squares as additive maps. -/
def sqHom (X : Type) [TopologicalSpace X] (q i : ℕ) : H X q →+ H X (q + i) :=
  AddMonoidHom.mk' (sq i) (sq_add i)

@[simp] theorem sqHom_apply (i : ℕ) (x : H X q) : sqHom X q i x = sq i x := rfl

@[simp] theorem sq_zero_right (i : ℕ) : sq i (0 : H X q) = 0 := map_zero (sqHom X q i)

/-- **The squares are natural.** -/
theorem pull_sq (f : C(X, Y)) (i : ℕ) (x : H Y q) :
    pull f R (q + i) (sq i x) = sq i (pull f R q x) := by
  obtain ⟨z, hz, h, rfl⟩ := exists_famClass_eq x
  have hf {c : Cochains (Sing Y)} (h : cobd c = 0) : cobd (pullC (singMap f) c) = 0 := by
    rw [Steenrod.cobd_pullC, h]
    rfl
  have hz' : ∀ m ≠ q, pullC (singMap f) z m = 0 := fun m hm => funext fun s =>
    congrFun (hz m hm) _
  rw [sq_famClass i hz, pull_famClass f _ _ (hf (cobd_square _ h)), pull_famClass f q h (hf h),
    sq_famClass i hz']
  exact famClass_congr _ (congrFun (Steenrod.cupWith_pull (singMap f) _ z z).symm _) _ _

/-- **`Sq⁰` is the identity.** -/
@[simp] theorem sq_zero_eq (x : H X q) : sq 0 x = x := by
  obtain ⟨z, hz, h, rfl⟩ := exists_famClass_eq x
  rw [sq_famClass 0 hz]
  exact famClass_congr q (congrFun (Steenrod.cupWith_ndiag_self hz) q) _ _

/-- **`Sq^q` is the cup square on `H^q`.** -/
theorem sq_self (x : H X q) : sq q x = cup rfl x x := by
  obtain ⟨z, hz, h, rfl⟩ := exists_famClass_eq x
  rw [sq_famClass q hz, cup_famClass rfl hz h h (cobd_cup_zero h h)]
  refine famClass_congr (q + q) ?_ _ _
  rw [Nat.sub_self, cupWith_ndiag_zero]

/-- **`Sqⁱ` vanishes on `H^q` for `i > q`.** -/
theorem sq_eq_zero_of_lt {i : ℕ} (hi : q < i) (x : H X q) : sq i x = 0 := by
  obtain ⟨z, hz, h, rfl⟩ := exists_famClass_eq x
  rw [sq_famClass i hz]
  exact famClass_zero _ (Steenrod.cupWith_ndiag_degree hz hz (by omega)) _

/-- The class of `z ∪ⱼ z` in the degree `2q - j`, for a cocycle `z` of degree `q` and `j ≤ q`, is a
Steenrod square. -/
theorem cls_famClass_square {j : ℕ} (hj : j ≤ q) (hn : n + j = 2 * q) {z : Cochains (Sing X)}
    (hz : ∀ m ≠ q, z m = 0) (h : cobd z = 0) :
    cls n (famClass n (cupWith ndiag j z z) (cobd_square j h)) =
      cls (q + (q - j)) (sq (q - j) (famClass q z h)) := by
  rw [cls_famClass_congr (show n = q + (q - j) by omega), sq_famClass (q - j) hz]
  refine congrArg _ (famClass_congr _ ?_ _ _)
  rw [Nat.sub_sub_self hj]

/-! ### The Cartan formula -/

theorem cup_zero_concentrated {a b : Cochains (Sing X)} (ha : ∀ m ≠ q, a m = 0)
    (hb : ∀ m ≠ r, b m = 0) : ∀ m ≠ q + r, Steenrod.cup 0 a b m = 0 := fun _ hm =>
  Steenrod.cup_zero_degree ha hb hm.symm

/-- **The Cartan formula**, in the ring `H^*(X; 𝔽₂)`:
`Sqⁱ(a ⌣ b) = ∑_{s + t = i} Sqˢ a ⌣ Sqᵗ b`. -/
theorem cls_sq_cup (i : ℕ) (hn : q + r = n) (a : H X q) (b : H X r) :
    (cls (n + i) (sq i (cup hn a b)) : HRing X) =
      ∑ s ∈ Finset.antidiagonal i, cls (q + s.1) (sq s.1 a) * cls (r + s.2) (sq s.2 b) := by
  subst hn
  rcases lt_or_ge (q + r) i with hi | hi
  · rw [sq_eq_zero_of_lt hi, map_zero]
    refine (Finset.sum_eq_zero fun s hs => ?_).symm
    rw [Finset.mem_antidiagonal] at hs
    rcases lt_or_ge q s.1 with h | h
    · rw [sq_eq_zero_of_lt h, map_zero, zero_mul]
    · rw [sq_eq_zero_of_lt (show r < s.2 by omega), map_zero, mul_zero]
  obtain ⟨z, hz, h, rfl⟩ := exists_famClass_eq a
  obtain ⟨y, hy, h', rfl⟩ := exists_famClass_eq b
  let G (s : ℕ × ℕ) : HRing X := cls (q + s.1) (sq s.1 (famClass q z h)) *
    cls (r + s.2) (sq s.2 (famClass r y h'))
  let c (s : ℕ × ℕ) : Cochains (Sing X) :=
    Steenrod.cup 0 (cupWith ndiag s.1 z z) (cupWith ndiag s.2 y y)
  have hc (s : ℕ × ℕ) : cobd (c s) = 0 := cobd_cup_zero (cobd_square _ h) (cobd_square _ h')
  have hsum : cobd (∑ s ∈ Finset.antidiagonal (q + r - i), c s) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun s _ => hc s
  have e1 : (cls (q + r + i) (sq i (cup rfl (famClass q z h) (famClass r y h'))) : HRing X) =
      ∑ s ∈ Finset.antidiagonal (q + r - i),
        cls (q + r + i) (famClass (q + r + i) (c s) (hc s)) := by
    rw [cup_famClass rfl hz h h' (cobd_cup_zero h h'), sq_famClass i (cup_zero_concentrated hz hy),
      ← map_sum, ← famClass_sum _ _ c hc hsum]
    refine congrArg _ (famClass_eq _ (v := Steenrod.cartanHtpy ndiag (q + r - i) z y) ?_ _ _)
    rw [Steenrod.cobd_cartanHtpy Steenrod.isHigherDiagonals_ndiag _ _ _ h h',
      add_comm (cupWith ndiag _ _ _), ← add_assoc, Steenrod.add_self_mod_two, zero_add]
  have e2 (s : ℕ × ℕ) (hs : s ∈ Finset.antidiagonal (q + r - i)) (h1 : s.1 ≤ q) (h2 : s.2 ≤ r) :
      cls (q + r + i) (famClass (q + r + i) (c s) (hc s)) = G (q - s.1, r - s.2) := by
    rw [Finset.mem_antidiagonal] at hs
    have h3 : (q + (q - s.1)) + (r + (r - s.2)) = q + r + i := by omega
    have h4 : ∀ m ≠ q + (q - s.1), cupWith ndiag s.1 z z m = 0 := fun m hm =>
      Steenrod.cupWith_ndiag_degree hz hz (by omega)
    rw [← cup_famClass h3 h4 (cobd_square _ h) (cobd_square _ h') (hc s), ← cls_mul h3,
      cls_famClass_square h1 (by omega) hz h, cls_famClass_square h2 (by omega) hy h']
  have e3 (s : ℕ × ℕ) (hs : q < s.1 ∨ r < s.2) :
      cls (q + r + i) (famClass (q + r + i) (c s) (hc s)) = (0 : HRing X) := by
    have : c s = 0 := by
      rcases hs with hs | hs
      · change Steenrod.cup 0 (cupWith ndiag s.1 z z) _ = 0
        rw [Steenrod.cupWith_ndiag_eq_zero hz hz (Or.inl hs), Steenrod.cup_zero_left]
      · change Steenrod.cup 0 _ (cupWith ndiag s.2 y y) = 0
        rw [Steenrod.cupWith_ndiag_eq_zero hy hy (Or.inl hs), Steenrod.cup_zero_right]
    rw [famClass_zero _ (congrFun this _), map_zero]
  have e4 (s : ℕ × ℕ) (hs : q < s.1 ∨ r < s.2) : G s = 0 := by
    rcases hs with hs | hs
    · change cls _ (sq s.1 _) * _ = _
      rw [sq_eq_zero_of_lt hs, map_zero, zero_mul]
    · change _ * cls _ (sq s.2 _) = _
      rw [sq_eq_zero_of_lt hs, map_zero, mul_zero]
  rw [e1]
  change _ = ∑ s ∈ Finset.antidiagonal i, G s
  rw [← Finset.sum_filter_of_ne (p := fun s : ℕ × ℕ => s.1 ≤ q ∧ s.2 ≤ r) fun s _ hs => by
      by_contra hcon
      exact hs (e3 s (by omega)),
    ← Finset.sum_filter_of_ne (s := Finset.antidiagonal i)
      (p := fun s : ℕ × ℕ => s.1 ≤ q ∧ s.2 ≤ r) fun s _ hs => by
      by_contra hcon
      exact hs (e4 s (by omega))]
  refine Finset.sum_nbij' (fun s => (q - s.1, r - s.2)) (fun s => (q - s.1, r - s.2)) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hs ⊢
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hs ⊢
    omega
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hs
    exact Prod.ext (Nat.sub_sub_self hs.2.1) (Nat.sub_sub_self hs.2.2)
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hs
    exact Prod.ext (Nat.sub_sub_self hs.2.1) (Nat.sub_sub_self hs.2.2)
  · intro s hs
    rw [Finset.mem_filter] at hs
    exact e2 s hs.1 hs.2.1 hs.2.2

end TopComb.Height
