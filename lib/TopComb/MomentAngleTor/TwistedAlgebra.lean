module

public import TopComb.MomentAngleTor.Words
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Abel

/-!
# Exterior algebras and Koszul differentials as functions on finite sets

Let `B` be a commutative ring. The functions from the finite subsets of a linearly ordered set `ι`
to `B` form a ring under the products
`(f * g) J = ∑ s (I, J ∖ I) f I * g (J ∖ I)`, where the sum is over the subsets `I` of `J`, for each
system `s` of signs that is multiplicative for disjoint unions. For the signs of the exterior
algebra this is the exterior algebra over `B` on the generators `u i`, `i ∈ ι`; for the constant
sign `1` it is the algebra `B[v i | i ∈ ι] / (v i ^ 2)` for a finite set `ι`. For elements `v i` of
`B` the exterior algebra has the Koszul differential, the derivation with `u i ↦ v i`.

## Main definitions and statements

* `TopComb.MomentAngleTor.SignSystem`, `TopComb.MomentAngleTor.TwistedAlgebra`: the rings.
* `TopComb.MomentAngleTor.ExtAlgebra`: the exterior algebra.
* `TopComb.MomentAngleTor.SquarefreeAlgebra`: the squarefree algebra, a commutative ring.
* `TopComb.MomentAngleTor.koszulD`, `TopComb.MomentAngleTor.koszulD_mul`,
  `TopComb.MomentAngleTor.koszulD_koszulD`: the Koszul differential.
-/

@[expose] public section

namespace TopComb.MomentAngleTor

open Finset

variable {ι : Type*}

/-- Signs for pairs of finite sets, multiplicative for disjoint unions. -/
structure SignSystem (ι : Type*) [DecidableEq ι] where
  /-- the sign of a pair -/
  s : Finset ι → Finset ι → ℤ
  empty_left : ∀ J, s ∅ J = 1
  empty_right : ∀ I, s I ∅ = 1
  union_left : ∀ {I I'}, Disjoint I I' → ∀ J, s (I ∪ I') J = s I J * s I' J
  union_right : ∀ {J J'}, Disjoint J J' → ∀ I, s I (J ∪ J') = s I J * s I J'

/-- The functions on the finite subsets of `ι` with values in `B`, with the product that is twisted
by the signs `s`. -/
def TwistedAlgebra [DecidableEq ι] (_ : SignSystem ι) (B : Type*) : Type _ := Finset ι → B

namespace TwistedAlgebra

variable [DecidableEq ι] {s : SignSystem ι} {B : Type*}

@[ext] theorem ext {f g : TwistedAlgebra s B} (h : ∀ J, f J = g J) : f = g := funext h

instance [AddCommGroup B] : AddCommGroup (TwistedAlgebra s B) :=
  inferInstanceAs (AddCommGroup (Finset ι → B))

instance {R : Type*} [Semiring R] [AddCommGroup B] [Module R B] : Module R (TwistedAlgebra s B) :=
  inferInstanceAs (Module R (Finset ι → B))

@[simp] theorem add_apply [AddCommGroup B] (f g : TwistedAlgebra s B) (J : Finset ι) :
    (f + g) J = f J + g J := rfl

@[simp] theorem sub_apply [AddCommGroup B] (f g : TwistedAlgebra s B) (J : Finset ι) :
    (f - g) J = f J - g J := rfl

@[simp] theorem neg_apply [AddCommGroup B] (f : TwistedAlgebra s B) (J : Finset ι) :
    (-f) J = -f J := rfl

@[simp] theorem zero_apply [AddCommGroup B] (J : Finset ι) : (0 : TwistedAlgebra s B) J = 0 := rfl

@[simp] theorem smul_apply {R : Type*} [Semiring R] [AddCommGroup B] [Module R B] (r : R)
    (f : TwistedAlgebra s B) (J : Finset ι) : (r • f) J = r • f J := rfl

theorem sum_apply [AddCommGroup B] {κ : Type*} (t : Finset κ) (f : κ → TwistedAlgebra s B)
    (J : Finset ι) : (∑ k ∈ t, f k) J = ∑ k ∈ t, f k J :=
  Finset.sum_apply J t f

variable [CommRing B]

instance : One (TwistedAlgebra s B) := ⟨fun J => if J = ∅ then 1 else 0⟩

instance : Mul (TwistedAlgebra s B) :=
  ⟨fun f g J => ∑ I ∈ J.powerset, s.s I (J \ I) • (f I * g (J \ I))⟩

theorem one_apply (J : Finset ι) : (1 : TwistedAlgebra s B) J = if J = ∅ then 1 else 0 := rfl

theorem mul_apply (f g : TwistedAlgebra s B) (J : Finset ι) :
    (f * g) J = ∑ I ∈ J.powerset, s.s I (J \ I) • (f I * g (J \ I)) := rfl

protected theorem mul_assoc (f g h : TwistedAlgebra s B) : f * g * h = f * (g * h) := by
  ext J
  simp only [mul_apply, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1 \ x.2⟩) (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, I'⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 subset_rfl⟩
  · rintro ⟨I, I'⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨I, I'⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]
  · rintro ⟨I, I'⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have hd : Disjoint I I' := (disjoint_sdiff).mono_right h.2
    simp only [union_sdiff_cancel_left hd]
  · rintro ⟨I, I'⟩ h
    simp only [mem_sigma, mem_powerset] at h
    obtain ⟨hI, hI'⟩ := h
    have e₁ : (J \ I') \ (I \ I') = J \ I := by
      ext i
      have := @hI' i
      simp only [mem_sdiff]
      tauto
    have e₂ : J \ I' = (I \ I') ∪ (J \ I) := by
      ext i
      have h₁ := @hI i
      have h₂ := @hI' i
      simp only [mem_sdiff, mem_union]
      tauto
    have hd : Disjoint (I \ I') (J \ I) := disjoint_sdiff.mono_left sdiff_subset
    have h₁ : s.s I (J \ I) = s.s I' (J \ I) * s.s (I \ I') (J \ I) := by
      rw [← s.union_left disjoint_sdiff, union_sdiff_of_subset hI']
    have h₂ : s.s I' (J \ I') = s.s I' (I \ I') * s.s I' (J \ I) := by
      rw [e₂, s.union_right hd]
    dsimp only
    rw [e₁, h₁, h₂]
    simp only [zsmul_eq_mul, Int.cast_mul]
    ring

instance : Ring (TwistedAlgebra s B) where
  __ := (inferInstance : AddCommGroup (TwistedAlgebra s B))
  zero_mul f := by ext J; simp [mul_apply]
  mul_zero f := by ext J; simp [mul_apply]
  left_distrib f g h := by ext J; simp [mul_apply, mul_add, sum_add_distrib]
  right_distrib f g h := by ext J; simp [mul_apply, add_mul, sum_add_distrib]
  mul_assoc := TwistedAlgebra.mul_assoc
  one_mul f := by
    ext J
    rw [mul_apply, Finset.sum_eq_single ∅]
    · simp [one_apply, s.empty_left]
    · intro I _ hI
      simp [one_apply, hI]
    · simp
  mul_one f := by
    ext J
    rw [mul_apply, Finset.sum_eq_single J]
    · simp [one_apply, s.empty_right]
    · intro I hI hne
      have : J \ I ≠ ∅ := fun h => hne
        (Finset.Subset.antisymm (mem_powerset.mp hI) (sdiff_eq_empty_iff_subset.mp h))
      simp [one_apply, this]
    · simp

instance {R : Type*} [CommRing R] [Algebra R B] : Algebra R (TwistedAlgebra s B) :=
  Algebra.ofModule
    (fun r f g => by
      ext J
      simp only [mul_apply, smul_apply, Finset.smul_sum]
      exact sum_congr rfl fun I _ => by rw [smul_mul_assoc, smul_comm])
    (fun r f g => by
      ext J
      simp only [mul_apply, smul_apply, Finset.smul_sum]
      exact sum_congr rfl fun I _ => by rw [mul_smul_comm, smul_comm])

/-- A ring map `B → C` induces a map of the twisted algebras. -/
def map {C : Type*} [CommRing C] (s : SignSystem ι) (e : B →+* C) :
    TwistedAlgebra s B →+* TwistedAlgebra s C where
  toFun f J := e (f J)
  map_zero' := funext fun _ => map_zero e
  map_add' f g := funext fun _ => map_add e _ _
  map_one' := by
    ext J
    change e (if J = ∅ then 1 else 0) = if J = ∅ then 1 else 0
    split_ifs <;> simp
  map_mul' f g := by
    ext J
    change e (∑ I ∈ J.powerset, s.s I (J \ I) • (f I * g (J \ I))) =
      ∑ I ∈ J.powerset, s.s I (J \ I) • (e (f I) * e (g (J \ I)))
    simp only [map_sum, map_zsmul, map_mul]

@[simp] theorem map_apply {C : Type*} [CommRing C] (e : B →+* C) (f : TwistedAlgebra s B)
    (J : Finset ι) : map s e f J = e (f J) := rfl

/-- The functions that vanish on a family of finite sets that is closed under subsets form a
two-sided ideal: the products from the left. -/
theorem mul_apply_eq_zero_of_right {f g : TwistedAlgebra s B} {J : Finset ι}
    (h : ∀ I ⊆ J, g I = 0) : (f * g) J = 0 :=
  Finset.sum_eq_zero fun I _ => by rw [h _ sdiff_subset, mul_zero, smul_zero]

theorem mul_apply_eq_zero_of_left {f g : TwistedAlgebra s B} {J : Finset ι}
    (h : ∀ I ⊆ J, f I = 0) : (f * g) J = 0 :=
  Finset.sum_eq_zero fun I hI => by rw [h _ (mem_powerset.mp hI), zero_mul, smul_zero]

end TwistedAlgebra

/-! ### The squarefree algebra -/

/-- The constant sign `1`. -/
def trivialSigns (ι : Type*) [DecidableEq ι] : SignSystem ι where
  s _ _ := 1
  empty_left _ := rfl
  empty_right _ := rfl
  union_left _ _ := rfl
  union_right _ _ := rfl

/-- **The squarefree algebra** `R[v i | i ∈ ι] / (v i ^ 2)`: the function `f` is the sum of the
products `f ρ • ∏ v i` over `i ∈ ρ`. -/
abbrev SquarefreeAlgebra (ι : Type*) [DecidableEq ι] (R : Type*) : Type _ :=
  TwistedAlgebra (trivialSigns ι) R

namespace SquarefreeAlgebra

variable [DecidableEq ι] {R : Type*} [CommRing R]

theorem mul_apply (f g : SquarefreeAlgebra ι R) (J : Finset ι) :
    (f * g) J = ∑ I ∈ J.powerset, f I * g (J \ I) :=
  Finset.sum_congr rfl fun _ _ => one_zsmul _

instance : CommRing (SquarefreeAlgebra ι R) where
  mul_comm f g := by
    ext J
    rw [mul_apply, mul_apply]
    refine Finset.sum_bij' (fun I _ => J \ I) (fun I _ => J \ I) ?_ ?_ ?_ ?_ ?_ <;>
      intro I hI <;> have h := mem_powerset.mp hI
    · exact mem_powerset.mpr sdiff_subset
    · exact mem_powerset.mpr sdiff_subset
    · exact Finset.sdiff_sdiff_eq_self h
    · exact Finset.sdiff_sdiff_eq_self h
    · change f I * g (J \ I) = g (J \ I) * f (J \ (J \ I))
      rw [Finset.sdiff_sdiff_eq_self h, mul_comm]

/-- The generator `v i`. -/
def gen (R : Type*) [CommRing R] (i : ι) : SquarefreeAlgebra ι R := fun J =>
  if J = {i} then 1 else 0

theorem gen_mul_apply (i : ι) (f : SquarefreeAlgebra ι R) (J : Finset ι) :
    (gen R i * f) J = if i ∈ J then f (J.erase i) else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single {i}, gen, ite_eq_left rfl, one_mul, sdiff_singleton_eq_erase]
    · intro I _ hI
      rw [gen, ite_eq_right hI, zero_mul]
    · intro h'
      exact absurd (mem_powerset.mpr (singleton_subset_iff.mpr h)) h'
  · refine Finset.sum_eq_zero fun I hI => ?_
    rw [gen, ite_eq_right, zero_mul]
    rintro rfl
    exact h (singleton_subset_iff.mp (mem_powerset.mp hI))

end SquarefreeAlgebra

/-! ### The exterior algebra -/

variable [LinearOrder ι]

theorem swapSign_union_left (R : Type*) [CommRing R] {I I' : Finset ι} (h : Disjoint I I')
    (J : Finset ι) : swapSign R (I ∪ I') J = swapSign R I J * swapSign R I' J := prod_union h

theorem swapSign_union_right (R : Type*) [CommRing R] {J J' : Finset ι} (h : Disjoint J J')
    (I : Finset ι) : swapSign R I (J ∪ J') = swapSign R I J * swapSign R I J' := by
  rw [swapSign, swapSign, swapSign, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => low_union R i h

/-- The signs of the exterior algebra. -/
def extSigns (ι : Type*) [LinearOrder ι] : SignSystem ι where
  s := swapSign ℤ
  empty_left _ := prod_empty
  empty_right _ := prod_eq_one fun i _ => low_empty ℤ i
  union_left h J := swapSign_union_left ℤ h J
  union_right h I := swapSign_union_right ℤ h I

/-- **The exterior algebra** over `B` with the generators `u i` for `i ∈ ι`: the function `f` is the
sum of the products `f J • ∏ u i` over `i ∈ J`, in the order of `ι`. -/
abbrev ExtAlgebra (ι : Type*) [LinearOrder ι] (B : Type*) : Type _ :=
  TwistedAlgebra (extSigns ι) B

theorem low_cast (R : Type*) [CommRing R] (x : ι) (S : Finset ι) :
    ((low ℤ x S : ℤ) : R) = low R x S := by simp [low]

theorem swapSign_cast (R : Type*) [CommRing R] (I J : Finset ι) :
    ((swapSign ℤ I J : ℤ) : R) = swapSign R I J := by
  simp [swapSign, low_cast]

section Koszul

variable {B : Type*} [CommRing B]

/-- The sign of the exterior degree. -/
def extEps (f : ExtAlgebra ι B) : ExtAlgebra ι B := fun J => (-1) ^ #J * f J

theorem extEps_apply (f : ExtAlgebra ι B) (J : Finset ι) : extEps f J = (-1) ^ #J * f J := rfl

variable [Fintype ι]

/-- **The Koszul differential** for elements `v i` of `B`: the derivation with `u i ↦ v i`. -/
def koszulD (v : ι → B) : ExtAlgebra ι B →ₗ[B] ExtAlgebra ι B where
  toFun f J := ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J))
  map_add' f g := by
    ext J
    change ∑ i ∈ Jᶜ, low B i J * (v i * (f (insert i J) + g (insert i J))) =
      ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J)) + ∑ i ∈ Jᶜ, low B i J * (v i * g (insert i J))
    simp only [mul_add, sum_add_distrib]
  map_smul' r f := by
    ext J
    change ∑ i ∈ Jᶜ, low B i J * (v i * (r * f (insert i J))) =
      r * ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J))
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem koszulD_apply (v : ι → B) (f : ExtAlgebra ι B) (J : Finset ι) :
    koszulD v f J = ∑ i ∈ Jᶜ, low B i J * (v i * f (insert i J)) := rfl

/-- The sum over the pairs of different elements changes its sign under the exchange. -/
theorem koszulD_koszulD (v : ι → B) (f : ExtAlgebra ι B) : koszulD v (koszulD v f) = 0 := by
  ext J
  simp only [koszulD_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', TwistedAlgebra.zero_apply]
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h
    have hl := low_mul_low B h.2.1 h.2.2 h.1
    dsimp only
    rw [Finset.insert_comm i j]
    linear_combination (v i * v j * f (insert j (insert i J))) * hl
  · rintro ⟨i, j⟩ h _ h'
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h
    exact h.2.1 (congrArg Sigma.fst h')
  · rintro ⟨i, j⟩ h
    simp only [mem_sigma, mem_compl, mem_insert, not_or] at h ⊢
    exact ⟨h.2.2, fun e => h.2.1 e.symm, h.1⟩
  · rintro ⟨i, j⟩ _
    rfl

omit [Fintype ι] in
theorem low_mul_swapSign {i : ι} {I : Finset ι} (hi : i ∉ I) (J : Finset ι) (hJ : i ∉ J) :
    low B i I * swapSign B I (insert i J) = (-1) ^ #I * swapSign B I J := by
  have h : swapSign B I (insert i J) = (∏ j ∈ I, if i < j then (-1 : B) else 1) *
      swapSign B I J := by
    rw [swapSign, swapSign, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => low_insert B j hJ
  have h' : low B i I * (∏ j ∈ I, if i < j then (-1 : B) else 1) = (-1) ^ #I := by
    rw [low, prod_ite, prod_const, prod_const, one_pow, mul_one, ← pow_add]
    congr 1
    rw [← card_union_of_disjoint, ← filter_or, filter_true_of_mem]
    · intro j hj
      exact lt_or_gt_of_ne fun h => hi (h ▸ hj)
    · exact disjoint_filter.mpr fun j _ h h' => h.asymm h'
  rw [h, ← mul_assoc, h']

omit [Fintype ι] in
theorem ext_mul_apply (f g : ExtAlgebra ι B) (J : Finset ι) :
    (f * g) J = ∑ I ∈ J.powerset, swapSign B I (J \ I) * (f I * g (J \ I)) :=
  Finset.sum_congr rfl fun I _ => by rw [zsmul_eq_mul]; exact congrArg (· * _) (swapSign_cast B _ _)

/-- **The Leibniz rule for the Koszul differential.** -/
theorem koszulD_mul (v : ι → B) (f g : ExtAlgebra ι B) :
    koszulD v (f * g) = koszulD v f * g + extEps f * koszulD v g := by
  ext J
  rw [TwistedAlgebra.add_apply, koszulD_apply, ext_mul_apply, ext_mul_apply]
  have h (i : ι) (hi : i ∈ Jᶜ) : low B i J * (v i * (f * g) (insert i J)) =
      (∑ I ∈ J.powerset, low B i I * swapSign B I (J \ I) * v i * f (insert i I) * g (J \ I)) +
      ∑ I ∈ J.powerset, (-1) ^ #I * swapSign B I (J \ I) * low B i (J \ I) * v i * f I *
        g (insert i (J \ I)) := by
    have hi' := mem_compl.mp hi
    rw [ext_mul_apply, sum_powerset_insert hi', add_comm, mul_add, mul_add, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hJ {I : Finset ι} (hI : I ∈ J.powerset) :
        low B i J = low B i I * low B i (J \ I) := by
      rw [← low_union B i disjoint_sdiff, union_sdiff_of_subset (mem_powerset.mp hI)]
    refine congrArg₂ (· + ·) (sum_congr rfl fun I hI => ?_) (sum_congr rfl fun I hI => ?_)
    · have hiI : i ∉ I := fun h => hi' (mem_powerset.mp hI h)
      have e : insert i J \ insert i I = J \ I := by
        ext j
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨h | h, h₁, h₂⟩
          · exact absurd h h₁
          · exact ⟨h, h₂⟩
        · rintro ⟨h, h₂⟩
          exact ⟨Or.inr h, fun e => hi' (e ▸ h), h₂⟩
      rw [e, swapSign_insert B hiI, hJ hI]
      linear_combination (low B i I * swapSign B I (J \ I) * v i * f (insert i I) * g (J \ I)) *
        low_mul_self B i (J \ I)
    · have hiI : i ∉ I := fun h => hi' (mem_powerset.mp hI h)
      rw [insert_sdiff_of_notMem _ hiI, hJ hI]
      linear_combination (low B i (J \ I) * v i * f I * g (insert i (J \ I))) *
        low_mul_swapSign (B := B) hiI (J \ I) fun h => hi' (mem_sdiff.mp h).1
  let F : Finset ι → ι → B := fun I i =>
    low B i I * swapSign B I (J \ I) * v i * f (insert i I) * g (J \ I)
  let G : Finset ι → ι → B := fun I i =>
    (-1) ^ #I * swapSign B I (J \ I) * low B i (J \ I) * v i * f I * g (insert i (J \ I))
  have h₁ : ∑ I ∈ J.powerset, swapSign B I (J \ I) * (koszulD v f I * g (J \ I)) =
      ∑ I ∈ J.powerset, ∑ i ∈ Jᶜ, F I i + ∑ I ∈ J.powerset, ∑ i ∈ J \ I, F I i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hIJ := mem_powerset.mp hI
    have e : Iᶜ = Jᶜ ∪ J \ I := by
      ext i
      have := @hIJ i
      simp only [mem_compl, mem_union, mem_sdiff]
      tauto
    rw [koszulD_apply, Finset.sum_mul, Finset.mul_sum, ← sum_union
      (disjoint_compl_left.mono_right sdiff_subset), ← e]
    exact sum_congr rfl fun i _ => by simp only [F]; ring
  have h₂ : ∑ I ∈ J.powerset, swapSign B I (J \ I) * (extEps f I * koszulD v g (J \ I)) =
      ∑ I ∈ J.powerset, ∑ i ∈ Jᶜ, G I i + ∑ I ∈ J.powerset, ∑ i ∈ I, G I i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun I hI => ?_
    have hIJ := mem_powerset.mp hI
    have e : (J \ I)ᶜ = Jᶜ ∪ I := by
      ext i
      have := @hIJ i
      simp only [mem_compl, mem_union, mem_sdiff]
      tauto
    rw [koszulD_apply, Finset.mul_sum, Finset.mul_sum, ← sum_union
      (disjoint_compl_left.mono_right hIJ), ← e]
    exact sum_congr rfl fun i _ => by simp only [G, extEps_apply]; ring
  -- the terms with `i ∈ J` cancel
  have h₃ : ∑ I ∈ J.powerset, ∑ i ∈ J \ I, F I i = -∑ I ∈ J.powerset, ∑ i ∈ I, G I i := by
    rw [Finset.sum_sigma', Finset.sum_sigma', ← sum_neg_distrib]
    refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨I, i⟩ hx
      simp only [mem_sigma, mem_powerset, mem_sdiff] at hx ⊢
      exact ⟨insert_subset hx.2.1 hx.1, mem_insert_self _ _⟩
    · rintro ⟨I, i⟩ hx
      simp only [mem_sigma, mem_powerset, mem_sdiff] at hx ⊢
      exact ⟨(erase_subset _ _).trans hx.1, hx.1 hx.2, notMem_erase _ _⟩
    · rintro ⟨I, i⟩ hx
      simp only [mem_sigma, mem_powerset, mem_sdiff] at hx
      simp only [erase_insert hx.2.2]
    · rintro ⟨I, i⟩ hx
      simp only [mem_sigma, mem_powerset] at hx
      simp only [insert_erase hx.2]
    · rintro ⟨I, i⟩ hx
      simp only [mem_sigma, mem_powerset, mem_sdiff] at hx
      obtain ⟨-, hiJ, hiI⟩ := hx
      have hi' : i ∉ J \ insert i I := by simp
      have e : J \ I = insert i (J \ insert i I) := by
        ext j
        simp only [mem_sdiff, mem_insert, not_or]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · by_cases hj : j = i
          · exact Or.inl hj
          · exact Or.inr ⟨h.1, hj, h.2⟩
        · rcases h with rfl | h
          · exact ⟨hiJ, hiI⟩
          · exact ⟨h.1, h.2.2⟩
      simp only [F, G]
      rw [swapSign_insert B hiI, card_insert_of_notMem hiI, e, pow_succ]
      linear_combination (v i * f (insert i I) * g (insert i (J \ insert i I))) *
        low_mul_swapSign (B := B) hiI (J \ insert i I) hi' - ((-1) ^ #I * v i * f (insert i I) *
          g (insert i (J \ insert i I)) * swapSign B I (J \ insert i I)) *
            low_mul_self B i (J \ insert i I)
  rw [sum_congr rfl h, sum_add_distrib, sum_comm, sum_comm (s := Jᶜ), h₁, h₂, h₃]
  simp only [F, G]
  ring

end Koszul

end TopComb.MomentAngleTor
