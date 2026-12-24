module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Tactic.Abel

/-!
# Linked elements of an augmented double complex

Let `C p q` be a double complex of modules with commuting differentials `d : C p q → C (p+1) q` and
`D : C p q → C p (q+1)`, augmented by complexes `A q` and `B p` through `ε : A q → C 0 q` and
`η : B p → C p 0` (`TopComb.Cech.AugmentedDouble`), such that all augmented rows and columns are
exact. Then the cohomology groups of `A` and `B` are isomorphic. This file describes the
isomorphism by elements.

* `AugmentedDouble.Link a p q y`: the element `y ∈ C p q` is connected with `a ∈ A m` by a chain
  of elements: `Link a 0 m (ε a)`, and `Link a p (q+1) (D w)` implies `Link a (p+1) q (d w)`.
* `AugmentedDouble.exists_link_left`: for every cocycle `z ∈ B m` there is a cocycle `a ∈ A m` with
  `Link a m 0 (η z)`, and conversely (`AugmentedDouble.exists_link_right`).
* `AugmentedDouble.exists_eq_left_of_link`, `AugmentedDouble.exists_eq_right_of_link`: if `a` and
  `z` are linked and one of them is a coboundary, then so is the other.

Hence the pairs of linked cocycles form the graph of an isomorphism `Hᵐ(B) ≅ Hᵐ(A)`. The double
complex of points and members of a covering (C. H. Dowker, *Homology groups of relations*, 1952)
is treated in `TopComb.Cech.AlexanderSpanierDouble`.
-/

@[expose] public section

namespace TopComb.Cech

variable (R : Type*) [CommRing R] (A B : ℕ → Type*) (C : ℕ → ℕ → Type*)
  [∀ q, AddCommGroup (A q)] [∀ q, Module R (A q)] [∀ p, AddCommGroup (B p)] [∀ p, Module R (B p)]
  [∀ p q, AddCommGroup (C p q)] [∀ p q, Module R (C p q)]

/-- **An augmented double complex with exact rows and columns**: commuting differentials `d` and
`D` on `C p q`, and augmentations `ε` and `η` by complexes `A` and `B`. -/
structure AugmentedDouble where
  /-- The differential of `A`. -/
  δA : ∀ q, A q →ₗ[R] A (q + 1)
  /-- The differential of `B`. -/
  δB : ∀ p, B p →ₗ[R] B (p + 1)
  /-- The differential in the first direction. -/
  d : ∀ p q, C p q →ₗ[R] C (p + 1) q
  /-- The differential in the second direction. -/
  D : ∀ p q, C p q →ₗ[R] C p (q + 1)
  /-- The augmentation of the columns. -/
  ε : ∀ q, A q →ₗ[R] C 0 q
  /-- The augmentation of the rows. -/
  η : ∀ p, B p →ₗ[R] C p 0
  /-- The square of `d` is zero. -/
  d_d : ∀ p q c, d (p + 1) q (d p q c) = 0
  /-- The square of `D` is zero. -/
  D_D : ∀ p q c, D p (q + 1) (D p q c) = 0
  /-- The differentials commute. -/
  d_D : ∀ p q c, d p (q + 1) (D p q c) = D (p + 1) q (d p q c)
  /-- `ε` commutes with the differentials. -/
  D_ε : ∀ q a, D 0 q (ε q a) = ε (q + 1) (δA q a)
  /-- `η` commutes with the differentials. -/
  d_η : ∀ p b, d p 0 (η p b) = η (p + 1) (δB p b)
  /-- `d ε = 0`. -/
  d_ε : ∀ q a, d 0 q (ε q a) = 0
  /-- `D η = 0`. -/
  D_η : ∀ p b, D p 0 (η p b) = 0
  /-- `ε` is injective. -/
  ε_injective : ∀ q, Function.Injective (ε q)
  /-- `η` is injective. -/
  η_injective : ∀ p, Function.Injective (η p)
  /-- The columns are exact at `C 0 q`. -/
  exists_ε : ∀ q c, d 0 q c = 0 → ∃ a, ε q a = c
  /-- The rows are exact at `C p 0`. -/
  exists_η : ∀ p c, D p 0 c = 0 → ∃ b, η p b = c
  /-- The columns are exact in positive degrees. -/
  exists_d : ∀ p q c, d (p + 1) q c = 0 → ∃ w, d p q w = c
  /-- The rows are exact in positive degrees. -/
  exists_D : ∀ p q c, D p (q + 1) c = 0 → ∃ w, D p q w = c

namespace AugmentedDouble

variable {R A B C} (K : AugmentedDouble R A B C)

/-- **Linked elements**: the element `ε a` is linked with `a`, and if `D w` is linked with `a`, then
so is `d w`. -/
inductive Link {m : ℕ} (a : A m) : ∀ p q, C p q → Prop
  | base : Link a 0 m (K.ε m a)
  | step {p q : ℕ} (w : C p q) (h : Link a p (q + 1) (K.D p q w)) : Link a (p + 1) q (K.d p q w)

variable {K} {m : ℕ}

theorem Link.add_eq {a : A m} {p q : ℕ} {y : C p q} (h : K.Link a p q y) : p + q = m := by
  induction h with
  | base => exact zero_add m
  | step w _ ih => omega

theorem link_zero_iff {a : A m} {y : C 0 m} : K.Link a 0 m y ↔ y = K.ε m a :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .base⟩

theorem Link.exists_step {a : A m} {p q : ℕ} {y : C (p + 1) q} (h : K.Link a (p + 1) q y) :
    ∃ w, K.d p q w = y ∧ K.Link a p (q + 1) (K.D p q w) := by
  cases h with
  | step w h => exact ⟨w, rfl, h⟩

theorem Link.add {a a' : A m} {p q : ℕ} {y y' : C p q} (h : K.Link a p q y)
    (h' : K.Link a' p q y') : K.Link (a + a') p q (y + y') := by
  induction h with
  | base => rw [link_zero_iff.1 h', ← map_add]; exact .base
  | step w _ ih =>
    obtain ⟨w', rfl, hw'⟩ := h'.exists_step
    rw [← map_add]
    exact .step _ (by rw [map_add]; exact ih hw')

theorem Link.smul {a : A m} {p q : ℕ} {y : C p q} (r : R) (h : K.Link a p q y) :
    K.Link (r • a) p q (r • y) := by
  induction h with
  | base => rw [← map_smul]; exact .base
  | step w _ ih =>
    rw [← map_smul]
    exact .step _ (by rw [map_smul]; exact ih)

theorem Link.neg {a : A m} {p q : ℕ} {y : C p q} (h : K.Link a p q y) :
    K.Link (-a) p q (-y) := by
  have := h.smul (-1 : R)
  rwa [neg_one_smul, neg_one_smul] at this

theorem Link.zsmul {a : A m} {p q : ℕ} {y : C p q} (k : ℤ) (h : K.Link a p q y) :
    K.Link (k • a) p q (k • y) := by
  have := h.smul (k : R)
  rwa [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul] at this

/-- **Links are functorial** for maps that commute with `ε`, `d` and `D`. -/
theorem Link.map {R' : Type*} [CommRing R'] {A' B' : ℕ → Type*} {C' : ℕ → ℕ → Type*}
    [∀ q, AddCommGroup (A' q)] [∀ q, Module R' (A' q)] [∀ p, AddCommGroup (B' p)]
    [∀ p, Module R' (B' p)] [∀ p q, AddCommGroup (C' p q)] [∀ p q, Module R' (C' p q)]
    {K' : AugmentedDouble R' A' B' C'} (α : ∀ q, A q → A' q) (γ : ∀ p q, C p q → C' p q)
    (hε : ∀ q a, γ 0 q (K.ε q a) = K'.ε q (α q a))
    (hd : ∀ p q c, γ (p + 1) q (K.d p q c) = K'.d p q (γ p q c))
    (hD : ∀ p q c, γ p (q + 1) (K.D p q c) = K'.D p q (γ p q c))
    {a : A m} {p q : ℕ} {y : C p q} (h : K.Link a p q y) : K'.Link (α m a) p q (γ p q y) := by
  induction h with
  | base => rw [hε]; exact .base
  | step w _ ih => rw [hd]; exact .step _ (by rw [← hD]; exact ih)

theorem exists_link_of_closed {p q : ℕ} (hm : p + q = m) (y : C p q) (hd : K.d p q y = 0)
    (hD : K.D p q y = 0) : ∃ a : A m, K.δA m a = 0 ∧ K.Link a p q y := by
  induction p generalizing q with
  | zero =>
    obtain rfl : q = m := by omega
    obtain ⟨a, rfl⟩ := K.exists_ε q y hd
    refine ⟨a, K.ε_injective _ ?_, .base⟩
    rw [← K.D_ε, hD, map_zero]
  | succ p ih =>
    obtain ⟨w, rfl⟩ := K.exists_d p q y hd
    obtain ⟨a, ha, h⟩ := ih (q := q + 1) (by omega) (K.D p q w) (by rw [K.d_D, hD]) (K.D_D _ _ _)
    exact ⟨a, ha, .step w h⟩

/-- **Every cocycle of `B` is linked with a cocycle of `A`.** -/
theorem exists_link_left (z : B m) (hz : K.δB m z = 0) :
    ∃ a : A m, K.δA m a = 0 ∧ K.Link a m 0 (K.η m z) :=
  exists_link_of_closed (add_zero m) _ (by rw [K.d_η, hz, map_zero]) (K.D_η _ _)

theorem Link.exists_η {a : A m} {p q : ℕ} {y : C p q} (h : K.Link a p q y) (hd : K.d p q y = 0)
    (hD : K.D p q y = 0) : ∃ z : B m, K.δB m z = 0 ∧ K.Link a m 0 (K.η m z) := by
  induction q generalizing p with
  | zero =>
    obtain rfl : p = m := by have := h.add_eq; omega
    obtain ⟨z, rfl⟩ := K.exists_η p y hD
    refine ⟨z, K.η_injective _ ?_, h⟩
    rw [← K.d_η, hd, map_zero]
  | succ q ih =>
    obtain ⟨w, rfl⟩ := K.exists_D p q y hD
    exact ih (.step w h) (K.d_d _ _ _) (by rw [← K.d_D, hd])

/-- **Every cocycle of `A` is linked with a cocycle of `B`.** -/
theorem exists_link_right (a : A m) (ha : K.δA m a = 0) :
    ∃ z : B m, K.δB m z = 0 ∧ K.Link a m 0 (K.η m z) :=
  Link.exists_η (.base (a := a)) (K.d_ε _ _) (by rw [K.D_ε, ha, map_zero])

theorem exists_eq_δA_of_link {n : ℕ} {a : A (n + 1)} {p q : ℕ} {w : C p q} (hw : K.d p q w = 0)
    (h : K.Link a p (q + 1) (K.D p q w)) : ∃ c, a = K.δA n c := by
  induction p generalizing q with
  | zero =>
    obtain rfl : q = n := by have := h.add_eq; omega
    obtain ⟨c, rfl⟩ := K.exists_ε q w hw
    refine ⟨c, K.ε_injective _ ?_⟩
    rw [← K.D_ε]
    exact (link_zero_iff.1 h).symm
  | succ p ih =>
    obtain ⟨u, rfl⟩ := K.exists_d p q w hw
    obtain ⟨w', hw', h'⟩ := h.exists_step
    refine ih (w := w' - K.D p q u) ?_ ?_
    · rw [map_sub, hw', K.d_D, sub_self]
    · rwa [map_sub, K.D_D, sub_zero]

/-- **If a coboundary of `B` is linked with `a`, then `a` is a coboundary.** -/
theorem exists_eq_left_of_link {n : ℕ} {a : A (n + 1)} (b : B n)
    (h : K.Link a (n + 1) 0 (K.η (n + 1) (K.δB n b))) : ∃ c, a = K.δA n c := by
  obtain ⟨w, hw, h⟩ := h.exists_step
  refine exists_eq_δA_of_link (w := w - K.η n b) ?_ ?_
  · rw [map_sub, hw, K.d_η, sub_self]
  · rwa [map_sub, K.D_η, sub_zero]

theorem exists_eq_D_of_link {n : ℕ} {c : A n} {p q : ℕ} {y : C p (q + 1)}
    (h : K.Link (K.δA n c) p (q + 1) y) : ∃ v, y = K.D p q v ∧ K.d p q v = 0 := by
  induction p generalizing q with
  | zero =>
    obtain rfl : q = n := by have := h.add_eq; omega
    exact ⟨K.ε q c, by rw [K.D_ε]; exact link_zero_iff.1 h, K.d_ε _ _⟩
  | succ p ih =>
    obtain ⟨w, rfl, hw⟩ := h.exists_step
    obtain ⟨v, hv, hv'⟩ := ih hw
    obtain ⟨u, hu⟩ := K.exists_D p q (w - v) (by rw [map_sub, hv, sub_self])
    refine ⟨K.d p q u, ?_, K.d_d _ _ _⟩
    rw [← K.d_D, hu, map_sub, hv', sub_zero]

/-- **If a coboundary of `A` is linked with `z`, then `z` is a coboundary.** -/
theorem exists_eq_right_of_link {n : ℕ} {z : B (n + 1)} (c : A n)
    (h : K.Link (K.δA n c) (n + 1) 0 (K.η (n + 1) z)) : ∃ b, z = K.δB n b := by
  obtain ⟨w, hw, h⟩ := h.exists_step
  obtain ⟨v, hv, hv'⟩ := exists_eq_D_of_link h
  obtain ⟨b, hb⟩ := K.exists_η n (w - v) (by rw [map_sub, hv, sub_self])
  refine ⟨b, K.η_injective _ ?_⟩
  rw [← K.d_η, hb, map_sub, hv', sub_zero, hw]

/-- In degree `0` linked elements vanish together. -/
theorem eq_zero_iff_of_link_zero {a : A 0} {z : B 0} (h : K.Link a 0 0 (K.η 0 z)) :
    a = 0 ↔ z = 0 := by
  have h' := link_zero_iff.1 h
  refine ⟨fun ha => K.η_injective _ ?_, fun hz => K.ε_injective _ ?_⟩
  · rw [h', ha, map_zero, map_zero]
  · rw [← h', hz, map_zero, map_zero]

/-- **Links and connecting maps.** Let `ι` include the double complex `K'` in `K`, and let `κ` map
`K` to `K''`, such that the elements of `K` with image zero in `K''` come from `K'`, and every
element of `K''` lifts. If `y ∈ K''` is linked with `κ a`, `t ∈ K` is a lift of `y` with `D t = 0`,
`ι b = δ a` and `ι s = d t`, then `s` is linked with `(-1)^(p+1) b`. -/
theorem Link.connecting {A' B' A'' B'' : ℕ → Type*} {C' C'' : ℕ → ℕ → Type*}
    [∀ q, AddCommGroup (A' q)] [∀ q, Module R (A' q)] [∀ p, AddCommGroup (B' p)]
    [∀ p, Module R (B' p)] [∀ p q, AddCommGroup (C' p q)] [∀ p q, Module R (C' p q)]
    [∀ q, AddCommGroup (A'' q)] [∀ q, Module R (A'' q)] [∀ p, AddCommGroup (B'' p)]
    [∀ p, Module R (B'' p)] [∀ p q, AddCommGroup (C'' p q)] [∀ p q, Module R (C'' p q)]
    {K' : AugmentedDouble R A' B' C'} {K'' : AugmentedDouble R A'' B'' C''}
    (ια : ∀ q, A' q →ₗ[R] A q) (ιγ : ∀ p q, C' p q →ₗ[R] C p q)
    (hιε : ∀ q a, ιγ 0 q (K'.ε q a) = K.ε q (ια q a))
    (hιd : ∀ p q c, ιγ (p + 1) q (K'.d p q c) = K.d p q (ιγ p q c))
    (hιD : ∀ p q c, ιγ p (q + 1) (K'.D p q c) = K.D p q (ιγ p q c))
    (hι : ∀ p q, Function.Injective (ιγ p q))
    (κα : ∀ q, A q →ₗ[R] A'' q) (κγ : ∀ p q, C p q →ₗ[R] C'' p q)
    (hκε : ∀ q a, κγ 0 q (K.ε q a) = K''.ε q (κα q a))
    (hκd : ∀ p q c, κγ (p + 1) q (K.d p q c) = K''.d p q (κγ p q c))
    (hκD : ∀ p q c, κγ p (q + 1) (K.D p q c) = K''.D p q (κγ p q c))
    (hκ : ∀ p q c, κγ p q c = 0 → ∃ c', ιγ p q c' = c) (hκs : ∀ p q c, ∃ c', κγ p q c' = c)
    {a : A m} {b : A' (m + 1)} (hb : ια (m + 1) b = K.δA m a) {p q : ℕ} {y : C'' p q}
    (h : K''.Link (κα m a) p q y) {t : C p q} (ht : κγ p q t = y) (hDt : K.D p q t = 0)
    {s : C' (p + 1) q} (hs : ιγ (p + 1) q s = K.d p q t) :
    K'.Link (((-1 : ℤ) ^ (p + 1)) • b) (p + 1) q s := by
  induction h with
  | base =>
    obtain ⟨e, he⟩ := hκ 0 m (t - K.ε m a) (by rw [map_sub, ht, hκε, sub_self])
    obtain rfl : K'.d 0 m e = s := hι _ _ (by rw [hιd, he, hs, map_sub, K.d_ε, sub_zero])
    refine .step e ?_
    have h' : K'.D 0 m e = K'.ε (m + 1) (-b) := hι _ _ (by
      rw [hιD, he, map_sub, hDt, zero_sub, hιε, map_neg, map_neg, hb, K.D_ε])
    rw [h', zero_add, pow_one, neg_one_smul]
    exact .base
  | @step p q w h ih =>
    obtain ⟨w', hw'⟩ := hκs p q w
    obtain ⟨e, he⟩ := hκ (p + 1) q (t - K.d p q w') (by rw [map_sub, ht, hκd, hw', sub_self])
    obtain rfl : K'.d (p + 1) q e = s := hι _ _ (by
      rw [hιd, he, hs, map_sub, K.d_d, sub_zero])
    have he' : ιγ (p + 1) (q + 1) (-K'.D (p + 1) q e) = K.d p (q + 1) (K.D p q w') := by
      rw [map_neg, hιD, he, map_sub, hDt, zero_sub, neg_neg, K.d_D]
    have h' := (ih (by rw [hκD, hw']) (K.D_D _ _ _) he').neg
    rw [neg_neg] at h'
    refine .step e ?_
    rwa [pow_succ, mul_neg_one, neg_smul]

end AugmentedDouble

end TopComb.Cech
