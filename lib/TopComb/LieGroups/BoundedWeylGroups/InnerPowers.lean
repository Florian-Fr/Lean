module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Group

/-!
# Automorphisms that fix a normal abelian subgroup

Let `B` be a normal abelian subgroup of finite index `m` in a group `H`, and let `α` be an
automorphism of `H` that fixes `B` pointwise.

* `inv_mul_pow_apply_mem`: the power `α ^ m!` induces the identity on `H/B`.
* `exists_pow_eq_conj_of_inv_mul_mem`: if `α` induces the identity on `H/B`, then `α ^ m` is the
  conjugation by an element of `B`. This expresses that `H¹(H/B; B)` is annihilated by `m`: the map
  `φ(h) = h⁻¹ α(h)` is a crossed homomorphism from `H/B` to `B`, and the product `β` of its values
  satisfies `β = g⁻¹ β g φ(g)ᵐ`.
* `pow_mem_of_commute`: a consequence for an element `a` of the normalizer of a subgroup `H` of `G`,
  if the centralizer of `H` has finite exponent.

Reference: T. tom Dieck, *Transformation Groups* (1987), proof of IV.(6.9).
-/

@[expose] public section

namespace TopComb

section Automorphism

variable {H : Type*} [Group H] {B : Subgroup H} {α : MulAut H}

/-- The powers of an automorphism that fixes `B` pointwise fix `B` pointwise. -/
theorem pow_apply_eq_self_of_forall_mem (hB : ∀ x ∈ B, α x = x) (k : ℕ) :
    ∀ x ∈ B, (α ^ k) x = x := fun x hx => by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, MulAut.mul_apply, hB x hx, ih]

/-- If the automorphism `α` fixes the normal subgroup `B` of finite index `m` pointwise, then
`α ^ m!` induces the identity on `H/B`. -/
theorem inv_mul_pow_apply_mem [B.Normal] (hi : B.index ≠ 0) (hB : ∀ x ∈ B, α x = x) (h : H) :
    h⁻¹ * (α ^ B.index.factorial) h ∈ B := by
  have hfin : Finite (H ⧸ B) := Nat.finite_of_card_ne_zero hi
  have hmap : B.map (α : H →* H) = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hB y hy).symm ▸ hy
    · exact fun hx => ⟨x, hx, hB x hx⟩
  let σ : Equiv.Perm (H ⧸ B) := (QuotientGroup.congr B B α hmap).toEquiv
  have hσ : ∀ (k : ℕ) (x : H), (σ ^ k) (x : H ⧸ B) = ((α ^ k) x : H) := fun k => by
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, MulAut.mul_apply, ← ih]
      rfl
  have h1 : σ ^ B.index.factorial = 1 := by
    have h2 : Nat.card (Equiv.Perm (H ⧸ B)) = B.index.factorial := Nat.card_perm
    rw [← h2, pow_card_eq_one']
  rw [← QuotientGroup.eq, ← hσ, h1]
  rfl

/-- **Crossed homomorphisms.** Let `B` be a normal abelian subgroup of finite index `m` of `H`, and
let the automorphism `α` of `H` induce the identity on `B` and on `H/B`. Then `α ^ m` is the
conjugation by an element of `B`. -/
theorem exists_pow_eq_conj_of_inv_mul_mem [B.Normal] (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (hi : B.index ≠ 0) (hB : ∀ x ∈ B, α x = x) (hα : ∀ h, h⁻¹ * α h ∈ B) :
    ∃ β ∈ B, ∀ g, (α ^ B.index) g = β⁻¹ * g * β := by
  classical
  have hfin : Finite (H ⧸ B) := Nat.finite_of_card_ne_zero hi
  let _ := Fintype.ofFinite (H ⧸ B)
  let _ : CommGroup B :=
    { (inferInstance : Group B) with
      mul_comm := fun x y => Subtype.ext (hcomm x x.2 y y.2) }
  -- The crossed homomorphism `φ(h) = h⁻¹ α(h)` on `H/B`.
  let φ : H ⧸ B → B := Quotient.lift (fun h : H => (⟨h⁻¹ * α h, hα h⟩ : B)) fun h k hhk => by
    have hb : h⁻¹ * k ∈ B := QuotientGroup.leftRel_apply.1 hhk
    refine Subtype.ext ?_
    obtain ⟨b, hbB, rfl⟩ : ∃ b ∈ B, k = h * b := ⟨h⁻¹ * k, hb, by group⟩
    change h⁻¹ * α h = (h * b)⁻¹ * α (h * b)
    rw [map_mul, hB b hbB]
    calc h⁻¹ * α h = b⁻¹ * (b * (h⁻¹ * α h)) := by group
      _ = b⁻¹ * (h⁻¹ * α h * b) := by rw [hcomm b hbB _ (hα h)]
      _ = (h * b)⁻¹ * (α h * b) := by group
  have hφ : ∀ h : H, (φ (h : H ⧸ B) : H) = h⁻¹ * α h := fun h => rfl
  let c : H → (B →* B) := fun g =>
    { toFun := fun x => ⟨g⁻¹ * x * g, by
        simpa using ‹B.Normal›.conj_mem x x.2 g⁻¹⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by
        change g⁻¹ * (x * y : H) * g = g⁻¹ * x * g * (g⁻¹ * y * g)
        group) }
  have hmul : ∀ (x : H ⧸ B) (g : H), φ (x * (g : H ⧸ B)) = c g (φ x) * φ (g : H ⧸ B) := by
    intro x g
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    refine Subtype.ext ?_
    change (h * g)⁻¹ * α (h * g) = g⁻¹ * (h⁻¹ * α h) * g * (g⁻¹ * α g)
    rw [map_mul]
    group
  let β : B := ∏ x, φ x
  have hβ : ∀ g : H, β = c g β * φ (g : H ⧸ B) ^ B.index := fun g => by
    calc β = ∏ x, φ (x * (g : H ⧸ B)) :=
          (Equiv.prod_comp (Equiv.mulRight (g : H ⧸ B)) φ).symm
      _ = c g β * φ (g : H ⧸ B) ^ B.index := by
          simp only [hmul, Finset.prod_mul_distrib, β, map_prod, Finset.prod_const,
            Finset.card_univ]
          rw [← Nat.card_eq_fintype_card]
          rfl
  have hpow : ∀ (g : H) (k : ℕ), (α ^ k) g = g * (φ (g : H ⧸ B) : H) ^ k := fun g k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hB _ (φ (g : H ⧸ B)).2, pow_succ',
        ← mul_assoc, hφ]
      group
  refine ⟨β, β.2, fun g => ?_⟩
  have h1 := congrArg Subtype.val (hβ g)
  change (β : H) = g⁻¹ * β * g * (φ (g : H ⧸ B) : H) ^ B.index at h1
  rw [hpow]
  have h2 : (φ (g : H ⧸ B) : H) ^ B.index = (g⁻¹ * β * g)⁻¹ * β := eq_inv_mul_of_mul_eq h1.symm
  rw [h2]
  group

/-- Let `B` be a normal abelian subgroup of finite index `m` of `H`, and let the automorphism `α`
of `H` fix `B` pointwise. Then `α ^ (m! m)` is the conjugation by an element of `B`. -/
theorem exists_pow_eq_conj [B.Normal] (hcomm : ∀ x ∈ B, ∀ y ∈ B, x * y = y * x)
    (hi : B.index ≠ 0) (hB : ∀ x ∈ B, α x = x) :
    ∃ β ∈ B, ∀ g, (α ^ (B.index.factorial * B.index)) g = β⁻¹ * g * β := by
  simpa only [pow_mul] using exists_pow_eq_conj_of_inv_mul_mem hcomm hi
    (pow_apply_eq_self_of_forall_mem hB _) (inv_mul_pow_apply_mem hi hB)

end Automorphism

variable {G : Type*} [Group G]

/-- **Powers in a subgroup.** Let `H` and `A` be subgroups of a group `G` such that `A` is abelian,
`A` normalizes `H`, `H` normalizes `A`, and `A ∩ H` has index `m`, `0 < m < j`, in `H`. If `xᵉ = 1`
for all `x` in the centralizer of `H`, then `a ^ (j! j! e) ∈ H` for all `a ∈ A`. -/
theorem pow_mem_of_commute {A H : Subgroup G} (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hAH : A ≤ Subgroup.normalizer (H : Set G)) (hHA : H ≤ Subgroup.normalizer (A : Set G))
    {j e : ℕ} (hi : A.relIndex H ≠ 0) (hj : A.relIndex H < j)
    (he : ∀ x ∈ Subgroup.centralizer (H : Set G), x ^ e = 1) {a : G} (ha : a ∈ A) :
    a ^ (j.factorial * j.factorial * e) ∈ H := by
  let B := A.subgroupOf H
  have hBn : B.Normal := ⟨fun x hx g => by
    have := (Subgroup.mem_normalizer_iff.1 (hHA g.2) x).1 hx
    exact this⟩
  let α : MulAut H := Subgroup.normalizerMonoidHom H ⟨a, hAH ha⟩
  have hα : ∀ (k : ℕ) (h : H), ((α ^ k) h : G) = a ^ k * h * (a ^ k)⁻¹ := fun k => by
    induction k with
    | zero => intro h; simp
    | succ k ih =>
      intro h
      rw [pow_succ', MulAut.mul_apply]
      change a * ((α ^ k) h : G) * a⁻¹ = _
      rw [ih, pow_succ']
      group
  obtain ⟨β, hβ, h⟩ := exists_pow_eq_conj (B := B) (α := α)
    (fun x hx y hy => Subtype.ext (hcomm x hx y hy)) hi (fun x hx => by
      refine Subtype.ext ?_
      change a * (x : G) * a⁻¹ = x
      rw [hcomm a ha x hx, mul_inv_cancel_right])
  set k := B.index.factorial * B.index with hk
  have hz : (β : G) * a ^ k ∈ Subgroup.centralizer (H : Set G) := by
    refine Subgroup.mem_centralizer_iff.2 fun g hg => ?_
    have h1 := congrArg Subtype.val (h ⟨g, hg⟩)
    rw [hα] at h1
    change a ^ k * g * (a ^ k)⁻¹ = (β : G)⁻¹ * g * β at h1
    calc g * (β * a ^ k) = β * ((β : G)⁻¹ * g * β) * a ^ k := by group
      _ = β * (a ^ k * g * (a ^ k)⁻¹) * a ^ k := by rw [h1]
      _ = β * a ^ k * g := by group
  have h2 := he _ hz
  have h3 : Commute (β : G) (a ^ k) := Commute.pow_right (hcomm β hβ a ha) k
  rw [h3.mul_pow, ← pow_mul] at h2
  have h4 : a ^ (k * e) ∈ H := by
    rw [← inv_eq_of_mul_eq_one_right h2]
    exact H.inv_mem (H.pow_mem β.2 e)
  have hdvd : k ∣ j.factorial * j.factorial :=
    mul_dvd_mul (Nat.factorial_dvd_factorial hj.le)
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hi) hj.le)
  obtain ⟨l, hl⟩ := hdvd
  rw [hl, mul_right_comm, pow_mul]
  exact H.pow_mem h4 l

end TopComb
