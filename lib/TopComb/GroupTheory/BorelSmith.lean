module

public import TopComb.GroupTheory.ElementaryQuotient
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Borel–Smith functions

We use integer-valued functions on actual subgroups and require invariance under conjugacy.
A section with elementary abelian quotient of rank two is specified by an epimorphism onto
the plane. Its intermediate subgroups of index p are the inverse images of the lines.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup
open scoped Pointwise Classical

variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime]

/-- Subgroups of order p in the elementary abelian plane. -/
abbrev Line (p : ℕ) := {L : Subgroup (Plane p) // Nat.card L = p}

private theorem line_of_ne_one {x : Plane p} (hx : x ≠ 1) :
    Nat.card (zpowers x) = p := by
  rw [Nat.card_zpowers, orderOf_eq_prime (plane_pow x) hx]

theorem line_index (L : Line p) : L.val.index = p := by
  have h := L.val.index_mul_card
  rw [L.property, card_plane, sq] at h
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos h

theorem unique_line {x : Plane p} (hx : x ≠ 1) : ∃! L : Line p, x ∈ L.val := by
  refine ⟨⟨zpowers x, line_of_ne_one hx⟩, mem_zpowers x, fun L h => Subtype.ext ?_⟩
  exact (Subgroup.eq_of_le_of_card_ge (zpowers_le.mpr h)
    (L.property.trans (line_of_ne_one hx).symm).le).symm

/-- There are exactly p+1 intermediate subgroups, by counting nonzero elements. -/
theorem card_line (p : ℕ) [hp : Fact p.Prime] : Fintype.card (Line p) = p + 1 := by
  have h1 (L : Line p) : ∑ x : Plane p, (if x ∈ L.val then (1 : ℤ) else 0) = p := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact congrArg Nat.cast L.property
  have h2 (x : Plane p) :
      (∑ L : Line p, if x ∈ L.val then (1 : ℤ) else 0) =
        1 + if x = 1 then (Fintype.card (Line p) : ℤ) - 1 else 0 := by
    by_cases hx : x = 1
    · subst x
      simp
    obtain ⟨L, hL, huniq⟩ := unique_line hx
    rw [Finset.sum_eq_single L, ite_eq_left hL, ite_eq_right hx, add_zero]
    · exact fun K _ h => ite_eq_right fun hm => h (huniq K hm)
    · simp
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun L _ => h1 L
  rw [Finset.sum_comm] at h
  simp_rw [h2] at h
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Finset.card_univ, ← Nat.card_eq_fintype_card (α := Plane p),
    card_plane] at h
  simp only [nsmul_eq_mul, mul_one, Nat.cast_pow] at h
  have hpos : (p : ℤ) - 1 ≠ 0 := by have := hp.out.two_le; omega
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply mul_right_cancel₀ hpos
  linear_combination -h

/-- The conjugacy classes whose representatives have cyclic abelianization. -/
def basicClasses (G : Type*) [Group G] : Set (OrbitType G) :=
  {o | IsCyclic (Group.Abelianization o.out)}

/-- Conjugacy classes of cyclic subgroups. -/
def cyclicClasses (G : Type*) [Group G] : Set (OrbitType G) :=
  {o | IsCyclic o.out}

private theorem out_equiv (K : Subgroup G) : Nonempty (K ≃* (OrbitType.mk K).out) := by
  obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk K)).symm
  rw [← hg]
  exact ⟨Subgroup.equivSMul (MulAut.conj g) K⟩

theorem mem_basicClasses (K : Subgroup G) :
    OrbitType.mk K ∈ basicClasses G ↔ IsCyclic (Group.Abelianization K) := by
  obtain ⟨e⟩ := out_equiv K
  exact ⟨cyclic_abelianization_of_surjective e.symm.toMonoidHom e.symm.surjective,
    cyclic_abelianization_of_surjective e.toMonoidHom e.surjective⟩

theorem mem_cyclicClasses (K : Subgroup G) :
    OrbitType.mk K ∈ cyclicClasses G ↔ IsCyclic K := by
  obtain ⟨e⟩ := out_equiv K
  change IsCyclic (OrbitType.mk K).out ↔ _
  exact ⟨fun _ => isCyclic_of_surjective e.symm e.symm.surjective,
    fun _ => isCyclic_of_surjective e e.surjective⟩

theorem basicClasses_eq_cyclicClasses_iff [Finite G] :
    basicClasses G = cyclicClasses G ↔ Group.IsNilpotent G := by
  constructor
  · intro h
    apply nilpotent_of_cyclic_abelianizations
    intro K hc
    rwa [← mem_cyclicClasses, ← h, mem_basicClasses]
  · intro h
    ext o
    refine ⟨fun hc => cyclic_of_cyclic_abelianization (G := o.out) hc, ?_⟩
    intro hc
    have : IsCyclic o.out := hc
    exact isCyclic_of_surjective _ (Group.Abelianization.surjective_of o.out)

/-- The subgroup corresponding to a subgroup of the quotient plane. -/
def pre {K : Subgroup G} (π : K →* Plane p) (L : Subgroup (Plane p)) : Subgroup G :=
  (L.comap π).map K.subtype

/-- The Borel formula on every elementary abelian section of rank two. -/
def PlaneRelation (f : Subgroup G → ℤ) : Prop :=
  ∀ (K : Subgroup G) (p : ℕ) [Fact p.Prime] (π : K →* Plane p), Function.Surjective π →
    f (pre π ⊥) + p * f K = ∑ L : Line p, f (pre π L.val)

/-- The Borel–Smith congruences. For the two even quotients the difference is taken
at the inverse image of the distinguished subgroup of order two. -/
structure IsBorelSmith (f : Subgroup G → ℤ) : Prop where
  invariant : ∀ ⦃H K : Subgroup G⦄, H.IsConjugate K → f H = f K
  plane : PlaneRelation f
  odd : ∀ (K : Subgroup G) (N : Subgroup K) [N.Normal], N.index.Prime → N.index ≠ 2 →
    2 ∣ f (N.map K.subtype) - f K
  four : ∀ (K : Subgroup G) (N : Subgroup K) [N.Normal],
    Nat.card (K ⧸ N) = 4 → IsCyclic (K ⧸ N) → ∀ L : Subgroup (K ⧸ N), Nat.card L = 2 →
    2 ∣ f (N.map K.subtype) - f ((L.comap (QuotientGroup.mk' N)).map K.subtype)
  quaternion : ∀ (K : Subgroup G) (N : Subgroup K) [N.Normal] (k : ℕ),
    Nonempty ((K ⧸ N) ≃* QuaternionGroup (2 ^ (k + 1))) →
    ∀ L : Subgroup (K ⧸ N), Nat.card L = 2 →
    4 ∣ f (N.map K.subtype) - f ((L.comap (QuotientGroup.mk' N)).map K.subtype)

/-- The nonnegativity and monotonicity conditions for p-group sections. -/
def IsMonotone (f : Subgroup G → ℤ) : Prop :=
  (∀ H, 0 ≤ f H) ∧ ∀ (K : Subgroup G) (N : Subgroup K) [N.Normal] (p : ℕ) [Fact p.Prime],
    IsPGroup p (K ⧸ N) → f K ≤ f (N.map K.subtype)


/-- The abelian group of Borel–Smith functions, as a submodule of the integer tables. -/
def functions (G : Type*) [Group G] : Submodule ℤ (Subgroup G → ℤ) where
  carrier := {f | IsBorelSmith f}
  zero_mem' := by
    constructor
    · intros; rfl
    · intro K p hp π hπ; simp
    all_goals intros; simp
  add_mem' := by
    intro f g hf hg
    change IsBorelSmith f at hf
    change IsBorelSmith g at hg
    constructor
    · exact fun _ _ he => congrArg₂ (· + ·) (hf.invariant he) (hg.invariant he)
    · intro K p hp π hπ
      simp only [Pi.add_apply, Finset.sum_add_distrib, ← hf.plane K p π hπ,
        ← hg.plane K p π hπ]
      ring
    · intro K N hn hp h2
      simp only [Pi.add_apply, add_sub_add_comm]
      exact dvd_add (hf.odd K N hp h2) (hg.odd K N hp h2)
    · intro K N hn h4 hc L h2
      simp only [Pi.add_apply, add_sub_add_comm]
      exact dvd_add (hf.four K N h4 hc L h2) (hg.four K N h4 hc L h2)
    · intro K N hn k h L h2
      simp only [Pi.add_apply, add_sub_add_comm]
      exact dvd_add (hf.quaternion K N k h L h2) (hg.quaternion K N k h L h2)
  smul_mem' := by
    intro a f hf
    change IsBorelSmith f at hf
    constructor
    · exact fun _ _ he => congrArg (a • ·) (hf.invariant he)
    · intro K p hp π hπ
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hf.plane K p π hπ]
      ring
    · intro K N hn hp h2
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact dvd_mul_of_dvd_right (hf.odd K N hp h2) _
    · intro K N hn h4 hc L h2
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact dvd_mul_of_dvd_right (hf.four K N h4 hc L h2) _
    · intro K N hn k h L h2
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub]
      exact dvd_mul_of_dvd_right (hf.quaternion K N k h L h2) _

/-- The usual form of the plane relation as a sum of dimension differences. -/
theorem planeRelation_iff (f : Subgroup G → ℤ) :
    PlaneRelation f ↔
      ∀ (K : Subgroup G) (p : ℕ) [Fact p.Prime] (π : K →* Plane p), Function.Surjective π →
        f (pre π ⊥) - f K = ∑ L : Line p, (f (pre π L.val) - f K) := by
  unfold PlaneRelation
  refine forall_congr' fun K => forall_congr' fun p => forall_congr' fun hp =>
    forall_congr' fun π => forall_congr' fun _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_line, nsmul_eq_mul]
  push_cast
  constructor <;> intro h <;> linear_combination h

end TopComb.BorelSmith
