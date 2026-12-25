module

public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RepresentationTheory.Character

/-!
# Semidirect products of groups of prime order with a self-normalizing factor

Let `p ≠ q` be primes and let `G = PQ` be a semidirect product of a normal subgroup `P` of order
`p` and a subgroup `Q` of order `q` which is equal to its normalizer. A representation of `G`
in which no nontrivial element of `P` fixes a nonzero vector has dimension `q · dim V^Q`, and the
isotropy group of each nonzero vector is trivial or conjugate to `Q`. This is Example 5.5 of
Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps* (pp. 114–115).

* `TopComb.IsPrimeSemidirect`: the hypotheses on the pair `(P, Q)`.
* `TopComb.IsPrimeSemidirect.eq_bot_or_exists_conj`: a subgroup which meets `P` trivially is trivial
  or conjugate to `Q`.
* `TopComb.IsPrimeSemidirect.bijective_conj`: every element outside `P` is conjugate, by exactly one
  element of `P`, to an element of `Q`.
* `TopComb.IsPrimeSemidirect.finrank_eq_mul_finrank_invariants`: `dim V = q · dim V^Q`.
-/

@[expose] public section

open Subgroup Module

namespace TopComb

/-- The group `G` is a semidirect product of a normal subgroup `P` of order `p` and a subgroup `Q`
of order `q` which is equal to its normalizer. -/
structure IsPrimeSemidirect (p q : ℕ) {G : Type*} [Group G] (P Q : Subgroup G) : Prop where
  /-- The factor `P` is a normal subgroup. -/
  normal : P.Normal
  /-- The factor `P` has `p` elements. -/
  card_left : Nat.card P = p
  /-- The factor `Q` has `q` elements. -/
  card_right : Nat.card Q = q
  /-- Every element is in a unique way a product of an element of `P` and an element of `Q`. -/
  isComplement : IsComplement' P Q
  /-- The factor `Q` is equal to its normalizer. -/
  normalizer_eq : normalizer (Q : Set G) = Q

namespace IsPrimeSemidirect

variable {p q : ℕ} {G : Type*} [Group G] {P Q : Subgroup G} (h : IsPrimeSemidirect p q P Q)

include h

theorem card_group : Nat.card G = p * q := by
  rw [← h.isComplement.card_mul_card, h.card_left, h.card_right]

theorem index_left (hp : 0 < p) : P.index = q :=
  Nat.eq_of_mul_eq_mul_left hp (by rw [← h.card_group, ← P.card_mul_index, h.card_left])

theorem index_right (hq : 0 < q) : Q.index = p :=
  Nat.eq_of_mul_eq_mul_left hq (by
    rw [mul_comm q p, ← h.card_group, ← Q.card_mul_index, h.card_right])

theorem finite (hp : 0 < p) (hq : 0 < q) : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [h.card_group]; positivity)

variable [Fact p.Prime] [Fact q.Prime]

omit [Fact p.Prime] in
theorem right_ne_bot : Q ≠ ⊥ := by
  rintro rfl
  exact (Fact.out : q.Prime).one_lt.ne (by simpa using h.card_right)

/-- A subgroup which meets `P` trivially is trivial or conjugate to `Q`. -/
theorem eq_bot_or_exists_conj (hpq : p ≠ q) {H : Subgroup G} (hH : Disjoint H P) :
    H = ⊥ ∨ ∃ g : G, Q.map (MulAut.conj g).toMonoidHom = H := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have := h.normal
  have := h.finite hp.pos hq.pos
  have hd : Nat.card H ∣ q := by
    have hi : Function.Injective ((QuotientGroup.mk' P).comp H.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have hx' : (x : G) ∈ P := (QuotientGroup.eq_one_iff (N := P) (x : G)).mp hx
      exact Subtype.ext (disjoint_def.mp hH x.2 hx')
    have := card_dvd_of_injective _ hi
    rwa [← index_eq_card, h.index_left hp.pos] at this
  rcases (Nat.dvd_prime hq).mp hd with h₁ | h₁
  · exact Or.inl ((card_eq_one).mp h₁)
  · right
    have hn {K : Subgroup G} (hK : Nat.card K = q) : ¬ q ∣ K.index := by
      have hm := K.card_mul_index
      rw [hK, h.card_group, mul_comm p q] at hm
      rw [Nat.eq_of_mul_eq_mul_left hq.pos hm]
      exact fun hd => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd).symm
    have hP {K : Subgroup G} (hK : Nat.card K = q) : IsPGroup q K :=
      IsPGroup.of_card (n := 1) (by rw [hK, pow_one])
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G ((hP h.card_right).toSylow (hn h.card_right))
      ((hP h₁).toSylow (hn h₁))
    refine ⟨g, ?_⟩
    have := congrArg (fun S : Sylow q G => (S : Subgroup G)) hg
    rwa [Sylow.coe_subgroup_smul, IsPGroup.toSylow_coe, IsPGroup.toSylow_coe] at this

/-- An element `x` of `P` is trivial if a nontrivial element of `Q` is conjugated by `x` into
`Q`. -/
theorem eq_one_of_conj_mem {x a : G} (hx : x ∈ P) (ha : a ∈ Q) (h1 : a ≠ 1)
    (hc : x * a * x⁻¹ ∈ Q) : x = 1 := by
  have := h.finite (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have hz : zpowers a = Q := by
    refine eq_of_le_of_card_ge (zpowers_le.mpr ha) ?_
    have hd := card_dvd_of_le (zpowers_le.mpr ha)
    rw [h.card_right] at hd ⊢
    refine ((Nat.dvd_prime Fact.out).mp hd).elim (fun h' => (h1 ?_).elim) fun h' => h'.ge
    exact zpowers_eq_bot.mp (card_eq_one.mp h')
  have hm : Q.map (MulAut.conj x).toMonoidHom = Q := by
    refine eq_of_le_of_card_ge ?_ (card_map_of_injective (MulAut.conj x).injective).ge
    conv_lhs => rw [← hz]
    rw [MonoidHom.map_zpowers, zpowers_le]
    exact hc
  have hN : x ∈ Q := by
    rw [← h.normalizer_eq, mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      rw [← SetLike.mem_coe, ← hm]
      exact ⟨y, hy, rfl⟩
    · intro hy
      have : x * y * x⁻¹ ∈ Q.map (MulAut.conj x).toMonoidHom := hm.symm ▸ hy
      obtain ⟨z, hz, he⟩ := this
      rwa [← (MulAut.conj x).injective he]
  exact disjoint_def.mp h.isComplement.disjoint hx hN

/-- **Conjugates of the elements of `Q`.** Every element outside `P` has a unique representation
`x a x⁻¹` with `x ∈ P` and `1 ≠ a ∈ Q`. -/
theorem bijective_conj : Function.Bijective
    (fun u : P × {a : Q // a ≠ 1} => (⟨u.1 * u.2.1 * (u.1 : G)⁻¹, fun hu => u.2.2 (Subtype.ext
      (disjoint_def.mp h.isComplement.disjoint (by
        have := h.normal
        simpa [mul_assoc] using h.normal.conj_mem _ hu (u.1 : G)⁻¹) u.2.1.2))⟩ :
          {g : G // g ∉ P})) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have := h.finite hp.pos hq.pos
  refine Function.Injective.bijective_of_nat_card_le ?_ ?_
  · rintro ⟨x, a, ha⟩ ⟨y, b, hb⟩ he
    have he' : (x : G) * a * (x : G)⁻¹ = y * b * (y : G)⁻¹ := congrArg Subtype.val he
    have hxy : (y : G)⁻¹ * x = 1 := by
      refine h.eq_one_of_conj_mem (P.mul_mem (P.inv_mem y.2) x.2) a.2
        (fun h' => ha (Subtype.ext h')) ?_
      have : (y : G)⁻¹ * x * a * ((y : G)⁻¹ * x)⁻¹ = b := by
        calc _ = (y : G)⁻¹ * (x * a * (x : G)⁻¹) * y := by group
          _ = _ := by rw [he']; group
      rw [this]
      exact b.2
    obtain rfl : y = x := Subtype.ext (inv_mul_eq_one.mp hxy)
    have : a = b := Subtype.ext (by simpa using he')
    subst this
    rfl
  · have h₁ : Nat.card {g : G // g ∉ P} = p * q - p := by
      have := Nat.card_congr (Equiv.sumCompl (· ∈ P))
      rw [Nat.card_sum, h.card_group] at this
      have h' : Nat.card {g // g ∈ P} = p := h.card_left
      omega
    have h₂ : Nat.card {a : Q // a ≠ 1} = q - 1 := by
      have := Nat.card_congr (Equiv.sumCompl (fun a : Q => a = 1))
      rw [Nat.card_sum, h.card_right] at this
      rw [show Nat.card {a : Q // a = 1} = 1 from Nat.card_unique] at this
      change Nat.card {a : Q // ¬a = 1} = _
      omega
    rw [Nat.card_prod, h₁, h₂, h.card_left, Nat.mul_sub_one]

variable {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (ρ : Representation k G V)

omit [Fact p.Prime] [Fact q.Prime] [FiniteDimensional k V] [CharZero k] in
/-- If no nontrivial element of `P` fixes a nonzero vector, then `V^P = 0`. -/
theorem invariants_comp_subtype_eq_bot (hp : 1 < p)
    (hf : ∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0) :
    Representation.invariants (MonoidHom.comp ρ P.subtype) = ⊥ := by
  have : Nontrivial P := by
    rw [← h.card_left] at hp
    have := Nat.finite_of_card_ne_zero (α := P) (by omega)
    exact Finite.one_lt_card_iff_nontrivial.mp hp
  obtain ⟨g, hg⟩ := exists_ne (1 : P)
  exact (Submodule.eq_bot_iff _).mpr fun v hv => hf g g.2 (fun h' => hg (Subtype.ext h')) v
    ((Representation.mem_invariants _ v).mp hv g)

/-- **The dimension of the fixed space of `Q`** (Kushkuley and Balanov, Example 5.5). If no
nontrivial element of `P` fixes a nonzero vector, then `dim V = q · dim V^Q`. The characters of `G`
and of `P` have sum `0`, and all elements outside `P` are conjugate to elements of `Q`. -/
theorem finrank_eq_mul_finrank_invariants (hf : ∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0) :
    finrank k V = q * finrank k (Representation.invariants (MonoidHom.comp ρ Q.subtype)) := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have := h.finite hp.pos hq.pos
  let : Fintype G := Fintype.ofFinite G
  have hinv (K : Type _) [Group K] [Finite K] : (Nat.card K : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  -- the sum of the character over a group is the order times the dimension of the invariants
  have hsum {K : Type _} [Group K] [Fintype K] (σ : Representation k K V) :
      ∑ g, σ.character g = Nat.card K * finrank k σ.invariants := by
    let := invertibleOfNonzero (hinv K)
    rw [← σ.card_inv_mul_sum_char_eq_finrank, mul_inv_cancel_left₀ (hinv K)]
  have hP : ∑ g : P, ρ.character g = 0 := by
    have := hsum (ρ.comp P.subtype)
    rwa [h.invariants_comp_subtype_eq_bot ρ hp.one_lt hf, finrank_bot, Nat.cast_zero, mul_zero]
      at this
  have hG : ∑ g : G, ρ.character g = 0 := by
    have hb : ρ.invariants = ⊥ := eq_bot_iff.mpr
      ((show ρ.invariants ≤ Representation.invariants (MonoidHom.comp ρ P.subtype) from
        fun v hv g => hv g).trans
        (h.invariants_comp_subtype_eq_bot ρ hp.one_lt hf).le)
    rw [hsum ρ, hb, finrank_bot, Nat.cast_zero, mul_zero]
  have hC : ∑ g : {g : G // g ∉ P}, ρ.character g = 0 := by
    have := Fintype.sum_subtype_add_sum_subtype (· ∈ P) ρ.character
    rw [hG] at this
    rwa [show ∑ g : {g : G // g ∈ P}, ρ.character g = 0 from hP, zero_add] at this
  have hQ : ∑ a : {a : Q // a ≠ 1}, ρ.character a = 0 := by
    rw [← (Equiv.ofBijective _ h.bijective_conj).sum_comp] at hC
    simp only [Equiv.ofBijective_apply, Representation.char_conj] at hC
    rw [Fintype.sum_prod_type] at hC
    change ∑ _ : P, ∑ a : {a : Q // a ≠ 1}, ρ.character a = 0 at hC
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      nsmul_eq_mul] at hC
    exact (mul_eq_zero.mp hC).resolve_left (hinv P)
  have hQ' : ∑ a : Q, ρ.character a = finrank k V := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ (1 : Q), hQ, add_zero]
    exact ρ.char_one
  have := hsum (ρ.comp Q.subtype)
  rw [show ∑ g, Representation.character (MonoidHom.comp ρ Q.subtype) g = _ from hQ',
    h.card_right] at this
  exact_mod_cast this

end IsPrimeSemidirect

end TopComb
