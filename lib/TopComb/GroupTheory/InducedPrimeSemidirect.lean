module

public import TopComb.GroupTheory.SelfNormalizingPrime
public import TopComb.TransformationGroups.VectorBundleSum.RepresentationEmbedding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Irreducible

/-!
# Representations induced from the normal factor of a semidirect product of prime order groups

Let `G = PQ` be a semidirect product as in `TopComb.IsPrimeSemidirect`, and let `τ` be a faithful
one-dimensional representation of the normal subgroup `P` of order `p`. The induced representation
`U` of `G` is irreducible of dimension `q`, no nontrivial element of `P` fixes a nonzero vector of
`U`, and `dim U^Q = 1`. This is Example 5.5 of Kushkuley and Balanov, *Geometric Methods in Degree
Theory for Equivariant Maps* (pp. 114–115).

* `TopComb.IsPrimeSemidirect.isIrreducible_of_finrank_eq`: a representation of dimension `q` in
  which `P` acts freely outside `0` is irreducible.
* `TopComb.IsPrimeSemidirect.eq_zero_of_isIrreducible`: in an irreducible representation on which
  `P` acts nontrivially, `P` acts freely outside `0`.
* `TopComb.IsPrimeSemidirect.induced_properties`: the properties of the induced representation.
* `TopComb.exists_unitary_model_of_finite`: a finite-dimensional complex representation of a finite group is
  equivalent to a unitary representation.
-/

@[expose] public section

open Subgroup Module

namespace TopComb

namespace IsPrimeSemidirect

variable {p q : ℕ} {G : Type*} [Group G] {P Q : Subgroup G} (h : IsPrimeSemidirect p q P Q)
  [Fact p.Prime] [Fact q.Prime]

include h

/-- A representation of dimension `q` in which no nontrivial element of `P` fixes a nonzero vector
is irreducible, since the dimension of every such representation is divisible by `q`. -/
theorem isIrreducible_of_finrank_eq {k V : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] (ρ : Representation k G V)
    (hf : ∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0) (hd : finrank k V = q) :
    ρ.IsIrreducible := by
  have hq := (Fact.out : q.Prime).pos
  have : Nontrivial V := nontrivial_of_finrank_pos (R := k) (by omega)
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⊥, ⊤, fun h' => ?_⟩
    have := congrArg Subrepresentation.toSubmodule h'
    exact bot_ne_top this
  refine IsSimpleOrder.mk fun S => ?_
  have hS := h.finrank_eq_mul_finrank_invariants S.toRepresentation (fun g hg h1 v hv =>
    Subtype.ext (hf g hg h1 v (congrArg Subtype.val hv)))
  have hle : finrank k S.toSubmodule ≤ q := hd ▸ S.toSubmodule.finrank_le
  change finrank k S.toSubmodule = _ at hS
  set n := finrank k (Representation.invariants (MonoidHom.comp S.toRepresentation Q.subtype))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · left
    rw [h0, mul_zero] at hS
    exact Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp hS)
  · right
    have : q ≤ finrank k S.toSubmodule := hS ▸ Nat.le_mul_of_pos_right q h0
    exact Subrepresentation.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (by rw [hd]; exact le_antisymm hle this))

section Induced

variable {k A : Type*} [Field k] [AddCommGroup A] [Module k A] (τ : Representation k P A)
  (hA : finrank k A = 1) (hτ : Function.Injective τ)

omit [Fact p.Prime] [Fact q.Prime] in
include hA hτ in
/-- No nontrivial element of `P` fixes a nonzero vector of the coinduced representation of a
faithful one-dimensional representation of `P`. -/
theorem eq_zero_of_coind_eq {g : G} (hg : g ∈ P) (h1 : g ≠ 1)
    (φ : Representation.coindV P.subtype τ) (hφ : Representation.coind P.subtype τ g φ = φ) :
    φ = 0 := by
  have hn := h.normal
  refine Subtype.ext (funext fun y => ?_)
  let z : P := ⟨y * g * y⁻¹, hn.conj_mem g hg y⟩
  have hz : z ≠ 1 := fun h' => h1 (by simpa [z] using congrArg Subtype.val h')
  have h₁ : φ.1 (y * g) = φ.1 y := congrFun (congrArg Subtype.val hφ) y
  have h₂ : φ.1 (y * g) = τ z (φ.1 y) := by
    rw [← (Representation.mem_coindV P.subtype τ φ.1).mp φ.2 z y]
    simp [z]
  by_contra h0
  refine hz (hτ ?_)
  rw [_root_.map_one]
  obtain ⟨v, hv, hs⟩ := finrank_eq_one_iff'.mp hA
  ext w
  obtain ⟨c, rfl⟩ := hs w
  obtain ⟨d, hd⟩ := hs (φ.1 y)
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact h0 (hd.symm.trans (zero_smul _ _))
  have : τ z v = v := by
    have := h₂.symm.trans h₁
    rw [← hd, map_smul] at this
    exact smul_right_injective A hd0 this
  rw [map_smul, this]
  rfl

omit [Fact p.Prime] [Fact q.Prime] in
/-- The vectors of the coinduced representation which are fixed by `Q` are determined by their value
at `1`, which is arbitrary. -/
theorem finrank_invariants_coind :
    finrank k (Representation.invariants (MonoidHom.comp (Representation.coind P.subtype τ)
      Q.subtype)) = finrank k A := by
  let S := Representation.invariants (MonoidHom.comp (Representation.coind P.subtype τ) Q.subtype)
  let e : S →ₗ[k] A :=
    { toFun := fun φ => φ.1.1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hval (φ : S) (x : P) (y : Q) : φ.1.1 (x * y) = τ x (φ.1.1 1) := by
    have h₁ := (Representation.mem_coindV P.subtype τ φ.1.1).mp φ.1.2 x y
    have h₂ : φ.1.1 (1 * y) = φ.1.1 1 := congrFun (congrArg Subtype.val (φ.2 y)) 1
    rw [one_mul] at h₂
    exact h₁.trans (by rw [h₂])
  refine (LinearEquiv.ofBijective e ⟨fun φ ψ he => ?_, fun a => ?_⟩).finrank_eq
  · refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    obtain ⟨⟨x, y⟩, rfl⟩ := h.isComplement.2 g
    change φ.1.1 (x * y) = ψ.1.1 (x * y)
    rw [hval, hval, show φ.1.1 1 = ψ.1.1 1 from he]
  · let E := Equiv.ofBijective _ h.isComplement
    have hE (x : P) (y : Q) : E.symm (x * y) = (x, y) := E.symm_apply_apply (x, y)
    have hE' (g : G) : ((E.symm g).1 : G) * (E.symm g).2 = g := E.apply_symm_apply g
    refine ⟨⟨⟨fun g => τ (E.symm g).1 a, fun x g => ?_⟩, fun y => ?_⟩, ?_⟩
    · have : (P.subtype x * g : G) = ((x * (E.symm g).1 : P) : G) * (E.symm g).2 := by
        rw [Subgroup.coe_mul, mul_assoc, hE']
        rfl
      change τ (E.symm (P.subtype x * g)).1 a = τ x (τ (E.symm g).1 a)
      rw [this, hE, _root_.map_mul]
      rfl
    · refine Subtype.ext (funext fun g => ?_)
      have : g * (y : G) = ((E.symm g).1 : G) * ((E.symm g).2 * y : Q) := by
        rw [Subgroup.coe_mul, ← mul_assoc, hE']
      change τ (E.symm (g * y)).1 a = τ (E.symm g).1 a
      rw [this, hE]
    · change τ (E.symm 1).1 a = a
      rw [show (1 : G) = ((1 : P) : G) * ((1 : Q) : G) by simp, hE, _root_.map_one]
      rfl

end Induced

omit [Fact q.Prime] in
/-- In an irreducible representation of `G` on which `P` acts nontrivially, no nontrivial element of
`P` fixes a nonzero vector: the vectors fixed by the normal subgroup `P` form a
subrepresentation. -/
theorem eq_zero_of_isIrreducible {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (hP : ∃ g ∈ P, ρ g ≠ 1) :
    ∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0 := by
  have hn := h.normal
  let S : Subrepresentation ρ :=
    { toSubmodule := Representation.invariants (MonoidHom.comp ρ P.subtype)
      apply_mem_toSubmodule := fun g v hv x => by
        have hx := hv ⟨g⁻¹ * x * g, by simpa using hn.conj_mem x x.2 g⁻¹⟩
        change ρ x (ρ g v) = ρ g v
        change ρ (g⁻¹ * x * g) v = v at hx
        conv_rhs => rw [← hx]
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← _root_.map_mul, ← _root_.map_mul]
        simp [mul_assoc] }
  have hS : S = ⊥ := (eq_bot_or_eq_top S).resolve_right fun hS => by
    obtain ⟨g, hg, h1⟩ := hP
    refine h1 (LinearMap.ext fun v => ?_)
    have : v ∈ S.toSubmodule := by rw [hS]; exact Submodule.mem_top
    exact this ⟨g, hg⟩
  intro g hg h1 v hv
  have hz : zpowers (⟨g, hg⟩ : P) = ⊤ :=
    zpowers_eq_top_of_prime_card h.card_left (fun h' => h1 (congrArg Subtype.val h'))
  have hm : v ∈ S.toSubmodule := by
    obtain ⟨K, hK⟩ : ∃ K : Subgroup P, ∀ x, x ∈ K ↔ ρ x v = v :=
      ⟨{ carrier := {x | ρ x v = v}
         mul_mem' := fun {a b} ha hb => by
           change ρ (a * b : G) v = v
           rw [_root_.map_mul, mul_apply_eq_comp, show ρ b v = v from hb]
           exact ha
         one_mem' := by change ρ 1 v = v; simp
         inv_mem' := fun {a} ha => by
           change ρ (a : G)⁻¹ v = v
           conv_lhs => rw [← show ρ a v = v from ha]
           exact ρ.inv_self_apply (a : G) v }, fun _ => Iff.rfl⟩
    have hle : zpowers (⟨g, hg⟩ : P) ≤ K := zpowers_le.mpr ((hK _).mpr hv)
    exact fun x => (hK x).mp (hle (hz ▸ mem_top x))
  rw [hS] at hm
  exact (Submodule.mem_bot k).mp hm

end IsPrimeSemidirect

/-- **The induced representation** (Kushkuley and Balanov, Example 5.5). Let `τ` be a faithful
one-dimensional representation of `P`, and let `ρ` be equivalent to the representation of `G`
induced by `τ`. Then `ρ` is irreducible of dimension `q`, no nontrivial element of `P` fixes a
nonzero vector, and the fixed space of `Q` has dimension `1`. -/
theorem IsPrimeSemidirect.induced_properties {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {G : Type}
    [Group G] {P Q : Subgroup G}
    (h : IsPrimeSemidirect p q P Q) {k A V : Type} [Field k] [CharZero k] [AddCommGroup A]
    [Module k A] [AddCommGroup V] [Module k V] (τ : Representation k P A) (hA : finrank k A = 1)
    (hτ : Function.Injective τ) (ρ : Representation k G V)
    (e : ρ.Equiv (Representation.ind P.subtype τ)) :
    FiniteDimensional k V ∧ ρ.IsIrreducible ∧ finrank k V = q ∧
      (∀ g ∈ P, g ≠ 1 → ∀ v, ρ g v = v → v = 0) ∧
      finrank k (Representation.invariants (MonoidHom.comp ρ Q.subtype)) = 1 := by
  classical
  have hq := (Fact.out : q.Prime).pos
  have := h.finite (Fact.out : p.Prime).pos hq
  have : FiniteDimensional k A := FiniteDimensional.of_finrank_pos (by omega)
  let e' : ρ.Equiv (Representation.coind P.subtype τ) :=
    e.trans (Representation.equivOfIso (Rep.indCoindIso (Rep.of τ)))
  have hd : finrank k (Representation.coindV P.subtype τ) = q := by
    rw [h.finrank_eq_mul_finrank_invariants (Representation.coind P.subtype τ)
      (fun g hg h1 φ => h.eq_zero_of_coind_eq τ hA hτ hg h1 φ), h.finrank_invariants_coind, hA,
      mul_one]
  have hV : finrank k V = q := e'.toLinearEquiv.finrank_eq.trans hd
  have : FiniteDimensional k V := FiniteDimensional.of_finrank_pos (by omega)
  have hf (g : G) (hg : g ∈ P) (h1 : g ≠ 1) (v : V) (hv : ρ g v = v) : v = 0 := by
    apply e'.toLinearEquiv.injective
    rw [_root_.map_zero]
    refine h.eq_zero_of_coind_eq τ hA hτ hg h1 _ ?_
    exact (e'.toIntertwiningMap.isIntertwining _ _ g v).symm.trans (congrArg e' hv)
  refine ⟨this, h.isIrreducible_of_finrank_eq ρ hf hV, hV, hf, ?_⟩
  have := h.finrank_eq_mul_finrank_invariants ρ hf
  rw [hV] at this
  exact (Nat.eq_of_mul_eq_mul_left hq (this.symm.trans (mul_one q).symm))

/-- **Unitary models.** Every finite-dimensional complex representation of a finite group is
equivalent to a representation by linear isometries. -/
theorem exists_unitary_model_of_finite {G V : Type} [Group G] [Finite G] [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
      (_ : FiniteDimensional ℂ U) (σ : G →* (U ≃ₗᵢ[ℂ] U)) (e : V ≃ₗ[ℂ] U),
      ∀ g v, e (ρ g v) = σ g (e v) := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : CompactSpace G := Finite.compactSpace
  obtain ⟨n, π, e, -, hu, he⟩ := exists_unitary_model ρ (fun _ _ => continuous_of_discreteTopology)
  let σ (g : G) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    ⟨LinearEquiv.ofLinearMap (π g).toLinearMap (π g⁻¹).toLinearMap
      (LinearMap.ext fun v => by
        change (π g * π g⁻¹) v = v
        rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
        rfl)
      (LinearMap.ext fun v => by
        change (π g⁻¹ * π g) v = v
        rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
        rfl), fun v => hu.norm_map g v⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    { toFun := σ
      map_one' := ?_
      map_mul' := fun g h => ?_ }, e, fun g v => he g v⟩
  · ext1 v
    change π 1 v = v
    rw [_root_.map_one]
    rfl
  · ext1 v
    change π (g * h) v = π g (π h v)
    rw [_root_.map_mul]
    rfl

end TopComb
