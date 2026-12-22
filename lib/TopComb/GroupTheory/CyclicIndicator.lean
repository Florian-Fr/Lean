module

public import TopComb.GroupTheory.RepresentationDimensions
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fixed dimensions of a faithful cyclic character

For tom Dieck, *Transformation Groups*, III(5.4), pull back a faithful character of a
cyclic quotient. The character is realized on the real line for orders one and two and
on the underlying real plane of the complex numbers for larger orders. For III(5.14)
we also realize it on the complex line for all orders.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

/-- Multiplication by roots of unity fixes the entire field on the kernel and
has no nonzero fixed vector on subgroups outside the kernel. -/
private theorem indicator_of_roots (k : Type) [Field k] [CharZero k] (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)]
    (F : Type) [Field F] [Algebra k F] [Module.Finite k F]
    (hc : Nat.card (rootsOfUnity H.index F) = H.index) :
    ∃ V : FDRep k G, ∀ K : Subgroup G, dim k G (SplitK0.of V) K =
      if K ≤ H then (Module.finrank k F : ℤ) else 0 := by
  have : NeZero H.index := NeZero.of_pos Subgroup.index_pos
  let e : (G ⧸ H) ≃* rootsOfUnity H.index F :=
    mulEquivOfCyclicCardEq (H.index_eq_card.symm.trans hc.symm)
  let φ : (G ⧸ H) →* F :=
    (Units.coeHom F).comp ((rootsOfUnity H.index F).subtype.comp e.toMonoidHom)
  have hφ : Function.Injective φ :=
    fun _ _ h => e.injective (Subtype.ext (Units.ext h))
  let χ := φ.comp (QuotientGroup.mk' H)
  have hχ (x : G) : χ x = 1 ↔ x ∈ H :=
    (map_eq_one_iff φ hφ).trans (QuotientGroup.eq_one_iff x)
  let ρ : Representation k G F := (Algebra.lmul k F).toRingHom.toMonoidHom.comp χ
  refine ⟨FDRep.of ρ, fun K => ?_⟩
  rw [dim_of]
  change (Module.finrank k (Representation.invariants (ρ.comp K.subtype)) : ℤ) = _
  have fixed (v : F) : v ∈ Representation.invariants (ρ.comp K.subtype) ↔
      ∀ g : K, χ g * v = v := Iff.rfl
  by_cases h : K ≤ H
  · have ht : Representation.invariants (ρ.comp K.subtype) = ⊤ := by
      refine Submodule.eq_top_iff'.mpr fun v => (fixed v).mpr fun g => ?_
      rw [(hχ g).mpr (h g.property), one_mul]
    rw [ht, finrank_top, ite_eq_left h]
  · obtain ⟨g, hg, hn⟩ := IsConcreteLE.not_le_iff_exists.mp h
    have hb : Representation.invariants (ρ.comp K.subtype) = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
      by_contra hv'
      have he : χ g * v = v := (fixed v).mp hv ⟨g, hg⟩
      exact hn ((hχ g).mp (mul_right_cancel₀ hv' (he.trans (one_mul v).symm)))
    rw [hb, finrank_bot, ite_eq_right h, Nat.cast_zero]

/-- Over the complex numbers every cyclic quotient gives a one-dimensional
indicator, with its pullback to G having kernel exactly H. -/
theorem exists_complex_indicator (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)] :
    ∃ V : FDRep ℂ G, ∀ K : Subgroup G, dim ℂ G (SplitK0.of V) K =
      if K ≤ H then 1 else 0 := by
  have : NeZero H.index := NeZero.of_pos Subgroup.index_pos
  obtain ⟨V, hv⟩ := indicator_of_roots ℂ H ℂ (Complex.card_rootsOfUnity _)
  exact ⟨V, fun K => by rw [hv, Module.finrank_self, Nat.cast_one]⟩

/-- A real representation with kernel `H` giving the prescribed weighted indicator
of the subgroups contained in `H`. -/
theorem exists_cyclic_indicator (H : Subgroup G) [H.Normal] [IsCyclic (G ⧸ H)] :
    ∃ V : FDRep ℝ G, ∀ K : Subgroup G, dim ℝ G (SplitK0.of V) K =
      if K ≤ H then (if H.index ≤ 2 then (1 : ℤ) else 2) else 0 := by
  have hp : 0 < H.index := Subgroup.index_pos
  have : NeZero H.index := NeZero.of_pos hp
  by_cases h : H.index ≤ 2
  · have hc : Nat.card (rootsOfUnity H.index ℝ) = H.index := by
      rcases (show H.index = 1 ∨ H.index = 2 by omega) with h₁ | h₂
      · rw [h₁]
        exact (IsPrimitiveRoot.one (M := ℝ)).card_rootsOfUnity
      · rw [h₂]
        exact (IsPrimitiveRoot.neg_one (R := ℝ) 0 (by decide)).card_rootsOfUnity
    obtain ⟨V, hv⟩ := indicator_of_roots ℝ H ℝ hc
    exact ⟨V, fun K => by rw [hv, Module.finrank_self, ite_eq_left h, Nat.cast_one]⟩
  · obtain ⟨V, hv⟩ := indicator_of_roots ℝ H ℂ (Complex.card_rootsOfUnity _)
    refine ⟨V, fun K => ?_⟩
    rw [hv, Complex.finrank_real_complex, ite_eq_right h]
    norm_num

end TopComb.BorelSmith
