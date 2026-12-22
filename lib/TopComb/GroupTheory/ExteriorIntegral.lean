module

public import TopComb.GroupTheory.ExteriorDivisibility

/-!
# Integrality of the coefficients of the fixed-dimension congruence

If the dimensions agree on every subgroup of a cyclic subgroup, the two
moving parts have identical dimension functions there. Their alternating
exterior sums divide each other. Thus the quotient on generators is a
virtual character on that subgroup, whose sum is an integer. In particular
the coefficients in tom Dieck II (5.14) are integral.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module
open scoped Classical Pointwise

namespace TopComb.ExteriorCharacters

open BorelSmith

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

/-- Fixed dimensions in the original group. -/
def dimensions (V : ContFDRep ℂ G) : Subgroup G → ℤ := dim ℂ G (SplitK0.of V.obj)

omit [DiscreteTopology G] in
theorem dimensions_eq (V : ContFDRep ℂ G) (D : Subgroup G) :
    dimensions V D = finrank ℂ (Representation.invariants (V.obj.ρ.comp D.subtype)) :=
  dim_of _ _

omit [Fintype G] [DiscreteTopology G] in
theorem fixed_character (V : ContFDRep ℂ G) (g : G) :
    (fixed V).obj.character g = (finrank ℂ (Representation.invariants V.obj.ρ) : ℂ) := by
  have h : (fixed V).obj.ρ g = 1 := by
    ext x
    exact Subtype.ext ((Representation.mem_invariants _ x.val).mp x.property g)
  change LinearMap.trace ℂ _ ((fixed V).obj.ρ g) = _
  rw [h, LinearMap.trace_one]
  rfl

/-- After restriction to `C` and removal of its fixed summand, the dimension at
`D ≤ C` is the difference of the two original dimensions. -/
theorem moving_dimensions (V : ContFDRep ℂ G) (C : Subgroup G) (D : Subgroup C) :
    dimensions (moving (restrict C.subtype continuous_subtype_val V)) D =
      dimensions V (D.map C.subtype) - dimensions V C := by
  let U := restrict C.subtype continuous_subtype_val V
  have he := congrArg (contRepRingToRepRing ℂ C) (moving_class U)
  rw [map_sub, contRepRingToRepRing_of, contRepRingToRepRing_of, contRepRingToRepRing_of] at he
  have hu : SplitK0.of U.obj = repRingRes ℂ C.subtype (SplitK0.of V.obj) :=
    (repRingRes_of _ _).symm
  have hf : (SplitK0.of (fixed U).obj : repRing ℂ C) = (dimensions V C : repRing ℂ C) := by
    apply repRingCharacter_injective
    ext g
    rw [repRingCharacter_of, fixed_character, map_intCast, Pi.intCast_apply, dimensions_eq,
      Int.cast_natCast]
    rfl
  rw [dimensions, he, hu, map_sub, Pi.sub_apply, dim_res]
  congr 1
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := D)).ne')
  rw [← sum_character, hf, map_intCast]
  simp only [Pi.intCast_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

/-- The divisibility strengthens integrality to the existence of a virtual
character on the subgroup realizing the prescribed ratios on generators. -/
theorem movingEuler_divides (V W : ContFDRep ℂ G) (C : Subgroup G) [IsCyclic C]
    (h : ∀ D : Subgroup G, D ≤ C → dimensions V D = dimensions W D) :
    movingEuler V C ∣ movingEuler W C := by
  rw [movingEuler, movingEuler, forget_contLambda, forget_contLambda]
  apply lambda_divides
  ext D
  change dimensions _ D = dimensions _ D
  rw [moving_dimensions, moving_dimensions, h C le_rfl, h (D.map C.subtype) _]
  exact fun _ hx => by obtain ⟨d, _, rfl⟩ := hx; exact d.property

/-- The integral assertion in II (5.10) for representations of equal fixed dimensions,
without a supplied matching of their one-dimensional summands. -/
theorem number_int (V W : ContFDRep ℂ G) (C : Subgroup G)
    (h : ∀ D : Subgroup G, D ≤ C → dimensions V D = dimensions W D) :
    ∃ z : ℤ, number V W C = z := by
  by_cases hc : IsCyclic C
  · obtain ⟨u, hu⟩ := movingEuler_divides V W C h
    obtain ⟨z, hz⟩ := generator_sum_int u
    refine ⟨z, ?_⟩
    rw [number_quotient, ← hz]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with ht
    · have hv : repRingCharacter ℂ C (movingEuler V C) t ≠ 0 := by
        rw [← value_on_generator V C t ht]
        exact value_ne_zero V _
      rw [hu, map_mul, Pi.mul_apply, mul_div_cancel_left₀ _ hv]
    · rfl
  exact ⟨0, by rw [number_noncyclic V W hc, Int.cast_zero]⟩

/-- Simultaneous integral coefficients and the resulting degree congruence. -/
theorem DegreeEquation.integral {V W : ContFDRep ℂ G} {a : repRing ℂ G} {d : Subgroup G → ℤ}
    (h : DegreeEquation V W a d) (hd : dimensions V = dimensions W) :
    ∃ m : Subgroup G → ℤ, (∀ C, (m C : ℂ) = number V W C) ∧ m ⊥ = 1 ∧
      (Nat.card G : ℤ) ∣ ∑ᶠ ω : MulAction.orbitRel.Quotient (ConjAct G) (Subgroup G),
        ((Subgroup.normalizer (ω.out : Set G)).index : ℤ) * m ω.out * d ω.out := by
  choose m hm using fun C => number_int V W C (fun D _ => congrFun hd D)
  have hs (C) := (hm C).symm
  refine ⟨m, hs, ?_, h.dvd m hs⟩
  apply Int.cast_injective (α := ℂ)
  rw [hs, number_bot, Int.cast_one]

end TopComb.ExteriorCharacters
