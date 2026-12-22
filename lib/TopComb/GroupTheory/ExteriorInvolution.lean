module

public import TopComb.GroupTheory.ExteriorIntegral

/-!
# The order-two degree congruence

A nonidentity involution acts by minus the identity on the moving part.
The exterior character there is the corresponding power of two. When
the ordinary degree vanishes, orthogonality for the virtual degree
contributes the extra factor of two in tom Dieck II (5.12).
-/

@[expose] public section

noncomputable section

open TauCeti Module Subgroup
open scoped Classical

namespace TopComb.ExteriorCharacters

variable {G : Type*} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]

/-- The moving character at an involution. -/
theorem value_involution (V : ContFDRep ℂ G) (g : G) (h : g ^ 2 = 1) :
    value V g = (2 : ℂ) ^ finrank ℂ (movingAt V g).obj.V := by
  let U := movingAt V g
  let f := U.obj.ρ (generator g)
  have hgen : (generator g)^2 = 1 := Subtype.ext h
  have hf : f * f = 1 := by
    rw [← pow_two, show f = U.obj.ρ (generator g) from rfl, ← map_pow, hgen, map_one]
  have hn := (character_contLambda_ne_zero U (generator g)).mp (value_ne_zero V g)
  have he : f = -1 := by
    ext v
    change f v = -v
    apply eq_neg_of_add_eq_zero_left
    apply hn
    change f (f v + v) = f v + v
    rw [map_add, ← mul_apply_eq_comp, hf, one_apply_eq_self, add_comm]
  have hh : 1 - f = (2 : ℂ) • (1 : Module.End ℂ U.obj.V) := by
    rw [he, sub_neg_eq_add, two_smul]
  rw [value_det, hh, LinearMap.det_smul, map_one, mul_one]

/-- The unremoved dimension is precisely the dimension of the fixed space. -/
theorem dimension_movingAt (V : ContFDRep ℂ G) (g : G) :
    dimensions V (cyclic g) + finrank ℂ (movingAt V g).obj.V = (finrank ℂ V.obj.V : ℤ) := by
  rw [dimensions_eq, ← Int.natCast_add]
  exact congrArg Nat.cast (moving_dimension (restrict (cyclic g).subtype continuous_subtype_val V))

omit [Fintype G] [TopologicalSpace G] [DiscreteTopology G] in
private theorem two_elements (hc : Nat.card G = 2) :
    ∃ g : G, g ≠ 1 ∧ ∀ x : G, x = 1 ∨ x = g := by
  obtain ⟨x, y, hxy, h⟩ := Nat.card_eq_two_iff.mp hc
  have he (z : G) : z = x ∨ z = y := by
    have hz : z ∈ ({x,y} : Set G) := h.symm ▸ Set.mem_univ z
    simpa using hz
  rcases he 1 with h1 | h1
  · exact ⟨y, by rw [h1]; exact hxy.symm, fun z => h1.symm ▸ he z⟩
  · exact ⟨x, by rw [h1]; exact hxy, fun z => h1.symm ▸ (he z).symm⟩

/-- Order-two congruence from the restriction equation. The hypotheses hold for
an extra `l`-dimensional antipodal summand on the source and zero underlying degree. -/
theorem DegreeEquation.order_two {V W : ContFDRep ℂ G} {a : repRing ℂ G} {d : Subgroup G → ℤ}
    (h : DegreeEquation V W a d) (hc : Nat.card G = 2) (hzero : d ⊥ = 0)
    (hfix : dimensions V ⊤ = dimensions W ⊤) (l : ℕ)
    (hl : finrank ℂ V.obj.V = finrank ℂ W.obj.V + l) :
    (2 : ℤ) ^ (l + 1) ∣ d ⊤ := by
  obtain ⟨g, hg, hp⟩ := two_elements hc
  have hv : zpowers g = ⊤ := by
    apply top_unique
    intro t _
    rcases hp t with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  have hz : cyclic g = ⊤ :=
    top_unique (hv ▸ (Subgroup.zpowers g).le_topologicalClosure)
  have hg2 : g ^ 2 = 1 := hc ▸ pow_card_eq_one'
  have ha : repRingCharacter ℂ G a 1 = 0 := by
    rw [h.formula 1, ratio_one, one_mul, zpowers_eq_bot.mpr rfl, hzero, Int.cast_zero]
  have hb := virtual_sum a
  rw [Fintype.sum_eq_add 1 g hg.symm (fun t ht => ((hp t).elim ht.1 ht.2).elim), ha,
    zero_add, hc, Nat.cast_ofNat] at hb
  have hV := dimension_movingAt V g
  have hW := dimension_movingAt W g
  rw [congrArg (dimensions V) hz, hfix, hl] at hV
  rw [congrArg (dimensions W) hz] at hW
  have hdim : finrank ℂ (movingAt V g).obj.V = finrank ℂ (movingAt W g).obj.V + l := by
    omega
  have he := h g
  rw [hv, value_involution V g hg2, value_involution W g hg2, hdim, pow_add, hb] at he
  refine ⟨BorelSmith.dim ℂ G a ⊤, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_succ]
  apply mul_left_cancel₀ (pow_ne_zero (finrank ℂ (movingAt W g).obj.V)
    (by norm_num : (2 : ℂ) ≠ 0))
  rw [he]
  ring

end TopComb.ExteriorCharacters
