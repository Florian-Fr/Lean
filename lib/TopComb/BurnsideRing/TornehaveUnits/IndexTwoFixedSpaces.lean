module

public import TopComb.GCW.Lefschetz.RepresentationUnits
public import Mathlib.GroupTheory.IndexNormal
public import TauCeti.RepresentationTheory.Induction.IndexTwo

/-!
# Fixed spaces of representations induced from a subgroup of index 2

Let `C` be a subgroup of index 2 of a finite group `G`, let `s ∈ G ∖ C`, and let `W` be a real
representation of `C`. For the induced representation `V = Ind_C^G W` and a subgroup `K` of `G`:

* `dim V^K = dim W^K + dim W^{s⁻¹Ks}` if `K ≤ C` (`finrank_repFixedSpace_ind_of_le`);
* `dim V^K = dim W^{K ∩ C}` if `K` is not contained in `C`
  (`finrank_repFixedSpace_ind_of_not_le`).

Both follow from `|K| dim V^K = ∑_{k ∈ K} χ_V(k)` and the formula for the character of `V`, which
is `χ_W(g) + χ_W(s⁻¹gs)` on `C` and `0` outside `C`.
-/

@[expose] public section

noncomputable section

open Module TauCeti Subgroup

universe u

namespace TopComb.TornehaveUnits

open BurnsideRing

variable {G : Type u} [Group G] [Finite G] {C : Subgroup G}

/-- The sum of the characters `χ_V(k)`, `k ∈ K`, is `|K| dim V^K`. -/
theorem sum_character_eq_card_mul_finrank {H : Type u} [Group H] [Finite H] (V : FDRep ℝ H)
    (K : Subgroup H) [Fintype K] :
    ∑ k : K, V.character k = Nat.card K * finrank ℝ (repFixedSpace V.ρ K) := by
  have h := finrank_repFixedSpace_eq_average V K
  rw [repRingCharacter_of] at h
  rw [h, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- The sum over a subgroup `K` of `G` of the function which is `χ_W` on `C` and `0` outside `C` is
`|K ∩ C| dim W^{K ∩ C}`. -/
theorem sum_indTerm_one (W : FDRep ℝ C) (K : Subgroup G) [Fintype K] :
    ∑ k : K, Function.indTerm W.character (k : G) 1 =
      Nat.card (K.subgroupOf C) * finrank ℝ (repFixedSpace W.ρ (K.subgroupOf C)) := by
  classical
  have := Fintype.ofFinite (K.subgroupOf C)
  rw [← sum_character_eq_card_mul_finrank W (K.subgroupOf C)]
  refine (Fintype.sum_of_injective (fun k : K.subgroupOf C => (⟨k.1.1, k.2⟩ : K))
    (fun a b h => Subtype.ext (Subtype.ext (Subtype.mk.inj h))) _ _ (fun k hk => ?_)
    fun k => ?_).symm
  · rw [Function.indTerm_apply, dite_eq_right]
    intro h
    exact hk ⟨⟨⟨k, by simpa using h⟩, k.2⟩, rfl⟩
  · rw [Function.indTerm_apply, dite_eq_left (by simp)]
    simp

omit [Finite G] in
/-- The term of the induced character at `s` for the subgroup `K` is the term at `1` for the
subgroup `s⁻¹Ks`. -/
theorem sum_indTerm_eq (W : FDRep ℝ C) (s : G) (K : Subgroup G) [Fintype K]
    [Fintype (K.map (MulAut.conj s⁻¹).toMonoidHom)] :
    ∑ k : K, Function.indTerm W.character (k : G) s =
      ∑ k : K.map (MulAut.conj s⁻¹).toMonoidHom, Function.indTerm W.character (k : G) 1 := by
  refine Fintype.sum_equiv
    (K.equivMapOfInjective _ (MulAut.conj s⁻¹).injective).toEquiv _ _ fun k => ?_
  have h : (((K.equivMapOfInjective _ (MulAut.conj s⁻¹).injective).toEquiv k :
      K.map (MulAut.conj s⁻¹).toMonoidHom) : G) =
      s⁻¹ * k * s := by
    change s⁻¹ * k * s⁻¹⁻¹ = _
    rw [inv_inv]
  rw [h, Function.indTerm_apply, Function.indTerm_apply]
  by_cases hc : s⁻¹ * k * s ∈ C
  · rw [dite_eq_left hc, dite_eq_left (by simpa using hc)]
    simp
  · rw [dite_eq_right hc, dite_eq_right (by simpa using hc)]

/-- `|K| dim (Ind W)^K = |K ∩ C| dim W^{K ∩ C} + |s⁻¹Ks ∩ C| dim W^{s⁻¹Ks ∩ C}`. -/
theorem card_mul_finrank_ind (hC : C.index = 2) {s : G} (hs : s ∉ C) (W : FDRep ℝ C)
    (K : Subgroup G) :
    Nat.card K * finrank ℝ (repFixedSpace (indFDRep W).ρ K) =
      Nat.card (K.subgroupOf C) * finrank ℝ (repFixedSpace W.ρ (K.subgroupOf C)) +
      Nat.card ((K.map (MulAut.conj s⁻¹).toMonoidHom).subgroupOf C) *
        finrank ℝ (repFixedSpace W.ρ ((K.map (MulAut.conj s⁻¹).toMonoidHom).subgroupOf C)) := by
  have := Fintype.ofFinite K
  have := Fintype.ofFinite (K.map (MulAut.conj s⁻¹).toMonoidHom)
  have h := sum_character_eq_card_mul_finrank (indFDRep W) K
  simp only [character_indFDRep_eq_add_of_index_two hC hs] at h
  rw [Finset.sum_add_distrib, sum_indTerm_eq W s, sum_indTerm_one, sum_indTerm_one] at h
  exact_mod_cast h.symm

/-- **Fixed spaces for `K ≤ C`**: `dim (Ind W)^K = dim W^K + dim W^{s⁻¹Ks}`. -/
theorem finrank_repFixedSpace_ind_of_le (hC : C.index = 2) {s : G} (hs : s ∉ C) (W : FDRep ℝ C)
    {K : Subgroup G} (hK : K ≤ C) :
    finrank ℝ (repFixedSpace (indFDRep W).ρ K) =
      finrank ℝ (repFixedSpace W.ρ (K.subgroupOf C)) +
        finrank ℝ (repFixedSpace W.ρ
          ((K.map (MulAut.conj s⁻¹).toMonoidHom).subgroupOf C)) := by
  have := normal_of_index_eq_two hC
  have hK' : K.map (MulAut.conj s⁻¹).toMonoidHom ≤ C := by
    rintro _ ⟨k, hk, rfl⟩
    exact this.conj_mem k (hK hk) s⁻¹
  have h := card_mul_finrank_ind hC hs W K
  rw [Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe hK').toEquiv,
    card_map_of_injective (MulAut.conj s⁻¹).injective, ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

omit [Finite G] in
/-- If `K` is not contained in the subgroup `C` of index 2, then `|K| = 2 |K ∩ C|`. -/
theorem card_eq_two_mul_card_inf (hC : C.index = 2) {K : Subgroup G} (hK : ¬ K ≤ C) :
    Nat.card K = 2 * Nat.card (K ⊓ C : Subgroup G) := by
  have := normal_of_index_eq_two hC
  have hi : C.relIndex K = 2 :=
    ((Nat.dvd_prime Nat.prime_two).1 (hC ▸ relIndex_dvd_index_of_normal C K)).resolve_left
      fun h1 => hK (relIndex_eq_one.1 h1)
  rw [← C.relIndex_mul_card K, hi, inf_comm]

/-- **Fixed spaces for `K` not contained in `C`**: `dim (Ind W)^K = dim W^{K ∩ C}`. -/
theorem finrank_repFixedSpace_ind_of_not_le (hC : C.index = 2) (W : FDRep ℝ C)
    {K : Subgroup G} (hK : ¬ K ≤ C) :
    finrank ℝ (repFixedSpace (indFDRep W).ρ K) =
      finrank ℝ (repFixedSpace W.ρ (K.subgroupOf C)) := by
  obtain ⟨s, hsK, hs⟩ := IsConcreteLE.not_le_iff_exists.1 hK
  have h := card_mul_finrank_ind hC hs W K
  have hconj : K.map (MulAut.conj s⁻¹).toMonoidHom = K :=
    mem_normalizer_iff_map_conj_eq.1 (le_normalizer (inv_mem hsK))
  have hc : Nat.card K = 2 * Nat.card (K.subgroupOf C) := by
    rw [card_eq_two_mul_card_inf hC hK, ← subgroupOf_map_subtype,
      card_map_of_injective C.subtype_injective]
  rw [hconj, ← two_mul, ← mul_assoc, ← hc] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h

end TopComb.TornehaveUnits
