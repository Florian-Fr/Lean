module

public import TopComb.GroupTheory.AdamsKernel
public import TauCeti.RepresentationTheory.RepresentationRing.Induction
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.PowerMap
public import TauCeti.RepresentationTheory.CharacterTable.Galois
public import TauCeti.RingTheory.Cyclotomic.Power
public import TauCeti.RingTheory.Cyclotomic.Integral
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Coprime Adams operations, Galois conjugacy and transfer

A power operation on a virtual representation acts on its character values by
the corresponding substitution on integral cyclotomic numbers. For rational
representations these operations are trivial, so dimensions detect the class.
Coprime operations on arbitrary characteristic-zero representations commute
with induction from subgroups.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped Classical

namespace TopComb.BorelSmith

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

/-- Express each character value and all its coprime power translates using
a single cyclotomic integer and the maps sending ζ to ζⁿ. -/
theorem adams_cyclotomic [Algebra k ℂ] (x : repRing k G) (g : G) :
    ∃ z : Cyclotomic (Nat.card G),
      Cyclotomic.complexEmbedding z = algebraMap k ℂ (repRingCharacter k G x g) ∧
      ∀ (n : ℕ) (hn : (Nat.card G).Coprime n),
        Cyclotomic.complexEmbedding (Cyclotomic.powRingHom hn z) =
          algebraMap k ℂ (repRingCharacter k G (adams n x) g) := by
  have h (V : FDRep k G) : ∃ z : Cyclotomic (Nat.card G),
      Cyclotomic.complexEmbedding z = algebraMap k ℂ (V.character g) ∧
      ∀ (n : ℕ) (hn : (Nat.card G).Coprime n),
        Cyclotomic.complexEmbedding (Cyclotomic.powRingHom hn z) =
          algebraMap k ℂ (V.character (g ^ n)) := by
    let ρ := Representation.baseChange ℂ V.ρ
    have hg : g ^ Nat.card G = 1 := pow_card_eq_one'
    obtain ⟨z, hz⟩ := Cyclotomic.mem_range_complexEmbedding_iff.mpr
      (Representation.char_mem_adjoin_of_isPrimitiveRoot ρ Cyclotomic.isPrimitiveRoot_complexRoot hg)
    refine ⟨z, hz.trans (Representation.character_baseChange _ _), fun n hn => ?_⟩
    exact (Representation.map_cyclotomic_character_eq_character_pow ρ hg hz
      (Cyclotomic.complexEmbedding.comp (Cyclotomic.powRingHom hn)) (n := n)
      (by rw [RingHom.comp_apply, Cyclotomic.powRingHom_zeta, map_pow,
        Cyclotomic.complexEmbedding_zeta])).trans (Representation.character_baseChange _ _)
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨v, hv, hv'⟩ := h V
  obtain ⟨w, hw, hw'⟩ := h W
  refine ⟨v - w, ?_, fun n hn => ?_⟩
  · rw [map_sub, hv, hw, map_sub, repRingCharacter_of, repRingCharacter_of, Pi.sub_apply, map_sub]
  · rw [character_adams, map_sub, map_sub, hv' n hn, hw' n hn, map_sub, repRingCharacter_of,
      repRingCharacter_of, Pi.sub_apply, map_sub]

/-- Rational representations are fixed by all coprime Adams operations. -/
theorem adams_rat {n : ℕ} (hn : n.Coprime (Nat.card G)) (x : repRing ℚ G) : adams n x = x := by
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  apply repRingCharacter_injective
  ext g
  rw [character_adams, map_sub, repRingCharacter_of, repRingCharacter_of, Pi.sub_apply,
    Pi.sub_apply, V.character_pow_eq_character_of_coprime pow_card_eq_one' hn.symm,
    W.character_pow_eq_character_of_coprime pow_card_eq_one' hn.symm]

/-- Fixed dimensions distinguish all rational virtual representations. -/
theorem dim_rat_injective : Function.Injective (dim ℚ G) := by
  rw [← LinearMap.ker_eq_bot, ← adamsDifferences_eq_ker_dim, adamsDifferences_eq_span]
  apply le_bot_iff.mp
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, x, hn, rfl⟩
  rw [adams_rat hn.symm, sub_self]
  exact Submodule.zero_mem _

/-- Induction and coprime Adams operations commute. -/
theorem adams_ind {n : ℕ} (hn : n.Coprime (Nat.card G)) (H : Subgroup G) [Fintype H]
    (x : repRing k H) : adams n (repRingInd k H x) = repRingInd k H (adams n x) := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, repRingCharacter_repRingInd, repRingCharacter_repRingInd,
    Subgroup.indClassFun_apply, Subgroup.indClassFun_apply]
  apply Finset.sum_congr rfl
  intro t _
  have he : t.out⁻¹ * g ^ n * t.out = (t.out⁻¹ * g * t.out) ^ n := by
    simpa only [inv_inv] using (conj_pow (a := t.out⁻¹) (b := g) (i := n)).symm
  by_cases ht : t.out⁻¹ * g * t.out ∈ H
  · have h : t.out⁻¹ * g ^ n * t.out ∈ H := he.symm ▸ H.pow_mem ht n
    rw [dite_eq_left h, dite_eq_left ht, character_adams]
    exact congrArg (repRingCharacter k H x) (Subtype.ext he)
  · have h : t.out⁻¹ * g ^ n * t.out ∉ H := by
      rw [he]
      intro h
      obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime
        (hn.coprime_dvd_right (orderOf_dvd_natCard (t.out⁻¹ * g * t.out)))
      exact ht (hm ▸ H.pow_mem h m)
    rw [dite_eq_right h, dite_eq_right ht]

end TopComb.BorelSmith
