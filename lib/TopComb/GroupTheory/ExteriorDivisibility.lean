module

public import TopComb.GroupTheory.ExteriorCharacters
public import TopComb.GroupTheory.AdamsKernel
public import TopComb.GroupTheory.NormalPlaneCyclic
public import TauCeti.LinearAlgebra.Trace.Basic

/-!
# Divisibility of exterior classes over cyclic groups

On a complex line the coprime Adams transforms are powers, and
`1 - x` divides `1 - x^a`. Passing to the normal form of a representation
therefore preserves its exterior class up to mutual divisibility. This
gives divisibility in the representation ring itself under equality of
fixed dimensions at all subgroups.
-/

@[expose] public section

noncomputable section

open TauCeti CategoryTheory Limits Module
open scoped ZeroObject

namespace TopComb.ExteriorCharacters

open BorelSmith BorelSmith.Adams

variable {G : Type*} [Group G] [Fintype G]

/-- The exterior class of a line is the difference of the trivial line and the line. -/
theorem lambda_line (V : FDRep ℂ G) (hd : finrank ℂ V.V = 1) :
    lambda V = 1 - SplitK0.of V := by
  apply repRingCharacter_injective
  ext g
  rw [map_sub, map_one, repRingCharacter_of, Pi.sub_apply, Pi.one_apply, character_lambda]
  have h : V.ρ g = V.character g • (1 : Module.End ℂ V.V) :=
    LinearMap.eq_trace_smul_one_of_finrank_eq_one hd _
  rw [h, ← one_smul ℂ (1 : Module.End ℂ V.V), smul_smul, mul_one,
    ← sub_smul, LinearMap.det_smul, hd, pow_one, map_one, mul_one]

theorem adams_line (V : FDRep ℂ G) (hd : finrank ℂ V.V = 1) (n : ℕ) :
    adams n (SplitK0.of V) = (SplitK0.of V : repRing ℂ G) ^ n := by
  apply repRingCharacter_injective
  ext g
  rw [character_adams, map_pow, repRingCharacter_of, Pi.pow_apply]
  have h : V.ρ g = V.character g • (1 : Module.End ℂ V.V) :=
    LinearMap.eq_trace_smul_one_of_finrank_eq_one hd _
  change LinearMap.trace ℂ V.V (V.ρ (g ^ n)) = _
  rw [map_pow, h, smul_pow, one_pow, map_smul, LinearMap.trace_one, hd,
    Nat.cast_one, smul_eq_mul, mul_one]

theorem lambda_of_eq {V W : FDRep ℂ G} (h : SplitK0.of V = SplitK0.of W) :
    lambda V = lambda W := by
  have he : V.character = W.character := by
    rw [← repRingCharacter_of, ← repRingCharacter_of, h]
  apply repRingCharacter_injective
  ext g
  change atElement ℂ g ((poly V).eval 1) = atElement ℂ g ((poly W).eval 1)
  simp only [← Polynomial.eval₂_at_apply, Polynomial.eval₂_eq_eval_map, character_poly,
    reverse_eq_of_character he]

variable [IsCyclic G]

theorem line_divides_adams {V W : FDRep ℂ G} [Simple V] [Simple W]
    (a : AdamsUnits G) (h : adamsUnit a (SplitK0.of V) = SplitK0.of W) :
    lambda V ∣ lambda W := by
  have hv := NormalPlane.finrank_complex_of_simple_cyclic V
  have hw := NormalPlane.finrank_complex_of_simple_cyclic W
  change adams a.val.val (SplitK0.of V) = SplitK0.of W at h
  rw [lambda_line V hv, lambda_line W hw, ← h, adams_line V hv]
  exact one_sub_dvd_one_sub_pow _ _

private def Good (x : repRing ℂ G) : Prop :=
  ∃ V W : FDRep ℂ G, x = SplitK0.of V ∧ normalForm x = SplitK0.of W ∧
    lambda V ∣ lambda W ∧ lambda W ∣ lambda V

private theorem good_simple (i : SimpleClass ℂ G) : Good (cls i) := by
  obtain ⟨a, ha⟩ := representative_spec (cls i)
  obtain ⟨j, hj⟩ := adamsUnit_simple a i
  obtain ⟨V, hV, hv⟩ := exists_simple i
  obtain ⟨W, hW, hw⟩ := exists_simple j
  refine ⟨V, W, hv, by rw [normalForm_cls, ← ha, hj, hw], ?_, ?_⟩
  · exact line_divides_adams a (by rw [← hv, ← hw, hj])
  · exact line_divides_adams a⁻¹ (by
      rw [← hv, ← hw, ← hj, ← adamsUnit_mul, inv_mul_cancel, adamsUnit_one])

omit [IsCyclic G] in
private theorem good_add (x y : repRing ℂ G) (hx : Good x) (hy : Good y) : Good (x + y) := by
  obtain ⟨V, W, hv, hw, h₁, h₂⟩ := hx
  obtain ⟨A, B, ha, hb, h₃, h₄⟩ := hy
  refine ⟨V ⊞ A, W ⊞ B, by rw [SplitK0.of_biprod, hv, ha],
    by rw [map_add, hw, hb, SplitK0.of_biprod], ?_⟩
  rw [lambda_biprod, lambda_biprod]
  exact ⟨mul_dvd_mul h₁ h₃, mul_dvd_mul h₂ h₄⟩

private theorem good (V : FDRep ℂ G) : Good (SplitK0.of V) := by
  apply simple_induction Good _ good_simple good_add V
  exact ⟨0, 0, (SplitK0.of_zero).symm, by rw [map_zero, SplitK0.of_zero],
    dvd_refl _, dvd_refl _⟩

/-- Equality of dimensions over all subgroups of a cyclic group implies
divisibility of the alternating exterior sums. -/
theorem lambda_divides (V W : FDRep ℂ G)
    (h : dim ℂ G (SplitK0.of V) = dim ℂ G (SplitK0.of W)) : lambda V ∣ lambda W := by
  obtain ⟨A, B, ha, hb, h₁, _⟩ := good V
  obtain ⟨C, D, hc, hd, _, h₂⟩ := good W
  have he := (normalForm_eq_iff _ _).mpr h
  rw [hb, hd] at he
  rw [lambda_of_eq ha, lambda_of_eq hc]
  exact h₁.trans ((lambda_of_eq he).symm ▸ h₂)

end TopComb.ExteriorCharacters
