module

public import TopComb.GroupTheory.PlaneFixed

/-!
# Separation of the summands over a normal elementary abelian plane

For a faithful irreducible representation the nonzero fixed subspaces of
the lines form one orbit. Their sum is stable under the whole group, hence
surjective. The plane relation shows that the sum is direct.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup TauCeti CategoryTheory
open scoped Pointwise Classical

variable {k : Type*} [Field k] {G : Type*} [Group G] [Fintype G]
    {p : ℕ} {N : Subgroup G} (V : FDRep k G)

/-- Sum of vectors from the fixed spaces of the lines in N. -/
def lineSum (N : Subgroup G) (p : ℕ) :
    (∀ L : PlaneLine N p, Representation.invariants (V.ρ.comp L.val.subtype)) →ₗ[k] V where
  toFun w := ∑ L, (w L).val
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := Finset.smul_sum.symm

theorem line_le_range (L : PlaneLine N p) :
    Representation.invariants (V.ρ.comp L.val.subtype) ≤ LinearMap.range (lineSum V N p) := by
  intro v hv
  refine ⟨Pi.single L ⟨v, hv⟩, ?_⟩
  change ∑ J, (Pi.single (M := fun L : PlaneLine N p =>
    ↥(Representation.invariants (V.ρ.comp L.val.subtype))) L ⟨v, hv⟩ J).val = v
  rw [Finset.sum_eq_single L]
  · rw [Pi.single_eq_same]
  · intro J _ hj
    rw [Pi.single_eq_of_ne hj]
    rfl
  · simp

variable [N.Normal]

private theorem range_stable (g : G) :
    LinearMap.range (lineSum V N p) ≤ (LinearMap.range (lineSum V N p)).comap (V.ρ g) := by
  rintro _ ⟨w, rfl⟩
  change V.ρ g (∑ L, (w L).val) ∈ LinearMap.range (lineSum V N p)
  rw [map_sum]
  apply Submodule.sum_mem
  intro L _
  let M : PlaneLine N p := ⟨MulAut.conj g • L.val,
    by rintro _ ⟨a, ha, rfl⟩; exact Normal.conj_mem _ (L.property.1 ha) g,
    (Nat.card_congr (equivSMul (MulAut.conj g) L.val).toEquiv).symm.trans L.property.2⟩
  apply line_le_range V M
  rintro ⟨_, a, ha, rfl⟩
  have he : V.ρ a (w L).val = (w L).val := (w L).property ⟨a, ha⟩
  change V.ρ (g * a * g⁻¹) (V.ρ g (w L).val) = _
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp, he]

variable [Simple V] [CharZero k] [hp : Fact p.Prime]

theorem bijective_lineSum (hf : Function.Injective V.ρ) (e : N ≃* Plane p) :
    Function.Bijective (lineSum V N p) := by
  have hr := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  let W : Subrepresentation (V.ρ : Representation k G V) :=
    ⟨LinearMap.range (lineSum V N p), range_stable V⟩
  have hsurj : Function.Surjective (lineSum V N p) := by
    apply LinearMap.range_eq_top.mp
    rcases eq_bot_or_eq_top W with h | h
    · obtain ⟨L, hl, _⟩ := faithful_induced_plane V hf e
      have hle : Representation.invariants (V.ρ.comp L.val.subtype) ≤ W.toSubmodule :=
        line_le_range V L
      rw [h, Subrepresentation.toSubmodule_bot, le_bot_iff] at hle
      exact (hl (by rw [dim_of, hle, finrank_bot, Nat.cast_zero])).elim
    exact congrArg Subrepresentation.toSubmodule h
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr hsurj, hsurj⟩
  have hn : ¬ N ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff, ← card_eq_one, Nat.card_congr e.toEquiv, card_plane]
    exact (one_lt_pow₀ hp.out.one_lt (by decide : (2 : ℕ) ≠ 0)).ne'
  rw [Module.finrank_pi_fintype]
  have h := fixed_plane_sum V hn e
  simp_rw [dim_of] at h
  exact_mod_cast h.symm

end TopComb.BorelSmith
