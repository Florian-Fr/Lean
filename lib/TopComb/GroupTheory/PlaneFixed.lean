module

public import TopComb.GroupTheory.PlaneInduction
public import TopComb.GroupTheory.PlaneLines

/-!
# Induction from the stabilizer of a line of a normal plane

For a faithful irreducible representation, the fixed space of a nontrivial
normal subgroup vanishes. If the subgroup is elementary abelian of rank two,
the plane formula expresses the total dimension as the sum of the fixed
dimensions of its lines. Counting just one nonzero orbit gives the reverse
of the dimension bound from Frobenius reciprocity.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open Subgroup TauCeti CategoryTheory
open scoped Classical Pointwise

variable {k : Type*} [Field k] {G : Type*} [Group G] (V : FDRep k G)

/-- The fixed space of L as a representation of the normalizer of L. -/
def fixedSubrep (L : Subgroup G) :
    Subrepresentation ((normalizer (L : Set G)).resFDRep V).ρ where
  toSubmodule := Representation.invariants (V.ρ.comp L.subtype)
  apply_mem_toSubmodule g v hv a := by
    have h := (mem_normalizer_iff.mp ((normalizer (L : Set G)).inv_mem g.property) a.val).mp a.property
    have e : V.ρ (g.val⁻¹ * a.val * (g.val⁻¹)⁻¹) v = v := hv ⟨_, h⟩
    change V.ρ a.val (V.ρ g.val v) = V.ρ g.val v
    calc
      _ = V.ρ (g.val * (g.val⁻¹ * a.val * (g.val⁻¹)⁻¹)) v := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, inv_inv, map_mul]
        rfl
      _ = _ := by
        rw [map_mul]
        exact congrArg (V.ρ g.val) e

/-- The normalizer representation on the fixed vectors. -/
abbrev fixedRep (L : Subgroup G) : FDRep k (normalizer (L : Set G)) :=
  FDRep.of (fixedSubrep V L).toRepresentation

variable [Simple V]

theorem fixed_normal_eq_bot (N : Subgroup G)
    [N.Normal] (hn : ¬ N ≤ V.ρ.ker) :
    Representation.invariants (V.ρ.comp N.subtype) = ⊥ := by
  have hi : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  let S : Subrepresentation (V.ρ : Representation k G V) :=
    ⟨Representation.invariants (V.ρ.comp N.subtype), Representation.le_comap_invariants V.ρ N⟩
  rcases eq_bot_or_eq_top S with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  exfalso
  apply hn
  refine fun n hN => MonoidHom.mem_ker.mpr ?_
  ext v
  have hv : v ∈ S.toSubmodule := by rw [h, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
  exact hv ⟨n, hN⟩

variable [CharZero k] [Fintype G] {p : ℕ} [hp : Fact p.Prime] {N : Subgroup G} [N.Normal]

omit [Simple V] in
theorem dim_bot : dim k G (SplitK0.of V) ⊥ = Module.finrank k V := by
  rw [dim_of]
  have ht : Representation.invariants (V.ρ.comp (⊥ : Subgroup G).subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v g => ?_
    change V.ρ g.val v = v
    rw [mem_bot.mp g.property, map_one]
    rfl
  rw [ht, finrank_top]

theorem fixed_plane_sum (hf : ¬ N ≤ V.ρ.ker) (e : N ≃* Plane p) :
    (Module.finrank k V : ℤ) =
      ∑ M : PlaneLine N p, dim k G (SplitK0.of V) M.val := by
  have h := plane_relation_lines (plane_dim (SplitK0.of V)) e
  rw [dim_bot, dim_of V N, fixed_normal_eq_bot V N hf, finrank_bot, Nat.cast_zero,
    mul_zero, add_zero] at h
  exact h

/-- Every line with a nonzero fixed vector induces the given representation.
All such lines lie in the same conjugacy class. -/
theorem induced_fixed_line (hf : ¬ N ≤ V.ρ.ker) (e : N ≃* Plane p)
    (L : PlaneLine N p) (hl : dim k G (SplitK0.of V) L.val ≠ 0) :
    Simple (fixedRep V L.val) ∧
    Nonempty (indFDRep (fixedRep V L.val) ≅ V) ∧
    ∀ M : PlaneLine N p, dim k G (SplitK0.of V) M.val ≠ 0 → L.val.IsConjugate M.val := by
  let S := fixedSubrep V L.val
  have hd : dim k G (SplitK0.of V) L.val = Module.finrank k (fixedRep V L.val) :=
    dim_of V L.val
  have hpos : 0 < Module.finrank k (fixedRep V L.val) := by omega
  have ⟨hlb, hsep⟩ := line_orbit_bound L (dim k G (SplitK0.of V))
    (fun _ _ h => dim_conjugate _ h) (fun A => by rw [dim_of]; exact Int.natCast_nonneg _)
  rw [← fixed_plane_sum V hf e, hd] at hlb hsep
  have hle : (normalizer (L.val : Set G)).index * Module.finrank k (fixedRep V L.val) ≤
      Module.finrank k V := by exact_mod_cast hlb
  obtain ⟨hs, ⟨i⟩⟩ := induced_of_finrank_le (V := V) (W := fixedRep V L.val) S.subtype
    S.subtype_injective hpos hle
  refine ⟨hs, ⟨i⟩, fun M hm => by_contra fun h => hm (hsep ?_ M h)⟩
  have he := (FDRep.isoToLinearEquiv i).finrank_eq
  rw [finrank_indFDRep] at he
  exact_mod_cast he

theorem exists_fixed_line (hf : ¬ N ≤ V.ρ.ker) (e : N ≃* Plane p) :
    ∃ L : PlaneLine N p, dim k G (SplitK0.of V) L.val ≠ 0 := by
  by_contra! h
  have hs := fixed_plane_sum V hf e
  rw [Finset.sum_eq_zero (fun L _ => h L)] at hs
  have hi := (FDRep.simple_iff_isIrreducible V).mp inferInstance
  have := Representation.IsIrreducible.finrank_pos hi
  omega

/-- A faithful irreducible representation is induced from a proper subgroup
whenever G has a normal elementary abelian subgroup of rank two. -/
theorem faithful_induced_plane (hf : Function.Injective V.ρ) (e : N ≃* Plane p) :
    ∃ L : PlaneLine N p, dim k G (SplitK0.of V) L.val ≠ 0 ∧
    normalizer (L.val : Set G) ≠ ⊤ ∧ Simple (fixedRep V L.val) ∧
    Nonempty (indFDRep (fixedRep V L.val) ≅ V) ∧
    ∀ M : PlaneLine N p, dim k G (SplitK0.of V) M.val ≠ 0 → L.val.IsConjugate M.val := by
  have hn : ¬ N ≤ V.ρ.ker := by
    rw [V.ρ.ker_eq_bot hf, le_bot_iff]
    have h := (Nat.card_congr e.toEquiv).trans (card_plane p)
    intro he
    rw [he, card_bot] at h
    have := hp.out.two_le
    nlinarith
  obtain ⟨L, hl⟩ := exists_fixed_line V hn e
  have hnon : normalizer (L.val : Set G) ≠ ⊤ := by
    intro ht
    have : L.val.Normal := normalizer_eq_top_iff.mp ht
    have hne : L.val ≠ ⊥ := fun h => hp.out.ne_one (by rw [← L.property.2, h, card_bot])
    have hn' : ¬ L.val ≤ V.ρ.ker := by rwa [V.ρ.ker_eq_bot hf, le_bot_iff]
    exact hl (by rw [dim_of, fixed_normal_eq_bot V _ hn', finrank_bot, Nat.cast_zero])
  exact ⟨L, hl, hnon, induced_fixed_line V hn e L hl⟩

end TopComb.BorelSmith
