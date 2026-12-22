module

public import TopComb.GroupTheory.NilpotentDimensions
public import TopComb.GroupTheory.PlaneDecomposition

/-!
# Induction and separation in the realization theorem

The fixed spaces for the lines in a normal plane give a direct sum.
Choosing a nonzero summand recovers the whole representation by induction
from its stabilizer. For noncyclic 2-groups without such a plane, the
faithful irreducibles over the reals or the complex numbers are conjugate
under cyclotomic substitutions.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory TopComb.NormalPlane
open scoped Classical

variable {G : Type*} [Group G] [Fintype G]

theorem induced_centralizer [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime]
    {N : Subgroup G} [N.Normal] (e : N ≃* Plane p)
    {k : Type*} [Field k] [CharZero k] (V : FDRep k G) [Simple V]
    (hf : Function.Injective V.ρ) :
    ∃ L : PlaneLine N p, normalizer (L.val : Set G) = centralizer (N : Set G) ∧
      (centralizer (N : Set G)).index = p ∧ Simple (fixedRep V L.val) ∧
      Nonempty (indFDRep (fixedRep V L.val) ≅ V) ∧
      ∀ M : PlaneLine N p, table V M.val ≠ 0 → L.val.IsConjugate M.val := by
  obtain ⟨L, _, hl, hs, hi, h⟩ := faithful_induced_plane V hf e
  obtain ⟨he, hp⟩ := normalizer_line_eq_centralizer e L hl
  exact ⟨L, he, hp, hs, hi, h⟩

variable (hG : IsPGroup 2 G) (hn : ¬ HasNormalPlane 2 G) (hc : ¬ IsCyclic G)

include hG hn hc in
private theorem faithful_table {k : Type*} [Field k] [CharZero k]
    [Algebra ℝ k] [Algebra k ℂ] [IsScalarTower ℝ k ℂ]
    (V W : FDRep k G) [Simple V] [Simple W] (hV : Function.Injective V.ρ)
    (hW : Function.Injective W.ρ)
    (hd : (¬ ∃ a : ℕ, Nonempty (DihedralGroup (4 * 2 ^ a) ≃* G)) →
      Module.finrank k V = Module.finrank k W) : table V = table W := by
  by_cases h : ∃ a : ℕ, Nonempty (DihedralGroup (4 * 2 ^ a) ≃* G)
  · obtain ⟨a, ⟨e⟩⟩ := h
    obtain ⟨x, s, z, D⟩ := Dihedral.exists_frame hG hc hn ⟨_, ⟨e.symm⟩⟩
    have hz : z ≠ 1 := fun he => by have := D.order; rw [he, orderOf_one] at this; omega
    apply Dihedral.table_eq D hG V W
    · rwa [V.ρ.ker_eq_bot hV, mem_bot]
    · rwa [W.ρ.ker_eq_bot hW, mem_bot]
  exact table_eq_of_no_plane_two hG hn hc V W hV hW (hd h)

include hG hn hc in
theorem faithful_real_table (V W : FDRep ℝ G) [Simple V] [Simple W]
    (hV : Function.Injective V.ρ) (hW : Function.Injective W.ρ) : table V = table W :=
  faithful_table hG hn hc V W hV hW fun h =>
    (finrank_real_exceptional hG hn hc h V hV).trans (finrank_real_exceptional hG hn hc h W hW).symm

include hG hn hc in
theorem faithful_complex_table (V W : FDRep ℂ G) [Simple V] [Simple W]
    (hV : Function.Injective V.ρ) (hW : Function.Injective W.ρ) : table V = table W :=
  faithful_table hG hn hc V W hV hW fun h =>
    (finrank_complex_exceptional hG hn hc h V hV).trans
      (finrank_complex_exceptional hG hn hc h W hW).symm

omit hG hn hc in
/-- Equal irreducible dimension tables give a single cyclotomic substitution
valid simultaneously for all character values. -/
theorem cyclotomic_of_table_eq {k : Type*} [Field k] [CharZero k] [Algebra k ℂ]
    (V W : FDRep k G) [Simple V] [Simple W] (h : table V = table W) :
    ∃ (n : ℕ) (hn : (Nat.card G).Coprime n), ∀ g : G, ∃ z : Cyclotomic (Nat.card G),
      Cyclotomic.complexEmbedding z = algebraMap k ℂ (V.character g) ∧
      Cyclotomic.complexEmbedding (Cyclotomic.powRingHom hn z) =
        algebraMap k ℂ (W.character g) := by
  obtain ⟨n, hcop, he⟩ := (dim_simple_eq_iff V W).mp h
  refine ⟨n, hcop, fun g => ?_⟩
  obtain ⟨z, hz, hzn⟩ := adams_cyclotomic (SplitK0.of V) g
  refine ⟨z, by simpa only [repRingCharacter_of] using hz, ?_⟩
  rw [hzn n hcop, character_adams, repRingCharacter_of, he]

end TopComb.BorelSmith
