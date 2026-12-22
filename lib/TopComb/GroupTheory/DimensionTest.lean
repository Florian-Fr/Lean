module

public import TopComb.GroupTheory.PlaneFixed

/-!
# Detecting one irreducible dimension function

A pair of subgroups of relative index p detects V if the decrease of the
fixed dimension is d on V and zero on all irreducibles with different
dimension table. Keeping the kernel in H and the central elements of order
p in K allows these pairs to be lifted through quotients and normalizers.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G]

/-- The fixed dimension table of an actual representation. -/
abbrev table (V : FDRep k G) := dim k G (SplitK0.of V)

/-- A detecting pair over the kernel of V. -/
def HasTest (p d : ℕ) (V : FDRep k G) : Prop :=
  ∃ H K : Subgroup G, V.ρ.ker ≤ H ∧ H ≤ K ∧ H.relIndex K = p ∧
    (∀ z ∈ center G, z ^ p = 1 → z ∈ K) ∧
    table V H - table V K = d ∧
    ∀ (U : FDRep k G) [Simple U], table U H ≠ table U K → table U = table V

theorem table_zero_normal (V : FDRep k G) [Simple V] (N : Subgroup G)
    [N.Normal] (hn : ¬ N ≤ V.ρ.ker) : table V N = 0 := by
  rw [table, dim_of, fixed_normal_eq_bot V N hn, finrank_bot, Nat.cast_zero]

theorem table_of_le_ker (V : FDRep k G) {H : Subgroup G} (h : H ≤ V.ρ.ker) :
    table V H = Module.finrank k V := by
  have ht : Representation.invariants (V.ρ.comp H.subtype) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun v g => ?_
    change V.ρ g.val v = v
    rw [MonoidHom.mem_ker.mp (h g.property)]
    rfl
  rw [table, dim_of, ht, finrank_top]

theorem table_antitone (V : FDRep k G) : Antitone (table V) := by
  intro H K h
  rw [table, dim_of, dim_of, Nat.cast_le]
  exact Submodule.finrank_mono (fun _ hv g => hv ⟨g.val, h g.property⟩)

theorem table_nonneg (V : FDRep k G) (H : Subgroup G) : 0 ≤ table V H := by
  rw [table, dim_of]
  exact Int.natCast_nonneg _

theorem kernel_le_of_table_ne_zero (V : FDRep k G) [Simple V] {N H : Subgroup G}
    [N.Normal] (hle : N ≤ H) (hn : table V H ≠ 0) : N ≤ V.ρ.ker := by
  by_contra h
  exact hn (le_antisymm ((table_antitone V hle).trans_eq (table_zero_normal V N h))
    (table_nonneg V _))

end TopComb.BorelSmith
