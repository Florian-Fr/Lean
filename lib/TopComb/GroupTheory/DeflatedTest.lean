module

public import TopComb.GroupTheory.DeflatedSimple
public import TopComb.GroupTheory.TestCondition

/-!
# Lifting dimension tests from the faithful quotient

Pull the detecting subgroups back from `G / ker V`. A simple representation whose fixed
dimensions differ on this pair has a nonzero fixed space on the smaller subgroup. Its kernel
therefore contains `ker V`, so it too descends to the same quotient.
-/

@[expose] public section

noncomputable section

namespace TopComb.BorelSmith

open TauCeti Subgroup CategoryTheory
open scoped Classical

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Group G] [Fintype G] {p : ℕ}

/-- A test for the faithful representation of the quotient gives a test upstairs. -/
theorem testWith_of_quotient {P : ℕ → Subgroup G → Subgroup G → Prop}
    (V : FDRep k G) [Simple V] (hne : V.ρ.ker ≠ ⊤)
    (ih : ∀ (W : FDRep k (G ⧸ V.ρ.ker)) [Simple W], W.ρ.ker ≠ ⊤ →
      TestWith p W (fun d H K => P d (H.comap (QuotientGroup.mk' V.ρ.ker))
        (K.comap (QuotientGroup.mk' V.ρ.ker)))) :
    TestWith p V P := by
  let π := QuotientGroup.mk' V.ρ.ker
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective V.ρ.ker
  have hmap (A : Subgroup (G ⧸ V.ρ.ker)) : (A.comap π).map π = A := by
    ext a
    rw [mem_map]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro ha
      obtain ⟨g, rfl⟩ := hπ a
      exact ⟨g, ha, rfl⟩
  obtain ⟨W, hW, hfaith, hdim⟩ := exists_deflated_simple V V.ρ.ker le_rfl
  have : Nontrivial (G ⧸ V.ρ.ker) := QuotientGroup.nontrivial_iff.mpr hne
  have hw : W.ρ.ker ≠ ⊤ := by
    rw [W.ρ.ker_eq_bot_iff.mpr (hfaith rfl)]
    exact bot_ne_top
  obtain ⟨d, H, K, hd, hP, _, hHK, hidx, hcenter, hdiff, htest⟩ := ih W hw
  have hker : V.ρ.ker ≤ H.comap π := by
    intro g hg
    have he : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    rw [mem_comap, he]
    exact H.one_mem
  have hle : H.comap π ≤ K.comap π := comap_mono hHK
  have liftTable (A : Subgroup (G ⧸ V.ρ.ker)) : table V (A.comap π) = table W A :=
    (hdim _).trans (congrArg (table W) (hmap A))
  refine ⟨d, H.comap π, K.comap π, hd, hP, hker, hle, ?_, ?_, ?_, ?_⟩
  · rw [relIndex_comap, hmap, hidx]
  · intro z hz hp
    refine hcenter (π z) (mem_center_iff.mpr ?_) (by rw [← map_pow, hp, map_one])
    intro a
    obtain ⟨g, rfl⟩ := hπ a
    rw [← map_mul, ← map_mul, mem_center_iff.mp hz g]
  · rwa [liftTable, liftTable]
  · intro U hU hdiffU
    have hpos : table U (H.comap π) ≠ 0 := by
      intro he
      exact hdiffU (he.trans (le_antisymm (table_nonneg U _)
        ((table_antitone U hle).trans_eq he)))
    obtain ⟨T, hT, _, hdimT⟩ := exists_deflated_simple U V.ρ.ker
      (kernel_le_of_table_ne_zero U hker hpos)
    have liftT (A : Subgroup (G ⧸ V.ρ.ker)) : table U (A.comap π) = table T A :=
      (hdimT _).trans (congrArg (table T) (hmap A))
    rw [liftT, liftT] at hdiffU
    have ht := htest T hdiffU
    funext A
    exact (hdimT A).trans ((congrFun ht (A.map π)).trans (hdim A).symm)

end TopComb.BorelSmith
