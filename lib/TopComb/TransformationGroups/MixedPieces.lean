module

public import TopComb.TransformationGroups.FreePieces
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic

/-!
# Compact pieces with different isotropy subgroups

For the counting step of Kushkuley and Balanov, Theorems 2.1 and 2.1′, each
representative piece has translates indexed by the left cosets of its
stabilizer. It suffices to cover the compact invariant set by translates of
open slices and avoid the frontiers. Different slices may have different
isotropy subgroups.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace TopComb

/-- A compact invariant set avoiding all the translated frontiers of an open
slice cover splits into compact pieces indexed by the cosets of the slice
stabilizers. Pieces are allowed to be empty. -/
theorem exists_compact_coset_pieces {G X ι : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [Finite ι]
    (H : ι → Subgroup G) (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    (hu : ∀ i (g : G), g ∈ H i → ∀ x ∈ U i, g • x ∈ U i)
    (hd : ∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g ∈ H i)
    {Z : Set X} (hc : IsCompact Z) (hz : ∀ (g : G) x, x ∈ Z → g • x ∈ Z)
    (hcov : Z ⊆ ⋃ i, (univ : Set G) • U i)
    (hb : Disjoint Z (⋃ i, (univ : Set G) • frontier (U i))) :
    ∃ K : ∀ i, G ⧸ H i → Set X, (∀ i a, IsCompact (K i a)) ∧ (∀ i a, K i a ⊆ Z) ∧
      (∀ i (g : G) x, g • x ∈ K i ↑g ↔ x ∈ K i ↑(1 : G)) ∧
      ∀ x ∈ Z, ∃! b : Σ i, G ⧸ H i, x ∈ K b.1 b.2 := by
  obtain ⟨D, hD, hZ, hU, htrans, hp⟩ :=
    exists_compact_orbit_representatives U ho hc hz hcov hb
  let K (i : ι) (a : G ⧸ H i) := a.out • D i
  have hs (i : ι) (g k : G) (x : X) (he : (↑g : G ⧸ H i) = ↑k)
      (hx : k⁻¹ • x ∈ D i) : g⁻¹ • x ∈ D i := by
    have h := htrans i _ _ hx (hu i _ (QuotientGroup.eq.mp he) _ (hU i hx))
    rwa [mul_smul, smul_inv_smul] at h
  have hm (i : ι) (g : G) (x : X) : x ∈ K i ↑g ↔ g⁻¹ • x ∈ D i := by
    have h : (↑(Quotient.out (↑g : G ⧸ H i)) : G ⧸ H i) = ↑g := Quotient.out_eq _
    exact mem_smul_set_iff_inv_smul_mem.trans ⟨hs i _ _ x h.symm, hs i _ _ x h⟩
  refine ⟨K, fun i a => (hD i).smul a.out, ?_, ?_, ?_⟩
  · intro i a x hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.mp hx
    exact hz _ _ (hZ i hy)
  · intro i g x
    rw [hm, hm, inv_smul_smul, inv_one, one_smul]
  · intro x hx
    obtain ⟨i, ⟨g, hg⟩, huniq⟩ := hp x hx
    refine ⟨⟨i, ↑g⟩, (hm i g x).mpr hg, ?_⟩
    rintro ⟨j, a⟩ (ha : x ∈ K j a)
    have hk : a.out⁻¹ • x ∈ D j := mem_smul_set_iff_inv_smul_mem.mp ha
    obtain rfl := huniq j ⟨a.out, hk⟩
    have he : (↑a.out : G ⧸ H j) = ↑g := QuotientGroup.eq.mpr
      (hd _ _ _ (hU _ hg) (by rw [mul_smul, smul_inv_smul]; exact hU _ hk))
    rw [show a = ↑g from (Quotient.out_eq a).symm.trans he]

end TopComb
