module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Compactness.Compact
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Compact pieces on the free part of an action

For the free case of Lemma 2.2 of Kushkuley and Balanov, order a finite family
of open slices and assign each orbit of a compact invariant set to its first
slice. When the set misses the frontiers of all translates, each representative
piece is compact and the translates of all pieces partition the set.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace TopComb

variable {G X ι : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [Finite ι]

/-- Assigning orbits to the first member of an open cover by saturations yields
compact pieces. Each piece contains every point of the assigned orbits in the
corresponding member of the cover. -/
theorem exists_compact_orbit_representatives (U : ι → Set X) (ho : ∀ i, IsOpen (U i))
    {Z : Set X} (hc : IsCompact Z) (hz : ∀ (g : G) x, x ∈ Z → g • x ∈ Z)
    (hcov : Z ⊆ ⋃ i, (univ : Set G) • U i)
    (hb : Disjoint Z (⋃ i, (univ : Set G) • frontier (U i))) :
    ∃ D : ι → Set X, (∀ i, IsCompact (D i)) ∧ (∀ i, D i ⊆ Z) ∧ (∀ i, D i ⊆ U i) ∧
      (∀ i (g : G) x, x ∈ D i → g • x ∈ U i → g • x ∈ D i) ∧
      ∀ x ∈ Z, ∃! i, ∃ g : G, g⁻¹ • x ∈ D i := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let S (i : ι) := (univ : Set G) • U i
  let P (i : ι) := ⋃ j < i, S j
  let D (i : ι) := (Z ∩ closure (U i)) \ P i
  have hD (i : ι) : IsCompact (D i) := by
    have hp : IsOpen (P i) := isOpen_iUnion fun j => isOpen_iUnion fun _ => (ho j).smul_left
    exact (hc.inter_right isClosed_closure).inter_right hp.isClosed_compl
  have hu (i : ι) {x : X} (hx : x ∈ D i) : x ∈ U i := by
    by_contra hn
    have hm : x ∈ frontier (U i) := ⟨hx.1.2, fun h => hn (interior_subset h)⟩
    exact disjoint_left.mp hb hx.1.1 (mem_iUnion.mpr
      ⟨i, 1, mem_univ _, x, hm, one_smul G x⟩)
  have hs (i : ι) (k : G) {x : X} (hx : x ∈ S i) : k • x ∈ S i := by
    obtain ⟨g, -, y, hy, rfl⟩ := mem_smul.mp hx
    exact ⟨k * g, mem_univ _, y, hy, mul_smul _ _ _⟩
  refine ⟨D, hD, fun _ _ hx => hx.1.1, fun i _ h => hu i h, ?_, ?_⟩
  · intro i g x hx hg
    refine ⟨⟨hz g x hx.1.1, subset_closure hg⟩, fun h => hx.2 ?_⟩
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨j, hj, by simpa only [inv_smul_smul] using hs j g⁻¹ h⟩
  intro x hx
  let T := {i | x ∈ S i}
  have ht : T.Nonempty := mem_iUnion.mp (hcov hx)
  obtain ⟨i, hi, hmin⟩ := exists_min_image T id (Set.toFinite T) ht
  obtain ⟨g, -, y, hy, hyg⟩ := mem_smul.mp (show x ∈ S i from hi)
  have hgy : g⁻¹ • x = y := by rw [← hyg, inv_smul_smul]
  refine ⟨i, ⟨g, ⟨hz g⁻¹ x hx, subset_closure (hgy.symm ▸ hy)⟩, ?_⟩, ?_⟩
  · intro h
    obtain ⟨j, hj, h'⟩ := mem_iUnion₂.mp h
    apply hj.not_ge
    apply hmin j
    change x ∈ S j
    simpa only [smul_inv_smul] using hs j g h'
  · rintro j ⟨k, hk⟩
    have hij : i ≤ j := hmin j ⟨k, mem_univ _, _, hu j hk, smul_inv_smul _ _⟩
    exact hij.eq_or_lt.elim Eq.symm fun hlt =>
      (hk.2 (mem_iUnion₂.mpr ⟨i, hlt, hs i k⁻¹ hi⟩)).elim

/-- A compact invariant set covered by translates of open slices and avoiding
their translated frontiers admits compact representatives with unique translates. -/
theorem exists_compact_free_pieces (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hd : ∀ i (g : G) x, x ∈ U i → g • x ∈ U i → g = 1)
    {Z : Set X} (hc : IsCompact Z) (hz : ∀ (g : G) x, x ∈ Z → g • x ∈ Z)
    (hcov : Z ⊆ ⋃ i, (univ : Set G) • U i)
    (hb : Disjoint Z (⋃ i, (univ : Set G) • frontier (U i))) :
    ∃ D : ι → Set X, (∀ i, IsCompact (D i)) ∧ (∀ i, D i ⊆ Z) ∧
      ∀ x ∈ Z, ∃! b : ι × G, b.2⁻¹ • x ∈ D b.1 := by
  obtain ⟨D, hD, hZ, hu, -, hp⟩ := exists_compact_orbit_representatives U ho hc hz hcov hb
  refine ⟨D, hD, hZ, fun x hx => ?_⟩
  obtain ⟨i, ⟨g, hg⟩, huniq⟩ := hp x hx
  refine ⟨(i, g), hg, ?_⟩
  rintro ⟨j, k⟩ (hk : k⁻¹ • x ∈ D j)
  obtain rfl := huniq j ⟨k, hk⟩
  have hkg : k⁻¹ * g = 1 := hd _ _ _ (hu _ hg) (by rw [mul_smul, smul_inv_smul]; exact hu _ hk)
  exact Prod.ext rfl (inv_mul_eq_one.mp hkg)

end TopComb
