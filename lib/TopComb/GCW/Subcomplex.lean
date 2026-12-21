module

public import TopComb.GCW.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Subcomplexes of relative `G`-CW complexes

T. tom Dieck, *Transformation Groups*, p. 99: a `G`-subcomplex of a relative `G`-complex `(C, D)`
is a pair `(E, E₀)` with `E` an invariant subset, `E₀` a closed invariant subset of `D`, and `E` the
union of `E₀` and a collection of open cells whose closed cells lie in `E`
(`TopComb.RelGCWComplex.IsSubcomplex`; we ask equivalently that `E ⊆ C`, `E ∩ D = E₀`, and that
every open cell meeting `E` has its closed cell in `E`).

* (1.7): a subcomplex is a relative `G`-complex with skeleta `E ∩ X_n`, and `E` is closed
  (`IsSubcomplex.toRelGCWComplex`, `IsSubcomplex.isClosed`);
* (1.8): the skeleta are subcomplexes (`isSubcomplex_skeletonLT`), and `(C, X_{n-1})` is a relative
  `G`-complex (`relSkeletonLT`);
* (1.9): intersections of subcomplexes are subcomplexes, and so are unions whose bases have closed
  union (`IsSubcomplex.iInter`, `IsSubcomplex.iUnion`);
* (1.12): for a family `𝔉` of subgroups closed under conjugation and under passing to larger
  subgroups (a closed family, tom Dieck I.6), the points with isotropy group in `𝔉` form a
  subcomplex when they meet `D` in a closed set (`isSubcomplex_isotropyIn`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X]

namespace RelGCWComplex

variable {C D : Set X} (K : RelGCWComplex G C D)

/-- A **`G`-subcomplex** `(E, E₀)` of the relative `G`-complex `(C, D)` (tom Dieck, p. 99). -/
structure IsSubcomplex (E E₀ : Set X) : Prop where
  subset : E ⊆ C
  inter_base : E ∩ D = E₀
  isClosed_base : IsClosed E₀
  smul_mem : ∀ (g : G), ∀ x ∈ E, g • x ∈ E
  closedCell_subset : ∀ n (j : K.cell n), (K.openCell n j ∩ E).Nonempty → K.closedCell n j ⊆ E

variable {K}

namespace IsSubcomplex

variable {E E₀ : Set X} (hE : K.IsSubcomplex E E₀)
include hE

theorem base_subset : E₀ ⊆ E := hE.inter_base ▸ inter_subset_left

theorem base_subset_base : E₀ ⊆ D := hE.inter_base ▸ inter_subset_right

theorem openCell_subset {n : ℕ} {j : K.cell n} (h : (K.openCell n j ∩ E).Nonempty) :
    K.openCell n j ⊆ E :=
  ((K.cells n).openCell_subset_closedCell j).trans (hE.closedCell_subset n j h)

/-- A subcomplex is the union of its base and the open cells it meets. -/
theorem mem_iff {x : X} :
    x ∈ E ↔ x ∈ E₀ ∨ ∃ n, ∃ j : K.cell n, x ∈ K.openCell n j ∧ K.openCell n j ⊆ E := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases K.mem_iff.1 (hE.subset hx) with h | ⟨n, j, hj⟩
    · exact .inl (hE.inter_base ▸ ⟨hx, h⟩)
    · exact .inr ⟨n, j, hj, hE.openCell_subset ⟨x, hj, hx⟩⟩
  · rintro (h | ⟨n, j, hj, h⟩)
    exacts [hE.base_subset h, h hj]

/-- **tom Dieck II(1.7).** A subcomplex is a relative `G`-complex, with skeleta `E ∩ X_n`. -/
@[simps]
def toRelGCWComplex [ContinuousSMul G X] : RelGCWComplex G E E₀ where
  skeletonLT n := E ∩ K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero, hE.inter_base]
  isGCellAttachment n := by
    let c := K.cells n
    let c' : GCellAttachment.{u, v, u} G (E ∩ K.skeletonLT n) (E ∩ K.skeletonLT (n + 1)) n :=
      { ι := {j : c.ι // (c.openCell j ∩ E).Nonempty}
        isotropy := fun j ↦ c.isotropy j.1
        isClosed_isotropy := fun j ↦ c.isClosed_isotropy j.1
        charMap := fun j ↦ c.charMap j.1
        smul_charMap := fun j ↦ c.smul_charMap j.1
        subset := inter_subset_inter_right _ (K.skeletonLT_subset_succ n)
        smul_mem_base := fun g x hx ↦ ⟨hE.smul_mem g x hx.1, K.smul_mem_skeletonLT g hx.2⟩
        smul_charMap_mem := fun j g x ↦
          ⟨hE.closedCell_subset n j.1 j.2 ⟨(g, x), rfl⟩, c.smul_charMap_mem j.1 g x⟩
        charMap_mem_base := fun j x hx ↦
          ⟨hE.closedCell_subset n j.1 j.2 ⟨(1, x), one_smul G _⟩, c.charMap_mem_base j.1 x hx⟩
        charMap_notMem_base := fun j x hx h ↦ c.charMap_notMem_base j.1 x hx h.2
        injective := fun hx hx' h ↦ by
          obtain ⟨h1, h2, h3⟩ := c.injective hx hx' h
          exact ⟨Subtype.ext h1, h2, h3⟩
        exists_eq := fun y hy hyn ↦ by
          have hyn' : y ∉ K.skeletonLT n := fun h ↦ hyn ⟨hy.1, h⟩
          obtain ⟨j, g, x, hx, rfl⟩ := c.exists_eq y hy.2 hyn'
          exact ⟨⟨j, _, c.smul_charMap_mem_openCell j g hx, hy.1⟩, g, x, hx, rfl⟩
        isClosed_of := fun S hS hSA hcell ↦ by
          refine c.isClosed_of S (hS.trans inter_subset_right) ?_ fun j ↦ ?_
          · have : S ∩ K.skeletonLT n = S ∩ (E ∩ K.skeletonLT n) := by
              rw [← inter_assoc, inter_eq_left.2 (hS.trans inter_subset_left)]
            rwa [this]
          · by_cases hj : (c.openCell j ∩ E).Nonempty
            · exact hcell ⟨j, hj⟩
            · have : {p : G × CubeDisk n | p.1 • c.charMap j p.2 ∈ S} =
                  {p | c.cellMap j p ∈ S ∩ (E ∩ K.skeletonLT n)} := by
                ext p
                refine ⟨fun h ↦ ⟨h, (hS h).1, ?_⟩, fun h ↦ h.1⟩
                rcases CubeDisk.norm_lt_one_or_eq_one p.2 with hp | hp
                · exact absurd ⟨_, c.smul_charMap_mem_openCell j p.1 hp, (hS h).1⟩ hj
                · exact c.smul_mem_base p.1 _ (c.charMap_mem_base j p.2 hp)
              rw [this]
              exact hSA.preimage (c.continuous_cellMap j) }
    exact c'.isGCellAttachment
  isClosed_base := hE.isClosed_base
  iUnion_skeletonLT := by rw [← inter_iUnion, K.iUnion_skeletonLT, inter_eq_left.2 hE.subset]
  isClosed_of_inter S hS hSn := K.isClosed_of_inter S (hS.trans hE.subset) fun n ↦ by
    have : S ∩ K.skeletonLT n = S ∩ (E ∩ K.skeletonLT n) := by
      rw [← inter_assoc, inter_eq_left.2 hS]
    rw [this]
    exact hSn n

/-- **tom Dieck II(1.7).** A subcomplex is closed. -/
theorem isClosed [ContinuousSMul G X] : IsClosed E := hE.toRelGCWComplex.isClosed

end IsSubcomplex

variable (K)

/-- **tom Dieck II(1.8).** The skeleta are subcomplexes. -/
theorem isSubcomplex_skeletonLT (n : ℕ) : K.IsSubcomplex (K.skeletonLT n) D where
  subset := K.skeletonLT_subset n
  inter_base := inter_eq_right.2 (K.base_subset_skeletonLT n)
  isClosed_base := K.isClosed_base
  smul_mem g _ hx := K.smul_mem_skeletonLT g hx
  closedCell_subset m j h := by
    obtain ⟨x, hx, hxn⟩ := h
    exact (K.closedCell_subset_skeletonLT m j).trans
      (K.skeletonLT_mono ((K.mem_skeletonLT_of_mem_openCell hx).1 hxn))

/-- The base is a subcomplex. -/
theorem isSubcomplex_base : K.IsSubcomplex D D where
  subset := K.base_subset
  inter_base := inter_self D
  isClosed_base := K.isClosed_base
  smul_mem g _ hx := K.smul_mem_base g hx
  closedCell_subset n j h := by
    obtain ⟨x, hx, hxD⟩ := h
    exact absurd hxD (disjoint_left.1 (K.disjoint_openCell_base n j) hx)

/-- **tom Dieck II(1.8).** `(C, X_{n-1})` is a relative `G`-complex, with skeleta `X_{max m n - 1}`
(the book's `(X, X_n)` is `relSkeletonLT (n + 1)`). -/
@[simps]
def relSkeletonLT (n : ℕ) : RelGCWComplex G C (K.skeletonLT n) where
  skeletonLT m := K.skeletonLT (max m n)
  skeletonLT_zero := by rw [Nat.zero_max]
  isGCellAttachment m := by
    rcases lt_or_ge m n with h | h
    · rw [max_eq_right h.le, max_eq_right (Nat.succ_le_of_lt h)]
      exact (GCellAttachment.empty G _ (fun g _ hx ↦ K.smul_mem_skeletonLT g hx) m :
        GCellAttachment.{u, v, 0} G _ _ m).isGCellAttachment
    · rw [max_eq_left h, max_eq_left (h.trans (Nat.le_succ m))]
      exact K.isGCellAttachment m
  isClosed_base := K.isClosed_skeletonLT n
  iUnion_skeletonLT := by
    exact Subset.antisymm (iUnion_subset fun m ↦ K.skeletonLT_subset _)
      (K.iUnion_skeletonLT.symm.subset.trans
        (iUnion_mono fun m ↦ K.skeletonLT_mono (le_max_left m n)))
  isClosed_of_inter S hS hSm := K.isClosed_of_inter S hS fun m ↦ by
    have : S ∩ K.skeletonLT m = (S ∩ K.skeletonLT (max m n)) ∩ K.skeletonLT m := by
      rw [inter_assoc, inter_eq_right.2 (K.skeletonLT_mono (le_max_left m n))]
    rw [this]
    exact (hSm m).inter (K.isClosed_skeletonLT m)

variable {K}

/-- **tom Dieck II(1.9).** The intersection of subcomplexes is a subcomplex (relative to `C`, so
that the empty intersection is `(C, D)`). -/
theorem IsSubcomplex.iInter {ι : Sort*} {E E₀ : ι → Set X} (h : ∀ i, K.IsSubcomplex (E i) (E₀ i)) :
    K.IsSubcomplex (C ∩ ⋂ i, E i) (D ∩ ⋂ i, E₀ i) where
  subset := inter_subset_left
  inter_base := by
    ext x
    simp only [mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨⟨_, hx⟩, hxD⟩ ↦ ⟨hxD, fun i ↦ (h i).inter_base ▸ ⟨hx i, hxD⟩⟩,
      fun ⟨hxD, hx⟩ ↦ ⟨⟨K.base_subset hxD, fun i ↦ (h i).base_subset (hx i)⟩, hxD⟩⟩
  isClosed_base := K.isClosed_base.inter (isClosed_iInter fun i ↦ (h i).isClosed_base)
  smul_mem g x hx := ⟨K.smul_mem g hx.1, mem_iInter.2 fun i ↦ (h i).smul_mem g x
    (mem_iInter.1 hx.2 i)⟩
  closedCell_subset n j hj := by
    obtain ⟨x, hxj, hxC, hx⟩ := hj
    refine subset_inter (K.closedCell_subset n j) (subset_iInter fun i ↦ ?_)
    exact (h i).closedCell_subset n j ⟨x, hxj, mem_iInter.1 hx i⟩

/-- **tom Dieck II(1.9).** The union of subcomplexes is a subcomplex if the union of their bases
is closed. -/
theorem IsSubcomplex.iUnion {ι : Sort*} {E E₀ : ι → Set X} (h : ∀ i, K.IsSubcomplex (E i) (E₀ i))
    (hE₀ : IsClosed (⋃ i, E₀ i)) : K.IsSubcomplex (⋃ i, E i) (⋃ i, E₀ i) where
  subset := iUnion_subset fun i ↦ (h i).subset
  inter_base := by
    rw [iUnion_inter]
    exact iUnion_congr fun i ↦ (h i).inter_base
  isClosed_base := hE₀
  smul_mem g x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, (h i).smul_mem g x hi⟩
  closedCell_subset n j hj := by
    obtain ⟨x, hxj, hx⟩ := hj
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ((h i).closedCell_subset n j ⟨x, hxj, hi⟩).trans (subset_iUnion E i)

/-! ### Points with isotropy in a closed family -/

/-- The points of `X` whose isotropy group lies in the set `𝔉` of subgroups; `X(𝔉)` in tom Dieck,
I(6.1). -/
def isotropyIn (𝔉 : Set (Subgroup G)) : Set X := {x | MulAction.stabilizer G x ∈ 𝔉}

variable (K) in
/-- **tom Dieck II(1.12).** Let `𝔉` be a closed family of subgroups: closed under conjugation and
under passing to larger subgroups (tom Dieck I.6). If the points of `D` with isotropy in `𝔉` form a
closed set, then the points of `C` with isotropy in `𝔉` form a subcomplex. -/
theorem isSubcomplex_isotropyIn {𝔉 : Set (Subgroup G)}
    (hconj : ∀ H ∈ 𝔉, ∀ g : G, H.map (MulAut.conj g).toMonoidHom ∈ 𝔉)
    (hsup : ∀ H ∈ 𝔉, ∀ H' : Subgroup G, H ≤ H' → H' ∈ 𝔉)
    (hD : IsClosed (D ∩ isotropyIn 𝔉)) :
    K.IsSubcomplex (C ∩ isotropyIn 𝔉) (D ∩ isotropyIn 𝔉) where
  subset := inter_subset_left
  inter_base := by
    rw [inter_right_comm, inter_eq_right.2 K.base_subset]
  isClosed_base := hD
  smul_mem g x hx := by
    refine ⟨K.smul_mem g hx.1, ?_⟩
    change MulAction.stabilizer G (g • x) ∈ 𝔉
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    exact hconj _ hx.2 g
  closedCell_subset n j hj := by
    obtain ⟨_, ⟨g, x, hx, rfl⟩, -, hstab⟩ := hj
    -- the isotropy group of the cell lies in `𝔉`
    have hH : K.isotropy n j ∈ 𝔉 := by
      refine hsup _ (hconj _ hstab g⁻¹) _ ?_
      rintro _ ⟨k, hk, rfl⟩
      have hk' : (k * g) • (K.cells n).charMap j x = g • (K.cells n).charMap j x := by
        rw [mul_smul]
        exact hk
      obtain ⟨-, -, h3⟩ := (K.cells n).injective hx hx hk'
      have := inv_mem h3
      simpa [MulAut.conj_apply, mul_assoc] using this
    rintro _ ⟨⟨g', x'⟩, rfl⟩
    refine ⟨K.closedCell_subset n j ⟨(g', x'), rfl⟩, ?_⟩
    refine hsup _ (hconj _ hH g') _ ?_
    rintro _ ⟨h, hh, rfl⟩
    change (g' * h * g'⁻¹) • g' • (K.cells n).charMap j x' = g' • (K.cells n).charMap j x'
    rw [smul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul, (K.cells n).smul_charMap j h hh]

end RelGCWComplex

end TopComb
