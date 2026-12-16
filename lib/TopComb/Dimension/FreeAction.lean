module

public import TopComb.Dimension.Covering
public import TopComb.Dimension.Iteration
public import TopComb.Index.GroupGenusCompact
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Free actions on spaces of finite covering dimension

`TopComb.GroupGenus.genusLE_succ_of_coveringDimLE`: if a finite group `G` acts freely and
continuously on a paracompact Hausdorff space `Y` of covering dimension at most `n`
(`TopComb.CoveringDimLE Y n`), then `Y` is covered by the translates of `n + 1` open slices
(`GroupGenus.GenusLE G Y (n + 1)`). With the genus–index bridge this gives `ind_G Y ≤ dim Y`
(J. Matoušek, *Using the Borsuk–Ulam Theorem*, p. 96, footnote 2, and p. 151, footnote 3) and
Dold's theorem for paracompact spaces (Theorem 6.2.6 of the book).

The proof works with `G`-invariant sets of `Y` in place of sets of the orbit space.
* Paracompactness gives a locally finite cover of `Y` by saturations `G • v s` of open slices,
  and a locally finite cover by saturations of closed slices `C t`, each meeting finitely many
  `G • v s`.
* For a closed slice `C`, the covering dimension of `Y` shrinks an invariant open cover so that
  every point of `G • C` lies in at most `n + 1` members (`exists_invariant_step`): shrink on `C`
  (`CoveringDimLE.exists_shrinking_on`) and remove the translates of what was removed. The steps
  are combined by `TopComb.exists_shrinking_of_locallyFinite_steps`; the result is a locally finite
  invariant open cover `W` of order at most `n + 1` with `W s ⊆ G • v s`.
* An invariant partition of unity `φ` subordinate to `W` (a partition of unity averaged over `G`)
  defines, for every finite set `σ` of indices, the open invariant set `O σ` of points at which the
  `φ j` with `j ∈ σ` are positive and larger than all the others. For `|σ| = |σ'|` and `σ ≠ σ'`
  these sets are disjoint, they cover `Y` with `1 ≤ |σ| ≤ n + 1`, and `O σ ⊆ W j` for `j ∈ σ`. The
  slice of colour `c` is the union of the sets `v j ∩ O σ` with `|σ| = c + 1` and `j ∈ σ` chosen.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb.GroupGenus

variable {G : Type*} [Group G] [Finite G] {Y : Type*} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousConstSMul G Y]

/-- The saturation `G • A = {y | ∃ g, g • y ∈ A}` of a set. -/
def sat (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (A : Set Y) : Set Y :=
  ⋃ g : G, (fun y => g • y) ⁻¹' A

omit [Finite G] [TopologicalSpace Y] [ContinuousConstSMul G Y] in
theorem mem_sat {A : Set Y} {y : Y} : y ∈ sat G A ↔ ∃ g : G, g • y ∈ A := mem_iUnion

omit [Finite G] [TopologicalSpace Y] [ContinuousConstSMul G Y] in
theorem subset_sat (A : Set Y) : A ⊆ sat G A := fun y hy => mem_sat.2 ⟨1, by simpa using hy⟩

omit [Finite G] [TopologicalSpace Y] [ContinuousConstSMul G Y] in
theorem smul_mem_sat {A : Set Y} {y : Y} (g : G) (hy : y ∈ sat G A) : g • y ∈ sat G A := by
  obtain ⟨h, hh⟩ := mem_sat.1 hy
  exact mem_sat.2 ⟨h * g⁻¹, by rwa [mul_smul, inv_smul_smul]⟩

omit [Finite G] in
theorem isOpen_sat {A : Set Y} (hA : IsOpen A) : IsOpen (sat G A) :=
  isOpen_iUnion fun g => hA.preimage (continuous_const_smul g)

theorem isClosed_sat {A : Set Y} (hA : IsClosed A) : IsClosed (sat G A) :=
  isClosed_iUnion_of_finite fun g => hA.preimage (continuous_const_smul g)

/-- The saturations of a locally finite family form a locally finite family. -/
theorem locallyFinite_sat {ι : Type*} {A : ι → Set Y} (hA : LocallyFinite A) :
    LocallyFinite fun i => sat G (A i) := by
  intro y
  have h : ∀ g : G, ∃ N ∈ 𝓝 y, {i | ((fun y => g • y) ⁻¹' A i ∩ N).Nonempty}.Finite :=
    fun g => hA.preimage_continuous (continuous_const_smul g) y
  choose N hN hfin using h
  refine ⟨⋂ g, N g, iInter_mem.2 hN, (finite_iUnion hfin).subset fun i hi => ?_⟩
  obtain ⟨z, hz, hzN⟩ := hi
  obtain ⟨g, hg⟩ := mem_sat.1 hz
  exact mem_iUnion.2 ⟨g, z, hg, mem_iInter.1 hzN g⟩

/-- A set is invariant. -/
def IsInv (G : Type*) [Group G] {Y : Type*} [MulAction G Y] (A : Set Y) : Prop :=
  ∀ (g : G) (y : Y), y ∈ A → g • y ∈ A

omit [Finite G] [TopologicalSpace Y] [ContinuousConstSMul G Y] in
theorem IsInv.smul_mem_iff {A : Set Y} (hA : IsInv G A) (g : G) {y : Y} :
    g • y ∈ A ↔ y ∈ A :=
  ⟨fun h => by simpa using hA g⁻¹ _ h, hA g y⟩

/-- **The invariant shrinking step.** Let `dim Y ≤ n`, let `C` be a closed set meeting every orbit
at most once, and let `U` be an invariant open cover of which finitely many members meet `C`.
Removing closed invariant sets `E i ⊆ G • C` leaves a cover in which every point of `G • C` lies in
at most `n + 1` members. -/
theorem exists_invariant_step {n : ℕ} (hdim : CoveringDimLE Y n) {C : Set Y} (hC : IsClosed C)
    (hCs : ∀ (g : G) (c : Y), c ∈ C → g • c ∈ C → g = 1) {S : Type*} (U : S → Set Y)
    (hUo : ∀ i, IsOpen (U i)) (hUi : ∀ i, IsInv G (U i)) (hUc : ⋃ i, U i = univ)
    (hfin : {i | (U i ∩ C).Nonempty}.Finite) :
    ∃ E : S → Set Y, (∀ i, IsClosed (E i)) ∧ (∀ i, E i ⊆ sat G C) ∧ (∀ i, IsInv G (E i)) ∧
      ⋃ i, (U i \ E i) = univ ∧ ∀ y ∈ sat G C, {i | y ∈ U i \ E i}.encard ≤ n + 1 := by
  obtain ⟨W, hWo, hWU, hCW, hWord⟩ := hdim.exists_shrinking_on hC U hUo hUc hfin
  refine ⟨fun i => sat G (C \ W i), fun i => isClosed_sat (hC.sdiff (hWo i)),
    fun i => fun y hy => ?_, fun i g y hy => smul_mem_sat g hy, eq_univ_of_forall fun y => ?_,
    fun y hy => ?_⟩
  · obtain ⟨g, hg⟩ := mem_sat.1 hy
    exact mem_sat.2 ⟨g, hg.1⟩
  · by_cases hy : y ∈ sat G C
    · obtain ⟨g, hg⟩ := mem_sat.1 hy
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hCW hg)
      refine mem_iUnion.2 ⟨i, (hUi i).smul_mem_iff g |>.1 (hWU i hi), fun hE => ?_⟩
      obtain ⟨g', hg'⟩ := mem_sat.1 hE
      have h2 : (g' * g⁻¹) • (g • y) ∈ C := by
        rw [mul_smul, inv_smul_smul]
        exact hg'.1
      have h1 : g' * g⁻¹ = 1 := hCs (g' * g⁻¹) (g • y) hg h2
      rw [mul_inv_eq_one] at h1
      subst h1
      exact hg'.2 hi
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hUc ▸ mem_univ y)
      exact mem_iUnion.2 ⟨i, hi, fun hE => hy (by
        obtain ⟨g, hg⟩ := mem_sat.1 hE
        exact mem_sat.2 ⟨g, hg.1⟩)⟩
  · obtain ⟨g, hg⟩ := mem_sat.1 hy
    refine (encard_le_encard fun i hi => ?_).trans (hWord _ hg)
    by_contra hni
    exact hi.2 (mem_sat.2 ⟨g, hg, hni⟩)

end TopComb.GroupGenus
