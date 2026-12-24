module

public import TauCeti.AlgebraicTopology.Cellular.LocalDegree
public import TopComb.ClassifyingSpaces.PeriodicCells.LabelledCells
public import TopComb.ClassifyingSpaces.PeriodicCells.PeriodicGenerators
public import TopComb.ClassifyingSpaces.PeriodicCells.ContractibleChains

/-!
# Contractible complexes whose cellular chains form the periodic complex

Let `G` be a finite cyclic group with generator `g` and let `K` be a contractible `G`-complex with
one free cell in every dimension, the translates of which are distinguished by closed sets `F_x`,
`x ∈ G` (`TopComb.CellSectors`). Suppose that a `(2j+1)`-cell meets only two of the open
`2j`-cells: `F_1` in dimension `2j+1` meets the open cells in `F_x` in dimension `2j` only for
`x = 1` and `x = g`. Then the cellular chain complex of `K` is the periodic complex
(`TopComb.RelGCWComplex.exists_iso_periodicComplex`). No degree of an attaching map has to be
computed: the boundaries are determined by the supports and the exactness of the complex.
-/

@[expose] public section

noncomputable section

open Set Metric Topology TauCeti

namespace TopComb.RelGCWComplex

variable {G X : Type} [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] {C : Set X}

section Incidence

variable [Group G] [MulAction G X] [ContinuousSMul G X] (K : RelGCWComplex.{0, 0} G C ∅)
  (R : Type) [CommRing R]

/-- The coefficient of a cell in the boundary of another one vanishes if the centre of the first
does not lie in the boundary of the second. -/
theorem cellularBasis_repr_d_eq_zero (n : ℕ) (i : K.OrdCell n) (o : K.OrdCell (n + 1))
    (h : K.ordMap n i 0 ∉ K.ordMap (n + 1) o '' sphere 0 1) :
    (K.cellularBasis R n).repr (((K.cellularChains R).d (n + 1) n).hom.toLinearMap
      (K.cellularBasis R (n + 1) o)) i = 0 := by
  let := K.toRelCWComplex
  rw [cellularChains_d_hom]
  have hmem : K.ordMap n i 0 ∈ RelCWComplex.openCell (C := C) n i :=
    ⟨0, mem_ball_self one_pos, rfl⟩
  have h₁ := cellularIncidence_eq_zero_of_not_mem_cellFrontier C R
    ⟨_, RelCWComplex.openCell_subset_skeletonLT n i hmem⟩ hmem o h
  rwa [cellularIncidence_def] at h₁

end Incidence

variable [CommGroup G] [Fintype G] [MulAction G X] [ContinuousSMul G X]
  (K : RelGCWComplex.{0, 0} G C ∅)

/-- **A criterion for the periodic complex.** A contractible complex of a finite cyclic group with
one free cell in every dimension, for which the odd cells meet the preceding open cells only in the
two translates by `1` and the generator `g`, has the periodic complex
`⋯ → R[G] --N→ R[G] --T→ R[G]` as cellular chain complex; the augmentation of `R[G]` corresponds to
a map that is `1` on the vertices. -/
theorem exists_iso_periodicComplex [ContractibleSpace C] (R : Type) [CommRing R] {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (F : ∀ n, CellSectors G (K.skeletonLT n) (K.skeletonLT (n + 1)))
    (hF : ∀ j x, ∀ y ∈ K.skeletonLT (2 * j + 1) \ K.skeletonLT (2 * j),
      y ∈ (F (2 * j + 1)).sector 1 → y ∈ (F (2 * j)).sector x → x = 1 ∨ x = g) :
    ∃ φ : ∀ n, (Representation.leftRegular R G).Equiv ((K.cellularChains R).X n).ρ,
      (∀ n, ∃ (o : K.OrdCell n) (s : Rˣ),
        φ n (MonoidAlgebra.single 1 1) = (s : R) • K.cellularBasis R n o) ∧
      ∀ n v, ((K.cellularChains R).d (n + 1) n).hom.toLinearMap (φ (n + 1) v) =
        φ n (periodicOperator R g n v) := by
  classical
  choose ℓ hℓ hsec using fun n ↦ (F n).exists_label (K.cells n) (K.isClosed_skeletonLT n)
  let b (n : ℕ) : Module.Basis G R ((K.cellularChains R).X n) :=
    (K.cellularBasis R n).reindex (ℓ n)
  have hb₀ (n : ℕ) (x : G) : b n x = K.cellularBasis R n ((ℓ n).symm x) :=
    Module.Basis.reindex_apply _ _ _
  have hb (n : ℕ) (x y : G) : ((K.cellularChains R).X n).ρ x (b n y) = b n (x * y) := by
    rw [hb₀, hb₀, cellularChains_basis]
    congr 1
    rw [Equiv.eq_symm_apply, hℓ, Equiv.apply_symm_apply]
  obtain ⟨⟨ε, hε, hex₀⟩, hex⟩ := K.exists_augmentation_exact R
  have hd (n : ℕ) (x : G) : ((K.cellularChains R).d (n + 1) n).hom.toLinearMap ∘ₗ
      ((K.cellularChains R).X (n + 1)).ρ x = ((K.cellularChains R).X n).ρ x ∘ₗ
        ((K.cellularChains R).d (n + 1) n).hom.toLinearMap :=
    ((K.cellularChains R).d (n + 1) n).hom.isIntertwining' x
  have hs (j : ℕ) : ∃ a c : R, ((K.cellularChains R).d (2 * j + 1) (2 * j)).hom.toLinearMap
      (b (2 * j + 1) 1) = a • b (2 * j) 1 + c • b (2 * j) g := by
    let v := ((K.cellularChains R).d (2 * j + 1) (2 * j)).hom.toLinearMap (b (2 * j + 1) 1)
    have hv (x : G) (hx : ¬ (x = 1 ∨ x = g)) : (b (2 * j)).repr v x = 0 := by
      rw [Module.Basis.repr_reindex_apply]
      change (K.cellularBasis R (2 * j)).repr (((K.cellularChains R).d (2 * j + 1)
        (2 * j)).hom.toLinearMap (b (2 * j + 1) 1)) _ = 0
      rw [hb₀]
      refine K.cellularBasis_repr_d_eq_zero R _ _ _ fun ⟨y, hy, h⟩ ↦ hx ?_
      have h₃ := hsec (2 * j + 1) ((ℓ _).symm 1) y (sphere_subset_closedBall hy)
      have h₄ := hsec (2 * j) ((ℓ _).symm x) 0 (mem_closedBall_self zero_le_one)
      rw [Equiv.apply_symm_apply] at h₃ h₄
      have h₅ : (K.cells (2 * j + 1)).ordMap ((ℓ _).symm 1) y =
          (K.cells (2 * j)).ordMap ((ℓ _).symm x) 0 := h
      rw [h₅] at h₃
      exact hF j x _ (CellSectors.ordMap_mem_diff _ _ (mem_ball_self one_pos)) h₃ h₄
    have hsum : v = ∑ x, (b (2 * j)).repr v x • b (2 * j) x := ((b (2 * j)).sum_repr v).symm
    by_cases h₁ : g = 1
    · refine ⟨(b (2 * j)).repr v 1, 0, hsum.trans ?_⟩
      rw [zero_smul, add_zero]
      exact Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) fun x _ hx ↦ by
        rw [hv x (by simpa [h₁] using hx), zero_smul]
    · refine ⟨(b (2 * j)).repr v 1, (b (2 * j)).repr v g, hsum.trans ?_⟩
      rw [← Finset.sum_pair (Ne.symm h₁) (f := fun x ↦ (b (2 * j)).repr v x • b (2 * j) x)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_).symm
      rw [hv x (by simpa using hx), zero_smul]
  obtain ⟨φ, h₁, -, h₂⟩ := exists_periodicGenerators
    (ρ := fun n ↦ ((K.cellularChains R).X n).ρ) (b := b)
    (d := fun n ↦ ((K.cellularChains R).d (n + 1) n).hom.toLinearMap) hg hb hd
    (ε := ε) (fun x ↦ by rw [hb₀, hε]) hex₀ hex hs
  refine ⟨φ, fun n ↦ ?_, h₂⟩
  obtain ⟨s, h⟩ := h₁ n
  exact ⟨(ℓ n).symm 1, s, by rw [h, hb₀]⟩

end TopComb.RelGCWComplex
