module

public import TopComb.LoopHomology.CubicalSupport
public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.Basic
public import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# Relative homology classes and chains

This module translates between classes in the relative cubical homology of a pair `(Y, A)` and
chains of `Y` whose boundary is supported in `A`, and between classes in the homology of a space
and cycles.  Chains are elements of the direct sum `⨁ₙ Nₙ(Y; R)`.

## Main results

* `TopComb.LoopHomology.exists_isCubicalRepresentative_of_differential_mem`: a chain whose boundary
  is supported in `A` represents a relative class.
* `TopComb.LoopHomology.exists_eq_differential_add_of_isCubicalRepresentative`: two chains that
  represent the same relative class differ by a boundary and a chain supported in `A`.
* `TopComb.LoopHomology.exists_cycle_of_differential_eq_zero`,
  `TopComb.LoopHomology.exists_differential_eq_of_homologyπ_eq_zero`: the same for the homology of
  a space.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti HomologicalComplex

universe u

namespace TopComb.LoopHomology

variable {R : Type u} [CommRing R] {Y : TopCat.{u}}

/-- The differential of the cubical chain complex, read in the direct sum of the chains. -/
theorem lof_d {n : ℕ} (c : ((normalizedCubicalChainComplex R).obj Y).X n) :
    cubicalChainLof Y R (n - 1) (((normalizedCubicalChainComplex R).obj Y).d n (n - 1) c) =
      cubicalChainDifferential Y R (cubicalChainLof Y R n c) := by
  rcases n with _ | n
  · refine Eq.trans ?_ (cubicalChainDifferential_lof_zero Y R c).symm
    refine (congrArg (cubicalChainLof Y R (0 - 1)) ?_).trans (map_zero _)
    rw [((normalizedCubicalChainComplex R).obj Y).shape 0 (0 - 1) (by simp)]
    rfl
  · exact (congrArg (cubicalChainLof Y R n) (normalizedCubicalChainComplex_obj_d_apply Y n c)).trans
      (cubicalChainDifferential_lof_succ Y R n c).symm

/-- The inclusion of the homogeneous chains into the direct sum is injective. -/
theorem lof_injective (n : ℕ) : Function.Injective (cubicalChainLof Y R n) :=
  DirectSum.of_injective (β := fun n ↦ NormalizedCubicalChain Y R n) n

/-- A cycle of a space, read as a homogeneous chain with vanishing differential, comes from a
cycle of the chain complex. -/
theorem exists_cycle_of_differential_eq_zero {n : ℕ} (c : NormalizedCubicalChain Y R n)
    (hc : cubicalChainDifferential Y R (cubicalChainLof Y R n c) = 0) :
    ∃ z : ((normalizedCubicalChainComplex R).obj Y).cycles n,
      ((normalizedCubicalChainComplex R).obj Y).iCycles n z = c := by
  refine ⟨_, ((normalizedCubicalChainComplex R).obj Y).iCycles_moduleCatCyclesMk (n := n) c (n - 1)
    (ChainComplex.next_nat n) ?_⟩
  refine lof_injective (Y := Y) (R := R) (n - 1) ?_
  exact (lof_d (Y := Y) (R := R) c).trans (hc.trans (map_zero _).symm)

/-- The chain underlying a cycle has vanishing differential. -/
theorem differential_iCycles {n : ℕ} (z : ((normalizedCubicalChainComplex R).obj Y).cycles n) :
    cubicalChainDifferential Y R (cubicalChainLof Y R n
      (((normalizedCubicalChainComplex R).obj Y).iCycles n z)) = 0 := by
  exact (lof_d (Y := Y) (R := R) _).symm.trans ((congrArg (cubicalChainLof Y R (n - 1))
    (((normalizedCubicalChainComplex R).obj Y).moduleCat_d_iCycles_apply n (n - 1) z)).trans
      (map_zero _))

/-- A cycle whose class vanishes is a boundary. -/
theorem exists_differential_eq_of_homologyπ_eq_zero {n : ℕ}
    (z : ((normalizedCubicalChainComplex R).obj Y).cycles n)
    (hz : ((normalizedCubicalChainComplex R).obj Y).homologyπ n z = 0) :
    ∃ b : NormalizedCubicalChain Y R (n + 1), cubicalChainDifferential Y R
      (cubicalChainLof Y R (n + 1) b) = cubicalChainLof Y R n
        (((normalizedCubicalChainComplex R).obj Y).iCycles n z) := by
  obtain ⟨b, hb⟩ := (((normalizedCubicalChainComplex R).obj Y).moduleCat_homologyπ_eq_zero_iff
    (m := n + 1) (by simp) z).1 hz
  refine ⟨b, ?_⟩
  rw [← hb, moduleCat_iCycles_toCycles_apply, ← lof_d (n := n + 1)]
  rfl

variable {A : Set Y}

/-- A chain vanishes in the relative chains exactly when it is supported in the subspace. -/
theorem cokernel_π_eq_zero_iff {n : ℕ} (c : NormalizedCubicalChain Y R n) :
    (cokernel.π ((normalizedCubicalChainComplex R).map (TopPair.ofSubset A).map)).f n c = 0 ↔
      cubicalChainLof Y R n c ∈ chainsIn R A n := by
  refine (TopPair.cokernel_π_f_eq_zero_iff R (TopPair.ofSubset A) c).trans ?_
  rw [mem_chainsIn_natCast_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg _ ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, (lof_injective n ha).symm⟩⟩

/-- The projection onto the relative chains is surjective in every degree. -/
theorem cokernel_π_surjective (n : ℕ) : Function.Surjective
    ((cokernel.π ((normalizedCubicalChainComplex R).map (TopPair.ofSubset A).map)).f n) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- **A chain whose boundary is supported in the subspace represents a relative class.** -/
theorem exists_isCubicalRepresentative_of_differential_mem {n : ℕ}
    (c : NormalizedCubicalChain Y R n)
    (hc : cubicalChainDifferential Y R (cubicalChainLof Y R n c) ∈ chainsIn R A ((n - 1 : ℕ) : ℤ)) :
    ∃ μ : ((TopPair.ofSubset A).cubicalChainComplex R).homology n,
      (TopPair.ofSubset A).IsCubicalRepresentative R c μ := by
  have h : ((TopPair.ofSubset A).cubicalChainComplex R).d n (n - 1)
      ((cokernel.π ((normalizedCubicalChainComplex R).map (TopPair.ofSubset A).map)).f n c) =
        0 := by
    refine (HomologicalComplex.Hom.comm_apply _ n (n - 1) c).trans
      ((cokernel_π_eq_zero_iff (Y := Y) (A := A) _).2 ?_)
    exact (lof_d (Y := Y) (R := R) c).symm ▸ hc
  exact ⟨_, (TopPair.isCubicalRepresentative_iff _ _).2 ⟨_,
    (((TopPair.ofSubset A).cubicalChainComplex R).iCycles_moduleCatCyclesMk (n := n) _ (n - 1)
      (ChainComplex.next_nat n) h).symm, rfl⟩⟩

/-- **Two chains that represent the same relative class** differ by a boundary and a chain
supported in the subspace. -/
theorem exists_eq_differential_add_of_isCubicalRepresentative {n : ℕ}
    {c c' : NormalizedCubicalChain Y R n}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex R).homology n}
    (hc : (TopPair.ofSubset A).IsCubicalRepresentative R c μ)
    (hc' : (TopPair.ofSubset A).IsCubicalRepresentative R c' μ) :
    ∃ b : NormalizedCubicalChain Y R (n + 1), ∃ g ∈ chainsIn R A n,
      cubicalChainLof Y R n c - cubicalChainLof Y R n c' =
        cubicalChainDifferential Y R (cubicalChainLof Y R (n + 1) b) + g := by
  obtain ⟨r, hr, hμ⟩ := (TopPair.isCubicalRepresentative_iff _ _).1 hc
  obtain ⟨r', hr', hμ'⟩ := (TopPair.isCubicalRepresentative_iff _ _).1 hc'
  have h0 : ((TopPair.ofSubset A).cubicalChainComplex R).homologyπ n (r - r') = 0 := by
    rw [map_sub]
    exact sub_eq_zero.2 (hμ.trans hμ'.symm)
  obtain ⟨b', hb'⟩ := (((TopPair.ofSubset A).cubicalChainComplex R).moduleCat_homologyπ_eq_zero_iff
    (m := n + 1) (by simp) _).1 h0
  obtain ⟨b, rfl⟩ := cokernel_π_surjective (R := R) (A := A) (n + 1) b'
  let K := (normalizedCubicalChainComplex R).obj (TopPair.ofSubset A).fst
  let π := cokernel.π ((normalizedCubicalChainComplex R).map (TopPair.ofSubset A).map)
  let b₀ : K.X (n + 1) := b
  let c₀ : K.X n := c
  let c₀' : K.X n := c'
  have h2 := congrArg (((TopPair.ofSubset A).cubicalChainComplex R).iCycles n) hb'
  rw [moduleCat_iCycles_toCycles_apply, map_sub] at h2
  have h1 : π.f n (c₀ - c₀' - K.d (n + 1) n b₀) = 0 := by
    refine (map_sub (π.f n).hom _ _).trans (sub_eq_zero.2 ?_)
    refine (map_sub (π.f n).hom _ _).trans ((congrArg₂ _ hr hr').trans (h2.symm.trans ?_))
    exact HomologicalComplex.Hom.comm_apply π (n + 1) n b₀
  refine ⟨b, _, (cokernel_π_eq_zero_iff _).1 h1, ?_⟩
  have h3 : cubicalChainLof Y R n (K.d (n + 1) n b₀) =
      cubicalChainDifferential Y R (cubicalChainLof Y R (n + 1) b) := lof_d (n := n + 1) b₀
  refine Eq.trans ?_ (congrArg₂ _ h3 rfl)
  have h4 (x y z : NormalizedCubicalChain Y R n) : cubicalChainLof Y R n x -
      cubicalChainLof Y R n y = cubicalChainLof Y R n z + cubicalChainLof Y R n (x - y - z) := by
    simp only [map_sub]
    abel
  exact h4 c c' (K.d (n + 1) n b₀)

/-- A chain that is a boundary up to a chain supported in the subspace represents only the zero
class. -/
theorem eq_zero_of_isCubicalRepresentative {n : ℕ} {c : NormalizedCubicalChain Y R n}
    {μ : ((TopPair.ofSubset A).cubicalChainComplex R).homology n}
    (hc : (TopPair.ofSubset A).IsCubicalRepresentative R c μ)
    (b : NormalizedCubicalChain Y R (n + 1)) {g : normalizedCubicalChainAlgebra Y R}
    (hg : g ∈ chainsIn R A n)
    (h : cubicalChainLof Y R n c =
      cubicalChainDifferential Y R (cubicalChainLof Y R (n + 1) b) + g) : μ = 0 := by
  obtain ⟨r, hr, rfl⟩ := (TopPair.isCubicalRepresentative_iff _ _).1 hc
  let K := (normalizedCubicalChainComplex R).obj (TopPair.ofSubset A).fst
  let π := cokernel.π ((normalizedCubicalChainComplex R).map (TopPair.ofSubset A).map)
  let b₀ : K.X (n + 1) := b
  let c₀ : K.X n := c
  have h3 : cubicalChainLof Y R n (K.d (n + 1) n b₀) =
      cubicalChainDifferential Y R (cubicalChainLof Y R (n + 1) b) := lof_d (n := n + 1) b₀
  have h4 (x y : NormalizedCubicalChain Y R n) (hx : cubicalChainLof Y R n x =
      cubicalChainLof Y R n y + g) : cubicalChainLof Y R n (x - y) = g := by
    rw [map_sub, hx, add_sub_cancel_left]
  have h5 : π.f n (c₀ - K.d (n + 1) n b₀) = 0 :=
    (cokernel_π_eq_zero_iff _).2 (h4 c (K.d (n + 1) n b₀) (h.trans (congrArg₂ _ h3.symm rfl)) ▸ hg)
  refine (((TopPair.ofSubset A).cubicalChainComplex R).moduleCat_homologyπ_eq_zero_iff
    (m := n + 1) (by simp) _).2 ⟨π.f (n + 1) b₀, ?_⟩
  refine ((TopPair.ofSubset A).cubicalChainComplex R).moduleCat_iCycles_injective n ?_
  rw [moduleCat_iCycles_toCycles_apply]
  refine Eq.trans ?_ hr
  exact (HomologicalComplex.Hom.comm_apply π (n + 1) n b₀).trans
    (sub_eq_zero.1 ((map_sub (π.f n).hom _ _).symm.trans h5)).symm

end TopComb.LoopHomology
