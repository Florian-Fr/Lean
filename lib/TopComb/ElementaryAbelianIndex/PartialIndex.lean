module

public import TopComb.ElementaryAbelianIndex.Differentials

/-!
# The partial Fadell–Husseini index

Let `G` be a topological group, `X` a `G`-space and `k` a commutative ring. The Fadell–Husseini
index of `X` is the kernel of `H^*(BG; k) → H^*(X_G; k)`. This map is the composition
`H^*(BG; k) → E₂^{*,0}(X) → E₃^{*,0}(X) → ⋯ → H^*(X_G; k)` for the Leray–Serre spectral sequence of
the Borel construction. The **partial index** `Index^r(X)` is `0` for `r ≤ 1` and the kernel of
`H^*(BG; k) → E_r^{*,0}(X)` for `r ≥ 2`. The part of degree `s` is
`TopComb.JoinBorel.partialIndex G k X r s ⊆ H^s(BG; k)`.

* `partialIndex_mono`: `Index^r(X) ⊆ Index^{r + 1}(X)`;
* `partialIndex_eq_ker`, `iSup_partialIndex`: `Index^r(X)` and the index of `X` agree in the degrees
  `s < r`, and the index is the union of the partial indices;
* `cohomologyCup_mem_partialIndex`: the partial indices are ideals;
* `partialIndex_anti`: `Index^r(Y) ⊆ Index^r(X)` for a `G`-map `X → Y`;
* `partialIndex_eq_bot`: `Index^{n + 2}(X) = 0` if `X` is a `G`-space for which the representations
  on `H^q(X; k)`, `1 ≤ q ≤ n`, are filtered induced, and `H^*(BG; k)` contains a class as in
  `TopComb.JoinBorel.bijective_rowZeroMap`.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (G k X) in
/-- **The partial Fadell–Husseini index** `Index^r(X; k)` in degree `s`: the submodule `0` of
`H^s(BG; k)` for `r ≤ 1` and the kernel of `H^s(BG; k) → E_r^{s,0}(X)` for `r ≥ 2`. -/
def partialIndex (r s : ℕ) : Submodule k (CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s) :=
  if hr : 2 ≤ r then LinearMap.ker (rowZeroMap k G X r hr s) else ⊥

theorem partialIndex_eq_ker_rowZeroMap {r : ℕ} (hr : 2 ≤ r) (s : ℕ) :
    partialIndex G k X r s = LinearMap.ker (rowZeroMap k G X r hr s) := dite_eq_left hr

theorem partialIndex_of_lt {r : ℕ} (hr : r < 2) (s : ℕ) : partialIndex G k X r s = ⊥ :=
  dite_eq_right (not_le.2 hr)

theorem mem_partialIndex_iff {r : ℕ} (hr : 2 ≤ r) {s : ℕ}
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s} :
    a ∈ partialIndex G k X r s ↔ rowZeroMap k G X r hr s a = 0 := by
  rw [partialIndex_eq_ker_rowZeroMap hr, LinearMap.mem_ker]

/-- The partial indices increase. -/
theorem partialIndex_mono {r r' : ℕ} (h : r ≤ r') (s : ℕ) :
    partialIndex G k X r s ≤ partialIndex G k X r' s := fun a ha ↦ by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rw [partialIndex_of_lt hr, Submodule.mem_bot] at ha
    rw [ha]
    exact zero_mem _
  · obtain ⟨a, rfl⟩ := surjective_normalizedClass a
    rw [mem_partialIndex_iff (hr.trans h), rowZeroMap_normalizedClass_eq_zero_iff]
    rw [mem_partialIndex_iff hr, rowZeroMap_normalizedClass_eq_zero_iff] at ha
    exact ha.mono (stageSub_mono (by omega))

/-- **The partial index in low degrees**: for `s < r`, `2 ≤ r`, the partial index `Index^r(X)` is
the kernel of `H^s(BG; k) → H^s(X_G; k)` in degree `s`. -/
theorem partialIndex_eq_ker {r s : ℕ} (hr : 2 ≤ r) (hs : s < r) :
    partialIndex G k X r s = LinearMap.ker (cohomologyMap (K := k) (projHom G X) s) :=
  Submodule.ext fun a ↦ (mem_partialIndex_iff hr).trans (rowZeroMap_eq_zero_iff hr hs a)

/-- The partial indices are contained in the index. -/
theorem partialIndex_le_ker (r s : ℕ) :
    partialIndex G k X r s ≤ LinearMap.ker (cohomologyMap (K := k) (projHom G X) s) := by
  rw [← partialIndex_eq_ker (r := max r (s + 2)) (by omega) (by omega)]
  exact partialIndex_mono (le_max_left _ _) s

/-- The index is the union of the partial indices. -/
theorem iSup_partialIndex (s : ℕ) : ⨆ r, partialIndex G k X r s =
    LinearMap.ker (cohomologyMap (K := k) (projHom G X) s) := by
  refine le_antisymm (iSup_le fun r ↦ partialIndex_le_ker r s) ?_
  rw [← partialIndex_eq_ker (r := s + 2) (by omega) (by omega)]
  exact le_iSup (fun r ↦ partialIndex G k X r s) (s + 2)

/-- The partial indices are left ideals of `H^*(BG; k)`. -/
theorem cohomologyCup_mem_partialIndex {r s s' t : ℕ} (h : s + s' = t)
    (a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s)
    {b : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s'}
    (hb : b ∈ partialIndex G k X r s') : cohomologyCup h a b ∈ partialIndex G k X r t := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rw [partialIndex_of_lt hr, Submodule.mem_bot] at hb
    rw [hb, map_zero]
    exact zero_mem _
  · rw [mem_partialIndex_iff hr] at hb ⊢
    rw [rowZeroMap_cup r hr h, hb, map_zero]

/-- The partial indices are right ideals of `H^*(BG; k)`. -/
theorem cohomologyCup_mem_partialIndex' {r s s' t : ℕ} (h : s + s' = t)
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s}
    (ha : a ∈ partialIndex G k X r s) (b : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s') :
    cohomologyCup h a b ∈ partialIndex G k X r t := by
  have h₁ := cohomologyCup_mem_partialIndex (X := X) ((Nat.add_comm s' s).trans h) b ha
  rw [cohomologyCup_comm ((Nat.add_comm s' s).trans h) h b a]
  exact zsmul_mem h₁ _

/-- **Monotonicity**: a `G`-map `X → Y` gives `Index^r(Y) ⊆ Index^r(X)`. -/
theorem partialIndex_anti {Y : Type} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (f : EquivariantMap G X Y) (r s : ℕ) :
    partialIndex G k Y r s ≤ partialIndex G k X r s := fun a ha ↦ by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · rw [partialIndex_of_lt hr] at ha ⊢
    exact ha
  · rw [mem_partialIndex_iff hr] at ha ⊢
    rw [← serreSequenceMap_rowZeroMap f r hr a, ha, map_zero]

/-- If `H⁰(X; k)` is free on the unit class, the partial index `Index²(X)` is zero. -/
theorem partialIndex_two (h₀ : Function.Bijective fun r : k ↦
    r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0)) (s : ℕ) :
    partialIndex G k X 2 s = ⊥ := by
  rw [partialIndex_eq_ker_rowZeroMap le_rfl]
  exact LinearMap.ker_eq_bot.2 (bijective_rowZeroMap_two h₀ s).1

/-- **Vanishing of the partial index `Index^{n + 2}(X)`** for a `G`-space `X` such that `H⁰(X; k)`
is free on the unit class and the representations of `G` on `H^q(X; k)`, `1 ≤ q ≤ n`, are filtered
induced, if `H^*(BG; k)` contains a class that vanishes on all proper orbits and is not a zero
divisor. -/
theorem partialIndex_eq_bot [DiscreteTopology G] {n t : ℕ}
    {ξ : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) t}
    (h₀ : Function.Bijective fun r : k ↦
      r • (cohomologyOne : CohomologyGroup k (TopCat.of X) 0))
    (hX : ∀ q, 1 ≤ q → q ≤ n → IsFilteredInduced (cohomologyRepresentation G k X q))
    (hξ : VanishesOnProperOrbits G ξ)
    (hξ' : ∀ q, Function.Injective (cohomologyCup (rfl : t + q = t + q) ξ)) (s : ℕ) :
    partialIndex G k X (n + 2) s = ⊥ := by
  rw [partialIndex_eq_ker_rowZeroMap (by omega)]
  exact LinearMap.ker_eq_bot.2 (bijective_rowZeroMap h₀ hX hξ hξ' (n + 2) (by omega) le_rfl s).1

end TopComb.JoinBorel
