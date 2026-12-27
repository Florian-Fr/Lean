module

public import TopComb.ElementaryAbelianIndex.PartialIndex

/-!
# The partial index and the dimension of the fibre

Let `G` be a discrete group and `X` a `G`-space with `H^q(X; k) = 0` for all `q > n`. The rows
above `n` of the Leray–Serre spectral sequence of `X → X_G → BG` are zero, so that no differential
`d_r` with `r ≥ n + 2` arrives in the row zero. Hence `E_{n+2}^{*,0}(X) → H^*(X_G; k)` is
injective, and the partial Fadell–Husseini index `Index^{n + 2}(X)` is the index of `X`.

* `subsingleton_page_of_subsingleton`: the row `q` of all pages is zero if `H^q(X; k) = 0`;
* `partialIndex_eq_ker_of_subsingleton`: the partial index `Index^r(X)`, `r ≥ n + 2`, is the kernel
  of `H^*(BG; k) → H^*(X_G; k)` in all degrees.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), Sections 6 and 7.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet TauCeti HomologicalComplex
  TauCeti.LocalCoefficientSystem

namespace TopComb.JoinBorel

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type} [CommRing k]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

local notation "kk" => ModuleCat.of k k

/-- The cohomology of `BG` with coefficients in the zero representation is zero. -/
theorem subsingleton_cohomology_componentSystem {M : Type} [AddCommGroup M] [Module k M]
    [Subsingleton M] (ρ : Representation k (G ⧸ Subgroup.pathComponentOne G) M) (p : ℕ) :
    Subsingleton ((componentSystem ρ).cohomology p) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_kerClass u
  have h : x = 0 := liftValue_ext ρ fun _ ↦ Subsingleton.elim _ _
  exact (kerClass_congr h _).trans (kerClass_zero _)

/-- **The rows of the spectral sequence**: if `H^q(X; k) = 0`, the row `q` of every page `E_r(X)`,
`r ≥ 2`, is zero. -/
theorem subsingleton_page_of_subsingleton {q : ℕ}
    [Subsingleton (CohomologyGroup k (TopCat.of X) q)] {r : ℕ} (hr : 2 ≤ r) (p : ℕ) :
    Subsingleton (((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).X
      ((p : ℤ), (q : ℤ))) := by
  refine subsingleton_of_forall_eq 0 fun u ↦ ?_
  obtain ⟨x, rfl⟩ := surjective_filteredPageClass k (singularProj (emptySub G X)) r (by omega)
    p q _ rfl u
  have : Subsingleton (pairCohomology (emptySub G X) k q) :=
    (emptyEquiv G X k q).toEquiv.subsingleton
  have : Subsingleton ((pairCohomologySystem (emptySub G X) k q).cohomology p) :=
    subsingleton_cohomology_componentSystem (componentRepresentation (emptySub G X) k q) p
  have h : filteredPageClass k (singularProj (emptySub G X)) 2 one_le_two p q _ rfl
      ⟨x.1, filteredCochains_anti hr x.2⟩ = 0 :=
    (localPageEquiv (emptySub G X) k p q).injective (Subsingleton.elim _ _)
  obtain ⟨y, hy, h'⟩ := (filteredPageClass_eq_zero_iff k _ 2 one_le_two p q _ rfl _).1 h
  exact (filteredPageClass_eq_zero_iff k _ r (by omega) p q _ rfl _).2
    ⟨y, hy, h'.mono (stageSub_mono (by omega))⟩

/-- Let the differential `d_r : E_r^{s - r, r - 1}(X) → E_r^{s,0}(X)` be zero. A class of
`H^s(BG; k)` with image zero in `E_{r + 1}^{s,0}(X)` has image zero in `E_r^{s,0}(X)`. -/
theorem rowZeroMap_eq_zero_of_succ {r : ℕ} (hr : 2 ≤ r) {s : ℕ}
    (hd : ∀ p, p + r = s → ∀ u : ((serreTower (emptySub G X) k).spectralSequence.page r
      (one_le_cast hr)).X ((p : ℤ), ((r - 1 : ℕ) : ℤ)),
        ((serreTower (emptySub G X) k).spectralSequence.page r (one_le_cast hr)).d
          ((p : ℤ), ((r - 1 : ℕ) : ℤ)) ((s : ℤ), ((0 : ℕ) : ℤ)) u = 0)
    {a : CohomologyGroup k (TopCat.of (MilnorJoin.Base G)) s}
    (ha : rowZeroMap k G X (r + 1) (by omega) s a = 0) : rowZeroMap k G X r hr s a = 0 := by
  obtain ⟨a, rfl⟩ := surjective_normalizedClass a
  have ha' := (rowZeroMap_normalizedClass_eq_zero_iff (r + 1) (by omega) a).1 ha
  rcases Nat.lt_or_ge s r with hs | hs
  · refine (rowZeroMap_normalizedClass_eq_zero_iff r hr a).2 ?_
    rwa [show s + 1 - r = s + 1 - (r + 1) by omega]
  · obtain ⟨p, rfl⟩ : ∃ p, s = p + r := ⟨s - r, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    rw [show p + (m + 1) + 1 - (m + 1 + 1) = p by omega] at ha'
    obtain ⟨w, hw, hw'⟩ : ∃ w : (singularPair (emptySub G X)).right _⦋p + m⦌ → k,
      VanishesOn (stageSub (singularProj (emptySub G X)) p) w ∧
        simplexCobd _ (p + m) w = (pullCochain X (m + 1 + 1) a).1 := ha'
    let x : filteredCochains k (singularProj (emptySub G X)) (m + 1) p (p + m) :=
      ⟨w, hw, by rw [hw']; exact (pullCochain X (m + 1 + 1) a).2.1⟩
    have h₁ := page_d_filteredPageClass k (singularProj (emptySub G X)) (m + 1) (by omega) p m
      (p + m) rfl x (p + (m + 1)) 0 rfl rfl
    rw [rowZeroMap_normalizedClass]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h₁.symm.trans (hd p rfl _))
    exact hw'.symm

/-- If the cohomology of `X` vanishes above the degree `n`, the partial indices `Index^r(X)` with
`r ≥ n + 2` are equal. -/
theorem partialIndex_succ_of_subsingleton {n : ℕ}
    (hX : ∀ q, n < q → Subsingleton (CohomologyGroup k (TopCat.of X) q)) {r : ℕ} (hr : n + 2 ≤ r)
    (s : ℕ) : partialIndex G k X (r + 1) s = partialIndex G k X r s := by
  refine le_antisymm (fun a ha ↦ ?_) (partialIndex_mono (Nat.le_succ r) s)
  rw [mem_partialIndex_iff (by omega)] at ha ⊢
  refine rowZeroMap_eq_zero_of_succ (by omega) (fun p _ u ↦ ?_) ha
  have := hX (r - 1) (by omega)
  have := subsingleton_page_of_subsingleton (G := G) (k := k) (X := X) (q := r - 1) (r := r)
    (by omega) p
  rw [Subsingleton.elim u 0]
  exact map_zero _

/-- **The partial index and the dimension of the fibre**: if `H^q(X; k) = 0` for all `q > n`, then
for `r ≥ n + 2` the partial index `Index^r(X)` is the kernel of `H^*(BG; k) → H^*(X_G; k)`, that is,
the Fadell–Husseini index of `X`. -/
theorem partialIndex_eq_ker_of_subsingleton {n : ℕ}
    (hX : ∀ q, n < q → Subsingleton (CohomologyGroup k (TopCat.of X) q)) {r : ℕ} (hr : n + 2 ≤ r)
    (s : ℕ) : partialIndex G k X r s =
      LinearMap.ker (cohomologyMap (K := k) (projHom G X) s) := by
  have h (m : ℕ) : partialIndex G k X (r + m) s = partialIndex G k X r s := by
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (partialIndex_succ_of_subsingleton hX (Nat.le_add_right_of_le hr) s).trans ih
  rw [← h s, partialIndex_eq_ker (by omega) (by omega)]

end TopComb.JoinBorel
