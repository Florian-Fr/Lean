module

public import TopComb.HomPlus.HomSpectralSequence
public import TopComb.HomPlus.Independence
public import TopComb.HomPlus.PathCohomology
public import TopComb.Morse.Independence
public import TopComb.Dimension.Sphere

/-!
# The connectivity of `Hom₊(T, K_n)`

The complex `Hom₊(T, K_n)` is the `n`-fold join of the independence complex of `T`, so that lower
bounds for the connectivity of the independence complex give lower bounds for the connectivity of
`Hom₊(T, K_n)`.

* `Postnikov.subsingleton_H_of_isNConnected`: the cohomology of an `r`-connected space with
  coefficients in any module is zero in the degrees `1, …, r`.
* `isConnBelow_homPlusComplex`: if the independence complex of `T` is `(a - 1)`-connected, then
  `Hom₊(T, K_n)` is `(n a + n - 2)`-connected.
* `JoinComplex.subsingleton_homology_cyclePlus`: for the cycles with `3 k + 2` or `3 k + 4` vertices
  the cohomology of `Hom₊(C_m, K_n)` is zero in the degrees `1, …, n (k + 1) - 2`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Corollaries 20.6 and 20.8,
  pp. 352–353.
-/

@[expose] public section

noncomputable section

open Finset CategoryTheory TopologicalSpace

namespace TopComb

/-- **The cohomology of an `r`-connected space** with coefficients in any module is zero in the
degrees `1, …, r`. -/
theorem Postnikov.subsingleton_H_of_isNConnected {X : Type} [TopologicalSpace X] {r j : ℕ}
    (h : IsNConnected r X) {R : Type} [CommRing R] (M : ModuleCat.{0} R) (hj : j ≤ r) (h0 : j ≠ 0) :
    Subsingleton (Postnikov.H X M j) := by
  have hX := isConnBelow_succ_iff_isNConnected'.2 h
  have : PathConnectedSpace X := ((isConnBelow_one_iff X).1 (hX.mono (by omega))).2
  obtain ⟨b⟩ := hX.1
  let f : C(PUnit.{1}, X) := .const _ b
  have hf : f.IsNConnected r :=
    { exists_joined := fun y => ⟨⟨⟩, PathConnectedSpace.joined _ _⟩
      injective := fun k hk x a b _ => by
        have : Subsingleton (HomotopyGroup.Pi k PUnit.{1} x) := inferInstance
        exact Subsingleton.elim a b
      surjective := fun k hk x b =>
        ⟨default, (hX.2 (f x) k (Nat.lt_succ_of_le hk)).elim _ _⟩ }
  have h := (ModuleCat.mono_iff_injective _).1 (hf.mono_singularCohomologyMap R R M hj)
  have := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_contractibleSpace
    (ModuleCat.of R R) R M (TopCat.of PUnit.{1}) h0)
  exact h.subsingleton

/-- **The connectivity of `Hom₊(T, K_{n + 1})`** for a finite graph `T` with an
`(a - 1)`-connected independence complex. -/
theorem isConnBelow_homPlusComplex {V : Type} [Finite V] [DecidableEq V] (T : SimpleGraph V)
    {n a : ℕ} (h : IsConnBelow a (IndCx.indCx T).Realization) :
    IsConnBelow ((n + 1) * a + n)
      (homPlusComplex T.Adj (⊤ : SimpleGraph (Fin (n + 1))).Adj).Realization := by
  have h₁ := isConnBelow_iJoin_const (n := n) _ h
  exact (IsConnBelow.homeomorph_iff (realizationHomeomorphOfEquiv
    (M := homPlusComplex T.Adj (⊤ : SimpleGraph (Fin (n + 1))).Adj)
    (N := iJoin fun _ : Fin (n + 1) => IndCx.indCx T) (swapSigma V (Fin (n + 1)))
    (map_homPlus_ne T.Adj)) _).2 h₁

/-- The independence complexes of the cycles with `3 k + 2` or `3 k + 4` vertices are
`(k - 1)`-connected. -/
theorem isConnBelow_indCx_cycleGraph {m k : ℕ} (hm : m = 3 * k + 2 ∨ m = 3 * k + 4) :
    IsConnBelow k (IndCx.indCx (SimpleGraph.cycleGraph m)).Realization := by
  obtain ⟨e⟩ := IndCx.nonempty_homotopyEquiv_sphere_cycleGraph hm
  exact (IsConnBelow.homotopyEquiv_iff e k).2 (isConnBelow_sphere_of_finrank (by simp))

namespace JoinComplex

/-- For a cycle with `3 k + 2` or `3 k + 4` vertices the cohomology of `Hom₊(C_m, K_n)` with
coefficients in any module is zero in the degrees `1, …, n (k + 1) - 2`. -/
theorem subsingleton_homology_cyclePlus {m k n j : ℕ}
    (hm : m = 3 * k + 2 ∨ m = 3 * k + 4) (hj : j + 2 ≤ n * (k + 1)) (h0 : j ≠ 0) {R : Type}
    [CommRing R] (M : ModuleCat.{0} R) :
    Subsingleton ((cochainComplex R (cyclePlus m (Fin n)) M).homology j) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by
    rcases n with _ | n
    · omega
    · rfl⟩
  have h₁ := isConnBelow_homPlusComplex (n := n) _ (isConnBelow_indCx_cycleGraph hm)
  have h₂ : IsNConnected j
      (homPlusComplex (SimpleGraph.cycleGraph m).Adj
        (⊤ : SimpleGraph (Fin (n + 1))).Adj).Realization :=
    isConnBelow_succ_iff_isNConnected'.1 (h₁.mono (by
      rw [mul_add, mul_one] at hj
      omega))
  have := Postnikov.subsingleton_H_of_isNConnected h₂ M le_rfl h0
  exact (homPlusCohomologyIso (SimpleGraph.cycleGraph m).Adj (⊤ : SimpleGraph (Fin (n + 1))).Adj M
    j).symm.toLinearEquiv.injective.subsingleton

end JoinComplex

end TopComb
