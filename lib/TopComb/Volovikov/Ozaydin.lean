module

public import TopComb.Volovikov.Assembly
public import TopComb.Prime.Regular
public import TopComb.Prime.DomainJoin
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy
public import PaperLib.AlgebraicTopology.Sphere.MooreBouquet

@[expose] public section

/-!
# Özaydin's theorem for prime powers, from Volovikov's theorem

* `not_exists_srMap_of_isPrimePow`: (OZ_{r,D}) for every `r` and `D` (`OzaydinStatement`,
  `Basic/Defs.lean`): for `r` a prime power there is no `𝔖_r`-map
  `J_{(r-1)(D+1)} → S(W_r^{⊕(D+1)})`. The join `|[r]^{*(n+1)}|`, `n = (r-1)(D+1)`, is
  `(n-1)`-connected with an `𝔖_r`-action, and `not_isNConnected_of_map_Wne` restricts to the regular
  `(ℤ/p)^α ≤ 𝔖_r`, where Volovikov's theorem (`Volovikov.not_equivariant_of_isNConnected`) applies.
* Connectivity: `isConnBelow_succ_iff_isNConnected` relates PaperLib's `IsConnBelow` to Mathlib's
  `IsNConnected`; `isNConnected_of_homotopyEquiv`; `isNConnected_of_isShellable` (Kozlov: a
  shellable complex is homotopy equivalent to a bouquet of spheres).

These were proved for arXiv:2612.02152 (`Results/Volovikov.lean`, `Results/NonShellable.lean` of
that formalization).
-/

noncomputable section

open Finset
open scoped ContinuousMap

namespace TopComb

/-- `(n+1)`-connectivity below in PaperLib's `IsConnBelow` sense is `n`-connectedness. -/
theorem isConnBelow_succ_iff_isNConnected {n : ℕ} {X : Type*} [TopologicalSpace X] :
    TopologicalSpace.IsConnBelow (n + 1) X ↔ TopologicalSpace.IsNConnected n X := by
  rw [TopologicalSpace.isConnBelow_iff, TopologicalSpace.isNConnected_iff]
  exact and_congr Iff.rfl ⟨fun h k hk x ↦ h x k (Nat.lt_succ_of_le hk),
    fun h x k hk ↦ h k (Nat.lt_succ_iff.mp hk) x⟩

/-- `n`-connectedness is invariant under homotopy equivalence. -/
theorem isNConnected_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) {n : ℕ} (h : TopologicalSpace.IsNConnected n Y) :
    TopologicalSpace.IsNConnected n X :=
  isConnBelow_succ_iff_isNConnected.1
    ((TopologicalSpace.IsConnBelow.homotopyEquiv_iff e (n + 1)).2
      (isConnBelow_succ_iff_isNConnected.2 h))

/-- **Kozlov** [Thm. 12.3(2)]: the realization of a shellable `(k+1)`-dimensional complex is
homotopy equivalent to a bouquet of `(k+1)`-spheres (PaperLib), hence `k`-connected. -/
theorem isNConnected_of_isShellable {ι : Type} [Nonempty ι] (K : AbstractSimplicialComplex ι)
    {k : ℕ} (h : K.IsShellable (k + 1)) : TopologicalSpace.IsNConnected k K.Realization := by
  obtain ⟨m, F, hF, hK⟩ := AbstractSimplicialComplex.isShellable_iff.1 h
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨v⟩ := ‹Nonempty ι›
      have h2 : ({v} : Finset ι) ∈ K.toPreAbstractSimplicialComplex := K.singleton_mem v
      rw [hK, PreAbstractSimplicialComplex.mem_ofFacets_iff] at h2
      exact h2.2.choose.elim0
    · exact hm
  have hb := TopCat.isNConnected_sphereBouquet
    (PaperLib.PreAbstractSimplicialComplex.spanningFacetCount F) (d := k + 1) (by omega)
  rw [Nat.add_sub_cancel] at hb
  exact isNConnected_of_homotopyEquiv
    (PaperLib.AbstractSimplicialComplex.realizationHomotopyEquivSphereBouquet K hm hF hK) hb

/-- **(OZ_{r,D})** (Özaydin, Volovikov) for every `r` and `D`: for `r` a prime power there is no
`𝔖_r`-map `J_{(r-1)(D+1)} → S(W_r^{⊕(D+1)})`. The join `|[r]^{*(n+1)}|`, `n = (r-1)(D+1)`, is
`(n-1)`-connected (`isConnBelow_joinCx`) and maps equivariantly to `J_n` (`joinToJ`), so this is
`not_isNConnected_of_map_Wne` with `Volovikov.not_equivariant_of_isNConnected r (D + 1)`. -/
theorem not_exists_srMap_of_isPrimePow (r D : ℕ) : OzaydinStatement r D := by
  rintro hr ⟨f, hfc, hfm, hfe⟩
  let n := (r - 1) * (D + 1)
  let _ : MulAction (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).realizationMulAction _
  have : ContinuousConstSMul (Equiv.Perm (Fin r)) (joinCx r n).Realization :=
    (joinCx r n).continuousConstSMul_realization _
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
    (Nat.mul_ne_zero (by have := hr.two_le; omega) (by omega))
  have key : ∀ m, 1 ≤ m → TopologicalSpace.IsNConnected (m - 1) (joinCx r m).Realization := by
    intro m hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Nat.add_sub_cancel, ← isConnBelow_succ_iff_isNConnected]
    exact isConnBelow_joinCx hr.one_lt.le
  have hconn := key n h1
  refine not_isNConnected_of_map_Wne hr (Volovikov.not_equivariant_of_isNConnected r (D + 1))
    (g := fun x ↦ f (joinToJ x)) (hfc.comp_continuous continuous_joinToJ joinToJ_mem_J)
    (fun x ↦ SW_subset_Wne (hfm (joinToJ_mem_J x))) (fun π x ↦ ?_) hconn
  have hx := joinToJ_eq_tupAct π x (π • x)
    (AbstractSimplicialComplex.realizationMulAction_smul_val _ π x)
  have hπ : MulAction.toPerm π = π := Equiv.ext fun _ ↦ rfl
  rw [hπ] at hx
  change f (joinToJ (π • x)) = tupAct π (f (joinToJ x))
  rw [hx, hfe π _ (joinToJ_mem_J x)]

@[deprecated (since := "2026-12-13")] alias ozaydinInput := not_exists_srMap_of_isPrimePow

end TopComb

end
