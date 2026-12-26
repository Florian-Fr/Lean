module

public import TopComb.StableTorsion.CellKernel
public import TopComb.FramedManifolds.StableStems
public import TopComb.Homotopy.Freudenthal.Basic

@[expose] public section

/-!
# The homotopy groups of spheres in the stable range are torsion groups

For `N < m + 1 ≤ 2 N - 2` the group `πₘ₊₁(Sᴺ)` is a torsion group
(`TopComb.StableTorsion.isOfFinOrder_homotopyGroup_sph`,
`TopComb.StableTorsion.isAddTorsion_homotopyGroup_sph`). For odd `N` this is a theorem of
J.-P. Serre, which holds in all degrees above `N`. For even `N` the suspension to the odd sphere
`Sᴺ⁺¹` is injective in this range by the Freudenthal suspension theorem. The bound is sharp:
`π₂ₙ₋₁(Sⁿ)` has an element of infinite order for even `n`.
-/

noncomputable section

open TauCeti TopComb.FramedManifolds
open scoped Topology.Homotopy

namespace TopComb.StableTorsion

/-- **Elements of finite order in the homotopy groups of spheres**: for `N < m + 1 ≤ 2 N - 2` every
element of `πₘ₊₁(Sᴺ)` has finite order. -/
theorem isOfFinOrder_homotopyGroup_sph {N m : ℕ} (hm : N < m + 1) (hm' : m + 1 ≤ 2 * N - 2)
    (s : Sph N) (b : HomotopyGroup (Fin (m + 1)) (Sph N) s) : IsOfFinOrder b := by
  -- the case of odd `N`
  have hodd {n j : ℕ} (hn : Even n) (hj : n + 3 < j + 1) (s : Sph (n + 3))
      (b : HomotopyGroup (Fin (j + 1)) (Sph (n + 3)) s) : IsOfFinOrder b :=
    isOfFinAddOrder_ofMul_iff.1
      (FramedManifolds.isAddTorsion_homotopyGroup_sph hn s hj (Additive.ofMul b))
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  obtain hn | hn := Nat.even_or_odd n
  · exact hodd hn hm s b
  · -- the suspension to `Sⁿ⁺⁴`
    have := (connectedBelow_sphere (n + 3)).pathConnectedSpace (by omega)
    let e := homotopyGroupMulEquivOfPath (N := Fin (m + 1))
      (PathConnectedSpace.somePath s (TauCeti.sphereNorthPole (n + 3)))
    let f := (TauCeti.sphereSuspensionHom (n + 3) m).comp e.toMonoidHom
    have hf : Function.Injective f :=
      (Freudenthal.sphereSuspensionHom_injective (by omega) hm').comp e.injective
    exact hf.isOfFinOrder_iff.1 (hodd (n := n + 1) (j := m + 1) hn.add_one (by omega) _ (f b))

/-- **The homotopy groups of spheres in the stable range** `N < m + 1 ≤ 2 N - 2` are torsion
groups. -/
theorem isAddTorsion_homotopyGroup_sph {N m : ℕ} (hm : N < m + 1) (hm' : m + 1 ≤ 2 * N - 2)
    (s : Sph N) : IsAddTorsion (Additive (HomotopyGroup (Fin (m + 1)) (Sph N) s)) := by
  intro b
  exact (isOfFinAddOrder_ofMul_iff (x := b.toMul)).2 (isOfFinOrder_homotopyGroup_sph hm hm' s _)

/-- **The kernel of an attachment of `(N + 1)`-cells in the stable range.** Let `X` be a Hausdorff
space connected below the degree `N`, and let `N < m + 1 ≤ 2 N - 2`. For every family `φ` of maps
`Sᴺ → X` the kernel of `πₘ₊₁(X) → πₘ₊₁(X ∪_φ ⋃ᵢ Dᴺ⁺¹)` is a torsion group. -/
theorem hasTorsionKernel_cellAttachmentIncl_of_lt {X : TopCat.{0}} [T2Space X] {N m : ℕ} {ι : Type}
    (φ : ι → (TopCat.diskBoundary (N + 1) ⟶ X)) (h₀ : ConnectedBelow N X) (hm : N < m + 1)
    (hm' : m + 1 ≤ 2 * N - 2) : HasTorsionKernel (cellAttachmentIncl φ).hom m :=
  hasTorsionKernel_cellAttachmentIncl φ (by omega) h₀ hm'
    (isOfFinOrder_homotopyGroup_sph hm hm')

end TopComb.StableTorsion
