module

public import TopComb.Connectivity.Skeleton

/-!
# Homotopy groups and connected maps

An `n`-connected map `f : X → Y` induces isomorphisms on the homotopy groups `π_k` for `k < n` and
surjections for `k = n`, at all base points.

* `TopComb.ConnectedMaps.bijective_map_of_isNConnected`: the bijections for `k < n`. For `k = 0`
  this is a bijection of the sets of path components.
* `TopComb.ConnectedMaps.homotopyGroupMulEquiv`: the isomorphisms of groups for `1 ≤ k < n`.
* `TopComb.ConnectedMaps.isConnBelow_succ_of_isNConnected`: if `f` is `n`-connected and `X` is
  `n`-connected, then `Y` is `n`-connected.

That `X` is `(n - 1)`-connected if and only if `Y` is `(n - 1)`-connected is
`TopComb.isConnBelow_iff_of_isNConnected`.

## References

* A. Hatcher, *Algebraic topology*, Cambridge University Press, 2002, Section 4.1.
-/

@[expose] public section

noncomputable section

open TauCeti TopologicalSpace

namespace TopComb.ConnectedMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {n : ℕ}

/-- An `n`-connected map induces bijections on `π_k` for `k < n`. -/
theorem bijective_map_of_isNConnected (hf : f.IsNConnected n) {k : ℕ} (hk : k < n) (x : X) :
    Function.Bijective (HomotopyGroup.map (N := Fin k) f (rfl : f x = f x)) :=
  ⟨hf.injective k hk x, hf.surjective k hk.le x⟩

/-- An `n`-connected map induces isomorphisms of groups on `π_{k + 1}` for `k + 1 < n`. -/
def homotopyGroupMulEquiv (hf : f.IsNConnected n) {k : ℕ} (hk : k + 1 < n) (x : X) :
    HomotopyGroup (Fin (k + 1)) X x ≃* HomotopyGroup (Fin (k + 1)) Y (f x) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom f rfl) (bijective_map_of_isNConnected hf hk x)

/-- If `f : X → Y` is an `m`-connected map and `X` is `m`-connected, then `Y` is `m`-connected. -/
theorem isConnBelow_succ_of_isNConnected {m : ℕ} (hf : f.IsNConnected m)
    (hX : IsConnBelow (m + 1) X) : IsConnBelow (m + 1) Y := by
  obtain ⟨⟨x⟩, hX⟩ := hX
  refine ⟨⟨f x⟩, fun y k hk => ?_⟩
  obtain ⟨x', ⟨γ⟩⟩ := hf.exists_joined y
  have := hX x' k hk
  have hs : Subsingleton (HomotopyGroup (Fin k) Y (f x')) :=
    (hf.surjective k (by omega) x').subsingleton
  exact (homotopyGroupEquivOfPath γ).symm.subsingleton

end TopComb.ConnectedMaps
