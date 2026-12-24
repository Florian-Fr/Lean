module

public import TopComb.Connectivity.Bridge
public import TopComb.EquivariantHopf.SuspensionMaps.Degrees
public import TopComb.EquivariantHopf.CircleTargets.HurewiczTarget
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Comparison
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic

/-!
# Homotopy groups of the fixed sets of a suspension

T. tom Dieck, *Transformation Groups*, p. 129. Let `X` be a `G`-space and `H` a subgroup of `G`.

* `TopComb.GUSuspension.isConnBelow_fixedPoints`, `TopComb.isConnBelow_iteratedSuspension`: if `X^H`
  is `(m - 1)`-connected, then `(σX)^H` is `m`-connected and `(Σⁿ(σX))^H` is `(m + n)`-connected.
  If nothing is assumed on `X^H`, then `(Σⁿ(σX))^H` is `(n - 1)`-connected.
* `TopComb.nonempty_homologyIso_iteratedSuspension`: the suspension isomorphism
  `H_{k+n+1}((Σⁿ(σX))^H; ℤ) ≅ H_k(X^H; ℤ)`, `k ≥ 1`.
* `TopComb.nonempty_homotopyEquiv_iteratedSuspension`: if `X^H` is `(k - 1)`-connected and
  `π_k(X^H) ≅ ℤ`, `k ≥ 1`, then `π_{k+n+1}((Σⁿ(σX))^H) ≅ ℤ` for `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits TauCeti Set Topology unitInterval TopologicalSpace

namespace TopComb

/-- The integral homology group `H_q(X; ℤ)`. -/
abbrev integralHomology (X : Type) [TopologicalSpace X] (q : ℕ) : ModuleCat.{0} ℤ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-! ### The theorem of Hurewicz -/

section Hurewicz

variable {X : Type} [TopologicalSpace X]

/-- An `(m - 1)`-connected space with `π_m ≅ ℤ` has `H_m ≅ ℤ`, `m ≥ 1`. -/
theorem nonempty_homology_of_homotopy {m : ℕ} (hX : IsConnBelow (m + 1) X) (x : X)
    (h : Nonempty (HomotopyGroup (Fin (m + 1)) X x ≃* Multiplicative ℤ)) :
    Nonempty (integralHomology X (m + 1) ≃+ ℤ) := by
  obtain ⟨e⟩ := h
  rcases m with _ | m
  · have := ((isConnBelow_one_iff X).1 hX).2
    have hc (a b : HomotopyGroup (Fin 1) X x) : a * b = b * a :=
      e.injective (by rw [map_mul, map_mul, mul_comm])
    have hb := HurewiczTarget.bijective_hurewicz_one (y := x) fun a b ↦ by
      obtain ⟨a, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective a
      obtain ⟨b, rfl⟩ := HomotopyGroup.pi1MulEquivFundamentalGroup.surjective b
      rw [← map_mul, hc, map_mul]
    let f : Additive (HomotopyGroup (Fin 1) X x) →+ integralHomology X 1 :=
      { toFun a := (HomotopyGroup.hurewiczHom (ModuleCat.of ℤ ℤ) 0 a).hom (1 : ℤ)
        map_zero' := by
          rw [map_zero]
          rfl
        map_add' a b := by
          rw [map_add]
          rfl }
    exact ⟨(AddEquiv.ofBijective f hb).symm.trans (MulEquiv.toAdditiveLeft e)⟩
  · exact ⟨(HomotopyGroup.hurewiczAddEquiv (hX.2 x)).symm.trans (MulEquiv.toAdditiveLeft e)⟩

end Hurewicz

namespace GUSuspension

variable {G : Type} [Group G] (X : Type) [TopologicalSpace X] [MulAction G X] (H : Subgroup G)

/-- The suspension isomorphism `H_{k+2}((σX)^H; ℤ) ≅ H_{k+1}(X^H; ℤ)`. -/
theorem nonempty_homologyIso (k : ℕ) :
    Nonempty (integralHomology (MulAction.fixedPoints H (GUSuspension X)) (k + 2) ≅
      integralHomology (MulAction.fixedPoints H X) (k + 1)) := by
  let R := ModuleCat.of ℤ ℤ
  let T := TopCat.of (MulAction.fixedPoints H (GUSuspension X))
  have hz (m : ℕ) : IsZero ((TopCat.toSSet.obj (TopCat.of (lowerCone X H))).homology R (m + 1) ⊞
      (TopCat.toSSet.obj (TopCat.of (upperCone X H))).homology R (m + 1)) :=
    (biprod_isZero_iff _ _).2
      ⟨isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of (lowerCone X H))
        m.succ_ne_zero, isZero_singularHomologyFunctor_of_contractibleSpace R
          (TopCat.of (upperCone X H)) m.succ_ne_zero⟩
  let δ := TopCat.mayerVietorisδ (X := T) R (isOpen_lowerCone X H) (isOpen_upperCone X H)
    (lowerCone_union_upperCone X H) (k + 2) (k + 1) rfl
  have h1 : Mono δ := (TopCat.mayerVietoris_exact₃ (X := T) R (isOpen_lowerCone X H)
    (isOpen_upperCone X H) (lowerCone_union_upperCone X H) (k + 2) (k + 1) rfl).mono_g
      ((hz (k + 1)).eq_of_src _ _)
  have h2 : Epi δ := (TopCat.mayerVietoris_exact₁ (X := T) R (isOpen_lowerCone X H)
    (isOpen_upperCone X H) (lowerCone_union_upperCone X H) (k + 2) (k + 1) rfl).epi_f
      ((hz k).eq_of_tgt _ _)
  have h3 : IsIso δ := isIso_of_mono_of_epi δ
  exact ⟨(asIso δ).trans ((middleEquiv X H).singularHomologyIso R (k + 1))⟩

/-- If `X^H` is `(m - 1)`-connected, then `(σX)^H` is `m`-connected. For `m = 0` the assumption is
that `X^H` is not empty. -/
theorem isConnBelow_fixedPoints {m : ℕ} (h : IsConnBelow m (MulAction.fixedPoints H X)) :
    IsConnBelow (m + 1) (MulAction.fixedPoints H (GUSuspension X)) := by
  rcases m with _ | _ | m
  · obtain ⟨x⟩ := h.1
    refine (isConnBelow_one_iff _).2 ⟨⟨⟨pole X false, fun _ ↦ rfl⟩⟩, ?_⟩
    rw [pathConnectedSpace_iff_univ, ← lowerCone_union_upperCone X H]
    refine IsPathConnected.union ?_ ?_ ⟨_, (middleInclusion X H x).2⟩
    · exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
    · exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  · have := ((isConnBelow_one_iff _).1 h).2
    have := simplyConnected_fixedPoints X H
    exact isConnBelow_add_two_of_homology fun j h1 h2 ↦ by omega
  · have := ((isConnBelow_one_iff _).1 (h.mono (by omega))).2
    have := simplyConnected_fixedPoints X H
    refine isConnBelow_add_two_of_homology fun j h1 h2 ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    obtain ⟨e⟩ := nonempty_homologyIso X H k
    exact (IsConnBelow.isZero_homology h (by omega) (by omega)).of_iso e

end GUSuspension

variable {G : Type} [Group G] [TopologicalSpace G]

namespace WellPointedGSpace

variable (A : WellPointedGSpace G) (H : Subgroup G)

theorem nonempty_homologyIso_suspension [LocallyCompactSpace G] (k : ℕ) :
    Nonempty (integralHomology (MulAction.fixedPoints H A.suspension.carrier) (k + 2) ≅
      integralHomology (MulAction.fixedPoints H A.carrier) (k + 1)) := by
  obtain ⟨e⟩ := GUSuspension.nonempty_homologyIso A.carrier H k
  exact ⟨((GSuspension.collapseEquiv A.wellPointing H).singularHomologyIso
    (ModuleCat.of ℤ ℤ) (k + 2)).symm.trans e⟩

/-- If `A^H` is `(m - 1)`-connected, then `(ΣA)^H` is `m`-connected. -/
theorem isConnBelow_suspension [LocallyCompactSpace G] {m : ℕ}
    (h : IsConnBelow m (MulAction.fixedPoints H A.carrier)) :
    IsConnBelow (m + 1) (MulAction.fixedPoints H A.suspension.carrier) :=
  (IsConnBelow.homotopyEquiv_iff (GSuspension.collapseEquiv A.wellPointing H) _).1
    (GUSuspension.isConnBelow_fixedPoints A.carrier H h)

end WellPointedGSpace

variable [LocallyCompactSpace G] (X : Type) [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] (H : Subgroup G)

/-- If `X^H` is `(m - 1)`-connected, then `(Σⁿ(σX))^H` is `(m + n)`-connected. For `m = 0` the
assumption is that `X^H` is not empty. -/
theorem isConnBelow_iteratedSuspension {m : ℕ}
    (h : IsConnBelow m (MulAction.fixedPoints H X)) : ∀ n,
    IsConnBelow (m + n + 1) (MulAction.fixedPoints H (iteratedSuspension G X n).carrier)
  | 0 => GUSuspension.isConnBelow_fixedPoints X H h
  | n + 1 => (iteratedSuspension G X n).isConnBelow_suspension H
      (isConnBelow_iteratedSuspension h n)

/-- For every `G`-space `X` the fixed set `(Σⁿ(σX))^H` is `(n - 1)`-connected. -/
theorem isConnBelow_iteratedSuspension_of_any : ∀ n,
    IsConnBelow n (MulAction.fixedPoints H (iteratedSuspension G X n).carrier)
  | 0 => (isConnBelow_zero _).2 ⟨⟨GUSuspension.pole X false, fun _ ↦ rfl⟩⟩
  | n + 1 => (iteratedSuspension G X n).isConnBelow_suspension H
      (isConnBelow_iteratedSuspension_of_any n)

/-- **The suspension isomorphism** `H_{k+n+1}((Σⁿ(σX))^H; ℤ) ≅ H_k(X^H; ℤ)`, `k ≥ 1`. -/
theorem nonempty_homologyIso_iteratedSuspension (k : ℕ) : ∀ n,
    Nonempty (integralHomology (MulAction.fixedPoints H (iteratedSuspension G X n).carrier)
      (k + 1 + n + 1) ≅ integralHomology (MulAction.fixedPoints H X) (k + 1))
  | 0 => GUSuspension.nonempty_homologyIso X H k
  | n + 1 => by
    obtain ⟨e⟩ := nonempty_homologyIso_iteratedSuspension k n
    obtain ⟨e'⟩ := (iteratedSuspension G X n).nonempty_homologyIso_suspension H (k + 1 + n)
    exact ⟨e'.trans e⟩

variable {X H}

/-- If `X^H` is `(k - 1)`-connected and `π_k(X^H) ≅ ℤ`, `k ≥ 1`, then
`π_{k+n+1}((Σⁿ(σX))^H) ≅ ℤ`. -/
theorem nonempty_homotopyEquiv_iteratedSuspension {k : ℕ}
    (h : IsConnBelow (k + 1) (MulAction.fixedPoints H X)) (x : MulAction.fixedPoints H X)
    (hx : Nonempty (HomotopyGroup (Fin (k + 1)) (MulAction.fixedPoints H X) x ≃*
      Multiplicative ℤ)) (n : ℕ)
    (y : MulAction.fixedPoints H (iteratedSuspension G X n).carrier) :
    Nonempty (HomotopyGroup (Fin (k + n + 2))
      (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) y ≃* Multiplicative ℤ) := by
  obtain ⟨e⟩ := nonempty_homology_of_homotopy h x hx
  obtain ⟨e'⟩ := nonempty_homologyIso_iteratedSuspension X H k n
  have h1 := isConnBelow_iteratedSuspension X H h n
  rw [show k + 1 + n + 1 = k + n + 2 by omega] at h1 e'
  exact ⟨((HomotopyGroup.hurewiczAddEquiv (h1.2 y)).trans
    (e'.toLinearEquiv.toAddEquiv.trans e)).toMultiplicativeRight⟩

end TopComb
