module

public import TopComb.EquivariantHomotopy.HomotopyRepPicard.Injectivity
public import TopComb.EquivariantHomotopy.PicardRealization.OrdinarySpheres

/-!
# The degree homomorphism of the homotopy representation group is bijective

Let `G` be a finite group. Each function on the conjugacy classes of subgroups with values prime to
`o(G)` is the degree function of a `G`-map between two homotopy representations with the same
dimension function (`TopComb.HomotopyRep.exists_hasDegrees_of_isCoprime`). Hence the degree
homomorphism `D : v^∞(G) → Pic(G)` is surjective, and with the injectivity it is an isomorphism
(T. tom Dieck, *Transformation Groups*, Theorem II(10.27), p. 175).

The homotopy representations are double suspensions of the complex of
`TopComb.PointedGSpace.exists_degree_cone` and of a representation sphere.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Function Topology Set TopComb.PointedGSpace TopComb.GTopPair
  TopComb.GHomologyTheory TopComb.HomotopyRep TopComb.HomotopySphere

namespace TopComb

attribute [local instance] continuousSMul_cone

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G]

namespace PointedGSpace

/-- The double suspension of a complex with spherical homology of the fixed point sets is a homotopy
representation. -/
theorem ordinary_susp_susp [LocallyCompactSpace G] {X : PointedGSpace.{0} G} [ContinuousSMul G X]
    {N : Subgroup G → ℕ} (hC : HasCellDim X N) (hN : StrictAnti N)
    (hX : ∀ H, IsFixedSphere H X (N H)) :
    Ordinary (coneSusp.obj (coneSusp.obj X)) fun H ↦ N H + 1 + 1 + 1 := by
  refine ordinary_of_isFixedSphere (N := N + 1 + 1) hC.susp.susp
    (fun H K h ↦ Nat.succ_lt_succ (Nat.succ_lt_succ (hN h)))
    (fun H ↦ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) (fun H ↦ ?_) fun H ↦
      ((hX H).susp (isGCofibration_ends hC.nonempty)).susp (isGCofibration_ends hC.susp.nonempty)
  have := pathConnected_susp X H
  exact simplyConnected_susp (isWellPointed_of_isGComplex _ hC.susp.nonempty) H

/-- The degrees on the homology of the fixed point sets are the degrees of the map, up to signs. -/
theorem hasDegrees_of_hasFixedDegree {X Y : PointedGSpace.{0} G} [ContinuousSMul G X]
    [ContinuousSMul G Y] {N : Subgroup G → ℕ} {u : OrbitType G → ℤ} (h2 : ∀ H, 2 ≤ N H)
    (hX : Ordinary X fun H ↦ N H + 1) (hY : Ordinary Y fun H ↦ N H + 1) (f : X ⟶ Y)
    (hf : ∀ H, HasFixedDegree H f (N H) (u (OrbitType.mk H))) :
    HasDegrees (fun H ↦ N H + 1) (X := X) (Y := Y) (map f).gMap u := by
  obtain ⟨oX⟩ := exists_repOrientation' hX.toGeometric
  obtain ⟨oY⟩ := exists_repOrientation' hY.toGeometric
  refine .of_orientation oX oY fun H ↦ ?_
  obtain ⟨n, hn⟩ : ∃ n, N H = n + 2 := ⟨N H - 2, by have := h2 H; omega⟩
  have hd : N H + 1 = (n + 2) + 1 := congrArg (· + 1) hn
  have hf' := hf H
  rw [hn] at hf'
  obtain ⟨x, y, hx, hy, h⟩ := hf'.exists_eq
  rw [degreeFunction_eq oX oY _ hd]
  refine associated_coneDegree_of_homology (hd ▸ hX.spheres H (isClosed_discrete _))
    (hd ▸ hY.spheres H (isClosed_discrete _)) _ _ _ (hx.map (fixedEquiv H X (n + 1)).symm)
    (hy.map (fixedEquiv H Y (n + 1)).symm) ((fixedEquiv H Y (n + 1)).injective ?_)
  refine (fixedEquiv_map H f (n + 1) _).trans ?_
  refine (congrArg _ ((fixedEquiv H X (n + 1)).apply_symm_apply x)).trans (h.trans ?_)
  refine Eq.trans ?_ (map_zsmul (fixedEquiv H Y (n + 1)) _ _).symm
  exact congrArg (u (OrbitType.mk H) • ·) ((fixedEquiv H Y (n + 1)).apply_symm_apply y).symm

end PointedGSpace

namespace HomotopyRep

/-- **Realization of degree functions.** Each function on the conjugacy classes of subgroups with
values prime to `o(G)` is, up to signs, the degree function of a `G`-map between two homotopy
representations with the same dimension function. -/
theorem exists_hasDegrees_of_isCoprime {u : OrbitType G → ℤ}
    (hu : ∀ o, IsCoprime (u o) (weylLcm G : ℤ)) :
    ∃ (X Y : GSpaceCat G) (d : Subgroup G → ℕ) (f : GMap G X Y),
      Ordinary X d ∧ Ordinary Y d ∧ HasDegrees d f u := by
  obtain ⟨C, _, f, hC, hf⟩ := exists_degree_cone hu
  have hA := (hasCellDim_orbitSphere G).susp
  have hN : StrictAnti (allOrbitsDim G + 1) := fun H K h ↦
    Nat.succ_lt_succ (allOrbitsDim_strictAnti h)
  have hX := ordinary_susp_susp hC hN fun H ↦ (hf H).source
  have hY := ordinary_susp_susp hA hN fun H ↦ (hf H).target
  refine ⟨⟨coneSusp.obj (coneSusp.obj C)⟩,
    ⟨coneSusp.obj (coneSusp.obj (coneSusp.obj (orbitSphere G)))⟩,
    _, (map (coneSusp.map (coneSusp.map f))).gMap, hX, hY, ?_⟩
  refine hasDegrees_of_hasFixedDegree (N := allOrbitsDim G + 1 + 1 + 1)
    (fun H ↦ Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) hX hY _ fun H ↦ ?_
  exact ((hf H).susp (isGCofibration_ends hC.nonempty) (isGCofibration_ends hA.nonempty)).susp
    (isGCofibration_ends hC.susp.nonempty) (isGCofibration_ends hA.susp.nonempty)

variable (G)

/-- The degree homomorphism `D : v^∞(G) → Pic(G)` is surjective. -/
theorem degreeInvariant_surjective : Surjective (degreeInvariant G) := by
  intro p
  obtain ⟨u, hu, hp⟩ := picardClass_surjective p.toMul
  obtain ⟨X, Y, d, f, hX, hY, hf⟩ := exists_hasDegrees_of_isCoprime hu
  exact ⟨⟨_, repClass_sub_mem_ker hX hY⟩, (degreeInvariant_eq hX hY _ hf hu).trans hp⟩

/-- The degree homomorphism `D : v^∞(G) → Pic(G)` is an isomorphism. -/
theorem degreeInvariant_bijective : Bijective (degreeInvariant G) :=
  ⟨degreeInvariant_injective G, degreeInvariant_surjective G⟩

end HomotopyRep

end TopComb
