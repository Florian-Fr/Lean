module

public import TopComb.EquivariantHopf.SuspensionMaps.Collapse

/-!
# The suspension maps `[X, Y]_G → [Σⁿ(σX), Σⁿ(σY)]⁰_G`

T. tom Dieck, *Transformation Groups*, p. 129. Let `X` and `Y` be `G`-spaces.

* `TopComb.simplyConnected_iteratedSuspension`: for `n ≥ 2` the fixed set `(Σⁿ(σY))^H` is simply
  connected.
* `TopComb.bijective_forget_iteratedSuspension`: for `n ≥ 2` the forgetful map
  `[Σⁿ(σX), Σⁿ(σY)]⁰_G → [Σⁿ(σX), Σⁿ(σY)]_G` is bijective.
* `TopComb.iteratedSuspensionIso`: the isomorphism `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺ⁿ⁺¹((Σⁿ(σX))^H; ℤ)`, `k ≥ 1`,
  natural for `G`-maps (`TopComb.iteratedSuspensionIso_natural`).
* `TopComb.mapDegree_iteratedSuspension`: suspension does not change the degrees `d(f^H)`.
-/

@[expose] public section

noncomputable section

open Set Topology unitInterval

namespace TopComb

variable {G : Type} [Group G] [TopologicalSpace G]

namespace WellPointedGSpace

variable [LocallyCompactSpace G] (A : WellPointedGSpace G) {B : WellPointedGSpace G}
  (H : Subgroup G) {k : ℕ}

/-- The suspension isomorphism `Hᵏ(A^H; ℤ) ≅ Hᵏ⁺¹((ΣA)^H; ℤ)` for `k ≥ 1`. -/
def fixedSuspensionIso (hk : 0 < k) : integralCohomology (MulAction.fixedPoints H A.carrier) k ≃ₗ[ℤ]
    integralCohomology (MulAction.fixedPoints H A.suspension.carrier) (k + 1) :=
  (GUSuspension.fixedSuspensionIso A.carrier H hk).trans
    (LinearEquiv.ofBijective _ (bijective_integralPullback
      (GSuspension.collapseEquiv A.wellPointing H) (k + 1))).symm

theorem integralPullback_fixedSuspensionIso (hk : 0 < k)
    (v : integralCohomology (MulAction.fixedPoints H A.carrier) k) :
    integralPullback ((GSuspension.collapse A.smul_base).fixed H) (k + 1)
      (A.fixedSuspensionIso H hk v) = GUSuspension.fixedSuspensionIso A.carrier H hk v :=
  (LinearEquiv.ofBijective _ (bijective_integralPullback
    (GSuspension.collapseEquiv A.wellPointing H) (k + 1))).apply_symm_apply _

variable {A}

/-- The suspension isomorphism is natural for pointed `G`-maps. -/
theorem fixedSuspensionIso_natural (hk : 0 < k) (f : A.Hom B)
    (v : integralCohomology (MulAction.fixedPoints H B.carrier) k) :
    integralPullback (f.suspension.toGMap.fixed H) (k + 1) (B.fixedSuspensionIso H hk v) =
      A.fixedSuspensionIso H hk (integralPullback (f.toGMap.fixed H) k v) := by
  refine (bijective_integralPullback (GSuspension.collapseEquiv A.wellPointing H) (k + 1)).1 ?_
  refine Eq.trans ?_ (A.integralPullback_fixedSuspensionIso H hk _).symm
  have h1 := GUSuspension.fixedSuspensionIso_natural (H := H) (K := H) hk
    ((GUSuspension.map f.toGMap).fixed H) (f.toGMap.fixed H)
    (fun z ↦ GUSuspension.height_map f.toGMap z.1) (fun _ _ ↦ rfl) v
  rw [← h1, ← B.integralPullback_fixedSuspensionIso H hk v]
  refine ((integralPullback_comp _ _ _ _).symm.trans ?_).trans (integralPullback_comp _ _ _ _)
  refine congrArg (fun F ↦ integralPullback F (k + 1) _) (ContinuousMap.ext fun z ↦ Subtype.ext ?_)
  obtain ⟨z, hz⟩ := z
  rcases GUSuspension.mk_or_pole z with ⟨t, x, rfl⟩ | ⟨b, rfl⟩ <;> rfl

end WellPointedGSpace

variable [LocallyCompactSpace G] (X : Type) {Y : Type} [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] (H : Subgroup G)

/-! ### Connectivity -/

theorem pathConnected_iteratedSuspension {n : ℕ} (hn : 1 ≤ n) :
    PathConnectedSpace (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact GSuspension.pathConnected_fixedPoints (iteratedSuspension G X n).smul_base H

/-- For `n ≥ 2` the fixed sets of `Σⁿ(σX)` are simply connected. The fixed sets of `X` may be
empty. -/
theorem simplyConnected_iteratedSuspension {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := pathConnected_iteratedSuspension (G := G) X H (n := n + 1) (by omega)
  exact GSuspension.simplyConnected_fixedPoints (iteratedSuspension G X (n + 1)).wellPointing H

theorem simplyConnected_fixedPoints_iteratedSuspension {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (MulAction.fixedPoints G (iteratedSuspension G X n).carrier) := by
  have h := simplyConnected_iteratedSuspension X (⊤ : Subgroup G) hn
  have he : MulAction.fixedPoints (⊤ : Subgroup G) (iteratedSuspension G X n).carrier =
      MulAction.fixedPoints G (iteratedSuspension G X n).carrier := by
    ext y
    exact ⟨fun h g ↦ h ⟨g, trivial⟩, fun h g ↦ h g⟩
  rwa [he] at h

variable {X} in
/-- **The forgetful map** `[Σⁿ(σX), Σⁿ(σY)]⁰_G → [Σⁿ(σX), Σⁿ(σY)]_G` is bijective for `n ≥ 2`. -/
theorem bijective_forget_iteratedSuspension {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (PointedGHomotopySet.forget :
      (iteratedSuspension G X n).HomotopySet (iteratedSuspension G Y n) →
        GHomotopySet G (iteratedSuspension G X n).carrier (iteratedSuspension G Y n).carrier) :=
  have := simplyConnected_fixedPoints_iteratedSuspension (G := G) Y hn
  PointedGHomotopySet.bijective_forget (iteratedSuspension G X n).wellPointing.isGCofibration
    fun g ↦ (iteratedSuspension G Y n).smul_base g

/-! ### Degrees -/

/-- **The suspension isomorphism** `Hᵏ(X^H; ℤ) ≅ Hᵏ⁺ⁿ⁺¹((Σⁿ(σX))^H; ℤ)` for `k ≥ 1`. -/
def iteratedSuspensionIso {k : ℕ} (hk : 0 < k) : ∀ n,
    integralCohomology (MulAction.fixedPoints H X) k ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H (iteratedSuspension G X n).carrier) (k + n + 1)
  | 0 => GUSuspension.fixedSuspensionIso X H hk
  | n + 1 => (iteratedSuspensionIso hk n).trans
      ((iteratedSuspension G X n).fixedSuspensionIso H (k + n).succ_pos)

variable {X} in
/-- The suspension isomorphism is natural for `G`-maps `f : X → Y`. -/
theorem iteratedSuspensionIso_natural {k : ℕ} (hk : 0 < k) (f : GMap G X Y) : ∀ (n : ℕ)
    (v : integralCohomology (MulAction.fixedPoints H Y) k),
    integralPullback ((iteratedSuspensionMap f n).toGMap.fixed H) (k + n + 1)
      (iteratedSuspensionIso Y H hk n v) =
        iteratedSuspensionIso X H hk n (integralPullback (f.fixed H) k v)
  | 0, v => GUSuspension.fixedSuspensionIso_natural (H := H) (K := H) hk
      ((GUSuspension.map f).fixed H) (f.fixed H) (fun z ↦ GUSuspension.height_map f z.1)
      (fun _ _ ↦ rfl) v
  | n + 1, v => by
    refine (WellPointedGSpace.fixedSuspensionIso_natural H (k + n).succ_pos
      (iteratedSuspensionMap f n) (iteratedSuspensionIso Y H hk n v)).trans ?_
    exact congrArg _ (iteratedSuspensionIso_natural hk f n v)

variable {X H} in
/-- The orientation of `(Σⁿ(σX))^H` which corresponds to an orientation of `X^H`. -/
def CohomologyOrientation.iteratedSuspension {k : ℕ}
    (o : CohomologyOrientation (MulAction.fixedPoints H X) k) (hk : 0 < k) (n : ℕ) :
    CohomologyOrientation
      (MulAction.fixedPoints H (TopComb.iteratedSuspension G X n).carrier) (k + n + 1) :=
  (iteratedSuspensionIso X H hk n).symm.trans o

variable {X H} in
/-- **Suspension does not change degrees** (tom Dieck, p. 130): `d((Σⁿ(σf))^H) = d(f^H)` for every
`G`-map `f : X → Y`, with the suspended orientations. -/
theorem mapDegree_iteratedSuspension {k : ℕ} (hk : 0 < k)
    (oX : CohomologyOrientation (MulAction.fixedPoints H X) k)
    (oY : CohomologyOrientation (MulAction.fixedPoints H Y) k) (f : GMap G X Y) (n : ℕ) :
    mapDegree (oX.iteratedSuspension hk n) (oY.iteratedSuspension hk n)
      ((iteratedSuspensionMap f n).toGMap.fixed H) = mapDegree oX oY (f.fixed H) := by
  change oX ((iteratedSuspensionIso X H hk n).symm (integralPullback _ _
    (iteratedSuspensionIso Y H hk n oY.generator))) = _
  rw [iteratedSuspensionIso_natural H hk f n oY.generator, LinearEquiv.symm_apply_apply]
  rfl

end TopComb
