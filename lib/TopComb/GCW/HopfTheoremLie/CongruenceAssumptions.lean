module

public import TopComb.GCW.HopfTheoremLie.SuspensionDegrees
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CongruenceAssumptions

/-!
# The assumptions for the congruences between degrees, for compact Lie groups

T. tom Dieck, *Transformation Groups*, pp. 130–131, states the hypotheses (i)–(vii) of Theorem
II(4.19) on a suspension `X = ΣA` and a pointed `G`-space `Y`, for a compact Lie group `G`. The
structure `TopComb.LieCongruenceAssumptions` contains them. The dimensions are topological
dimensions.

* `TopComb.LieCongruenceAssumptions.lieHopfAssumptions`: they imply the assumptions II(4.10).
* `TopComb.LieCongruenceAssumptions.degreeSupport_eq`: the set `φ(G, X, Y)` consists of the isotropy
  groups `H` of `X` with finite `WH`.
* `TopComb.LieCongruenceAssumptions.two_le`: `n(H) ≥ 2` if `WH` is finite.
* `TopComb.LieCongruenceAssumptions.suspensionHopf`: the assumptions
  `TopComb.CellSuspensionHopf` for the degree homomorphism II(4.16).
* `TopComb.LieCongruenceAssumptions.congruenceAssumptions`: the comparison with the hypotheses for
  finite groups.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction CategoryTheory Limits

namespace TopComb

open RelGCWComplex (isotropyIn)

/-! ### Transport along homeomorphisms -/

section Transport

variable {U V U' V' : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace U']
  [TopologicalSpace V']

theorem subsingleton_homotopyGroup_of_homeomorph (e : U ≃ₜ V) {k : ℕ}
    (h : ∀ y : V, Subsingleton (HomotopyGroup (Fin k) V y)) (x : U) :
    Subsingleton (HomotopyGroup (Fin k) U x) :=
  have := h (e x)
  (HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin k) e.toHomotopyEquiv x).injective
    |>.subsingleton

theorem nonempty_homotopyGroup_mulEquiv_of_homeomorph (e : U ≃ₜ V) {m : ℕ}
    (h : ∀ y : V, Nonempty (HomotopyGroup (Fin (m + 1)) V y ≃* Multiplicative ℤ)) (x : U) :
    Nonempty (HomotopyGroup (Fin (m + 1)) U x ≃* Multiplicative ℤ) :=
  ⟨(MulEquiv.ofBijective (HomotopyGroup.mapHom (e : C(U, V)) rfl)
    (HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (m + 1)) e.toHomotopyEquiv x)).trans
      (h (e x)).some⟩

theorem integralPullback_symm_comp (e : U ≃ₜ V) (n : ℕ) (v : integralCohomology U n) :
    integralPullback (e : C(U, V)) n (integralPullback (e.symm : C(V, U)) n v) = v := by
  rw [← integralPullback_comp]
  convert integralPullback_id n v
  ext x
  exact e.symm_apply_apply x

/-- The isomorphism of cohomology groups given by a homeomorphism. -/
def pullbackEquiv (e : U ≃ₜ V) (n : ℕ) : integralCohomology V n ≃ₗ[ℤ] integralCohomology U n :=
  LinearEquiv.ofBijective (integralPullback (e : C(U, V)) n)
    ⟨Function.LeftInverse.injective (g := integralPullback (e.symm : C(V, U)) n)
      (integralPullback_symm_comp e.symm n), fun v ↦ ⟨_, integralPullback_symm_comp e n v⟩⟩

/-- An isomorphism of cohomology groups which is compatible with the actions of a group `W` is
transported along homeomorphisms which are compatible with the translations. -/
theorem exists_behaviour_congr {W W' : Type} [Group W] [Group W'] [MulAction W U] [MulAction W V]
    [MulAction W' U'] [MulAction W' V'] [ContinuousConstSMul W U] [ContinuousConstSMul W V]
    [ContinuousConstSMul W' U'] [ContinuousConstSMul W' V'] (hU : U' ≃ₜ U) (hV : V' ≃ₜ V) (n : ℕ)
    (hw : ∀ w' : W', ∃ w : W, (∀ u, hU (w' • u) = w • hU u) ∧ ∀ v, hV (w' • v) = w • hV v)
    (h : ∃ φ : integralCohomology V n ≃ₗ[ℤ] integralCohomology U n, ∀ (w : W) v,
      φ (integralPullback (translation V w) n v) = integralPullback (translation U w) n (φ v)) :
    ∃ φ : integralCohomology V' n ≃ₗ[ℤ] integralCohomology U' n, ∀ (w : W') v,
      φ (integralPullback (translation V' w) n v) =
        integralPullback (translation U' w) n (φ v) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨((pullbackEquiv hV.symm n).trans φ).trans (pullbackEquiv hU n), fun w' v ↦ ?_⟩
  obtain ⟨w, h1, h2⟩ := hw w'
  change integralPullback _ n (φ (integralPullback _ n (integralPullback _ n v))) =
    integralPullback _ n (integralPullback _ n (φ (integralPullback _ n v)))
  rw [← integralPullback_comp, ← integralPullback_comp,
    show (translation V' w').comp (hV.symm : C(V, V')) =
      (hV.symm : C(V, V')).comp (translation V w) from ContinuousMap.ext fun x ↦ by
        refine hV.injective ((h2 (hV.symm x)).trans ?_)
        change w • hV (hV.symm x) = hV (hV.symm (w • x))
        rw [hV.apply_symm_apply, hV.apply_symm_apply],
    show (hU : C(U', U)).comp (translation U' w') = (translation U w).comp (hU : C(U', U)) from
      ContinuousMap.ext h1, integralPullback_comp, hφ, ← integralPullback_comp]

end Transport

/-! ### The hypotheses -/

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type} [MulAction G A] [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}

/-- **The hypotheses (i)–(vii)** of tom Dieck, pp. 130–131, for a compact Lie group `G`, the
suspension `X = ΣA` of a pointed `G`-complex `A` and a pointed `G`-space `Y`.

* `X` has finite orbit type.
* For the closed subgroups `H` of `G` the topological dimension of `X^H` is at most `n(H)`, and
  `Y^H` is `(n(H) - 1)`-connected.
* For the closed subgroups `H` with finite `WH` and `n = n(H)`: `n(H) > 0`, the groups `Hⁿ(X^H; ℤ)`
  and `πₙ(Y^H)` are isomorphic to `ℤ`, the `WH`-modules `Hⁿ(X^H; ℤ)` and `Hⁿ(Y^H; ℤ)` are
  isomorphic, and `X^H` is the fixed set of an isotropy group of `X`.
* For the isotropy groups `K` of `X` with finite `WK` the dimension of `X^{>K}` is less than
  `n(K) - 1`.
* `Y^G` is simply connected and contains the base point `y₀`. -/
structure LieCongruenceAssumptions (ha : ∀ g : G, g • a₀ = a₀) {Y : Type} [TopologicalSpace Y]
    [MulAction G Y] [ContinuousSMul G Y] (y₀ : Y) (n : Subgroup G → ℕ) : Prop where
  finite_orbitTypes : (range (orbitTypeOf G : GSuspension ha → OrbitType G)).Finite
  dim_le : ∀ H : Subgroup G, IsClosed (H : Set G) →
    HasCoveringDimLE (fixedPoints H (GSuspension ha)) (n H)
  connected : ∀ H : Subgroup G, IsClosed (H : Set G) → ∀ k < n H, ∀ y : fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (fixedPoints H Y) y)
  pos : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) → 0 < n H
  cohomology : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
    Nonempty (CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
  homotopy_equiv : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
    ∀ m, n H = m + 1 → ∀ y : fixedPoints H Y,
      Nonempty (HomotopyGroup (Fin (m + 1)) (fixedPoints H Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
    ∃ φ : integralCohomology (fixedPoints H Y) (n H) ≃ₗ[ℤ]
      integralCohomology (fixedPoints H (GSuspension ha)) (n H),
    ∀ (w : NormalizerQuotient H) v, φ (integralPullback (translation (fixedPoints H Y) w) (n H) v) =
      integralPullback (translation (fixedPoints H (GSuspension ha)) w) (n H) (φ v)
  dim_above : ∀ H ∈ isotropyTypes G (GSuspension ha), Finite (NormalizerQuotient H) →
    HasCoveringDimLT (fixedAbove H (GSuspension ha)) (n H - 1)
  base_fixed : y₀ ∈ fixedPoints G Y
  simplyConnected : SimplyConnectedSpace (fixedPoints G Y)
  exists_isotropy : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
    ∃ L ∈ isotropyTypes G (GSuspension ha),
      fixedPoints H (GSuspension ha) = fixedPoints L (GSuspension ha)

namespace LieCongruenceAssumptions

variable {ha : ∀ g : G, g • a₀ = a₀} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ} (P : LieCongruenceAssumptions ha y₀ n)

include P

/-- The base point lies in all fixed sets. -/
theorem base_mem (H : Subgroup G) : y₀ ∈ fixedPoints H Y := fun g ↦ P.base_fixed g

variable [T2Space A]

/-- An isotropy group whose fixed set is the fixed set of the closed subgroup `H`, where `WH` is
finite, contains `H`, and its Weyl group is finite. -/
theorem exists_isotropy_ge (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) :
    ∃ L ∈ isotropyTypes G (GSuspension ha), H ≤ L ∧ IsClosed (L : Set G) ∧
      Finite (NormalizerQuotient L) ∧
      fixedPoints H (GSuspension ha) = fixedPoints L (GSuspension ha) := by
  obtain ⟨_, ⟨x, rfl⟩, he⟩ := P.exists_isotropy H hH hW
  have hx : x ∈ fixedPoints (stabilizer G x) (GSuspension ha) := fun g : stabilizer G x ↦ g.2
  have hle : H ≤ stabilizer G x := fun g hg ↦ he.symm.subset hx ⟨g, hg⟩
  have hc := isClosed_stabilizer_of_continuousSMul (G := G) x
  refine ⟨_, ⟨x, rfl⟩, hle, hc, ?_, he⟩
  exact finite_normalizerQuotient_of_map_conj_le hG hH hc hW (g := 1)
    ((mapConjSubgroup_one H).le.trans hle)

variable (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})

include K

/-- If `WH` is finite and `Hᵠ(X^H; ℤ) ≅ ℤ`, `q > 0`, then `q ≤ n(H)`. -/
theorem le_of_orientation [T2Space G] [FiniteFixedOrbits G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) {q : ℕ}
    (o : CohomologyOrientation (fixedPoints H (GSuspension ha)) q) : q ≤ n H := by
  by_contra hq
  have h1 := (GSuspension.complex ha K).isSubcomplex_of_isClosedFamily isClosedFamily_univ
  have h2 := h1.isZero_integralCohomology_of_isClosed hH (n := n H + 1) (q := q)
    (inter_subset_right.trans (((GSuspension.complex ha K).fixedPoints_subset_of_hasCoveringDimLE
      (P.dim_le H hH)).trans (empty_union _).le)) (by omega) (by omega)
  have h3 := ModuleCat.subsingleton_of_isZero h2
  let o' : CohomologyOrientation ((↑) ⁻¹' isotropyIn (X := GSuspension ha)
      (univ : Set (Subgroup G)) : Set (fixedPoints H (GSuspension ha))) q :=
    o.congr (Homeomorph.Set.univ _).symm
  have h4 := congrArg o' (Subsingleton.elim (o'.symm 1) 0)
  rw [LinearEquiv.apply_symm_apply, map_zero] at h4
  exact one_ne_zero h4

/-- Homeomorphic fixed sets have the same dimension. -/
theorem dim_eq [T2Space G] [FiniteFixedOrbits G] {H L : Subgroup G} (hH : IsClosed (H : Set G))
    (hWH : Finite (NormalizerQuotient H)) (hL : IsClosed (L : Set G))
    (hWL : Finite (NormalizerQuotient L))
    (e : fixedPoints H (GSuspension ha) ≃ₜ fixedPoints L (GSuspension ha)) : n H = n L := by
  obtain ⟨o⟩ := P.cohomology H hH hWH
  obtain ⟨o'⟩ := P.cohomology L hL hWL
  exact le_antisymm (P.le_of_orientation K hL hWL (o.congr e))
    (P.le_of_orientation K hH hWH (o'.congr e.symm))

/-- The dimensions of the fixed sets of conjugate groups agree. -/
theorem dim_conj [T2Space G] [FiniteFixedOrbits G] (g : G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) :
    n (mapConjSubgroup g H) = n H :=
  (P.dim_eq K hH hW (isClosed_mapConjSubgroup hH g)
    (finite_normalizerQuotient_mapConjSubgroup hW g) (conjHomeomorph (GSuspension ha) g H)).symm

/-- All dimensions `n(H)` for finite `WH` are at least two. -/
theorem two_le (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) : 2 ≤ n H := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  obtain ⟨L, hL, -, hLc, hLW, he⟩ := P.exists_isotropy_ge hG hH hW
  rw [P.dim_eq K hH hW hLc hLW (.setCongr he)]
  have h0 := P.pos L hLc hLW
  by_contra hc
  have h1 : n L = 1 := by omega
  by_cases htop : L = ⊤
  · obtain ⟨i⟩ := P.homotopy_equiv L hLc hLW 0 h1 ⟨y₀, P.base_mem L⟩
    have := P.simplyConnected
    have h2 : fixedPoints G Y = fixedPoints L Y := by
      ext y
      exact ⟨fun hy g ↦ hy g, fun hy g ↦ hy ⟨g, htop ▸ Subgroup.mem_top g⟩⟩
    have : SimplyConnectedSpace (fixedPoints L Y) :=
      (Homeomorph.setCongr h2.symm).toHomotopyEquiv.simplyConnectedSpace
    have := CodimOne.subsingleton_homotopyGroup_of_le_one
      (⟨y₀, P.base_mem L⟩ : fixedPoints L Y) le_rfl
    have h3 := i.symm.injective.subsingleton
    exact absurd (Subsingleton.elim (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd 0))
      (by decide)
  · have h2 := P.dim_above L hL hLW
    rw [h1, Nat.sub_self, hasCoveringDimLT_zero_iff] at h2
    exact h2.false ⟨GSuspension.pt ha, fun g ↦ rfl, fun h ↦ htop (h.symm.trans
      (top_le_iff.mp fun g _ ↦ GSuspension.smul_pt ha g))⟩

omit K [T2Space A] in
/-- The set `φ(G, X, Y)` consists of the isotropy groups `H` of `X` with finite `WH`. -/
theorem mem_degreeSupport {H : Subgroup G} (hH : H ∈ isotropyTypes G (GSuspension ha))
    (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H)) :
    H ∈ degreeSupport (GSuspension ha) Y n := by
  have h0 := P.pos H hHc hW
  refine ⟨⟨⟨hH, ⟨y₀, P.base_mem H⟩, ?_⟩, hW⟩, h0⟩
  obtain ⟨m, hm⟩ : ∃ m, n H = m + 1 := ⟨n H - 1, by omega⟩
  obtain ⟨i⟩ := P.homotopy_equiv H hHc hW m hm ⟨y₀, P.base_mem H⟩
  rw [hm]
  exact i.toEquiv.nontrivial

omit K in
/-- The set `φ(G, X, Y)` consists of the isotropy groups `H` of `X` with finite `WH`. -/
theorem degreeSupport_eq : degreeSupport (GSuspension ha) Y n =
    {H | H ∈ isotropyTypes G (GSuspension ha) ∧ Finite (NormalizerQuotient H)} := by
  ext H
  refine ⟨fun h ↦ ⟨h.1.1.1, h.1.2⟩, fun h ↦ P.mem_degreeSupport h.1 ?_ h.2⟩
  obtain ⟨x, hx⟩ := h.1
  exact hx ▸ isClosed_stabilizer_of_continuousSMul x

omit K in
/-- The hypotheses imply II(4.10). -/
theorem lieHopfAssumptions : LieHopfAssumptions G (GSuspension ha) Y n := by
  have hc : ∀ H ∈ isotropyTypes G (GSuspension ha), IsClosed (H : Set G) := by
    rintro H ⟨x, rfl⟩
    exact isClosed_stabilizer_of_continuousSMul x
  exact
    { finite_orbitTypes := P.finite_orbitTypes
      dim_le := fun H hH ↦ P.dim_le H (hc H hH)
      nonempty := fun H _ ↦ ⟨⟨y₀, P.base_mem H⟩⟩
      connected := fun H hH ↦ P.connected H (hc H hH)
      cohomology := fun H hH ↦ P.cohomology H (hc H hH.1.1.1) hH.1.2
      homotopy_equiv := fun H hH ↦ P.homotopy_equiv H (hc H hH.1.1.1) hH.1.2
      behaviour := fun H hH ↦ P.behaviour H (hc H hH.1.1.1) hH.1.2 }

omit K [T2Space A] in
/-- Orientations exist. -/
theorem nonempty_target {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hW : Finite (NormalizerQuotient H)) :
    Nonempty (CohomologyOrientation (fixedPoints H Y) (n H)) := by
  obtain ⟨o⟩ := P.cohomology H hH hW
  obtain ⟨φ, -⟩ := P.behaviour H hH hW
  exact ⟨φ.trans o⟩

/-- The assumptions for the degree homomorphism II(4.16), with given orientations and
representatives of the conjugacy classes of the isotropy groups `H` with finite `WH`. -/
def suspensionHopf (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (O : HopfOrientationOn (degreeSupport (GSuspension ha) Y n) (GSuspension ha) Y n)
    {R : Set (Subgroup G)} (hR : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R) :
    CellSuspensionHopf ha y₀ K n R :=
  have hc : ∀ H ∈ isotropyTypes G (GSuspension ha), IsClosed (H : Set G) := by
    rintro H ⟨x, rfl⟩
    exact isClosed_stabilizer_of_continuousSMul x
  P.lieHopfAssumptions.suspensionHopf hG K O
    (fun g H hH ↦
      have := hG.t2Space
      have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
      P.dim_conj K g (hc H hH.1.1.1) hH.1.2)
    (fun H hH ↦ ⟨P.pos H (hc H hH.1.1) hH.2, P.dim_above H hH.1.1 hH.2⟩) P.base_fixed
    P.simplyConnected hR

/-- **Comparison for finite groups.** For a finite group `G` the hypotheses, with the topological
dimension, imply the hypotheses `TopComb.CongruenceAssumptions` for finite groups, for every
structure of a pointed `G`-complex on `A`. -/
theorem congruenceAssumptions [Finite G] [DiscreteTopology G] :
    TopComb.CongruenceAssumptions ha K y₀ n where
  dim_le H := ((GSuspension.complex ha K).fixedPoints_subset_of_hasCoveringDimLE
    (P.dim_le H (isClosed_discrete _))).trans (empty_union _).le
  connected H := P.connected H (isClosed_discrete _)
  pos H := P.pos H (isClosed_discrete _) inferInstance
  cohomology H := P.cohomology H (isClosed_discrete _) inferInstance
  homotopy_equiv H := P.homotopy_equiv H (isClosed_discrete _) inferInstance
  behaviour H := P.behaviour H (isClosed_discrete _) inferInstance
  dim_above H hH := ((GSuspension.complex ha K).fixedAbove_subset_skeletonLT
    (P.dim_above H hH inferInstance)).trans (empty_union _).le
  base_fixed := P.base_fixed
  simplyConnected := P.simplyConnected
  exists_isotropy H := P.exists_isotropy H (isClosed_discrete _) inferInstance

end LieCongruenceAssumptions

end TopComb
