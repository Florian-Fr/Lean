module

public import TopComb.EquivariantHopf.ExtensionClasses.AbsoluteClass
public import TopComb.GCW.HopfTheoremLie.TopologicalDimension

/-!
# Equivariant maps and their classes on fixed point sets

Let `X` be a `G`-complex and `Y` a `G`-space for a compact Lie group `G`. For the isotropy groups
`H` of `X` let `n(H) = m(H) + 1 ≥ 1` be the topological dimension of `X^H`, and let `Φ(G, X, Y)` be
the set of the isotropy groups `H` with finite `W(H) = N(H)/H` and `π_{n(H)}(Y^H) ≠ 0`. For these
groups let `π_{n(H)}(Y^H) ≅ ℤ`, let `O_H` be a generator of `H^{n(H)}(Y^H; ℤ) ≅ ℤ`, let `e_H` be the
orientation behaviour of the action of `W(H)` on `Y^H`, and `ω_H = Σ_w e_H(w⁻¹) w`. No condition on
the cohomology of the spaces `X^H` is needed. A. Kushkuley and Z. Balanov, *Geometric Methods in
Degree Theory for Equivariant Maps*, Lecture Notes in Math. 1632, Springer, 1996, Section 5.3.3 and
Theorem 5.4, pp. 105–106.

* `TopComb.CellExtensionAssumptions`: the assumptions, with conditions on the dimension of cells;
  `TopComb.CellExtensionAssumptions.of_hasCoveringDimLE`: they follow from the conditions on the
  topological dimension of the spaces `X^H`.
* `TopComb.CellExtensionAssumptions.nonempty_gHomotopySet` (Theorem 5.4(a)).
* `TopComb.CellExtensionAssumptions.exists_absoluteWeightedNorm_eq` (Theorem 5.4(b)).
* `TopComb.CellExtensionAssumptions.exists_pair_absoluteWeightedNorm` (Theorem 5.4(c)).
* `TopComb.OrbitInjective`: injectivity of
  `𝔥^{n(H)}_{W(H)}(X^H, X^{>H}; π_{n(H)} Y^H) → H^{n(H)}(X^H; ℤ)`, the condition (5.25).
* `TopComb.CellExtensionAssumptions.isGHomotopic_iff` (Theorem 5.4(d)): under this condition for all
  `H` in `Φ(G, X, Y)`, two `G`-maps `f₁, f₂ : X → Y` are `G`-homotopic if and only if
  `(f₁^H)^* O_H = (f₂^H)^* O_H` for all `H` in `Φ(G, X, Y)`.
* `TopComb.CellExtensionAssumptions.orbitInjective_iff` (Theorem 5.4(d)): for each `H`, this
  condition is equivalent to the classification of `W(H)`-maps `X^H → Y^H` relative to `X^{>H}`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- **The assumptions of Theorem 5.4** (pp. 105–106) on a `G`-complex `X`, a `G`-space `Y` and the
integers `n(H) = m(H) + 1 ≥ 1`, in cellular form. Let `H` be an isotropy group of `X`. If `W(H)` is
finite, the cells of type `G/H` have dimension at most `n(H)` and `Y^H` is `(n(H) - 1)`-connected.
If `W(H)` is infinite, these cells have dimension at most `q` and `Y^H` is `q`-connected, for some
`q`. For `H` in `Φ(G, X, Y)` the group `π_{n(H)}(Y^H)` is infinite cyclic. -/
structure CellExtensionAssumptions (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type)
    [MulAction G Y] [TopologicalSpace Y] [ContinuousSMul G Y] (m : Subgroup G → ℕ) : Prop where
  nonempty : ∀ H ∈ isotropyTypes G X, Nonempty (MulAction.fixedPoints H Y)
  dim_le : ∀ H ∈ isotropyTypes G X, Finite (NormalizerQuotient H) →
    MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (m H + 2)
  connected : ∀ H ∈ isotropyTypes G X, Finite (NormalizerQuotient H) → ∀ k < m H + 1,
    ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  infinite : ∀ H ∈ isotropyTypes G X, Infinite (NormalizerQuotient H) →
    ∃ q, MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1) ∧
      ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  homotopy_equiv : ∀ H ∈ weylSupport X Y (fun H ↦ m H + 1), ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m H + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)

/-- **The assumptions of Section 5.3.3, p. 105, imply the cellular form.** Let `X` be a `G`-complex
for a compact Lie group `G`. For the isotropy groups `H` of `X` let `X^H` have topological dimension
at most `n(H) = m(H) + 1`. If `W(H)` is infinite of dimension `d`, let `πₖ(Y^H) = 0` for
`k ≤ n(H) - d`; if `W(H)` is finite, let `πₖ(Y^H) = 0` for `k ≤ n(H) - 1`. -/
theorem CellExtensionAssumptions.of_hasCoveringDimLE [CompactSpace G] [T2Space X]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {m : Subgroup G → ℕ}
    (hne : ∀ H ∈ isotropyTypes G X, Nonempty (MulAction.fixedPoints H Y))
    (hdim : ∀ H ∈ isotropyTypes G X, HasCoveringDimLE (MulAction.fixedPoints H X) (m H + 1))
    (hfin : ∀ H ∈ isotropyTypes G X, Finite (NormalizerQuotient H) → ∀ k ≤ m H,
      ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (hinf : ∀ H ∈ isotropyTypes G X, Infinite (NormalizerQuotient H) → ∀ d,
      IsLocallyEuclideanAt (1 : NormalizerQuotient H) d → ∀ k, k + d ≤ m H + 1 →
        ∀ y : MulAction.fixedPoints H Y,
          Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    (hcyc : ∀ H ∈ weylSupport X Y (fun H ↦ m H + 1), ∀ y : MulAction.fixedPoints H Y,
      Nonempty (HomotopyGroup (Fin (m H + 1)) (MulAction.fixedPoints H Y) y ≃*
        Multiplicative ℤ)) :
    CellExtensionAssumptions K Y m where
  nonempty := hne
  dim_le H hH _ := ((K.fixedPoints_subset_of_hasCoveringDimLE (hdim H hH)).trans
    (empty_union _).le).trans subset_union_right
  connected H hH hW k hk := hfin H hH hW k (by omega)
  infinite H hH hW := by
    have hHc : IsClosed (H : Set G) := by
      obtain ⟨x, hx⟩ := hH
      exact hx ▸ isClosed_stabilizer_of_continuousSMul x
    obtain ⟨d, -, hWd⟩ := exists_isLocallyEuclideanAt_normalizerQuotient hG hHc hW
    refine ⟨m H + 1 - d, fun x hx ↦ ?_, fun k hk y ↦ ?_⟩
    · by_cases hxH : MulAction.stabilizer G x = H
      swap
      · exact .inl ⟨hx, hxH⟩
      obtain ⟨k, j, h⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left (notMem_empty x)
      have := K.add_le_of_hasCoveringDimLE h hxH hWd (hdim H hH)
      exact .inr (K.skeletonLT_mono (by omega) (K.openCell_subset_skeletonLT k j h))
    · obtain ⟨x, hx⟩ := hH
      obtain ⟨k', j, h⟩ := (K.mem_iff.1 (mem_univ x)).resolve_left (notMem_empty x)
      have := K.add_le_of_hasCoveringDimLE h hx hWd (hdim H ⟨x, hx⟩)
      exact hinf H ⟨x, hx⟩ hW d hWd k (by omega) y
  homotopy_equiv := hcyc

section Orbit

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X]
  (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) {H : Subgroup G} {q : ℕ}

omit [TopologicalSpace X] [ContinuousSMul G X] [T2Space G] [FiniteFixedOrbits G] [T2Space X] in
theorem preimage_isotropyIn_aboveFamily (hHc : IsClosed (H : Set G)) :
    ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' fixedAbove H X := by
  rw [← isotropyIn_aboveFamily_inter hHc]
  ext x
  exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩

/-- The relative `W(H)`-complex `(X^H, X^{>H})` for a closed subgroup `H`. -/
def closedOrbitComplex (hHc : IsClosed (H : Set G)) : RelGCWComplex.{0, 0} (NormalizerQuotient H)
    (univ : Set (MulAction.fixedPoints H X)) ((↑) ⁻¹' fixedAbove H X) :=
  ((K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).closedWeylRel hHc).copy rfl
    (preimage_isotropyIn_aboveFamily hHc).symm

theorem univ_subset_closedOrbitComplex (hHc : IsClosed (H : Set G)) {n : ℕ}
    (hdim : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT n) :
    univ ⊆ (closedOrbitComplex K hHc).skeletonLT n :=
  (K.isSubcomplex_of_isClosedFamily isClosedFamily_aboveFamily).univ_subset_closedWeylRel hHc
    (hdim.trans (union_subset_union_left _
      (fixedAbove_subset_isotropyIn fun _ ↦ mem_aboveFamily_of_lt)))

/-- **The condition (5.25), p. 106, for one subgroup** `H` with finite `W(H)`, `n(H) = q + 1` and a
generator of `H^{n(H)}(Y^H; ℤ) ≅ ℤ`: the map
`𝔥^{n(H)}_{W(H)}(X^H, X^{>H}; H_{n(H)}(Y^H)) → H^{n(H)}(X^H; ℤ)` is injective. -/
def OrbitInjective (hHc : IsClosed (H : Set G)) (hW : Finite (NormalizerQuotient H))
    (hdim : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 2))
    (o : CohomologyOrientation (MulAction.fixedPoints H Y) (q + 1)) : Prop :=
  haveI := discreteTopology_normalizerQuotient hHc
  Function.Injective ((closedOrbitComplex K hHc).absoluteForgetClass
    (univ_subset_closedOrbitComplex K hHc hdim) o)

end Orbit

/-- A choice of generators `O_H` of the groups `H^{n(H)}(Y^H; ℤ)`, for `H` in `Φ(G, X, Y)`. -/
abbrev TargetOrientations (X Y : Type) [MulAction G X] [MulAction G Y] [TopologicalSpace Y]
    (m : Subgroup G → ℕ) : Type :=
  ∀ H : weylSupport X Y (fun H ↦ m H + 1),
    CohomologyOrientation (MulAction.fixedPoints H.1 Y) (m H + 1)

namespace CellExtensionAssumptions

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {m : Subgroup G → ℕ}
  (A : CellExtensionAssumptions K Y m)

include A

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The space `Y^H` for `H` in `Φ(G, X, Y)` as a target for obstruction theory. -/
theorem cyclicTarget (H : weylSupport X Y (fun H ↦ m H + 1)) :
    CyclicTarget (MulAction.fixedPoints H.1 Y) (m H) :=
  have := A.nonempty H H.2.1.1
  .of_homotopy (A.connected H H.2.1.1 H.2.2) (A.homotopy_equiv H H.2)

omit [IsTopologicalGroup G] [ContinuousSMul G X] in
/-- The groups `H^{n(H)}(Y^H; ℤ)` are infinite cyclic, for `H` in `Φ(G, X, Y)`. -/
theorem nonempty_targetOrientations : Nonempty (TargetOrientations X Y m) :=
  ⟨fun H ↦ (A.cyclicTarget H).nonempty_cohomologyOrientation.some⟩

omit [IsTopologicalGroup G] in
/-- **Extension of `G`-maps.** A `G`-map on `X(𝔉)`, for a closed family `𝔉`, extends to `X`. -/
theorem exists_extension {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (κ : X → Y)
    (hκ : ContinuousOn κ (isotropyIn 𝔉))
    (hκG : ∀ (g : G), ∀ x ∈ isotropyIn (X := X) 𝔉, κ (g • x) = g • κ x) :
    ∃ f : GMap G X Y, ∀ x ∈ isotropyIn (X := X) 𝔉, f.1 x = κ x := by
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  have hiso (k : ℕ) (j : hA.rel.cell k) : hA.rel.isotropy k j ∈ isotropyTypes G X :=
    ⟨_, hA.rel.stabilizer_charMap_center k j⟩
  have hk (k : ℕ) (j : hA.rel.cell k) (q : ℕ) (hq : MulAction.fixedPoints (hA.rel.isotropy k j) X ⊆
      fixedAbove (hA.rel.isotropy k j) X ∪ K.skeletonLT (q + 1)) : k ≤ q := by
    by_contra h
    have h1 := hA.rel.charMap_center_mem k j
    have h2 := hA.rel.stabilizer_charMap_center k j
    rcases hq (fun l ↦ h2.ge l.2) with h3 | h3
    · exact h3.2 h2
    · exact h1.2 (.inr (K.skeletonLT_mono (by omega) h3))
  obtain ⟨L, hLc, hLG, hL⟩ := hA.rel.exists_extend_of_connected
    (fun k j ↦ A.nonempty _ (hiso k j)) (fun k j i hi ↦ by
      rcases finite_or_infinite (NormalizerQuotient (hA.rel.isotropy k j)) with hW | hW
      · exact A.connected _ (hiso k j) hW i
          (hi.trans_le (hk k j _ (A.dim_le _ (hiso k j) hW)))
      · obtain ⟨q, hq, hY⟩ := A.infinite _ (hiso k j) hW
        exact hY i (hi.trans_le ((hk k j q hq).trans (Nat.le_succ q)))) κ hκ hκG
  exact ⟨⟨⟨L, continuousOn_univ.1 hLc⟩, fun g x ↦ hLG g x (mem_univ x)⟩, hL⟩

omit [IsTopologicalGroup G] in
/-- **Theorem 5.4(a), p. 106.** The set `[X; Y]_G` is not empty. -/
theorem nonempty_gHomotopySet : Nonempty (GHomotopySet G X Y) := by
  obtain ⟨f, -⟩ := A.exists_extension isClosedFamily_empty
    (fun x ↦ (A.nonempty _ ⟨x, rfl⟩).some)
    (fun _ h ↦ absurd h (notMem_empty _)) fun _ _ h ↦ absurd h (notMem_empty _)
  exact ⟨Quotient.mk _ f⟩

variable [T2Space X]

omit [IsTopologicalGroup G] [ContinuousSMul G Y] A in
theorem isClosed_of_mem (H : weylSupport X Y (fun H ↦ m H + 1)) : IsClosed (H.1 : Set G) := by
  obtain ⟨x, hx⟩ := H.2.1.1
  exact hx ▸ isClosed_stabilizer_of_continuousSMul x

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] (O : TargetOrientations X Y m)

omit [ContinuousSMul G Y] [T2Space G] [FiniteFixedOrbits G] A in
theorem stabilizer_closedOrbitComplex (H : Subgroup G) :
    ∀ x ∉ ((↑) ⁻¹' fixedAbove H X : Set (MulAction.fixedPoints H X)),
      MulAction.stabilizer (NormalizerQuotient H) x = ⊥ := fun x hx ↦ by
  by_cases hH : IsClosed (H : Set G)
  · exact weyl_stabilizer_eq_bot (𝔉 := aboveFamily H) (fun _ ↦ mem_aboveFamily_of_lt) x
      fun h ↦ hx ((preimage_isotropyIn_aboveFamily hH).le h)
  · by_contra
    refine hH ?_
    have h1 : MulAction.stabilizer G (x : X) = H := by
      by_contra h
      exact hx ⟨x.2, h⟩
    exact h1 ▸ isClosed_stabilizer_of_continuousSMul (x : X)

/-- **Theorem 5.4(b), p. 106.** Let `H` be in `Φ(G, X, Y)`, and let `f₁, f₂ : X^H → Y^H` be
`W(H)`-maps whose restrictions to `X^{>H}` are `W(H)`-homotopic. Then
`f₁^* O_H - f₂^* O_H = ω_H · β` for some `β ∈ H^{n(H)}(X^H; ℤ)`. The condition
`dim X^{>H} < n(H)` is not used. -/
theorem exists_absoluteWeightedNorm_eq (H : weylSupport X Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)]
    {f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y)}
    (hf₁ : ∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x)
    (hf₂ : ∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x)
    (h : I × MulAction.fixedPoints H.1 X → MulAction.fixedPoints H.1 Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H.1 X)))
    (hG : ∀ (w : NormalizerQuotient H.1) t, ∀ x : MulAction.fixedPoints H.1 X,
      (x : X) ∈ fixedAbove H.1 X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X → h (0, x) = f₁ x)
    (h1 : ∀ x : MulAction.fixedPoints H.1 X, (x : X) ∈ fixedAbove H.1 X → h (1, x) = f₂ x) :
    ∃ β : integralCohomology (MulAction.fixedPoints H.1 X) (m H + 1),
      integralPullback f₁ (m H + 1) (O H).generator -
          integralPullback f₂ (m H + 1) (O H).generator =
        absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
          (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β :=
  have hHc := isClosed_of_mem H
  have := discreteTopology_normalizerQuotient hHc
  have := A.nonempty H H.2.1.1
  (closedOrbitComplex K hHc).exists_absoluteWeightedNorm_eq
    (univ_subset_closedOrbitComplex K hHc (A.dim_le H H.2.1.1 H.2.2)) (A.cyclicTarget H) (O H)
    (stabilizer_closedOrbitComplex H.1) hf₁ hf₂ h hc hG h0 h1

/-- **Theorem 5.4(c), p. 106.** Let `H` be in `Φ(G, X, Y)` with `dim X^{>H} < n(H)`, let
`f : X^{>H} → Y^H` be a `W(H)`-map and `β ∈ H^{n(H)}(X^H; ℤ)`. Then `f` has extensions to
`W(H)`-maps `f₁, f₂ : X^H → Y^H` with `f₁^* O_H = f₂^* O_H + ω_H · β`. -/
theorem exists_pair_absoluteWeightedNorm (H : weylSupport X Y (fun H ↦ m H + 1))
    [Fintype (NormalizerQuotient H.1)] (hdim : fixedAbove H.1 X ⊆ K.skeletonLT (m H + 1))
    (f : C(((↑) ⁻¹' fixedAbove H.1 X : Set (MulAction.fixedPoints H.1 X)),
      MulAction.fixedPoints H.1 Y))
    (hf : ∀ (w : NormalizerQuotient H.1)
      (x : ((↑) ⁻¹' fixedAbove H.1 X : Set (MulAction.fixedPoints H.1 X))),
      f ⟨w • x.1, (closedOrbitComplex K (isClosed_of_mem H)).smul_mem_base w x.2⟩ = w • f x)
    (β : integralCohomology (MulAction.fixedPoints H.1 X) (m H + 1)) :
    ∃ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
      (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) ∧
      (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) ∧
      (∀ x : ((↑) ⁻¹' fixedAbove H.1 X : Set (MulAction.fixedPoints H.1 X)), f₁ x = f x) ∧
      (∀ x : ((↑) ⁻¹' fixedAbove H.1 X : Set (MulAction.fixedPoints H.1 X)), f₂ x = f x) ∧
      integralPullback f₁ (m H + 1) (O H).generator =
        integralPullback f₂ (m H + 1) (O H).generator +
          absoluteWeightedNorm (MulAction.fixedPoints H.1 X)
            (orientationSign (G := NormalizerQuotient H.1) (O H)) (m H + 1) β := by
  have hHc := isClosed_of_mem H
  have := discreteTopology_normalizerQuotient hHc
  have := A.nonempty H H.2.1.1
  have := H.2.2
  have hd := univ_subset_closedOrbitComplex K hHc (A.dim_le H H.2.1.1 H.2.2)
  have hz : IsZero (integralCohomology
      ((↑) ⁻¹' fixedAbove H.1 X : Set (MulAction.fixedPoints H.1 X)) (m H + 1)) := by
    rw [← preimage_isotropyIn_aboveFamily hHc]
    have hS := K.isSubcomplex_of_isClosedFamily (isClosedFamily_aboveFamily (H := H.1))
    exact hS.isZero_integralCohomology_of_isClosed hHc
      ((isotropyIn_aboveFamily_inter hHc).le.trans hdim) le_rfl (Nat.succ_pos _)
  obtain ⟨f₂, hf₂, h₂⟩ := (closedOrbitComplex K hHc).exists_equivariant_extension hd
    (A.cyclicTarget H) (stabilizer_closedOrbitComplex H.1) f hf
  obtain ⟨f₁, hf₁, h, hβ⟩ := (closedOrbitComplex K hHc).exists_pair_absoluteWeightedNorm hd
    (A.cyclicTarget H) (O H) (stabilizer_closedOrbitComplex H.1) hz hf₂ β
  exact ⟨f₁, f₂, hf₁, hf₂, fun x ↦ (h x.2).trans (h₂ x), h₂, hβ⟩

/-- **The step of Theorem 5.4(d)** for a subgroup `H` in `Φ(G, X, Y)`: if (5.25) holds for `H` and
`(f₁^H)^* O_H = (f₂^H)^* O_H`, a `G`-homotopy on `X(𝔉)` extends to one on `X(𝔉 ∪ (H))`. -/
theorem exists_isGHomotopyOn_addClass (H : weylSupport X Y (fun H ↦ m H + 1))
    (hinj : OrbitInjective K (isClosed_of_mem H) H.2.2 (A.dim_le H H.2.1.1 H.2.2) (O H))
    {𝔉 : Set (Subgroup G)} (h𝔉 : IsClosedFamily 𝔉) (hH : H.1 ∉ 𝔉) (hH' : ∀ L, H.1 < L → L ∈ 𝔉)
    {f₁ f₂ : GMap G X Y}
    (hd : integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
      integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator) {h : I × X → Y}
    (hh : IsGHomotopyOn f₁ f₂ 𝔉 h) : ∃ h', IsGHomotopyOn f₁ f₂ (addClass 𝔉 H.1) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  have hHc := isClosed_of_mem H
  have := H.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := A.nonempty H H.2.1.1
  have hB : ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set (MulAction.fixedPoints H.1 X)) =
      (↑) ⁻¹' fixedAbove H.1 X := by
    rw [← isotropyIn_inter_fixedPoints hH hH']
    ext x
    exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  refine hh.exists_addClass_of_compact (K.isSubcomplex_of_isClosedFamily h𝔉).isClosed
    (isClosed_fixedPoints_of_subgroup H.1) h𝔉 hH' ?_
  rw [hB]
  exact fun h' hc hG h0 h1 ↦ (closedOrbitComplex K hHc).exists_equivariant_homotopy_of_absolute
    (univ_subset_closedOrbitComplex K hHc (A.dim_le H H.2.1.1 H.2.2)) (A.cyclicTarget H) (O H)
    (stabilizer_closedOrbitComplex H.1) hinj (fixedPointsMap_smul f₁.1 f₁.2 H.1)
    (fixedPointsMap_smul f₂.1 f₂.2 H.1) hd h' hc hG h0 h1

/-- **The induction for Theorem 5.4(d)**, relative to a closed family `𝔉₀`: suppose that (5.25) and
`(f₁^H)^* O_H = (f₂^H)^* O_H` hold for all `H` in `Φ(G, X, Y)` which do not belong to `𝔉₀`. Then
every `G`-homotopy between the restrictions of `f₁` and `f₂` to `X(𝔉₀)` extends to `X`. -/
theorem exists_isGHomotopyOn (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    {𝔉₀ : Set (Subgroup G)} (h𝔉₀ : IsClosedFamily 𝔉₀)
    (hinj : ∀ H : weylSupport X Y (fun H ↦ m H + 1), H.1 ∉ 𝔉₀ →
      OrbitInjective K (isClosed_of_mem H) H.2.2 (A.dim_le H H.2.1.1 H.2.2) (O H))
    {f₁ f₂ : GMap G X Y}
    (hd : ∀ H : weylSupport X Y (fun H ↦ m H + 1), H.1 ∉ 𝔉₀ →
      integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
        integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator) {h₀ : I × X → Y}
    (hh₀ : IsGHomotopyOn f₁ f₂ 𝔉₀ h₀) :
    ∃ F : C(I × X, Y), (∀ (g : G) t x, F (t, g • x) = g • F (t, x)) ∧ (∀ x, F (0, x) = f₁.1 x) ∧
      (∀ x, F (1, x) = f₂.1 x) ∧ ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉₀, F (t, x) = h₀ (t, x) := by
  let P : Set X → Prop := fun S ↦ ∃ (𝔉 : Set (Subgroup G)) (h : I × X → Y),
    isotropyIn 𝔉 = S ∧ IsGHomotopyOn f₁ f₂ 𝔉 h ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉₀, h (t, x) = h₀ (t, x)
  suffices hP : P univ by
    obtain ⟨𝔉, h, he, hh, hh'⟩ := hP
    have hu (x : X) : x ∈ isotropyIn (X := X) 𝔉 := he.ge (mem_univ x)
    exact ⟨⟨h, continuousOn_univ.1 (hh.continuousOn.mono fun p _ ↦ ⟨mem_univ _, hu p.2⟩)⟩,
      fun g t x ↦ hh.map_smul g t x (hu x), fun x ↦ hh.map_zero x (hu x),
      fun x ↦ hh.map_one x (hu x), hh'⟩
  refine isotropyIn_induction (fun H ⟨x, hx⟩ ↦ hx ▸ isClosed_stabilizer_of_continuousSMul x) hfin
    h𝔉₀ ⟨𝔉₀, h₀, rfl, hh₀, fun _ _ _ ↦ rfl⟩ ?_
  rintro 𝔉 H h𝔉 hsub₀ hi hH hH' ⟨𝔉₁, h, he, hh, hh'⟩
  have hh : IsGHomotopyOn f₁ f₂ 𝔉 h := hh.mono he.ge
  suffices h' : ∃ h', IsGHomotopyOn f₁ f₂ (addClass 𝔉 H) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) by
    obtain ⟨h', h1, h2⟩ := h'
    exact ⟨_, h', rfl, h1, fun t x hx ↦ (h2 t x (hsub₀ hx)).trans (hh' t x hx)⟩
  have hHc : IsClosed (H : Set G) := by
    obtain ⟨x, hx⟩ := hi
    exact hx ▸ isClosed_stabilizer_of_continuousSMul x
  by_cases hs : H ∈ weylSupport X Y (fun H ↦ m H + 1)
  · exact A.exists_isGHomotopyOn_addClass O ⟨H, hs⟩ (hinj ⟨H, hs⟩ fun h ↦ hH (hsub₀ h)) h𝔉 hH hH'
      (hd ⟨H, hs⟩ fun h ↦ hH (hsub₀ h)) hh
  -- in the other cases there are no obstructions
  obtain ⟨q, hq, hY⟩ : ∃ q, MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1) ∧
      ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
        Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y) := by
    rcases finite_or_infinite (NormalizerQuotient H) with hf | hf
    · refine ⟨m H + 1, A.dim_le H hi hf, fun k hk y ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
      · exact A.connected H hi hf k hk' y
      · by_contra hn
        exact hs ⟨⟨hi, y, not_subsingleton_iff_nontrivial.1 hn⟩, hf⟩
    · exact A.infinite H hi hf
  exact exists_homotopy_addClass_of_isClosed hHc h𝔉 hH' hq (A.nonempty H hi) hY hh

/-- **Theorem 5.4(d), p. 106, classification.** Let `X` have finite orbit type and let (5.25) hold
for all `H` in `Φ(G, X, Y)`. Two `G`-maps `f₁, f₂ : X → Y` are `G`-homotopic if and only if
`(f₁^H)^* O_H = (f₂^H)^* O_H` for all `H` in `Φ(G, X, Y)`. -/
theorem isGHomotopic_iff (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite)
    (hinj : ∀ H : weylSupport X Y (fun H ↦ m H + 1),
      OrbitInjective K (isClosed_of_mem H) H.2.2 (A.dim_le H H.2.1.1 H.2.2) (O H))
    (f₁ f₂ : GMap G X Y) : IsGHomotopic G f₁.1 f₂.1 ↔
      ∀ H : weylSupport X Y (fun H ↦ m H + 1),
        integralPullback (f₁.fixed H.1) (m H + 1) (O H).generator =
          integralPullback (f₂.fixed H.1) (m H + 1) (O H).generator := by
  constructor
  · rintro ⟨F, hF, h0, h1⟩ H
    refine LinearMap.congr_fun (integralPullback_eq_of_homotopic ⟨?_⟩ _) _
    exact
      { toFun := fun p ↦ ⟨F (p.1, p.2), fun l ↦ (hF l p.1 p.2).symm.trans
          (congrArg (fun x ↦ F (p.1, x)) (p.2.2 l))⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun x ↦ Subtype.ext (h0 x)
        map_one_left := fun x ↦ Subtype.ext (h1 x) }
  · intro hd
    obtain ⟨F, hF, h0, h1, -⟩ := A.exists_isGHomotopyOn O hfin isClosedFamily_empty
      (fun H _ ↦ hinj H) (fun H _ ↦ hd H) (h₀ := fun p ↦ f₁.1 p.2)
      ⟨by fun_prop, fun g _ x _ ↦ f₁.2 g x, fun _ _ ↦ rfl, fun _ h ↦ absurd h (notMem_empty _)⟩
    exact ⟨F, hF, h0, h1⟩

/-- **Theorem 5.4(d), p. 106, the equivalence for one subgroup, relative to `X^{>H}`.** For `H` in
`Φ(G, X, Y)` the condition (5.25) holds if and only if any two `W(H)`-maps `f₁, f₂ : X^H → Y^H`
which agree on `X^{>H}` and satisfy `f₁^* O_H = f₂^* O_H` are `W(H)`-homotopic relative to
`X^{>H}`. -/
theorem orbitInjective_iff (H : weylSupport X Y (fun H ↦ m H + 1)) :
    OrbitInjective K (isClosed_of_mem H) H.2.2 (A.dim_le H H.2.1.1 H.2.2) (O H) ↔
      ∀ f₁ f₂ : C(MulAction.fixedPoints H.1 X, MulAction.fixedPoints H.1 Y),
        (∀ (w : NormalizerQuotient H.1) x, f₁ (w • x) = w • f₁ x) →
        (∀ (w : NormalizerQuotient H.1) x, f₂ (w • x) = w • f₂ x) →
        EqOn f₁ f₂ ((↑) ⁻¹' fixedAbove H.1 X) →
        integralPullback f₁ (m H + 1) (O H).generator =
          integralPullback f₂ (m H + 1) (O H).generator →
        EquivariantHomotopicRel (NormalizerQuotient H.1) f₁ f₂ ((↑) ⁻¹' fixedAbove H.1 X) := by
  have hHc := isClosed_of_mem H
  have := H.2.2
  have := discreteTopology_normalizerQuotient hHc
  have := A.nonempty H H.2.1.1
  obtain ⟨f, -⟩ := A.exists_extension isClosedFamily_empty
    (fun x ↦ (A.nonempty _ ⟨x, rfl⟩).some)
    (fun _ h ↦ absurd h (notMem_empty _)) fun _ _ h ↦ absurd h (notMem_empty _)
  exact (closedOrbitComplex K hHc).absoluteForgetClass_injective_iff_homotopicRel
    (univ_subset_closedOrbitComplex K hHc (A.dim_le H H.2.1.1 H.2.2)) (A.cyclicTarget H) (O H)
    (stabilizer_closedOrbitComplex H.1) ⟨f.fixed H.1, fixedPointsMap_smul f.1 f.2 H.1⟩

end CellExtensionAssumptions

end TopComb
