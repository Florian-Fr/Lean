module

public import TopComb.GCW.HopfTheoremLie.WeylPair
public import TopComb.EquivariantHopf.CircleTargets.FreePair
public import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The Hopf theorem for one orbit type of a compact Lie group

Let `X` be a `G`-complex for a compact Lie group `G`, `Y` a `G`-space and `H` a closed subgroup. If
`WH = NH/H` is finite, the Hopf theorem for free complexes over finite groups applies to the
relative `WH`-complex `(X^H, X^{>H})` and the `WH`-space `Y^H`, as in the proof of T. tom Dieck,
*Transformation Groups*, Theorem II(4.11), pp. 126–127. The hypotheses for one subgroup `H` and one
integer `q = n(H) ≥ 1` are collected in `TopComb.ClosedHopfOrbit`.

* `TopComb.ClosedHopfOrbit.degree_modEq`: `d(f₀^H) ≡ d(f₁^H)` modulo `|WH|` if `f₀` and `f₁` are
  `WH`-homotopic on `X^{>H}`;
* `TopComb.ClosedHopfOrbit.exists_weylMap`: if `dim X^{>H} < q`, all integers congruent to
  `d(f^H)` are degrees of `WH`-maps which agree with `f^H` on `X^{>H}`;
* `TopComb.ClosedHopfOrbit.exists_homotopy`: if `1 + dim X^{>H} < q` and `d(f₀^H) = d(f₁^H)`, a
  `G`-homotopy on `X(𝔉)` extends to `X(𝔉 ∪ (H))`;
* `TopComb.exists_homotopy_addClass_of_isClosed`: this holds without degrees and for every closed
  subgroup `H`, if the cells of type `G/H` have dimension at most `q` and `Y^H` is `q`-connected.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TauCeti Set Topology unitInterval

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [MulAction G X] [MulAction G Y] [TopologicalSpace X] [TopologicalSpace Y] [ContinuousSMul G X]
  [ContinuousSMul G Y]

/-- **tom Dieck II(4.10) for one closed subgroup `H`** with finite `WH` and `n(H) = q ≥ 1`, together
with orientations. The cells of type `G/H` have dimension at most `q`, the space `Y^H` is nonempty
and `(q - 1)`-connected with `π_q(Y^H) ≅ ℤ`, and `H^q(X^H; ℤ) ≅ ℤ` and `H^q(Y^H; ℤ) ≅ ℤ` are
isomorphic `WH`-modules. -/
structure ClosedHopfOrbit (K : RelGCWComplex.{0, 0} G (univ : Set X) ∅) (Y : Type) [MulAction G Y]
    [TopologicalSpace Y] [ContinuousSMul G Y] (H : Subgroup G) (q : ℕ) where
  isClosed : IsClosed (H : Set G)
  finite_weyl : Finite (NormalizerQuotient H)
  dim_le : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1)
  nonempty : Nonempty (MulAction.fixedPoints H Y)
  connected : ∀ k < q, ∀ y : MulAction.fixedPoints H Y,
    Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y)
  homotopy_equiv : ∀ m, q = m + 1 → ∀ y : MulAction.fixedPoints H Y,
    Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints H Y) y ≃* Multiplicative ℤ)
  /-- The orientation of `X^H`. -/
  source : CohomologyOrientation (MulAction.fixedPoints H X) q
  /-- The orientation of `Y^H`. -/
  target : CohomologyOrientation (MulAction.fixedPoints H Y) q
  behaviour : ∃ φ : integralCohomology (MulAction.fixedPoints H Y) q ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints H X) q,
    ∀ (w : NormalizerQuotient H) v,
      φ (integralPullback (translation (MulAction.fixedPoints H Y) w) q v) =
        integralPullback (translation (MulAction.fixedPoints H X) w) q (φ v)

variable {K : RelGCWComplex.{0, 0} G (univ : Set X) ∅} {H : Subgroup G} {q : ℕ}
  {𝔉 : Set (Subgroup G)} {f₀ f₁ : GMap G X Y}

/-- The degree `d(f^H)`. -/
def ClosedHopfOrbit.degree (P : ClosedHopfOrbit K Y H q) (f : GMap G X Y) : ℤ :=
  mapDegree P.source P.target (f.fixed H)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [ContinuousSMul G X] in
theorem fixedAbove_subset_isotropyIn (hH' : ∀ L, H < L → L ∈ 𝔉) :
    fixedAbove H X ⊆ isotropyIn (X := X) 𝔉 := fun _ hx ↦
  hH' _ (lt_of_le_of_ne (fun l hl ↦ hx.1 ⟨l, hl⟩) (Ne.symm hx.2))

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] [T2Space X]

namespace ClosedHopfOrbit

variable {m : ℕ}

/-- The hypotheses of the Hopf theorem for the relative `WH`-complex `(X^H, A^H)`, for a subcomplex
`A = X(𝔉)` which contains the points of `X^H` with isotropy group larger than `H`. -/
def cyclicPair (P : ClosedHopfOrbit K Y H (m + 1))
    (h𝔉 : IsClosedFamily 𝔉) (hH' : ∀ L, H < L → L ∈ 𝔉) :
    haveI := P.finite_weyl
    haveI := discreteTopology_normalizerQuotient P.isClosed
    CyclicPair ((K.isSubcomplex_of_isClosedFamily h𝔉).closedWeylRel P.isClosed)
      (MulAction.fixedPoints H Y) m :=
  haveI := P.finite_weyl
  haveI := discreteTopology_normalizerQuotient P.isClosed
  { dim_le := (K.isSubcomplex_of_isClosedFamily h𝔉).univ_subset_closedWeylRel P.isClosed
      (P.dim_le.trans (union_subset_union_left _ (fixedAbove_subset_isotropyIn hH')))
    free := fun u hu ↦ weyl_stabilizer_eq_bot hH' u hu
    nonempty := P.nonempty
    cyclic := have := P.nonempty
      .of_homotopy P.connected (P.homotopy_equiv m rfl)
    source := P.source
    target := P.target
    sign_eq := by
      obtain ⟨φ, hφ⟩ := P.behaviour
      exact orientationSign_eq_of_equivariant P.source P.target φ hφ }

/-- **Theorem II(4.11)(iii) for one subgroup.** -/
theorem degree_modEq (P : ClosedHopfOrbit K Y H q) (hq : 0 < q) (f₀ f₁ : GMap G X Y)
    (h : I × MulAction.fixedPoints H X → MulAction.fixedPoints H Y)
    (hc : ContinuousOn h (univ ×ˢ ((↑) ⁻¹' fixedAbove H X)))
    (hG : ∀ (w : NormalizerQuotient H) t, ∀ x : MulAction.fixedPoints H X,
      (x : X) ∈ fixedAbove H X → h (t, w • x) = w • h (t, x))
    (h0 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (0, x) = f₀.fixed H x)
    (h1 : ∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → h (1, x) = f₁.fixed H x) :
    P.degree f₀ ≡ P.degree f₁ [ZMOD Nat.card (NormalizerQuotient H)] := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have := P.finite_weyl
  have := discreteTopology_normalizerQuotient P.isClosed
  let := Fintype.ofFinite (NormalizerQuotient H)
  have hB : ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set (MulAction.fixedPoints H X)) =
      (↑) ⁻¹' fixedAbove H X := by
    rw [← isotropyIn_aboveFamily_inter P.isClosed]
    ext x
    exact ⟨fun h ↦ ⟨h, x.2⟩, fun h ↦ h.1⟩
  have hB' (x : MulAction.fixedPoints H X)
      (hx : x ∈ ((↑) ⁻¹' isotropyIn (X := X) (aboveFamily H) : Set _)) :
      (x : X) ∈ fixedAbove H X := hB.le hx
  rw [Nat.card_eq_fintype_card]
  exact (P.cyclicPair isClosedFamily_aboveFamily fun _ ↦ mem_aboveFamily_of_lt).degree_modEq
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) h (by rwa [hB])
    (fun w t x hx ↦ hG w t x (hB' x hx)) (fun x hx ↦ h0 x (hB' x hx)) fun x hx ↦ h1 x (hB' x hx)

/-- **Theorem II(4.11)(ii) for one subgroup**, on `X^H`: if `X^{>H}` has dimension less than `q`,
every integer congruent to `d(f^H)` modulo `|WH|` is the degree of a `WH`-map `X^H → Y^H` which
agrees with `f^H` on `X^{>H}`. -/
theorem exists_weylMap (P : ClosedHopfOrbit K Y H q) (hq : 0 < q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT q) (f : GMap G X Y) {d : ℤ}
    (hd : d ≡ P.degree f [ZMOD Nat.card (NormalizerQuotient H)]) :
    ∃ g : C(MulAction.fixedPoints H X, MulAction.fixedPoints H Y),
      (∀ (w : NormalizerQuotient H) x, g (w • x) = w • g x) ∧
      (∀ x : MulAction.fixedPoints H X, (x : X) ∈ fixedAbove H X → g x = f.fixed H x) ∧
      mapDegree P.source P.target g = d := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have := P.finite_weyl
  have := discreteTopology_normalizerQuotient P.isClosed
  let := Fintype.ofFinite (NormalizerQuotient H)
  have hA := K.isSubcomplex_of_isClosedFamily (isClosedFamily_aboveFamily (H := H))
  have he := isotropyIn_aboveFamily_inter (X := X) P.isClosed
  rw [Nat.card_eq_fintype_card] at hd
  obtain ⟨g, hg, hgf, hgd⟩ := (P.cyclicPair isClosedFamily_aboveFamily fun _ ↦
    mem_aboveFamily_of_lt).exists_degree_eq
      (hA.isZero_integralCohomology_of_isClosed P.isClosed (he.le.trans hdim) le_rfl (by omega))
      (fixedPointsMap_smul f.1 f.2 H) hd
  exact ⟨g, hg, fun x hx ↦ hgf x (he.ge hx).1, hgd⟩

/-- **The step of II(4.11)(iv)** for a subgroup in `φ(G, X, Y)`. If `1 + dim X^{>H} < q` and
`d(f₀^H) = d(f₁^H)`, a `G`-homotopy on `X(𝔉)` extends to one on `X(𝔉 ∪ (H))`. -/
theorem exists_homotopy (P : ClosedHopfOrbit K Y H q) (hq : 0 < q)
    (hdim : fixedAbove H X ⊆ K.skeletonLT (q - 1)) (h𝔉 : IsClosedFamily 𝔉) (hH : H ∉ 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉) (hd : P.degree f₀ = P.degree f₁) {h : I × X → Y}
    (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) : ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have := P.finite_weyl
  have := discreteTopology_normalizerQuotient P.isClosed
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  refine hh.exists_addClass_of_compact hA.isClosed (isClosed_fixedPoints_of_subgroup H) h𝔉 hH'
    fun h' hc hG h0 h1 ↦ ?_
  have hB : isotropyIn (X := X) 𝔉 ∩ MulAction.fixedPoints H X ⊆ K.skeletonLT m :=
    (isotropyIn_inter_fixedPoints hH hH').le.trans hdim
  have hz : IsZero (integralCohomology
      ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set (MulAction.fixedPoints H X)) m) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have : IsEmpty ((↑) ⁻¹' isotropyIn (X := X) 𝔉 : Set (MulAction.fixedPoints H X)) :=
        ⟨fun x ↦ by
          have h1 := hB ⟨x.2, x.1.2⟩
          rw [K.skeletonLT_zero] at h1
          exact h1⟩
      exact isZero_singularCohomology_of_isEmpty Fundamental.Z ℤ Fundamental.Z (TopCat.of _) 0
    · exact hA.isZero_integralCohomology_of_isClosed P.isClosed hB le_rfl hm
  exact (P.cyclicPair h𝔉 hH').exists_homotopy hz
    (fixedPointsMap_smul f₀.1 f₀.2 H) (fixedPointsMap_smul f₁.1 f₁.2 H) hd h' hc hG h0 h1

end ClosedHopfOrbit

/-- **The step without obstructions**, for every closed subgroup `H`: if the cells of type `G/H`
have dimension at most `q` and `πₖ(Y^H) = 0` for `k ≤ q`, every `G`-homotopy on `X(𝔉)` extends to
one on `X(𝔉 ∪ (H))`. -/
theorem exists_homotopy_addClass_of_isClosed (hHc : IsClosed (H : Set G)) (h𝔉 : IsClosedFamily 𝔉)
    (hH' : ∀ L, H < L → L ∈ 𝔉)
    (hdim : MulAction.fixedPoints H X ⊆ fixedAbove H X ∪ K.skeletonLT (q + 1))
    (hne : Nonempty (MulAction.fixedPoints H Y))
    (hY : ∀ k < q + 1, ∀ y : MulAction.fixedPoints H Y,
      Subsingleton (HomotopyGroup (Fin k) (MulAction.fixedPoints H Y) y))
    {h : I × X → Y} (hh : IsGHomotopyOn f₀ f₁ 𝔉 h) :
    ∃ h', IsGHomotopyOn f₀ f₁ (addClass 𝔉 H) h' ∧
      ∀ t, ∀ x ∈ isotropyIn (X := X) 𝔉, h' (t, x) = h (t, x) := by
  have hA := K.isSubcomplex_of_isClosedFamily h𝔉
  exact hh.exists_addClass_of_compact hA.isClosed (isClosed_fixedPoints_of_subgroup H) h𝔉 hH'
    fun h' hc hG h0 h1 ↦ RelGCWComplex.exists_homotopy_of_connected
      (hA.univ_subset_closedWeylRel hHc
        (hdim.trans (union_subset_union_left _ (fixedAbove_subset_isotropyIn hH'))))
      (fun u hu ↦ weyl_stabilizer_eq_bot hH' u hu) hY (fixedPointsMap_smul f₀.1 f₀.2 H)
      (fixedPointsMap_smul f₁.1 f₁.2 H) h' hc hG h0 h1

end TopComb
