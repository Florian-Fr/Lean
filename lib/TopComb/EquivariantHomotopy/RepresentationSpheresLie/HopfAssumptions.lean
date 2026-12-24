module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CohomologyDegree
public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.WeylRepresentation
public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.InvariantGluing
public import TopComb.GCW.HopfTheoremLie.Classification

/-!
# The assumptions of the equivariant Hopf theorem for maps `S^V → Y`, and the steps of its proof

Let `G` be a compact Lie group, `V` a finite-dimensional real representation and `Y` a `G`-space.
T. tom Dieck, *Transformation Groups*, II (4.10), p. 126, makes assumptions on a `G`-complex `X`,
the space `Y` and integers `n(K)`. For `X = S^V` and `n(K) = dim V^K` the assumptions on `X` hold,
and there remain those on `Y` and on the action of `WK` on the cohomology groups.

* `TopComb.SphereHopfAssumptions`: the assumptions on `Y`.
* `TopComb.HasCodimGap`: the condition that the points of `(S^V)^K` which lie in a given union of
  linear subspheres or have an isotropy group larger than `K` form a subspace of codimension at
  least `c`. In (4.11) this occurs for `c = 1` in (ii) and for `c = 2` in (iv).
* `TopComb.SphereHopfAssumptions.degree_modEq_fixedPoints`, `exists_weylMap` and
  `exists_weylHomotopy`: the steps (4.11)(iii), (ii) and (iv), pp. 126–127, for one subgroup `K`
  with finite `WK`. They follow from the Hopf theorem for the finite group `WK` and the relative
  complex of `TopComb.exists_weylComplex_onePoint`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology Module OnePoint TauCeti unitInterval

namespace TopComb

open TopologicalSpace (IsConnBelow)

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-! ### Codimension -/

/-- The points of `(S^V)^K` which lie in `A` or have an isotropy group larger than `K` do not exist,
or they have codimension at least `c` in `(S^V)^K`: this holds for the point `∞`, the spaces
`F ∩ V^K` for `F ∈ 𝒮` and the spaces `V^L` for the isotropy groups `L > K`. Here `𝒮` is a set of
linear subspaces with union `A ∩ V`. -/
def HasCodimGap (A : Set (OnePoint V)) (𝒮 : Set (Submodule ℝ V)) (K : Subgroup G) (c : ℕ) :
    Prop :=
  fixedSphereSingularPart K A = ∅ ∨ c ≤ sphereFixedDim G V K ∧
    (∀ F ∈ 𝒮, finrank ℝ (F ⊓ repFixed V K : Submodule ℝ V) + c ≤ sphereFixedDim G V K) ∧
    ∀ v ∈ repFixed V K, MulAction.stabilizer G v ≠ K →
      sphereFixedDim G V (MulAction.stabilizer G v) + c ≤ sphereFixedDim G V K

/-- If `K` is the isotropy group of a point `v ∈ V` outside `A` and `V^K ≠ 0`, the codimension is at
least `1`. -/
theorem hasCodimGap_one [FiniteDimensional ℝ V] {A : Set (OnePoint V)} {𝒮 : Set (Submodule ℝ V)}
    (h𝒮 : IsSubspaceArrangement A 𝒮) {v : V} (hvA : (v : OnePoint V) ∉ A) {K : Subgroup G}
    (hv : MulAction.stabilizer G v = K) (hK : 0 < sphereFixedDim G V K) :
    HasCodimGap A 𝒮 K 1 := by
  have hvK : v ∈ repFixed V K := fun k hk ↦ hv.ge hk
  refine .inr ⟨hK, fun F hF ↦ ?_, fun w hw hw' ↦ ?_⟩
  · refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right fun h ↦ hvA ?_)
    exact (h𝒮.coe_mem_iff v).2 ⟨F, hF, (h.ge hvK).1⟩
  · refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (repFixed_anti fun k hk ↦ hw k hk)
      fun h ↦ hw' (le_antisymm (fun g hg ↦ ?_) fun k hk ↦ hw k hk))
    exact hv.le (h.ge hvK g hg)

/-- The vanishing of the cohomology of the points in `A` or with isotropy group larger than `K`. -/
theorem HasCodimGap.isZero_integralCohomology {A : Set (OnePoint V)}
    {𝒮 : Set (Submodule ℝ V)} {K : Subgroup G} {c q : ℕ} (hgap : HasCodimGap A 𝒮 K c)
    (hq : q + c = sphereFixedDim G V K + 1)
    (h : ∀ q, 0 < q → (∀ F ∈ 𝒮, finrank ℝ (F ⊓ repFixed V K : Submodule ℝ V) < q) →
      (∀ v ∈ repFixed V K, MulAction.stabilizer G v ≠ K →
        finrank ℝ (repFixed V (MulAction.stabilizer G v)) < q) →
      IsZero (integralCohomology (fixedSphereSingularPart K A) q)) :
    IsZero (integralCohomology (fixedSphereSingularPart K A) q) := by
  rcases hgap with h' | ⟨h1, h2, h3⟩
  · have : IsEmpty (fixedSphereSingularPart K A) := isEmpty_coe_sort.2 h'
    exact isZero_singularCohomology_of_isEmpty Fundamental.Z ℤ Fundamental.Z (TopCat.of _) q
  · refine h q (by omega) (fun F hF ↦ ?_) fun v hv hv' ↦ ?_
    · have := h2 F hF
      omega
    · have := h3 v hv hv'
      change sphereFixedDim G V _ < q
      omega

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] in
/-- Each isotropy group of `S^V` is the isotropy group of a vector. -/
theorem exists_stabilizer_eq_of_mem_isotropyTypes {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) : ∃ v : V, MulAction.stabilizer G v = K := by
  obtain ⟨x, rfl⟩ := hK
  cases x with
  | infty =>
    refine ⟨0, (eq_top_iff.2 fun g _ ↦ smul_zero g).trans (stabilizer_onePoint_infty (G := G)).symm⟩
  | coe v => exact ⟨v, (stabilizer_onePoint_coe v).symm⟩

/-- Conjugate subgroups have fixed spaces of the same dimension. -/
theorem sphereFixedDim_mapConjSubgroup (g : G) (K : Subgroup G) :
    sphereFixedDim G V (mapConjSubgroup g K) = sphereFixedDim G V K :=
  (repFixedConj (V := V) g fun _ ↦
    (Subgroup.mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).symm).finrank_eq.symm

/-! ### The assumptions -/

/-- For a real vector space `W` of dimension `n > 0` the group `Hⁿ(S^W; ℤ)` is infinite cyclic. -/
theorem nonempty_orientation_onePoint_of_pos {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hW : 0 < finrank ℝ W) :
    Nonempty (CohomologyOrientation (OnePoint W) (finrank ℝ W)) := by
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ W = m + 1 := ⟨finrank ℝ W - 1, by omega⟩
  let e : TopCat.sphere.{0} (m + 1) ≃ₜ OnePoint W :=
    Homeomorph.ulift.trans (onePointEquivSphereOfFinrankEq (ι := Fin (m + 2)) (V := W)
      (by rw [hm, Fintype.card_fin])).symm
  rw [hm]
  exact (HomotopySphere.nonempty_sphere_cohomologyOrientation m).map fun o ↦ o.congr e

/-- `H^n((S^V)^K; ℤ) ≅ ℤ` for `n = dim V^K > 0`. -/
theorem nonempty_orientation_fixedPoints_of_pos [FiniteDimensional ℝ V] {K : Subgroup G}
    (hK : 0 < sphereFixedDim G V K) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints K (OnePoint V))
      (sphereFixedDim G V K)) :=
  (nonempty_orientation_onePoint_of_pos (W := repFixed V K) hK).map fun o ↦
    o.congr (onePointFixedHomeomorph K)

variable [FiniteDimensional ℝ V] {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G Y]
  [ContinuousSMul G V]

omit [NormedSpace ℝ V] [SMulCommClass G ℝ V] [FiniteDimensional ℝ V] in
/-- The isotropy groups of `S^V` are closed. -/
theorem isClosed_of_mem_isotropyTypes {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) : IsClosed (K : Set G) := by
  obtain ⟨x, hx⟩ := hK
  exact hx ▸ isClosed_stabilizer_of_continuousSMul x

variable (G V Y) in
/-- **The assumptions II(4.10) for maps `S^V → Y`.** For the isotropy groups `K` of `S^V` the space
`Y^K` is nonempty and `(dim V^K - 1)`-connected. For the isotropy groups `K` with `WK` finite and
`n = dim V^K > 0` for which `πₙ(Y^K) ≠ 0`, the group `πₙ(Y^K)` is infinite cyclic, and `WK` acts by
the same signs on `Hⁿ((S^V)^K; ℤ)` and on `Hⁿ(Y^K; ℤ)`. -/
structure SphereHopfAssumptions : Prop where
  connected : ∀ K ∈ isotropyTypes G (OnePoint V),
    IsConnBelow (sphereFixedDim G V K) (MulAction.fixedPoints K Y)
  homotopy_equiv : ∀ K ∈ degreeSupport (OnePoint V) Y (sphereFixedDim G V), ∀ m,
    sphereFixedDim G V K = m + 1 → ∀ y : MulAction.fixedPoints K Y,
      Nonempty (HomotopyGroup (Fin (m + 1)) (MulAction.fixedPoints K Y) y ≃* Multiplicative ℤ)
  behaviour : ∀ K ∈ degreeSupport (OnePoint V) Y (sphereFixedDim G V),
    ∃ φ : integralCohomology (MulAction.fixedPoints K Y) (sphereFixedDim G V K) ≃ₗ[ℤ]
      integralCohomology (MulAction.fixedPoints K (OnePoint V)) (sphereFixedDim G V K),
    ∀ (w : NormalizerQuotient K) u,
      φ (integralPullback (translation (MulAction.fixedPoints K Y) w) (sphereFixedDim G V K) u) =
        integralPullback (translation (MulAction.fixedPoints K (OnePoint V)) w)
          (sphereFixedDim G V K) (φ u)

namespace SphereHopfAssumptions

variable (P : SphereHopfAssumptions G V Y)

include P in
omit [FiniteDimensional ℝ V] in
/-- The assumptions on `Y` imply `Hⁿ(Y^K; ℤ) ≅ ℤ`, `n = dim V^K`, for the groups `K` in question. -/
theorem nonempty_target {K : Subgroup G}
    (hK : K ∈ degreeSupport (OnePoint V) Y (sphereFixedDim G V)) :
    Nonempty (CohomologyOrientation (MulAction.fixedPoints K Y) (sphereFixedDim G V K)) := by
  have hc := P.connected K hK.1.1.1
  have he := P.homotopy_equiv K hK
  have hp := hK.2
  have := hc.1
  generalize sphereFixedDim G V K = q at hp hc he ⊢
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact (CyclicTarget.of_homotopy (fun k hk y ↦ hc.2 y k hk)
    (he m rfl)).nonempty_cohomologyOrientation

include P in
/-- Orientations exist for all groups `K` for which degrees are defined. -/
theorem nonempty_orientation : Nonempty (HopfOrientationOn
    (degreeSupport (OnePoint V) Y (sphereFixedDim G V)) (OnePoint V) Y (sphereFixedDim G V)) :=
  ⟨⟨fun _ hK ↦ (nonempty_orientation_fixedPoints_of_pos hK.2).some,
    fun _ hK ↦ (P.nonempty_target hK).some⟩⟩

variable {A : Set (OnePoint V)} {𝒮 : Set (Submodule ℝ V)} {K : Subgroup G}

/-- The hypotheses of the Hopf theorem for the finite group `WK` and a relative `WK`-complex
`((S^V)^K, D)` with free cells of dimension at most `dim V^K`, where `D` contains the points with
isotropy group larger than `K`. -/
def cyclicPair (O : HopfOrientationOn (degreeSupport (OnePoint V) Y (sphereFixedDim G V))
      (OnePoint V) Y (sphereFixedDim G V))
    (hK : K ∈ degreeSupport (OnePoint V) Y (sphereFixedDim G V)) {m : ℕ}
    (hm : sphereFixedDim G V K = m + 1) {D : Set (MulAction.fixedPoints K (OnePoint V))}
    (C : RelGCWComplex.{0, 0} (NormalizerQuotient K)
      (univ : Set (MulAction.fixedPoints K (OnePoint V))) D)
    (hC : univ ⊆ C.skeletonLT (finrank ℝ (repFixed V K) + 1))
    (hfree : ∀ y ∉ D, MulAction.stabilizer (NormalizerQuotient K) y = ⊥) :
    CyclicPair C (MulAction.fixedPoints K Y) m where
  dim_le := by rwa [show finrank ℝ (repFixed V K) = m + 1 from hm] at hC
  free := hfree
  nonempty := (P.connected K hK.1.1.1).1
  cyclic := by
    have h1 := P.connected K hK.1.1.1
    have := h1.1
    exact .of_homotopy (fun k hk y ↦ h1.2 y k (hk.trans_eq hm.symm)) (P.homotopy_equiv K hK m hm)
  source := hm ▸ O.source K hK
  target := hm ▸ O.target K hK
  sign_eq := by
    obtain ⟨φ, hφ⟩ := P.behaviour K hK
    have h1 := orientationSign_eq_of_equivariant (O.source K hK) (O.target K hK) φ hφ
    generalize O.source K hK = s at h1 ⊢
    generalize O.target K hK = t at h1 ⊢
    generalize sphereFixedDim G V K = q at hm s t h1 ⊢
    subst hm
    exact h1

omit [FiniteDimensional ℝ V] in
/-- The degree in the sense of the relative complex is the degree for the chosen orientations. -/
theorem cyclicPair_degree (O : HopfOrientationOn
      (degreeSupport (OnePoint V) Y (sphereFixedDim G V)) (OnePoint V) Y (sphereFixedDim G V))
    (hK : K ∈ degreeSupport (OnePoint V) Y (sphereFixedDim G V)) {m : ℕ}
    (hm : sphereFixedDim G V K = m + 1) {D : Set (MulAction.fixedPoints K (OnePoint V))}
    (C : RelGCWComplex.{0, 0} (NormalizerQuotient K)
      (univ : Set (MulAction.fixedPoints K (OnePoint V))) D)
    (hC : univ ⊆ C.skeletonLT (finrank ℝ (repFixed V K) + 1))
    (hfree : ∀ y ∉ D, MulAction.stabilizer (NormalizerQuotient K) y = ⊥)
    (f : C(MulAction.fixedPoints K (OnePoint V), MulAction.fixedPoints K Y)) :
    (P.cyclicPair O hK hm C hC hfree).degree f = mapDegree (O.source K hK) (O.target K hK) f := by
  change mapDegree (hm ▸ O.source K hK) (hm ▸ O.target K hK) f = _
  generalize O.source K hK = s
  generalize O.target K hK = t
  generalize sphereFixedDim G V K = q at hm s t ⊢
  subst hm
  rfl

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hA : IsClosed A)
  (hAG : ∀ (g : G), ∀ x ∈ A, g • x ∈ A) (h𝒮 : IsSubspaceArrangement A 𝒮)
  (O : HopfOrientationOn (degreeSupport (OnePoint V) Y (sphereFixedDim G V))
      (OnePoint V) Y (sphereFixedDim G V))

include P hG hA hAG h𝒮

/-- **Theorem II(4.11)(iii) for one subgroup `K`.** If the restrictions of the maps `f₀^K` and
`f₁^K` to the points in `A` and the points with isotropy group larger than `K` are homotopic as
`WK`-maps, then `d(f₀^K) ≡ d(f₁^K)` modulo `|WK|`. -/
theorem degree_modEq_fixedPoints (K : degreeSupport (OnePoint V) Y (sphereFixedDim G V))
    (f₀ f₁ : GMap G (OnePoint V) Y)
    (h : I × MulAction.fixedPoints K.1 (OnePoint V) → MulAction.fixedPoints K.1 Y)
    (hc : ContinuousOn h (univ ×ˢ fixedSphereSingularPart K.1 A))
    (hh : ∀ (w : NormalizerQuotient K.1) t, ∀ x ∈ fixedSphereSingularPart K.1 A,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedSphereSingularPart K.1 A, h (0, x) = f₀.fixed K.1 x)
    (h1 : ∀ x ∈ fixedSphereSingularPart K.1 A, h (1, x) = f₁.fixed K.1 x) :
    O.degree f₀ K ≡ O.degree f₁ K [ZMOD Nat.card (NormalizerQuotient K.1)] := by
  have hW : Finite (NormalizerQuotient K.1) := K.2.1.2
  have hKc := isClosed_of_mem_isotropyTypes K.2.1.1.1
  have := discreteTopology_normalizerQuotient hKc
  let := Fintype.ofFinite (NormalizerQuotient K.1)
  obtain ⟨m, hm⟩ : ∃ m, sphereFixedDim G V K.1 = m + 1 := ⟨_, (Nat.sub_add_cancel K.2.2).symm⟩
  obtain ⟨C, -, hC1, hC2, -⟩ := exists_weylComplex_onePoint hG hKc hW hA hAG h𝒮
  have h2 := (P.cyclicPair O K.2 hm C hC1 hC2).degree_modEq (fixedPointsMap_smul f₀.1 f₀.2 K.1)
    (fixedPointsMap_smul f₁.1 f₁.2 K.1) h hc hh h0 h1
  rw [P.cyclicPair_degree, P.cyclicPair_degree, ← Nat.card_eq_fintype_card] at h2
  exact h2

/-- **Theorem II(4.11)(ii) for one subgroup `K`.** If the points in `A` and the points with isotropy
group larger than `K` have codimension at least `1`, each integer congruent to `d(f^K)` modulo
`|WK|` is the degree of a `WK`-map which agrees with `f^K` on these points. -/
theorem exists_weylMap (K : degreeSupport (OnePoint V) Y (sphereFixedDim G V))
    (hgap : HasCodimGap A 𝒮 K.1 1) (f : GMap G (OnePoint V) Y) {d : ℤ}
    (hd : d ≡ O.degree f K [ZMOD Nat.card (NormalizerQuotient K.1)]) :
    ∃ g : C(MulAction.fixedPoints K.1 (OnePoint V), MulAction.fixedPoints K.1 Y),
      (∀ (w : NormalizerQuotient K.1) x, g (w • x) = w • g x) ∧
      (∀ x ∈ fixedSphereSingularPart K.1 A, g x = f.fixed K.1 x) ∧
      mapDegree (O.source K.1 K.2) (O.target K.1 K.2) g = d := by
  have hW : Finite (NormalizerQuotient K.1) := K.2.1.2
  have hKc := isClosed_of_mem_isotropyTypes K.2.1.1.1
  have := discreteTopology_normalizerQuotient hKc
  let := Fintype.ofFinite (NormalizerQuotient K.1)
  obtain ⟨m, hm⟩ : ∃ m, sphereFixedDim G V K.1 = m + 1 := ⟨_, (Nat.sub_add_cancel K.2.2).symm⟩
  obtain ⟨C, -, hC1, hC2, hC3⟩ := exists_weylComplex_onePoint hG hKc hW hA hAG h𝒮
  obtain ⟨g, hg, hgf, hgd⟩ := (P.cyclicPair O K.2 hm C hC1 hC2).exists_degree_eq
    (hgap.isZero_integralCohomology (by omega) hC3) (fixedPointsMap_smul f.1 f.2 K.1)
    (d := d) (by
      rw [P.cyclicPair_degree, ← Nat.card_eq_fintype_card]
      exact hd)
  exact ⟨g, hg, hgf, (P.cyclicPair_degree O K.2 hm C hC1 hC2 g).symm.trans hgd⟩

/-- **The step of II(4.11)(iv) for one subgroup `K`** with finite `WK`. If `πₙ(Y^K) ≠ 0` for
`n = dim V^K`, suppose `n > 0` and `d(f₀^K) = d(f₁^K)`, and that the points in `A` and the points
with isotropy group larger than `K` have codimension at least `2`. Then each `WK`-homotopy on these
points between the restrictions of `f₀^K` and `f₁^K` extends to `(S^V)^K`. -/
theorem exists_weylHomotopy {K : Subgroup G} (hK : K ∈ isotropyTypes G (OnePoint V))
    (hW : Finite (NormalizerQuotient K)) (f₀ f₁ : GMap G (OnePoint V) Y)
    (hdim : ∀ hs : K ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V),
      ∃ h0 : 0 < sphereFixedDim G V K, HasCodimGap A 𝒮 K 2 ∧
        O.degree f₀ ⟨K, hs, h0⟩ = O.degree f₁ ⟨K, hs, h0⟩)
    (h : I × MulAction.fixedPoints K (OnePoint V) → MulAction.fixedPoints K Y)
    (hc : ContinuousOn h (univ ×ˢ fixedSphereSingularPart K A))
    (hh : ∀ (w : NormalizerQuotient K) t, ∀ x ∈ fixedSphereSingularPart K A,
      h (t, w • x) = w • h (t, x))
    (h0 : ∀ x ∈ fixedSphereSingularPart K A, h (0, x) = f₀.fixed K x)
    (h1 : ∀ x ∈ fixedSphereSingularPart K A, h (1, x) = f₁.fixed K x) :
    ∃ F : C(I × MulAction.fixedPoints K (OnePoint V), MulAction.fixedPoints K Y),
      (∀ (w : NormalizerQuotient K) t x, F (t, w • x) = w • F (t, x)) ∧
      (∀ x, F (0, x) = f₀.fixed K x) ∧ (∀ x, F (1, x) = f₁.fixed K x) ∧
      ∀ t, ∀ x ∈ fixedSphereSingularPart K A, F (t, x) = h (t, x) := by
  have hKc := isClosed_of_mem_isotropyTypes hK
  have := discreteTopology_normalizerQuotient hKc
  obtain ⟨C, -, hC1, hC2, hC3⟩ := exists_weylComplex_onePoint hG hKc hW hA hAG h𝒮
  have hY := P.connected K hK
  by_cases hs : K ∈ weylSupport (OnePoint V) Y (sphereFixedDim G V)
  · obtain ⟨hp, hgap, hd⟩ := hdim hs
    obtain ⟨m, hm⟩ : ∃ m, sphereFixedDim G V K = m + 1 := ⟨_, (Nat.sub_add_cancel hp).symm⟩
    refine (P.cyclicPair O ⟨hs, hp⟩ hm C hC1 hC2).exists_homotopy
      (hgap.isZero_integralCohomology (by omega) hC3) (fixedPointsMap_smul f₀.1 f₀.2 K)
      (fixedPointsMap_smul f₁.1 f₁.2 K) ?_ h hc hh h0 h1
    exact (P.cyclicPair_degree O _ hm C hC1 hC2 _).trans
      (hd.trans (P.cyclicPair_degree O _ hm C hC1 hC2 _).symm)
  · have := hY.1
    refine RelGCWComplex.exists_homotopy_of_connected hC1 hC2 (fun k hk y ↦ ?_)
      (fixedPointsMap_smul f₀.1 f₀.2 K) (fixedPointsMap_smul f₁.1 f₁.2 K) h hc hh h0 h1
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · exact hY.2 y k hk'
    · by_contra hn
      exact hs ⟨⟨hK, y, not_subsingleton_iff_nontrivial.1 hn⟩, hW⟩

end SphereHopfAssumptions

end TopComb
