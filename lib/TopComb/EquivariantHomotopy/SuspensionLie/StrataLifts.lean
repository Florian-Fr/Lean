module

public import TopComb.EquivariantRetracts.StrataExtension.SphereExtension
public import TopComb.EquivariantHomotopy.SuspensionLie.StratumLifts

/-!
# Homotopy extension and lifting controlled by the dimension of the orbit spaces of the strata

Let `G` be a compact Lie group, `(M, A)` a pair of compact `G`-ENRs and `f : Y → Z` a `G`-map. For a
subgroup `K` let `M_(K)` be the set of points of orbit type `G/K`.

* `TopComb.HasExtensionLifting C D f`: the equivariant homotopy extension and lifting property of a
  pair `(C, D)` for `f`, the conclusion of T. tom Dieck, *Transformation Groups*, II (2.5): a
  homotopy on `C × 0 ∪ D × I` in `Z` and a lift to `Y` of its end on `D` extend to a homotopy on
  `C × I` and a lift of its end.
* `TopComb.RelGCWComplex.hasExtensionLifting`: relative `G`-complexes have the property if `f^K` has
  the disk lifting property in dimension `n` for each `n`-cell of type `G/K`.
* `TopComb.IsGENR.exists_lift_of_fibration`: equivariant lifts along a `G`-fibration `p : E → Z`
  extend from `A` to `M` if for each isotropy group `K` of a point of `M ∖ A` there is `n` with
  `dim (M_(K) ∖ A)/G ≤ n` such that `p^K` has the strict disk lifting property in dimensions `≤ n`.
* `TopComb.IsGENR.hasExtensionLifting`: the pair `(M, A)` has the homotopy extension and lifting
  property for `f` if for these `K` and `n` the map `f^K : Y^K → Z^K` has the disk lifting property
  in dimensions `≤ n`, for example if `f^K` is `n`-connected.
* `TopComb.hasExtensionLifting_onePoint`: the case `M = S^V`, with `n = dim V^K - dim WK`.

The last three statements replace II (2.5) for spaces without the structure of a `G`-complex. There
is no local condition on `Y` and `Z`. For `Z` a point they are the statements of
`TopComb.EquivariantRetracts.StrataExtension.Extension`.
-/

@[expose] public section

open Set Topology MulAction TopologicalSpace Module
open scoped OnePoint

local notation "I" => unitInterval

namespace TopComb

universe u v

/-! ### The homotopy extension and lifting property -/

section Definition

variable {G : Type*} [Group G] {X : Type*} [TopologicalSpace X] [MulAction G X]
  {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G Y] [MulAction G Z]

variable (G) in
/-- **The equivariant homotopy extension and lifting property** of a pair `(C, D)` of subsets of a
`G`-space for a map `f : Y → Z`: a `G`-homotopy `h` on `C × 0 ∪ D × I` with values in `Z` and a
`G`-map `κ : D → Y` with `f ∘ κ = h(1, ·)` extend to a `G`-homotopy `H` on `C × I` and a `G`-map
`L : C → Y` with `f ∘ L = H(1, ·)`. (Homotopies are parametrized as `I × X`.) -/
def HasExtensionLifting (C D : Set X) (f : C(Y, Z)) : Prop :=
  ∀ h : I × X → Z, ContinuousOn h ({0} ×ˢ C ∪ univ ×ˢ D) →
    (∀ (g : G) t x, (t, x) ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)) →
      h (t, g • x) = g • h (t, x)) →
    ∀ κ : X → Y, ContinuousOn κ D → (∀ (g : G), ∀ a ∈ D, κ (g • a) = g • κ a) →
      (∀ a ∈ D, f (κ a) = h (1, a)) →
      ∃ H : I × X → Z, ∃ L : X → Y, ContinuousOn H (univ ×ˢ C) ∧
        (∀ (g : G) t, ∀ x ∈ C, H (t, g • x) = g • H (t, x)) ∧
        (∀ p ∈ ({0} ×ˢ C ∪ univ ×ˢ D : Set (I × X)), H p = h p) ∧
        ContinuousOn L C ∧ (∀ (g : G), ∀ x ∈ C, L (g • x) = g • L x) ∧ (∀ a ∈ D, L a = κ a) ∧
        ∀ x ∈ C, f (L x) = H (1, x)

/-- A relative `G`-complex `(C, D)` has the homotopy extension and lifting property for a `G`-map
`f` if for each `n`-cell of type `G/K` the map `f^K` has the disk lifting property in dimension
`n`. -/
theorem RelGCWComplex.hasExtensionLifting {G : Type v} [Group G] [TopologicalSpace G] {X : Type u}
    [TopologicalSpace X] [MulAction G X] [MulAction G Y] [MulAction G Z] [ContinuousSMul G X]
    [ContinuousSMul G Y] [ContinuousSMul G Z] {C D : Set X} (K : RelGCWComplex G C D) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ n (j : K.cell n), HasDiskLifting (fixedSetMap f hfG (K.isotropy n j)) n) :
    HasExtensionLifting G C D f := by
  intro h hh hhG κ hκ hκG hfκ
  obtain ⟨H, L, h1, h2, h3, h4, h5, h6, -, h8⟩ := K.exists_extend_lift f hfG (S := fun _ ↦ univ)
    (fun _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ mem_univ _) (fun n j ↦ by
      rw [fixedRestrict_univ]
      exact (hf n j).homeomorph_comp _ _)
    h hh hhG κ hκ hκG (fun _ _ ↦ mem_univ _) hfκ
  exact ⟨H, L, h1, h2, h3, h4, h5, h6, h8⟩

end Definition

/-! ### Lifts along fibrations -/

section Fibration

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] {M : Type v}
  [TopologicalSpace M] [CompactSpace M] [MulAction G M]
  {E Z : Type*} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] {p : EquivariantMap G E Z}

/-- **Extension of lifts over one more orbit type.** Let `M` be a compact `G`-ENR and `B' ⊆ B`
closed invariant subspaces which are `G`-ENRs, such that all points of `B ∖ B'` have type `G/K` and
`dim (B ∖ B')/G ≤ n`. Let `p : E → Z` be a `G`-map with an equivariant lifting function such that
`p^K` has the strict disk lifting property in dimensions at most `n`. Then every equivariant lift
on `B'` of an equivariant map `b : M → Z` extends to an equivariant lift on `B`. -/
theorem IsGENR.exists_lift_step (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {Λ : EquivariantMap G (mappingPathSub p) C(I, E)}
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t)
    (hM : IsGENR G M) {B' B : SubMulAction G M} (hB'B : B' ≤ B) (hB' : IsClosed (B' : Set M))
    (hB : IsClosed (B : Set M)) (hB'G : IsGENR G B') (hBG : IsGENR G B) {K : Subgroup G}
    (htype : ∀ x ∈ B, x ∉ B' → orbitTypeOf G x = OrbitType.mk K) {n : ℕ}
    (hn : HasCoveringDimLE (Quotient.mk (orbitRel G M) '' ((B : Set M) \ B') :
      Set (orbitRel.Quotient G M)) n)
    (hpK : ∀ q ≤ n, HasStrictDiskLifting (fixedSetMap p.toContinuousMap p.map_smul K) q)
    (b : C(M, Z)) (hbG : ∀ (g : G) x, b (g • x) = g • b x) {f : M → E} (hf : ContinuousOn f B')
    (hfG : ∀ (g : G), ∀ x ∈ B', f (g • x) = g • f x) (hfb : ∀ x ∈ B', p (f x) = b x) :
    ∃ F : M → E, ContinuousOn F B ∧ (∀ (g : G), ∀ x ∈ B, F (g • x) = g • F x) ∧ EqOn F f B' ∧
      ∀ x ∈ B, p (F x) = b x := by
  classical
  have := hG.isTopologicalGroup
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  let A : SubMulAction G B := ⟨{x | (x : M) ∈ B'}, fun g x hx ↦ B'.smul_mem g hx⟩
  have hAG : IsGENR G A := hB'G.of_homeomorph
    { toFun := fun x ↦ ⟨⟨x, hB'B x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } fun _ _ ↦ rfl
  have hdim : HasCoveringDimLE (Quotient.mk (orbitRel G B) '' (A : Set B)ᶜ :
      Set (orbitRel.Quotient G B)) n :=
    hasCoveringDimLE_image_orbit_subtype B hn fun x hx ↦ ⟨x.2, hx⟩
  obtain ⟨F, hFG, hFf, hFb⟩ := hBG.exists_lift_of_oneType hG hΛ A
    (hB'.preimage continuous_subtype_val) hAG (K := K)
    (fun x hx ↦ (congrArg OrbitType.mk (SubMulAction.stabilizer_of_subMul x)).trans
      (htype x x.2 hx)) hdim hpK ⟨fun x ↦ b x, by fun_prop⟩ (fun g x ↦ hbG g x) (f := fun x ↦ f x)
    (hf.comp continuous_subtype_val.continuousOn fun x hx ↦ hx) (fun g x hx ↦ hfG g x hx)
    fun x hx ↦ hfb x hx
  let F' : M → E := fun x ↦ if h : x ∈ B then F ⟨x, h⟩ else f x
  have hF' : ∀ x (hx : x ∈ B), F' x = F ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  refine ⟨F', ?_, fun g x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun x ↦ (hF' x x.2).symm
  · rw [hF' _ (B.smul_mem g hx), hF' x hx]
    exact hFG g ⟨x, hx⟩
  · rw [hF' x (hB'B hx)]
    exact hFf (x := ⟨x, hB'B hx⟩) hx
  · rw [hF' x hx]
    exact hFb ⟨x, hx⟩

/-- **Extension of equivariant lifts controlled by the dimension of orbit spaces.** Let `G` be a
compact Lie group, `M` a compact `G`-ENR, `A` a closed invariant subspace which is a `G`-ENR, and
`p : E → Z` a `G`-map with an equivariant lifting function, that is, a `G`-fibration. For each
isotropy group `K` of a point of `M ∖ A` let there be `n` with `dim (M_(K) ∖ A)/G ≤ n` such that
`p^K : E^K → Z^K` has the strict disk lifting property in dimensions at most `n`. Then every
equivariant lift on `A` of an equivariant map `b : M → Z` extends to an equivariant lift on `M`.
Compare T. tom Dieck, *Transformation Groups*, II (2.5), for `G`-complexes. -/
theorem IsGENR.exists_lift_of_fibration (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {Λ : EquivariantMap G (mappingPathSub p) C(I, E)}
    (hΛ : ∀ z, Λ z 0 = z.1.1 ∧ ∀ t, p (Λ z t) = z.1.2 t)
    (hM : IsGENR G M) {A : SubMulAction G M} (hA : IsClosed (A : Set M)) (hAG : IsGENR G A)
    (hp : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G M)) n ∧
      ∀ q ≤ n, HasStrictDiskLifting (fixedSetMap p.toContinuousMap p.map_smul (stabilizer G x)) q)
    (b : C(M, Z)) (hbG : ∀ (g : G) x, b (g • x) = g • b x) {f : M → E} (hf : ContinuousOn f A)
    (hfG : ∀ (g : G), ∀ x ∈ A, f (g • x) = g • f x) (hfb : ∀ x ∈ A, p (f x) = b x) :
    ∃ F : C(M, E), (∀ (g : G) x, F (g • x) = g • F x) ∧ EqOn F f A ∧ ∀ x, p (F x) = b x := by
  obtain ⟨F, h1, h2, h3, h4⟩ := hM.orbitType_induction hG hA hAG
    (P := fun B ↦ ∃ F : M → E, ContinuousOn F B ∧ (∀ (g : G), ∀ x ∈ B, F (g • x) = g • F x) ∧
      EqOn F f A ∧ ∀ x ∈ B, p (F x) = b x) ⟨f, hf, hfG, fun _ _ ↦ rfl, hfb⟩ (by
    rintro x B' B hx hAB' hB' hB hB'G hBG hBi hB'A - ⟨F, h1, h2, h3, h4⟩
    obtain ⟨n, hn, hpn⟩ := hp x hx
    have := hG.isTopologicalGroup
    have := hM.continuousSMul
    have := hM.isENR.metrizableSpace
    have := metrizableSpace_orbitRel_quotient_of_metrizableSpace (G := G) (X := M)
    have hB'B : B' ≤ B := fun y hy ↦ (hBi y).2 (Or.inl hy)
    have ht : ∀ y ∈ B, y ∉ B' → orbitTypeOf G y = orbitTypeOf G x := fun y hy hy' ↦
      ((hBi y).1 hy).resolve_left hy'
    have hsub : Quotient.mk (orbitRel G M) '' ((B : Set M) \ B') ⊆
        Quotient.mk (orbitRel G M) '' (TopComb.pointsOfType G (stabilizer G x) \ A) :=
      image_mono fun y hy ↦ ⟨ht y hy.1 hy.2, fun h ↦ hy.2 (hAB' h)⟩
    obtain ⟨F', h1', h2', h3', h4'⟩ := hM.exists_lift_step hG hΛ hB'B hB' hB hB'G hBG
      (K := stabilizer G x) ht ((IsEmbedding.inclusion hsub).hasCoveringDimLE hn) hpn b hbG h1 h2 h4
    exact ⟨F', h1', h2', fun a ha ↦ (h3' (hAB' ha)).trans (h3 ha), h4'⟩)
  exact ⟨⟨F, continuousOn_univ.1 h1⟩, fun g x ↦ h2 g x trivial, h3, fun x ↦ h4 x trivial⟩

end Fibration

/-! ### Homotopy extension and lifting for `G`-ENRs -/

section ExtensionLifting

variable {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G]
  {Y Z : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]

/-- **The homotopy extension and lifting property controlled by the dimension of orbit spaces.** Let
`G` be a compact Lie group, `M` a compact `G`-ENR, `A` a closed invariant subspace which is a
`G`-ENR, and `f : Y → Z` a `G`-map. For each isotropy group `K` of a point of `M ∖ A` let there be
`n` with `dim (M_(K) ∖ A)/G ≤ n` such that `f^K : Y^K → Z^K` has the disk lifting property in
dimensions at most `n`. Then `(M, A)` has the equivariant homotopy extension and lifting property
for `f`. This is II (2.5) of T. tom Dieck, *Transformation Groups*, with `G`-ENRs in place of
`G`-complexes. -/
theorem IsGENR.hasExtensionLifting (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {M : Type v}
    [TopologicalSpace M] [CompactSpace M] [MulAction G M] (hM : IsGENR G M) {A : SubMulAction G M}
    (hA : IsClosed (A : Set M)) (hAG : IsGENR G A) (f : C(Y, Z))
    (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x ∉ A, ∃ n : ℕ, HasCoveringDimLE (Quotient.mk (orbitRel G M) ''
      (TopComb.pointsOfType G (stabilizer G x) \ A) : Set (orbitRel.Quotient G M)) n ∧
      ∀ q ≤ n, HasDiskLifting (fixedSetMap f hfG (stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set M) (A : Set M) f := by
  classical
  intro h hh hhG κ hκ hκG hfκ
  let f' : EquivariantMap G Y Z := ⟨f, hfG⟩
  obtain ⟨Λ, hΛ⟩ := exists_liftingFunction_pathEnd f'
  have hsub : ∀ t, ∀ a ∈ A, (t, a) ∈ ({0} ×ˢ univ ∪ univ ×ˢ (A : Set M) : Set (I × M)) :=
    fun t a ha ↦ Or.inr ⟨mem_univ _, ha⟩
  have h0 : ∀ x : M, ((0 : I), x) ∈ ({0} ×ˢ univ ∪ univ ×ˢ (A : Set M) : Set (I × M)) :=
    fun x ↦ Or.inl ⟨rfl, mem_univ _⟩
  -- the lift on `A` given by `κ` and `h`
  let w : A → C(I, Z) := fun a ↦ ⟨fun t ↦ h (unitInterval.symm t, a),
    hh.comp_continuous (by fun_prop) fun t ↦ hsub _ a a.2⟩
  have hw : Continuous w := ContinuousMap.continuous_of_continuous_uncurry _
    (hh.comp_continuous (f := fun q : A × I ↦ (unitInterval.symm q.2, (q.1 : M))) (by fun_prop)
      fun q ↦ hsub _ _ q.1.2)
  let s : A → mappingPathSub f' := fun a ↦ ⟨(κ a, w a), by
    change h (unitInterval.symm 0, _) = f (κ a)
    rw [unitInterval.symm_zero, hfκ a a.2]⟩
  have hs : Continuous s := Continuous.subtype_mk (hκ.domRestrict.prodMk hw) _
  let s' : M → mappingPathSub f' := fun x ↦ if hx : x ∈ A then s ⟨x, hx⟩ else
    ⟨(κ x, ContinuousMap.const _ (f (κ x))), rfl⟩
  have hs' : ∀ x (hx : x ∈ A), s' x = s ⟨x, hx⟩ := fun x hx ↦ dite_eq_left hx
  obtain ⟨F, hFG, hFs, hFb⟩ := hM.exists_lift_of_fibration hG hΛ hA hAG (fun x hx ↦ by
      obtain ⟨n, hn, hq⟩ := hf x hx
      exact ⟨n, hn, fun q hqn ↦ (hq q hqn).hasStrictDiskLifting_pathEnd (f := f')⟩)
    ⟨fun x ↦ h (0, x), hh.comp_continuous (by fun_prop) h0⟩ (fun g x ↦ hhG g 0 x (h0 x)) (f := s')
    (by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hs.congr fun a ↦ (hs' a a.2).symm)
    (fun g x hx ↦ by
      rw [hs' _ (A.smul_mem g hx), hs' x hx]
      exact Subtype.ext (Prod.ext (hκG g x hx)
        (ContinuousMap.ext fun t ↦ hhG g _ x (hsub _ x hx))))
    fun x hx ↦ by
      rw [hs' x hx]
      change h (unitInterval.symm 1, x) = _
      rw [unitInterval.symm_one]
      rfl
  have hFb' : ∀ x, (F x).1.2 1 = h (0, x) := hFb
  refine ⟨fun q ↦ (F q.2).1.2 (unitInterval.symm q.1), fun x ↦ (F x).1.1, ?_, fun g t x _ ↦ ?_,
    ?_, ?_, fun g x _ ↦ ?_, fun a ha ↦ ?_, fun x _ ↦ ?_⟩
  · refine Continuous.continuousOn ?_
    exact (continuous_snd.comp (continuous_subtype_val.comp (F.continuous.comp
      continuous_snd))).eval (by fun_prop)
  · exact congrArg (fun z : mappingPathSub f' ↦ z.1.2 (unitInterval.symm t)) (hFG g x)
  · rintro ⟨t, x⟩ (⟨ht, -⟩ | ⟨-, hx⟩)
    · obtain rfl : t = 0 := ht
      change (F x).1.2 (unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, hFb']
    · change (F x).1.2 (unitInterval.symm t) = _
      rw [hFs hx, hs' x hx]
      change h (unitInterval.symm (unitInterval.symm t), x) = _
      rw [unitInterval.symm_symm]
  · exact (continuous_fst.comp (continuous_subtype_val.comp F.continuous)).continuousOn
  · exact congrArg (fun z : mappingPathSub f' ↦ z.1.1) (hFG g x)
  · change (F a).1.1 = κ a
    rw [hFs ha, hs' a ha]
  · change f (F x).1.1 = (F x).1.2 (unitInterval.symm 1)
    rw [unitInterval.symm_one]
    exact (F x).2.symm

/-- **Homotopy extension and lifting on `S^V`.** Let `V` be a finite-dimensional representation of
the compact Lie group `G`, `A` a closed invariant subspace of `S^V` which is a `G`-ENR, and
`f : Y → Z` a `G`-map. For the isotropy groups `K` of the points outside `A` let `f^K` have the disk
lifting property in dimensions at most `dim V^K - dim WK`. Then `(S^V, A)` has the equivariant
homotopy extension and lifting property for `f`. -/
theorem hasExtensionLifting_onePoint (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
    {A : SubMulAction G (OnePoint V)} (hA : IsClosed (A : Set (OnePoint V))) (hAG : IsGENR G A)
    (f : C(Y, Z)) (hfG : ∀ (g : G) y, f (g • y) = g • f y)
    (hf : ∀ x ∉ A, ∀ q ≤ finrank ℝ (repFixed V (stabilizer G x)) - weylDim (stabilizer G x),
      HasDiskLifting (fixedSetMap f hfG (stabilizer G x)) q) :
    HasExtensionLifting G (univ : Set (OnePoint V)) (A : Set (OnePoint V)) f := by
  have := hG.isTopologicalGroup
  have hM := isGENR_onePoint G V
  have := hM.continuousSMul
  have := hM.isENR.metrizableSpace
  have := hM.secondCountableTopology
  exact hM.hasExtensionLifting hG hA hAG f hfG fun x hx ↦ ⟨_, (hasCoveringDimLE_stratum hG
    ((isLocallySmooth_onePoint V hG).complSubMulAction hA)
    (isClosed_stabilizer_of_continuousSMul x)
    (hasCoveringDimLE_fixedPoints_sdiff (hasCoveringDimLE_fixedPoints_onePoint _) _)).1, hf x hx⟩

end ExtensionLifting

end TopComb
