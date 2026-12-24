module

public import TopComb.EquivariantHomotopy.RepresentationSpheresLie.HopfTheorem
public import Mathlib.GroupTheory.CosetCover

/-!
# Self-maps of representation spheres of compact Lie groups

Let `G` be a compact Lie group and `V` a representation with `dim V^G ≥ 2` in which the dimensions
of different fixed spaces `V^L ⊂ V^K` differ by at least `2` (`TopComb.HasEvenGaps`); for example a
complex representation with `V^G ≠ 0`. The pointed `G`-homotopy class of a pointed `G`-map
`f : S^V → S^V` is determined by the degrees `deg f^K` for the closed subgroups `K` with finite
`WK`. This is T. tom Dieck, *Transformation Groups*, II (4.11), pp. 126–127, for `X = Y = S^V`.

* `TopComb.sphereHopfAssumptions_onePoint`: the assumptions of the Hopf theorem.
* `TopComb.exists_isotropyTypes_repFixed_eq`: for a closed subgroup `K` with finite `WK` there is an
  isotropy group `L ⊇ K` with `V^L = V^K`. Hence `deg f^K = deg f^L`.
* `TopComb.sphereSelfMap_homotopic_iff_of_lie`: the Hopf theorem for self-maps, and
  `TopComb.sphereSelfMap_homotopic_iff_of_complex` for complex representations.
* `TopComb.sphereFixedDegree_modEq_of_eq` and `TopComb.card_dvd_sphereFixedDegree_of_lie`: the
  congruences modulo `|WK|`.
* `TopComb.exists_sphereFixedDegree_eq`: the degree at an isotropy group `K` with finite `WK` can be
  changed by each multiple of `|WK|`, and the map remains unchanged on the points whose isotropy
  group is not conjugate to a subgroup of `K`.
* `TopComb.exists_sphereFixedDegree_eq_mul_card`: maps with `deg f^K = m |WK|` and `deg f^L = 0` if
  `L` is not conjugate to a subgroup of `K`. For the comparison of the Burnside ring with the stable
  stem in II.8 these maps replace multiples of the homogeneous space `G/K`.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti MulAction

namespace TopComb

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]

/-! ### Dimensions and codimensions -/

/-- The spheres `(S^V)^K` are `(dim V^K - 1)`-connected, if `dim V^K ≥ 2`. -/
theorem isConnBelow_fixedPoints_onePoint {K : Subgroup G} (h : 2 ≤ finrank ℝ (repFixed V K)) :
    TopologicalSpace.IsConnBelow (finrank ℝ (repFixed V K)) (fixedPoints K (OnePoint V)) := by
  refine ⟨⟨⟨∞, fun _ ↦ rfl⟩⟩, fun y k hk ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, finrank ℝ (repFixed V K) = m + 2 := ⟨_, (Nat.sub_add_cancel h).symm⟩
  exact (HomotopyGroup.homeomorphEquiv (N := Fin k)
    (onePointFixedHomeomorph (V := V) K).symm y).subsingleton_congr.2
      (subsingleton_homotopyGroup_onePoint hm (hk.trans_eq hm)
        ((onePointFixedHomeomorph K).symm y))

/-- `πₙ((S^V)^K) ≅ ℤ` for `n = dim V^K ≥ 2`. -/
theorem nonempty_homotopyGroup_fixedPoints_onePoint {K : Subgroup G}
    (h : 2 ≤ finrank ℝ (repFixed V K)) {m : ℕ} (hm : finrank ℝ (repFixed V K) = m + 1)
    (y : fixedPoints K (OnePoint V)) :
    Nonempty (HomotopyGroup (Fin (m + 1)) (fixedPoints K (OnePoint V)) y ≃* Multiplicative ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact (nonempty_homotopyGroup_onePoint_mulEquiv hm ((onePointFixedHomeomorph K).symm y)).map
    (HomotopyGroup.homeomorphMulEquivOfEq (onePointFixedHomeomorph (V := V) K).symm rfl).trans

namespace HasEvenGaps

variable (hV : HasEvenGaps G V)

include hV

/-- The points with isotropy group larger than an isotropy group `K` have codimension at least
`2`. -/
theorem hasCodimGap {K : Subgroup G} (hK : K ∈ isotropyTypes G (OnePoint V))
    (A : Set (OnePoint V)) : HasCodimGap A ∅ K 2 := by
  refine .inr ⟨hV.two_le_finrank K, fun F hF ↦ absurd hF (notMem_empty F), fun v hv hv' ↦ ?_⟩
  exact hV.finrank_add_two_le hK (lt_of_le_of_ne (fun k hk ↦ hv k hk) (Ne.symm hv'))

/-- The degrees are defined for all isotropy groups `K` with finite `WK`. -/
theorem mem_degreeSupport {K : Subgroup G} (hK : K ∈ isotropyTypes G (OnePoint V))
    (hW : Finite (NormalizerQuotient K)) :
    K ∈ degreeSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V) :=
  ⟨⟨mem_hopfSupport_onePoint hV hK, hW⟩, two_pos.trans_le (hV.two_le_finrank K)⟩

end HasEvenGaps

/-- Orientations of the spheres `S^{V^K}`, the same for source and target, exist, and the degrees in
the equivariant Hopf theorem are the degrees `deg f^K`. -/
theorem exists_hopfOrientationOn_onePoint : ∃ O : HopfOrientationOn
    (degreeSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V)) (OnePoint V) (OnePoint V)
      (sphereFixedDim G V),
    ∀ (K : degreeSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V)) (f : SphereSelfMap G V),
      O.degree f.gMap K = sphereFixedDegree f K := by
  let o := fun (K : Subgroup G)
      (hK : K ∈ degreeSupport (OnePoint V) (OnePoint V) (sphereFixedDim G V)) ↦
    Classical.choice (nonempty_orientation_fixedPoints_of_pos (V := V) hK.2)
  exact ⟨⟨o, o⟩, fun K f ↦ (selfMapDegree_eq (o K.1 K.2) _).symm⟩

section Lie

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G V]

/-- **The assumptions (4.10) of the equivariant Hopf theorem** hold for `X = Y = S^V`. -/
theorem sphereHopfAssumptions_onePoint (hV : HasEvenGaps G V) :
    SphereHopfAssumptions G V (OnePoint V) where
  connected K _ := isConnBelow_fixedPoints_onePoint (hV.two_le_finrank K)
  homotopy_equiv K _ _ hm := nonempty_homotopyGroup_fixedPoints_onePoint (hV.two_le_finrank K) hm
  behaviour _ _ := ⟨LinearEquiv.refl ℤ _, fun _ _ ↦ rfl⟩

variable (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-! ### Reduction to isotropy groups -/

/-- **Reduction to isotropy groups.** For a closed subgroup `K` of the compact Lie group `G` with
finite `WK` there is an isotropy group `L ⊇ K` of `S^V` with `V^L = V^K`, and `WL` is finite: the
space `V^K` is the union of the finitely many subspaces `V^L` for the isotropy groups `L` of points
of `V^K`, and a real vector space is not a finite union of proper subspaces. -/
theorem exists_isotropyTypes_repFixed_eq {K : Subgroup G} (hK : IsClosed (K : Set G))
    (hW : Finite (NormalizerQuotient K)) : ∃ L ∈ isotropyTypes G (OnePoint V), K ≤ L ∧
      repFixed V L = repFixed V K ∧ Finite (NormalizerQuotient L) := by
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  let ℒ : Set (Subgroup G) := {L | ∃ x ∈ fixedPoints K (OnePoint V), stabilizer G x = L}
  have hℒ : ℒ.Finite := finite_isotropyGroups_fixedPoints hK hW
    (fun x ↦ isClosed_stabilizer_of_continuousSMul x)
    ((isGENR_onePoint G V).finite_range_orbitTypeOf hG)
  have := hℒ.to_subtype
  obtain ⟨⟨L, x, hx, hL⟩, h⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun L : ℒ ↦ (repFixed V L.1).comap (repFixed V K).subtype) (by
      refine eq_univ_of_forall fun v ↦ mem_iUnion.2 ⟨⟨stabilizer G (v : V), (v : V), ?_, ?_⟩, ?_⟩
      · exact fun k ↦ congrArg OnePoint.some (v.2 k k.2)
      · exact stabilizer_onePoint_coe _
      · exact fun g hg ↦ hg)
  have hKL : K ≤ L := fun k hk ↦ hL.le (hx ⟨k, hk⟩)
  refine ⟨L, ⟨x, hL⟩, hKL, le_antisymm (repFixed_anti hKL) fun v hv ↦ ?_, ?_⟩
  · exact (h.ge (Submodule.mem_top (x := (⟨v, hv⟩ : repFixed V K))) :)
  · exact finite_normalizerQuotient_of_map_conj_le hG hK (isClosed_of_mem_isotropyTypes ⟨x, hL⟩) hW
      ((mapConjSubgroup_one K).le.trans hKL)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G V]
  [FiniteDimensional ℝ V] hG in
/-- If `V^L = V^K`, then `deg f^L = deg f^K`. -/
theorem sphereFixedDegree_eq_of_repFixed_eq (f : SphereSelfMap G V) {K L : Subgroup G}
    (h : repFixed V L = repFixed V K) : sphereFixedDegree f L = sphereFixedDegree f K := by
  have hfix : fixedPoints L (OnePoint V) = fixedPoints K (OnePoint V) := by
    ext x
    cases x with
    | infty => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | coe v =>
      have h1 (H : Subgroup G) : (v : OnePoint V) ∈ fixedPoints H (OnePoint V) ↔
          v ∈ repFixed V H :=
        ⟨fun h g hg ↦ OnePoint.coe_injective (h ⟨g, hg⟩), fun h g ↦ congrArg _ (h g g.2)⟩
      rw [h1, h1, h]
  rw [sphereFixedDegree, sphereFixedDegree, h]
  exact selfMapDegree_eq_of_semiconj (Homeomorph.setCongr hfix) fun x ↦ rfl

/-! ### The Hopf theorem -/

variable (hV : HasEvenGaps G V)

include hV

/-- **The equivariant Hopf theorem for self-maps of `S^V`** (tom Dieck, *Transformation Groups*,
II (4.11), p. 126), at the isotropy groups. Two pointed `G`-maps `f, f' : S^V → S^V` are pointed
`G`-homotopic if and only if `deg f^K = deg f'^K` for all isotropy groups `K` of `S^V` for which
`WK` is finite. -/
theorem sphereSelfMap_homotopic_iff_isotropyTypes (f f' : SphereSelfMap G V) :
    PointedEquivariantHomotopic f f' ↔ ∀ K ∈ isotropyTypes G (OnePoint V),
      Finite (NormalizerQuotient K) → sphereFixedDegree f K = sphereFixedDegree f' K := by
  refine ⟨fun h K _ _ ↦ sphereFixedDegree_eq_of_homotopic h K, fun h ↦ ?_⟩
  obtain ⟨O, hO⟩ := exists_hopfOrientationOn_onePoint (G := G) (V := V)
  refine isPointedGHomotopic_gMap_iff.1
    (((sphereHopfAssumptions_onePoint hV).isPointedGHomotopic_iff hG O (fun _ ↦ rfl)
        (fun K hK ↦ hV.hasCodimGap hK.1.1 _) f.gMap f'.gMap f.2 f'.2).2
      (funext fun K ↦ ?_))
  rw [hO, hO]
  exact h K K.2.1.1.1 K.2.1.2

/-- **The equivariant Hopf theorem for self-maps of `S^V`, for a compact Lie group `G`** (tom Dieck,
*Transformation Groups*, II (4.11), p. 126). Let `V` satisfy the dimension condition, for instance a
complex representation with `V^G ≠ 0`. Two pointed `G`-maps `f, f' : S^V → S^V` are pointed
`G`-homotopic if and only if `deg f^K = deg f'^K` for all closed subgroups `K` with finite `WK`. -/
theorem sphereSelfMap_homotopic_iff_of_lie (f f' : SphereSelfMap G V) :
    PointedEquivariantHomotopic f f' ↔ ∀ K : Subgroup G, IsClosed (K : Set G) →
      Finite (NormalizerQuotient K) → sphereFixedDegree f K = sphereFixedDegree f' K :=
  ⟨fun h K _ _ ↦ sphereFixedDegree_eq_of_homotopic h K, fun h ↦
    (sphereSelfMap_homotopic_iff_isotropyTypes hG hV f f').2 fun K hK hW ↦
      h K (isClosed_of_mem_isotropyTypes hK) hW⟩

/-! ### Congruences and realization of degrees -/

/-- **Congruences between the degrees** (tom Dieck, II (4.11)(iii)). Let `K` be an isotropy group of
`S^V` with finite `WK`. If `deg f^L = deg f'^L` for all isotropy groups `L` with finite `WL` which
are larger than a conjugate of `K`, then `deg f^K ≡ deg f'^K` modulo `|WK|`. -/
theorem sphereFixedDegree_modEq_of_eq (f f' : SphereSelfMap G V) {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) (hW : Finite (NormalizerQuotient K))
    (h : ∀ L ∈ isotropyTypes G (OnePoint V), Finite (NormalizerQuotient L) →
      OrbitType.mk K < OrbitType.mk L → sphereFixedDegree f L = sphereFixedDegree f' L) :
    sphereFixedDegree f K ≡ sphereFixedDegree f' K [ZMOD Nat.card (NormalizerQuotient K)] := by
  obtain ⟨O, hO⟩ := exists_hopfOrientationOn_onePoint (G := G) (V := V)
  have hc : IsClosed (inftySubMulAction G V : Set (OnePoint V)) := isClosed_singleton
  have hK' := hV.mem_degreeSupport hK hW
  have h1 := (sphereHopfAssumptions_onePoint hV).degree_modEq_of_eq hG hc
    (isGENR_inftySubMulAction hG V) isSubspaceArrangement_infty O f.gMap f'.gMap
    (h := .const _ ∞) (fun _ _ _ ↦ rfl) (fun a ↦ ((congrArg f.gMap.1 a.2).trans f.2).symm)
    (fun a ↦ ((congrArg f'.gMap.1 a.2).trans f'.2).symm) ⟨K, hK'⟩ fun x _ hx hs ↦
      ⟨two_pos.trans_le (hV.two_le_finrank _), hV.hasCodimGap hs.1.1 _, by
        rw [hO, hO]
        exact h _ hs.1.1 hs.2 hx⟩
  rwa [hO, hO] at h1

/-- **Congruences between degrees, for maps which agree on the points with larger isotropy
groups.** Let `K` be an isotropy group of `S^V` with finite `WK`. If `f` and `f'` agree on the
points of `(S^V)^K` whose isotropy group is not `K`, then `deg f^K ≡ deg f'^K` modulo `|WK|`. -/
theorem sphereFixedDegree_modEq_of_eqOn (f f' : SphereSelfMap G V) {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) (hW : Finite (NormalizerQuotient K))
    (h : ∀ x ∈ fixedPoints K (OnePoint V), stabilizer G x ≠ K → f.1 x = f'.1 x) :
    sphereFixedDegree f K ≡ sphereFixedDegree f' K [ZMOD Nat.card (NormalizerQuotient K)] := by
  obtain ⟨O, hO⟩ := exists_hopfOrientationOn_onePoint (G := G) (V := V)
  have h1 := (sphereHopfAssumptions_onePoint hV).degree_modEq_fixedPoints hG
    (A := (∅ : Set (OnePoint V))) isClosed_empty (fun _ _ hx ↦ hx) isSubspaceArrangement_empty O
    ⟨K, hV.mem_degreeSupport hK hW⟩ f.gMap f'.gMap (fun p ↦ f.gMap.fixed K p.2)
    (by fun_prop) (fun w _ x _ ↦ fixedPointsMap_smul f.gMap.1 f.gMap.2 K w x) (fun _ _ ↦ rfl)
    fun x hx ↦ Subtype.ext (h x x.2 (hx.resolve_left (notMem_empty _)))
  rwa [hO, hO] at h1

/-- **Divisibility by `|WK|`.** Let `K` be an isotropy group of `S^V` with finite `WK`. If
`deg f^L = 0` for all isotropy groups `L` with finite `WL` which are larger than a conjugate of `K`,
then `deg f^K` is divisible by `|WK|`. -/
theorem card_dvd_sphereFixedDegree_of_lie (f : SphereSelfMap G V) {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) (hW : Finite (NormalizerQuotient K))
    (h : ∀ L ∈ isotropyTypes G (OnePoint V), Finite (NormalizerQuotient L) →
      OrbitType.mk K < OrbitType.mk L → sphereFixedDegree f L = 0) :
    (Nat.card (NormalizerQuotient K) : ℤ) ∣ sphereFixedDegree f K := by
  have h0 (L : Subgroup G) : sphereFixedDegree (.const ∞ onePoint_smul_infty : SphereSelfMap G V) L
      = 0 := sphereFixedDegree_const (zero_lt_two.trans_le (hV.two_le_finrank L))
  have h1 := sphereFixedDegree_modEq_of_eq hG hV f (.const ∞ onePoint_smul_infty) hK hW
    fun L hL hWL hKL ↦ (h L hL hWL hKL).trans (h0 L).symm
  rw [h0] at h1
  exact Int.modEq_zero_iff_dvd.1 h1

/-- **Realization of degrees** (tom Dieck, II (4.11)(ii)). Let `f` be a pointed `G`-map
`S^V → S^V`, `K` an isotropy group of `S^V` with finite `WK`, and `m` an integer. There is a pointed
`G`-map `f'` with `deg f'^K = deg f^K + m |WK|` which agrees with `f` on all points whose isotropy
group is not conjugate to a subgroup of `K`. For each subgroup `L` which is not conjugate to a
subgroup of `K` this includes the points of `(S^V)^L`, and `deg f'^L = deg f^L`. -/
theorem exists_sphereFixedDegree_eq (f : SphereSelfMap G V) {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) (hW : Finite (NormalizerQuotient K)) (m : ℤ) :
    ∃ f' : SphereSelfMap G V,
      sphereFixedDegree f' K = sphereFixedDegree f K + m * Nat.card (NormalizerQuotient K) ∧
      (∀ x : OnePoint V, ¬ orbitTypeOf G x ≤ OrbitType.mk K → f'.1 x = f.1 x) ∧
      ∀ L : Subgroup G, ¬ OrbitType.mk L ≤ OrbitType.mk K →
        sphereFixedDegree f' L = sphereFixedDegree f L := by
  obtain ⟨O, hO⟩ := exists_hopfOrientationOn_onePoint (G := G) (V := V)
  have hc : IsClosed (inftySubMulAction G V : Set (OnePoint V)) := isClosed_singleton
  have hK' := hV.mem_degreeSupport hK hW
  obtain ⟨v, hv⟩ := exists_stabilizer_eq_of_mem_isotropyTypes hK
  obtain ⟨f', hd, hf'⟩ := (sphereHopfAssumptions_onePoint hV).exists_degree_eq hG hc
    (isGENR_inftySubMulAction hG V) isSubspaceArrangement_infty O ⟨K, hK'⟩
    (hasCodimGap_one isSubspaceArrangement_infty (coe_ne_infty v) hv hK'.2) f.gMap
    (d := sphereFixedDegree f K + m * Nat.card (NormalizerQuotient K)) (by
      rw [hO]
      exact Int.modEq_iff_dvd.2 ⟨-m, by ring⟩)
  let F : SphereSelfMap G V := ⟨⟨f'.1, f'.2⟩, (hf' ∞ (.inl rfl)).trans f.2⟩
  refine ⟨F, (hO ⟨K, hK'⟩ F).symm.trans hd, fun x hx ↦ hf' x (.inr hx), fun L hL ↦ ?_⟩
  refine congrArg (selfMapDegree _)
    (ContinuousMap.ext fun x ↦ Subtype.ext (hf' x (.inr fun h ↦ ?_)))
  exact hL ((orbitType_mk_mono fun l hl ↦ x.2 ⟨l, hl⟩).trans h)

/-- **Maps with one given degree.** Let `K` be an isotropy group of `S^V` with finite `WK`, and `m`
an integer. There is a pointed `G`-map `f : S^V → S^V` with `deg f^K = m |WK|` and `deg f^L = 0`
for all subgroups `L` which are not conjugate to a subgroup of `K`. -/
theorem exists_sphereFixedDegree_eq_mul_card {K : Subgroup G}
    (hK : K ∈ isotropyTypes G (OnePoint V)) (hW : Finite (NormalizerQuotient K)) (m : ℤ) :
    ∃ f : SphereSelfMap G V, sphereFixedDegree f K = m * Nat.card (NormalizerQuotient K) ∧
      ∀ L : Subgroup G, ¬ OrbitType.mk L ≤ OrbitType.mk K → sphereFixedDegree f L = 0 := by
  have h0 (L : Subgroup G) : sphereFixedDegree (.const ∞ onePoint_smul_infty : SphereSelfMap G V) L
      = 0 := sphereFixedDegree_const (zero_lt_two.trans_le (hV.two_le_finrank L))
  obtain ⟨f, h1, -, h2⟩ := exists_sphereFixedDegree_eq hG hV (.const ∞ onePoint_smul_infty) hK hW m
  exact ⟨f, by rw [h1, h0, zero_add], fun L hL ↦ (h2 L hL).trans (h0 L)⟩

end Lie

/-! ### Complex representations -/

section Complex

attribute [local instance] realSMulCommClass_of_complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [DistribMulAction G E] [SMulCommClass G ℂ E] [TopologicalSpace G] [CompactSpace G]
  [ContinuousSMul G E]

/-- **The equivariant Hopf theorem for complex representations of a compact Lie group** (tom Dieck,
*Transformation Groups*, II (4.11), p. 126). Let `E` be a finite-dimensional complex representation
of the compact Lie group `G` with `E^G ≠ 0`. Two pointed `G`-maps `f, f' : S^E → S^E` are pointed
`G`-homotopic if and only if `deg f^K = deg f'^K` for all closed subgroups `K` with finite `WK`. -/
theorem sphereSelfMap_homotopic_iff_of_complex
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hE : 0 < finrank ℝ (repFixed E (⊤ : Subgroup G))) (f f' : SphereSelfMap G E) :
    PointedEquivariantHomotopic f f' ↔ ∀ K : Subgroup G, IsClosed (K : Set G) →
      Finite (NormalizerQuotient K) → sphereFixedDegree f K = sphereFixedDegree f' K := by
  have := hG.isTopologicalGroup
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  exact sphereSelfMap_homotopic_iff_of_lie hG (hasEvenGaps_of_complex hE) f f'

end Complex

end TopComb
