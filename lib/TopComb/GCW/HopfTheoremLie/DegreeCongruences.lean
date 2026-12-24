module

public import TopComb.GCW.HopfTheoremLie.WeylRestriction
public import TopComb.GCW.HopfTheoremLie.UnitriangularCongruences
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.SuspensionCongruences

/-!
# The congruences between the degrees `d(f^H)` for compact Lie groups

Let `X = ΣA` and `Y` satisfy the hypotheses (i)–(vii) of T. tom Dieck, *Transformation Groups*,
pp. 130–131, for a compact Lie group `G`. Theorem II(4.19): the image of the degree homomorphism
`φ : [X, Y]⁰_G → ∏_{(H)} ℤ` is described by congruences modulo `|WH|`, one for each conjugacy class
of isotropy groups `H` with finite `WH`, and it has a triangular basis.

The congruence for `H` is obtained from the theorem for the finite group `W = NH/H`, applied to the
`W`-spaces `X^H` and `Y^H` and to the trivial subgroup of `W`: the degrees which occur in it are
multiples of degrees `d(f^L)` for isotropy groups `L ⊇ H` of `X`. Since the image of the degree
homomorphism has index `∏ |WH|` by II(4.18), there are no other relations.

* `TopComb.LieCongruenceAssumptions.exists_congruence`: the congruence for one subgroup `H`.
* `TopComb.LieCongruenceAssumptions.exists_congruences`: II(4.19)(i).
* `TopComb.LieCongruenceAssumptions.exists_triangularSystem`: the elements `e(H)` of II(4.19)(ii).
* `TopComb.LieCongruenceAssumptions.exists_basis`,
  `TopComb.LieCongruenceAssumptions.exponent_quotient`: they are a basis of the image, and the
  exponent of the cokernel is the least common multiple of the integers `|WH|`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

/-! ### Changing the orientations -/

section Orientation

variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {m : ℕ}

/-- Other orientations change all degrees by the same sign. -/
theorem exists_isUnit_mapDegree_eq (oU oU' : CohomologyOrientation U m)
    (oV oV' : CohomologyOrientation V m) :
    ∃ c : ℤ, IsUnit c ∧ ∀ f, mapDegree oU oV f = c * mapDegree oU' oV' f := by
  refine ⟨oV' oV.generator * oU oU'.generator,
    (Int.isUnit_iff_natAbs_eq.2 (natAbs_eq_one_of_orientation _ _)).mul
      (Int.isUnit_iff_natAbs_eq.2 (natAbs_eq_one_of_orientation _ _)), fun f ↦ ?_⟩
  refine (congrArg (fun v ↦ oU (integralPullback f m v))
    (oV'.eq_smul_generator oV.generator)).trans ?_
  rw [map_zsmul, mapDegree_spec oU' oV', map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
  ring

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y] [TopologicalSpace X]
  [TopologicalSpace Y]

/-- The degrees at equal subgroups agree up to a common sign. -/
theorem exists_isUnit_degree_eq_of_eq {n : Subgroup G → ℕ} {L M : Subgroup G} (h : L = M)
    (oX : CohomologyOrientation (fixedPoints L X) (n L))
    (oY : CohomologyOrientation (fixedPoints L Y) (n L))
    (oX' : CohomologyOrientation (fixedPoints M X) (n M))
    (oY' : CohomologyOrientation (fixedPoints M Y) (n M)) :
    ∃ c : ℤ, IsUnit c ∧ ∀ f : GMap G X Y,
      mapDegree oX oY (f.fixed L) = c * mapDegree oX' oY' (f.fixed M) := by
  subst h
  obtain ⟨c, hc, h⟩ := exists_isUnit_mapDegree_eq oX oX' oY oY'
  exact ⟨c, hc, fun f ↦ h _⟩

/-- If `L ⊆ M` and `X^L = X^M`, the degrees `d(f^L)` are the multiples of `d(f^M)` by an integer
which does not depend on `f`. -/
theorem exists_degree_eq_mul {p q : ℕ} (hpq : p = q) {L M : Subgroup G} (hLM : L ≤ M)
    (he : fixedPoints L X ⊆ fixedPoints M X)
    (oX : CohomologyOrientation (fixedPoints L X) p)
    (oY : CohomologyOrientation (fixedPoints L Y) p)
    (oX' : CohomologyOrientation (fixedPoints M X) q)
    (oY' : CohomologyOrientation (fixedPoints M Y) q) :
    ∃ c : ℤ, ∀ f : GMap G X Y,
      mapDegree oX oY (f.fixed L) = c * mapDegree oX' oY' (f.fixed M) := by
  subst hpq
  let i : C(fixedPoints L X, fixedPoints M X) := ⟨fun x ↦ ⟨x, he x.2⟩, by fun_prop⟩
  let j : C(fixedPoints M Y, fixedPoints L Y) :=
    ⟨fun y ↦ ⟨y, fun g ↦ y.2 ⟨g, hLM g.2⟩⟩, by fun_prop⟩
  refine ⟨mapDegree oY' oY j * mapDegree oX oX' i, fun f ↦ ?_⟩
  rw [show f.fixed L = j.comp ((f.fixed M).comp i) from rfl, mapDegree_comp oX oY' oY,
    mapDegree_comp oX oX' oY']
  ring

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- The degrees at conjugate subgroups agree up to a common sign. -/
theorem exists_isUnit_degree_conj {n : Subgroup G → ℕ} (g : G) {L M : Subgroup G}
    (h : mapConjSubgroup g L = M) (hn : n L = n M)
    (oX : CohomologyOrientation (fixedPoints L X) (n L))
    (oY : CohomologyOrientation (fixedPoints L Y) (n L))
    (oX' : CohomologyOrientation (fixedPoints M X) (n M))
    (oY' : CohomologyOrientation (fixedPoints M Y) (n M)) :
    ∃ c : ℤ, IsUnit c ∧ ∀ f : GMap G X Y,
      mapDegree oX oY (f.fixed L) = c * mapDegree oX' oY' (f.fixed M) := by
  obtain ⟨oX₁, oY₁, ho⟩ := HopfOrientation.exists_transport (X := X) (Y := Y) g h hn oX oY
  obtain ⟨c, hc, h⟩ := exists_isUnit_mapDegree_eq oX₁ oX' oY₁ oY'
  exact ⟨c, hc, fun f ↦ (ho f).symm.trans (h _)⟩

end Orientation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type} [MulAction G A] [TopologicalSpace A] [ContinuousSMul G A] {a₀ : A}
  {ha : ∀ g : G, g • a₀ = a₀} {Y : Type} [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {y₀ : Y} {n : Subgroup G → ℕ}

/-! ### The restriction of a `G`-map to `X^H` -/

variable (ha) in
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G A]
  [ContinuousSMul G Y] in
theorem fixedIncl_mem_fixedPoints (H : Subgroup G)
    (z : GSuspension (GSuspension.smul_fixedBase ha H)) :
    GSuspension.fixedIncl ha H z ∈ fixedPoints H (GSuspension ha) := by
  obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
  exact fun l ↦ congrArg (GSuspension.q ha t) (a.2 l)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ContinuousSMul G A]
  [ContinuousSMul G Y] in
/-- The `NH/H`-map `Σ(A^H) → Y^H` given by a `G`-map `ΣA → Y`. -/
def weylRestrict (H : Subgroup G) (f : GMap G (GSuspension ha) Y) :
    GMap (NormalizerQuotient H) (GSuspension (GSuspension.smul_fixedBase ha H))
      (fixedPoints H Y) :=
  ⟨⟨fun z ↦ f.fixed H ⟨GSuspension.fixedIncl ha H z, fixedIncl_mem_fixedPoints ha H z⟩,
    (f.fixed H).continuous.comp ((GSuspension.fixedIncl ha H).continuous.subtype_mk _)⟩,
    fun w z ↦ by
      induction w using QuotientGroup.induction_on with | H g =>
      obtain ⟨t, a, rfl⟩ := GSuspension.exists_q _ z
      exact Subtype.ext (f.2 g (GSuspension.q ha t (a : A)))⟩

namespace LieCongruenceAssumptions

variable (P : LieCongruenceAssumptions ha y₀ n) [T2Space A]
  (K : RelGCWComplex.{0, 0} G (univ : Set A) {a₀})
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (O : HopfOrientationOn (degreeSupport (GSuspension ha) Y n) (GSuspension ha) Y n)
  {R : Set (Subgroup G)} (hR : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R)

include P K hG hR

/-- For a subgroup `S` of `WH` with preimage `L` in `NH`, the degrees of the maps `X^L → Y^L` given
by the `G`-maps `f` are the multiples `c d(f^M)` of the degrees at an element `M` of `R` which
contains a conjugate of `H`, for an integer `c` which does not depend on `f`. The group `M` is `H`
if and only if `S` is trivial, and then `c = ±1`. -/
theorem exists_degree_weylRestrict_eq (H : R) [Finite (NormalizerQuotient H.1)]
    [DiscreteTopology (NormalizerQuotient H.1)] (S : Subgroup (NormalizerQuotient H.1))
    (oX : CohomologyOrientation
      (fixedPoints S (GSuspension (GSuspension.smul_fixedBase ha H.1))) (n (weylPreimage H.1 S)))
    (oY : CohomologyOrientation (fixedPoints S (fixedPoints H.1 Y)) (n (weylPreimage H.1 S))) :
    ∃ (M : R) (c : ℤ), (∃ g : G, mapConjSubgroup g H.1 ≤ M.1) ∧ (M = H ↔ S = ⊥) ∧
      (S = ⊥ → IsUnit c) ∧ ∀ f : GMap G (GSuspension ha) Y,
        mapDegree oX oY ((weylRestrict H.1 f).fixed S) =
          c * O.degree f ⟨M, hR.subset M.2⟩ := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have hHs := hR.subset H.2
  have hHc : IsClosed (H.1 : Set G) := isClosed_of_mem_degreeSupport _ hHs
  have hX := isWeylModel_suspension ha H.1
  have hY := isWeylModel_subtype H.1 Y
  have hLc := isClosed_weylPreimage hHc S
  have hLW := finite_normalizerQuotient_weylPreimage hG hHc S
  let oX₁ := oX.congr (hX.fixedHomeomorph S)
  let oY₁ := oY.congr (hY.fixedHomeomorph S)
  have h1 (f : GMap G (GSuspension ha) Y) : mapDegree oX oY ((weylRestrict H.1 f).fixed S) =
      mapDegree oX₁ oY₁ (f.fixed (weylPreimage H.1 S)) :=
    (mapDegree_congr oX oY _ _ _ _ fun _ ↦ rfl).symm
  by_cases hS : S = ⊥
  · obtain ⟨c, hc, h⟩ := exists_isUnit_degree_eq_of_eq (n := n)
      (show weylPreimage H.1 S = H.1 by rw [hS, weylPreimage_trivial]) oX₁ oY₁
      (O.source H.1 hHs) (O.target H.1 hHs)
    exact ⟨H, c, ⟨1, (mapConjSubgroup_one H.1).le⟩, iff_of_true rfl hS, fun _ ↦ hc,
      fun f ↦ (h1 f).trans (h f)⟩
  obtain ⟨M, hM, hLM, hMc, hMW, he⟩ := P.exists_isotropy_ge hG hLc hLW
  have hMs := P.mem_degreeSupport hM hMc hMW
  obtain ⟨g, hg⟩ := hR.exists_conj M hMs
  have hHM : H.1 ≤ M := (le_weylPreimage H.1 S).trans hLM
  obtain ⟨c, hc⟩ := exists_degree_eq_mul (X := GSuspension ha) (Y := Y)
    (P.dim_eq K hLc hLW hMc hMW (.setCongr he)) hLM he.subset oX₁ oY₁ (O.source M hMs)
    (O.target M hMs)
  obtain ⟨c', -, hc'⟩ := exists_isUnit_degree_conj (X := GSuspension ha) (Y := Y) (n := n) g rfl
    (P.dim_conj K g hMc hMW).symm (O.source M hMs) (O.target M hMs) (O.source _ (hR.subset hg))
    (O.target _ (hR.subset hg))
  refine ⟨⟨_, hg⟩, c * c', ⟨g, mapConjSubgroup_mono g hHM⟩, iff_of_false (fun h ↦ hS ?_) hS,
    fun h ↦ (hS h).elim, fun f ↦ ?_⟩
  · have h2 : mapConjSubgroup g M = H.1 := congrArg Subtype.val h
    have h3 : mapConjSubgroup g H.1 = H.1 :=
      mapConjSubgroup_eq_of_le hHc ((mapConjSubgroup_mono g hHM).trans h2.le)
    have h4 : M = H.1 := by
      rw [← mapConjSubgroup_inv_mapConjSubgroup g M, h2, ← h3,
        mapConjSubgroup_inv_mapConjSubgroup, h3]
    refine weylPreimage_injective H.1 (le_antisymm ?_ ?_)
    · rw [weylPreimage_trivial]
      exact hLM.trans h4.le
    · rw [weylPreimage_trivial]
      exact le_weylPreimage H.1 S
  · rw [h1, hc, hc', mul_assoc]
    rfl

/-- **The congruence for `H`** of II(4.19)(i). There are integers `c(L)`, for `L ∈ R`, with
`c(H) = 1` and `c(L) = 0` unless `L` contains a conjugate of `H`, such that
`∑ c(L) d(f^L) ≡ 0` modulo `|WH|` for all `G`-maps `f : X → Y`. -/
theorem exists_congruence [Fintype R] (H : R) : ∃ c : R → ℤ, c H = 1 ∧
    (∀ L, c L ≠ 0 → ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) ∧ ∀ f : GMap G (GSuspension ha) Y,
      ∑ L, c L * O.degree f ⟨L, hR.subset L.2⟩ ≡ 0 [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  classical
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  have hHs := hR.subset H.2
  have hHc : IsClosed (H.1 : Set G) := isClosed_of_mem_degreeSupport _ hHs
  have := hHs.1.2
  have := discreteTopology_normalizerQuotient hHc
  have PW := P.weyl K hG hHc
  have hX := isWeylModel_suspension ha H.1
  -- the trivial group is an isotropy group of `X^H`
  have hbot : (⊥ : Subgroup (NormalizerQuotient H.1)) ∈ hopfSupport
      (GSuspension (GSuspension.smul_fixedBase ha H.1)) (fixedPoints H.1 Y)
      fun S ↦ n (weylPreimage H.1 S) := by
    refine PW.mem_hopfSupport ?_
    obtain ⟨x, hx⟩ := hHs.1.1.1
    obtain ⟨z, rfl⟩ := hX.range_eq.ge (show x ∈ fixedPoints H.1 (GSuspension ha) from
      fun l ↦ hx.ge l.2)
    refine ⟨z, weylPreimage_injective H.1 ?_⟩
    rw [hX.weylPreimage_stabilizer, weylPreimage_trivial, hx]
    exact inf_eq_right.2 Subgroup.le_normalizer
  obtain ⟨R', hR', hbR⟩ := exists_hopfRepresentatives_mem hbot
  let _ : Fintype R' := Fintype.ofFinite R'
  let oX := fun S ↦ (PW.cohomology S).some
  let oY := fun S ↦ (PW.nonempty_target S).some
  obtain ⟨e, he⟩ := PW.exists_triangularSystem oX oY hR'
  obtain ⟨b, hb1, -, hb⟩ := he.exists_congruences
  choose M c hM hMH hc hd using fun S : R' ↦
    P.exists_degree_weylRestrict_eq K hG O hR H S.1 (oX S.1) (oY S.1)
  let o : R' := ⟨⊥, hbR⟩
  have hMo : M o = H := (hMH o).2 rfl
  have hco : c o * c o = 1 := Int.isUnit_mul_self (hc o rfl)
  refine ⟨fun L ↦ c o * ∑ S, if M S = L then b o S * c S else 0, ?_, fun L hL ↦ ?_, fun f ↦ ?_⟩
  · beta_reduce
    rw [Finset.sum_eq_single o (fun S _ hS ↦ ?_) fun h ↦ (h (Finset.mem_univ _)).elim,
      ite_eq_left hMo, hb1, one_mul, hco]
    exact ite_eq_right fun h ↦ hS (Subtype.ext ((hMH S).1 h))
  · obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hL)
    have h1 : M S = L := by
      by_contra h
      exact hS (ite_eq_right h)
    exact h1 ▸ hM S
  · -- the degrees of the restriction of `f` to `X^H`
    have h1 : (fun S : R' ↦ mapDegree (oX S.1) (oY S.1) ((weylRestrict H.1 f).fixed S.1)) ∈
        (PW.suspensionHopf oX oY hR').degreeSubgroup := by
      have := PW.simplyConnected
      obtain ⟨f₁, hf₁⟩ := exists_pointed_of_isGCofibration
        (GSuspension.isGCofibration _ (fixedComplex ha K hHc)) PW.base_fixed (weylRestrict H.1 f)
      exact ⟨f₁, funext fun S ↦ (IsGHomotopic.mapDegree_fixed_eq (f := weylRestrict H.1 f)
        (f' := f₁.toGMap) hf₁ S.1 (oX S.1) (oY S.1)).symm⟩
    have h2 := (hb _).1 h1 o
    rw [show Nat.card (NormalizerQuotient o.1) = Nat.card (NormalizerQuotient H.1) from
      (Nat.card_congr
        (Subgroup.botWeylGroupEquiv (NormalizerQuotient H.1)).toEquiv).symm] at h2
    have h3 : ∑ L, (c o * ∑ S, if M S = L then b o S * c S else 0) *
        O.degree f ⟨L, hR.subset L.2⟩ = c o * ∑ S : R', b o S *
          mapDegree (oX S.1) (oY S.1) ((weylRestrict H.1 f).fixed S.1) := by
      simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun S _ ↦ ?_)
      rw [Finset.sum_eq_single (M S) (fun L _ hL ↦ by rw [ite_eq_right hL.symm, zero_mul])
        fun h ↦ (h (Finset.mem_univ _)).elim, ite_eq_left rfl, hd, mul_assoc]
    rw [h3]
    simpa using h2.mul_left (c o)

variable [Fintype R]

/-- **The congruences and the triangular elements of II(4.19).** -/
theorem exists_congruences_and_triangularSystem : ∃ c : R → R → ℤ, (∀ H, c H H = 1) ∧
    (∀ H L, c H L ≠ 0 → ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) ∧
    (P.suspensionHopf K hG O hR).degreeSubgroup =
      congruenceSubgroup c (fun H ↦ Nat.card (NormalizerQuotient H.1)) ∧
    ∃ e, TriangularSystem (P.suspensionHopf K hG O hR).degreeSubgroup
      (fun H : R ↦ Nat.card (NormalizerQuotient H.1))
      (fun H L ↦ ∃ g : G, mapConjSubgroup g H.1 ≤ L.1)
      (fun H ↦ Nat.card {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ H.1}) e := by
  have := hG.t2Space
  have := FiniteFixedOrbits.of_isFiniteDimRealLieGroup hG
  choose c h1 h2 h3 using P.exists_congruence K hG O hR
  refine ⟨c, h1, h2, exists_triangularSystem_of_congruences
    (fun H ↦ ⟨1, (mapConjSubgroup_one H.1).le⟩) ?_
    (fun _ _ h ↦ hR.eq_or_card_lt isClosed_of_mem_degreeSupport h) (fun H ↦ ?_) h1 h2 ?_
    (P.suspensionHopf K hG O hR).index_degreeSubgroup⟩
  · rintro H L M ⟨g, hg⟩ ⟨k, hk⟩
    exact ⟨k * g, by
      rw [mapConjSubgroup_mul]
      exact (mapConjSubgroup_mono k hg).trans hk⟩
  · have := (hR.subset H.2).1.2
    exact Nat.card_pos
  · rintro _ ⟨f, rfl⟩ H
    exact h3 H f.toGMap

/-- **Theorem II(4.19)(i)** for compact Lie groups: congruences for the degrees `d(f^H)`, which
characterize the image of the degree homomorphism. -/
theorem exists_congruences : ∃ c : R → R → ℤ, (∀ H, c H H = 1) ∧
    (∀ H L, c H L ≠ 0 → ∃ g : G, mapConjSubgroup g H.1 ≤ L.1) ∧
    ∀ z : R → ℤ, z ∈ (P.suspensionHopf K hG O hR).degreeSubgroup ↔
      ∀ H, ∑ L, c H L * z L ≡ 0 [ZMOD Nat.card (NormalizerQuotient H.1)] := by
  obtain ⟨c, h1, h2, h3, -⟩ := P.exists_congruences_and_triangularSystem K hG O hR
  exact ⟨c, h1, h2, fun z ↦ by rw [h3, mem_congruenceSubgroup]⟩

/-- The elements `e(H)` of II(4.19)(ii) for compact Lie groups: the image of the degree homomorphism
has a triangular system of elements with `e(H)(H) = |WH|` whose values are divisible by `|WH|`. -/
theorem exists_triangularSystem : ∃ e, TriangularSystem
    (P.suspensionHopf K hG O hR).degreeSubgroup (fun H : R ↦ Nat.card (NormalizerQuotient H.1))
    (fun H L ↦ ∃ g : G, mapConjSubgroup g H.1 ≤ L.1)
    (fun H ↦ Nat.card {M : R | ∃ g : G, mapConjSubgroup g M.1 ≤ H.1}) e := by
  obtain ⟨c, -, -, -, h⟩ := P.exists_congruences_and_triangularSystem K hG O hR
  exact h

/-- **Theorem II(4.19)(ii)** for compact Lie groups: the image of the degree homomorphism has a
basis `e(H)`, `H ∈ R`, such that `e(H)(H) = |WH|`, all values of `e(H)` are divisible by `|WH|`, and
`e(H)(L) = 0` unless `L` is conjugate to a subgroup of `H`. -/
theorem exists_basis : ∃ e : Module.Basis R ℤ (P.suspensionHopf K hG O hR).degreeSubgroup,
    (∀ H, (e H : R → ℤ) H = Nat.card (NormalizerQuotient H.1)) ∧
    (∀ H L, (Nat.card (NormalizerQuotient H.1) : ℤ) ∣ (e H : R → ℤ) L) ∧
    ∀ H L, (e H : R → ℤ) L ≠ 0 → ∃ g : G, mapConjSubgroup g L.1 ≤ H.1 := by
  obtain ⟨e, he⟩ := P.exists_triangularSystem K hG O hR
  obtain ⟨b, hb⟩ := he.exists_basis
  refine ⟨b, fun H ↦ ?_, fun H L ↦ ?_, fun H L ↦ ?_⟩
  · rw [hb]
    exact he.diag H
  · rw [hb]
    exact he.dvd H L
  · rw [hb]
    exact he.upper H L

/-- **Remark after II(4.19)** for compact Lie groups: the exponent of the cokernel of the degree
homomorphism is the least common multiple of the integers `|WH|`, `H ∈ R`. -/
theorem exponent_quotient : AddMonoid.exponent
    ((R → ℤ) ⧸ (P.suspensionHopf K hG O hR).degreeSubgroup) =
      Finset.univ.lcm fun H : R ↦ Nat.card (NormalizerQuotient H.1) := by
  obtain ⟨e, he⟩ := P.exists_triangularSystem K hG O hR
  exact he.exponent_quotient

omit [Fintype R] hR in
/-- **Comparison for finite groups.** For a finite group `G` the image of the degree homomorphism is
the one of `TopComb.CongruenceAssumptions.suspensionHopf`. -/
theorem degreeSubgroup_eq_of_finite [Finite G] [DiscreteTopology G]
    (oX : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H (GSuspension ha)) (n H))
    (oY : ∀ H : Subgroup G, CohomologyOrientation (fixedPoints H Y) (n H))
    (hR : ConjRepresentatives (degreeSupport (GSuspension ha) Y n) R)
    (hR' : HopfRepresentatives (GSuspension ha) Y n R) :
    (P.suspensionHopf K hG ⟨fun H _ ↦ oX H, fun H _ ↦ oY H⟩ hR).degreeSubgroup =
      ((P.congruenceAssumptions K).suspensionHopf oX oY hR').degreeSubgroup := rfl

end LieCongruenceAssumptions

end TopComb
