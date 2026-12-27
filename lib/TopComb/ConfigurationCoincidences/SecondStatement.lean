module

public import TopComb.Cohomology.CyclicClassifyingSpace
public import TopComb.ConfigurationCoincidences.ClusterMaps
public import TopComb.ConfigurationCoincidences.ConfigurationSpaces
public import TopComb.ConfigurationCoincidences.DoubleCoverTopClass
public import TopComb.ConfigurationCoincidences.FibreTransgression
public import TopComb.ConfigurationCoincidences.NonInvariantPartitions
public import TopComb.ConfigurationIndex.PrimeOrder

/-!
# The first partial index of a configuration space in its lowest degree

Let `G` be an elementary abelian group with `p ^ k` elements, `k ≥ 1`, that acts on the
configuration space `F(V, G)` of a real vector space `V` of dimension `d ≥ 2`, and let
`N = (d - 1) (p ^ k - p ^ (k - 1))`. The partial Fadell–Husseini indices `Index^r(F(V, G); 𝔽_p)` are
zero for `r ≤ N + 1`, and `Index^{N + 2}(F(V, G); 𝔽_p)` is not zero. Its elements have degree at
least `N + 1`. This file is on the degree `N + 1`:

* `partialIndex_injTuple_eq_top`: for `k = 1` the index `Index^{N + 2}` contains all of
  `H^{N + 1}(BG; 𝔽_p)`, and this group is not zero (`partialIndex_injTuple_ne_bot`);
* `partialIndex_injTuple_two_eq_bot`: for `p = 2` and `k ≥ 2` the index `Index^{N + 2}` is zero in
  the degree `N + 1`; that is, `H^{N + 1}(BG; 𝔽_2) → H^{N + 1}(F(V, G)_G; 𝔽_2)` is injective;
* `partialIndex_injTuple_two_ne_bot_iff`: for `p = 2` the index `Index^{N + 2}` is not zero in the
  degree `N + 1` if and only if `k = 1`;
* `partialIndex_plane_four_points`: the case `d = k = 2`: the index `Index^4` of the space of four
  different points of the plane with the group `(ℤ/2)²` is zero in the degree `3`; it is not zero in
  the degree `4` (`partialIndex_plane_four_points_ne_bot`).

## Method

Let `p = 2`, `k ≥ 2`, and let `a` be a class of degree `N + 1` in the index. It is the transgression
of a class `u ∈ H^N(F(V, G))`. This group is the sum of the summands of the partitions of `G` into
pairs. For a subgroup `H` of order two let `Y` be the space of the families that are injective on
the cosets of `H`, up to homotopy a product of spheres `S^{d - 1}`. The cluster map `Y → F(V, G)` is
`H`-equivariant, and the class `a` restricted to `H` is in the partial index `Index^{N + 1}(Y)`. So
the image of `u` in `H^N(Y)` comes from the quotient of `Y` by the group `H` of order two. The
transfer shows that it is zero, since `H^N(Y)` is one-dimensional. Hence the component of `u` at the
partition into the cosets of `H` is zero. These are all partitions into pairs that are invariant
under `G`. So `u` lies in a properly induced subrepresentation of `H^N(F(V, G))`, and `a = 0`
follows as in the localization theorem.

References: P. V. M. Blagojević, W. Lück, G. M. Ziegler, *Equivariant topology of configuration
spaces*, J. Topology 8 (2015), 414–456, arXiv:1207.2852, Section 7, second statement of the first
theorem, which is considered here in the form that depends on `k`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti TopComb.ConfigurationCohomology TopComb.JoinBorel
  TopComb.MomentAngleRing
open scoped TopComb.ConfigurationIndex

namespace TopComb.ConfigurationCoincidences

/-! ### Groups of prime order -/

section PrimeOrder

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [Finite G] [TopologicalSpace G]
  [DiscreteTopology G] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

omit [Finite G] in
/-- The cohomology of `BG` with coefficients in `𝔽_p` is not zero in any degree, for a group `G` of
order `p`. -/
theorem nontrivial_cohomologyGroup_joinBase (hG : Nat.card G = p) (m : ℕ) :
    Nontrivial (CohomologyGroup (ZMod p) (TopCat.of (MilnorJoin.Base G)) m) := by
  have h₀ : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  let e : Multiplicative (ZMod p) ≃* G := mulEquivOfPrimeCardEq h₀ hG
  let φ : Multiplicative (ZMod p) ≃ₜ* G :=
    { e with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  obtain ⟨c⟩ := nonempty_linearEquiv_classifyingSpace_singularCohomology_zmod p m
  let c' := (comparisonBaseEquiv (Multiplicative (ZMod p)) (ZMod p) m).trans c
  have : Nontrivial (CohomologyGroup (ZMod p)
      (TopCat.of (MilnorJoin.Base (Multiplicative (ZMod p)))) m) := c'.toEquiv.nontrivial
  exact (Function.LeftInverse.injective
    (ConfigurationIndex.cohomologyMap_classifyingMap_symm (k := ZMod p) (s := m) φ.symm)).nontrivial

/-- **Groups of prime order.** Let `G` be a group of prime order `p` and `V` a real vector space of
dimension `d ≥ 2`. The partial index `Index^{N + 2}(F(V, G); 𝔽_p)`, `N = (d - 1) (p - 1)`, contains
all classes of `H^{N + 1}(BG; 𝔽_p)`. -/
theorem partialIndex_injTuple_eq_top (hG : Nat.card G = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    partialIndex G (ZMod p) (InjTuple V G) ((d - 1) * (p - 1) + 2) ((d - 1) * (p - 1) + 1) = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ ?_
  rw [partialIndex_eq_ker (by omega) (by omega), LinearMap.mem_ker]
  exact (cohomologyMap_projHom_eq_zero_iff (X := InjTuple V G) a).2
    (ConfigurationIndex.cohomologyMap_borelBaseProj_injTuple_eq_zero (by omega) hV (ZMod p)
      (by rw [hG]; exact Nat.lt_succ_self _) _)

/-- **The first partial index in its lowest degree for groups of prime order.** Let `G` be a group
of prime order `p` and `V` a real vector space of dimension `d ≥ 2`. The partial Fadell–Husseini
index `Index^{N + 2}(F(V, G); 𝔽_p)`, `N = (d - 1) (p - 1)`, is not zero in the degree `N + 1`. -/
theorem partialIndex_injTuple_ne_bot (hG : Nat.card G = p) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    partialIndex G (ZMod p) (InjTuple V G) ((d - 1) * (p - 1) + 2) ((d - 1) * (p - 1) + 1) ≠ ⊥ := by
  have := nontrivial_cohomologyGroup_joinBase hG ((d - 1) * (p - 1) + 1)
  rw [partialIndex_injTuple_eq_top hG hd hV]
  exact top_ne_bot

end PrimeOrder

/-! ### Subgroups of order two -/

section OrderTwo

variable {G : Type} [CommGroup G] {V : Type} [NormedAddCommGroup V]

/-- The homomorphism `{1, -1} → G` that maps `-1` to an element `h` with `h² = 1`. -/
def signHom (h : G) (hh : h * h = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else h
  map_one' := ite_eq_left rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [hh]

theorem signHom_neg_one (h : G) (hh : h * h = 1) : signHom h hh (-1) = h :=
  show (if (-1 : ℤˣ) = 1 then 1 else h) = h from ite_eq_right (by decide)

theorem injective_signHom {h : G} (hh : h * h = 1) (h₁ : h ≠ 1) :
    Function.Injective (signHom h hh) := by
  refine (injective_iff_map_eq_one _).2 fun u hu ↦ ?_
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exact absurd ((signHom_neg_one h hh).symm.trans hu) h₁

variable {H : Subgroup G} {φ : ℤˣ →* G} (hφ : ∀ u, φ u ∈ H)

/-- The restriction of a family that is injective on the cosets of `H` along an injective
homomorphism `φ : {1, -1} → H`. -/
def restrictSign (hφ : ∀ u, φ u ∈ H) (hφ' : Function.Injective φ) :
    C(cosetConfiguration V H, InjTuple V ℤˣ) where
  toFun y := ⟨fun u ↦ y.1 (φ u), fun u v h ↦ by
    by_contra huv
    refine huv (hφ' (by_contra fun h' ↦ ?_))
    have h₁ := mem_cosetConfiguration.1 y.2 (φ v) ((φ v)⁻¹ * φ u)
      (H.mul_mem (H.inv_mem (hφ v)) (hφ u)) (by rw [mul_inv_cancel_left]; exact h)
    exact h' (inv_mul_eq_one.1 h₁).symm⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun u ↦ ?_) _
    exact (continuous_apply (φ u)).comp continuous_subtype_val

variable [NormedSpace ℝ V]

include hφ in
/-- The cluster map of the partition into the cosets of `H` is equivariant for `H`. -/
theorem clusterMap_smul [Fintype G] {v : Quotient (QuotientGroup.leftRel H) → V}
    {hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖} (u : ℤˣ) (y : cosetConfiguration V H) :
    clusterMap v hv (φ u • y) = φ u • clusterMap v hv y := by
  refine Subtype.ext (funext fun a ↦ ?_)
  rw [clusterMap_apply, ConfigurationIndex.coe_smul_apply, clusterMap_apply]
  have h₁ : clusterScale (φ u • y).1 = clusterScale y.1 :=
    clusterScale_comp y.1 (Equiv.mulLeft (φ u)⁻¹)
  have h₂ : (Quotient.mk (QuotientGroup.leftRel H) a) =
      Quotient.mk (QuotientGroup.leftRel H) ((φ u)⁻¹ • a) := by
    refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
    rw [smul_eq_mul, mul_left_comm, inv_mul_cancel, mul_one]
    exact H.inv_mem (hφ u)
  rw [h₁, h₂, coe_smul_cosetConfiguration]
  rfl

variable {d : ℕ}

/-- For a subgroup `H` of order two all classes of degree at least `d` lie in the partial index
`Index^r` of the space of the families that are injective on the cosets of `H`, `r ≥ d + 1`. -/
theorem mem_partialIndex_cosetConfiguration (hφ : ∀ u, φ u ∈ H) (hφ' : Function.Injective φ)
    (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) [MulAction ℤˣ (cosetConfiguration V H)]
    [ContinuousSMul ℤˣ (cosetConfiguration V H)]
    (hs : ∀ (u : ℤˣ) (y : cosetConfiguration V H), u • y = φ u • y) {r s : ℕ} (hr : d + 1 ≤ r)
    (hs' : d ≤ s) (b : CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base ℤˣ)) s) :
    b ∈ partialIndex ℤˣ (ZMod 2) (cosetConfiguration V H) r s := by
  have hc : Nat.card ℤˣ = 2 := by simp
  let f : EquivariantMap ℤˣ (cosetConfiguration V H) (InjTuple V ℤˣ) :=
    { toFun := restrictSign hφ hφ'
      continuous_toFun := (restrictSign hφ hφ').continuous
      map_smul' u y := by
        refine Subtype.ext (funext fun w ↦ ?_)
        change (u • y).1 (φ w) = y.1 (φ (u⁻¹ • w))
        rw [hs, coe_smul_cosetConfiguration, smul_eq_mul, map_mul, map_inv] }
  refine partialIndex_anti f r s ?_
  have hX (q : ℕ) (hq : d - 1 < q) :
      Subsingleton (CohomologyGroup (ZMod 2) (TopCat.of (InjTuple V ℤˣ)) q) := by
    refine not_nontrivial_iff_subsingleton.1 fun h ↦ ?_
    obtain ⟨j, hj, hj', rfl⟩ := (nontrivial_cohomology_injTuple_iff (ZMod 2) hd hV q).1 h
    rw [hc] at hq hj'
    have : (d - 1) * (2 - j) ≤ (d - 1) * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [partialIndex_eq_ker_of_subsingleton hX (by omega), LinearMap.mem_ker]
  exact (cohomologyMap_projHom_eq_zero_iff (X := InjTuple V ℤˣ) b).2
    (ConfigurationIndex.cohomologyMap_borelBaseProj_injTuple_eq_zero (by omega) hV (ZMod 2)
      (by rw [hc]; omega) _)

/-- **The cluster map kills the transgressive classes.** Let `G` be a commutative group with `2 q`
elements and `H` a subgroup of order two, and let `V` be a real vector space of dimension `d ≥ 2`
with `d ≤ (d - 1) q`. If a class `u ∈ H^N(F(V, G); 𝔽_2)`, `N = (d - 1) q`, transgresses to a class
of `BG`, its image under the cluster map of the partition into the cosets of `H` is zero. -/
theorem degPull_clusterMap_eq_zero_of_transgresses [Fintype G] [TopologicalSpace G]
    (hH : Nat.card H = 2) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    {n : ℕ} (hn : n = (d - 1) * (Nat.card G - H.index)) (hn' : d ≤ n)
    {v : Quotient (QuotientGroup.leftRel H) → V} {hv : ∀ c c', c ≠ c' → 2 ≤ ‖v c - v c'‖}
    {u : CohomologyGroup (ZMod 2) (TopCat.of (InjTuple V G)) n}
    {a : CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base G)) (n + 1)}
    {e : MilnorJoin ℤˣ}
    (hu : Transgresses (MilnorJoin.mapHom (1 : ℤˣ →ₜ* G) e) u a) :
    degPull (ZMod 2) (clusterMap v hv) n u = 0 := by
  -- the homomorphism `{1, -1} → H`
  have : Finite H := inferInstance
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨⟨h, hhH⟩, hh⟩ := exists_ne (1 : H)
  have hh₁ : h ≠ 1 := fun h' ↦ hh (Subtype.ext h')
  have hh₂ : h * h = 1 := by
    have := pow_card_eq_one' (x := (⟨h, hhH⟩ : H))
    rw [hH, pow_two] at this
    exact congrArg Subtype.val this
  have hφ (w : ℤˣ) : signHom h hh₂ w ∈ H := by
    rcases Int.units_eq_one_or w with rfl | rfl
    · rw [map_one]
      exact H.one_mem
    · rwa [signHom_neg_one]
  have hφ' := injective_signHom hh₂ hh₁
  let φ : ℤˣ →ₜ* G := ⟨signHom h hh₂, continuous_of_discreteTopology⟩
  let _ : MulAction ℤˣ (cosetConfiguration V H) := MulAction.compHom _ (signHom h hh₂)
  have : ContinuousSMul ℤˣ (cosetConfiguration V H) :=
    ⟨continuous_prod_of_discrete_left.2 fun w ↦ continuous_const_smul (signHom h hh₂ w)⟩
  -- the image of `u` is a restriction from the Borel construction
  have hb (b : CohomologyGroup (ZMod 2) (TopCat.of (MilnorJoin.Base ℤˣ)) (n + 1)) :=
    mem_partialIndex_cosetConfiguration hφ hφ' hd hV (fun _ _ ↦ rfl) (r := n + 1) (by omega)
      (by omega) b
  have he : MilnorJoin.mapHom φ (MilnorJoin.mapHom (1 : ℤˣ →ₜ* ℤˣ) e) =
      MilnorJoin.mapHom (1 : ℤˣ →ₜ* G) e :=
    congrArg (fun ψ : ℤˣ →ₜ* G ↦ MilnorJoin.mapHom ψ e)
      (ContinuousMonoidHom.ext fun _ ↦ map_one φ : φ.comp (1 : ℤˣ →ₜ* ℤˣ) = 1)
  obtain ⟨w, hw⟩ := Transgresses.exists_cohomologyMap_fiberIncl_eq (by omega) φ (clusterMap v hv)
    (fun g y ↦ clusterMap_smul hφ g y) (he.symm ▸ hu) (hb _)
  -- the restriction is zero in the top degree
  have hi : Nat.card (Quotient (QuotientGroup.leftRel H)) = H.index := rfl
  have hfin : Module.Finite (ZMod 2)
      (CohomologyGroup (ZMod 2) (TopCat.of (cosetConfiguration V H)) n) :=
    finite_cohomology_blockConfiguration _ hd hV _ _
  have hle : Module.finrank (ZMod 2)
      (CohomologyGroup (ZMod 2) (TopCat.of (cosetConfiguration V H)) n) ≤ 1 := by
    rw [hn]
    refine finrank_cohomology_blockConfiguration_le_one (ZMod 2) hd hV (fun a b c hab hac ↦ ?_) hi
    by_contra! hne
    have h₁ : Nat.card H < 3 := by omega
    have hab := QuotientGroup.leftRel_apply.1 hab
    have hac := QuotientGroup.leftRel_apply.1 hac
    refine absurd (Nat.card_le_card_of_injective
      (![1, ⟨a⁻¹ * b, hab⟩, ⟨a⁻¹ * c, hac⟩] : Fin 3 → H) ?_) (by simpa using h₁)
    have h₂ : a⁻¹ * b ≠ 1 := fun h ↦ hne.1 (inv_mul_eq_one.1 h)
    have h₃ : a⁻¹ * c ≠ 1 := fun h ↦ hne.2.1 (inv_mul_eq_one.1 h)
    have h₄ : a⁻¹ * b ≠ a⁻¹ * c := fun h ↦ hne.2.2 (mul_left_cancel h)
    intro i j hij
    have hij := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    · exact h₂ hij.symm
    · exact h₃ hij.symm
    · exact h₂ hij
    · exact h₄ hij
    · exact h₃ hij
    · exact h₄ hij.symm
  exact hw.symm.trans (cohomologyMap_fiberIncl_eq_zero_of_finrank_le_one
    (fun i hi ↦ subsingleton_cohomology_cosetConfiguration (ZMod 2) H hd hV (hn ▸ hi)) hle
    (fun b ↦ partialIndex_le_ker _ _ (hb b)) _ w)

end OrderTwo

/-! ### Elementary abelian two-groups -/

section TwoGroups

variable {G : Type} [CommGroup G] [Finite G] [TopologicalSpace G] [DiscreteTopology G] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {d k : ℕ} (hexp : ∀ g : G, g ^ 2 = 1)
  (hG : Nat.card G = 2 ^ k)
include hexp hG

/-- **The first partial index in its lowest degree for elementary abelian two-groups.** Let `G` be
an elementary abelian group with `2 ^ k` elements, `k ≥ 2`, and let `V` be a real vector space of
dimension `d ≥ 2`. The partial Fadell–Husseini index `Index^{N + 2}(F(V, G); 𝔽_2)`,
`N = (d - 1) (2 ^ k - 2 ^ (k - 1))`, is zero in the degree `N + 1`. This is the form for `p = 2` and
`k ≥ 2` of the second statement of the first theorem in Section 7 of P. V. M. Blagojević, W. Lück
and G. M. Ziegler, *Equivariant topology of configuration spaces*, arXiv:1207.2852; for `k = 1` see
`partialIndex_injTuple_ne_bot`. -/
theorem partialIndex_injTuple_two_eq_bot (hk : 2 ≤ k) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    partialIndex G (ZMod 2) (InjTuple V G) ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 2)
      ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 1) = ⊥ := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite (Blocks G (2 ^ (k - 1)))
  have := ConfigurationIndex.pathConnectedSpace_injTuple hd hV G
  obtain ⟨e₀⟩ := nonempty_milnorJoin (G := ℤˣ)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2' : 2 ≤ 2 ^ (k - 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right two_pos (by omega)
  have hj : 2 ^ (k - 1) ≤ Nat.card G := by omega
  have hN : d ≤ (d - 1) * (2 ^ k - 2 ^ (k - 1)) := by
    have : (d - 1) * 2 ≤ (d - 1) * (2 ^ k - 2 ^ (k - 1)) := Nat.mul_le_mul_left _ (by omega)
    omega
  refine eq_bot_iff.2 fun a ha ↦ (Submodule.mem_bot _).2 ?_
  rw [partialIndex_eq_ker (by omega) (by omega), LinearMap.mem_ker] at ha
  obtain ⟨t, ξ, hξ, hξ'⟩ := exists_injective_vanishesOnProperOrbits hexp
  have hfil := ConfigurationIndex.isFilteredInduced_injTuple (V := V) hexp hG hd hV
  revert a
  rw [← hG]
  intro a ha
  rw [← hG] at hN hfil
  refine eq_zero_of_transgresses_mem (by omega) (bijective_smul_one (ZMod 2))
    (fun q hq hq' ↦ hfil q hq (by omega)) hξ (fun q ↦ hξ' q _ rfl)
    (nonInvariantPart (ZMod 2) V G G (2 ^ (k - 1)) d)
    (isProperlyInduced_nonInvariantPart (ZMod 2) hd hV hj).isFilteredInduced ha
    (MilnorJoin.mapHom (1 : ℤˣ →ₜ* G) e₀) fun u hu ↦ ?_
  obtain ⟨x, rfl⟩ := exists_sum_partitionSummand (ZMod 2) hd hV hj u
  refine mem_nonInvariantPart (ZMod 2) x fun B hB ↦ ?_
  -- an invariant partition into pairs is the partition into the cosets of a group of order two
  obtain ⟨H, hH⟩ := (forall_smul_setoid_eq_iff_exists_subgroup B.1).1 hB
  have hB' : B.1 = QuotientGroup.leftRel H := by
    rw [hH]
    refine Setoid.ext fun a b ↦ ?_
    rw [MulAction.orbitRel_apply, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨c, rfl⟩
      change (c.1 * b)⁻¹ * b ∈ H
      rw [mul_inv_rev, mul_right_comm, inv_mul_cancel, one_mul]
      exact H.inv_mem c.2
    · intro h
      refine ⟨⟨_, H.inv_mem h⟩, ?_⟩
      change (a⁻¹ * b)⁻¹ * b = a
      rw [mul_inv_rev, inv_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hi : H.index = 2 ^ (k - 1) := by
    have h₁ : Nat.card (Quotient (QuotientGroup.leftRel H)) = 2 ^ (k - 1) := hB' ▸ B.2
    exact h₁
  have hc : Nat.card H = 2 := by
    have h₁ := H.card_mul_index
    rw [hi, hG, h2] at h₁
    exact Nat.eq_of_mul_eq_mul_right (by omega) h₁
  obtain ⟨v, hv⟩ := exists_cluster_points (V := V) (QuotientGroup.leftRel H)
  exact eq_zero_of_degPull_clusterMap_eq_zero (ZMod 2) hd hV (hv := hv) hj B hB' x
    (degPull_clusterMap_eq_zero_of_transgresses hc hd hV (by rw [hi]) hN hu)

/-- For an elementary abelian group `G` with `2 ^ k` elements, `k ≥ 2`, and a real vector space `V`
of dimension `d ≥ 2` the homomorphism `H^j(BG; 𝔽_2) → H^j(F(V, G)_G; 𝔽_2)` is injective for all
`j ≤ (d - 1) (2 ^ k - 2 ^ (k - 1)) + 1`. -/
theorem injective_borelPull_injTuple_two (hk : 2 ≤ k) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d)
    {j : ℕ} (hj : j ≤ (d - 1) * (2 ^ k - 2 ^ (k - 1)) + 1) :
    Function.Injective (Volovikov.borelPull 2 G (InjTuple V G) j) := by
  rcases hj.eq_or_lt with rfl | hj
  · refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    obtain ⟨u, rfl⟩ := (comparisonBaseEquiv G (ZMod 2) _).surjective a
    have h₂ : u ∈ partialIndex G (ZMod 2) (InjTuple V G) ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 2)
        ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 1) := by
      rw [partialIndex_eq_ker (by omega) (by omega), LinearMap.mem_ker]
      exact (cohomologyMap_projHom_eq_zero_iff (X := InjTuple V G) u).2 ha
    rw [partialIndex_injTuple_two_eq_bot hexp hG hk hd hV, Submodule.mem_bot] at h₂
    exact (congrArg _ h₂).trans (map_zero _)
  · exact ConfigurationIndex.injective_borelPull_injTuple hexp hG hd hV (by omega)

/-- **The index in the degrees at least `N + 2`.** For an elementary abelian group `G` with `2 ^ k`
elements, `k ≥ 2`, and a real vector space `V` of dimension `d ≥ 2` the Fadell–Husseini index of
`F(V, G)` with coefficients `𝔽_2` is contained in `H^{≥ N + 2}(BG; 𝔽_2)`,
`N = (d - 1) (2 ^ k - 2 ^ (k - 1))`. -/
theorem indexIdeal_injTuple_two_le (hk : 2 ≤ k) (hd : 2 ≤ d) (hV : Module.finrank ℝ V = d) :
    ConfigurationIndex.indexIdeal (ZMod 2) G (InjTuple V G) ≤
      ConfigurationIndex.degreeIdeal (ZMod 2) (TopCat.of (classifyingSpace G))
        ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 2) :=
  ConfigurationIndex.indexIdeal_le_degreeIdeal_iff.2 fun _ hj ↦
    injective_borelPull_injTuple_two hexp hG hk hd hV (Nat.le_of_lt_succ hj)

/-- **When the first partial index is not zero in its lowest degree.** Let `G` be an elementary
abelian group with `2 ^ k` elements, `k ≥ 1`, and `V` a real vector space of dimension `d ≥ 2`. The
partial Fadell–Husseini index `Index^{N + 2}(F(V, G); 𝔽_2)`, `N = (d - 1) (2 ^ k - 2 ^ (k - 1))`, is
not zero in the degree `N + 1` if and only if `k = 1`. -/
theorem partialIndex_injTuple_two_ne_bot_iff (hk : 0 < k) (hd : 2 ≤ d)
    (hV : Module.finrank ℝ V = d) :
    partialIndex G (ZMod 2) (InjTuple V G) ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 2)
      ((d - 1) * (2 ^ k - 2 ^ (k - 1)) + 1) ≠ ⊥ ↔ k = 1 := by
  constructor
  · intro h
    by_contra hk'
    exact h (partialIndex_injTuple_two_eq_bot hexp hG (by omega) hd hV)
  · rintro rfl
    exact partialIndex_injTuple_ne_bot (p := 2) hG hd hV

end TwoGroups

/-! ### Four points in the plane -/

/-- **Four points in the plane.** The group `(ℤ/2)²` acts on the space `F(ℝ², 4)` of four different
points of the plane, indexed by the elements of the group, by translations of the indices. Here
`N = (d - 1) (p ^ k - p ^ (k - 1)) = 2` for `p = d = k = 2`, and the partial Fadell–Husseini index
`Index^4(F(ℝ², 4); 𝔽_2)` is zero in the degree `3`. Compare the second statement of the first
theorem in Section 7 of P. V. M. Blagojević, W. Lück and G. M. Ziegler, *Equivariant topology of
configuration spaces*, arXiv:1207.2852. -/
theorem partialIndex_plane_four_points :
    partialIndex (Multiplicative (Fin 2 → ZMod 2)) (ZMod 2)
      (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (Fin 2 → ZMod 2))) 4 3 = ⊥ :=
  partialIndex_injTuple_two_eq_bot (k := 2) (d := 2)
    ConfigurationIndex.pow_eq_one_elementaryAbelian ConfigurationIndex.card_elementaryAbelian
    le_rfl le_rfl (by simp)

/-- The partial index `Index^4(F(ℝ², 4); 𝔽_2)` for the group `(ℤ/2)²` has a nonzero element of
degree `4`. This is the lowest possible degree by `partialIndex_plane_four_points`. -/
theorem partialIndex_plane_four_points_ne_bot :
    partialIndex (Multiplicative (Fin 2 → ZMod 2)) (ZMod 2)
      (InjTuple (EuclideanSpace ℝ (Fin 2)) (Multiplicative (Fin 2 → ZMod 2))) 4 4 ≠ ⊥ := by
  have hexp := ConfigurationIndex.pow_eq_one_elementaryAbelian (p := 2) (k := 2)
  have hG := ConfigurationIndex.card_elementaryAbelian (p := 2) (k := 2)
  have hV : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  obtain ⟨s, hs, h⟩ := exists_partialIndex_injTuple_ne_bot hexp hG two_pos le_rfl hV
  have hs : s ≤ 4 := hs
  rcases hs.eq_or_lt with rfl | hs
  · exact h
  · refine absurd (eq_bot_iff.2 fun a ha ↦ (Submodule.mem_bot _).2 ?_) h
    have h₁ := injective_borelPull_injTuple_two hexp hG le_rfl le_rfl hV
      (Nat.le_of_lt_succ hs : s ≤ 3)
    have h₂ := partialIndex_le_ker _ _ ha
    have h₃ := (cohomologyMap_projHom_eq_zero_iff a).1 h₂
    exact (comparisonBaseEquiv _ (ZMod 2) s).map_eq_zero_iff.1
      ((injective_iff_map_eq_zero _).1 h₁ _ h₃)

end TopComb.ConfigurationCoincidences
