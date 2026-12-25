module

public import KushkuleyBalanov.Chapter3.DegreeFormula
public import TopComb.EquivariantZeros.CylinderZeros

/-!
# Chapter 3, §3.4. Lemma 3.8: the zeros of an equivariant map on the cylinder

Lemma 3.8 of Kushkuley and Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*
(pp. 62–63), for a finite group `G`. Let `Φ` and `Ψ` be equivariant maps from a closed manifold `M`
to the unit sphere `S` of an orthogonal representation `V`, let `C = M × [0, 1]`, and let `B` be the
unit ball of `V`. There is an equivariant map `F : C → B` which extends `Φ` and `Ψ` and whose zeros
have the properties (i)–(vi) of the lemma.

* `cylinderFixed H`, `cylinderAbove H`: the sets `C^H` and `C^{>H}`;
* `AdaptedNeighbourhood`: the conditions (a)–(d) of Lemma 3.5 near a zero;
* `ZeroSplitting`: the form of the map near a zero in condition (iii);
* `ZeroConditions`: the conditions (i)–(v), over a closed invariant set `N`;
* `lemma_3_8`: the existence of `F`, relative to a closed invariant set with a given homotopy;
* `lemma_3_8_vi`: condition (vi), the extension from a stage of the filtration by orbit types.

## Comparison with the printed statement

* *Dimensions.* The statement here assumes `dim M^K ≤ dim S^K` for the isotropy groups `K`, as in
  `theorem_3_1`. In the relative form this is assumed for the points outside the closed invariant
  set `A` on which a homotopy is given. Under the condition the orbit types in `O_*` and in `O_**`
  agree, observation 3) on p. 45. The example `InvolutionExample.example_3_1` concerns this
  condition.
* *Condition (i)* holds for all subgroups `H`, in particular for those with `(H)` in `O_*`.
* *Condition (ii).* The components `Z` of the set `Γ` are points here, `(L)` is the orbit type of
  the point `Z`, and there are no orbit types `(K_i)` with `dim C^{K_i} > dim B^{K_i}`. So the set
  `E` of condition (b) of Lemma 3.5 is empty, and condition (c) is empty. This is the form of Lemma
  3.5 b) of `lemma_3_5_b_general`. Condition (d) is used near the origin: the preimage of a closed
  ball about `0` in the neighbourhood is compact.
* *Conditions (iii) and (iv).* Every zero has the form of condition (iii), which is the first
  alternative in condition (iv). The normal map is given on all normal directions, and its degrees
  on the fixed sets of all subgroups `H` are the numbers `α(K, H)` for the given normal map of
  `(K)`, up to one sign, which depends on the orientation at the zero. In each orbit of zeros this
  is stated at one point with isotropy group `K`, and the other points are translates of it.
* *Condition (vi).* The statement here is about maps on a stage of the filtration for which the
  splitting of condition (iii) holds for all normal directions of `M` which belong to the stage,
  with one normal map for all of them.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace Module Metric MulAction Filter TauCeti TopComb
  TopComb.OrbitDegree TopComb.EquivariantZeros
open scoped unitInterval

namespace KushkuleyBalanov

variable {G : Type*} [Group G] {M V : Type} [TopologicalSpace M] [MulAction G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The conditions -/

/-- **The fixed set `C^H`** of the cylinder `C = M × [0, 1]`. -/
def cylinderFixed (M : Type) [MulAction G M] (H : Subgroup G) : Set (M × I) :=
  {p | p.1 ∈ fixedSubMulAction H M}

/-- **The set `C^{>H}`** of the points of `C^H` whose isotropy group is larger than `H`. -/
def cylinderAbove (M : Type) [MulAction G M] (H : Subgroup G) : Set (M × I) :=
  {p | p ∈ cylinderFixed M H ∧ stabilizer G p.1 ≠ H}

variable (ρ : G →* (V ≃ₗᵢ[ℝ] V)) [MulAction G (sphere (0 : V) 1)]

/-- **The conditions of Lemma 3.5** (p. 56) for the map `F` on the part `U ∩ C^H` of an open set `U`
around the zero `z`, with the submanifolds `C^K` and the discs `B^K` for `H ≤ K ≤ L`, where `L` is
the isotropy group of `z`. The map is considered over the subset `N` of `M`. The set `E` in
condition (b) is empty by the field `not_excess`, so that condition (c) is empty. -/
structure AdaptedNeighbourhood (A N : Set M) (F : M × I → V) (H : Subgroup G) (z : M × I)
    (U : Set (M × I)) : Prop where
  isOpen : IsOpen U
  mem : z ∈ U
  /-- The intersection of `C^L` and `U` is connected. -/
  isPreconnected : IsPreconnected (cylinderFixed M (stabilizer G z.1) ∩ U)
  /-- (a) The map takes `C^K` to `B^K`. -/
  mapsTo : ∀ K : Subgroup G, H ≤ K → K ≤ stabilizer G z.1 →
    ∀ p ∈ cylinderFixed M K, p.1 ∈ N → F p ∈ fixedVec ρ K
  /-- (a) The set `C^K` is not contained in `U`. -/
  not_subset : ∀ K : Subgroup G, H ≤ K → K ≤ stabilizer G z.1 →
    ∃ s, (z.1, s) ∈ cylinderFixed M K ∧ (z.1, s) ∉ U
  /-- (b), (c) No orbit type `(K)` between `(H)` and `(L)` has `dim C^K > dim B^K`. -/
  not_excess : ∀ y ∉ A, H ≤ stabilizer G y → stabilizer G y ≤ stabilizer G z.1 →
    ¬ coveringDim (fixedSubMulAction (stabilizer G y) (sphere (0 : V) 1)) <
      coveringDim (fixedSubMulAction (stabilizer G y) M)
  /-- (b) The preimage of `B^L` lies in `C^L`. -/
  preimage_subset : ∀ p ∈ U, p ∈ cylinderFixed M H → p.1 ∈ N →
    F p ∈ fixedVec ρ (stabilizer G z.1) → p ∈ cylinderFixed M (stabilizer G z.1)
  /-- (d) The map is proper over a ball about the origin. -/
  isCompact : ∃ ε : ℝ, 0 < ε ∧
    IsCompact {p | p ∈ U ∧ p ∈ cylinderFixed M H ∧ p.1 ∈ N ∧ ‖F p‖ ≤ ε}

variable {ρ} [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [FiniteDimensional ℝ V]

/-- The coefficients of the normal model at `a` are those of the normal map `X`, up to one sign. -/
def SameCoefficients {K : Subgroup G} (X : NormalMap ρ M K) {a : M} (D : NormalDatum ρ a) : Prop :=
  stabilizer G a = K ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    ∀ (H : Subgroup G) (r : FixedRow ρ M H) (g : G) (hg : ∀ h ∈ H, g⁻¹ * h * g ∈ stabilizer G a)
      (hg' : ∀ h ∈ H, g⁻¹ * h * g ∈ K), r.coeff D.model hg = ε * coefficient X r g hg'

/-- **The splitting of the map near a zero** `z = (x, s₀)` of orbit type `(K)`, condition (iii) of
Lemma 3.8. There is a tube `e : T → M` at a translate `g x` with isotropy group `K`, and a
`K`-equivariant map `c` of the normal directions of `T^K` to the orthogonal complement of `V^K`
without zeros outside `0`, such that

`F (g⁻¹ e (u + v), s) = F (g⁻¹ e (u), s) + g⁻¹ c v`

for `u ∈ T^K`, `v` orthogonal to `T^K`, and `(u + v, s)` near `(0, s₀)`. So the map is, on the
invariant neighbourhood `g⁻¹ e (T) × [0, 1]` of `z`, the product of its restriction to `C^K` and of
the map `c` on the discs `D^l` orthogonal to `C^K`, and similarly on `C^H` for `H ≤ K`. The degrees
of `c` on the fixed sets are the numbers `α(K, H)` of the normal map `X`, up to one sign. The
formula is stated for the points over the subset `N` of `M`. -/
def ZeroSplitting {K : Subgroup G} (X : NormalMap ρ M K) (N : Set M) (F : M × I → V) (z : M × I) :
    Prop :=
  ∃ (g : G) (D : NormalDatum ρ (g • z.1)), SameCoefficients X D ∧
    ∀ᶠ p : D.T × I in 𝓝 (0, z.2), g⁻¹ • D.tube.e p.1 ∈ N →
      F (g⁻¹ • D.tube.e p.1, p.2) =
        F (g⁻¹ • D.tube.e (D.tube.proj p.1), p.2) + ρ g⁻¹ (D.model.c p.1)

/-- **The conditions (i)–(v) of Lemma 3.8** (p. 63) for a map `F`, over the closed invariant subset
`N` of `M`. The set `A` is the part on which a homotopy without zeros is given; it is empty in the
printed statement. The normal maps `X` are those which define the numbers `α(K, H)`. -/
structure ZeroConditions
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (A N : Set M) (F : M × I → V) : Prop where
  /-- (i) There is a neighbourhood `U` of `C^{>H}`, invariant under the normalizer of `H`, such that
  the zeros of `F` in `U ∩ C^H` lie in `C^{>H}`. -/
  i : ∀ H : Subgroup G, ∃ U : Set (M × I), IsOpen U ∧ cylinderAbove M H ⊆ U ∧
    (∀ g ∈ Subgroup.normalizer (H : Set G), ∀ p ∈ U, (g • p.1, p.2) ∈ U) ∧
    ∀ p ∈ U, p ∈ cylinderFixed M H → p.1 ∈ N → F p = 0 → p ∈ cylinderAbove M H
  /-- (ii) The connected components of the set `Γ` of the zeros in `C^{>H}` are points, and each of
  them has a neighbourhood with the conditions of Lemma 3.5. -/
  ii : ∀ (H : Subgroup G) (z : M × I), z ∈ cylinderAbove M H → z.1 ∈ N → F z = 0 →
    connectedComponentIn {p | p ∈ cylinderAbove M H ∧ p.1 ∈ N ∧ F p = 0} z = {z} ∧
      ∃ U, AdaptedNeighbourhood ρ A N F H z U
  /-- (iii), and the first alternative in (iv): for `(K)` in `O_*` the zeros in `C^K ∖ C^{>K}` are
  finite in number, and the map splits near each of them. -/
  iii : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
    {p : M × I | p.1 ∈ N ∧ stabilizer G p.1 = L.1.out ∧ F p = 0}.Finite ∧
      ∀ z : M × I, z.1 ∈ N → stabilizer G z.1 = L.1.out → F z = 0 → ZeroSplitting (X L) N F z
  /-- (v) There is no zero at a point whose isotropy group `K` has `dim C^K < dim B^K`. -/
  v : ∀ x ∈ N, ∀ s, coveringDim (fixedSubMulAction (stabilizer G x) M) <
    coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) → F (x, s) ≠ 0

omit [CompactSpace M] [ContinuousConstSMul G M] in
theorem isClosed_cylinderFixed [ContinuousConstSMul G M] (H : Subgroup G) :
    IsClosed (cylinderFixed M H) :=
  (isClosed_fixedSet H).preimage continuous_fst

/-- The conditions over a set hold over each closed subset. So a map with the conditions can be
restricted to the stages of a filtration. -/
theorem ZeroConditions.mono
    {X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out}
    {A N N' : Set M} {F : M × I → V} (h : ZeroConditions X A N F) (hN' : IsClosed N')
    (hN : N' ⊆ N) : ZeroConditions X A N' F where
  i H := by
    obtain ⟨U, h1, h2, h3, h4⟩ := h.i H
    exact ⟨U, h1, h2, h3, fun p hp hH hpN => h4 p hp hH (hN hpN)⟩
  ii H z hz hzN hF := by
    obtain ⟨h1, U, hU⟩ := h.ii H z hz (hN hzN) hF
    refine ⟨?_, U, ⟨hU.isOpen, hU.mem, hU.isPreconnected,
      fun K h2 h3 p hp hpN => hU.mapsTo K h2 h3 p hp (hN hpN), hU.not_subset, hU.not_excess,
      fun p hp hH hpN => hU.preimage_subset p hp hH (hN hpN), ?_⟩⟩
    · refine Subset.antisymm ?_ (singleton_subset_iff.2 (mem_connectedComponentIn ⟨hz, hzN, hF⟩))
      have h2 : {p | p ∈ cylinderAbove M H ∧ p.1 ∈ N' ∧ F p = 0} ⊆
          {p | p ∈ cylinderAbove M H ∧ p.1 ∈ N ∧ F p = 0} :=
        fun p hp => ⟨hp.1, hN hp.2.1, hp.2.2⟩
      exact (connectedComponentIn_mono z h2).trans h1.subset
    · obtain ⟨ε, hε, hc⟩ := hU.isCompact
      refine ⟨ε, hε, ?_⟩
      have he : {p | p ∈ U ∧ p ∈ cylinderFixed M H ∧ p.1 ∈ N' ∧ ‖F p‖ ≤ ε} =
          {p | p ∈ U ∧ p ∈ cylinderFixed M H ∧ p.1 ∈ N ∧ ‖F p‖ ≤ ε} ∩ Prod.fst ⁻¹' N' := by
        ext p
        exact ⟨fun hp => ⟨⟨hp.1, hp.2.1, hN hp.2.2.1, hp.2.2.2⟩, hp.2.2.1⟩,
          fun hp => ⟨hp.1.1, hp.1.2.1, hp.2, hp.1.2.2.2⟩⟩
      rw [he]
      exact hc.inter_right (hN'.preimage continuous_fst)
  iii L := ⟨(h.iii L).1.subset fun p hp => ⟨hN hp.1, hp.2⟩, fun z hz hs hF => by
    obtain ⟨g, D, h1, h2⟩ := (h.iii L).2 z (hN hz) hs hF
    exact ⟨g, D, h1, h2.mono fun p hp hpN => hp (hN hpN)⟩⟩
  v x hx := h.v x (hN hx)

/-! ### Neighbourhoods of the zeros -/

omit [CompactSpace M] [FiniteDimensional ℝ V] in
/-- **The conditions of Lemma 3.5 near a zero with product form.** -/
theorem exists_adaptedNeighbourhood {A : Set M}
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    {F : C(M × I, V)} (hF : ∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s)))
    (hfin : {p | F p = 0}.Finite) (h0 : ∀ x, F (x, 0) ≠ 0) {z : M × I} (hz : F z = 0) {g : G}
    (D : NormalDatum ρ (g • z.1)) (hD : D.ProductForm F z.2) (H : Subgroup G) :
    ∃ U, AdaptedNeighbourhood ρ A univ F H z U := by
  obtain ⟨x, s₀⟩ := z
  change NormalDatum ρ (g • x) at D
  change D.ProductForm F s₀ at hD
  let j : D.T × I → M × I := fun p => (g⁻¹ • D.tube.e p.1, p.2)
  have hj : IsOpenEmbedding j :=
    ((Homeomorph.smul g⁻¹).isOpenEmbedding.comp D.tube.isOpenEmbedding).prodMap .id
  have hj0 : j (0, s₀) = (x, s₀) := by
    change (g⁻¹ • D.tube.e 0, s₀) = _
    rw [D.tube.apply_zero, inv_smul_smul]
  have hs₀ : s₀ ≠ 0 := by
    rintro rfl
    exact h0 x hz
  have hmaps (K : Subgroup G) (p) (hp : p ∈ cylinderFixed M K) :
      F p ∈ fixedVec ρ K := fun k hk => by
    rw [← Prod.mk.eta (p := p), ← hF, hp k hk]
  have hst (t : D.T) (s : I) :
      j (t, s) ∈ cylinderFixed M (stabilizer G x) ↔ t ∈ D.tube.fix := by
    rw [LinearTube.mem_fix]
    constructor
    · intro h k
      apply D.tube.isOpenEmbedding.injective
      rw [D.tube.apply_smul]
      have h1 : g⁻¹ * k * g ∈ stabilizer G x := by
        have := k.2
        rw [mem_stabilizer_iff] at this ⊢
        rw [mul_smul, mul_smul, this, inv_smul_smul]
      have h2 : (g⁻¹ * k * g) • g⁻¹ • D.tube.e t = g⁻¹ • D.tube.e t := h _ h1
      rwa [mul_smul, mul_smul, smul_inv_smul, smul_left_cancel_iff] at h2
    · intro h k hk
      have h1 : g * k * g⁻¹ ∈ stabilizer G (g • x) := by
        rw [mem_stabilizer_iff] at hk ⊢
        rw [mul_smul, mul_smul, inv_smul_smul, hk]
      have h2 : D.tube.e t = (g * k * g⁻¹) • D.tube.e t := by
        rw [← D.tube.apply_smul ⟨_, h1⟩ t, h]
      change k • g⁻¹ • D.tube.e t = g⁻¹ • D.tube.e t
      conv_rhs => rw [h2]
      rw [mul_smul, mul_smul, inv_smul_smul]
  -- the size of the neighbourhood
  have hev : ∀ᶠ p : D.T × I in 𝓝 (0, s₀), (F (j p) = 0 → p = (0, s₀)) ∧ p.2 ≠ 0 ∧
      F (D.tube.e p.1, p.2) = F (D.tube.e (D.tube.proj p.1), p.2) + D.model.c p.1 := by
    refine Eventually.and ?_ (Eventually.and ?_ hD)
    · have h1 : ∀ᶠ q in 𝓝 (j (0, s₀)), ∀ w ∈ {p | F p = 0}, w ≠ j (0, s₀) → q ≠ w := by
        refine (eventually_all_finite hfin).2 fun w _ => ?_
        by_cases h : w = j (0, s₀)
        · exact Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [isOpen_ne.mem_nhds (Ne.symm h)] with q hq _
          exact hq
      filter_upwards [(hj.continuous.tendsto _).eventually h1] with p hp h2
      by_contra h
      exact hp _ h2 (fun h' => h (hj.injective h')) rfl
    · exact continuous_snd.continuousAt.eventually_ne hs₀
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  have hK : IsCompact (closedBall ((0 : D.T), s₀) r) := by
    rw [← closedBall_prod_same]
    exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨ε, hε, hεS⟩ := exists_pos_lt_of_isCompact (hK.diff isOpen_ball) (g := fun p => ‖F (j p)‖)
    (F.continuous.comp hj.continuous).norm fun p hp => norm_pos_iff.2 fun h => hp.2 (by
      rw [(hball hp.1).1 h]
      exact mem_ball_self hr)
  refine ⟨j '' ball (0, s₀) r, hj.isOpenMap _ isOpen_ball, ⟨_, mem_ball_self hr, hj0⟩, ?_,
    fun K _ _ p hp _ => hmaps K p hp, fun K _ hK => ⟨0, fun k hk => hK hk, ?_⟩,
    fun y hy _ _ => not_lt.2 (hd y hy), ?_, ε, hε, ?_⟩
  · -- the connected intersection with `C^L`
    have h1 : cylinderFixed M (stabilizer G x) ∩ j '' ball (0, s₀) r =
        (fun q : D.tube.fix × I => j (q.1, q.2)) '' (ball 0 r ×ˢ ball s₀ r) := by
      ext q
      constructor
      · rintro ⟨h2, ⟨t, s⟩, h3, rfl⟩
        rw [← ball_prod_same] at h3
        exact ⟨(⟨t, (hst t s).1 h2⟩, s), ⟨by simpa using h3.1, h3.2⟩, rfl⟩
      · rintro ⟨⟨u, s⟩, ⟨h2, h3⟩, rfl⟩
        refine ⟨(hst u s).2 u.2, (u, s), ?_, rfl⟩
        rw [← ball_prod_same]
        exact ⟨by simpa using h2, h3⟩
    change IsPreconnected (cylinderFixed M (stabilizer G x) ∩ _)
    rw [h1]
    refine IsPreconnected.image (.prod (convex_ball _ _).isPreconnected ?_) _
      (hj.continuous.comp (by fun_prop)).continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    have h2 : Subtype.val '' ball s₀ r = ball (s₀ : ℝ) r ∩ Icc 0 1 := by
      ext t
      exact ⟨fun ⟨s, h, h'⟩ => h' ▸ ⟨h, s.2⟩, fun h => ⟨⟨t, h.2⟩, h.1, rfl⟩⟩
    rw [h2]
    exact ((convex_ball _ _).inter (convex_Icc _ _)).isPreconnected
  · rintro ⟨p, hp, h⟩
    exact (hball (ball_subset_closedBall hp)).2.1 (congrArg Prod.snd h)
  · rintro _ ⟨⟨t, s⟩, hp, rfl⟩ - - h
    refine (hst t s).2 (D.model.mem_of_c_eq_zero t ?_)
    have h1 : F (j (t, s)) = ρ g⁻¹ (F (D.tube.e t, s)) := hF _ _ _
    have h2 : F (D.tube.e t, s) ∈ fixedVec ρ (stabilizer G (g • x)) := fun k hk => by
      have h4 : g⁻¹ * k * g ∈ stabilizer G x := by
        rw [mem_stabilizer_iff] at hk ⊢
        rw [mul_smul, mul_smul, hk, inv_smul_smul]
      have h5 := h _ h4
      rwa [h1, ← rep_mul_apply, mul_inv_cancel_right, rep_mul_apply,
        (ρ g⁻¹).injective.eq_iff] at h5
    have h3 : D.model.c t ∈ fixedVec ρ (stabilizer G (g • x)) := by
      have h4 := (hball (ball_subset_closedBall hp)).2.2
      rw [← sub_eq_iff_eq_add'] at h4
      rw [← h4]
      exact sub_mem h2 (D.tube.apply_e_mem hF _ _)
    exact Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ h3 (D.model.c_mem t)
  · have h1 : IsCompact (j '' (closedBall (0, s₀) r ∩ {p | ‖F (j p)‖ ≤ ε})) :=
      (hK.inter_right (isClosed_le (F.continuous.comp hj.continuous).norm continuous_const)).image
        hj.continuous
    convert h1.inter_right (isClosed_cylinderFixed (M := M) H) using 1
    ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h2, -, h3⟩
      exact ⟨⟨p, ⟨ball_subset_closedBall hp, h3⟩, rfl⟩, h2⟩
    · rintro ⟨⟨p, ⟨hp, h3⟩, rfl⟩, h2⟩
      refine ⟨⟨p, ?_, rfl⟩, h2, mem_univ _, h3⟩
      by_contra h
      exact (hεS p ⟨hp, h⟩).not_ge h3

/-! ### The lemma -/

/-- A stage of the filtration of `M` by orbit types, relative to `A`: a closed invariant set which
contains `A`, and with each point `x` outside `A` all points whose isotropy group contains that
of `x`. -/
structure IsStage (G : Type*) [Group G] {M : Type} [TopologicalSpace M] [MulAction G M]
    (A N : Set M) : Prop where
  isClosed : IsClosed N
  smul_mem : ∀ g : G, ∀ x ∈ N, g • x ∈ N
  subset : A ⊆ N
  mem : ∀ x ∈ N, x ∉ A → ∀ y, stabilizer G x ≤ stabilizer G y → y ∈ N

section Lemma

variable [Finite G]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)

include hρ

omit [Finite G] in
/-- The orbit types of the points at which the dimensions in the tubes are equal belong to `O_*`. -/
theorem mem_equalDimensionTypes_of_dimEq (hM : IsLocallyLinear G M) {x : M}
    (hd : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) (hx : DimEq ρ x) :
    orbitTypeOf G x ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) := by
  have := hM.metrizableSpace
  have := continuousConstSMul_unitSphere hρ
  exact (mem_equalDimensionTypes_iff M _).mpr
    ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩, coveringDim_eq_of_dimEq hρ hd hx⟩

omit [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MulAction G (sphere (0 : V) 1)] [Finite G]
  [TopologicalSpace M] hρ in
/-- Each orbit contains a point whose isotropy group is the chosen representative of the type. -/
theorem exists_stabilizer_smul_eq_out (x : M) : ∃ g : G,
    stabilizer G (g • x) = (orbitTypeOf G x).out := by
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.mp (OrbitType.mk_out (orbitTypeOf G x)).symm
  exact ⟨g, (stabilizer_smul_eq_stabilizer_map_conj g x).trans hg⟩

omit [Finite G] in
/-- Normal models with the coefficients `α(K, H)` of the given normal maps at all points at which
the dimensions are equal. -/
theorem exists_sameCoefficients (hM : IsLocallyLinear G M)
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    {x : M} (hd : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) (hx : DimEq ρ x) :
    ∃ (y : M) (D : NormalDatum ρ y), y ∈ orbit G x ∧ ∃ L, SameCoefficients (X L) D := by
  let L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) :=
    ⟨_, mem_equalDimensionTypes_of_dimEq hρ hM hd hx⟩
  obtain ⟨g, hg⟩ := exists_stabilizer_smul_eq_out (G := G) x
  have key (K : Subgroup G) (hgK : stabilizer G (g • x) = K) (Y : NormalMap ρ M K)
      (hK : IsPreconnected (fixedSubMulAction K M : Set M)) :
      ∃ D : NormalDatum ρ (g • x), SameCoefficients Y D := by
    subst hgK
    obtain ⟨T, _, _, _, τ, hτ⟩ := hM (g • x)
    obtain ⟨D, ε, hε, h⟩ := exists_normalModel_of_isConnected hK (fun y hy => by
      obtain ⟨S, i₁, i₂, i₃, χ, -⟩ := hM y
      exact ⟨S, i₁, i₂, i₃, ⟨χ.restrict fun k hk => hy k hk⟩⟩) Y.model τ
    exact ⟨{ T := T, tube := τ, isTube := hτ, model := D }, rfl, ε, hε,
      fun H r g' hg _ => h H g' r hg⟩
  obtain ⟨D, hD⟩ := key _ hg (X L) (hK L.1 L.2)
  exact ⟨_, D, ⟨g, rfl⟩, L, hD⟩

omit [Finite G] in
/-- **The conditions (i)–(v) for a map with finitely many zeros of product form.** -/
theorem zeroConditions_of_hasProductZeros (hM : IsLocallyLinear G M) {A : Set M}
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    {F : C(M × I, V)}
    (hF : HasProductZeros (fun _ D => ∃ L, SameCoefficients (X L) D) A F) :
    ZeroConditions X A univ F where
  i H := by
    have h0 : {p : M × I | stabilizer G p.1 = H ∧ F p = 0}.Finite :=
      hF.finite.subset fun p hp => hp.2
    refine ⟨{p | stabilizer G p.1 = H ∧ F p = 0}ᶜ, h0.isClosed.isOpen_compl, fun p hp h => hp.2 h.1,
      fun g hg p hp h => hp ⟨?_, ?_⟩, fun p hp hH _ h => ⟨hH, fun h' => hp ⟨h', h⟩⟩⟩
    · have h1 := h.1
      rw [stabilizer_smul_eq_stabilizer_map_conj] at h1
      have h2 := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
      exact Subgroup.map_injective (MulAut.conj g).injective (h1.trans h2.symm)
    · have h1 : F (g • p.1, p.2) = 0 := h.2
      rwa [hF.equivariant, map_eq_zero_iff _ (ρ g).injective] at h1
  ii H z hz _ h := by
    refine ⟨?_, ?_⟩
    · have h1 : {p : M × I | p ∈ cylinderAbove M H ∧ p.1 ∈ univ ∧ F p = 0}.Finite :=
        hF.finite.subset fun p (hp : _ ∧ _ ∧ _) => hp.2.2
      have h2 := mem_connectedComponentIn (F := {p | p ∈ cylinderAbove M H ∧ p.1 ∈ univ ∧ F p = 0})
        ⟨hz, trivial, h⟩
      exact (h1.countable.isTotallyDisconnected _ (connectedComponentIn_subset _ _)
        isPreconnected_connectedComponentIn).eq_singleton_of_mem h2
    · obtain ⟨_, D, ⟨g, rfl⟩, -, hD⟩ := hF.exists_productForm z.1 z.2 h
      exact exists_adaptedNeighbourhood hd hF.equivariant hF.finite hF.ne_zero_left h D hD H
  iii L := by
    refine ⟨hF.finite.subset fun p hp => hp.2.2, fun z _ hs h => ?_⟩
    obtain ⟨_, D, ⟨g, rfl⟩, ⟨L', hL'⟩, hD⟩ := hF.exists_productForm z.1 z.2 h
    have hLL : L' = L := Subtype.ext (by
      rw [← OrbitType.mk_out L'.1, ← hL'.1, ← OrbitType.mk_out L.1, ← hs]
      exact orbitTypeOf_smul (G := G) g z.1)
    subst hLL
    refine ⟨g, D, hL', hD.mono fun p hp _ => ?_⟩
    rw [hF.equivariant, hF.equivariant, hp, map_add]
  v x _ s hlt h := by
    obtain ⟨_, D, ⟨g, rfl⟩, -, -⟩ := hF.exists_productForm x s h
    have := hM.metrizableSpace
    have := continuousConstSMul_unitSphere hρ
    have hgx : g • x ∉ A := fun h' => hF.ne_zero _ h' s (by rw [hF.equivariant, h, map_zero])
    have h1 : finrank ℝ D.tube.fix + 1 = finrank ℝ (fixedVec ρ (stabilizer G (g • x))) := by
      rw [← D.model.A.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_self]
    have h2 := coveringDim_eq_of_dimEq hρ (hd _ hgx) ⟨D.T, _, _, inferInstance, D.tube, h1⟩
    have h3 : OrbitType.mk (stabilizer G (g • x)) = OrbitType.mk (stabilizer G x) :=
      orbitTypeOf_smul (G := G) g x
    rw [coveringDim_fixed_of_orbitType_eq M h3,
      coveringDim_fixed_of_orbitType_eq (sphere (0 : V) 1) h3] at h2
    exact hlt.ne h2

/-- **Lemma 3.8, condition (vi)** (p. 63), under the condition `dim M^K ≤ dim S^K` for the isotropy
groups `K` of the points of `M` outside `A`. Let `N` be a stage of the filtration of `M` by orbit
types, and let `F₀` be an equivariant map from `N × [0, 1]` to the unit ball with the conditions
(i)–(v) which agrees with `Φ` and `Ψ` at the ends and with the homotopy `h` on `A × [0, 1]`. There
is an equivariant map on `M × [0, 1]` with the conditions (i)–(v) which extends `F₀`, `Φ` and `Ψ`.
By `ZeroConditions.mono` its restriction to the next stage is an extension with the same
conditions. -/
theorem lemma_3_8_vi (hM : IsLocallyLinear G M) {A N : Set M} (hN : IsStage G A N)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (F₀ : M × I → V)
    (hc : ContinuousOn F₀ (N ×ˢ univ))
    (hF₀ : ∀ (g : G), ∀ x ∈ N, ∀ s, F₀ (g • x, s) = ρ g (F₀ (x, s)))
    (hb : ∀ x ∈ N, ∀ s, ‖F₀ (x, s)‖ ≤ 1) (h0 : ∀ x ∈ N, F₀ (x, 0) = Φ x)
    (h1 : ∀ x ∈ N, F₀ (x, 1) = Ψ x) (hA : ∀ x ∈ A, ∀ s, ‖F₀ (x, s)‖ = 1)
    (hZ : ZeroConditions X A N F₀) :
    ∃ F : C(M × I, V), (∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ x, F (x, 0) = Φ x) ∧ (∀ x, F (x, 1) = Ψ x) ∧ (∀ x ∈ N, ∀ s, F (x, s) = F₀ (x, s)) ∧
      ZeroConditions X A univ F := by
  have := hM.metrizableSpace
  have hdim (x) (hx : x ∉ A) : DimLE ρ x := dimLE_of_coveringDim_le hρ (hd x hx)
  have hc' : Continuous fun p : N × I => F₀ (p.1, p.2) :=
    hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, trivial⟩
  obtain ⟨F₁, hF₁, h2, h3, h4⟩ := exists_equivariant_extension_ends (isEquiv_of_smul hρ hΦ)
    (isEquiv_of_smul hρ hΨ) hN.isClosed hN.smul_mem ⟨_, hc'⟩ (fun g x s => hF₀ g x x.2 s)
    (fun x => h0 x x.2) fun x => h1 x x.2
  have h5 (x) (hx : x ∈ N) (s) : F₁ (x, s) = F₀ (x, s) := h4 ⟨x, hx⟩ s
  have hA0 (x) (hx : x ∈ A) (s) : F₁ (x, s) ≠ 0 := fun h => by
    have := hA x hx s
    rw [← h5 x (hN.subset hx), h, norm_zero] at this
    exact zero_ne_one this
  have htype (x) (hx : x ∈ N) (s) (h : F₁ (x, s) = 0) :
      orbitTypeOf G x ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) := by
    have := continuousConstSMul_unitSphere hρ
    refine (mem_equalDimensionTypes_iff M _).mpr ⟨orbitType_mk_mono bot_le, ⟨x, rfl⟩,
      (hd x fun h' => hA0 x h' s h).eq_of_not_lt fun h' => hZ.v x hx s h' ?_⟩
    rw [← h5 x hx, h]
  have hfin : {p | p.1 ∈ N ∧ F₁ p = 0}.Finite := by
    have := (equalDimensionTypes_finite M (sphere (0 : V) 1) (⊥ : Subgroup G)).to_subtype
    refine (finite_iUnion fun q : G × equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G) =>
      ((hZ.iii q.2).1.image fun p : M × I => (q.1⁻¹ • p.1, p.2))).subset ?_
    rintro ⟨x, s⟩ ⟨hx, h⟩
    obtain ⟨g, hg⟩ := exists_stabilizer_smul_eq_out (G := G) x
    refine mem_iUnion.2 ⟨(g, ⟨_, htype x hx s h⟩), (g • x, s),
      ⟨hN.smul_mem g x hx, hg, ?_⟩, Prod.ext (inv_smul_smul g x) rfl⟩
    rw [hF₀ g x hx, ← h5 x hx, h, map_zero]
  obtain ⟨F, hF, h6, h7, h8⟩ := exists_extension_of_productFormOn
    (P := fun _ D => ∃ L, SameCoefficients (X L) D) hM hdim
    (fun x hx hx' => exists_sameCoefficients hρ hM hK X (hd x hx) hx') hN.isClosed hN.smul_mem
    hN.subset hF₁ (fun x => by rw [h2]; exact mem_sphere_zero_iff_norm.1 (Φ x).2)
    (fun x => by rw [h3]; exact mem_sphere_zero_iff_norm.1 (Ψ x).2)
    (fun x hx s => by rw [h5 x hx]; exact hb x hx s) hA0 hfin fun x hx s h => by
      obtain ⟨g, hg⟩ := exists_stabilizer_smul_eq_out (G := G) x
      have hgx := hN.smul_mem g x hx
      obtain ⟨g', D, hD, h9⟩ := (hZ.iii ⟨_, htype x hx s h⟩).2 (g • x, s) hgx hg
        (by rw [hF₀ g x hx, ← h5 x hx, h, map_zero])
      have hnear (u : D.tube.fix) : D.tube.e u ∈ N := by
        have hA' : g' • g • x ∉ A := fun h' => by
          refine hA0 _ h' s ?_
          rw [hF₁, hF₁, h, map_zero, map_zero]
        exact hN.mem _ (hN.smul_mem g' _ hgx) hA' _ (stabilizer_e_fix D.isTube u).ge
      refine ⟨g' • g • x, D, ⟨g' * g, mul_smul _ _ _⟩, ⟨_, hD⟩, .of_forall hnear, ?_⟩
      filter_upwards [h9] with p hp hpN
      have h10 := hp (hN.smul_mem _ _ hpN)
      rw [← h5 _ (hN.smul_mem _ _ hpN), ← h5 _ (hN.smul_mem _ _ (hnear _)), hF₁, hF₁,
        ← map_add] at h10
      exact (ρ g'⁻¹).injective h10
  exact ⟨F, hF.equivariant, hF.norm_le, fun x => (h6 x).trans (h2 x), fun x => (h7 x).trans (h3 x),
    fun x hx s => (h8 x hx s).trans (h5 x hx s), zeroConditions_of_hasProductZeros hρ hM hd X hF⟩

/-- **Lemma 3.8** (pp. 62–63), under the condition `dim M^K ≤ dim S^K` for the isotropy groups `K`
of the points of `M` outside a closed invariant set `A`. Let `Φ` and `Ψ` be equivariant maps from
`M` to the unit sphere `S` of `V`, and let `h` be an equivariant homotopy between their restrictions
to `A`. There is an equivariant map `F` from `C = M × [0, 1]` to the unit ball which extends `Φ`,
`Ψ` and `h` and satisfies the conditions (i)–(v). Condition (vi) is `lemma_3_8_vi`. In the printed
statement `A` is empty, and there is no condition on the dimensions. -/
theorem lemma_3_8 (hM : IsLocallyLinear G M) {A : Set M} (hA : IsClosed A)
    (hAi : ∀ g : G, ∀ x ∈ A, g • x ∈ A)
    (hd : ∀ x ∉ A, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (hK : ∀ L ∈ equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G),
      IsPreconnected (fixedSubMulAction L.out M : Set M))
    (X : ∀ L : equalDimensionTypes M (sphere (0 : V) 1) (⊥ : Subgroup G), NormalMap ρ M L.1.out)
    (Φ Ψ : C(M, sphere (0 : V) 1)) (hΦ : ∀ (g : G) x, Φ (g • x) = g • Φ x)
    (hΨ : ∀ (g : G) x, Ψ (g • x) = g • Ψ x) (h : C(A × I, sphere (0 : V) 1))
    (hh : ∀ (g : G) (x : A) s, h (⟨g • x, hAi g x x.2⟩, s) = g • h (x, s))
    (h0 : ∀ x : A, h (x, 0) = Φ x) (h1 : ∀ x : A, h (x, 1) = Ψ x) :
    ∃ F : C(M × I, V), (∀ (g : G) x s, F (g • x, s) = ρ g (F (x, s))) ∧ (∀ p, ‖F p‖ ≤ 1) ∧
      (∀ x, F (x, 0) = Φ x) ∧ (∀ x, F (x, 1) = Ψ x) ∧ (∀ (x : A) s, F (x, s) = h (x, s)) ∧
      ZeroConditions X A univ F := by
  have := hM.metrizableSpace
  obtain ⟨F, hF, h2, h3, h4⟩ := exists_extension_of_homotopy
    (P := fun _ D => ∃ L, SameCoefficients (X L) D) hM hA hAi
    (fun x hx => dimLE_of_coveringDim_le hρ (hd x hx))
    (fun x hx hx' => exists_sameCoefficients hρ hM hK X (hd x hx) hx') (isEquiv_of_smul hρ hΦ)
    (isEquiv_of_smul hρ hΨ) h (fun g x s => by rw [hh, hρ]) h0 h1
  exact ⟨F, hF.equivariant, hF.norm_le, h2, h3, h4, zeroConditions_of_hasProductZeros hρ hM hd X hF⟩

end Lemma

end KushkuleyBalanov
