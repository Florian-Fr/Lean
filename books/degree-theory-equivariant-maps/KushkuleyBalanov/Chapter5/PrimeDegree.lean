module

public import KushkuleyBalanov.Chapter3.DegreeFormula
public import TopComb.Index.PrimeDegree.FixedSetCriterion

/-!
# Chapter 5, Theorem 5.8 and Corollary 5.5

A. Kushkuley and Z. Balanov, *Geometric Methods in Degree Theory for Equivariant Maps*,
pp. 122–123. Let a finite `p`-group `G` act on a closed connected oriented manifold `M` with
connected fixed sets `M^H`, and let `V` be an orthogonal representation such that `M` and the unit
sphere `S(V)` have the same dimension `n ≥ 1`.

* `theorem_5_8`: the existence of an equivariant map `f : M → S(V)` with `deg f ≢ 0 (mod p)` is
  equivalent to conditions on the fixed sets `M^H` for all subgroups `H`, and to the same conditions
  for the minimal orbit types `(H)`.
* `corollary_5_5`: if `M^G` is not empty, the condition is that `dim M^G = dim S(V^G)` and that the
  representations of `G` on the normal spaces of `M^G` and on the orthogonal complement of `V^G`
  have irreducible components which are conjugate in pairs.
* `corollary_5_5_exists`, `theorem_5_8_dim`: the implications which do not use an orientation of the
  fixed sets.

## The form of the statements

*The dimensions.* In (a) the inequality `dim M^K ≤ dim S(V^K)` is required for the isotropy groups
`K` of the points of `M`. This is the condition under which the congruences of Corollary 3.2 are
used, see `corollary_3_2`. In (b) and (c) the equality `dim M^H = dim S(V^H)` is part of the
condition on `H` (`PrimeFixedMap`). The book uses this equality to select the subgroups `H` to which
(b) and (c) apply. In Corollary 5.5 the condition (a) contains the same inequality.

*The points of (b) and (c).* The condition on the representations of `H` is stated for all points
`x` of `M^H`. If it holds at one point, it holds at all of them, since it is a condition on the
dimensions of the sets `M^K` for `K ≤ H`,
`TopComb.OrbitDegree.LinearTube.conjugateInPairs_iff_coveringDim`. The normal space of `M^H` at `x`
is the orthogonal complement of the fixed vectors in the representation `T` of a linear chart at `x`
(`TopComb.OrbitDegree.complementRep`).

*Manifolds and orientations.* The action on `M` is assumed to be locally linear. Smooth actions have
this property, `TopComb.OrbitDegree.isLocallyLinear_of_contMDiff`. The degrees on the sets `M^H`
need orientations. They are given as data for the fixed sets of positive dimension, and are used
only for the implication from (a) to (b). For odd `p` the fixed sets of an oriented manifold are
orientable.

*The prime `p`.* The proofs hold for `p = 2` too, if the fixed sets are oriented.
-/

@[expose] public section

noncomputable section

open Set Topology Module Metric MulAction TauCeti TopComb TopComb.OrbitDegree

namespace KushkuleyBalanov

variable {G : Type} [Group G] {M V : Type} [TopologicalSpace M] [T2Space M]
  [CompactSpace M] [MulAction G M] [ContinuousConstSMul G M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {p : ℕ}

variable (M) in
/-- **Minimal orbit types.** `H` is an isotropy group of a point of `M`, and `M^H` contains no point
whose isotropy group is different from `H`. -/
def IsMinimalOrbitType (H : Subgroup G) : Prop :=
  (∃ x : M, stabilizer G x = H) ∧ ∀ x : M, H ≤ stabilizer G x → stabilizer G x = H

variable (M ρ p) in
/-- **The condition on `H` in Theorem 5.8 (b) and (c)**: `dim M^H = dim S(V^H)`; there is an
equivariant map `f_H : M^H → S(V^H)` for the group `W(H) = N(H)/H` with `deg f_H ≢ 0 (mod p)`; and
for each point `x` of `M^H` the representations of `H` on the normal space of `M^H` at `x` and on
the orthogonal complement of `V^H` have irreducible components which are conjugate in pairs. -/
structure PrimeFixedMap [MulAction G (sphere (0 : V) 1)] (H : Subgroup G) : Prop where
  dim_eq : coveringDim (fixedSubMulAction H M) =
    coveringDim (fixedSubMulAction H (sphere (0 : V) 1))
  exists_map : ∃ (r : FixedRow ρ M H)
    (f : C(fixedSubMulAction H M, sphere (0 : fixedVec ρ H) 1)), IsNormalizerEquiv ρ f ∧
      ¬ r.o.degree r.oS r.finrank_eq f ≡ 0 [ZMOD p]
  conjugate : ∀ (x : M) (T : Type) [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] (τ : LinearTube M T H x),
    IsometryRep.ConjugateInPairs (complementRep τ.rep) (complementRep (ρ.comp H.subtype))

variable [Finite G]

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [ContinuousConstSMul G M] in
/-- Each isotropy group is contained in the isotropy group of a minimal orbit type. -/
theorem exists_isMinimalOrbitType (x : M) :
    ∃ H : Subgroup G, stabilizer G x ≤ H ∧ IsMinimalOrbitType M H := by
  obtain ⟨H, h₁, ⟨y, rfl⟩, h₃⟩ :=
    (toFinite (range fun y : M => stabilizer G y)).exists_le_maximal (mem_range_self x)
  exact ⟨_, h₁, ⟨y, rfl⟩, fun z hz => le_antisymm (h₃ (mem_range_self z) hz) hz⟩

variable [Fact p.Prime] [MulAction G (sphere (0 : V) 1)]
  (hρ : ∀ (g : G) (x : sphere (0 : V) 1), ((g • x : sphere (0 : V) 1) : V) = ρ g x)
  (hG : IsPGroup p G) (hM : IsLocallyLinear G M)

include hρ hG hM

/-- **Theorem 5.8, from (a) to (b), the dimensions and the representations.** If `f : M → S(V)` is
an equivariant map with `deg f ≢ 0 (mod p)`, and if `dim M^K ≤ dim S(V^K)` for the isotropy groups
`K`, then `dim M^H = dim S(V^H)` for each subgroup `H` with nonempty connected fixed set. -/
theorem theorem_5_8_dim
    (hd : ∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
      coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)))
    (r : FixedRow ρ M ⊥) {f : C(M, sphere (0 : V) 1)} (hf : ∀ (g : G) x, f (g • x) = g • f x)
    (hp : ¬ r.deg f (isEquiv_of_smul hρ hf) ≡ 0 [ZMOD p]) {H : Subgroup G}
    (hH : IsPreconnected (fixedSubMulAction H M : Set M)) {x : M}
    (hx : x ∈ fixedSubMulAction H M) :
    coveringDim (fixedSubMulAction H M) =
      coveringDim (fixedSubMulAction H (sphere (0 : V) 1)) := by
  have := hM.metrizableSpace
  obtain ⟨T, _, _, _, τ, -⟩ := hM x
  let τ' : LinearTube M T H x := τ.restrict fun h hh => hx h hh
  exact (τ'.coveringDim_eq_iff hρ hM hH).mpr (finrank_fix_add_one_of_not_dvd hG hM
    (fun x => dimLE_of_coveringDim_le hρ (hd x)) _ r (fun h => hp (Int.modEq_zero_iff_dvd.mpr h))
    hH τ')

/-- **Theorem 5.8** (p. 122). Let a finite `p`-group `G` act locally linearly on the closed
connected oriented manifold `M`, let all sets `M^H` be connected, and let `V` be an orthogonal
representation whose unit sphere has the same positive dimension as `M`. The fixed sets of positive
dimension are oriented. The following conditions are equivalent:

(a) `dim M^K ≤ dim S(V^K)` for the isotropy groups `K` of the points of `M`, and there is an
equivariant map `f : M → S(V)` with `deg f ≢ 0 (mod p)`;

(b) for each subgroup `H` with nonempty `M^H`: `dim M^H = dim S(V^H)`, there is a `W(H)`-equivariant
map `f_H : M^H → S(V^H)` with `deg f_H ≢ 0 (mod p)`, and for each point `x` of `M^H` the
representations of `H` on the normal space of `M^H` at `x` and on the orthogonal complement of `V^H`
split into sums of pairwise conjugate irreducible representations;

(c) the condition in (b) holds for each minimal orbit type `(H)` of `M`. -/
theorem theorem_5_8 (hc : ∀ H : Subgroup G, IsPreconnected (fixedSubMulAction H M : Set M))
    (ho : ∀ (H : Subgroup G) (m : ℕ), coveringDim (fixedSubMulAction H M) = (m + 1 : ℕ) →
      Nonempty (OrientedFixedSet M H m))
    (r : FixedRow ρ M ⊥) :
    List.TFAE [
      (∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) ∧
        ∃ (f : C(M, sphere (0 : V) 1)) (hf : ∀ (g : G) x, f (g • x) = g • f x),
          ¬ r.deg f (isEquiv_of_smul hρ hf) ≡ 0 [ZMOD p],
      ∀ H : Subgroup G, (fixedSubMulAction H M : Set M).Nonempty → PrimeFixedMap M ρ p H,
      ∀ H : Subgroup G, IsMinimalOrbitType M H → PrimeFixedMap M ρ p H] := by
  have := hM.metrizableSpace
  have hchart (H : Subgroup G) (x : M) (hx : x ∈ fixedSubMulAction H M) : ∃ (T : Type)
      (_ : NormedAddCommGroup T) (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T),
      Nonempty (LinearTube M T H x) := by
    obtain ⟨T, i₁, i₂, i₃, τ, -⟩ := hM x
    exact ⟨T, i₁, i₂, i₃, ⟨τ.restrict fun h hh => hx h hh⟩⟩
  tfae_have 1 → 2 := by
    rintro ⟨hd, f, hf, hp⟩ H ⟨x, hx⟩
    have hp' : ¬ (p : ℤ) ∣ r.deg f (isEquiv_of_smul hρ hf) :=
      fun h => hp (Int.modEq_zero_iff_dvd.mpr h)
    have hd' (x : M) : DimLE ρ x := dimLE_of_coveringDim_le hρ (hd x)
    have hdim {K : Subgroup G} {y : M} (hy : y ∈ fixedSubMulAction K M) :=
      theorem_5_8_dim hρ hG hM hd r hf hp (hc K) hy
    refine ⟨hdim hx, ?_, fun y T _ _ _ τ => ?_⟩
    · obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hchart H x hx
      have h₁ := finrank_fix_add_one_of_not_dvd hG hM hd' _ r hp' (hc H) τ
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (finrank_fix_pos_of_not_dvd hG hM hd' _ r hp' (hc H) τ).ne'
      obtain ⟨R⟩ := ho H m (by rw [coveringDim_fixed_eq hM (hc H) τ, hm])
      have : ConnectedSpace (fixedSubMulAction H M) :=
        { isPreconnected_iff_preconnectedSpace.mp (hc H) with toNonempty := ⟨⟨x, hx⟩⟩ }
      obtain ⟨r'⟩ := R.exists_row (ρ := ρ) this (by rw [← h₁, hm])
      exact ⟨r', fixedMap H f (isEquiv_of_smul hρ hf), isNormalizerEquiv_fixedMap _, fun h =>
        not_dvd_deg_of_not_dvd hG hM hd' _ r hp' r' (Int.modEq_zero_iff_dvd.mp h)⟩
    · have hy : y ∈ fixedSubMulAction H M := τ.center_mem
      exact (τ.conjugateInPairs_iff_coveringDim hρ hM (fun K _ => hc K) (hdim hy)).mpr
        fun K hK => hdim fun k hk => hy k (hK hk)
  tfae_have 2 → 3 := fun h H ⟨⟨x, hx⟩, _⟩ => h H ⟨x, fun g hg => (hx.ge hg :)⟩
  tfae_have 3 → 1 := by
    intro h
    -- the dimensions of the fixed sets of the subgroups of the maximal isotropy groups
    have hdim {H K : Subgroup G} (hH : IsMinimalOrbitType M H) (hK : K ≤ H) :
        coveringDim (fixedSubMulAction K M) =
          coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) := by
      obtain ⟨y, hy⟩ := hH.1
      obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hchart H y fun g hg => hy.ge hg
      exact (τ.conjugateInPairs_iff_coveringDim hρ hM (fun K _ => hc K) (h H hH).dim_eq).mp
        ((h H hH).conjugate y T τ) K hK
    have hd (x : M) : coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1)) := by
      obtain ⟨H, h₁, hH⟩ := exists_isMinimalOrbitType (G := G) x
      exact (hdim hH h₁).le
    refine ⟨hd, ?_⟩
    obtain ⟨⟨x, -⟩⟩ := r.connectedSpace.toNonempty
    obtain ⟨H, -, hH⟩ := exists_isMinimalOrbitType (G := G) x
    obtain ⟨y, hy⟩ := hH.1
    obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hchart H y fun g hg => hy.ge hg
    obtain ⟨r', f, hf, hp⟩ := (h H hH).exists_map
    obtain ⟨F, hF, -, hFp⟩ := exists_not_dvd_deg_of_fixedMap (p := p) hρ hG hM hd
      (fun z hz => hH.2 z hz) τ (fun L => (τ.finrank_fixedVec_rep_iff hρ hM L (hc _)).mpr
        (hdim hH (Subgroup.map_subtype_le L))) r r' hf
      fun h => hp (Int.modEq_zero_iff_dvd.mpr h)
    exact ⟨F, fun g x => Subtype.ext ((hF g x).trans (hρ g _).symm),
      fun h => hFp (Int.modEq_zero_iff_dvd.mp h)⟩
  tfae_finish

/-- **Corollary 5.5, the existence of the map.** If `dim M^G = dim S(V^G)`, and if the
representations of `G` on the normal space of `M^G` at one point `x` and on the orthogonal
complement of `V^G` split into sums of pairwise conjugate irreducible representations, there is an
equivariant map `f : M → S(V)` with `deg f ≢ 0 (mod p)`, and `dim M^K = dim S(V^K)` for all
subgroups `K`. -/
theorem corollary_5_5_exists
    (hc : ∀ H : Subgroup G, IsPreconnected (fixedSubMulAction H M : Set M)) (r : FixedRow ρ M ⊥)
    (h : coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) =
      coveringDim (fixedSubMulAction (⊤ : Subgroup G) (sphere (0 : V) 1)))
    {x : M} {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    (τ : LinearTube M T (⊤ : Subgroup G) x)
    (hτ : IsometryRep.ConjugateInPairs (complementRep τ.fullRep) (complementRep ρ)) :
    (∀ K : Subgroup G, coveringDim (fixedSubMulAction K M) =
      coveringDim (fixedSubMulAction K (sphere (0 : V) 1))) ∧
    ∃ (f : C(M, sphere (0 : V) 1)) (hf : ∀ (g : G) x, f (g • x) = g • f x),
      ¬ r.deg f (isEquiv_of_smul hρ hf) ≡ 0 [ZMOD p] := by
  have := hM.metrizableSpace
  have hd (K : Subgroup G) : coveringDim (fixedSubMulAction K M) =
      coveringDim (fixedSubMulAction K (sphere (0 : V) 1)) ↔
        finrank ℝ (fixedVec τ.fullRep K) + 1 = finrank ℝ (fixedVec ρ K) := by
    rw [(τ.restrict le_top).coveringDim_eq_iff hρ hM (hc K), τ.fixedVec_fullRep]
  have h₁ := (conjugateInPairs_complementRep_iff ((hd ⊤).mp h)).mp hτ
  refine ⟨fun K => (hd K).mpr (h₁ K), ?_⟩
  obtain ⟨f, hf, hp⟩ := τ.exists_not_dvd_deg_collapse hG h₁ r
  exact ⟨f, fun g x => Subtype.ext ((hf g x).trans (hρ g _).symm),
    fun h => hp (Int.modEq_zero_iff_dvd.mp h)⟩

/-- **Corollary 5.5** (p. 123). Let a finite `p`-group `G` act locally linearly on the closed
connected oriented manifold `M`, let all sets `M^H` be connected, let `M^G` be nonempty, and let `V`
be an orthogonal representation whose unit sphere has the same positive dimension as `M`. The
following conditions are equivalent:

(a) `dim M^K ≤ dim S(V^K)` for the isotropy groups `K` of the points of `M`, and there is an
equivariant map `f : M → S(V)` with `deg f ≢ 0 (mod p)`;

(b) `dim M^G = dim S(V^G)`, and for each point `x` of `M^G` the representations of `G` on the normal
space of `M^G` at `x` and on the orthogonal complement of `V^G` are sums of pairwise conjugate
irreducible representations. -/
theorem corollary_5_5 (hc : ∀ H : Subgroup G, IsPreconnected (fixedSubMulAction H M : Set M))
    (hx : (fixedPoints G M).Nonempty) (r : FixedRow ρ M ⊥) :
    ((∀ x : M, coveringDim (fixedSubMulAction (stabilizer G x) M) ≤
        coveringDim (fixedSubMulAction (stabilizer G x) (sphere (0 : V) 1))) ∧
      ∃ (f : C(M, sphere (0 : V) 1)) (hf : ∀ (g : G) x, f (g • x) = g • f x),
        ¬ r.deg f (isEquiv_of_smul hρ hf) ≡ 0 [ZMOD p]) ↔
    coveringDim (fixedSubMulAction (⊤ : Subgroup G) M) =
        coveringDim (fixedSubMulAction (⊤ : Subgroup G) (sphere (0 : V) 1)) ∧
      ∀ (x : M) (T : Type) [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
        (τ : LinearTube M T (⊤ : Subgroup G) x),
        IsometryRep.ConjugateInPairs (complementRep τ.fullRep) (complementRep ρ) := by
  have := hM.metrizableSpace
  obtain ⟨x, hx⟩ := hx
  constructor
  · rintro ⟨hd, f, hf, hp⟩
    have hdim (K : Subgroup G) := theorem_5_8_dim hρ hG hM hd r hf hp (hc K) (x := x)
      fun g _ => hx g
    refine ⟨hdim ⊤, fun y T _ _ _ τ => ?_⟩
    have h₁ (K : Subgroup G) : finrank ℝ (fixedVec τ.fullRep K) + 1 = finrank ℝ (fixedVec ρ K) := by
      rw [τ.fixedVec_fullRep]
      exact ((τ.restrict le_top).coveringDim_eq_iff hρ hM (hc K)).mp (hdim K)
    exact (conjugateInPairs_complementRep_iff (h₁ ⊤)).mpr h₁
  · rintro ⟨h, hτ⟩
    obtain ⟨T, _, _, _, ⟨τ⟩⟩ := hM.exists_linearTube_top hx
    obtain ⟨h₁, h₂⟩ := corollary_5_5_exists hρ hG hM hc r h τ (hτ x T τ)
    exact ⟨fun x => (h₁ _).le, h₂⟩

end KushkuleyBalanov
