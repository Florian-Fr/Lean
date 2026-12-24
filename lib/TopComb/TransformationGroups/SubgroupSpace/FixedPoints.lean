module

public import TopComb.TransformationGroups.SubgroupSpace.Classes

/-!
# Fixed point sets of convergent subgroups

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Proposition IV.(3.4) (pp. 249–250): if
closed subgroups `H_i` converge to `G` and `X` has finitely many orbit types, then `X^{H_i} = X^G`
for all large `i`. This holds for every compact group `G` and every `T₁` space `X` with a
continuous action: for a closed subgroup `K ≠ G` the closed subgroups conjugate to a subgroup of
`K` form a closed subset of `S(G)` that does not contain `G`.

* `SubgroupSpace.isClosed_setOf_exists_smul_le`: `{L | g L g⁻¹ ⊆ K for some g}` is closed;
* `eventually_fixedPoints_eq_fixedPoints`: Proposition (3.4);
* `SubgroupSpace.restrict`, `SubgroupSpace.tendsto_restrict_top`: subgroups of `H` converging to
  `H` in `S(G)` converge to `H` in `S(H)`;
* `eventually_fixedPoints_eq_of_tendsto_of_le`,
  `SubgroupClassSpace.eventually_exists_fixedPoints_eq`: near a class `(H)` of `ψ(G)`, every class
  has a representative `K ⊆ H` with `X^K = X^H`, if `X` has finitely many orbit types as an
  `H`-space.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Pointwise TopologicalSpace

namespace TopComb

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- For a compact group `G` and a closed subgroup `K`, the closed subgroups that are conjugate to
a subgroup of `K` form a closed subset of `S(G)`. -/
theorem SubgroupSpace.isClosed_setOf_exists_smul_le (K : SubgroupSpace G) :
    IsClosed {L : SubgroupSpace G | ∃ g : G, g • L ≤ K} := by
  have : {L : SubgroupSpace G | ∃ g : G, g • L ≤ K} = (univ : Set G) • {L | L ≤ K} := by
    ext L
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g⁻¹, mem_univ _, g • L, hg, inv_smul_smul g L⟩
    · rintro ⟨g, -, L', hL', rfl⟩
      exact ⟨g⁻¹, by simpa using hL'⟩
  rw [this]
  exact isClosed_univ_smul_of_compactSpace (isClosed_setOf_le K)

variable {X : Type*} [TopologicalSpace X] [T1Space X] [MulAction G X] [ContinuousSMul G X]

/-- If `X` has finitely many orbit types, the closed subgroups near `G` in `S(G)` have the fixed
point set `X^G`. -/
theorem eventually_nhds_top_fixedPoints_eq (hX : (range (orbitTypeOf G (X := X))).Finite) :
    ∀ᶠ L in 𝓝 (⊤ : SubgroupSpace G), fixedPoints L.toSubgroup X = fixedPoints G X := by
  have h : ∀ o ∈ range (orbitTypeOf G (X := X)), ∀ᶠ L in 𝓝 (⊤ : SubgroupSpace G),
      ∀ x : X, orbitTypeOf G x = o → L.toSubgroup ≤ stabilizer G x → stabilizer G x = ⊤ := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : stabilizer G x = ⊤
    · refine Eventually.of_forall fun L y hy _ => ?_
      obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hy.symm
      rw [← hg, hx, eq_top_iff]
      exact fun k _ => ⟨g⁻¹ * k * g, Subgroup.mem_top _, by simp [MulAut.conj_apply, mul_assoc]⟩
    · let K := SubgroupSpace.mk (stabilizer G x) (isClosed_stabilizer_of_continuousSMul x)
      have hK : (⊤ : SubgroupSpace G) ∉ {L : SubgroupSpace G | ∃ g : G, g • L ≤ K} := by
        rintro ⟨g, hg⟩
        rw [SubgroupSpace.smul_top] at hg
        exact hx (top_le_iff.1 hg)
      filter_upwards [(SubgroupSpace.isClosed_setOf_exists_smul_le K).isOpen_compl.mem_nhds hK]
        with L hL y hy hLy
      obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hy
      refine absurd ⟨g, ?_⟩ hL
      change L.toSubgroup.map _ ≤ stabilizer G x
      rw [← hg]
      exact Subgroup.map_mono hLy
  filter_upwards [(eventually_all_finite hX).2 h] with L hL
  ext x
  constructor
  · intro hx g
    have : stabilizer G x = ⊤ := hL _ ⟨x, rfl⟩ x rfl fun k hk => hx ⟨k, hk⟩
    have hg : g ∈ stabilizer G x := this ▸ Subgroup.mem_top g
    exact hg
  · exact fun hx k => hx k

/-- **Fixed point sets of subgroups converging to `G`** (tom Dieck, *Transformation Groups*,
Proposition IV.(3.4) (pp. 249–250)). Let a compact group `G` act on a `T₁` space `X` with finitely
many orbit types. If closed subgroups `H i` converge to `G` in `S(G)`, then `X^{H i} = X^G` for
all large `i`. -/
theorem eventually_fixedPoints_eq_fixedPoints
    (hX : (range (orbitTypeOf G (X := X))).Finite) {ι : Type*} {l : Filter ι}
    {H : ι → SubgroupSpace G} (hH : Tendsto H l (𝓝 ⊤)) :
    ∀ᶠ i in l, fixedPoints (H i).toSubgroup X = fixedPoints G X :=
  hH (eventually_nhds_top_fixedPoints_eq hX)

/-! ### Subgroups converging to a subgroup -/

/-- The closed subgroup `K ∩ H` of `H`, for closed subgroups `K` and `H` of `G`. -/
def SubgroupSpace.restrict (H K : SubgroupSpace G) : SubgroupSpace H.toSubgroup :=
  mk (K.toSubgroup.subgroupOf H.toSubgroup) (K.isClosed.preimage continuous_subtype_val)

omit [IsTopologicalGroup G] in
instance (H : SubgroupSpace G) : CompactSpace H.toSubgroup :=
  isCompact_iff_compactSpace.mp H.isClosed.isCompact

/-- If closed subgroups `K i ⊆ H` converge to `H` in `S(G)`, then they converge to `H` in
`S(H)`. -/
theorem SubgroupSpace.tendsto_restrict_top {ι : Type*} {l : Filter ι}
    {K : ι → SubgroupSpace G} {H : SubgroupSpace G} (hK : Tendsto K l (𝓝 H))
    (hle : ∀ᶠ i in l, K i ≤ H) : Tendsto (fun i => H.restrict (K i)) l (𝓝 ⊤) := by
  rw [tendsto_top_iff_inter_nonempty]
  rintro W hW ⟨w, hw⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hW
  have : ∀ᶠ i in l, ((K i : Set G) ∩ O).Nonempty :=
    hK (((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hO).preimage
      continuous_toNonemptyCompacts).mem_nhds ⟨w, w.2, hw⟩)
  filter_upwards [this, hle] with i hi hiH
  obtain ⟨k, hk, hkO⟩ := hi
  exact ⟨⟨k, hiH hk⟩, hk, hkO⟩

/-- **Fixed point sets of subgroups of `H` converging to `H`**: if closed subgroups `K i ⊆ H`
converge to `H` in `S(G)` and `X` has finitely many orbit types as an `H`-space, then
`X^{K i} = X^H` for all large `i` (Proposition (3.4) for the `H`-space `X`). -/
theorem eventually_fixedPoints_eq_of_tendsto_of_le {ι : Type*} {l : Filter ι}
    {K : ι → SubgroupSpace G} {H : SubgroupSpace G}
    (hX : (range (orbitTypeOf H.toSubgroup (X := X))).Finite) (hK : Tendsto K l (𝓝 H))
    (hle : ∀ᶠ i in l, K i ≤ H) :
    ∀ᶠ i in l, fixedPoints (K i).toSubgroup X = fixedPoints H.toSubgroup X := by
  filter_upwards [eventually_fixedPoints_eq_fixedPoints hX
    (SubgroupSpace.tendsto_restrict_top hK hle), hle] with i hi hiH
  rw [← hi]
  ext x
  exact ⟨fun h k => h ⟨k.1, k.2⟩, fun h k => h ⟨⟨k, hiH k.2⟩, k.2⟩⟩

/-- **Fixed point sets near a class**: if `X` has finitely many orbit types as an `H`-space, every
class near `(H)` in `ψ(G)` is the class of a closed subgroup `K ⊆ H` with `X^K = X^H`. -/
theorem SubgroupClassSpace.eventually_exists_fixedPoints_eq {H : SubgroupSpace G}
    (hH : SubconjugateNear H.toSubgroup)
    (hX : (range (orbitTypeOf H.toSubgroup (X := X))).Finite) :
    ∀ᶠ c in 𝓝 (mk H), ∃ K : SubgroupSpace G, K ≤ H ∧ mk K = c ∧
      fixedPoints K.toSubgroup X = fixedPoints H.toSubgroup X := by
  have h : {K : SubgroupSpace G | K ≤ H → fixedPoints K.toSubgroup X =
      fixedPoints H.toSubgroup X} ∈ 𝓝 H := by
    have := eventually_fixedPoints_eq_of_tendsto_of_le (l := 𝓝 H ⊓ 𝓟 {K | K ≤ H})
      (K := id) hX (tendsto_id.mono_left inf_le_left)
      (Filter.eventually_inf_principal.2 (Eventually.of_forall fun _ h => h))
    exact Filter.eventually_inf_principal.1 this
  filter_upwards [eventually_exists_le hH h] with c hc
  obtain ⟨K, hK, hKH, rfl⟩ := hc
  exact ⟨K, hKH, rfl, hK hKH⟩

end TopComb
