module

public import TopComb.TransformationGroups.SubgroupSpaceLimits.Relations
public import TopComb.BurnsideRingLie.Classes
import TopComb.TransformationGroups.PrincipalOrbit

/-!
# The least member of a family of closed subgroups above a given subgroup

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Exercise IV.(3.8) 4 (p. 251). Let `S` be
a set of closed subgroups of a compact Hausdorff group `G`. For a closed subgroup `H`, the
intersection of the members of `S` that contain `H` is `SubgroupSpace.leastAbove S H`.

* `SubgroupSpace.isLeast_leastAbove`: if `S` is closed in `S(G)`, contains `G` and contains `K ∩ L`
  for all `K, L ∈ S`, then `leastAbove S H` is the least element of `{K ∈ S | H ⊆ K}`;
* `SubgroupSpace.leastAbove_leastAbove`: `m_T (m_S H) = m_T H` for `T ⊆ S`;
* `SubgroupSpace.continuous_leastAbove_iff`: for a compact Lie group `G` and such a set `S`, the map
  `H ↦ leastAbove S H` is continuous if and only if `S` is invariant under conjugation by the
  elements of the identity component of `G`;
* `SubgroupClassSpace.leastAbove`, `SubgroupClassSpace.continuous_leastAbove`: the induced map of
  the space `ψ(G)` of conjugacy classes, if `S` is invariant under conjugation.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction

namespace TopComb

namespace SubgroupSpace

/-! ### Definition and algebraic properties -/

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- **The intersection of the members of `S` that contain `H`**, for a set `S` of closed subgroups
(tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4 (p. 251), where it is denoted by
`m_S(H)`). -/
def leastAbove (S : Set (SubgroupSpace G)) (H : SubgroupSpace G) : SubgroupSpace G :=
  mk (⨅ K : {K // K ∈ S ∧ H ≤ K}, K.1.toSubgroup) (by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun K => K.1.isClosed)

variable {S T : Set (SubgroupSpace G)} {H K : SubgroupSpace G}

/-- `x` lies in `m_S(H)` if and only if it lies in every `K ∈ S` with `H ⊆ K`. -/
theorem mem_leastAbove {x : G} : x ∈ leastAbove S H ↔ ∀ K ∈ S, H ≤ K → x ∈ K := by
  refine Iff.trans (Subgroup.mem_iInf (S := fun K : {K // K ∈ S ∧ H ≤ K} => K.1.toSubgroup)) ?_
  exact ⟨fun h K hK hHK => h ⟨K, hK, hHK⟩, fun h K => h K.1 K.2.1 K.2.2⟩

/-- `H ⊆ m_S(H)`. -/
theorem le_leastAbove (S : Set (SubgroupSpace G)) (H : SubgroupSpace G) : H ≤ leastAbove S H :=
  fun _ hx => mem_leastAbove.2 fun _ _ hHK => hHK hx

/-- `m_S(H) ⊆ K` for every `K ∈ S` with `H ⊆ K`. -/
theorem leastAbove_le (hK : K ∈ S) (h : H ≤ K) : leastAbove S H ≤ K :=
  fun _ hx => mem_leastAbove.1 hx K hK h

/-- For `K ∈ S` one has `m_S(H) ⊆ K` if and only if `H ⊆ K`. -/
theorem leastAbove_le_iff (hK : K ∈ S) : leastAbove S H ≤ K ↔ H ≤ K :=
  ⟨(le_leastAbove S H).trans, leastAbove_le hK⟩

/-- `m_S(H) = H` for `H ∈ S`. -/
theorem leastAbove_eq_self (hH : H ∈ S) : leastAbove S H = H :=
  (leastAbove_le hH le_rfl).antisymm (le_leastAbove S H)

/-- `H ⊆ K` implies `m_S(H) ⊆ m_S(K)`. -/
theorem leastAbove_mono (S : Set (SubgroupSpace G)) (h : H ≤ K) :
    leastAbove S H ≤ leastAbove S K :=
  fun _ hx => mem_leastAbove.2 fun _ hL hKL => mem_leastAbove.1 hx _ hL (h.trans hKL)

/-- **`m_T m_S = m_T` for `T ⊆ S`** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4
(p. 251)). -/
theorem leastAbove_leastAbove (hTS : T ⊆ S) (H : SubgroupSpace G) :
    leastAbove T (leastAbove S H) = leastAbove T H := by
  ext x
  rw [mem_leastAbove, mem_leastAbove]
  exact forall₂_congr fun K hK => by rw [leastAbove_le_iff (hTS hK)]

/-- If `S` is invariant under conjugation by `g` and by `g⁻¹`, then
`m_S(g H g⁻¹) = g m_S(H) g⁻¹`. -/
theorem leastAbove_smul [IsTopologicalGroup G] {g : G} (hg : ∀ K ∈ S, g • K ∈ S)
    (hg' : ∀ K ∈ S, g⁻¹ • K ∈ S) (H : SubgroupSpace G) :
    leastAbove S (g • H) = g • leastAbove S H := by
  ext x
  rw [mem_smul_iff, mem_leastAbove, mem_leastAbove]
  constructor
  · intro h K hK hHK
    exact mem_smul_iff.1 (h (g • K) (hg K hK) (smul_mono g hHK))
  · intro h K hK hHK
    have := h (g⁻¹ • K) (hg' K hK) ((smul_le_iff g).1 hHK)
    rwa [← mem_smul_iff, smul_inv_smul] at this

end Basic

section Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {S : Set (SubgroupSpace G)}

/-- **The least element** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4 (p. 251)). Let
`S` be a closed set of closed subgroups of a compact Hausdorff group `G` that contains `G` and
contains `K ∩ L` for all `K, L ∈ S`. Then `{K ∈ S | H ⊆ K}` has the least element `m_S(H)`. -/
theorem isLeast_leastAbove (hS : IsClosed S) (htop : ⊤ ∈ S) (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S)
    (H : SubgroupSpace G) : IsLeast {K | K ∈ S ∧ H ≤ K} (leastAbove S H) := by
  refine ⟨⟨?_, le_leastAbove S H⟩, fun K hK => leastAbove_le hK.1 hK.2⟩
  -- the sets `{L ∈ S | H ⊆ L ⊆ K}` for `K ∈ S`, `H ⊆ K`, are closed and have a common element
  let C : {K // K ∈ S ∧ H ≤ K} → Set (SubgroupSpace G) := fun K => S ∩ {L | H ≤ L} ∩ {L | L ≤ K}
  have hne : Nonempty {K // K ∈ S ∧ H ≤ K} := ⟨⟨⊤, htop, le_top⟩⟩
  have hcl : ∀ K, IsClosed (C K) := fun K =>
    (hS.inter (isClosed_le continuous_const continuous_id)).inter (isClosed_setOf_le K.1)
  obtain ⟨L, hL⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun K K' => ⟨⟨K.1 ⊓ K'.1, hinf _ K.2.1 _ K'.2.1, le_inf K.2.2 K'.2.2⟩,
      fun _ h => ⟨h.1, le_trans h.2 (inf_le_left : K.1 ⊓ K'.1 ≤ K.1)⟩,
      fun _ h => ⟨h.1, le_trans h.2 (inf_le_right : K.1 ⊓ K'.1 ≤ K'.1)⟩⟩)
    (fun K => ⟨K.1, ⟨K.2.1, K.2.2⟩, le_refl K.1⟩) (fun K => (hcl K).isCompact) hcl
  rw [mem_iInter] at hL
  have hLS := (hL ⟨⊤, htop, le_top⟩).1
  have : leastAbove S H = L := (leastAbove_le hLS.1 hLS.2).antisymm fun x hx =>
    mem_leastAbove.2 fun K hK hHK => (hL ⟨K, hK, hHK⟩).2 hx
  exact this ▸ hLS.1

end Compact

/-! ### Continuity -/

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {S : Set (SubgroupSpace G)}

/-- **Continuity of `m_S`** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4 (p. 251)). Let
`S` be a closed set of closed subgroups of a compact Lie group `G` that contains `G` and
contains `K ∩ L` for all `K, L ∈ S`. If `S` is invariant under conjugation by the elements of the
identity component of `G`, then `m_S : S(G) → S(G)` is continuous. -/
theorem continuous_leastAbove (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) (hS : IsClosed S)
    (htop : ⊤ ∈ S) (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S)
    (hconj : ∀ g ∈ Subgroup.connectedComponentOfOne G, ∀ K ∈ S, g • K ∈ S) :
    Continuous (leastAbove S) := by
  have := hG.t2Space
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  have := locallyConnectedSpace_of_isFiniteDimRealLieGroup hG
  refine continuous_iff_continuousAt.2 fun H => (tendsto_iff_ultrafilter _ _ _).2 fun F hF => ?_
  have hK : Tendsto (leastAbove S) F (𝓝 (F.map (leastAbove S)).lim) :=
    (F.map (leastAbove S)).le_nhds_lim
  set K := (F.map (leastAbove S)).lim
  have hF' : Tendsto (fun L : SubgroupSpace G => L) F (𝓝 H) := hF
  suffices h : K = leastAbove S H by rwa [h] at hK
  refine le_antisymm ?_ (leastAbove_le ?_ ?_)
  · obtain ⟨g, hg, hg1⟩ := exists_tendsto_one_smul_le (H.subconjugateNear hG) hF'
    have hopen : (Subgroup.connectedComponentOfOne G : Set G) ∈ 𝓝 (1 : G) :=
      isOpen_connectedComponent.mem_nhds mem_connectedComponent
    have h1 : Tendsto (fun L => g L • leastAbove S L) F (𝓝 K) := by
      simpa using hg1.smul hK
    refine (isClosed_setOf_le (leastAbove S H)).mem_of_tendsto h1 ?_
    filter_upwards [hg, hg1 hopen] with L hL hgL
    rw [← leastAbove_smul (hconj _ hgL) (hconj _ (inv_mem hgL))]
    exact leastAbove_mono S hL
  · exact hS.mem_of_tendsto hK
      (Eventually.of_forall fun L => (isLeast_leastAbove hS htop hinf L).1.1)
  · exact le_of_tendsto_of_tendsto' hF' hK fun L => le_leastAbove S L

/-- **The condition is necessary.** Let `S` be a closed set of closed subgroups of a compact Lie
group `G` such that `m_S(H) ∈ S` for all `H`. If `m_S` is continuous, then `S` is invariant under
conjugation by the elements of the identity component of `G`. -/
theorem smul_mem_of_continuous_leastAbove (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hS : IsClosed S) (hmem : ∀ H, leastAbove S H ∈ S) (hc : Continuous (leastAbove S)) {g : G}
    (hg : g ∈ Subgroup.connectedComponentOfOne G) {K : SubgroupSpace G} (hK : K ∈ S) :
    g • K ∈ S := by
  have hcl : IsClosed {g : G | g • K ∈ S} := hS.preimage (by fun_prop)
  have hop : IsOpen {g : G | g • K ∈ S} := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    have h1 : Tendsto (fun g : G => leastAbove S (g • K)) (𝓝 a) (𝓝 (a • K)) := by
      have : Continuous fun g : G => leastAbove S (g • K) := hc.comp (by fun_prop)
      simpa only [leastAbove_eq_self (show a • K ∈ S from ha)] using this.tendsto a
    filter_upwards [h1 (eventually_exists_smul_le ((a • K).subconjugateNear hG) univ_mem)]
      with g hg
    obtain ⟨u, -, hu⟩ := hg
    have h2 : g • K = leastAbove S (g • K) := by
      refine SubgroupClassSpace.eq_of_le_of_mk_le (le_leastAbove S _) ?_
      rw [SubgroupClassSpace.mk_smul, ← SubgroupClassSpace.mk_smul a K]
      exact SubgroupClassSpace.toOrbitType_mk_le_mk_iff.2 ⟨u, hu⟩
    exact h2 ▸ hmem _
  exact IsClopen.connectedComponent_subset ⟨hcl, hop⟩
    (show (1 : G) • K ∈ S by rwa [one_smul]) hg

/-- **Continuity of `m_S`, a criterion** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4
(p. 251)). Let `S` be a closed set of closed subgroups of a compact Lie group `G` that contains
`G` and contains `K ∩ L` for all `K, L ∈ S`. Then `m_S` is continuous if and only if `S` is
invariant under conjugation by the elements of the identity component of `G`. -/
theorem continuous_leastAbove_iff (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hS : IsClosed S) (htop : ⊤ ∈ S) (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S) :
    Continuous (leastAbove S) ↔
      ∀ g ∈ Subgroup.connectedComponentOfOne G, ∀ K ∈ S, g • K ∈ S :=
  have := hG.t2Space
  ⟨fun hc _ hg _ hK => smul_mem_of_continuous_leastAbove hG hS
    (fun H => (isLeast_leastAbove hS htop hinf H).1.1) hc hg hK,
    continuous_leastAbove hG hS htop hinf⟩

/-- Let `H` be a closed subgroup of a compact Lie group `G` which is not normalized by the identity
component of `G`. For the set `S = {H, G}` the map `m_S` is not continuous. -/
theorem not_continuous_leastAbove_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : SubgroupSpace G} {g : G} (hg : g ∈ Subgroup.connectedComponentOfOne G) (hgH : g • H ≠ H) :
    ¬ Continuous (leastAbove {H, ⊤}) := by
  have := hG.t2Space
  intro hc
  rcases (continuous_leastAbove_iff hG (toFinite {H, ⊤}).isClosed (by simp) (by
    rintro K (rfl | rfl) L (rfl | rfl) <;> simp)).1 hc g hg H (by simp) with h | h
  · exact hgH h
  · refine hgH (h.trans ?_)
    have h1 : g⁻¹ • g • H = ⊤ := by rw [show g • H = ⊤ from h, smul_top]
    rw [← h1, inv_smul_smul]

end Lie

end SubgroupSpace

/-! ### Conjugacy classes -/

namespace SubgroupClassSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {S : Set (SubgroupSpace G)}

/-- **The map `(H) ↦ (m_S(H))`** of the set of conjugacy classes of closed subgroups, for a set `S`
which is invariant under conjugation (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4
(p. 251)). -/
def leastAbove (hconj : ∀ (g : G), ∀ K ∈ S, g • K ∈ S) (c : SubgroupClassSpace G) :
    SubgroupClassSpace G :=
  Quotient.map' (SubgroupSpace.leastAbove S) (fun H K h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 h
    exact orbitRel_apply.2 ⟨g, (SubgroupSpace.leastAbove_smul (hconj g) (hconj g⁻¹) K).symm⟩) c

/-- The class `(H)` goes to `(m_S(H))`. -/
@[simp]
theorem leastAbove_mk (hconj : ∀ (g : G), ∀ K ∈ S, g • K ∈ S) (H : SubgroupSpace G) :
    leastAbove hconj (mk H) = mk (SubgroupSpace.leastAbove S H) := rfl

/-- **`(H) ↦ (m_S(H))` is continuous** (tom Dieck, *Transformation Groups*, Exercise IV.(3.8) 4
(p. 251)). -/
theorem continuous_leastAbove [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hS : IsClosed S) (htop : ⊤ ∈ S) (hinf : ∀ K ∈ S, ∀ L ∈ S, K ⊓ L ∈ S)
    (hconj : ∀ (g : G), ∀ K ∈ S, g • K ∈ S) : Continuous (leastAbove hconj) :=
  isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (continuous_mk.comp
    (SubgroupSpace.continuous_leastAbove hG hS htop hinf fun g _ => hconj g))

end SubgroupClassSpace

end TopComb
