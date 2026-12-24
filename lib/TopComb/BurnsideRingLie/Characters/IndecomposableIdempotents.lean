module

public import TopComb.BurnsideRing.Idempotents
public import TopComb.BurnsideRingLie.Components
public import TopComb.BurnsideRingLie.RetractMarks

/-!
# The indecomposable idempotents of the Burnside ring of a compact Lie group

T. tom Dieck, *Transformation Groups* (de Gruyter, 1987), Section IV.7, pp. 268–269. Let `G` be a
compact Lie group, `Π` the space of the conjugacy classes of perfect closed subgroups, and `H_s` the
smallest closed normal subgroup of `H` with a solvable quotient.

* `isIndecomposableIdempotent_iff_isConnected`,
  `isIndecomposableIdempotent_iff_exists_connectedComponent`: an idempotent `e` of a commutative
  ring `R` is indecomposable if and only if the open and closed set `{q | e ∉ q}` is a component of
  `Spec R`;
* `LieBurnsideRing.idempotentsEquiv`: the idempotents of `A(G)` correspond to the open and closed
  subsets `U` of `Π`; the idempotent `e(U)` has the values `φ_H(e(U)) = 1` if `(H_s) ∈ U` and `0`
  otherwise, and `{q | e(U) ∉ q}` is the preimage of `U` under `t : Spec A(G) → Π`,
  `q(H, p) ↦ (H_s)`;
* `LieBurnsideRing.classIdempotent`: the idempotent `e_H` for a perfect subgroup `H` whose class is
  an isolated point of `Π`; it belongs to the set `U(H) = {q(K, p) | (K_s) = (H)}`, which is a
  component of `Spec A(G)`;
* `LieBurnsideRing.bijective_classIdempotent`: `(H) ↦ e_H` is a bijection from the isolated points
  of `Π` to the indecomposable idempotents of `A(G)`. For a finite group `G` all points of `Π` are
  isolated, and this is (7.6);
* `isOpen_singleton_perfectClasses_iff`: the class of a perfect subgroup `H` is isolated if and only
  if `H` is not a limit of perfect subgroups which are not conjugate to `H`;
* `LieBurnsideRing.isIdempotentElem_ofGENR`: a compact `G`-ENR `X` such that every `X^H` is empty or
  contractible defines an idempotent `[X]`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter MulAction Pointwise TopologicalSpace

namespace TopComb

open BurnsideRing (IsIndecomposableIdempotent)

/-! ### Indecomposable idempotents of commutative rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- **Indecomposable idempotents and connected sets**: an idempotent `e` is indecomposable if and
only if the open and closed set of the prime ideals `q` with `e ∉ q` is connected. -/
theorem isIndecomposableIdempotent_iff_isConnected {e : R} (he : IsIdempotentElem e) :
    IsIndecomposableIdempotent e ↔
      IsConnected (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) := by
  have hinj {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (h : (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) = PrimeSpectrum.basicOpen b) :
      a = b := PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha hb (SetLike.coe_injective h)
  have hcl {a : R} (ha : IsIdempotentElem a) :
      IsClopen (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.isClopen_iff.2 ⟨a, ha, rfl⟩
  have h0 : (PrimeSpectrum.basicOpen (0 : R) : Set (PrimeSpectrum R)) = ∅ := by
    rw [PrimeSpectrum.basicOpen_zero, Opens.coe_bot]
  have hmul (a b : R) : (PrimeSpectrum.basicOpen (a * b) : Set (PrimeSpectrum R)) =
      (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) ∩
        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum R)) := by
    exact (congrArg _ (PrimeSpectrum.basicOpen_mul a b)).trans (Opens.coe_inf _ _)
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨?_, isPreconnected_closed_iff.2 fun t t' ht ht' htt' hWt hWt' => ?_⟩
    · by_contra hem
      exact hne (hinj he .zero ((not_nonempty_iff_eq_empty.1 hem).trans h0.symm))
    · by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      obtain ⟨W, hW⟩ : ∃ W : Set (PrimeSpectrum R), W = PrimeSpectrum.basicOpen e := ⟨_, rfl⟩
      rw [← hW] at hem hWt hWt' htt'
      have hWc : IsClopen W := hW ▸ hcl he
      have h1 : W ∩ t = W ∩ t'ᶜ := by
        ext q
        refine ⟨fun hq => ⟨hq.1, fun hq' => ?_⟩, fun hq => ⟨hq.1, (htt' hq.1).resolve_right hq.2⟩⟩
        exact (hem ▸ (⟨hq.1, hq.2, hq'⟩ : q ∈ W ∩ (t ∩ t')) : q ∈ (∅ : Set _))
      obtain ⟨a, ha, haW⟩ := PrimeSpectrum.isClopen_iff.1
        (⟨hWc.isClosed.inter ht, h1 ▸ hWc.isOpen.inter ht'.isOpen_compl⟩ :
          IsClopen (W ∩ t))
      have hae : a * e = a := hinj (ha.mul he) ha (by
        rw [hmul, ← haW, ← hW, inter_right_comm, inter_self])
      rcases h a ha hae with rfl | rfl
      · rw [haW, h0] at hWt
        exact hWt.ne_empty rfl
      · obtain ⟨q, hq, hqt'⟩ := hWt'
        have h2 : q ∈ W ∩ t := by
          rw [haW, ← hW]
          exact hq
        rw [h1] at h2
        exact h2.2 hqt'
  · intro hc
    refine ⟨he, ?_, fun a ha hae => ?_⟩
    · rintro rfl
      exact hc.nonempty.ne_empty h0
    · by_cases hem : ((PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) ∩
          PrimeSpectrum.basicOpen a).Nonempty
      · right
        refine hinj ha he (Subset.antisymm ?_ (hc.isPreconnected.subset_isClopen (hcl ha) hem))
        rw [← hae, hmul]
        exact inter_subset_right
      · left
        refine hinj ha .zero ?_
        rw [h0, ← hae, hmul, inter_comm]
        exact not_nonempty_iff_eq_empty.1 hem

/-- **`e(U)` is indecomposable if and only if `U` is a component** (tom Dieck, *Transformation
Groups*, p. 269): an idempotent `e` of a commutative ring `R` is indecomposable if and only if the
set of the prime ideals `q` with `e ∉ q` is a component of `Spec R`. -/
theorem isIndecomposableIdempotent_iff_exists_connectedComponent {e : R}
    (he : IsIdempotentElem e) : IsIndecomposableIdempotent e ↔
      ∃ x, (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum R)) = connectedComponent x := by
  rw [isIndecomposableIdempotent_iff_isConnected he]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨x, Subset.antisymm (h.isPreconnected.subset_connectedComponent hx)
      ((PrimeSpectrum.isClopen_iff.2 ⟨e, he, rfl⟩).connectedComponent_subset hx)⟩
  · rintro ⟨x, hx⟩
    rw [hx]
    exact isConnected_connectedComponent

end CommRing

/-! ### Isolated classes of perfect subgroups -/

section Isolated

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The class of a closed subgroup `K` belongs to `Π` if and only if `K` is perfect. -/
theorem mk_mem_perfectClasses_iff {K : SubgroupSpace G} :
    SubgroupClassSpace.mk K ∈ perfectClasses G ↔ K ∈ perfectSubgroups G := by
  refine ⟨?_, fun h => ⟨K, h, rfl⟩⟩
  rintro ⟨L, hL, hLK⟩
  obtain ⟨g, rfl⟩ := SubgroupClassSpace.mk_eq_mk_iff.1 hLK
  rw [mem_perfectSubgroups_iff_solvableResidual_eq] at hL ⊢
  rw [SubgroupSpace.solvableResidual_smul] at hL
  exact smul_left_cancel g hL

variable [CompactSpace G]

/-- The class of a perfect subgroup `H` is an isolated point of `Π` if and only if all perfect
subgroups in a neighbourhood of `H` in `S(G)` are conjugate to `H`. -/
theorem isOpen_singleton_perfectClasses_iff_nhds {H : SubgroupSpace G}
    (hH : H ∈ perfectSubgroups G) :
    IsOpen {(⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ : perfectClasses G)} ↔
      ∀ᶠ K in 𝓝 H, K ∈ perfectSubgroups G → SubgroupClassSpace.mk K = .mk H := by
  constructor
  · intro h
    obtain ⟨V, hV, hVH⟩ := isOpen_induced_iff.1 h
    have hHV : SubgroupClassSpace.mk H ∈ V := by
      have : (⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ : perfectClasses G) ∈ Subtype.val ⁻¹' V :=
        hVH ▸ mem_singleton _
      exact this
    filter_upwards [SubgroupClassSpace.continuous_mk.continuousAt (hV.mem_nhds hHV)] with K hK hKp
    have : (⟨.mk K, mk_mem_perfectClasses_iff.2 hKp⟩ : perfectClasses G) ∈ Subtype.val ⁻¹' V := hK
    rw [hVH] at this
    exact congrArg Subtype.val (mem_singleton_iff.1 this)
  · intro h
    obtain ⟨N, hN, hNo, hHN⟩ := eventually_nhds_iff.1 h
    refine isOpen_induced_iff.2 ⟨SubgroupClassSpace.mk '' N,
      SubgroupClassSpace.isOpenQuotientMap_mk.isOpenMap N hNo, ?_⟩
    ext ⟨c, hc⟩
    constructor
    · rintro ⟨K, hK, rfl⟩
      exact Subtype.ext (hN K hK (mk_mem_perfectClasses_iff.1 hc))
    · intro h'
      exact ⟨H, hHN, (congrArg Subtype.val (mem_singleton_iff.1 h')).symm⟩

/-- **Isolated classes** (tom Dieck, *Transformation Groups*, p. 269): the class of a perfect
subgroup `H` of a compact Lie group is an isolated point of `Π` if and only if `H` is not the limit
of a sequence of perfect subgroups which are not conjugate to `H`. -/
theorem isOpen_singleton_perfectClasses_iff [T2Space G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {H : SubgroupSpace G}
    (hH : H ∈ perfectSubgroups G) :
    IsOpen {(⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ : perfectClasses G)} ↔
      ¬ ∃ K : ℕ → SubgroupSpace G, (∀ n, K n ∈ perfectSubgroups G ∧
        SubgroupClassSpace.mk (K n) ≠ .mk H) ∧ Tendsto K atTop (𝓝 H) := by
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  rw [isOpen_singleton_perfectClasses_iff_nhds hH, ← not_iff_not, not_not, not_eventually]
  refine Iff.trans ?_ (mem_closure_iff_seq_limit (s := {K | K ∈ perfectSubgroups G ∧
    SubgroupClassSpace.mk K ≠ .mk H}))
  rw [mem_closure_iff_frequently]
  exact frequently_congr (.of_forall fun K => Classical.not_imp)

/-- If a perfect subgroup `H` is not a limit of perfect subgroups different from `H` (tom Dieck,
*Transformation Groups*, p. 269), then its class is an isolated point of `Π`. -/
theorem isOpen_singleton_perfectClasses_of_eventually_eq {H : SubgroupSpace G}
    (hH : H ∈ perfectSubgroups G) (h : ∀ᶠ K in 𝓝 H, K ∈ perfectSubgroups G → K = H) :
    IsOpen {(⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ : perfectClasses G)} :=
  (isOpen_singleton_perfectClasses_iff_nhds hH).2
    (h.mono fun _ hK hKp => congrArg SubgroupClassSpace.mk (hK hKp))

/-- **Limits of conjugate subgroups**: if the normalizer of the closed subgroup `H` does not contain
the identity component of `G`, then `H` is the limit of a sequence of conjugate subgroups
`g_n H g_n⁻¹ ≠ H`. Hence a perfect subgroup can be a limit of different perfect subgroups although
its class is an isolated point of `Π`. -/
theorem exists_tendsto_smul_ne (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    {H : SubgroupSpace G}
    (h : ¬ Subgroup.connectedComponentOfOne G ≤ Subgroup.normalizer (H.toSubgroup : Set G)) :
    ∃ g : ℕ → G, (∀ n, g n • H ≠ H) ∧ Tendsto (fun n => g n • H) atTop (𝓝 H) := by
  have := secondCountableTopology_of_isFiniteDimRealLieGroup hG
  set N := Subgroup.normalizer (H.toSubgroup : Set G) with hN
  have h1 : (1 : G) ∈ closure (N : Set G)ᶜ := by
    by_contra h1
    rw [mem_closure_iff_frequently, not_frequently] at h1
    have ho : IsOpen (N : Set G) := N.isOpen_of_mem_nhds (g := 1)
      (mem_of_superset h1 fun g hg => not_not.1 hg)
    exact h fun g hg => (IsClopen.connectedComponent_subset ⟨N.isClosed_of_isOpen ho, ho⟩
      N.one_mem) hg
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 h1
  refine ⟨g, fun n hn => hg n ?_, ?_⟩
  · refine Subgroup.mem_normalizer_iff.2 fun x => ?_
    have h2 : H.toSubgroup.map (MulAut.conj (g n)).toMonoidHom = H.toSubgroup :=
      congrArg SubgroupSpace.toSubgroup hn
    constructor
    · exact fun hx => h2 ▸ ⟨x, hx, rfl⟩
    · intro hx
      rw [← h2] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      rwa [← (MulAut.conj (g n)).injective hyx]
  · have h2 : Continuous fun a : G => a • H := continuous_id.smul continuous_const
    have h3 := (h2.tendsto 1).comp hlim
    rwa [one_smul] at h3

end Isolated

/-! ### Idempotents and subsets of `Π` -/

namespace LieBurnsideRing

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The class `(H_s)` as a point of `Π`. -/
def residualClass (H : SubgroupSpace G) : perfectClasses G :=
  ⟨SubgroupClassSpace.solvableResidual (.mk H), solvableResidual_mem_perfectClasses _⟩

omit [T2Space G] in
/-- The class underlying `residualClass H` is `(H_s)`. -/
theorem coe_residualClass (H : SubgroupSpace G) :
    (residualClass H : SubgroupClassSpace G) = .mk H.solvableResidual := rfl

omit [T2Space G] in
/-- For a perfect subgroup `H` the class `(H_s)` is `(H)`. -/
theorem residualClass_of_perfect {H : SubgroupSpace G} (hH : H ∈ perfectSubgroups G) :
    residualClass H = ⟨.mk H, mk_mem_perfectClasses_iff.2 hH⟩ :=
  Subtype.ext (by rw [coe_residualClass, mem_perfectSubgroups_iff_solvableResidual_eq.1 hH])

omit [T2Space G] in
/-- Every point of `Π` is the class of a perfect subgroup `H`, and hence `(H_s)`. -/
theorem exists_residualClass_eq (c : perfectClasses G) :
    ∃ H ∈ perfectSubgroups G, residualClass H = c := by
  obtain ⟨_, H, hH, rfl⟩ := c
  exact ⟨H, hH, residualClass_of_perfect hH⟩

omit [T2Space G] in
/-- The preimage in `ψ(G)` of an open and closed subset of `Π` under `(H) ↦ (H_s)`. -/
theorem isClopen_residual_preimage (U : Clopens (perfectClasses G)) :
    IsClopen {c : SubgroupClassSpace G | (⟨c.solvableResidual,
      solvableResidual_mem_perfectClasses c⟩ : perfectClasses G) ∈ U} :=
  U.isClopen.preimage ((SubgroupClassSpace.continuous_solvableResidual hG.out).subtype_mk _)

/-- **The idempotent `e(U)`** of `A(G)` belonging to an open and closed subset `U` of `Π` (tom
Dieck, *Transformation Groups*, p. 268): `φ_H(e(U)) = 1` if `(H_s) ∈ U`, and `φ_H(e(U)) = 0`
otherwise. -/
def clopenIdempotent (U : Clopens (perfectClasses G)) : LieBurnsideRing G :=
  idempotentOf (isClopen_residual_preimage U)

omit [T2Space G] in
/-- `(H_s)` belongs to the preimage of `U` in `ψ(G)` if and only if it belongs to `U`. -/
theorem residual_mem_preimage_iff (U : Clopens (perfectClasses G)) (H : SubgroupSpace G) :
    SubgroupClassSpace.mk H.solvableResidual ∈ {c : SubgroupClassSpace G | (⟨c.solvableResidual,
      solvableResidual_mem_perfectClasses c⟩ : perfectClasses G) ∈ U} ↔ residualClass H ∈ U := by
  refine iff_of_eq (congrArg (· ∈ U) (Subtype.ext ?_))
  exact SubgroupClassSpace.solvableResidual_solvableResidual hG.out (.mk H)

/-- `φ_H(e(U)) = 1` if `(H_s) ∈ U`. -/
theorem mark_clopenIdempotent_of_mem {U : Clopens (perfectClasses G)} {H : SubgroupSpace G}
    (h : residualClass H ∈ U) : mark H (clopenIdempotent U) = 1 :=
  mark_idempotentOf_eq_one _ ((residual_mem_preimage_iff U H).2 h)

/-- `φ_H(e(U)) = 0` if `(H_s) ∉ U`. -/
theorem mark_clopenIdempotent_of_notMem {U : Clopens (perfectClasses G)} {H : SubgroupSpace G}
    (h : residualClass H ∉ U) : mark H (clopenIdempotent U) = 0 :=
  mark_idempotentOf_eq_zero _ (mt (residual_mem_preimage_iff U H).1 h)

/-- **The set `S(U)`** (tom Dieck, *Transformation Groups*, p. 269): `φ_H(e(U)) = 1` if and only if
`(H_s) ∈ U`. -/
theorem mark_clopenIdempotent_eq_one_iff {U : Clopens (perfectClasses G)} {H : SubgroupSpace G} :
    mark H (clopenIdempotent U) = 1 ↔ residualClass H ∈ U := by
  refine ⟨fun h => by_contra fun hn => ?_, mark_clopenIdempotent_of_mem⟩
  rw [mark_clopenIdempotent_of_notMem hn] at h
  exact zero_ne_one h

/-- `e(U)` is idempotent. -/
theorem isIdempotentElem_clopenIdempotent (U : Clopens (perfectClasses G)) :
    IsIdempotentElem (clopenIdempotent U) := isIdempotentElem_idempotentOf _

/-- The values of an idempotent of `A(G)` are `0` and `1`. -/
theorem mark_eq_zero_or_one {e : LieBurnsideRing G} (he : IsIdempotentElem e)
    (H : SubgroupSpace G) : mark H e = 0 ∨ mark H e = 1 :=
  IsIdempotentElem.iff_eq_zero_or_one.1 (he.map (mark H))

/-- **`φ_H(e) = φ_{H_s}(e)`** for an idempotent `e` (tom Dieck, *Transformation Groups*, Proposition
IV.(7.1) (p. 267)); i.e. `H ∈ S(U)` if and only if `H_s ∈ S(U)`. -/
theorem mark_solvableResidual {e : LieBurnsideRing G} (he : IsIdempotentElem e)
    (H : SubgroupSpace G) : mark H.solvableResidual e = mark H e :=
  ((mem_burnsideSubring_iff_of_isIdempotentElem (congrArg Subtype.val he)).1 e.2 H).symm

/-- Two idempotents of `A(G)` are equal if they have the same values at the perfect subgroups. -/
theorem ext_perfect {e e' : LieBurnsideRing G} (he : IsIdempotentElem e)
    (he' : IsIdempotentElem e')
    (h : ∀ H ∈ perfectSubgroups G, mark H e = mark H e') : e = e' :=
  ext_mark fun H => by
    rw [← mark_solvableResidual he, ← mark_solvableResidual he',
      h _ (solvableResidual_mem_perfectSubgroups hG.out H)]

/-- `U ↦ e(U)` is injective. -/
theorem clopenIdempotent_injective :
    Function.Injective (clopenIdempotent : Clopens (perfectClasses G) → LieBurnsideRing G) := by
  intro U V h
  refine SetLike.ext fun c => ?_
  obtain ⟨H, -, rfl⟩ := exists_residualClass_eq c
  rw [← mark_clopenIdempotent_eq_one_iff, h, mark_clopenIdempotent_eq_one_iff]

/-- `e(U ∩ V) = e(U) e(V)`. -/
theorem clopenIdempotent_inf (U V : Clopens (perfectClasses G)) :
    clopenIdempotent (U ⊓ V) = clopenIdempotent U * clopenIdempotent V := by
  refine ext_mark fun H => ?_
  rw [map_mul]
  by_cases hU : residualClass H ∈ U
  · by_cases hV : residualClass H ∈ V
    · rw [mark_clopenIdempotent_of_mem hU, mark_clopenIdempotent_of_mem hV, mul_one,
        mark_clopenIdempotent_of_mem (U := U ⊓ V) ⟨hU, hV⟩]
    · rw [mark_clopenIdempotent_of_notMem hV, mul_zero,
        mark_clopenIdempotent_of_notMem (U := U ⊓ V) fun h => hV h.2]
  · rw [mark_clopenIdempotent_of_notMem hU, zero_mul,
      mark_clopenIdempotent_of_notMem (U := U ⊓ V) fun h => hU h.1]

/-- `e(∅) = 0`. -/
theorem clopenIdempotent_bot : clopenIdempotent (⊥ : Clopens (perfectClasses G)) = 0 :=
  ext_mark fun H => by
    rw [map_zero, mark_clopenIdempotent_of_notMem (U := ⊥) fun h => h]

/-- `e(Π) = 1`. -/
theorem clopenIdempotent_top : clopenIdempotent (⊤ : Clopens (perfectClasses G)) = 1 :=
  ext_mark fun H => by
    rw [map_one, mark_clopenIdempotent_of_mem (U := ⊤) trivial]

/-- Every idempotent of `A(G)` is `e(U)` for an open and closed subset `U` of `Π`. -/
theorem exists_clopenIdempotent_eq {e : LieBurnsideRing G} (he : IsIdempotentElem e) :
    ∃ U : Clopens (perfectClasses G), clopenIdempotent U = e := by
  let U : Clopens (perfectClasses G) := ⟨(fun c => e.1 c.1) ⁻¹' {1},
    (e.1.isLocallyConstant.isClopen_fiber 1).preimage continuous_subtype_val⟩
  have hU {H : SubgroupSpace G} : residualClass H ∈ U ↔ mark H e = 1 := by
    rw [← mark_solvableResidual he]
    rfl
  refine ⟨U, ext_mark fun H => ?_⟩
  rcases mark_eq_zero_or_one he H with h | h
  · rw [h, mark_clopenIdempotent_of_notMem]
    rw [hU, h]
    exact zero_ne_one
  · rw [h, mark_clopenIdempotent_of_mem (hU.2 h)]

variable (G) in
/-- **The idempotents of `A(G)`** (tom Dieck, *Transformation Groups*, pp. 268–269) correspond
bijectively to the open and closed subsets `U` of the space `Π` of the conjugacy classes of perfect
subgroups. -/
def idempotentsEquiv :
    Clopens (perfectClasses G) ≃ {e : LieBurnsideRing G // IsIdempotentElem e} :=
  .ofBijective (fun U => ⟨clopenIdempotent U, isIdempotentElem_clopenIdempotent U⟩)
    ⟨fun _ _ h => clopenIdempotent_injective (congrArg Subtype.val h), fun ⟨e, he⟩ => by
      obtain ⟨U, rfl⟩ := exists_clopenIdempotent_eq he
      exact ⟨U, rfl⟩⟩

/-- The bijection maps `U` to `e(U)`. -/
@[simp]
theorem coe_idempotentsEquiv (U : Clopens (perfectClasses G)) :
    (idempotentsEquiv G U : LieBurnsideRing G) = clopenIdempotent U := rfl

/-! ### The spectrum -/

/-- `e(U) ∈ q(H, p)` if and only if `(H_s) ∉ U`. -/
theorem clopenIdempotent_mem_primeAt_iff {U : Clopens (perfectClasses G)}
    (x : PrimeSpectrum (LieBurnsideRing G)) :
    clopenIdempotent U ∈ x.asIdeal ↔ toPerfectClasses G x ∉ U := by
  obtain ⟨⟨c, p⟩, rfl⟩ := surjective_primeMap G x
  induction c using SubgroupClassSpace.ind with | h H => ?_
  change clopenIdempotent U ∈ (primeAt (.mk H) p).asIdeal ↔ toPerfectClasses G (primeAt _ p) ∉ U
  have h1 : toPerfectClasses G (primeAt (.mk H) p) = residualClass H :=
    Subtype.ext (toPerfectClasses_primeAt _ _)
  rw [mem_primeAt_mk, h1]
  by_cases h : residualClass H ∈ U
  · rw [mark_clopenIdempotent_of_mem h]
    exact iff_of_false ((Ideal.ne_top_iff_one _).1 p.2.ne_top) (not_not.2 h)
  · rw [mark_clopenIdempotent_of_notMem h]
    exact iff_of_true (zero_mem _) h

/-- **The set of prime ideals belonging to `e(U)`** (tom Dieck, *Transformation Groups*, pp.
268–269): the set of the prime ideals which do not contain `e(U)` is the preimage of `U` under the
map `t : Spec A(G) → Π`. -/
theorem coe_basicOpen_clopenIdempotent (U : Clopens (perfectClasses G)) :
    (PrimeSpectrum.basicOpen (clopenIdempotent U) : Set (PrimeSpectrum (LieBurnsideRing G))) =
      toPerfectClasses G ⁻¹' U := by
  ext x
  exact (not_congr (clopenIdempotent_mem_primeAt_iff x)).trans not_not

/-- **The complement of `t⁻¹(U)` is `V(A(G) e(U))`** (tom Dieck, *Transformation Groups*, pp.
268–269). -/
theorem zeroLocus_clopenIdempotent (U : Clopens (perfectClasses G)) :
    PrimeSpectrum.zeroLocus (Ideal.span {clopenIdempotent U} : Set (LieBurnsideRing G)) =
      (toPerfectClasses G ⁻¹' U)ᶜ := by
  rw [PrimeSpectrum.zeroLocus_span, ← coe_basicOpen_clopenIdempotent,
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]

/-- **Every open and closed subset of `Spec A(G)`** is the preimage of an open and closed subset of
`Π` under `t` (tom Dieck, *Transformation Groups*, p. 268). -/
theorem exists_preimage_toPerfectClasses {W : Set (PrimeSpectrum (LieBurnsideRing G))}
    (hW : IsClopen W) : ∃ U : Clopens (perfectClasses G), toPerfectClasses G ⁻¹' U = W := by
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hW
  obtain ⟨U, rfl⟩ := exists_clopenIdempotent_eq he
  exact ⟨U, (coe_basicOpen_clopenIdempotent U).symm⟩

/-! ### The indecomposable idempotents -/

/-- **`e(U)` is indecomposable if and only if `U` is a point.** -/
theorem isIndecomposableIdempotent_clopenIdempotent_iff {U : Clopens (perfectClasses G)} :
    IsIndecomposableIdempotent (clopenIdempotent U) ↔
      ∃ c, (U : Set (perfectClasses G)) = {c} := by
  have := totallyDisconnectedSpace_subgroupClassSpace hG.out
  constructor
  · rintro ⟨-, hne, h⟩
    obtain ⟨c, hc⟩ : (U : Set (perfectClasses G)).Nonempty := by
      by_contra hem
      refine hne ?_
      rw [show U = ⊥ from SetLike.coe_injective (not_nonempty_iff_eq_empty.1 hem),
        clopenIdempotent_bot]
    refine ⟨c, Subset.antisymm (fun d hd => ?_) (singleton_subset_iff.2 hc)⟩
    by_contra hdc
    obtain ⟨V, hV, hcV, hdV⟩ := exists_isClopen_of_totally_separated (Ne.symm hdc)
    have h1 : clopenIdempotent (⟨V, hV⟩ ⊓ U) * clopenIdempotent U =
        clopenIdempotent (⟨V, hV⟩ ⊓ U) := by
      rw [← clopenIdempotent_inf, inf_assoc, inf_idem]
    rcases h _ (isIdempotentElem_clopenIdempotent _) h1 with h2 | h2
    · rw [← clopenIdempotent_bot] at h2
      have h3 : c ∈ (⟨V, hV⟩ ⊓ U : Clopens (perfectClasses G)) := ⟨hcV, hc⟩
      rw [clopenIdempotent_injective h2] at h3
      exact h3
    · have h3 : d ∈ (⟨V, hV⟩ ⊓ U : Clopens (perfectClasses G)) := by
        rw [clopenIdempotent_injective h2]
        exact hd
      exact hdV h3.1
  · rintro ⟨c, hc⟩
    refine ⟨isIdempotentElem_clopenIdempotent U, fun h => ?_, fun e he hmul => ?_⟩
    · rw [← clopenIdempotent_bot] at h
      have : c ∈ U := (show c ∈ (U : Set (perfectClasses G)) from hc ▸ mem_singleton c)
      rw [clopenIdempotent_injective h] at this
      exact this
    · obtain ⟨V, rfl⟩ := exists_clopenIdempotent_eq he
      rw [← clopenIdempotent_inf] at hmul
      have hVU : (V : Set (perfectClasses G)) ⊆ {c} := fun d hd => by
        have : d ∈ V ⊓ U := by
          rw [clopenIdempotent_injective hmul]
          exact hd
        exact hc ▸ this.2
      rcases subset_singleton_iff_eq.1 hVU with h | h
      · left
        rw [show V = ⊥ from SetLike.coe_injective h, clopenIdempotent_bot]
      · right
        rw [show V = U from SetLike.coe_injective (h.trans hc.symm)]

/-- **The idempotent `e_H`** (tom Dieck, *Transformation Groups*, p. 269) belonging to an isolated
point `c = (H)` of the space `Π` of the conjugacy classes of perfect subgroups:
`φ_K(e_H) = 1` if `(K_s) = (H)`, and `φ_K(e_H) = 0` otherwise. -/
def classIdempotent (c : perfectClasses G) (hc : IsOpen {c}) : LieBurnsideRing G :=
  clopenIdempotent ⟨{c}, isClosed_singleton, hc⟩

/-- `φ_K(e_H) = 1` if and only if `(K_s) = (H)`. -/
theorem mark_classIdempotent_eq_one_iff {c : perfectClasses G} (hc : IsOpen {c})
    {K : SubgroupSpace G} : mark K (classIdempotent c hc) = 1 ↔
      SubgroupClassSpace.mk K.solvableResidual = c :=
  mark_clopenIdempotent_eq_one_iff.trans (mem_singleton_iff.trans Subtype.ext_iff)

/-- `φ_K(e_H) = 0` if `(K_s) ≠ (H)`. -/
theorem mark_classIdempotent_of_ne {c : perfectClasses G} (hc : IsOpen {c})
    {K : SubgroupSpace G} (h : SubgroupClassSpace.mk K.solvableResidual ≠ c) :
    mark K (classIdempotent c hc) = 0 :=
  mark_clopenIdempotent_of_notMem fun h' => h (congrArg Subtype.val (mem_singleton_iff.1 h'))

/-- `e_H` is an indecomposable idempotent. -/
theorem isIndecomposableIdempotent_classIdempotent (c : perfectClasses G) (hc : IsOpen {c}) :
    IsIndecomposableIdempotent (classIdempotent c hc) :=
  isIndecomposableIdempotent_clopenIdempotent_iff.2 ⟨c, rfl⟩

/-- **The set `U(H) = {q(K, p) | (K_s) = (H)}` belongs to `e_H`** (tom Dieck, *Transformation
Groups*, p. 269): it is the set of the prime ideals which do not contain `e_H`. -/
theorem coe_basicOpen_classIdempotent (c : perfectClasses G) (hc : IsOpen {c}) :
    (PrimeSpectrum.basicOpen (classIdempotent c hc) : Set (PrimeSpectrum (LieBurnsideRing G))) =
      {x | ∃ (K : SubgroupSpace G) (p : PrimeSpectrum ℤ),
        SubgroupClassSpace.mk K.solvableResidual = c ∧ primeAt (.mk K) p = x} := by
  refine (coe_basicOpen_clopenIdempotent _).trans (Set.ext fun x => ?_)
  refine mem_singleton_iff.trans ⟨?_, ?_⟩
  · intro h
    obtain ⟨⟨d, p⟩, rfl⟩ := surjective_primeMap G x
    induction d using SubgroupClassSpace.ind with | h K => ?_
    exact ⟨K, p, (toPerfectClasses_primeAt (.mk K) p).symm.trans (congrArg Subtype.val h), rfl⟩
  · rintro ⟨K, p, hK, rfl⟩
    exact Subtype.ext ((toPerfectClasses_primeAt (.mk K) p).trans hK)

/-- **`U(H)` is a component of `Spec A(G)`** (tom Dieck, *Transformation Groups*, p. 269), if `(H)`
is an isolated point of `Π`. -/
theorem exists_connectedComponent_eq (c : perfectClasses G) (hc : IsOpen {c}) :
    ∃ x, {x | ∃ (K : SubgroupSpace G) (p : PrimeSpectrum ℤ),
      SubgroupClassSpace.mk K.solvableResidual = c ∧ primeAt (.mk K) p = x} =
        connectedComponent x := by
  have h := isIndecomposableIdempotent_classIdempotent c hc
  rw [← coe_basicOpen_classIdempotent c hc]
  exact (isIndecomposableIdempotent_iff_exists_connectedComponent h.1).1 h

variable (G) in
/-- **The indecomposable idempotents of `A(G)`** (tom Dieck, *Transformation Groups*, p. 269):
`(H) ↦ e_H` is a bijection from the set of the isolated points of the space `Π` of the conjugacy
classes of perfect subgroups to the set of the indecomposable idempotents of `A(G)`. -/
theorem bijective_classIdempotent :
    Function.Bijective (fun c : {c : perfectClasses G // IsOpen {c}} =>
      (⟨classIdempotent c.1 c.2, isIndecomposableIdempotent_classIdempotent c.1 c.2⟩ :
        {e : LieBurnsideRing G // IsIndecomposableIdempotent e})) := by
  constructor
  · intro c d h
    have h1 := clopenIdempotent_injective (congrArg Subtype.val h)
    exact Subtype.ext (singleton_injective (congrArg (SetLike.coe (B := perfectClasses G)) h1))
  · rintro ⟨e, he⟩
    obtain ⟨U, rfl⟩ := exists_clopenIdempotent_eq he.1
    obtain ⟨c, hc⟩ := isIndecomposableIdempotent_clopenIdempotent_iff.1 he
    refine ⟨⟨c, hc ▸ U.isClopen.isOpen⟩, Subtype.ext ?_⟩
    exact congrArg clopenIdempotent (SetLike.coe_injective hc.symm)

variable (G) in
/-- **Finitely many classes of perfect subgroups**: if the compact space `Π` is discrete, that is,
finite, then `(H) ↦ e_H` is a bijection from the conjugacy classes of perfect subgroups to
the indecomposable idempotents of `A(G)`. For a finite group `G` this is tom Dieck, *Transformation
Groups*, Proposition IV.(7.6) (p. 269). -/
theorem bijective_classIdempotent_of_discrete [DiscreteTopology (perfectClasses G)] :
    Function.Bijective (fun c : perfectClasses G =>
      (⟨classIdempotent c (isOpen_discrete _),
        isIndecomposableIdempotent_classIdempotent c (isOpen_discrete _)⟩ :
          {e : LieBurnsideRing G // IsIndecomposableIdempotent e})) :=
  let f : perfectClasses G → {c : perfectClasses G // IsOpen {c}} := fun c => ⟨c, isOpen_discrete _⟩
  have hf : Function.Bijective f := ⟨fun _ _ h => congrArg Subtype.val h, fun c => ⟨c.1, rfl⟩⟩
  (bijective_classIdempotent G).comp hf

/-! ### Geometric idempotents -/

/-- **Geometric idempotents** (tom Dieck, *Transformation Groups*, p. 269): if `X` is a compact
`G`-ENR such that `X^H` is empty or contractible for every closed subgroup `H` of `G`, then
`[X] ∈ A(G)` is idempotent. -/
theorem isIdempotentElem_ofGENR (X : CompactGENR G)
    (h : ∀ H : SubgroupSpace G, IsEmpty (fixedSubMulAction H.toSubgroup X) ∨
      ContractibleSpace (fixedSubMulAction H.toSubgroup X)) : IsIdempotentElem (ofGENR X) := by
  have := X.isGENR.continuousSMul
  have := X.isGENR.isENR.metrizableSpace
  refine ext_mark fun H => ?_
  rw [map_mul, mark_ofGENR]
  rcases h H with hX | hX
  · rw [fixedEulerChar, Cech.eulerChar_of_isEmpty, mul_zero]
  · have : CompactSpace (fixedSubMulAction H.toSubgroup X) := isCompact_iff_compactSpace.1
      (isClosed_fixedSubMulAction (H := H.toSubgroup) (X := X)).isCompact
    rw [fixedEulerChar, Cech.eulerChar_of_contractibleSpace, mul_one]

end LieBurnsideRing

end TopComb
