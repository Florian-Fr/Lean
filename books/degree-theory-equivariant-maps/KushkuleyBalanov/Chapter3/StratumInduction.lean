module

public import KushkuleyBalanov.Chapter3.StratumExtension

/-!
# Chapter 3, §3.4. Fixed-set prescriptions and counts by orbit type

The induction for Lemma 3.8 assigns one whole orbit type at each step. The
initial set may meet only part of that type. A relative Weyl map specifies
the restriction of the final map to an entire fixed set and the number of
ambient orbits of that type outside the initial set meeting a target trace.
Thus conditions on these restrictions, including germs at their zeros, and
conditions on the orbit counts need only be checked at the step of that type.
-/

@[expose] public section

open Set MulAction TopComb Pointwise

namespace KushkuleyBalanov

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
  {A D : Set X} {H : Subgroup G}

/-- A stage contains the whole orbit type of every point assigned
outside the initial set. -/
theorem StratumStageFrom.mem_of_orbitType (hs : StratumStageFrom G A D)
    {x y : X} (hx : x ∈ D \ A) (he : orbitTypeOf G y = orbitTypeOf G x) : y ∈ D := by
  induction hs with
  | initial => exact (hx.2 hx.1).elim
  | @next B H _ _ _ ih =>
    rcases hx.1 with h | ⟨g, _, z, hz, hg⟩
    · exact Or.inl (ih ⟨h, hx.2⟩)
    rw [← hg, orbitTypeOf_smul] at he
    obtain ⟨a, ha⟩ := orbitType_mk_eq_mk_iff.mp he
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at ha
    refine Or.inr ⟨a⁻¹, mem_univ _, a • y, ?_, inv_smul_smul _ _⟩
    intro k hk
    rw [← mem_stabilizer_iff, ha]
    exact hz k hk

/-- The prospective orbit type has no representatives among points
assigned outside the initial set. -/
theorem StratumStageFrom.not_mem_of_stabilizer (hs : StratumStageFrom G A D)
    (hm : H ∈ stabilizer G '' Dᶜ) {x : X} (hx : x ∈ D \ A) :
    orbitTypeOf G x ≠ OrbitType.mk H := by
  obtain ⟨y, hy, rfl⟩ := hm
  exact fun he => hy (hs.mem_of_orbitType hx he.symm)

/-- Points of a given orbit type outside the initial set in a trace B. -/
def traceOfType (A : Set X) (T : OrbitType G) (B : Set X) : Set X :=
  {x ∈ B | x ∉ A ∧ orbitTypeOf G x = T}

/-- Ambient orbits in a trace, separated by orbit type. -/
def traceOrbitsOfType (A : Set X) (T : OrbitType G) (B : Set X) :
    Set (orbitRel.Quotient G X) :=
  Quotient.mk (orbitRel G X) '' traceOfType A T B

variable [TopologicalSpace X] [TopologicalSpace Y] {Z : Set Y}
  {d : C(D, Y)} {u : C(fixedSubMulAction H X, fixedSubMulAction H Y)}
  {L : C(stratumStage D H, Y)}
  (hi : ∀ g : G, ∀ x ∈ D, g • x ∈ D) (hh : higherIsotropy X H ⊆ D)

/-- The complement of D in the fixed trace consists precisely of points
outside A of stabilizer H, even when A contains only part of that type. -/
theorem newFixedTrace_eq_exact (hs : StratumStageFrom G A D)
    (had : A ⊆ D) (hm : H ∈ stabilizer G '' Dᶜ) (hh : higherIsotropy X H ⊆ D)
    (u : C(fixedSubMulAction H X, fixedSubMulAction H Y)) (Z : Set Y) :
    newFixedTrace D u Z =
      {x : fixedSubMulAction H X | (x : X) ∉ A ∧ stabilizer G (x : X) = H ∧ (u x : Y) ∈ Z} := by
  ext x
  constructor
  · rintro ⟨hx, hu⟩
    exact ⟨fun h => hx (had h), stabilizer_eq_of_outside_stage hh x hx, hu⟩
  · rintro ⟨hx, he, hu⟩
    exact ⟨fun h => hs.not_mem_of_stabilizer hm ⟨h, hx⟩ (congrArg OrbitType.mk he), hu⟩

include hi hh in
omit [MulAction G Y] in
/-- Exactly the trace assigned in this step belongs to its orbit type
outside the initial set. -/
theorem traceOfType_eq_sdiff (L : C(stratumStage D H, Y))
    (hs : StratumStageFrom G A D) (had : A ⊆ D) (hm : H ∈ stabilizer G '' Dᶜ) (Z : Set Y) :
    traceOfType A (OrbitType.mk H) (partialMapTrace L Z) = partialMapTrace L Z \ D := by
  ext x
  constructor
  · rintro ⟨hx, ha, he⟩
    exact ⟨hx, fun hd => hs.not_mem_of_stabilizer hm ⟨hd, ha⟩ he⟩
  · rintro ⟨hx, hd⟩
    refine ⟨hx, fun ha => hd (had ha), orbitTypeOf_stratumStage hi hh ?_ hd⟩
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2

include hi hh in
/-- The traces at every other orbit type are unchanged. -/
theorem IsStratumExtension.traceOfType_eq_of_ne (h : IsStratumExtension d u L)
    (A : Set X) {T : OrbitType G} (hne : T ≠ OrbitType.mk H) (Z : Set Y) :
    traceOfType A T (partialMapTrace L Z) = traceOfType A T (partialMapTrace d Z) := by
  rw [← h.trace_inter_old]
  ext x
  refine ⟨fun hx => ⟨⟨hx.1, ?_⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  by_contra hd
  have he := hx.2.2
  obtain ⟨y, -, rfl⟩ := hx.1
  exact hne (he.symm.trans (orbitTypeOf_stratumStage hi hh y.2 hd))

include hi hh in
/-- Exact bijection of Weyl trace orbits at this step with the ambient
trace orbits of its type outside the initial set. -/
theorem IsStratumExtension.bijOn_traceOfType (h : IsStratumExtension d u L)
    (hs : StratumStageFrom G A D) (had : A ⊆ D) (hm : H ∈ stabilizer G '' Dᶜ)
    (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z) :
    BijOn (fixedOrbitInclusion H X)
      (Quotient.mk (orbitRel (WeylGroup H) _) '' newFixedTrace D u Z)
      (traceOrbitsOfType A (OrbitType.mk H) (partialMapTrace L Z)) := by
  rw [traceOrbitsOfType, traceOfType_eq_sdiff hi hh L hs had hm]
  exact h.bijOn_newTrace hi hz hh

section Models

/-- The Weyl trace orbits outside D at the step for H. -/
def fixedTraceOrbits (D : Set X) (u : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (Z : Set Y) : Set (orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H X)) :=
  Quotient.mk (orbitRel (WeylGroup H) _) '' newFixedTrace D u Z

/-- The Weyl trace orbits outside A with stabilizer exactly H. -/
def exactTraceOrbits (A : Set X) (u : C(fixedSubMulAction H X, fixedSubMulAction H Y))
    (Z : Set Y) : Set (orbitRel.Quotient (WeylGroup H) (fixedSubMulAction H X)) :=
  Quotient.mk (orbitRel (WeylGroup H) _) ''
    {x : fixedSubMulAction H X | (x : X) ∉ A ∧ stabilizer G (x : X) = H ∧ (u x : Y) ∈ Z}

/-- The restriction and count condition R is allowed to depend on the entire
fixed-set map. In particular it can prescribe germs on that fixed set. The
natural number is the count of ambient trace orbits of the given type off A. -/
def HasTypeModels (A : Set X) (Z : Set Y)
    (R : ∀ K : Subgroup G, C(fixedSubMulAction K X, fixedSubMulAction K Y) → ℕ → Prop)
    (D : Set X) (d : C(D, Y)) : Prop :=
  (partialMapTrace d Z \ A).Finite ∧ ∀ T ∈ orbitTypeOf G '' (D \ A),
    ∃ (K : Subgroup G) (v : C(fixedSubMulAction K X, fixedSubMulAction K Y)),
      OrbitType.mk K = T ∧ (∀ (q : WeylGroup K) x, v (q • x) = q • v x) ∧
      (∀ x : fixedSubMulAction K X, ∃ hx : (x : X) ∈ D, d ⟨x, hx⟩ = (v x : Y)) ∧
      BijOn (fixedOrbitInclusion K X) (exactTraceOrbits A v Z)
        (traceOrbitsOfType A T (partialMapTrace d Z)) ∧
      R K v (traceOrbitsOfType A T (partialMapTrace d Z)).ncard

/-- A relative extension problem on the fixed set of one maximal remaining
stabilizer. The count here is purely a Weyl orbit count. -/
def HasTypeModelSteps (f : C(A, Y)) (Z : Set Y)
    (R : ∀ K : Subgroup G, C(fixedSubMulAction K X, fixedSubMulAction K Y) → ℕ → Prop) : Prop :=
  ∀ (D : Set X), StratumStageFrom G A D → A ⊆ D → IsClosed D → (∀ g : G, ∀ x ∈ D, g • x ∈ D) →
  ∀ d : C(D, Y), (∀ (g : G) (x y : D), (y : X) = g • (x : X) → d y = g • d x) →
    (∀ (x : A) (y : D), (y : X) = x → d y = f x) → HasTypeModels A Z R D d →
  ∀ H : Subgroup G, H ∈ stabilizer G '' Dᶜ → higherIsotropy X H ⊆ D →
  ∃ u : C(fixedSubMulAction H X, fixedSubMulAction H Y),
    (∀ (q : WeylGroup H) x, u (q • x) = q • u x) ∧
    (∀ (x : fixedSubMulAction H X) (y : D), (x : X) = y → (u x : Y) = d y) ∧
    (newFixedTrace D u Z).Finite ∧ R H u (fixedTraceOrbits D u Z).ncard

variable {R : ∀ K : Subgroup G, C(fixedSubMulAction K X, fixedSubMulAction K Y) → ℕ → Prop}

include hi hh in
/-- Adjoining a Weyl map retains the restrictions and counts of all assigned
types. On the adjoining type the Weyl orbit count equals the ambient one. -/
theorem IsStratumExtension.hasTypeModels [Finite G] (h : IsStratumExtension d u L)
    (hs : StratumStageFrom G A D) (had : A ⊆ D) (hm : H ∈ stabilizer G '' Dᶜ)
    (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z) (hd : HasTypeModels A Z R D d)
    (he : ∀ (q : WeylGroup H) x, u (q • x) = q • u x)
    (hu : (newFixedTrace D u Z).Finite) (hr : R H u (fixedTraceOrbits D u Z).ncard) :
    HasTypeModels A Z R (stratumStage D H) L := by
  constructor
  · refine (hd.1.union (h.finite_newTrace hi hz hu)).subset ?_
    rintro x ⟨hx, ha'⟩
    by_cases hx' : x ∈ D
    · exact Or.inl ⟨(h.trace_inter_old Z).subset ⟨hx, hx'⟩, ha'⟩
    · exact Or.inr ⟨hx, hx'⟩
  intro T hT
  by_cases htype : T = OrbitType.mk H
  · subst T
    have hb : BijOn (fixedOrbitInclusion H X) (fixedTraceOrbits D u Z)
        (traceOrbitsOfType A (OrbitType.mk H) (partialMapTrace L Z)) :=
      h.bijOn_traceOfType hi hh hs had hm hz
    have heq : fixedTraceOrbits D u Z = exactTraceOrbits A u Z := by
      rw [fixedTraceOrbits, newFixedTrace_eq_exact hs had hm hh]
      rfl
    refine ⟨H, u, rfl, he, fun x => ?_, heq ▸ hb, hb.ncard_eq ▸ hr⟩
    exact ⟨Or.inr (subset_saturation _ x.2), h.fixed x _ rfl⟩
  have hT' : T ∈ orbitTypeOf G '' (D \ A) := by
    obtain ⟨x, ⟨hx, ha⟩, he⟩ := hT
    exact ⟨x, ⟨Classical.byContradiction fun hn =>
      htype (he.symm.trans (orbitTypeOf_stratumStage hi hh hx hn)), ha⟩, he⟩
  obtain ⟨K, v, hk, hv, hv', hb, hr'⟩ := hd.2 T hT'
  have heq : traceOrbitsOfType A T (partialMapTrace L Z) =
      traceOrbitsOfType A T (partialMapTrace d Z) := by
    rw [traceOrbitsOfType, traceOrbitsOfType, h.traceOfType_eq_of_ne hi hh A htype]
  refine ⟨K, v, hk, hv, fun x => ?_, heq.symm ▸ hb, heq.symm ▸ hr'⟩
  obtain ⟨hx, hdx⟩ := hv' x
  exact ⟨Or.inl hx, (h.old ⟨_, hx⟩ _ rfl).trans hdx⟩

end Models

/-- For a map defined everywhere the ambient trace of its restriction to
the universal set is the inverse image. -/
theorem partialMapTrace_restrict_univ (F : C(X, Y)) (Z : Set Y) :
    partialMapTrace (F.restrict univ) Z = F ⁻¹' Z := by
  ext x
  exact ⟨fun ⟨_, h, he⟩ => he ▸ h, fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩⟩

variable [Finite G] {f : C(A, Y)}
  {R : ∀ K : Subgroup G, C(fixedSubMulAction K X, fixedSubMulAction K Y) → ℕ → Prop}

/-- The relative model problem suffices to run the invariant-preserving
orbit-type induction. -/
theorem HasTypeModelSteps.stratumSteps (hs : HasTypeModelSteps f Z R)
    (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z) :
    HasStratumSteps G f (HasTypeModels A Z R) := by
  intro D hstage had hd hdi d he hf' ht H hH hh
  obtain ⟨u, hu, hu', hfin, hr⟩ := hs D hstage had hd hdi d he hf' ht H hH hh
  exact ⟨u, hu, hu', fun L hl => hl.hasTypeModels hdi hh hstage had hH hz ht hu hfin hr⟩

variable [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **Conditional step for Lemma 3.8, induction with fixed-set models.** The selected fixed-set
maps persist as restrictions of one equivariant map. For each type occurring
off A, the Weyl trace orbits at exact stabilizer K correspond bijectively
to the ambient trace orbits of that type off A. The condition R on the
restriction computes its count argument in the ambient space. -/
theorem lemma_3_8_of_typeModelSteps (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (f : C(A, Y))
    (hf : ∀ (g : G) (x y : A), (y : X) = g • (x : X) → f y = g • f x)
    (hz : ∀ g : G, ∀ y ∈ Z, g • y ∈ Z) (hs : HasTypeModelSteps f Z R) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ x : A, F x = f x) ∧
      (F ⁻¹' Z \ A).Finite ∧ ∀ T ∈ orbitTypeOf G '' Aᶜ,
        ∃ (K : Subgroup G) (v : C(fixedSubMulAction K X, fixedSubMulAction K Y)),
          OrbitType.mk K = T ∧ (∀ (q : WeylGroup K) x, v (q • x) = q • v x) ∧
          (∀ x : fixedSubMulAction K X, F x = (v x : Y)) ∧
          BijOn (fixedOrbitInclusion K X) (exactTraceOrbits A v Z)
            (traceOrbitsOfType A T (F ⁻¹' Z)) ∧
          R K v (traceOrbitsOfType A T (F ⁻¹' Z)).ncard := by
  have hp : HasTypeModels A Z R A f := by
    refine ⟨finite_empty.subset fun _ ⟨⟨x, _, he⟩, h⟩ => (h (he ▸ x.2)).elim, ?_⟩
    rintro T ⟨x, ⟨hx, hx'⟩, _⟩
    exact (hx' hx).elim
  obtain ⟨F, hF, hpres, hfin, hmodels⟩ :=
    exists_extension_of_stratumSteps ha hi f hf hp (hs.stratumSteps hz)
  rw [partialMapTrace_restrict_univ] at hfin
  rw [← compl_eq_univ_sdiff, partialMapTrace_restrict_univ] at hmodels
  refine ⟨F, hF, hpres, hfin, fun T hT => ?_⟩
  obtain ⟨K, v, he, heq, hv, hb, hr⟩ := hmodels T hT
  exact ⟨K, v, he, heq, fun x => (hv x).choose_spec, hb, hr⟩

section Germs

open Filter Topology

variable [Zero Y]

/-- M lists the permitted local models for the restriction to each fixed
set. A positive orbit count is only permitted for an allowed type. -/
def ZeroGermCondition (A : Set X) (allowed : Set (OrbitType G))
    (M : ∀ K : Subgroup G, fixedSubMulAction K X → Set (fixedSubMulAction K X → Y))
    (H : Subgroup G) (v : C(fixedSubMulAction H X, fixedSubMulAction H Y)) (n : ℕ) : Prop :=
  (0 < n → OrbitType.mk H ∈ allowed) ∧
  ∀ x : fixedSubMulAction H X, (x : X) ∉ A → stabilizer G (x : X) = H → (v x : Y) = 0 →
    ∃ m ∈ M H x, ∀ᶠ y in 𝓝 x, (v y : Y) = m y

variable (allowed : Set (OrbitType G))
  (M : ∀ K : Subgroup G, fixedSubMulAction K X → Set (fixedSubMulAction K X → Y))

omit [Finite G] [T2Space X] [ContinuousConstSMul G X] [ContinuousConstSMul G Y] in
/-- Check the germ condition only at the fixed zeros outside the current
domain. Zeros on earlier strata impose no further tests at this step. -/
theorem zeroGermCondition_iff (hs : StratumStageFrom G A D) (had : A ⊆ D)
    (hm : H ∈ stabilizer G '' Dᶜ) (hh : higherIsotropy X H ⊆ D)
    (hu : (newFixedTrace D u {0}).Finite) :
    ZeroGermCondition A allowed M H u (fixedTraceOrbits D u {0}).ncard ↔
    ∀ x ∈ newFixedTrace D u {0}, OrbitType.mk H ∈ allowed ∧
      ∃ m ∈ M H x, ∀ᶠ y in 𝓝 x, (u y : Y) = m y := by
  have hpos : 0 < (fixedTraceOrbits D u {0}).ncard ↔ (newFixedTrace D u {0}).Nonempty := by
    rw [fixedTraceOrbits, ncard_pos (hu.image _), image_nonempty]
  rw [ZeroGermCondition, hpos, newFixedTrace_eq_exact hs had hm hh]
  constructor
  · rintro ⟨ha, hm⟩ x hx
    exact ⟨ha ⟨x, hx⟩, hm x hx.1 hx.2.1 hx.2.2⟩
  · intro h
    exact ⟨fun ⟨x, hx⟩ => (h x hx).1, fun x ha he hz => (h x ⟨ha, he, hz⟩).2⟩

/-- **Conditional step for Lemma 3.8, zeros on permitted strata and their fixed-set germs.**
If each relative Weyl extension supplies the permitted germs on its own
fixed set, the result has finitely many zeros off A and no such zeros at
excluded types. At every zero off A the restriction to a translated fixed
set agrees locally with a translated model. -/
theorem lemma_3_8_zeroGerms (ha : IsClosed A)
    (hi : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (f : C(A, Y))
    (hf : ∀ (g : G) (x y : A), (y : X) = g • (x : X) → f y = g • f x)
    (h0 : ∀ g : G, g • (0 : Y) = 0)
    (hs : HasTypeModelSteps f {0} (ZeroGermCondition A allowed M)) :
    ∃ F : C(X, Y), (∀ (g : G) x, F (g • x) = g • F x) ∧ (∀ x : A, F x = f x) ∧
      (F ⁻¹' {0} \ A).Finite ∧ ∀ x ∉ A, F x = 0 →
        orbitTypeOf G x ∈ allowed ∧
        ∃ (K : Subgroup G) (y : fixedSubMulAction K X) (g : G),
          stabilizer G (y : X) = K ∧ g • (y : X) = x ∧
            ∃ m ∈ M K y, ∀ᶠ z : fixedSubMulAction K X in 𝓝 y,
              F (g • (z : X)) = g • m z := by
  have hz : ∀ g : G, ∀ y ∈ ({0} : Set Y), g • y ∈ ({0} : Set Y) := by
    rintro g _ rfl
    exact h0 g
  obtain ⟨F, hF, hpres, hfin, hmod⟩ := lemma_3_8_of_typeModelSteps ha hi f hf hz hs
  refine ⟨F, hF, hpres, hfin, fun x ha' hx => ?_⟩
  obtain ⟨K, v, he, -, hv, hb, hc, hm⟩ := hmod _ ⟨x, ha', rfl⟩
  let T := orbitTypeOf G x
  have hmem : Quotient.mk (orbitRel G X) x ∈ traceOrbitsOfType A T (F ⁻¹' {0}) :=
    ⟨x, ⟨hx, ha', rfl⟩, rfl⟩
  have hft : (traceOfType A T (F ⁻¹' {0})).Finite :=
    hfin.subset fun _ h => ⟨h.1, h.2.1⟩
  have hpos := (ncard_pos (hft.image (Quotient.mk (orbitRel G X)))).mpr ⟨_, hmem⟩
  refine ⟨he ▸ hc hpos, ?_⟩
  obtain ⟨_, ⟨y, ⟨hya, hyk, hyz⟩, rfl⟩, hxy⟩ := hb.surjOn hmem
  have hrel : orbitRel G X x (y : X) := Quotient.exact hxy.symm
  obtain ⟨g, hg⟩ := orbitRel_apply.mp hrel
  obtain ⟨m, hmy, hlocal⟩ := hm y hya hyk hyz
  refine ⟨K, y, g, hyk, hg, m, hmy, ?_⟩
  filter_upwards [hlocal] with z hz
  rw [hF, hv, hz]

end Germs

end KushkuleyBalanov
