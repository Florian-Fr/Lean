module

public import TopComb.TransformationGroups.FixedPointSets
public import TopComb.TransformationGroups.OrbitStructure
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Order.Closure
public import Mathlib.Topology.CompactOpen

/-!
# Orbit spaces, fixed sets and orbit types: exercises of Chapter I

Exercises 1, 2, 4, 9 and 12 of Chapter I of G. E. Bredon, *Introduction to Compact
Transformation Groups* (Academic Press, 1972), pp. 67–69.

* `TopComb.normalQuotientOrbitHomeomorph`: for a normal subgroup `N`, the orbit space of the
  action of `G ⧸ N` on `X / N` is homeomorphic to `X / G` (Exercise I.1).
* `TopComb.fixedClosure`: `A' = X^{G_A}`, with `G_A` the fixing subgroup of `A`;
  `TopComb.fixedClosureOperator` is the closure operator `A ↦ A'`, and
  `TopComb.union_fixedClosure_subset` gives `A' ∪ B' ⊆ (A ∪ B)'`; the permutation group of
  `Fin 3` shows that this inclusion can be strict (`TopComb.fixedClosure_union_ne_perm`)
  (Exercise I.2).
* `TopComb.orbitTypeTopology`: the smallest topology on the orbit types for which the set of types
  `≤ type(G/H)` is closed for every `H`; `TopComb.continuous_orbitStructure` (Exercise I.4).
* `TopComb.exists_isOpen_invariant_subset`: invariant open neighbourhoods of orbits for compact
  groups (Exercise I.9).
* `TopComb.fixedCosetEquivariantMapHomeomorph`: the homeomorphism `(G/K)^H ≅ Map^G(G/H, G/K)`
  (Exercise I.12).

Bredon orders the orbit types by `type(G/H) ≤ type(G/K)` when `K` is conjugate to a subgroup
of `H` (p. 42); `OrbitType G` carries the opposite order of subconjugacy of isotropy groups, so the
types `≤ type(G/H)` of the book are the set `Set.Ici (OrbitType.mk H)`.
-/

@[expose] public section

open Set Topology MulAction Function Pointwise

namespace TopComb

/-! ### Exercise I.1: quotients by a normal subgroup -/

section NormalQuotient

variable {G : Type*} [Group G] (X : Type*) [MulAction G X] [TopologicalSpace X]
  (N : Subgroup G) [N.Normal]

/-- The map `(X/N)/(G/N) → X/G`, `G/N (N x) ↦ G x`. -/
def normalQuotientOrbitFun :
    letI := normalQuotientMulAction X N
    orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) → orbitRel.Quotient G X :=
  letI := normalQuotientMulAction X N
  Quotient.lift
    (Quotient.lift (Quotient.mk (orbitRel G X)) fun x y hxy => by
      obtain ⟨n, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hxy)
      exact Quotient.sound (orbitRel_apply.2 ⟨(n : G), rfl⟩))
    fun ξ η hξη => by
      obtain ⟨a, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hξη)
      induction a using QuotientGroup.induction_on with | H g =>
      induction η using Quotient.inductionOn with | h x =>
      exact Quotient.sound (orbitRel_apply.2 ⟨g, rfl⟩)

/-- The map `X/G → (X/N)/(G/N)`, `G x ↦ G/N (N x)`. -/
def normalQuotientOrbitInv :
    letI := normalQuotientMulAction X N
    orbitRel.Quotient G X → orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) :=
  letI := normalQuotientMulAction X N
  Quotient.lift (fun x => Quotient.mk _ (Quotient.mk (orbitRel N X) x)) fun x y hxy => by
    obtain ⟨g, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hxy)
    exact Quotient.sound (orbitRel_apply.2 ⟨(g : G ⧸ N), rfl⟩)

/-- **Orbit spaces of quotient actions** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Exercise 1 (p. 67)). For a normal subgroup `N` of `G`, the induced action of
`G ⧸ N` on `X / N` (`TopComb.normalQuotientMulAction`) has orbit space homeomorphic to `X / G`, by
the map `G/N (N x) ↦ G x`. -/
def normalQuotientOrbitHomeomorph :
    letI := normalQuotientMulAction X N
    orbitRel.Quotient (G ⧸ N) (orbitRel.Quotient N X) ≃ₜ orbitRel.Quotient G X :=
  letI := normalQuotientMulAction X N
  { toFun := normalQuotientOrbitFun X N
    invFun := normalQuotientOrbitInv X N
    left_inv := fun ξ => by
      induction ξ using Quotient.inductionOn with | h η =>
      induction η using Quotient.inductionOn with | h x => rfl
    right_inv := fun ξ => by
      induction ξ using Quotient.inductionOn with | h x => rfl
    continuous_toFun := continuous_quot_lift _ (continuous_quot_lift _ continuous_quot_mk)
    continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp continuous_quot_mk) }

theorem normalQuotientOrbitHomeomorph_mk (x : X) :
    letI := normalQuotientMulAction X N
    normalQuotientOrbitHomeomorph X N (Quotient.mk _ (Quotient.mk (orbitRel N X) x)) =
      Quotient.mk (orbitRel G X) x :=
  rfl

end NormalQuotient

/-! ### Exercise I.2: the closure operator `A ↦ X^{G_A}` -/

section FixedClosure

variable (G : Type*) {X : Type*} [Group G] [MulAction G X]

/-- `A' = X^{G_A}`: the fixed set of the subgroup `G_A = {g | g a = a for all a ∈ A}`. -/
def fixedClosure (A : Set X) : Set X :=
  fixedPoints (fixingSubgroup G A) X

variable {G}

theorem mem_fixedClosure_iff {A : Set X} {x : X} :
    x ∈ fixedClosure G A ↔ ∀ g : G, (∀ a ∈ A, g • a = a) → g • x = x :=
  ⟨fun hx g hg => hx ⟨g, (mem_fixingSubgroup_iff G).2 hg⟩,
    fun hx g => hx g ((mem_fixingSubgroup_iff G).1 g.2)⟩

/-- `A ⊆ B` implies `G_A ⊇ G_B`. -/
theorem fixingSubgroup_anti {A B : Set X} (h : A ⊆ B) :
    fixingSubgroup G B ≤ fixingSubgroup G A :=
  fixingSubgroup_antitone G X h

/-- `H ⊆ K` implies `X^H ⊇ X^K`. -/
theorem fixedPoints_anti {H K : Subgroup G} (h : H ≤ K) :
    fixedPoints K X ⊆ fixedPoints H X :=
  fixedPoints_subgroup_antitone G X h

/-- `A ⊆ A'`. -/
theorem subset_fixedClosure (A : Set X) : A ⊆ fixedClosure G A :=
  fun a ha => mem_fixedClosure_iff.2 fun _ hg => hg a ha

/-- `G_{A'} = G_A`. -/
theorem fixingSubgroup_fixedClosure (A : Set X) :
    fixingSubgroup G (fixedClosure G A) = fixingSubgroup G A :=
  le_antisymm (fixingSubgroup_anti (subset_fixedClosure A))
    fun g hg => (mem_fixingSubgroup_iff G).2 fun _ hx => mem_fixedClosure_iff.1 hx g
      ((mem_fixingSubgroup_iff G).1 hg)

/-- `A'' = A'`. -/
theorem fixedClosure_fixedClosure (A : Set X) :
    fixedClosure G (fixedClosure G A) = fixedClosure G A := by
  rw [fixedClosure, fixingSubgroup_fixedClosure, fixedClosure]

theorem fixedClosure_mono {A B : Set X} (h : A ⊆ B) : fixedClosure G A ⊆ fixedClosure G B :=
  fixedPoints_anti (fixingSubgroup_anti h)

/-- `A' ∪ B' ⊆ (A ∪ B)'`. -/
theorem union_fixedClosure_subset (A B : Set X) :
    fixedClosure G A ∪ fixedClosure G B ⊆ fixedClosure G (A ∪ B) :=
  union_subset (fixedClosure_mono subset_union_left) (fixedClosure_mono subset_union_right)

variable (G X) in
/-- **The closure operator `A ↦ A'`.** The map `A ↦ X^{G_A}` is monotone, extensive and
idempotent. -/
def fixedClosureOperator : ClosureOperator (Set X) :=
  ClosureOperator.mk' (fixedClosure G) (fun _ _ h => fixedClosure_mono h) subset_fixedClosure
    fun A => (fixedClosure_fixedClosure A).le

@[simp]
theorem fixedClosureOperator_apply (A : Set X) : fixedClosureOperator G X A = fixedClosure G A :=
  rfl

/-- **The union `{0} ∪ {1}` for the permutations of `Fin 3`.** For the symmetric group of
`{0, 1, 2}`, `({0} ∪ {1})' = {0, 1, 2}` while `{0}' ∪ {1}' = {0, 1}`. -/
theorem fixedClosure_union_ne_perm :
    fixedClosure (Equiv.Perm (Fin 3)) ({0} ∪ {1} : Set (Fin 3)) ≠
      fixedClosure (Equiv.Perm (Fin 3)) {0} ∪ fixedClosure (Equiv.Perm (Fin 3)) {1} := by
  intro h
  have h2 : (2 : Fin 3) ∈ fixedClosure (Equiv.Perm (Fin 3)) ({0} ∪ {1} : Set (Fin 3)) := by
    refine mem_fixedClosure_iff.2 fun σ hσ => ?_
    have h0 : σ 0 = 0 := hσ 0 (Or.inl rfl)
    have h1 : σ 1 = 1 := hσ 1 (Or.inr rfl)
    show σ 2 = 2
    have hne0 : σ 2 ≠ 0 := fun h' => absurd (σ.injective (h'.trans h0.symm)) (by decide)
    have hne1 : σ 2 ≠ 1 := fun h' => absurd (σ.injective (h'.trans h1.symm)) (by decide)
    revert hne0 hne1
    generalize σ 2 = k
    decide +revert
  rw [h] at h2
  rcases h2 with h2 | h2
  · have := mem_fixedClosure_iff.1 h2 (Equiv.swap 1 2) fun a ha => by
      rw [mem_singleton_iff.1 ha]; rfl
    exact absurd this (by decide)
  · have := mem_fixedClosure_iff.1 h2 (Equiv.swap 0 2) fun a ha => by
      rw [mem_singleton_iff.1 ha]; rfl
    exact absurd this (by decide)

end FixedClosure

/-! ### Exercise I.4: the topology on the orbit types -/

section OrbitTypeTopology

variable (G : Type*) [Group G]

/-- **The topology on the orbit types** (Bredon, *Introduction to Compact Transformation Groups*,
Chapter I, Exercise 4 (p. 68)): the smallest topology on `OrbitType G` for which the set of types
`≤ type(G/H)` (in the order of the book, the set `Set.Ici (OrbitType.mk H)` of isotropy types
containing a conjugate of `H`) is closed for every subgroup `H`. -/
@[instance_reducible]
def orbitTypeTopology : TopologicalSpace (OrbitType G) :=
  TopologicalSpace.generateFrom {s | ∃ H : Subgroup G, s = (Ici (OrbitType.mk H))ᶜ}

theorem isClosed_Ici_orbitTypeTopology (H : Subgroup G) :
    IsClosed[orbitTypeTopology G] (Ici (OrbitType.mk H)) :=
  @IsClosed.mk _ (orbitTypeTopology G) _ (TopologicalSpace.GenerateOpen.basic _ ⟨H, rfl⟩)

/-- `orbitTypeTopology G` is the smallest topology for which every set `Ici (OrbitType.mk H)` is
closed: a topology has these closed sets exactly when it is finer. -/
theorem le_orbitTypeTopology_iff (t : TopologicalSpace (OrbitType G)) :
    t ≤ orbitTypeTopology G ↔ ∀ H : Subgroup G, IsClosed[t] (Ici (OrbitType.mk H)) := by
  rw [orbitTypeTopology, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  constructor
  · intro h H
    exact @IsClosed.mk _ t _ (h ⟨H, rfl⟩)
  · rintro h _ ⟨H, rfl⟩
    exact (h H).isOpen_compl

variable {G} {X : Type*} [MulAction G X]

theorem orbitType_mk_le_mk_of_le {H K : Subgroup G} (h : H ≤ K) :
    OrbitType.mk H ≤ OrbitType.mk K :=
  OrbitType.mk_le_mk_iff.2 ⟨1, by rwa [map_one, one_smul]⟩

/-- The points `x` whose isotropy group contains a conjugate of `H` form the saturation `G(X^H)`
of the fixed set `X^H = {x | H ⊆ G_x}`. -/
theorem setOf_mk_le_orbitTypeOf (H : Subgroup G) :
    {x : X | OrbitType.mk H ≤ orbitTypeOf G x} =
      (univ : Set G) • {y : X | H ≤ stabilizer G y} := by
  ext x
  simp only [mem_ofPred_eq, mem_smul, mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨g, hg⟩ := OrbitType.mk_le_mk_iff.1 h
    refine ⟨g, g⁻¹ • x, fun k hk => ?_, smul_inv_smul g x⟩
    have hmem : MulAut.conj g • k ∈ MulAut.conj g • H := Subgroup.smul_mem_pointwise_smul _ _ _ hk
    have hk' := hg hmem
    rw [MulAut.smul_def, MulAut.conj_apply, mem_stabilizer_iff] at hk'
    rw [mem_stabilizer_iff]
    calc (k : G) • g⁻¹ • x = g⁻¹ • (g * k * g⁻¹) • x := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • x := by rw [hk']
  · rintro ⟨g, y, hy, rfl⟩
    rw [orbitTypeOf_smul]
    exact orbitType_mk_le_mk_of_le hy

/-- **Continuity of the orbit structure** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Exercise 4 (p. 68)). For a compact group `G` and a `G`-space `X`, the map
`τ : X/G → 𝒪_G` assigning to an orbit its type is continuous for `orbitTypeTopology G`. -/
theorem continuous_orbitStructure [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TopologicalSpace X] [T2Space X] [ContinuousSMul G X] :
    Continuous[_, orbitTypeTopology G] (orbitStructure G (X := X)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨H, rfl⟩
  rw [preimage_compl, isOpen_compl_iff]
  refine isQuotientMap_quotient_mk'.isClosed_preimage.1 ?_
  change IsClosed {x : X | OrbitType.mk H ≤ orbitTypeOf G x}
  rw [setOf_mk_le_orbitTypeOf]
  refine isClosed_univ_smul_of_compactSpace ?_
  have : {y : X | H ≤ stabilizer G y} = ⋂ h : H, {y : X | (h : G) • y = y} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hy h => hy h.2, fun hy h hh => hy ⟨h, hh⟩⟩
  rw [this]
  exact isClosed_iInter fun h => isClosed_eq (continuous_const_smul _) continuous_id

end OrbitTypeTopology

/-! ### Exercise I.9: invariant neighbourhoods of orbits -/

section InvariantNeighbourhood

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MulAction G X] [TopologicalSpace X] [ContinuousSMul G X]

/-- **Invariant neighbourhoods of orbits** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Exercise 9 (p. 69)). For a compact group `G`, every neighbourhood `U` of an
orbit `G(x)` contains an invariant open neighbourhood `V` of `G(x)`. -/
theorem exists_isOpen_invariant_subset {x : X} {U : Set X} (hU : U ∈ 𝓝ˢ (orbit G x)) :
    ∃ V : Set X, IsOpen V ∧ (∀ g : G, ∀ y ∈ V, g • y ∈ V) ∧ orbit G x ⊆ V ∧ V ⊆ U := by
  obtain ⟨W, hWo, hxW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  have hC : IsClosed ((univ : Set G) • Wᶜ) :=
    isClosed_univ_smul_of_compactSpace hWo.isClosed_compl
  refine ⟨((univ : Set G) • Wᶜ)ᶜ, hC.isOpen_compl, fun g y hy hgy => hy ?_, ?_, ?_⟩
  · obtain ⟨k, -, z, hz, hkz⟩ := hgy
    refine ⟨g⁻¹ * k, mem_univ _, z, hz, ?_⟩
    change (g⁻¹ * k) • z = y
    rw [mul_smul, show k • z = g • y from hkz, inv_smul_smul]
  · rintro _ ⟨g, rfl⟩ ⟨k, -, z, hz, hkz⟩
    refine hz (hxW ⟨k⁻¹ * g, ?_⟩)
    change (k⁻¹ * g) • x = z
    rw [mul_smul, ← show k • z = g • x from hkz, inv_smul_smul]
  · intro y hy
    by_contra hyU
    exact hy ⟨1, mem_univ _, y, fun hyW => hyU (hWU hyW), one_smul G y⟩

end InvariantNeighbourhood

/-! ### Exercise I.12: fixed cosets and equivariant maps -/

section FixedCosets

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H K : Subgroup G)

/-- The map `(gK, hH) ↦ h g K` on `(G/K)^H × G/H`. -/
def fixedCosetAct (p : fixedPoints H (G ⧸ K) × G ⧸ H) : G ⧸ K :=
  Quotient.liftOn' p.2 (fun g => g • (p.1 : G ⧸ K)) fun g g' hgg => by
    have hh : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.1 hgg
    show g • (p.1 : G ⧸ K) = g' • (p.1 : G ⧸ K)
    rw [show g' = g * (g⁻¹ * g') by group, mul_smul]
    exact congrArg (g • ·) (p.1.2 ⟨_, hh⟩).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem fixedCosetAct_mk (q : fixedPoints H (G ⧸ K)) (g : G) :
    fixedCosetAct H K (q, (g : G ⧸ H)) = g • (q : G ⧸ K) :=
  rfl

theorem continuous_fixedCosetAct : Continuous (fixedCosetAct H K) := by
  have hq : IsQuotientMap (Prod.map (id : fixedPoints H (G ⧸ K) → _) (QuotientGroup.mk (s := H))) :=
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk).isQuotientMap
  rw [hq.continuous_iff]
  exact continuous_snd.smul (continuous_subtype_val.comp continuous_fst)

/-- The equivariant map `G/H → G/K`, `gH ↦ g q`, of a point `q ∈ (G/K)^H`. -/
def fixedCosetMap (q : fixedPoints H (G ⧸ K)) : C(G ⧸ H, G ⧸ K) :=
  ContinuousMap.curry ⟨fixedCosetAct H K, continuous_fixedCosetAct H K⟩ q

theorem fixedCosetMap_mk (q : fixedPoints H (G ⧸ K)) (g : G) :
    fixedCosetMap H K q (g : G ⧸ H) = g • (q : G ⧸ K) :=
  rfl

theorem fixedCosetMap_smul (q : fixedPoints H (G ⧸ K)) (g : G) (r : G ⧸ H) :
    fixedCosetMap H K q (g • r) = g • fixedCosetMap H K q r := by
  induction r using QuotientGroup.induction_on with | H g' =>
  rw [MulAction.Quotient.smul_mk, fixedCosetMap_mk, fixedCosetMap_mk, smul_eq_mul, mul_smul]

omit [IsTopologicalGroup G] in
theorem apply_one_mem_fixedPoints
    (f : {f : C(G ⧸ H, G ⧸ K) // ∀ (g : G) r, f (g • r) = g • f r}) :
    f.1 ((1 : G) : G ⧸ H) ∈ fixedPoints H (G ⧸ K) := fun h => by
  change (h : G) • f.1 _ = _
  rw [← f.2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  congr 1
  exact QuotientGroup.eq.2 (by simp)

/-- **Fixed cosets and equivariant maps** (Bredon, *Introduction to Compact Transformation
Groups*, Chapter I, Exercise 12 (p. 69)). The map `a⁻¹K ↦ R_a^{K,H}`, `R_a^{K,H}(gH) = g a⁻¹ K`,
is a homeomorphism of the fixed set `(G/K)^H` onto the space `Map^G(G/H, G/K)` of equivariant
maps with the compact-open topology; its inverse is the evaluation at `eH`. -/
def fixedCosetEquivariantMapHomeomorph :
    fixedPoints H (G ⧸ K) ≃ₜ {f : C(G ⧸ H, G ⧸ K) // ∀ (g : G) r, f (g • r) = g • f r} where
  toFun q := ⟨fixedCosetMap H K q, fixedCosetMap_smul H K q⟩
  invFun f := ⟨f.1 ((1 : G) : G ⧸ H), apply_one_mem_fixedPoints H K f⟩
  left_inv q := Subtype.ext (one_smul G (q : G ⧸ K))
  right_inv f := by
    refine Subtype.ext (ContinuousMap.ext fun r => ?_)
    induction r using QuotientGroup.induction_on with | H g =>
    show g • f.1 ((1 : G) : G ⧸ H) = f.1 (g : G ⧸ H)
    rw [← f.2, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  continuous_toFun := (ContinuousMap.curry ⟨fixedCosetAct H K,
    continuous_fixedCosetAct H K⟩).continuous.subtype_mk _
  continuous_invFun := ((continuous_eval_const _).comp
    continuous_subtype_val).subtype_mk _

theorem fixedCosetEquivariantMapHomeomorph_apply (a : G)
    (ha : ((a⁻¹ : G) : G ⧸ K) ∈ fixedPoints H (G ⧸ K)) (g : G) :
    (fixedCosetEquivariantMapHomeomorph H K ⟨_, ha⟩).1 (g : G ⧸ H) = ((g * a⁻¹ : G) : G ⧸ K) := by
  show g • ((a⁻¹ : G) : G ⧸ K) = _
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

end FixedCosets

end TopComb
