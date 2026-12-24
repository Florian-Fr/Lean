module

public import TopComb.EquivariantHomotopy.StableStemSplitting.GSetBasis
public import TopComb.Mackey.StableOrbits.StableComposition

/-!
# Entries of stable maps between finite `G`-sets

Let `G` be a finite group and let `A`, `Z` be finite `G`-sets. An element `w` of `ω₀ᴳ(A⁺; Z⁺)` is
determined by its **entries** (`TopComb.StableClasses.entryHom`): for `t ∈ A` with isotropy group
`H` and `s ∈ Z` with isotropy group `L ≤ H` in `H`, the entry is the element of `ω₀ᴸ(S⁰; S⁰)` which
is represented by the restriction of `w` to `L`, composed with the inclusion `S⁰ → A⁺` of the
point `t` and the projection `Z⁺ → S⁰` to the point `s` (`TopComb.StableClasses.ext_entryHom`).

* `TopComb.StableClasses.sum_orbitSource`: the decomposition of an element of `ω₀ᴳ(A⁺; Y)` along
  the orbits of `A`.
* `TopComb.StableClasses.entryHom_eq_one`, `TopComb.StableClasses.entryHom_eq_zero`: the entry of
  the class of a map `S^V ∧ A⁺ → S^V ∧ Z⁺` whose component at `(t, s)` is homotopic to the identity
  of `S^V`, respectively constant.

These are used for the category of stable maps between orbits of T. tom Dieck, *Transformation
Groups*, de Gruyter, 1987, IV.(8.14), Exercise 3, p. 278.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb.StableClasses

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace realSMulCommClass_of_complex

variable {G : Type*} [Group G] {A Z : Type*} [MulAction G A] [TopologicalSpace A]
  [DiscreteTopology A] [MulAction G Z] [TopologicalSpace Z] [DiscreteTopology Z]

/-! ### The decomposition of the source -/

section Source

variable {Y : Type*} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y} {hy₀ : ∀ g : G, g • y₀ = y₀}

/-- **The decomposition of the source into orbits**: an element of `ω₀ᴳ(A⁺; Y)` is the sum of its
composites with the maps `A⁺ → (G/H_j)⁺ → A⁺`, for representatives of the orbits of `A`. -/
theorem sum_orbitSource [Finite G] [TopologicalSpace G] [DiscreteTopology G] {J : Type*}
    [Fintype J] {H : J → Subgroup G} {t : J → A} (ht : IsOrbitRepresentatives H t)
    (w : StableClasses (AddBasepoint.smul_base (G := G) (Z := A)) hy₀) :
    ∑ j, (StableClasses.map (ht.orbitCollapse j) (.id G y₀)
      (StableClasses.map (ht.orbitInclusion j) (.id G y₀) w :
        StableClasses (AddBasepoint.smul_base (G := G) (Z := G ⧸ H j)) hy₀) :
          StableClasses (AddBasepoint.smul_base (G := G) (Z := A)) hy₀) = w := by
  have h1 := sum_cutHom_fibre (q := ht.index) (fun j ↦ isClopen_discrete _) ht.index_smul_eq
    (classOfMap (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := A)) (.id G _))
  have h2 := congrArg (compose w) h1
  rw [compose_id] at h2
  refine Eq.trans ?_ h2
  refine Eq.trans ?_ (map_sum (composeHom w) _ _).symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = compose w _
  rw [cutHom_apply, map_classOfMap, compose_classOfMap, map_map]
  refine congrArg (fun F ↦ StableClasses.map F (.id G y₀) w) ?_
  exact ht.orbitInclusion_comp_orbitCollapse j

variable [Finite G]

/-- **Detection on the points of the source**: an element of `ω₀ᴳ(A⁺; Y)` is zero if its
restrictions to the points of the finite `G`-set `A` are zero. -/
theorem eq_zero_of_orbitPointMap [Finite A] [ContinuousConstSMul G Y]
    {w : StableClasses (AddBasepoint.smul_base (G := G) (Z := A)) hy₀}
    (hw : ∀ t : A, (StableClasses.map (orbitPointMap.{u} (H := MulAction.stabilizer G t)
      fun _ hh ↦ hh) (.id _ y₀) (res (MulAction.stabilizer G t) w) :
        StableClasses (resFix _ (ZeroSphere.fix.{u} G)) (resFix _ hy₀)) = 0) : w = 0 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : Finite (MulAction.orbitRel.Quotient G A) := Quotient.finite _
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G A)
  have ht := IsOrbitRepresentatives.exists_representatives G A
  rw [← sum_orbitSource ht w]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : (StableClasses.map (ht.orbitInclusion j) (.id G y₀) w :
      StableClasses (AddBasepoint.smul_base (G := G)
        (Z := G ⧸ MulAction.stabilizer G j.out)) hy₀) = 0 := by
    refine (orbitSourceEquiv.{u} (isOrbitPoint_quotient _) hy₀).injective ?_
    rw [map_zero, orbitSourceEquiv_apply, res_map, map_map]
    refine Eq.trans (congrArg (fun F ↦ StableClasses.map F (.id _ y₀) _) ?_) (hw j.out)
    refine Subtype.ext (EquivariantMap.ext fun x ↦ ?_)
    rcases x with x | x
    · exact (ht.orbitInclusion_coe j 1).trans (congrArg Sum.inl (one_smul G _))
    · rfl
  rw [h1]
  exact map_zero (mapHom (ht.orbitCollapse j) (.id G y₀))

end Source

/-! ### Entries -/

section Entry

/-- **The entry** of an element of `ω₀ᴳ(A⁺; Z⁺)` at the points `t ∈ A` and `s ∈ Z`, for a subgroup
`H` which fixes `t` and a subgroup `L` of `H` which fixes `s`. -/
def entryHom {H : Subgroup G} {t : A} (ht : ∀ h ∈ H, h • t = t) {L : Subgroup H} {s : Z}
    (hs : ∀ l ∈ L, l • s = s) :
    StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := Z)) →+
      StableClasses (resFix L (resFix H (ZeroSphere.fix.{u} G)))
        (resFix L (ZeroSphere.fix.{u} H)) :=
  (orbitProjectionHom.{u} (resFix H (ZeroSphere.fix.{u} G)) hs).comp
    ((mapHom (orbitPointMap.{u} ht) (.id H _)).comp (resHom H))

omit [DiscreteTopology A] in
/-- The value of `TopComb.StableClasses.entryHom`. -/
theorem entryHom_apply {H : Subgroup G} {t : A} (ht : ∀ h ∈ H, h • t = t) {L : Subgroup H} {s : Z}
    (hs : ∀ l ∈ L, l • s = s) (w : StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := Z))) :
    entryHom.{u} ht hs w = StableClasses.map (.id L _) (orbitPointProjection.{u} hs)
      (res L (StableClasses.map (orbitPointMap.{u} ht) (.id H _) (res H w) :
        StableClasses (resFix H (ZeroSphere.fix.{u} G))
          (AddBasepoint.smul_base (G := H) (Z := Z)))) := rfl

/-- **Detection by entries**: an element of `ω₀ᴳ(A⁺; Z⁺)` is determined by its entries. -/
theorem ext_entryHom [Finite G] [Finite A] [Finite Z]
    {w w' : StableClasses (AddBasepoint.smul_base (G := G) (Z := A))
      (AddBasepoint.smul_base (G := G) (Z := Z))}
    (h : ∀ (H : Subgroup G) (t : A) (ht : ∀ h ∈ H, h • t = t) (L : Subgroup H) (s : Z)
      (hs : ∀ l ∈ L, l • s = s), entryHom.{u} ht hs w = entryHom.{u} ht hs w') :
    w = w' := by
  refine sub_eq_zero.1 (eq_zero_of_orbitPointMap.{u} fun t ↦ ?_)
  let : TopologicalSpace (MulAction.stabilizer G t) := ⊥
  have : DiscreteTopology (MulAction.stabilizer G t) := ⟨rfl⟩
  have : Finite (MulAction.orbitRel.Quotient (MulAction.stabilizer G t) Z) := Quotient.finite _
  refine eq_zero_of_orbitProjectionHom
    (IsOrbitRepresentatives.exists_representatives (MulAction.stabilizer G t) Z) fun j ↦ ?_
  have h1 := sub_eq_zero.2 (h _ t (fun _ hh ↦ hh)
    (MulAction.stabilizer (MulAction.stabilizer G t) j.out) j.out fun _ hl ↦ hl)
  rw [← map_sub] at h1
  exact h1

/-! ### Entries of representatives -/

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [DistribMulAction G V] [SMulCommClass G ℂ V] {H : Subgroup G} {t : A}
  (ht : ∀ h ∈ H, h • t = t) {L : Subgroup H} {s : Z} (hs : ∀ l ∈ L, l • s = s)
  (f : PointedEquivariantMap G (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := A)))
    (RepSuspension G V (AddBasepoint.smul_base (G := G) (Z := Z))) Smash.base Smash.base)

omit [DiscreteTopology A] in
/-- **The entry of a representative** `f : S^V ∧ A⁺ → S^V ∧ Z⁺`: if `f(x ∧ t) = q(x) ∧ s`, except
that `f(x ∧ t) = y ∧ s'` for a point `s' ≠ s` is allowed when `q(x) = ∞`, then the entry of the
class of `f` at `(t, s)` is represented by `q ∧ id`. -/
theorem entryHom_stableClass (q : PointedEquivariantMap L (OnePoint V) (OnePoint V) ∞ ∞)
    (hf : ∀ x, f.1 (Smash.mk x (Sum.inl t)) = Smash.mk (q.1 x) (Sum.inl s) ∨
      q.1 x = ∞ ∧ ∃ y : OnePoint V, ∃ s' ≠ s,
        f.1 (Smash.mk x (Sum.inl t)) = Smash.mk y (Sum.inl s')) :
    entryHom.{u} ht hs (stableClass (V := V) (.mk f)) = stableClass (V := V)
      (.mk (smashLeft onePoint_smul_infty onePoint_smul_infty
        (resFix L (ZeroSphere.fix.{u} H)) q)) := by
  rw [entryHom_apply, res_stableClass, resRep_mk, map_stableClass_of, repClassesMap_mk,
    res_stableClass, resRep_mk, map_stableClass_of, repClassesMap_mk]
  refine congrArg stableClass (congrArg PointedEquivariantHomotopyClasses.mk
    (Smash.map_ext fun x z ↦ ?_))
  rcases z with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · have hbase (h : q.1 x = ∞) : (Smash.mk (q.1 x) (Sum.inl PUnit.unit) :
        RepSuspension L V (resFix L (ZeroSphere.fix.{u} H))) = Smash.base := by
      rw [h]
      exact Smash.mk_left _
    let P := (repSmashMap (resFix L (AddBasepoint.smul_base (G := H) (Z := Z)))
      (resFix L (ZeroSphere.fix.{u} H)) V (orbitPointProjection.{u} hs)).comp
        ((toRes L (AddBasepoint.smul_base (G := H) (Z := Z)) V).comp
          (((repSmashMap (AddBasepoint.smul_base (G := H) (Z := Z))
            (AddBasepoint.smul_base (G := H) (Z := Z)) V (.id H _)).comp
              (toRes H (AddBasepoint.smul_base (G := G) (Z := Z)) V)).res L))
    have hP (y : OnePoint V) (s' : Z) : P.1 (Smash.mk y (Sum.inl s')) =
      Smash.mk y ((orbitPointProjection.{u} hs).1 (Sum.inl s')) := rfl
    change P.1 (f.1 (Smash.mk x (Sum.inl t))) = Smash.mk (q.1 x) (Sum.inl PUnit.unit)
    rcases hf x with h | ⟨h, y, s', hs', h'⟩
    · rw [h, hP, orbitPointProjection_self]
    · rw [h', hP, orbitPointProjection_of_ne hs hs', hbase h]
      exact Smash.mk_right _
  · exact (Smash.map_mk_right _ x).trans (Smash.map_mk_right _ x).symm

omit [DiscreteTopology A] in
/-- The entry is `1` if the component of the representative at `(t, s)` is homotopic to the
identity of `S^V`. -/
theorem entryHom_eq_one (q : PointedEquivariantMap L (OnePoint V) (OnePoint V) ∞ ∞)
    (hq : PointedEquivariantHomotopic q (.id L ∞))
    (hf : ∀ x, f.1 (Smash.mk x (Sum.inl t)) = Smash.mk (q.1 x) (Sum.inl s) ∨
      q.1 x = ∞ ∧ ∃ y : OnePoint V, ∃ s' ≠ s,
        f.1 (Smash.mk x (Sum.inl t)) = Smash.mk y (Sum.inl s')) :
    entryHom.{u} ht hs (stableClass (V := V) (.mk f)) = classOfMap _ _ (.id L _) := by
  rw [entryHom_stableClass ht hs f q hf, ← stableClass_mk_repSmashMap _ _ (V := V)]
  refine congrArg stableClass (PointedEquivariantHomotopyClasses.mk_eq_mk_iff.2 ?_)
  refine (smashLeft_homotopic onePoint_smul_infty onePoint_smul_infty _ hq).trans ?_
  refine Eq.mp (congrArg _ (Smash.map_ext fun x z ↦ rfl)) (PointedEquivariantHomotopic.refl _)

omit [DiscreteTopology A] in
/-- The entry is `0` if the component of the representative at `(t, s)` is constant. -/
theorem entryHom_eq_zero (hf : ∀ x, f.1 (Smash.mk x (Sum.inl t)) = Smash.base ∨
      ∃ y : OnePoint V, ∃ s' ≠ s,
        f.1 (Smash.mk x (Sum.inl t)) = Smash.mk y (Sum.inl s')) :
    entryHom.{u} ht hs (stableClass (V := V) (.mk f)) = 0 := by
  rw [entryHom_stableClass ht hs f (.const ∞ onePoint_smul_infty) fun x ↦
    (hf x).imp (fun h ↦ h.trans (Smash.mk_left _).symm) fun h ↦ ⟨rfl, h⟩, ← stableClass_zeroClass
      (V := V)]
  exact congrArg stableClass (congrArg PointedEquivariantHomotopyClasses.mk
    (Smash.map_ext fun x z ↦ Smash.mk_left _))

end Entry

end TopComb.StableClasses
