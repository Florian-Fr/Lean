module

public import TopComb.EquivariantHomotopy.StableStemSplitting.ClopenCut
public import TopComb.EquivariantHomotopy.StableStemSplitting.StemBasis
public import TopComb.EquivariantHomotopy.StableStemSplitting.Transfer

/-!
# Stable classes with values in a `G`-set

Let `G` be a finite group and `S` a discrete `G`-set. A point `s ∈ S` and a subgroup `K` which fixes
`s` define the `G`-map `f : G/K → S`, `f(g) = gs`, and the element
`x(f) = f_* τ_{G/K} ∈ ω₀ᴳ(S⁰; S⁺)`, where `τ_{G/K}` is the image of the identity under
`ω₀ᴷ(S⁰; S⁰) → ω₀ᴳ(S⁰; (G/K)⁺)` (`TopComb.pointClass`).

* `TopComb.pointClass_conj`: `x(f)` depends only on the isomorphism class of the object
  `f : G/K → S` of the category `π₀(G, S)`.
* `TopComb.StableClasses.orbitProjectionsEquiv`: if `S` has finitely many orbits with
  representatives `s_j` and isotropy groups `H_j`, then
  `ω₀ᴳ(T; S⁺) ≅ ∏ ω₀^{H_j}(T; S⁰)`.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercise 7, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u

attribute [local instance] continuousConstSMul_of_discreteSpace

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-! ### Independence of the point of the orbit -/

section Points

variable {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S]

/-- **The class of an orbit** does not depend on the choice of the point of the orbit. -/
theorem StableClasses.orbitUnit_eq [Finite S] {H H' : Subgroup G} {s s' : S}
    (hs : IsOrbitPoint H s) (hs' : IsOrbitPoint H' s') : orbitUnit.{u} hs = orbitUnit hs' :=
  ((setPoints G S).transferClass_eq_orbitUnit hs).symm.trans
    ((setPoints G S).transferClass_eq_orbitUnit hs')

/-- A map of orbits which preserves points with the same isotropy group preserves the classes of
the orbits. -/
theorem StableClasses.map_orbitUnit {T : Type*} [MulAction G T] [TopologicalSpace T]
    [DiscreteTopology T] {H : Subgroup G} {s : S} {t : T} (hs : IsOrbitPoint H s)
    (ht : IsOrbitPoint H t) (θ : PointedEquivariantMap G (AddBasepoint S) (AddBasepoint T)
      (Sum.inr ()) (Sum.inr ())) (hθ : θ.1 (Sum.inl s) = Sum.inl t) :
    StableClasses.map (.id G _) θ (orbitUnit.{u} hs) = orbitUnit ht := by
  refine eq_orbitUnit ht ?_
  rw [orbitProjectionHom_apply, res_map, map_map]
  refine Eq.trans ?_ (orbitProjectionHom_orbitUnit hs)
  rw [orbitProjectionHom_apply]
  refine congrArg (fun F ↦ StableClasses.map (.id H _) F (res H (orbitUnit.{u} hs)))
    (Subtype.ext (EquivariantMap.ext fun x ↦ ?_))
  change (orbitPointProjection ht.smul_eq).1 (θ.1 x) = (orbitPointProjection hs.smul_eq).1 x
  rcases x with x | x
  · obtain ⟨g, rfl⟩ := hs.exists_smul_eq x
    have h1 : θ.1 (Sum.inl (g • s)) = Sum.inl (g • t) :=
      (θ.1.map_smul g (Sum.inl s)).trans (congrArg (g • ·) hθ)
    rw [h1]
    by_cases hg : g ∈ H
    · rw [hs.smul_eq g hg, ht.smul_eq g hg, orbitPointProjection_self, orbitPointProjection_self]
    · rw [orbitPointProjection_of_ne _ fun h ↦ hg ((hs.smul_eq_iff g).1 h),
        orbitPointProjection_of_ne _ fun h ↦ hg ((ht.smul_eq_iff g).1 h)]
  · exact (congrArg _ θ.2).trans rfl

end Points

/-! ### The classes `x(f)` -/

section PointClass

variable {S : Type*} [MulAction G S] [TopologicalSpace S]

/-- **The element** `x(f) ∈ ω₀ᴳ(S⁰; S⁺)` of the `G`-map `f : G/K → S`, `g ↦ gs`, for a point `s`
which is fixed by the subgroup `K` (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 7,
p. 160): the image under `f` of the class of the orbit `G/K`. -/
def pointClass (K : Subgroup G) (s : S) (hs : ∀ k ∈ K, k • s = s) :
    StableClasses (ZeroSphere.fix.{u} G) (AddBasepoint.smul_base (G := G) (Z := S)) :=
  StableClasses.map (.id G _) ((isOrbitPoint_quotient K).lift AddBasepoint.smul_base (Sum.inl s)
    fun k hk ↦ congrArg Sum.inl (hs k hk)) (StableClasses.orbitUnit (isOrbitPoint_quotient K))

/-- The element `x(f)` can be computed with each orbit `T` with a point `t` of isotropy group `K`.
-/
theorem pointClass_eq_map {T : Type*} [MulAction G T] [TopologicalSpace T] [DiscreteTopology T]
    {K : Subgroup G} {t : T} (ht : IsOrbitPoint K t) (s : S) (hs : ∀ k ∈ K, k • s = s) :
    pointClass.{u} K s hs = StableClasses.map (.id G _) (ht.lift AddBasepoint.smul_base (Sum.inl s)
      fun k hk ↦ congrArg Sum.inl (hs k hk)) (StableClasses.orbitUnit ht) := by
  let θ := (isOrbitPoint_quotient K).lift (AddBasepoint.smul_base (G := G) (Z := T)) (Sum.inl t)
    fun k hk ↦ congrArg Sum.inl (ht.smul_eq k hk)
  have hθ : θ.1 (Sum.inl ((1 : G) : G ⧸ K)) = Sum.inl t := (isOrbitPoint_quotient K).lift_self _ _ _
  rw [← StableClasses.map_orbitUnit (isOrbitPoint_quotient K) ht θ hθ, StableClasses.map_map]
  refine congrArg (fun F ↦ StableClasses.map (.id G _) F _)
    ((isOrbitPoint_quotient K).ext_map ?_)
  refine ((isOrbitPoint_quotient K).lift_self _ _ _).trans ?_
  have h1 := ht.lift_self (AddBasepoint.smul_base (G := G) (Z := S)) (Sum.inl s)
    fun k hk ↦ congrArg Sum.inl (hs k hk)
  exact ((congrArg (ht.lift (AddBasepoint.smul_base (G := G) (Z := S)) (Sum.inl s)
    fun k hk ↦ congrArg Sum.inl (hs k hk)).1 hθ).trans h1).symm

/-- The elements `x(f)` are natural in `S`. -/
theorem map_pointClass {S' : Type*} [MulAction G S'] [TopologicalSpace S'] (K : Subgroup G) (s : S)
    (hs : ∀ k ∈ K, k • s = s) (φ : EquivariantMap G S S') :
    StableClasses.map (.id G _) (AddBasepoint.map φ) (pointClass.{u} K s hs) =
      pointClass K (φ s) fun k hk ↦ (φ.map_smul k s).symm.trans (congrArg φ (hs k hk)) := by
  rw [pointClass, StableClasses.map_map]
  refine congrArg (fun F ↦ StableClasses.map (.id G _) F _)
    ((isOrbitPoint_quotient K).ext_map ?_)
  refine Eq.trans ?_ ((isOrbitPoint_quotient K).lift_self _ _ _).symm
  exact congrArg (AddBasepoint.map φ).1 ((isOrbitPoint_quotient K).lift_self
    (AddBasepoint.smul_base (G := G) (Z := S)) (Sum.inl s) fun k hk ↦ congrArg Sum.inl (hs k hk))

/-- **The element** `x(f)` **depends only on the isomorphism class of** `f : G/K → S` in the
category `π₀(G, S)`: it does not change if `(K, s)` is replaced by `(gKg⁻¹, gs)`. -/
theorem pointClass_conj {K K' : Subgroup G} {s s' : S} (hs : ∀ k ∈ K, k • s = s)
    (hs' : ∀ k ∈ K', k • s' = s') (g : G) (hK : K' = K.map (MulAut.conj g).toMonoidHom)
    (hg : s' = g • s) : pointClass.{u} K s hs = pointClass K' s' hs' := by
  have hp : IsOrbitPoint K' (g • ((1 : G) : G ⧸ K)) := by
    refine ⟨fun a ↦ ?_, fun t ↦ ?_⟩
    · rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, (isOrbitPoint_quotient K).smul_eq_iff, hK,
        Subgroup.mem_map]
      refine ⟨fun h ↦ ⟨_, h, ?_⟩, ?_⟩
      · change g * (g⁻¹ * a * g) * g⁻¹ = a
        group
      · rintro ⟨k, hk, rfl⟩
        have h1 : g⁻¹ * (MulAut.conj g).toMonoidHom k * g = k := by
          change g⁻¹ * (g * k * g⁻¹) * g = k
          group
        rwa [h1]
    · obtain ⟨b, rfl⟩ := (isOrbitPoint_quotient K).exists_smul_eq t
      exact ⟨b * g⁻¹, by rw [← mul_smul, inv_mul_cancel_right]⟩
  rw [pointClass_eq_map hp s' hs', pointClass,
    StableClasses.orbitUnit_eq (isOrbitPoint_quotient K) hp]
  refine congrArg (fun F ↦ StableClasses.map (.id G _) F _)
    ((isOrbitPoint_quotient K).ext_map ?_)
  refine ((isOrbitPoint_quotient K).lift_self _ _ _).trans ?_
  have h1 := hp.lift_smul (AddBasepoint.smul_base (G := G) (Z := S)) (Sum.inl s')
    (fun k hk ↦ congrArg Sum.inl (hs' k hk)) g⁻¹
  rw [inv_smul_smul] at h1
  refine Eq.trans ?_ h1.symm
  exact congrArg Sum.inl ((congrArg (g⁻¹ • ·) hg).trans (inv_smul_smul g s)).symm

end PointClass

/-! ### The decomposition into orbits -/

/-- The points `s j`, `j ∈ J`, are representatives of the orbits of the `G`-set `S`, and `H j` is
the isotropy group of `s j`. -/
structure IsOrbitRepresentatives {G : Type*} [Group G] {S : Type*} [MulAction G S] {J : Type*}
    (H : J → Subgroup G) (s : J → S) : Prop where
  /-- The isotropy group of `s j` is `H j`. -/
  smul_eq_iff : ∀ j (g : G), g • s j = s j ↔ g ∈ H j
  /-- Each point lies in the orbit of a point `s j`. -/
  exists_smul_eq : ∀ t : S, ∃ j, ∃ g : G, g • s j = t
  /-- The points `s j` lie in different orbits. -/
  eq_of_smul_eq : ∀ j j' (g : G), g • s j = s j' → j = j'

namespace IsOrbitRepresentatives

variable {G : Type*} [Group G] {S : Type*} [MulAction G S] {J : Type*} {H : J → Subgroup G}
  {s : J → S} (hs : IsOrbitRepresentatives H s)

/-- Each `G`-set has a system of representatives of its orbits. -/
theorem exists_representatives (G S : Type*) [Group G] [MulAction G S] :
    IsOrbitRepresentatives (fun o : MulAction.orbitRel.Quotient G S ↦
      MulAction.stabilizer G o.out) fun o ↦ o.out where
  smul_eq_iff _ _ := MulAction.mem_stabilizer_iff.symm
  exists_smul_eq t := by
    refine ⟨Quotient.mk _ t, ?_⟩
    have h1 : (MulAction.orbitRel G S) t (Quotient.mk (MulAction.orbitRel G S) t).out :=
      Setoid.symm' _ (Quotient.mk_out t)
    exact h1
  eq_of_smul_eq o o' g h := by
    rw [← Quotient.out_eq o, ← Quotient.out_eq o']
    exact Quotient.sound (s := MulAction.orbitRel G S) (Setoid.symm' _ ⟨g, h⟩)

include hs in
/-- The elements of `H j` fix `s j`. -/
theorem smul_eq (j : J) (h : G) (hh : h ∈ H j) : h • s j = s j := (hs.smul_eq_iff j h).2 hh

/-- The index of the orbit of a point. -/
def index (t : S) : J := (hs.exists_smul_eq t).choose

/-- The orbit of `g s_j` has the index `j`. -/
theorem index_smul (j : J) (g : G) : hs.index (g • s j) = j := by
  obtain ⟨g', h⟩ := (hs.exists_smul_eq (g • s j)).choose_spec
  refine hs.eq_of_smul_eq _ _ (g⁻¹ * g') ?_
  rw [mul_smul]
  exact (congrArg (g⁻¹ • ·) h).trans (inv_smul_smul g _)

/-- The points with the index `j` are the points `g s_j`. -/
theorem index_eq_iff (t : S) (j : J) : hs.index t = j ↔ ∃ g : G, g • s j = t := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact (hs.exists_smul_eq t).choose_spec
  · rintro ⟨g, rfl⟩
    exact hs.index_smul j g

/-- The index is invariant. -/
theorem index_smul_eq (g : G) (t : S) : hs.index (g • t) = hs.index t := by
  obtain ⟨j, g', rfl⟩ := hs.exists_smul_eq t
  rw [← mul_smul, index_smul, index_smul]

/-- The coset of `g` is `g • 1`. -/
theorem _root_.TopComb.smul_one_quotient (K : Subgroup G) (g : G) :
    g • ((1 : G) : G ⧸ K) = (g : G ⧸ K) := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

variable [Finite G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace S]
  [DiscreteTopology S]

/-- The inclusion `(G/H_j)⁺ → S⁺`, `g ↦ g s_j`, of an orbit. -/
def orbitInclusion (j : J) :
    PointedEquivariantMap G (AddBasepoint (G ⧸ H j)) (AddBasepoint S) (Sum.inr ()) (Sum.inr ()) :=
  (isOrbitPoint_quotient (H j)).lift AddBasepoint.smul_base (Sum.inl (s j))
    fun h hh ↦ congrArg Sum.inl (hs.smul_eq j h hh)

omit [DiscreteTopology S] in
/-- The inclusion of an orbit sends `g` to `g s_j`. -/
theorem orbitInclusion_coe (j : J) (g : G) :
    (hs.orbitInclusion j).1 (Sum.inl (g : G ⧸ H j)) = Sum.inl (g • s j) := by
  rw [← smul_one_quotient]
  exact (isOrbitPoint_quotient (H j)).lift_smul _ _ _ g

open Classical in
/-- The projection `S⁺ → (G/H_j)⁺` onto an orbit: `g s_j ↦ g`, and the other orbits are sent to the
base point. -/
def orbitCollapse (j : J) :
    PointedEquivariantMap G (AddBasepoint S) (AddBasepoint (G ⧸ H j)) (Sum.inr ()) (Sum.inr ()) :=
  ⟨⟨⟨Sum.elim (fun t ↦ if h : ∃ g : G, g • s j = t then Sum.inl (h.choose : G ⧸ H j)
      else Sum.inr ()) fun _ ↦ Sum.inr (), continuous_of_discreteTopology⟩, fun g t ↦ by
    rcases t with t | t
    · by_cases h : ∃ g : G, g • s j = t
      · have h' : ∃ g' : G, g' • s j = g • t := by
          obtain ⟨g', rfl⟩ := h
          exact ⟨g * g', mul_smul g g' _⟩
        refine (dite_eq_left h').trans (Eq.trans ?_ (congrArg (g • ·) (dite_eq_left h).symm))
        refine congrArg Sum.inl (Eq.trans ?_ (MulAction.Quotient.smul_coe _ g h.choose).symm)
        refine QuotientGroup.eq.2 ((hs.smul_eq_iff j _).1 ?_)
        rw [mul_smul, smul_eq_mul, mul_smul, h.choose_spec, inv_smul_eq_iff]
        exact h'.choose_spec.symm
      · have h' : ¬ ∃ g' : G, g' • s j = g • t := by
          rintro ⟨g', hg'⟩
          exact h ⟨g⁻¹ * g', by rw [mul_smul, hg', inv_smul_smul]⟩
        refine (dite_eq_right h').trans (Eq.trans ?_ (congrArg (g • ·) (dite_eq_right h).symm))
        rfl
    · rfl⟩, rfl⟩

omit [Finite G] [DiscreteTopology G] in
/-- The projection onto an orbit sends `g s_j` to `g`. -/
theorem orbitCollapse_smul (j : J) (g : G) :
    (hs.orbitCollapse j).1 (Sum.inl (g • s j)) = Sum.inl (g : G ⧸ H j) := by
  have h : ∃ g' : G, g' • s j = g • s j := ⟨g, rfl⟩
  refine (dite_eq_left h).trans (congrArg Sum.inl ?_)
  refine QuotientGroup.eq.2 ((hs.smul_eq_iff j _).1 ?_)
  rw [mul_smul, inv_smul_eq_iff]
  exact h.choose_spec.symm

omit [Finite G] [DiscreteTopology G] in
/-- The projection onto an orbit sends the points of the other orbits to the base point. -/
theorem orbitCollapse_of_ne {j : J} {t : S} (h : hs.index t ≠ j) :
    (hs.orbitCollapse j).1 (Sum.inl t) = Sum.inr () :=
  dite_eq_right fun h1 ↦ h ((hs.index_eq_iff t j).2 h1)

/-- The composite `S⁺ → (G/H_j)⁺ → S⁺` is the identity on the orbit of `s_j`, and it sends the other
orbits to the base point. -/
theorem orbitInclusion_comp_orbitCollapse (j : J) :
    (hs.orbitInclusion j).comp (hs.orbitCollapse j) =
      AddBasepoint.cut {t | hs.index t = j} (isClopen_discrete _)
        (fun g t ↦ by rw [mem_ofPred_eq, mem_ofPred_eq, hs.index_smul_eq]) := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with t | t
  · by_cases h : hs.index t = j
    · refine Eq.trans ?_ (AddBasepoint.cut_of_mem _ _ (show t ∈ {t | hs.index t = j} from h)).symm
      obtain ⟨g, rfl⟩ := (hs.index_eq_iff t j).1 h
      exact (congrArg (hs.orbitInclusion j).1 (hs.orbitCollapse_smul j g)).trans
        (hs.orbitInclusion_coe j g)
    · refine Eq.trans ?_ (AddBasepoint.cut_of_notMem _ _
        (show t ∉ {t | hs.index t = j} from h)).symm
      exact congrArg (hs.orbitInclusion j).1 (hs.orbitCollapse_of_ne h)
  · rfl

/-- The projection `r_1` of `G/H_j` composed with `S⁺ → (G/H_j)⁺` is the projection `r_{s_j}`. -/
theorem projection_comp_orbitCollapse (j : J) :
    (orbitPointProjection.{u} (isOrbitPoint_quotient (H j)).smul_eq).comp
      ((hs.orbitCollapse j).res (H j)) = orbitPointProjection (hs.smul_eq j) := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  change (orbitPointProjection.{u} (isOrbitPoint_quotient (H j)).smul_eq).1
    ((hs.orbitCollapse j).1 t) = _
  rcases t with t | t
  · by_cases h : hs.index t = j
    · obtain ⟨g, rfl⟩ := (hs.index_eq_iff t j).1 h
      refine (congrArg (orbitPointProjection.{u} (isOrbitPoint_quotient (H j)).smul_eq).1
        ((hs.orbitCollapse_smul j g).trans
          (congrArg Sum.inl (smul_one_quotient _ g).symm))).trans ?_
      by_cases hg : g ∈ H j
      · rw [hs.smul_eq j g hg]
        refine Eq.trans ?_ (orbitPointProjection_self _).symm
        refine (congrArg (orbitPointProjection.{u} (isOrbitPoint_quotient (H j)).smul_eq).1
          (congrArg Sum.inl ((isOrbitPoint_quotient (H j)).smul_eq g hg))).trans ?_
        exact orbitPointProjection_self _
      · refine (orbitPointProjection_of_ne _ fun h1 ↦
          hg (((isOrbitPoint_quotient (H j)).smul_eq_iff g).1 h1)).trans ?_
        exact (orbitPointProjection_of_ne _ fun h1 ↦ hg ((hs.smul_eq_iff j g).1 h1)).symm
    · rw [hs.orbitCollapse_of_ne h, orbitPointProjection_of_ne _ fun h1 ↦ h ?_]
      · rfl
      · rw [h1]
        exact (congrArg hs.index (one_smul G (s j))).symm.trans (hs.index_smul j 1)
  · rfl

/-- The projection `r_{s_j}` composed with the inclusion of the orbit of `s_j`. -/
theorem projection_comp_orbitInclusion (j : J) :
    (orbitPointProjection.{u} (hs.smul_eq j)).comp ((hs.orbitInclusion j).res (H j)) =
      orbitPointProjection (isOrbitPoint_quotient (H j)).smul_eq := by
  rw [← hs.projection_comp_orbitCollapse j]
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with t | t
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    refine congrArg (orbitPointProjection.{u} (isOrbitPoint_quotient (H j)).smul_eq).1 ?_
    exact (congrArg (hs.orbitCollapse j).1 (hs.orbitInclusion_coe j g)).trans
      (hs.orbitCollapse_smul j g)
  · rfl

/-- The projection `r_{s_k}` is constant on the orbit of `s_j`, `j ≠ k`. -/
theorem projection_comp_orbitInclusion_of_ne {j k : J} (h : j ≠ k) :
    (orbitPointProjection.{u} (hs.smul_eq k)).comp ((hs.orbitInclusion j).res (H k)) =
      .const _ (resFix (H k) (ZeroSphere.fix.{u} G)) := by
  refine Subtype.ext (EquivariantMap.ext fun t ↦ ?_)
  rcases t with t | t
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective t
    refine (congrArg (orbitPointProjection.{u} (hs.smul_eq k)).1
      (hs.orbitInclusion_coe j g)).trans ?_
    exact orbitPointProjection_of_ne _ fun h1 ↦ h (hs.eq_of_smul_eq j k g h1)
  · rfl

end IsOrbitRepresentatives

namespace StableClasses

variable {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] {J : Type*}
  {H : J → Subgroup G} {s : J → S} {T : Type*} [TopologicalSpace T] [MulAction G T]
  [ContinuousConstSMul G T] {t₀ : T} {ht₀ : ∀ g : G, g • t₀ = t₀}

variable (ht₀) in
/-- The homomorphism `ω₀ᴴ(T; S⁰) → ω₀ᴳ(T; S⁺)`, `H = H_j`: the extension homomorphism (6.13) for the
orbit `G/H_j` followed by the map of the inclusion `G/H_j → S`, `g ↦ g s_j`. -/
def orbitInsertion (hs : IsOrbitRepresentatives H s) (j : J) :
    StableClasses (resFix (H j) ht₀) (resFix (H j) (ZeroSphere.fix.{u} G)) →+
      StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S)) :=
  (mapHom (.id G t₀) (hs.orbitInclusion j)).comp
    (orbitExtension ht₀ (isOrbitPoint_quotient (H j)))

/-- The projection to the summand `j` is inverse to the insertion of this summand. -/
theorem orbitProjectionHom_orbitInsertion (hs : IsOrbitRepresentatives H s) (j : J)
    (a : StableClasses (resFix (H j) ht₀) (resFix (H j) (ZeroSphere.fix.{u} G))) :
    orbitProjectionHom.{u} ht₀ (hs.smul_eq j) (orbitInsertion ht₀ hs j a) = a := by
  refine Eq.trans ?_ (orbitProjectionHom_orbitExtension (ht₀ := ht₀)
    (isOrbitPoint_quotient (H j)) a)
  rw [orbitProjectionHom_apply, orbitProjectionHom_apply, ← hs.projection_comp_orbitInclusion]
  have h1 := res_map (H j) (hx₀' := ht₀) (hy₀' := AddBasepoint.smul_base (G := G) (Z := S))
    (.id G t₀) (hs.orbitInclusion j)
    (orbitExtension.{u} ht₀ (isOrbitPoint_quotient (H j)) a)
  refine (congrArg (StableClasses.map _ _) h1).trans ?_
  rw [map_map]
  rfl

/-- The projection to the summand `k` vanishes on the summand `j ≠ k`. -/
theorem orbitProjectionHom_orbitInsertion_of_ne (hs : IsOrbitRepresentatives H s) {j k : J}
    (h : j ≠ k) (a : StableClasses (resFix (H j) ht₀) (resFix (H j) (ZeroSphere.fix.{u} G))) :
    orbitProjectionHom.{u} ht₀ (hs.smul_eq k) (orbitInsertion ht₀ hs j a) = 0 := by
  rw [orbitProjectionHom_apply]
  have h1 := res_map (H k) (hx₀' := ht₀) (hy₀' := AddBasepoint.smul_base (G := G) (Z := S))
    (.id G t₀) (hs.orbitInclusion j)
    (orbitExtension.{u} ht₀ (isOrbitPoint_quotient (H j)) a)
  refine (congrArg (StableClasses.map _ _) h1).trans ?_
  rw [map_map, hs.projection_comp_orbitInclusion_of_ne h]
  exact map_const_right _ _

/-- An element of `ω₀ᴳ(T; S⁺)` whose projections vanish is zero. -/
theorem eq_zero_of_orbitProjectionHom [Finite J] (hs : IsOrbitRepresentatives H s)
    {z : StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))}
    (hz : ∀ j, orbitProjectionHom.{u} ht₀ (hs.smul_eq j) z = 0) : z = 0 := by
  have := Fintype.ofFinite J
  rw [← sum_cutHom_fibre (q := hs.index) (fun j ↦ isClopen_discrete _) hs.index_smul_eq z]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h1 : (StableClasses.map (.id G t₀) (hs.orbitCollapse j) z :
      StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := G ⧸ H j))) = 0 := by
    refine (orbitProjectionEquiv.{u} ht₀ (isOrbitPoint_quotient (H j))).injective ?_
    rw [map_zero, orbitProjectionEquiv_apply, orbitProjectionHom_apply, res_map, map_map,
      hs.projection_comp_orbitCollapse]
    exact hz j
  have h2 : (StableClasses.map (.id G t₀) (hs.orbitInclusion j)
      (StableClasses.map (.id G t₀) (hs.orbitCollapse j) z :
        StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := G ⧸ H j))) :
        StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))) = 0 := by
    rw [h1]
    exact map_zero (mapHom (.id G t₀) (hs.orbitInclusion j))
  rw [map_map, hs.orbitInclusion_comp_orbitCollapse j] at h2
  exact h2

variable (ht₀) in
/-- **The decomposition into orbits**: if `s_j`, `j ∈ J`, are representatives of the finitely many
orbits of the discrete `G`-set `S` with isotropy groups `H_j`, then `ω₀ᴳ(T; S⁺)` is the product of
the groups `ω₀^{H_j}(T; S⁰)`. The components of the isomorphism are the maps
`z ↦ (r_{s_j})_* res z`. -/
def orbitProjectionsEquiv [Finite J] (hs : IsOrbitRepresentatives H s) :
    StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S)) ≃+
      ∀ j, StableClasses (resFix (H j) ht₀) (resFix (H j) (ZeroSphere.fix.{u} G)) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun j ↦ orbitProjectionHom.{u} ht₀ (hs.smul_eq j)) (by
    classical
    have := Fintype.ofFinite J
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦
      eq_zero_of_orbitProjectionHom hs fun j ↦ congrFun hz j, fun a ↦
        ⟨∑ j, orbitInsertion ht₀ hs j (a j), funext fun k ↦ ?_⟩⟩
    change orbitProjectionHom.{u} ht₀ (hs.smul_eq k) _ = a k
    rw [map_sum]
    refine (Finset.sum_eq_single k (fun j _ hj ↦
      orbitProjectionHom_orbitInsertion_of_ne hs hj (a j)) fun h ↦
        (h (Finset.mem_univ k)).elim).trans ?_
    exact orbitProjectionHom_orbitInsertion hs k (a k))

/-- The components of the decomposition into orbits. -/
theorem orbitProjectionsEquiv_apply [Finite J] (hs : IsOrbitRepresentatives H s)
    (z : StableClasses ht₀ (AddBasepoint.smul_base (G := G) (Z := S))) (j : J) :
    orbitProjectionsEquiv.{u} ht₀ hs z j = orbitProjectionHom ht₀ (hs.smul_eq j) z := rfl

/-- The insertion of a summand in terms of the decomposition into orbits. -/
theorem orbitProjectionsEquiv_orbitInsertion [Finite J] [DecidableEq J]
    (hs : IsOrbitRepresentatives H s) (j : J)
    (a : StableClasses (resFix (H j) ht₀) (resFix (H j) (ZeroSphere.fix.{u} G))) :
    orbitProjectionsEquiv.{u} ht₀ hs (orbitInsertion ht₀ hs j a) = Pi.single j a := by
  funext k
  rw [orbitProjectionsEquiv_apply]
  by_cases h : j = k
  · subst h
    rw [orbitProjectionHom_orbitInsertion, Pi.single_eq_same]
  · rw [orbitProjectionHom_orbitInsertion_of_ne hs h, Pi.single_eq_of_ne' h]

end StableClasses

end TopComb
