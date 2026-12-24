module

public import TopComb.EquivariantHomotopy.StableStemSplitting.GSetClasses

/-!
# Bases of the groups `ω₀ᴳ(S⁰; S⁺)` and `ω₀ᴳ((G/H)⁺; S⁺)`

Let `G` be a finite group and `S` a `G`-set with finitely many orbits.

* `TopComb.IsObjectRepresentatives.pointBasis`: the elements `x(f)`, where `f : G/K → S` runs
  through representatives of the isomorphism classes of objects of `π₀(G, S)`, form a `ℤ`-basis of
  `ω₀ᴳ(S⁰; S⁺)`.
* `TopComb.StableClasses.orbitSourceEquiv`: `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(S⁰; Y)`.
* `TopComb.IsObjectRepresentatives.orbitMapBasis`: the resulting basis of `ω₀ᴳ((G/H)⁺; S⁺)`.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II.(8.13), Exercises 7 and 8, p. 160.
-/

@[expose] public section

noncomputable section

open Set Topology Module OnePoint TauCeti

namespace TopComb

universe u v

attribute [local instance] continuousConstSMul_of_discreteSpace

/-! ### The classes `x(f)` and the decomposition into orbits -/

section Insertion

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] {J : Type*}
  {H : J → Subgroup G} {s : J → S}

omit [Finite G] [TopologicalSpace G] [DiscreteTopology G] in
/-- The point `[1, K]` of `G₊ ∧_H (H/K)⁺` is fixed by `K`, for `K ≤ H`. -/
theorem smul_mk_one_quotient {N K : Subgroup G} (hK : K ≤ N) (k : G) (hk : k ∈ K) :
    k • (PointedInduced.mk 1 (Sum.inl ((1 : N) : N ⧸ K.subgroupOf N)) :
      PointedInduced (H := N) (Sum.inr () : AddBasepoint (N ⧸ K.subgroupOf N))) =
        PointedInduced.mk 1 (Sum.inl ((1 : N) : N ⧸ K.subgroupOf N)) := by
  refine (PointedInduced.mk_one_smul (x₀ := (Sum.inr () : AddBasepoint (N ⧸ K.subgroupOf N)))
    (⟨k, hK hk⟩ : N) _).symm.trans ?_
  exact congrArg (PointedInduced.mk 1) (congrArg Sum.inl
    ((isOrbitPoint_quotient (K.subgroupOf N)).smul_eq _ hk))

/-- The pointed `G`-map `(G/K)⁺ → G₊ ∧_H (H/K)⁺`, `g ↦ [g, 1]`, for `K ≤ H`. -/
def quotientToInduced {N K : Subgroup G} (hK : K ≤ N) :
    PointedEquivariantMap G (AddBasepoint (G ⧸ K)) (PointedInduced (H := N)
      (Sum.inr () : AddBasepoint (N ⧸ K.subgroupOf N))) (Sum.inr ()) PointedInduced.base :=
  (isOrbitPoint_quotient K).lift PointedInduced.smul_base
    (PointedInduced.mk 1 (Sum.inl ((1 : N) : N ⧸ K.subgroupOf N))) (smul_mk_one_quotient hK)

/-- The map `(G/K)⁺ → G₊ ∧_H (H/K)⁺` sends `1` to `[1, 1]`. -/
theorem quotientToInduced_one {N K : Subgroup G} (hK : K ≤ N) :
    (quotientToInduced hK).1 (Sum.inl ((1 : G) : G ⧸ K)) =
      PointedInduced.mk 1 (Sum.inl ((1 : N) : N ⧸ K.subgroupOf N)) :=
  (isOrbitPoint_quotient K).lift_self _ _ _

/-- The projection `(G/K)⁺ → S⁰` which sends `G/K` to `1`. -/
def quotientProjection (G : Type*) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    (K : Subgroup G) :
    PointedEquivariantMap G (AddBasepoint (G ⧸ K)) ZeroSphere.{u} (Sum.inr ()) (Sum.inr ()) :=
  (isOrbitPoint_quotient K).lift (ZeroSphere.fix.{u} G) (Sum.inl PUnit.unit) fun _ _ ↦ rfl

omit [DiscreteTopology S] in
/-- The composite `(G/K)⁺ → G₊ ∧_H (H/K)⁺ → G₊ ∧_H S⁰ ≅ (G/H)⁺ → S⁺`, `H = H_j`, sends `1` to
`s_j`. -/
theorem IsOrbitRepresentatives.orbitInclusion_ofInduced_quotient
    (hs : IsOrbitRepresentatives H s) (j : J) {K : Subgroup G} (hK : K ≤ H j) :
    (hs.orbitInclusion j).1 ((isOrbitPoint_quotient (H j)).ofInduced.1
      ((inducedMap (G := G) (quotientProjection.{u} (H j) (K.subgroupOf (H j)))).1
        ((quotientToInduced hK).1 (Sum.inl ((1 : G) : G ⧸ K))))) = Sum.inl (s j) := by
  have h1 := congrArg (inducedMap (G := G) (quotientProjection.{u} (H j) (K.subgroupOf (H j)))).1
    (quotientToInduced_one hK)
  have h2 := inducedMap_mk (G := G) (quotientProjection.{u} (H j) (K.subgroupOf (H j))) 1
    (Sum.inl ((1 : H j) : H j ⧸ K.subgroupOf (H j)))
  have h3 : (quotientProjection.{u} (H j) (K.subgroupOf (H j))).1
      (Sum.inl ((1 : H j) : H j ⧸ K.subgroupOf (H j))) = Sum.inl PUnit.unit :=
    (isOrbitPoint_quotient (K.subgroupOf (H j))).lift_self _ _ _
  rw [h3] at h2
  refine (congrArg (fun y ↦ (hs.orbitInclusion j).1 ((isOrbitPoint_quotient (H j)).ofInduced.1 y))
    (h1.trans h2)).trans ?_
  refine (congrArg (hs.orbitInclusion j).1
    (((isOrbitPoint_quotient (H j)).ofInduced_mk.{u} 1).trans
      (congrArg Sum.inl (one_smul G _)))).trans ?_
  exact (hs.orbitInclusion_coe j 1).trans (congrArg Sum.inl (one_smul G _))

omit [DiscreteTopology S] in
/-- **The insertion of the class of an orbit** `H_j/K` is the class `x(f)` of `f : G/K → S`,
`g ↦ g s_j`, for `K ≤ H_j`. -/
theorem StableClasses.orbitInsertion_map_orbitUnit (hs : IsOrbitRepresentatives H s) (j : J)
    {K : Subgroup G} (hK : K ≤ H j) :
    orbitInsertion.{u} (ZeroSphere.fix.{u} G) hs j (StableClasses.map (.id (H j) _)
      (quotientProjection (H j) (K.subgroupOf (H j)))
        (orbitUnit (isOrbitPoint_quotient (K.subgroupOf (H j))))) =
      pointClass K (s j) fun k hk ↦ hs.smul_eq j k (hK hk) := by
  have h1 := wirthmuller_orbitUnit.{u} hK (isOrbitPoint_quotient K)
    (isOrbitPoint_quotient (K.subgroupOf (H j))) (quotientToInduced hK) (quotientToInduced_one hK)
  have h2 := wirthmuller_map (hx₀ := ZeroSphere.fix.{u} G) (hx₀' := ZeroSphere.fix.{u} G)
    (hy₀' := ZeroSphere.fix.{u} (H j)) (.id G _) (quotientProjection.{u} (H j) (K.subgroupOf (H j)))
      (orbitUnit.{u} (isOrbitPoint_quotient (K.subgroupOf (H j))))
  rw [h1, map_map] at h2
  change StableClasses.map (.id G _) (hs.orbitInclusion j)
    (orbitExtension (ZeroSphere.fix.{u} G) (isOrbitPoint_quotient (H j)) _) = _
  rw [orbitExtension_apply, map_map]
  refine (congrArg (StableClasses.map _ _) h2).trans ?_
  rw [map_map, pointClass]
  refine congrArg (fun F ↦ StableClasses.map (.id G _) F _)
    ((isOrbitPoint_quotient K).ext_map ?_)
  refine Eq.trans ?_ ((isOrbitPoint_quotient K).lift_self _ _ _).symm
  exact IsOrbitRepresentatives.orbitInclusion_ofInduced_quotient.{u} hs j hK

end Insertion

/-! ### The basis for representatives of the orbits -/

section OrbitBasis

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] {J : Type*} [Finite J]
  {H : J → Subgroup G} {s : J → S}

/-- The isomorphism `ω₀ᴳ(S⁰; S⁺) ≅ ∏ ω₀^{H_j}` with values in the rings `ω₀^{H_j}`, for
representatives `s_j` of the orbits of `S` with isotropy groups `H_j`. -/
def IsOrbitRepresentatives.stemProductEquiv (hs : IsOrbitRepresentatives H s) :
    StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := S)) ≃+
      ∀ j, StableStem (H j) :=
  (StableClasses.orbitProjectionsEquiv (ZeroSphere.fix.{0} G) hs).trans
    (AddEquiv.piCongrRight fun j ↦ zeroStemEquiv.{0} (H j))

/-- The isomorphism `ω₀ᴳ(S⁰; S⁺) ≅ ∏ ω₀^{H_j}` sends `x(f)`, for `f : G/K → S`, `g ↦ g s_j` and
`K ≤ H_j`, to the index `I(H_j/K)` in the factor `j`. -/
theorem IsOrbitRepresentatives.stemProductEquiv_pointClass [DecidableEq J]
    (hs : IsOrbitRepresentatives H s) (j : J) {K : Subgroup G} (hK : K ≤ H j) :
    hs.stemProductEquiv (pointClass.{0} K (s j) fun k hk ↦ hs.smul_eq j k (hK hk)) =
      Pi.single j (stemIndex (H j) (H j ⧸ K.subgroupOf (H j))) := by
  rw [← StableClasses.orbitInsertion_map_orbitUnit hs j hK]
  funext k
  refine (congrArg (zeroStemEquiv.{0} (H k)) (congrFun
    (StableClasses.orbitProjectionsEquiv_orbitInsertion hs j _) k)).trans ?_
  by_cases h : j = k
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact zeroStemEquiv_map_orbitUnit (K.subgroupOf (H j))
  · rw [Pi.single_eq_of_ne' h, Pi.single_eq_of_ne' h]
    exact map_zero (zeroStemEquiv.{0} (H k))

/-- The basis of `ω₀ᴳ(S⁰; S⁺)` for representatives `s_j` of the orbits of `S` with isotropy groups
`H_j`. It is indexed by the pairs of an index `j` and a conjugacy class of subgroups of `H_j`. -/
def IsOrbitRepresentatives.classBasis (hs : IsOrbitRepresentatives H s) :
    Basis (Σ j, OrbitType (H j)) ℤ
      (StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := S))) :=
  have := Fintype.ofFinite J
  (Pi.basis fun j ↦ stemBasis (H j)).map hs.stemProductEquiv.symm.toIntLinearEquiv

/-- The member `(j, (K))` of the basis is `x(f)` for `f : G/K → S`, `g ↦ g s_j`. -/
theorem IsOrbitRepresentatives.classBasis_mk (hs : IsOrbitRepresentatives H s) (j : J)
    {K : Subgroup G} (hK : K ≤ H j) :
    hs.classBasis ⟨j, OrbitType.mk (K.subgroupOf (H j))⟩ =
      pointClass.{0} K (s j) fun k hk ↦ hs.smul_eq j k (hK hk) := by
  classical
  let : Fintype J := Fintype.ofFinite J
  rw [classBasis, Basis.map_apply, Pi.basis_apply, stemBasis_mk]
  refine hs.stemProductEquiv.symm_apply_eq.2
    (Eq.trans ?_ (hs.stemProductEquiv_pointClass j hK).symm)
  rfl

end OrbitBasis

/-! ### The basis for representatives of the objects of `π₀(G, S)` -/

/-- The pairs `(K a, x a)`, `a ∈ A`, of a subgroup `K a` of `G` and a point `x a` of `S` which is
fixed by `K a`, are representatives of the isomorphism classes of objects `G/K → S`, `g ↦ gx`, of
the category `π₀(G, S)` of a discrete `G`-set `S`: two pairs `(K, x)` and `(K', x')` are isomorphic
if `K' = gKg⁻¹` and `x' = gx` for an element `g` of `G`. -/
structure IsObjectRepresentatives {G : Type*} [Group G] {S : Type*} [MulAction G S] {A : Type*}
    (K : A → Subgroup G) (x : A → S) : Prop where
  /-- The point `x a` is fixed by `K a`. -/
  smul_eq : ∀ a, ∀ k ∈ K a, k • x a = x a
  /-- Each object is isomorphic to one of the representatives. -/
  exists_eq : ∀ (L : Subgroup G) (s : S), (∀ k ∈ L, k • s = s) →
    ∃ a, ∃ g : G, K a = L.map (MulAut.conj g).toMonoidHom ∧ x a = g • s
  /-- Different representatives are not isomorphic. -/
  eq_of_conj : ∀ (a b : A) (g : G), K b = (K a).map (MulAut.conj g).toMonoidHom →
    x b = g • x a → a = b

/-- Each `G`-set has a system of representatives of the objects of `π₀(G, S)`. -/
theorem exists_isObjectRepresentatives (G : Type u) (S : Type v) [Group G] [MulAction G S] :
    ∃ (A : Type (max u v)) (K : A → Subgroup G) (x : A → S), IsObjectRepresentatives K x := by
  let r : Setoid {p : Subgroup G × S // ∀ k ∈ p.1, k • p.2 = p.2} :=
    { r := fun p q ↦ ∃ g : G, q.1.1 = p.1.1.map (MulAut.conj g).toMonoidHom ∧ q.1.2 = g • p.1.2
      iseqv := by
        have hsymm (K L : Subgroup G) (g : G) (h : L = K.map (MulAut.conj g).toMonoidHom) :
            K = L.map (MulAut.conj g⁻¹).toMonoidHom := by
          rw [h, map_conj_map_conj, inv_mul_cancel, map_one]
          exact (Subgroup.map_id K).symm
        refine ⟨fun p ↦ ⟨1, ?_, (one_smul G _).symm⟩, ?_, ?_⟩
        · rw [map_one]
          exact (Subgroup.map_id _).symm
        · rintro p q ⟨g, h1, h2⟩
          exact ⟨g⁻¹, hsymm _ _ g h1, by rw [h2, inv_smul_smul]⟩
        · rintro p q t ⟨g, h1, h2⟩ ⟨g', h1', h2'⟩
          exact ⟨g' * g, by rw [h1', h1, map_conj_map_conj], by rw [h2', h2, mul_smul]⟩ }
  refine ⟨Quotient r, fun a ↦ a.out.1.1, fun a ↦ a.out.1.2, fun a ↦ a.out.2, fun L s h ↦ ?_,
    fun a b g h1 h2 ↦ ?_⟩
  · exact ⟨Quotient.mk r ⟨(L, s), h⟩, r.symm (Quotient.mk_out (s := r) ⟨(L, s), h⟩)⟩
  · rw [← Quotient.out_eq a, ← Quotient.out_eq b]
    exact Quotient.sound (s := r) ⟨g, h1, h2⟩

namespace IsObjectRepresentatives

section Index

variable {G : Type*} [Group G] {S : Type*} [MulAction G S] {A : Type*} {K : A → Subgroup G}
  {x : A → S} (hx : IsObjectRepresentatives K x) {J : Type*} {H : J → Subgroup G} {s : J → S}
  (hs : IsOrbitRepresentatives H s)

/-- The representative which belongs to an orbit of `S` and a conjugacy class of subgroups of the
isotropy group. -/
def ofOrbit (i : Σ j, OrbitType (H j)) : A :=
  (hx.exists_eq ((i.2.out).map (H i.1).subtype) (s i.1) fun k hk ↦
    hs.smul_eq i.1 k (Subgroup.map_subtype_le _ hk)).choose

/-- The defining property of `ofOrbit`. -/
theorem ofOrbit_spec (i : Σ j, OrbitType (H j)) : ∃ g : G, K (hx.ofOrbit hs i) =
    ((i.2.out).map (H i.1).subtype).map (MulAut.conj g).toMonoidHom ∧
      x (hx.ofOrbit hs i) = g • s i.1 :=
  (hx.exists_eq ((i.2.out).map (H i.1).subtype) (s i.1) fun k hk ↦
    hs.smul_eq i.1 k (Subgroup.map_subtype_le _ hk)).choose_spec

/-- Each representative belongs to an orbit and a conjugacy class of subgroups of the isotropy
group. -/
theorem surjective_ofOrbit : Function.Surjective (hx.ofOrbit hs) := by
  intro a
  obtain ⟨j, g, hg⟩ := hs.exists_smul_eq (x a)
  let L : Subgroup G := (K a).map (MulAut.conj g⁻¹).toMonoidHom
  have hL : L ≤ H j := by
    rintro _ ⟨k, hk, rfl⟩
    refine (hs.smul_eq_iff j _).1 ?_
    change (g⁻¹ * k * g⁻¹⁻¹) • s j = s j
    rw [inv_inv, mul_smul, mul_smul, hg, hx.smul_eq a k hk, ← hg, inv_smul_smul]
  refine ⟨⟨j, OrbitType.mk (L.subgroupOf (H j))⟩, ?_⟩
  obtain ⟨g', h1, h2⟩ := hx.ofOrbit_spec hs ⟨j, OrbitType.mk (L.subgroupOf (H j))⟩
  obtain ⟨h, hh⟩ := OrbitType.mk_eq_mk_iff.1
    (OrbitType.mk_out (OrbitType.mk (L.subgroupOf (H j)))).symm
  have h3 : ((OrbitType.mk (L.subgroupOf (H j))).out).map (H j).subtype =
      L.map (MulAut.conj (h : G)).toMonoidHom := by
    have h4 := congrArg (Subgroup.map (MulAut.conj (h : G)).toMonoidHom)
      (Subgroup.map_subgroupOf_eq_of_le hL)
    rw [Subgroup.map_map] at h4
    rw [← hh]
    change Subgroup.map (H j).subtype (Subgroup.map (MulAut.conj h).toMonoidHom _) =
      Subgroup.map (MulAut.conj (h : G)).toMonoidHom L
    rw [← h4, Subgroup.map_map]
    rfl
  refine (hx.eq_of_conj _ _ (g' * h * g⁻¹) ?_ ?_).symm
  · refine h1.trans ?_
    rw [h3, map_conj_map_conj, map_conj_map_conj]
  · refine h2.trans ?_
    rw [← hg, mul_smul, inv_smul_smul, mul_smul]
    exact congrArg (g' • ·) (hs.smul_eq j h h.2).symm

end Index

section Basis

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] {A : Type*}
  {K : A → Subgroup G} {x : A → S} (hx : IsObjectRepresentatives K x)

/-- The member of the basis `classBasis` which belongs to a representative. -/
theorem classBasis_eq {J : Type*} [Finite J] {H : J → Subgroup G} {s : J → S}
    (hs : IsOrbitRepresentatives H s) (i : Σ j, OrbitType (H j)) :
    hs.classBasis i = pointClass.{0} (K (hx.ofOrbit hs i)) (x (hx.ofOrbit hs i))
      (hx.smul_eq _) := by
  obtain ⟨g, h1, h2⟩ := hx.ofOrbit_spec hs i
  have hK : (i.2.out).map (H i.1).subtype ≤ H i.1 := Subgroup.map_subtype_le _
  rw [← pointClass_conj (fun k hk ↦ hs.smul_eq i.1 k (hK hk)) (hx.smul_eq _) g h1 h2,
    ← hs.classBasis_mk i.1 hK]
  refine congrArg hs.classBasis (Sigma.ext rfl (heq_of_eq ?_))
  refine (OrbitType.mk_out i.2).symm.trans (congrArg OrbitType.mk ?_)
  exact (Subgroup.comap_map_eq_self_of_injective (H i.1).subtype_injective _).symm

variable [Finite S]

/-- The bijection between the pairs of an orbit and a conjugacy class of subgroups of the isotropy
group and the representatives of the objects of `π₀(G, S)`. -/
def orbitIndexEquiv : (Σ o : MulAction.orbitRel.Quotient G S,
    OrbitType (MulAction.stabilizer G o.out)) ≃ A :=
  Equiv.ofBijective (hx.ofOrbit (IsOrbitRepresentatives.exists_representatives G S)) (by
    have : Finite (MulAction.orbitRel.Quotient G S) := Quotient.finite _
    have hs := IsOrbitRepresentatives.exists_representatives G S
    refine ⟨fun i i' h ↦ hs.classBasis.injective ?_, hx.surjective_ofOrbit hs⟩
    rw [hx.classBasis_eq hs, hx.classBasis_eq hs]
    congr 1 <;> rw [h])

/-- **The basis** `(x(f))` **of** `ω₀ᴳ(S⁰; S⁺)` for a finite `G`-set `S`, where `f : G/K → S` runs
through representatives of the isomorphism classes of objects of `π₀(G, S)` (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 7, p. 160). -/
def pointBasis : Basis A ℤ
    (StableClasses (ZeroSphere.fix.{0} G) (AddBasepoint.smul_base (G := G) (Z := S))) :=
  have : Finite (MulAction.orbitRel.Quotient G S) := Quotient.finite _
  (IsOrbitRepresentatives.exists_representatives G S).classBasis.reindex hx.orbitIndexEquiv

/-- The members of the basis are the elements `x(f)`. -/
theorem pointBasis_apply (a : A) :
    hx.pointBasis a = pointClass.{0} (K a) (x a) (hx.smul_eq a) := by
  have : Finite (MulAction.orbitRel.Quotient G S) := Quotient.finite _
  obtain ⟨i, rfl⟩ := hx.orbitIndexEquiv.surjective a
  rw [pointBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  exact hx.classBasis_eq _ i

end Basis

end IsObjectRepresentatives

/-! ### Stable maps out of an orbit -/

section Source

variable {G : Type*} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] {H : Subgroup G} {s : S}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y] {y₀ : Y}

/-- **The isomorphism** `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(S⁰; Y)` for a pointed `G`-space `Y` (T. tom Dieck,
*Transformation Groups*, II.(8.13), Exercise 8, p. 160). Here `S` is an orbit with a point `s` of
isotropy group `H`. -/
def StableClasses.orbitSourceEquiv (hs : IsOrbitPoint H s) (hy₀ : ∀ g : G, g • y₀ = y₀) :
    StableClasses (AddBasepoint.smul_base (G := G) (Z := S)) hy₀ ≃+
      StableClasses (resFix H (ZeroSphere.fix.{u} G)) (resFix H hy₀) :=
  (mapAddEquiv (hx₀' := PointedInduced.smul_base (H := H) (x₀ := (Sum.inr () : ZeroSphere.{u})))
    (hy₀' := hy₀) hs.ofInduced (.id G y₀) hs.toInduced (.id G y₀)
      (by rw [hs.ofInduced_comp_toInduced]; exact .refl _)
      (by rw [hs.toInduced_comp_ofInduced]; exact .refl _) (.refl _) (.refl _)).trans
    (inducedEquiv (hx₀ := resFix H (ZeroSphere.fix.{u} G)) (hy₀ := hy₀))

/-- The isomorphism `ω₀ᴳ((G/H)⁺; Y) ≅ ω₀ᴴ(S⁰; Y)` is the restriction to `H` followed by the map
induced by the `H`-map `S⁰ → (G/H)⁺` with the value `eH`. -/
theorem StableClasses.orbitSourceEquiv_apply (hs : IsOrbitPoint H s)
    (hy₀ : ∀ g : G, g • y₀ = y₀)
    (z : StableClasses (AddBasepoint.smul_base (G := G) (Z := S)) hy₀) :
    orbitSourceEquiv.{u} hs hy₀ z =
      StableClasses.map (orbitPointMap hs.smul_eq) (.id H y₀) (res H z) := by
  refine (inducedEquiv_apply _).trans ?_
  refine (congrArg (StableClasses.map _ _) (res_map (H := H)
    (hx₀' := PointedInduced.smul_base (H := H) (x₀ := (Sum.inr () : ZeroSphere.{u})))
      (hy₀' := hy₀) hs.ofInduced.{u} (.id G y₀) z)).trans ?_
  rw [map_map]
  refine congrArg (fun F ↦ StableClasses.map F (.id H y₀) (res H z))
    (Subtype.ext (EquivariantMap.ext fun t ↦ ?_))
  rcases t with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact (hs.ofInduced_mk.{u} 1).trans (congrArg Sum.inl (one_smul G s))
  · exact (congrArg hs.ofInduced.{u}.1 (inducedUnit _).2).trans hs.ofInduced.{u}.2

end Source

namespace IsObjectRepresentatives

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
  {H : Subgroup G} {S : Type*} [MulAction G S] [TopologicalSpace S] [DiscreteTopology S] [Finite S]
  {A : Type*} {K : A → Subgroup H} {x : A → S} (hx : IsObjectRepresentatives (G := H) K x)

/-- **The basis of the group** `ω₀ᴳ((G/H)⁺; S⁺)` **of stable maps** `G/H → S`, for a finite `G`-set
`S`, for example `S = G/K` (T. tom Dieck, *Transformation Groups*, II.(8.13), Exercise 8, p. 160).
It corresponds to the basis `(x(f))` of `ω₀ᴴ(S⁰; S⁺)`, where `f : H/K_a → S`, `h ↦ h x_a`, runs
through representatives of the isomorphism classes of objects of `π₀(H, S)`. -/
def orbitMapBasis : Basis A ℤ (StableClasses (AddBasepoint.smul_base (G := G) (Z := G ⧸ H))
    (AddBasepoint.smul_base (G := G) (Z := S))) :=
  hx.pointBasis.map (StableClasses.orbitSourceEquiv.{0} (isOrbitPoint_quotient H)
    (AddBasepoint.smul_base (G := G) (Z := S))).symm.toIntLinearEquiv

/-- The defining property of the members of the basis: restricted to `H` and to the point `eH` of
`G/H`, the member `a` is `x(f)` for `f : H/K_a → S`, `h ↦ h x_a`. -/
theorem map_res_orbitMapBasis (a : A) :
    (StableClasses.map (orbitPointMap.{0} (isOrbitPoint_quotient H).smul_eq) (.id H _)
      (StableClasses.res H (hx.orbitMapBasis a)) : StableClasses (ZeroSphere.fix.{0} H)
        (AddBasepoint.smul_base (G := H) (Z := S))) = pointClass (K a) (x a) (hx.smul_eq a) := by
  refine (StableClasses.orbitSourceEquiv_apply.{0} (isOrbitPoint_quotient H)
    (AddBasepoint.smul_base (G := G) (Z := S)) (hx.orbitMapBasis a)).symm.trans ?_
  rw [← hx.pointBasis_apply, orbitMapBasis, Basis.map_apply]
  exact AddEquiv.apply_symm_apply _ _

end IsObjectRepresentatives

end TopComb
