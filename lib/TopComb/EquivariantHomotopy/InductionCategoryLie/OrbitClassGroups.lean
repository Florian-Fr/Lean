module

public import TopComb.BurnsideRingLie.Functoriality
public import TopComb.EquivariantHomotopy.InductionCategoryLie.OrbitClassRing
public import TopComb.EulerCharacteristicBundles.RetractRing

/-!
# The isomorphism `U(G; G/H) ≅ U(H)`

Let `G` be a compact Lie group and `H` a closed subgroup. The ring `U(G; G/H)` of compact `G`-ENRs
over `G/H` (`TopComb.RetractSpans.OrbitClasses H`) is isomorphic to the ring `U(H)` of compact
`H`-ENRs (`TopComb.EulerClassGroup H`).

* `TopComb.RetractSpans.orbitClassEquiv H`: the isomorphism of rings `U(G; G/H) ≅ U(H)`, which maps
  the class of `f : X → G/H` to the class of the `H`-space `f⁻¹(eH)`; the inverse maps the class of
  the `H`-space `X` to the class of `G ×_H X → G/H` (`orbitClassEquiv_symm_of`).
* `TopComb.RetractSpans.orbitClassEquiv_ordinary`: for `β : G/L → G/K` with `β(eL) = g K` the
  homomorphism `β^* : U(K) → U(L)` maps the class of a `K`-space `X` to the class of `X` with the
  action `(l, x) ↦ g⁻¹ l g x` of `L`.
* `TopComb.RetractSpans.orbitClassEquiv_transfer`: for `α : G/L → G/H` with `α(eL) = u H` the
  homomorphism `α_* : U(L) → U(H)` maps the class of an `L`-space `X` to the class of
  `H ×_{u⁻¹Lu} X_u`, where `X_u` is `X` with the action `(u⁻¹ l u, x) ↦ l x`.

T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, IV, pp. 275–276.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

namespace TopComb

attribute [local instance] finiteFixedOrbits_of_fact

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- Compact `G`-ENRs which are related by an equivariant continuous bijection have the same class in
`U(G)`. -/
theorem EulerClassGroup.of_eq_of_bijective {X Y : CompactGENR G} (e : C(X, Y))
    (he : Function.Bijective e) (h : ∀ (g : G) x, e (g • x) = g • e x) :
    EulerClassGroup.of X = EulerClassGroup.of Y := by
  have := Y.isGENR.isENR.metrizableSpace
  exact of_eq_of_iff.2 fun K _ ↦ fixedOrbitEulerChar_congr K
    ((Continuous.isClosedEmbedding e.continuous he.1).isEmbedding.toHomeomorphOfSurjective he.2) h

namespace RetractSpans

open RetractClassGroupOver

instance uniqueResPoint (H : RetractSpans G) : Unique (GSpaceCat.res
    (subgroupInclusionHom H.subgroup.toSubgroup) (point G).orbit) :=
  inferInstanceAs (Unique (point G).orbit)

/-- **The fibre** `f⁻¹(eH)` of a compact `G`-ENR `f : X → G/H`, a compact `H`-ENR. -/
def unitFibre {H : RetractSpans G} (X : CompactGENROver H.orbit) :
    CompactGENR H.subgroup.toSubgroup :=
  let F := (X.comp (orbitProduct.lift (𝟙 _) (toPointOrbit _))).fibre
    (subgroupInclusionHom H.subgroup.toSubgroup) H.subgroup.isClosed_toSubgroup
      ((1 : G) : G ⧸ H.subgroup.toSubgroup) smul_unitCoset
  ⟨F.space, F.isGENR⟩

/-- The isomorphism of groups `U(G; G/H) ≅ U(H; G/G) ≅ U(H)`. -/
def orbitClassAddEquiv (H : RetractSpans G) :
    OrbitClasses H ≃+ EulerClassGroup H.subgroup.toSubgroup :=
  (pointHomEquiv H).trans ((sliceEquiv (point G).orbit H.subgroup.isClosed_toSubgroup).trans
    (pointEquiv _))

/-- The isomorphism maps the class of `f : X → G/H` to the class of the fibre `f⁻¹(eH)`. -/
theorem orbitClassAddEquiv_of {H : RetractSpans G} (X : CompactGENROver H.orbit) :
    orbitClassAddEquiv H (of X) = EulerClassGroup.of (unitFibre X) := by
  refine (congrArg (fun x ↦ pointEquiv _ (sliceEquiv (point G).orbit
    H.subgroup.isClosed_toSubgroup x)) (pointHomEquiv_of X)).trans ?_
  exact (congrArg (pointEquiv _) (sliceEquiv_of H.subgroup.isClosed_toSubgroup _)).trans
    (pointEquiv_of _)

/-- **Recognition of the fibre**: if an `H`-space `Y` is mapped by an injective `H`-map onto the
fibre `f⁻¹(eH)` of `f : X → G/H`, then the class of `f` corresponds to the class of `Y`. -/
theorem orbitClassAddEquiv_of_eq {H : RetractSpans G} {X : CompactGENROver H.orbit}
    {Y : CompactGENR H.subgroup.toSubgroup} (e : C(Y, X.space))
    (he : ∀ (h : H.subgroup.toSubgroup) y, e (h • y) = (h : G) • e y) (hi : Function.Injective e)
    (h1 : ∀ y, X.map.toFun (e y) = ((1 : G) : G ⧸ H.subgroup.toSubgroup))
    (hr : ∀ x, X.map.toFun x = ((1 : G) : G ⧸ H.subgroup.toSubgroup) → ∃ y, e y = x) :
    orbitClassAddEquiv H (of X) = EulerClassGroup.of Y := by
  rw [orbitClassAddEquiv_of]
  let e' : C(Y, unitFibre X) := ⟨fun y ↦ ⟨e y, h1 y⟩, e.continuous.subtype_mk _⟩
  refine (EulerClassGroup.of_eq_of_bijective e' ⟨fun a b h ↦ hi (congrArg Subtype.val h),
    fun x ↦ ?_⟩ fun g y ↦ Subtype.ext (he g y)).symm
  obtain ⟨y, hy⟩ := hr x.1 x.2
  exact ⟨y, Subtype.ext hy⟩

/-- **The isomorphism of rings** `U(G; G/H) ≅ U(H)` (tom Dieck, *Transformation Groups*, IV,
pp. 275–276). -/
def orbitClassEquiv (H : RetractSpans G) :
    OrbitClasses H ≃+* EulerClassGroup H.subgroup.toSubgroup :=
  { orbitClassAddEquiv H with
    map_mul' := fun x y ↦ by
      obtain ⟨X, rfl⟩ := of_surjective x
      obtain ⟨Y, rfl⟩ := of_surjective y
      change orbitClassAddEquiv H (of X * of Y) =
        orbitClassAddEquiv H (of X) * orbitClassAddEquiv H (of Y)
      rw [orbitClasses_of_mul_of, orbitClassAddEquiv_of X, orbitClassAddEquiv_of Y,
        EulerClassGroup.of_mul_of]
      let i (Z : CompactGENROver H.orbit) : C(unitFibre Z, Z.space) :=
        fibreInclusion _ _ _ smul_unitCoset
      have hi (Z : CompactGENROver H.orbit) (z : unitFibre Z) : Z.map.toFun (i Z z) =
        ((1 : G) : G ⧸ H.subgroup.toSubgroup) := z.2
      let P := (unitFibre X).prod (fact_isFiniteDimRealLieGroup_subgroupSpace H.subgroup).out
        (unitFibre Y)
      let e : C(P, (orbitFibreProduct X Y).space) :=
        ⟨fun p : unitFibre X × unitFibre Y ↦ ⟨(i X p.1, i Y p.2), (hi X p.1).trans (hi Y p.2).symm⟩,
          (((i X).continuous.comp continuous_fst).prodMk
            ((i Y).continuous.comp continuous_snd)).subtype_mk _⟩
      refine orbitClassAddEquiv_of_eq (Y := P) e (fun _ _ ↦ rfl) (fun p q h ↦ ?_)
        (fun p ↦ hi X p.1) fun x hx ↦ ?_
      · have h1 : (i X p.1, i Y p.2) = (i X q.1, i Y q.2) := congrArg Subtype.val h
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
      · have h1 : X.map.toFun x.1.1 = ((1 : G) : G ⧸ H.subgroup.toSubgroup) := hx
        have h2 : X.map.toFun x.1.1 = Y.map.toFun x.1.2 := x.2
        exact ⟨((⟨x.1.1, h1⟩, ⟨x.1.2, h2.symm.trans h1⟩) : unitFibre X × unitFibre Y), rfl⟩ }

/-- The isomorphism of rings has the same values as the isomorphism of groups. -/
theorem orbitClassEquiv_apply {H : RetractSpans G} (x : OrbitClasses H) :
    orbitClassEquiv H x = orbitClassAddEquiv H x := rfl

/-- `[f : X → G/H] ↦ [f⁻¹(eH)]`. -/
theorem orbitClassEquiv_of {H : RetractSpans G} (X : CompactGENROver H.orbit) :
    orbitClassEquiv H (of X) = EulerClassGroup.of (unitFibre X) := orbitClassAddEquiv_of X

/-! ### Induced spaces -/

omit [T2Space G] in
/-- **The space** `G ×_H X → G/H`, `[g, x] ↦ gH`, of a compact `H`-ENR `X`. -/
def orbitInduced {H : RetractSpans G} (X : CompactGENR H.subgroup.toSubgroup) :
    CompactGENROver H.orbit :=
  have := X.isGENR.continuousSMul
  { space := GSpaceCat.induce H.subgroup.toSubgroup ⟨X⟩
    map := inducedLift (A := ⟨X⟩) (X := H.orbit) (fun g _ ↦ (g : G ⧸ H.subgroup.toSubgroup))
      (fun g k _ ↦ coe_mul_subgroup g k) (continuous_quotient_mk'.comp continuous_fst)
        fun _ _ _ ↦ rfl
    compact := inferInstanceAs (CompactSpace (TwistedProduct H.subgroup.toSubgroup X))
    isGENR := X.isGENR.twistedProduct hG.out H.subgroup.isClosed_toSubgroup }

omit [T2Space G] in
/-- The map `G ×_H X → G/H` is `[g, x] ↦ g H`. -/
theorem orbitInduced_map_mk {H : RetractSpans G} (X : CompactGENR H.subgroup.toSubgroup) (g : G)
    (x : X) : (orbitInduced X).map.toFun (TwistedProduct.mk g x : TwistedProduct _ X) =
      (g : G ⧸ H.subgroup.toSubgroup) :=
  have := X.isGENR.continuousSMul
  inducedLift_mk (A := ⟨X⟩) (X := H.orbit) (F := fun g _ ↦ (g : G ⧸ H.subgroup.toSubgroup))
    (fun g k _ ↦ coe_mul_subgroup g k) (continuous_quotient_mk'.comp continuous_fst)
      (fun _ _ _ ↦ rfl) g x

omit [T2Space G] in
/-- The map `X → G ×_H X`, `x ↦ [g, x]`. -/
def orbitInducedPoint {H : RetractSpans G} (X : CompactGENR H.subgroup.toSubgroup) (g : G) :
    C(X, (orbitInduced X).space) :=
  ⟨fun x ↦ (TwistedProduct.mk g x : TwistedProduct _ X),
    TwistedProduct.continuous_mk'.comp (continuous_const.prodMk continuous_id)⟩

/-- **The inverse isomorphism** maps the class of `X` to the class of `G ×_H X → G/H`. -/
theorem orbitClassEquiv_symm_of {H : RetractSpans G} (X : CompactGENR H.subgroup.toSubgroup) :
    (orbitClassEquiv H).symm (EulerClassGroup.of X) = of (orbitInduced X) := by
  refine (RingEquiv.symm_apply_eq _).2 (Eq.symm (orbitClassAddEquiv_of_eq
    (orbitInducedPoint X 1) (fun h x ↦ ?_) (fun x y h ↦ ?_) (fun x ↦ orbitInduced_map_mk X 1 x)
      fun z hz ↦ ?_))
  · exact (TwistedProduct.mk_one_smul h x)
  · obtain ⟨k, hk, rfl⟩ := TwistedProduct.mk_eq_mk_iff.1 h
    have : k = 1 := Subtype.ext (by simpa using hk.symm)
    rw [this, one_smul]
  · obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective (A := X) z
    have h1 := QuotientGroup.eq.1 ((orbitInduced_map_mk X g x).symm.trans hz)
    have hg : g ∈ H.subgroup.toSubgroup := by simpa using h1
    exact ⟨(⟨g, hg⟩ : H.subgroup.toSubgroup) • x,
      TwistedProduct.mk_eq_mk_iff.2 ⟨⟨g, hg⟩, (one_mul g).symm, rfl⟩⟩

/-! ### The induced homomorphisms of the groups `U(H)` -/

section Conjugation

omit [CompactSpace G] [T2Space G] hG in
/-- If `β : G/L → G/K` has the value `β(eL) = g K`, then `g⁻¹ L g ⊆ K`. -/
theorem conj_mem_of_map_one {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) {g : G}
    (hβ : β.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) = (g : G ⧸ K.subgroup.toSubgroup))
    (l : L.subgroup.toSubgroup) : g⁻¹ * l * g ∈ K.subgroup.toSubgroup := by
  have h1 := β.map_smul (l : G) ((1 : G) : G ⧸ L.subgroup.toSubgroup)
  rw [unitCoset_mem_fixedSet _ (l : G) l.2, hβ] at h1
  have h2 := QuotientGroup.eq.1 (h1 : ((g : G) : G ⧸ K.subgroup.toSubgroup) = ((l * g : G) : _))
  rw [mul_assoc]
  exact h2

variable {L K : RetractSpans G} (g : G)
  (hg : ∀ l : L.subgroup.toSubgroup, g⁻¹ * l * g ∈ K.subgroup.toSubgroup)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- The homomorphism `L → K`, `l ↦ g⁻¹ l g`, for `g⁻¹ L g ⊆ K`. -/
def conjHom : L.subgroup.toSubgroup →* K.subgroup.toSubgroup where
  toFun l := ⟨g⁻¹ * l * g, hg l⟩
  map_one' := Subtype.ext (by simp)
  map_mul' l l' := Subtype.ext (by simp [mul_assoc])

omit [CompactSpace G] [T2Space G] hG in
/-- The homomorphism `l ↦ g⁻¹ l g` is continuous. -/
theorem continuous_conjHom : Continuous (conjHom g hg) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] hG in
/-- The homomorphism `l ↦ g⁻¹ l g` is injective. -/
theorem injective_conjHom : Function.Injective (conjHom g hg) := fun l l' h ↦ by
  have h1 : g⁻¹ * (l : G) * g = g⁻¹ * l' * g := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))

/-- The subgroup `g⁻¹ L g` of `K`. -/
def conjSubgroup : SubgroupSpace K.subgroup.toSubgroup :=
  .mk (conjHom g hg).range (isCompact_range (continuous_conjHom g hg)).isClosed

/-- The isomorphism `g⁻¹ L g → L`, `g⁻¹ l g ↦ l`. -/
def conjSubgroupEquiv : (conjSubgroup g hg).toSubgroup ≃* L.subgroup.toSubgroup :=
  (MonoidHom.ofInjective (injective_conjHom g hg)).symm

omit hG in
/-- The isomorphism `g⁻¹ L g → L` followed by `l ↦ g⁻¹ l g` is the inclusion of `g⁻¹ L g`. -/
theorem conjHom_conjSubgroupEquiv (k : (conjSubgroup g hg).toSubgroup) :
    conjHom g hg (conjSubgroupEquiv g hg k) = k :=
  congrArg Subtype.val ((MonoidHom.ofInjective (injective_conjHom g hg)).apply_symm_apply k)

omit hG in
/-- The isomorphism `g⁻¹ L g → L` maps `g⁻¹ l g` to `l`. -/
theorem conjSubgroupEquiv_mk (l : L.subgroup.toSubgroup) :
    conjSubgroupEquiv g hg ⟨conjHom g hg l, l, rfl⟩ = l :=
  (MonoidHom.ofInjective (injective_conjHom g hg)).symm_apply_apply l

omit hG in
/-- The isomorphism `g⁻¹ L g → L` is continuous. -/
theorem continuous_conjSubgroupEquiv : Continuous (conjSubgroupEquiv g hg) := by
  have h1 : Continuous (MonoidHom.ofInjective (injective_conjHom g hg)) :=
    (continuous_conjHom g hg).subtype_mk _
  exact (h1.homeoOfEquivCompactToT2
    (f := (MonoidHom.ofInjective (injective_conjHom g hg)).toEquiv)).symm.continuous

/-- **The space** `X_g`: the `L`-space `X` with the action `(g⁻¹ l g, x) ↦ l x` of `g⁻¹ L g`. -/
def conjSpace (X : CompactGENR L.subgroup.toSubgroup) :
    CompactGENR (conjSubgroup g hg).toSubgroup :=
  X.res (conjSubgroupEquiv g hg).toMonoidHom (continuous_conjSubgroupEquiv g hg)

end Conjugation

/-- **The homomorphism** `β^* : U(K) → U(L)` (tom Dieck, *Transformation Groups*, IV, p. 276): for
`β : G/L → G/K` with `β(eL) = g K` one has `β^*[X] = [X']`, where `X'` is the `K`-space `X` with the
action `(l, x) ↦ g⁻¹ l g x` of `L`. -/
theorem orbitClassEquiv_ordinary {L K : RetractSpans G} (β : L.orbit ⟶ K.orbit) {g : G}
    (hβ : β.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) = (g : G ⧸ K.subgroup.toSubgroup))
    (X : CompactGENR K.subgroup.toSubgroup) :
    orbitClassEquiv L (orbitAct (ordinary β) ((orbitClassEquiv K).symm (EulerClassGroup.of X))) =
      EulerClassGroup.of (X.res (conjHom g (conj_mem_of_map_one β hβ))
        (continuous_conjHom g (conj_mem_of_map_one β hβ))) := by
  rw [orbitClassEquiv_symm_of, orbitAct_ordinary_of]
  have hx (x : X) : β.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) =
      (orbitInduced X).map.toFun (orbitInducedPoint X g x) :=
    hβ.trans (orbitInduced_map_mk X g x).symm
  let c := conjHom g (conj_mem_of_map_one β hβ)
  let Y := X.res c (continuous_conjHom g (conj_mem_of_map_one β hβ))
  let e : C(Y, (orbitPullback β (orbitInduced X)).space) :=
    ⟨fun x ↦ ⟨(((1 : G) : G ⧸ L.subgroup.toSubgroup), orbitInducedPoint X g x), hx x⟩,
      (continuous_const.prodMk (orbitInducedPoint X g).continuous).subtype_mk _⟩
  refine orbitClassAddEquiv_of_eq (Y := Y) e (fun l x ↦ ?_) (fun x y h ↦ ?_) (fun _ ↦ rfl)
    fun p hp ↦ ?_
  · refine Subtype.ext (Prod.ext (unitCoset_mem_fixedSet _ (l : G) l.2).symm ?_)
    refine Eq.trans ?_ (TwistedProduct.smul_mk (H := K.subgroup.toSubgroup) (A := X) (l : G) g
      (show X from x)).symm
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨c l, ?_, rfl⟩
    change (l : G) * g = g * (g⁻¹ * l * g)
    group
  · have h1 : (TwistedProduct.mk g (show X from x) : TwistedProduct K.subgroup.toSubgroup X) =
      TwistedProduct.mk g (show X from y) := congrArg (fun p ↦ p.1.2) h
    obtain ⟨k, hk, h2⟩ := TwistedProduct.mk_eq_mk_iff.1 h1
    have h3 : k = 1 := Subtype.ext (by simpa using hk.symm)
    rw [h3, one_smul] at h2
    exact h2
  · obtain ⟨⟨q, z⟩, hz⟩ := p
    have hq : q = ((1 : G) : G ⧸ L.subgroup.toSubgroup) := hp
    subst hq
    obtain ⟨g', x, rfl⟩ := TwistedProduct.mk_surjective (A := X) z
    have h1 : (g : G ⧸ K.subgroup.toSubgroup) = g' :=
      hβ.symm.trans (Eq.trans hz (orbitInduced_map_mk X g' x))
    refine ⟨(⟨g⁻¹ * g', QuotientGroup.eq.1 h1⟩ : K.subgroup.toSubgroup) • x,
      Subtype.ext (Prod.ext rfl ?_)⟩
    exact TwistedProduct.mk_eq_mk_iff.2 ⟨_, (mul_inv_cancel_left g g').symm, rfl⟩

/-- **The homomorphism** `α_* : U(L) → U(H)` (tom Dieck, *Transformation Groups*, IV, p. 276): for
`α : G/L → G/H` with `α(eL) = u H` one has `α_*[X] = [H ×_{u⁻¹Lu} X_u]`, where `X_u` is the
`L`-space `X` with the action `(u⁻¹ l u, x) ↦ l x` of the subgroup `u⁻¹ L u` of `H`. -/
theorem orbitClassEquiv_transfer {L H : RetractSpans G} (α : L.orbit ⟶ H.orbit) {u : G}
    (hα : α.toFun ((1 : G) : G ⧸ L.subgroup.toSubgroup) = (u : G ⧸ H.subgroup.toSubgroup))
    (X : CompactGENR L.subgroup.toSubgroup) :
    orbitClassEquiv H (orbitAct (transfer α) ((orbitClassEquiv L).symm (EulerClassGroup.of X))) =
      EulerClassGroup.of (CompactGENR.ind (conjSubgroup u (conj_mem_of_map_one α hα))
        (conjSpace u (conj_mem_of_map_one α hα) X)) := by
  rw [orbitClassEquiv_symm_of, orbitAct_transfer_of]
  have hu := conj_mem_of_map_one α hα
  let L' := conjSubgroup u hu
  let σ := conjSubgroupEquiv u hu
  let Y := conjSpace u hu X
  have hσ (k : L'.toSubgroup) : ((k : H.subgroup.toSubgroup) : G) = u⁻¹ * (σ k : G) * u :=
    (congrArg Subtype.val (conjHom_conjSubgroupEquiv u hu k)).symm
  let F (h : H.subgroup.toSubgroup) (x : Y) : (orbitInduced X).space :=
    (TwistedProduct.mk ((h : G) * u⁻¹) (show X from x) : TwistedProduct _ X)
  have hF (h : H.subgroup.toSubgroup) (k : L'.toSubgroup) (x : Y) : F (h * k) x = F h (k • x) := by
    refine Eq.symm (TwistedProduct.mk_eq_mk_iff.2 ⟨σ k, ?_, rfl⟩)
    rw [Subgroup.coe_mul, hσ]
    group
  have hFc : Continuous fun p : H.subgroup.toSubgroup × Y ↦ F p.1 p.2 :=
    (TwistedProduct.continuous_mk' (H := L.subgroup.toSubgroup) (A := X)).comp
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk continuous_snd)
  let e : C(TwistedProduct L'.toSubgroup Y, (orbitInduced X).space) :=
    ⟨TwistedProduct.lift F hF, TwistedProduct.continuous_lift hFc⟩
  have he (h : H.subgroup.toSubgroup) (x : Y) : e (TwistedProduct.mk h x) = F h x :=
    TwistedProduct.lift_mk F hF h x
  have hα' (g : G) (x : X) : ((orbitInduced X).comp α).map.toFun
      (TwistedProduct.mk g x : TwistedProduct _ X) =
        ((g * u : G) : G ⧸ H.subgroup.toSubgroup) := by
    refine (congrArg α.toFun (orbitInduced_map_mk X g x)).trans ?_
    have h1 := α.map_smul g ((1 : G) : G ⧸ L.subgroup.toSubgroup)
    rw [hα] at h1
    refine Eq.trans ?_ h1
    exact congrArg α.toFun (congrArg QuotientGroup.mk (mul_one g).symm)
  refine orbitClassAddEquiv_of_eq (X := (orbitInduced X).comp α) (Y := CompactGENR.ind L' Y) e
    (fun h y ↦ ?_) (fun y y' h ↦ ?_) (fun y ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨h', x, rfl⟩ := TwistedProduct.mk_surjective y
    refine (congrArg e (TwistedProduct.smul_mk h h' x)).trans ((he (h * h') x).trans ?_)
    refine Eq.trans ?_ (congrArg ((h : G) • ·) (he h' x)).symm
    refine Eq.trans ?_ (TwistedProduct.smul_mk (h : G) ((h' : G) * u⁻¹) (show X from x)).symm
    exact congrArg (fun a ↦ (TwistedProduct.mk a (show X from x) : TwistedProduct _ X))
      (mul_assoc (h : G) h' u⁻¹)
  · obtain ⟨a, x, rfl⟩ := TwistedProduct.mk_surjective y
    obtain ⟨b, x', rfl⟩ := TwistedProduct.mk_surjective y'
    obtain ⟨l, hl, hx⟩ := TwistedProduct.mk_eq_mk_iff.1 ((he a x).symm.trans (h.trans (he b x')))
    let k : L'.toSubgroup := ⟨conjHom u hu l, l, rfl⟩
    refine TwistedProduct.mk_eq_mk_iff.2 ⟨k, Subtype.ext ?_, ?_⟩
    · change (b : G) = a * (u⁻¹ * l * u)
      have h1 : (b : G) = a * u⁻¹ * l * u := by rw [← hl]; group
      rw [h1]
      group
    · change (show X from x) = σ k • (show X from x')
      rw [show σ k = l from conjSubgroupEquiv_mk u hu l]
      exact hx
  · obtain ⟨a, x, rfl⟩ := TwistedProduct.mk_surjective y
    refine (congrArg ((orbitInduced X).comp α).map.toFun (he a x)).trans ((hα' _ _).trans ?_)
    rw [inv_mul_cancel_right]
    exact QuotientGroup.eq.2 (by simp)
  · obtain ⟨g, x, rfl⟩ := TwistedProduct.mk_surjective (A := X) z
    have h1 := QuotientGroup.eq.1 ((hα' g x).symm.trans hz)
    have h2 : g * u ∈ H.subgroup.toSubgroup := by
      have := H.subgroup.toSubgroup.inv_mem h1
      simpa using this
    refine ⟨TwistedProduct.mk ⟨g * u, h2⟩ (show Y from x), (he _ _).trans ?_⟩
    exact congrArg (fun a ↦ (TwistedProduct.mk a x : TwistedProduct _ X))
      (mul_inv_cancel_right g u)

end RetractSpans

end TopComb
