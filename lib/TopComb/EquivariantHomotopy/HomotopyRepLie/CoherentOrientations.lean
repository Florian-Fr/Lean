module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.CoherentOrientation
public import TopComb.EquivariantHomotopy.HomotopyRepLie.ContinuousDimension
public import TopComb.EquivariantHomotopy.HomotopyRepLie.OrientationSigns

/-!
# Coherent orientations and degree functions for compact Lie groups

T. tom Dieck, *Transformation Groups*, II (10.15)–(10.17), pp. 172–173. Let `G` be a compact Lie
group, and let `X` and `Y` be spaces with spherical fixed sets (`HomotopyRep.SphericalSpace`) and
the same dimension function `d`. The definitions `RepOrientation`, `Coherent` and `degreeFunction`
are those used for finite groups.

* `SphericalSpace.exists_coherentOrientations`: (10.16)(ii), there are coherent orientations of `X`
  and `Y`.
* `SphericalSpace.degreeFunction_eq_of_conj`, `SphericalSpace.degreeFunction_eq_of_le`,
  `degreeFunction_of_eq_zero`, `SphericalSpace.degreeFunction_of_eq_one`: the properties (i)–(iv) of
  (10.17).
* `SphericalSpace.continuousDegree`: for coherent orientations the degrees of the maps `f^H` form a
  continuous function on the space `ψ(G)` of the conjugacy classes of closed subgroups.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb.HomotopyRep.SphericalSpace

open HomotopySphere ConeCohomology

variable {G X Y : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

/-! ### Conjugation -/

/-- The dimension function takes the same value at conjugate subgroups. -/
theorem dim_mapConjSubgroup (h : SphericalSpace X d) (g : G) (H : Subgroup G) :
    d (mapConjSubgroup g H) = d H := by
  have := h.continuous
  exact ((h.spheres H).congr (h.spheres _) (conjTranslate X g rfl).toHomotopyEquiv).symm

/-- **The degree at groups with fixed sets of dimension zero** (tom Dieck, II (10.17)(iv)): the
degree is one, zero or minus one. -/
theorem degreeFunction_of_eq_one (hX : SphericalSpace X d) (hY : SphericalSpace Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y)
    {H : Subgroup G} (hd : d H = 1) :
    degreeFunction oX oY f H = 1 ∨ degreeFunction oX oY f H = 0 ∨
      degreeFunction oX oY f H = -1 := by
  have := hX.t2
  have := hY.t2
  obtain ⟨⟨a⟩, h₁⟩ := (hd ▸ hX.spheres H : HasIndex (fixedPoints H X) 1).exists_equiv_bool
    (show HasCoveringDimLT _ 1 from hd ▸ hX.hasCoveringDimLT H)
  obtain ⟨⟨b⟩, h₂⟩ := (hd ▸ hY.spheres H : HasIndex (fixedPoints H Y) 1).exists_equiv_bool
    (show HasCoveringDimLT _ 1 from hd ▸ hY.hasCoveringDimLT H)
  rw [degreeFunction_eq _ _ _ (n := 0) hd]
  set φ := fixedPointsMap f.1 f.2 H
  by_cases hφ : Function.Injective φ
  · have hb : Function.Bijective φ := by
      have := Finite.of_equiv _ a.symm
      have := Finite.of_equiv _ b.symm
      exact hφ.bijective_of_nat_card_le (by rw [Nat.card_congr a, Nat.card_congr b])
    let e : fixedPoints H X ≃ₜ fixedPoints H Y :=
      { Equiv.ofBijective φ hb with
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    rcases Int.isUnit_iff.mp (isUnit_coneDegree (oX.gen H 0 hd) (oY.gen H 0 hd)
      e.toHomotopyEquiv) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · -- a constant map factors through a point
    right; left
    have hc : ∀ x y, φ x = φ y := by
      by_contra! hc
      obtain ⟨x, y, hxy⟩ := hc
      refine hφ fun u v huv => a.injective ?_
      have hne : a x ≠ a y := fun h => hxy (congrArg φ (a.injective h))
      by_contra huv'
      have h3 : (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
        simp only [← a.injective.eq_iff]
        revert hne huv'
        generalize a x = i, a y = j, a u = k, a v = l
        revert i j k l
        decide
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy huv
      · exact hxy huv.symm
    have h4 : φ = .const _ (φ (a.symm true)) := ContinuousMap.ext fun x => hc _ _
    rw [h4, coneDegree_const]

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- If `H ≤ K` and `n(H) = n(K)`, the groups `Ĥ` and `K̂` agree. -/
theorem dimHull_eq (h : SphericalSpace X d) {H K : Subgroup G} (hle : H ≤ K)
    (hd : d H = d K) : dimHull d K = dimHull d H := by
  have h₁ := h.isGreatest_dimHull hG H
  have h₂ := h.isGreatest_dimHull hG K
  refine le_antisymm (h₁.2 ⟨hle.trans h₂.1.1, h₂.1.2.trans hd.symm⟩) (h₂.2 ⟨?_, h₁.1.2.trans hd⟩)
  exact h₁.2 ⟨hle, hd.symm⟩

/-- The generators of an orientation correspond under all inclusions `X^K ⊆ X^H` between fixed
sets of the same dimension. -/
theorem coneDegree_fixedInclusion (h : SphericalSpace X d) (o : RepOrientation X d)
    {H K : Subgroup G} (hle : H ≤ K) {n : ℕ} (hH : d H = n + 1) (hK : d K = n + 1) :
    coneDegree (o.gen K n hK) (o.gen H n hH) (fixedInclusion X hle) = 1 := by
  have hg := (h.isGreatest_dimHull hG K).1
  have hd := hg.2.trans hK
  have h₁ := o.compat K _ hg.1 n hK hd rfl
  have h₂ := o.compat H _ (hle.trans hg.1) n hH hd (h.dimHull_eq hG hle (hH.trans hK.symm))
  have h₃ : fixedInclusion X (hle.trans hg.1) =
      (fixedInclusion X hle).comp (fixedInclusion X hg.1) := rfl
  rw [h₃, coneDegree_comp _ (o.gen K n hK), h₁, mul_one] at h₂
  exact h₂

/-- **Property II(10.17)(ii).** The degrees at groups `H ≤ K` with `n(H) = n(K)` agree. -/
theorem degreeFunction_eq_of_le (hX : SphericalSpace X d) (hY : SphericalSpace Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y)
    {H K : Subgroup G} (hle : H ≤ K) (hd : d H = d K) :
    degreeFunction oX oY f H = degreeFunction oX oY f K := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ (hd.symm.trans h)]
  · have hK := hd.symm.trans h
    rw [degreeFunction_eq _ _ _ h, degreeFunction_eq _ _ _ hK]
    have h1 : (fixedPointsMap f.1 f.2 H).comp (fixedInclusion X hle) =
        (fixedInclusion Y hle).comp (fixedPointsMap f.1 f.2 K) := rfl
    have h2 := congrArg (coneDegree (oX.gen K _ hK) (oY.gen H _ h)) h1
    rwa [coneDegree_comp _ (oX.gen H _ h), coneDegree_comp _ (oY.gen K _ hK),
      hX.coneDegree_fixedInclusion hG oX, hY.coneDegree_fixedInclusion hG oY, mul_one,
      one_mul] at h2

/-- The group `Ĥ` is compatible with conjugation. -/
theorem mapConjSubgroup_dimHull (h : SphericalSpace X d) (g : G) (H : Subgroup G) :
    mapConjSubgroup g (dimHull d H) = dimHull d (mapConjSubgroup g H) := by
  have key (g : G) (H : Subgroup G) :
      mapConjSubgroup g (dimHull d H) ≤ dimHull d (mapConjSubgroup g H) := by
    have hg := (h.isGreatest_dimHull hG H).1
    refine le_sSup ⟨Subgroup.map_mono hg.1, ?_⟩
    rw [h.dim_mapConjSubgroup, h.dim_mapConjSubgroup, hg.2]
  refine le_antisymm (key g H) ?_
  have h1 : mapConjSubgroup g (mapConjSubgroup g⁻¹ (dimHull d (mapConjSubgroup g H))) ≤
      mapConjSubgroup g (dimHull d (mapConjSubgroup g⁻¹ (mapConjSubgroup g H))) :=
    Subgroup.map_mono (key g⁻¹ (mapConjSubgroup g H))
  rwa [mapConjSubgroup_inv_mapConjSubgroup, mapConjSubgroup_mapConjSubgroup_inv] at h1

/-- Generators at the groups `H = Ĥ` determine an orientation. -/
theorem exists_repOrientation (h : SphericalSpace X d)
    (r : ∀ (H : Subgroup G) (n : ℕ), d H = n + 1 → ConeOrientation (fixedPoints H X) (n + 1)) :
    ∃ o : RepOrientation X d, ∀ (H K : Subgroup G) (hle : H ≤ K) (n : ℕ) (hH : d H = n + 1)
      (hK : d K = n + 1), K = dimHull d H →
        coneDegree (r K n hK) (o.gen H n hH) (fixedInclusion X hle) = 1 := by
  have hg (H : Subgroup G) := (h.isGreatest_dimHull hG H).1
  choose e he using fun H => h.exists_homotopyEquiv_inclusion (hg H).1 (hg H).2.symm
  let gen (H : Subgroup G) (n : ℕ) (hn : d H = n + 1) :
      ConeOrientation (fixedPoints H X) (n + 1) :=
    (r (dimHull d H) n ((hg H).2.trans hn)).push (e H)
  have key : ∀ (H K : Subgroup G) (hle : H ≤ K) (n : ℕ) (hH : d H = n + 1)
      (hK : d K = n + 1), K = dimHull d H →
        coneDegree (r K n hK) (gen H n hH) (fixedInclusion X hle) = 1 := by
    rintro H _ hle n hH hK rfl
    rw [← he H]
    exact ConeOrientation.coneDegree_push _ (e H)
  refine ⟨⟨gen, fun H K hle n hH hK hKH => ?_⟩, key⟩
  have hK' := (hg K).2.trans hK
  have h₁ := key K _ (hg K).1 n hK hK' rfl
  have h₂ := key H _ (hle.trans (hg K).1) n hH hK' (h.dimHull_eq hG hle (hH.trans hK.symm))
  have h₃ : fixedInclusion X (hle.trans (hg K).1) =
      (fixedInclusion X hle).comp (fixedInclusion X (hg K).1) := rfl
  rwa [h₃, coneDegree_comp _ (gen K n hK), h₁, mul_one] at h₂

/-- **Coherent orientations** (tom Dieck, II (10.16)(ii)). Two spaces with spherical fixed sets and
the same dimension function possess coherent orientations. -/
theorem exists_coherentOrientations [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) :
    ∃ (oX : RepOrientation X d) (oY : RepOrientation Y d), Coherent oX oY := by
  classical
  -- representatives of the conjugacy classes
  let S : Setoid (Subgroup G) :=
    { r := fun H K => ∃ g : G, mapConjSubgroup g H = K
      iseqv :=
        { refl := fun H => ⟨1, mapConjSubgroup_one H⟩
          symm := by
            rintro H _ ⟨g, rfl⟩
            exact ⟨g⁻¹, mapConjSubgroup_inv_mapConjSubgroup g H⟩
          trans := by
            rintro H _ _ ⟨g, rfl⟩ ⟨k, rfl⟩
            exact ⟨k * g, mapConjSubgroup_mul k g H⟩ } }
  let R (H : Subgroup G) : Subgroup G := (Quotient.mk S H).out
  choose c hc using fun H : Subgroup G => (Quotient.mk_out (s := S) H : ∃ g, _ = H)
  have hRe (g : G) (H : Subgroup G) : R (mapConjSubgroup g H) = R H :=
    congrArg Quotient.out (Quotient.sound (s := S) (S.symm ⟨g, rfl⟩))
  have hR (H : Subgroup G) : d (R H) = d H := by
    conv_rhs => rw [← hc H]
    exact (hX.dim_mapConjSubgroup _ _).symm
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
      (hZ : SphericalSpace Z d) : ∃ (o : RepOrientation Z d) , ∀ (g : G) (H K : Subgroup G)
      (hK : mapConjSubgroup g H = K) (n : ℕ) (hH : d H = n + 1) (hK' : d K = n + 1)
      (k : Subgroup.normalizer (R (dimHull d H) : Set G)),
      (k : G) = (c (dimHull d K))⁻¹ * g * c (dimHull d H) →
      o.sign g hK hH hK' = orientationBehaviour Z (R (dimHull d H)) (n + 1) k := by
    have hi (H : Subgroup G) (n : ℕ) (hn : d H = n + 1) :
        HasIndex (fixedPoints H Z) (n + 1) := hn ▸ hZ.spheres H
    let a (H : Subgroup G) (n : ℕ) (hn : d H = n + 1) :
        ConeOrientation (fixedPoints H Z) (n + 1) := (nonempty_equiv_int (hi H n hn)).some
    let r (H : Subgroup G) (n : ℕ) (hn : d H = n + 1) :
        ConeOrientation (fixedPoints H Z) (n + 1) :=
      (a (R H) n ((hR H).trans hn)).push (conjTranslate Z (c H) (hc H)).toHomotopyEquiv
    have hr (H T : Subgroup G) (hT : T = R H) (hcT : mapConjSubgroup (c H) T = H) (n : ℕ)
        (hn : d H = n + 1) (hn' : d T = n + 1) :
        coneDegree (a T n hn') (r H n hn) (conjTranslate Z (c H) hcT : C(_, _)) = 1 := by
      subst hT
      exact ConeOrientation.coneDegree_push _ (conjTranslate Z (c H) (hc H)).toHomotopyEquiv
    obtain ⟨o, ho⟩ := hZ.exists_repOrientation hG r
    refine ⟨o, ?_⟩
    rintro g H _ rfl n hH hK' k hk
    have gH := (hZ.isGreatest_dimHull hG H).1
    have gK := (hZ.isGreatest_dimHull hG (mapConjSubgroup g H)).1
    have hH' := gH.2.trans hH
    have hK'' := gK.2.trans hK'
    have hg := hZ.mapConjSubgroup_dimHull hG g H
    have h1 := ho H _ gH.1 n hH hH' rfl
    have h2 := ho _ _ gK.1 n hK' hK'' rfl
    have h3 : ContinuousMap.comp (conjTranslate Z g (H := H) (K := mapConjSubgroup g H) rfl :
          C(fixedPoints H Z, fixedPoints (mapConjSubgroup g H) Z)) (fixedInclusion Z gH.1) =
        ContinuousMap.comp (fixedInclusion Z gK.1) (conjTranslate Z g hg :
          C(fixedPoints (dimHull d H) Z, fixedPoints (dimHull d (mapConjSubgroup g H)) Z)) :=
      rfl
    have h4 := congrArg (coneDegree (r _ n hH') (o.gen _ n hK')) h3
    rw [coneDegree_comp _ (o.gen H n hH), coneDegree_comp _ (r _ n hK''), h1, h2, mul_one,
      one_mul] at h4
    refine h4.trans ?_
    have hRR : R (dimHull d H) = R (dimHull d (mapConjSubgroup g H)) := by rw [← hg, hRe]
    have hn := (hR _).trans hH'
    exact coneDegree_conjTranslate (hi _ n hn) (a _ n hn) _ _ (hc _)
      (by rw [hRR]; exact hc _) hg (hr _ _ rfl _ n hH' hn) (hr _ _ hRR _ n hK'' hn) k hk
  obtain ⟨oX, hoX⟩ := hs hX
  obtain ⟨oY, hoY⟩ := hs hY
  refine ⟨oX, oY, fun g H K hK n hH hK' => ?_⟩
  have h2 (L : Subgroup G) : mapConjSubgroup (c L)⁻¹ L = R L := by
    have h3 := congrArg (mapConjSubgroup (c L)⁻¹) (hc L)
    rwa [mapConjSubgroup_inv_mapConjSubgroup, eq_comm] at h3
  have hk : (c (dimHull d K))⁻¹ * g * c (dimHull d H) ∈
      Subgroup.normalizer (R (dimHull d H) : Set G) := by
    have h1 : mapConjSubgroup ((c (dimHull d K))⁻¹ * g * c (dimHull d H)) (R (dimHull d H)) =
        R (dimHull d H) := by
      rw [mapConjSubgroup_mul, hc, mapConjSubgroup_mul, hX.mapConjSubgroup_dimHull hG, hK, h2,
        ← hK, ← hX.mapConjSubgroup_dimHull hG, hRe]
    rw [Subgroup.mem_normalizer_iff'']
    intro x
    exact (mem_conj_iff h1 x)
  have hcl : IsClosed (R (dimHull d H) : Set G) :=
    h2 (dimHull d H) ▸ isClosed_map_conj (hX.isClosed_dimHull hG H) _
  have he := hX.orientationBehaviour_eq hG hY hcl
  rw [((hR _).trans (hX.isGreatest_dimHull hG H).1.2).trans hH] at he
  rw [hoX g H K hK n hH hK' ⟨_, hk⟩ rfl, hoY g H K hK n hH hK' ⟨_, hk⟩ rfl, he]

omit [IsTopologicalGroup G] [CompactSpace G] hG in
/-- Coherently oriented homotopy representations have the same orientation behaviour. -/
theorem orientationBehaviour_eq_of_coherent [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) {H : Subgroup G} {n : ℕ} (hn : d H = n + 1) :
    orientationBehaviour X H (n + 1) = orientationBehaviour Y H (n + 1) := by
  refine MonoidHom.ext fun w => Units.ext ?_
  induction w using QuotientGroup.induction_on with | H k =>
  have hk : mapConjSubgroup (k : G) H = H := by
    ext x
    rw [mem_conj_iff rfl, ← Subgroup.mem_normalizer_iff''.mp k.2 x]
  have h := ho k H H hk n hn hn
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
      (hZ : SphericalSpace Z d) (o : RepOrientation Z d) :
      o.sign (k : G) hk hn hn = orientationBehaviour Z H (n + 1) k := by
    rw [coe_orientationBehaviour,
      ← coneDegree_self (hn ▸ hZ.spheres H) (o.gen H n hn)]
    rfl
  rwa [hs hX, hs hY] at h

omit [IsTopologicalGroup G] [CompactSpace G] hG in
/-- **Conjugation invariance** (tom Dieck, II (10.17)(i)): for coherent orientations the degrees at
conjugate subgroups agree. -/
theorem degreeFunction_eq_of_conj [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : Coherent oX oY) (f : GMap G X Y) (g : G) (H : Subgroup G) :
    degreeFunction oX oY f (mapConjSubgroup g H) = degreeFunction oX oY f H :=
  degreeFunction_conj ho f g rfl (hX.dim_mapConjSubgroup g H)

omit hG in
/-- The degrees of `f^H` as a function on the conjugacy classes of closed subgroups, for coherent
orientations. -/
def degreeClassFunction [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : Coherent oX oY) (f : GMap G X Y) (c : SubgroupClassSpace G) : ℤ :=
  Quotient.liftOn c (fun H => degreeFunction oX oY f H.toSubgroup) fun H K h => by
    obtain ⟨g, rfl⟩ := orbitRel_apply.1 h
    change degreeFunction oX oY f (g • K).toSubgroup = _
    rw [SubgroupSpace.toSubgroup_smul]
    exact hX.degreeFunction_eq_of_conj ho f g K.toSubgroup

/-- **The degree function is continuous.** For coherently oriented spaces `X` and `Y` with spherical
fixed sets and the same dimension function, and for a `G`-map `f : X → Y`, the function
`(H) ↦ deg f^H` on the space `ψ(G)` of the conjugacy classes of closed subgroups is locally
constant. -/
theorem isLocallyConstant_degreeClassFunction [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) :
    IsLocallyConstant (degreeClassFunction hX ho f) := by
  have := hX.t2
  have := hX.continuous
  refine isLocallyConstant_classFunction hG hX.orbitTypes fun H K hle he => ?_
  exact hX.degreeFunction_eq_of_le hG hY oX oY f hle (hX.dim_eq_of_fixedPoints_eq he)

/-- **The degree function** of a `G`-map between coherently oriented spaces with spherical fixed
sets as an element of `C(ψ(G), ℤ)` (tom Dieck, II (10.17)). -/
def continuousDegree [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) :
    C(SubgroupClassSpace G, ℤ) :=
  ⟨degreeClassFunction hX ho f,
    (hX.isLocallyConstant_degreeClassFunction hG hY ho f).continuous⟩

theorem continuousDegree_mk [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : SphericalSpace X d) (hY : SphericalSpace Y d) {oX : RepOrientation X d}
    {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) (H : SubgroupSpace G) :
    hX.continuousDegree hG hY ho f (.mk H) = degreeFunction oX oY f H.toSubgroup := rfl

end Compact

end TopComb.HomotopyRep.SphericalSpace
