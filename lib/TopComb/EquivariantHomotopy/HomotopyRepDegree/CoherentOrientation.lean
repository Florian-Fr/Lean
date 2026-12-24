module

public import TopComb.EquivariantHomotopy.HomotopyRepDegree.ConeDegree
public import TopComb.EquivariantHomotopy.HomotopyRepDegree.FixedInclusion
public import TopComb.GCW.HopfTheorem.Gluing

/-!
# Orientations of homotopy representations and degree functions

Tom Dieck, *Transformation Groups*, II §10, pp. 172–173, (10.15)–(10.17), for homotopy
representations of finite groups. As in `HomotopyRep.Geometric`, `X^H` is a homotopy
`(d(H) - 1)`-sphere, so that `n(H) = d(H) - 1`.

* `RepOrientation X d`: generators `z(H, X)` of the groups `H^{n(H)+1}(CX^H, X^H; ℤ)` for the
  subgroups `H` with `X^H` not empty, where `z(H, X)` restricts to `z(Ĥ, X)`;
* `RepOrientation.sign`: the signs `e(g, H, X)` with `l_g^* z(K, X) = e(g, H, X) z(H, X)`;
* `Coherent`: orientations of `X` and `Y` with `e(g, H, X) = e(g, H, Y)`;
* `exists_coherent`: coherent orientations exist if the orientation behaviours agree;
* `degreeFunction`: the function `H ↦ d(f^H)` of a `G`-map `f`, with its elementary properties.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction
open ContinuousMap (HomotopyEquiv)

namespace TopComb

namespace HomotopyRep

open HomotopySphere ConeCohomology

variable {G X Y Z : Type} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction G Z] {d : Subgroup G → ℕ}

/-- **Orientations of a homotopy representation** `X` with dimension function `n(H) = d(H) - 1`
(p. 172). For every subgroup `H` with `n(H) ≥ 0` a generator `z(H, X)` of
`H^{n(H)+1}(CX^H, X^H; ℤ)` is given, written as an isomorphism with the integers. The restriction
of `z(H, X)` along `X^Ĥ ⊆ X^H` is `z(Ĥ, X)`. -/
structure RepOrientation (X : Type) [TopologicalSpace X] [MulAction G X]
    (d : Subgroup G → ℕ) where
  /-- The isomorphism which sends the generator `z(H, X)` to one. -/
  gen : ∀ (H : Subgroup G) (n : ℕ), d H = n + 1 → ConeOrientation (fixedPoints H X) (n + 1)
  /-- The generators of `H` and `Ĥ` correspond under the inclusion. -/
  compat : ∀ (H K : Subgroup G) (hle : H ≤ K) (n : ℕ) (hH : d H = n + 1) (hK : d K = n + 1),
    K = dimHull d H → coneDegree (gen K n hK) (gen H n hH) (fixedInclusion X hle) = 1

section Sign

variable [ContinuousConstSMul G X] [ContinuousConstSMul G Y]

/-- **The sign** `e(g, H, X)` (p. 172): for `K = gHg⁻¹` and the left translation `l_g : X^H → X^K`
it is the integer with `l_g^* z(K, X) = e(g, H, X) z(H, X)`. -/
def RepOrientation.sign (o : RepOrientation X d) (g : G) {H K : Subgroup G}
    (hK : mapConjSubgroup g H = K) {n : ℕ} (hH : d H = n + 1) (hK' : d K = n + 1) : ℤ :=
  coneDegree (o.gen H n hH) (o.gen K n hK') (conjTranslate X g hK : C(_, _))

/-- The sign `e(g, H, X)` is `1` or `-1`. -/
theorem RepOrientation.isUnit_sign (o : RepOrientation X d) (g : G) {H K : Subgroup G}
    (hK : mapConjSubgroup g H = K) {n : ℕ} (hH : d H = n + 1) (hK' : d K = n + 1) :
    IsUnit (o.sign g hK hH hK') :=
  isUnit_coneDegree _ _ (conjTranslate X g hK).toHomotopyEquiv

/-- **Definition II(10.15).** Orientations of `X` and `Y` are coherent if `e(g, H, X) = e(g, H, Y)`
for all pairs `(H, g)` with `n(H) > -1`. -/
def Coherent (oX : RepOrientation X d) (oY : RepOrientation Y d) : Prop :=
  ∀ (g : G) (H K : Subgroup G) (hK : mapConjSubgroup g H = K) (n : ℕ) (hH : d H = n + 1)
    (hK' : d K = n + 1), oX.sign g hK hH hK' = oY.sign g hK hH hK'

end Sign

/-! ### Degree functions -/

/-- **The degree function** `H ↦ d(f^H)` of a `G`-map `f : X → Y` between oriented homotopy
representations with the same dimension function, with the value one if `X^H` is empty (p. 173). -/
def degreeFunction (oX : RepOrientation X d) (oY : RepOrientation Y d) (f : GMap G X Y)
    (H : Subgroup G) : ℤ :=
  if h : d H = 0 then 1 else
    coneDegree (oX.gen H (d H - 1) (by omega)) (oY.gen H (d H - 1) (by omega))
      (fixedPointsMap f.1 f.2 H)

variable (oX : RepOrientation X d) (oY : RepOrientation Y d) (oZ : RepOrientation Z d)

/-- **Property II(10.17)(iii).** The degree is one at groups with empty fixed set. -/
theorem degreeFunction_of_eq_zero (f : GMap G X Y) {H : Subgroup G} (h : d H = 0) :
    degreeFunction oX oY f H = 1 := dite_eq_left h

/-- The value of the degree function at a group with nonempty fixed set. -/
theorem degreeFunction_eq (f : GMap G X Y) {H : Subgroup G} {n : ℕ} (h : d H = n + 1) :
    degreeFunction oX oY f H =
      coneDegree (oX.gen H n h) (oY.gen H n h) (fixedPointsMap f.1 f.2 H) := by
  obtain rfl : n = d H - 1 := by omega
  exact dite_eq_right (by omega)

/-- The degrees of the identity are one. -/
theorem degreeFunction_id (H : Subgroup G) :
    degreeFunction oX oX (GMap.id : GMap G X X) H = 1 := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · exact degreeFunction_of_eq_zero _ _ _ h
  · rw [degreeFunction_eq _ _ _ h]
    exact coneDegree_id _

/-- Degree functions are multiplicative. -/
theorem degreeFunction_comp (g : GMap G Y Z) (f : GMap G X Y) (H : Subgroup G) :
    degreeFunction oX oZ (g.comp f) H = degreeFunction oY oZ g H * degreeFunction oX oY f H := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ h,
      degreeFunction_of_eq_zero _ _ _ h, mul_one]
  · rw [degreeFunction_eq _ _ _ h, degreeFunction_eq _ _ _ h, degreeFunction_eq _ _ _ h,
      ← coneDegree_comp]
    rfl

/-- Degree functions are invariant under equivariant homotopies. -/
theorem degreeFunction_congr {f f' : GMap G X Y} (h : IsGHomotopic G f.1 f'.1) (H : Subgroup G) :
    degreeFunction oX oY f H = degreeFunction oX oY f' H := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with hd | hd
  · rw [degreeFunction_of_eq_zero _ _ _ hd, degreeFunction_of_eq_zero _ _ _ hd]
  · rw [degreeFunction_eq _ _ _ hd, degreeFunction_eq _ _ _ hd]
    exact coneDegree_homotopic _ _ (h.fixed H)

/-- **Property II(10.17)(i).** For coherent orientations the degrees at conjugate subgroups
agree. -/
theorem degreeFunction_conj [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    {oX : RepOrientation X d} {oY : RepOrientation Y d} (ho : Coherent oX oY) (f : GMap G X Y) (g : G)
    {H K : Subgroup G} (hK : mapConjSubgroup g H = K) (hd : d K = d H) :
    degreeFunction oX oY f K = degreeFunction oX oY f H := by
  rcases Nat.eq_zero_or_eq_succ_pred (d H) with h | h
  · rw [degreeFunction_of_eq_zero _ _ _ h, degreeFunction_of_eq_zero _ _ _ (hd.trans h)]
  · have hK' := hd.trans h
    rw [degreeFunction_eq _ _ _ h, degreeFunction_eq _ _ _ hK']
    have h1 : (fixedPointsMap f.1 f.2 K).comp (conjTranslate X g hK : C(_, _)) =
        (conjTranslate Y g hK : C(_, _)).comp (fixedPointsMap f.1 f.2 H) :=
      ContinuousMap.ext fun x => Subtype.ext (f.2 g x)
    have h2 := congrArg (coneDegree (oX.gen H _ h) (oY.gen K _ hK')) h1
    rw [coneDegree_comp _ (oX.gen K _ hK'), coneDegree_comp _ (oY.gen H _ h)] at h2
    have h3 := ho g H K hK _ h hK'
    have h4 := (oY.isUnit_sign g hK h hK').ne_zero
    unfold RepOrientation.sign at h3 h4
    rw [h3, mul_comm] at h2
    exact mul_left_cancel₀ h4 h2

section Geometric

variable [TopologicalSpace G] [DiscreteTopology G] [Finite G]

/-- If `H ≤ K` and `n(H) = n(K)`, the groups `Ĥ` and `K̂` agree. -/
theorem Geometric.dimHull_eq (h : Geometric X d) {H K : Subgroup G} (hle : H ≤ K)
    (hd : d H = d K) : dimHull d K = dimHull d H := by
  have h₁ := h.isGreatest_dimHull H
  have h₂ := h.isGreatest_dimHull K
  refine le_antisymm (h₁.2 ⟨hle.trans h₂.1.1, h₂.1.2.trans hd.symm⟩) (h₂.2 ⟨?_, h₁.1.2.trans hd⟩)
  exact h₁.2 ⟨hle, hd.symm⟩

/-- The generators of an orientation correspond under all inclusions `X^K ⊆ X^H` between fixed
sets of the same dimension. -/
theorem RepOrientation.coneDegree_fixedInclusion (h : Geometric X d) (o : RepOrientation X d)
    {H K : Subgroup G} (hle : H ≤ K) {n : ℕ} (hH : d H = n + 1) (hK : d K = n + 1) :
    coneDegree (o.gen K n hK) (o.gen H n hH) (fixedInclusion X hle) = 1 := by
  have hg := (h.isGreatest_dimHull K).1
  have hd := hg.2.trans hK
  have h₁ := o.compat K _ hg.1 n hK hd rfl
  have h₂ := o.compat H _ (hle.trans hg.1) n hH hd (h.dimHull_eq hle (hH.trans hK.symm))
  have h₃ : fixedInclusion X (hle.trans hg.1) =
      (fixedInclusion X hle).comp (fixedInclusion X hg.1) := rfl
  rw [h₃, coneDegree_comp _ (o.gen K n hK), h₁, mul_one] at h₂
  exact h₂

/-- **Property II(10.17)(ii).** The degrees at groups `H ≤ K` with `n(H) = n(K)` agree. -/
theorem degreeFunction_eq_of_le (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y)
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
      oX.coneDegree_fixedInclusion hX, oY.coneDegree_fixedInclusion hY, mul_one, one_mul] at h2

omit [Finite G] in
/-- **Property II(10.17)(iv).** If the fixed sets have dimension zero, the degree is one, zero or
minus one. -/
theorem degreeFunction_of_eq_one (hX : Geometric X d) (hY : Geometric Y d) (f : GMap G X Y)
    {H : Subgroup G} (hd : d H = 1) :
    degreeFunction oX oY f H = 1 ∨ degreeFunction oX oY f H = 0 ∨
      degreeFunction oX oY f H = -1 := by
  obtain ⟨⟨a⟩, h₁⟩ := hX.exists_equiv_bool hd
  obtain ⟨⟨b⟩, h₂⟩ := hY.exists_equiv_bool hd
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

/-! ### Existence of coherent orientations -/

omit [Finite G] in
/-- The dimension function of a homotopy representation takes the same value at conjugate
subgroups. -/
theorem Geometric.dim_mapConjSubgroup (h : Geometric X d) (g : G) (H : Subgroup G) :
    d (mapConjSubgroup g H) = d H := by
  have := h.continuous
  exact ((h.spheres H (isClosed_discrete _)).congr (h.spheres _ (isClosed_discrete _))
    (conjTranslate X g rfl).toHomotopyEquiv).symm

/-- The group `Ĥ` is compatible with conjugation. -/
theorem Geometric.mapConjSubgroup_dimHull (h : Geometric X d) (g : G) (H : Subgroup G) :
    mapConjSubgroup g (dimHull d H) = dimHull d (mapConjSubgroup g H) := by
  have key (g : G) (H : Subgroup G) :
      mapConjSubgroup g (dimHull d H) ≤ dimHull d (mapConjSubgroup g H) := by
    have hg := (h.isGreatest_dimHull H).1
    refine le_sSup ⟨Subgroup.map_mono hg.1, ?_⟩
    rw [h.dim_mapConjSubgroup, h.dim_mapConjSubgroup, hg.2]
  refine le_antisymm (key g H) ?_
  have h1 : mapConjSubgroup g (mapConjSubgroup g⁻¹ (dimHull d (mapConjSubgroup g H))) ≤
      mapConjSubgroup g (dimHull d (mapConjSubgroup g⁻¹ (mapConjSubgroup g H))) :=
    Subgroup.map_mono (key g⁻¹ (mapConjSubgroup g H))
  rwa [mapConjSubgroup_inv_mapConjSubgroup, mapConjSubgroup_mapConjSubgroup_inv] at h1

/-- Generators at the groups `H = Ĥ` determine an orientation. -/
theorem exists_repOrientation (h : Geometric X d)
    (r : ∀ (H : Subgroup G) (n : ℕ), d H = n + 1 → ConeOrientation (fixedPoints H X) (n + 1)) :
    ∃ o : RepOrientation X d, ∀ (H K : Subgroup G) (hle : H ≤ K) (n : ℕ) (hH : d H = n + 1)
      (hK : d K = n + 1), K = dimHull d H →
        coneDegree (r K n hK) (o.gen H n hH) (fixedInclusion X hle) = 1 := by
  have hg (H : Subgroup G) := (h.isGreatest_dimHull H).1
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
  have h₂ := key H _ (hle.trans (hg K).1) n hH hK' (h.dimHull_eq hle (hH.trans hK.symm))
  have h₃ : fixedInclusion X (hle.trans (hg K).1) =
      (fixedInclusion X hle).comp (fixedInclusion X (hg K).1) := rfl
  rwa [h₃, coneDegree_comp _ (gen K n hK), h₁, mul_one] at h₂

omit [TopologicalSpace G] [DiscreteTopology G] [Finite G] in
/-- For orientations transported from one subgroup `R` to conjugates `H` and `K`, the sign of a
translation `X^H → X^K` is the value of the orientation behaviour at the corresponding element of
`WR`. -/
theorem coneDegree_conjTranslate [ContinuousConstSMul G X] {R H K : Subgroup G} {n : ℕ}
    (hR : HasIndex (fixedPoints R X) n) (a : ConeOrientation (fixedPoints R X) n)
    (b : ConeOrientation (fixedPoints H X) n) (c : ConeOrientation (fixedPoints K X) n) {x y g : G}
    (hx : mapConjSubgroup x R = H) (hy : mapConjSubgroup y R = K) (hg : mapConjSubgroup g H = K)
    (hb : coneDegree a b (conjTranslate X x hx : C(_, _)) = 1)
    (hc : coneDegree a c (conjTranslate X y hy : C(_, _)) = 1)
    (k : Subgroup.normalizer (R : Set G)) (hk : (k : G) = y⁻¹ * g * x) :
    coneDegree b c (conjTranslate X g hg : C(_, _)) = orientationBehaviour X R n k := by
  have h : (conjTranslate X g hg : C(fixedPoints H X, fixedPoints K X)).comp
        (conjTranslate X x hx : C(fixedPoints R X, fixedPoints H X)) =
      (conjTranslate X y hy : C(fixedPoints R X, fixedPoints K X)).comp
        (weylTranslate X R k) := by
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    change g • x • (z : X) = y • (k : G) • (z : X)
    rw [hk, mul_smul, mul_smul, smul_inv_smul]
  have h' := congrArg (coneDegree a c) h
  rwa [coneDegree_comp a b c, coneDegree_comp a a c, hb, hc, mul_one, one_mul,
    coneDegree_self hR, ← coe_orientationBehaviour] at h'

/-- **Lemma II(10.16)(ii)**, relative to (i). If two homotopy representations with the same
dimension function have the same orientation behaviour, they possess coherent orientations. -/
theorem exists_coherent [ContinuousConstSMul G X] [ContinuousConstSMul G Y] (hX : Geometric X d)
    (hY : Geometric Y d) (he : ∀ (H : Subgroup G) (n : ℕ), d H = n + 1 →
      orientationBehaviour X H (n + 1) = orientationBehaviour Y H (n + 1)) :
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
      (hZ : Geometric Z d) : ∃ (o : RepOrientation Z d) , ∀ (g : G) (H K : Subgroup G)
      (hK : mapConjSubgroup g H = K) (n : ℕ) (hH : d H = n + 1) (hK' : d K = n + 1)
      (k : Subgroup.normalizer (R (dimHull d H) : Set G)),
      (k : G) = (c (dimHull d K))⁻¹ * g * c (dimHull d H) →
      o.sign g hK hH hK' = orientationBehaviour Z (R (dimHull d H)) (n + 1) k := by
    have hi (H : Subgroup G) (n : ℕ) (hn : d H = n + 1) :
        HasIndex (fixedPoints H Z) (n + 1) := hn ▸ hZ.spheres H (isClosed_discrete _)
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
    obtain ⟨o, ho⟩ := exists_repOrientation hZ r
    refine ⟨o, ?_⟩
    rintro g H _ rfl n hH hK' k hk
    have gH := (hZ.isGreatest_dimHull H).1
    have gK := (hZ.isGreatest_dimHull (mapConjSubgroup g H)).1
    have hH' := gH.2.trans hH
    have hK'' := gK.2.trans hK'
    have hg := hZ.mapConjSubgroup_dimHull g H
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
  have hk : (c (dimHull d K))⁻¹ * g * c (dimHull d H) ∈
      Subgroup.normalizer (R (dimHull d H) : Set G) := by
    have h1 : mapConjSubgroup ((c (dimHull d K))⁻¹ * g * c (dimHull d H)) (R (dimHull d H)) =
        R (dimHull d H) := by
      have h2 (L : Subgroup G) : mapConjSubgroup (c L)⁻¹ L = R L := by
        have h3 := congrArg (mapConjSubgroup (c L)⁻¹) (hc L)
        rwa [mapConjSubgroup_inv_mapConjSubgroup, eq_comm] at h3
      rw [mapConjSubgroup_mul, hc, mapConjSubgroup_mul, hX.mapConjSubgroup_dimHull, hK, h2,
        ← hK, ← hX.mapConjSubgroup_dimHull, hRe]
    rw [Subgroup.mem_normalizer_iff'']
    intro x
    exact (mem_conj_iff h1 x)
  rw [hoX g H K hK n hH hK' ⟨_, hk⟩ rfl, hoY g H K hK n hH hK' ⟨_, hk⟩ rfl,
    he _ n (((hR _).trans (hX.isGreatest_dimHull H).1.2).trans hH)]

omit [Finite G] in
/-- Coherently oriented homotopy representations have the same orientation behaviour. -/
theorem Coherent.orientationBehaviour_eq [ContinuousConstSMul G X] [ContinuousConstSMul G Y]
    (hX : Geometric X d) (hY : Geometric Y d) {oX : RepOrientation X d} {oY : RepOrientation Y d}
    (ho : Coherent oX oY) {H : Subgroup G} {n : ℕ} (hn : d H = n + 1) :
    orientationBehaviour X H (n + 1) = orientationBehaviour Y H (n + 1) := by
  refine MonoidHom.ext fun w => Units.ext ?_
  induction w using QuotientGroup.induction_on with | H k =>
  have hk : mapConjSubgroup (k : G) H = H := by
    ext x
    rw [mem_conj_iff rfl, ← Subgroup.mem_normalizer_iff''.mp k.2 x]
  have h := ho k H H hk n hn hn
  have hs {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousConstSMul G Z]
      (hZ : Geometric Z d) (o : RepOrientation Z d) :
      o.sign (k : G) hk hn hn = orientationBehaviour Z H (n + 1) k := by
    rw [coe_orientationBehaviour,
      ← coneDegree_self (hn ▸ hZ.spheres H (isClosed_discrete _)) (o.gen H n hn)]
    rfl
  rwa [hs hX, hs hY] at h

end Geometric

end HomotopyRep

end TopComb
