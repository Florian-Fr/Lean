module

public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.DegreeCongruences
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.Injectivity
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.TorusDegrees

/-!
# Degrees of maps between homotopy representations

Let `G` be a compact Lie group. The theorems on the degrees of `G`-maps between spaces with cell
models are extended to all spaces of the same `G`-homotopy types. These are the spaces with
`TopComb.HomotopyRep.HasCellModel G X d`; the homotopy representations, the unit spheres of the
representations and the joins of such spaces belong to them. The statements are (10.18)–(10.27) and
Exercises 6 and 7 of T. tom Dieck, *Transformation Groups*, Chapter II, Section 10.

* `TopComb.HomotopyRep.HasCellModel.exists_modelMaps`: the maps to and from the model;
* `TopComb.HomotopyRep.HasCellModel.associated_degreeFunction_of_isTorusExtension`,
  `TopComb.HomotopyRep.HasCellModel.isCoprime_degreeFunction_iff`,
  `TopComb.HomotopyRep.HasCellModel.exists_isCoprime_degreeFunction`,
  `TopComb.HomotopyRep.HasCellModel.exists_inverse_modEq`,
  `TopComb.HomotopyRep.HasCellModel.exists_ghost_eq_degreeFunction`,
  `TopComb.HomotopyRep.HasCellModel.liePicardClass_eq`: the theorems;
* `TopComb.HomotopyRep.lieDegreeInvariant_eq_of_hasCellModel`: the values of `D`;
* `TopComb.HomotopyRep.lieDegreeInvariant_eq_zero_iff`: the kernel of `D` if the unit spheres of the
  representations are not supposed to belong to the category.
-/

@[expose] public section

noncomputable section

open Set MulAction
open TopComb.HomotopySphere TopComb.ConeCohomology

namespace TopComb.HomotopyRep

/-- Homotopy representations have cell models. -/
theorem Geometric.hasCellModel {G X : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace X] [MulAction G X] [IsTopologicalGroup G]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G) {d : Subgroup G → ℕ} (h : Geometric X d) :
    HasCellModel G X (closureDim d) := ⟨X, _, _, .refl _ _, ⟨h.cellModel hG⟩⟩

variable {G : Type} [Group G] [TopologicalSpace G] {X Y : Type} [TopologicalSpace X]
  [MulAction G X] [TopologicalSpace Y] [MulAction G Y] {d : Subgroup G → ℕ}

omit [TopologicalSpace G] in
/-- The degrees of two `G`-maps `φ : X → T` and `ψ : T → X` with `ψ φ ≃ id` are inverse to each
other. -/
theorem degreeFunction_mul_eq_one {T : Type} [TopologicalSpace T] [MulAction G T]
    (oX : RepOrientation X d) (oT : RepOrientation T d) (φ : GMap G X T) (ψ : GMap G T X)
    (h : IsGHomotopic G (ψ.comp φ).1 (GMap.id : GMap G X X).1) (H : Subgroup G) :
    degreeFunction oT oX ψ H * degreeFunction oX oT φ H = 1 := by
  rw [← degreeFunction_comp, degreeFunction_congr oX oX h, degreeFunction_id]

variable [CompactSpace G] (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)

include hG

/-- Spaces with cell models up to homotopy have orientations. -/
theorem HasCellModel.nonempty_repOrientation (hX : HasCellModel G X d) :
    Nonempty (RepOrientation X d) := by
  have := hG.isTopologicalGroup
  obtain ⟨T, _, _, ⟨φ, ψ, h1, h2⟩, ⟨M⟩⟩ := hX
  obtain ⟨oT⟩ := M.spherical.nonempty_repOrientation hG
  let e (H : Subgroup G) : ContinuousMap.HomotopyEquiv (fixedPoints H T) (fixedPoints H X) :=
    ⟨fixedPointsMap ψ.1 ψ.2 H, fixedPointsMap φ.1 φ.2 H,
      IsGHomotopic.fixed (f := φ.comp ψ) (f' := GMap.id) h2 H,
      IsGHomotopic.fixed (f := ψ.comp φ) (f' := GMap.id) h1 H⟩
  have he (H : Subgroup G) (n : ℕ) (h : d H = n + 1) :
      coneDegree ((oT.gen H n h).push (e H)) (oT.gen H n h) (e H).invFun = 1 := by
    have h3 := coneDegree_comp (oT.gen H n h) ((oT.gen H n h).push (e H)) (oT.gen H n h)
      (e H).invFun (e H).toFun
    rw [coneDegree_homotopic _ _ (e H).left_inv, coneDegree_id,
      (oT.gen H n h).coneDegree_push (e H), mul_one] at h3
    exact h3.symm
  refine ⟨⟨fun H n h => (oT.gen H n h).push (e H), fun H K hle n hH hK hd => ?_⟩⟩
  have h4 : (fixedInclusion X hle).Homotopic
      ((e H).toFun.comp ((fixedInclusion T hle).comp (e K).invFun)) := by
    have h5 := (e H).right_inv.symm.comp (.refl (fixedInclusion X hle))
    exact h5
  rw [coneDegree_homotopic _ _ h4, coneDegree_comp _ (oT.gen H n hH) _,
    coneDegree_comp _ (oT.gen K n hK) _, he, oT.compat H K hle n hH hK hd,
    (oT.gen H n hH).coneDegree_push (e H), mul_one, mul_one]

/-- **The maps to and from the model.** A space `X` with a cell model up to homotopy has `G`-maps
`φ : X → T` and `ψ : T → X`, where `T` has a cell model, such that the degrees of `φ^H` and `ψ^H`
are inverse to each other. -/
theorem HasCellModel.exists_modelMaps (hX : HasCellModel G X d) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T) (_ : CellModel G T d)
      (oT : RepOrientation T d) (φ : GMap G X T) (ψ : GMap G T X),
      ∀ (oX : RepOrientation X d) (H : Subgroup G),
        degreeFunction oT oX ψ H * degreeFunction oX oT φ H = 1 := by
  have := hG.isTopologicalGroup
  obtain ⟨T, _, _, ⟨φ, ψ, h1, h2⟩, ⟨M⟩⟩ := hX
  obtain ⟨oT⟩ := M.spherical.nonempty_repOrientation hG
  exact ⟨T, _, _, M, oT, φ, ψ, fun oX H => degreeFunction_mul_eq_one oX oT φ ψ h1 H⟩

/-- **Degrees and extensions by tori** (T. tom Dieck, *Transformation Groups*, II (10.18)) for
spaces with cell models up to homotopy: the degrees of `f^K` and `f^L` agree up to sign if `K ⊴ L`,
`L/K` is a torus and `WL` is finite. -/
theorem HasCellModel.associated_degreeFunction_of_isTorusExtension (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d)
    (f : GMap G X Y) {K L : Subgroup G} (hK : IsClosed (K : Set G)) (hL : IsClosed (L : Set G))
    (h : IsTorusExtension K L) (hW : Finite (NormalizerQuotient L)) :
    Associated (degreeFunction oX oY f K) (degreeFunction oX oY f L) := by
  obtain ⟨T, _, _, M, oT, φ, ψ, h1⟩ := hX.exists_modelMaps hG
  obtain ⟨T', _, _, M', oT', φ', ψ', h1'⟩ := hY.exists_modelMaps hG
  have key (H : Subgroup G) : Associated (degreeFunction oX oY f H)
      (degreeFunction oT oT' (φ'.comp (f.comp ψ)) H) := by
    rw [degreeFunction_comp oT oY oT', degreeFunction_comp oT oX oY]
    exact ((associated_mul_unit_right _ _ (.of_mul_eq_one _ (h1 oX H))).trans
      (associated_unit_mul_right _ _ (.of_mul_eq_one_right _ (h1' oY H))))
  exact (key K).trans ((M.associated_degreeFunction_of_isTorusExtension hG M' oT oT' _
    hK hL h hW).trans (key L).symm)

/-- **Degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.19)): the degrees
`d(f^H)` at all closed subgroups are prime to `c` if this is so for finite `WH`. -/
theorem HasCellModel.isCoprime_degreeFunction_iff (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d)
    (f : GMap G X Y) (c : ℤ) :
    (∀ H : Subgroup G, IsClosed (H : Set G) → IsCoprime (degreeFunction oX oY f H) c) ↔
    ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oX oY f H) c := by
  have := hG.isTopologicalGroup
  have := hG.t2Space
  refine ⟨fun h H hH _ => h H hH, fun h H hH => ?_⟩
  obtain ⟨L, hL, hW⟩ := exists_isTorusExtension_finite hG ⟨H, hH⟩
  exact (h _ L.isClosed hW).of_isCoprime_of_dvd_left
    (hX.associated_degreeFunction_of_isTorusExtension hG hY oX oY f hH L.isClosed hL hW).dvd

/-- **Degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.19)) in terms of the
isotropy groups: if the fixed sets of `X` have the dimensions of the spheres, it suffices to
consider the isotropy groups `H` of `X` with finite `WH`. -/
theorem HasCellModel.isCoprime_degreeFunction_iff_stabilizer (hX : HasCellModel G X d)
    (hXs : SphericalSpace X d) (hY : HasCellModel G Y d) (oX : RepOrientation X d)
    (oY : RepOrientation Y d) (f : GMap G X Y) (c : ℤ) :
    (∀ H : Subgroup G, IsClosed (H : Set G) → IsCoprime (degreeFunction oX oY f H) c) ↔
    ∀ x : X, Finite (NormalizerQuotient (stabilizer G x)) →
      IsCoprime (degreeFunction oX oY f (stabilizer G x)) c := by
  have := hG.isTopologicalGroup
  obtain ⟨T', _, _, M', oT', φ, ψ, h1⟩ := hY.exists_modelMaps hG
  have hu (H : Subgroup G) : Associated (degreeFunction oX oY f H)
      (degreeFunction oX oT' (φ.comp f) H) := by
    rw [degreeFunction_comp oX oY oT']
    exact associated_unit_mul_right _ _ (.of_mul_eq_one_right _ (h1 oY H))
  refine ⟨fun h x _ => h _ (hXs.isClosed_stabilizer x), fun h => ?_⟩
  refine (hX.isCoprime_degreeFunction_iff hG hY oX oY f c).mpr
    fun H hH hW => ?_
  refine hXs.forall_of_stabilizers hG (P := fun H => IsCoprime (degreeFunction oX oY f H) c)
    (fun K hd => ?_) (fun K hK hW hQ => ?_) hH hW fun x _ => h x
  · rw [degreeFunction_of_eq_zero _ _ _ hd]
    exact isCoprime_one_left
  · have h3 := (hXs.isGreatest_dimHull hG K).1
    have h4 := hXs.degreeFunction_eq_of_le hG M'.spherical oX oT' (φ.comp f) h3.1 h3.2.symm
    exact hQ.of_isCoprime_of_dvd_left ((hu K).trans ((Associated.of_eq h4).trans (hu _).symm)).dvd

/-- **Maps with degrees prime to `c`** (T. tom Dieck, *Transformation Groups*, II (10.20)) for
spaces with cell models up to homotopy. -/
theorem HasCellModel.exists_isCoprime_degreeFunction (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) (oX : RepOrientation X d) (oY : RepOrientation Y d) {c : ℕ}
    (hc : c ≠ 0) : ∃ f : GMap G X Y, ∀ H : Subgroup G, IsClosed (H : Set G) →
      IsCoprime (degreeFunction oX oY f H) (c : ℤ) := by
  obtain ⟨T, _, _, M, oT, φ, ψ, h1⟩ := hX.exists_modelMaps hG
  obtain ⟨T', _, _, M', oT', φ', ψ', h1'⟩ := hY.exists_modelMaps hG
  obtain ⟨f, hf⟩ := M.exists_isCoprime_degreeFunction_all hG M' oT oT' hc
  refine ⟨ψ'.comp (f.comp φ), fun H hH => ?_⟩
  rw [degreeFunction_comp oX oT' oY, degreeFunction_comp oX oT oT']
  have hu {x : ℤ} (hx : IsUnit x) : IsCoprime x (c : ℤ) := isCoprime_of_isUnit hx
  exact (hu (.of_mul_eq_one _ (h1' oY H))).mul_left ((hf H hH).mul_left
    (hu (.of_mul_eq_one_right _ (h1 oX H))))

/-- **Inverses modulo `c`** (T. tom Dieck, *Transformation Groups*, II (10.21), (10.22)) for spaces
with cell models up to homotopy: a `G`-map `f : X → Y` with degrees prime to `c ≠ 0` has a `G`-map
`h : Y → X` with `d(f^H) d(h^H) ≡ 1 mod c` for all closed subgroups `H`. -/
theorem HasCellModel.exists_inverse_modEq (hX : HasCellModel G X d) (hY : HasCellModel G Y d)
    (oX : RepOrientation X d) (oY : RepOrientation Y d) {c : ℕ} (hc : c ≠ 0) (f : GMap G X Y)
    (hf : ∀ H : Subgroup G, IsClosed (H : Set G) → Finite (NormalizerQuotient H) →
      IsCoprime (degreeFunction oX oY f H) (c : ℤ)) :
    ∃ h : GMap G Y X, ∀ H : Subgroup G, IsClosed (H : Set G) →
      degreeFunction oX oY f H * degreeFunction oY oX h H ≡ 1 [ZMOD c] := by
  obtain ⟨T, _, _, M, oT, φ, ψ, h1⟩ := hX.exists_modelMaps hG
  obtain ⟨T', _, _, M', oT', φ', ψ', h1'⟩ := hY.exists_modelMaps hG
  have hu {x : ℤ} (hx : IsUnit x) : IsCoprime x (c : ℤ) := isCoprime_of_isUnit hx
  have hF (H : Subgroup G) : degreeFunction oT oT' (φ'.comp (f.comp ψ)) H =
      degreeFunction oY oT' φ' H * (degreeFunction oX oY f H * degreeFunction oT oX ψ H) := by
    rw [degreeFunction_comp oT oY oT', degreeFunction_comp oT oX oY]
  obtain ⟨g, hg⟩ := M.exists_inverse_modEq_all hG M' oT oT' hc (φ'.comp (f.comp ψ))
    fun H hH hW => hF H ▸ (hu (.of_mul_eq_one_right _ (h1' oY H))).mul_left
      ((hf H hH hW).mul_left (hu (.of_mul_eq_one _ (h1 oX H))))
  refine ⟨ψ.comp (g.comp φ'), fun H hH => ?_⟩
  have h3 := hg H hH
  rw [hF] at h3
  rw [degreeFunction_comp oY oT oX, degreeFunction_comp oY oT' oT]
  refine (congrArg (· % (c : ℤ)) ?_).trans h3
  ring

/-- A self-map of `X` corresponds to a self-map of the model with the same degrees. -/
theorem HasCellModel.exists_selfMap (hX : HasCellModel G X d) (oX : RepOrientation X d)
    (f : GMap G X X) : ∃ (T : Type) (_ : TopologicalSpace T) (_ : MulAction G T)
      (_ : CellModel G T d) (oT : RepOrientation T d) (F : GMap G T T),
        ∀ H, degreeFunction oX oX f H = degreeFunction oT oT F H := by
  obtain ⟨T, _, _, M, oT, φ, ψ, h1⟩ := hX.exists_modelMaps hG
  refine ⟨T, _, _, M, oT, φ.comp (f.comp ψ), fun H => ?_⟩
  rw [degreeFunction_comp oT oX oT, degreeFunction_comp oT oX oX]
  linear_combination -degreeFunction oX oX f H * h1 oX H

/-- **Degrees of self-maps and extensions by tori** for spaces with cell models up to homotopy: the
degrees of `f^K` and `f^L` are equal if `K ⊴ L` and `L/K` is a torus. -/
theorem HasCellModel.degreeFunction_eq_of_isTorusExtension (hX : HasCellModel G X d)
    (oX : RepOrientation X d) (f : GMap G X X) {K L : Subgroup G} (hL : IsClosed (L : Set G))
    (h : IsTorusExtension K L) : degreeFunction oX oX f K = degreeFunction oX oX f L := by
  obtain ⟨T, _, _, M, oT, F, hF⟩ := hX.exists_selfMap hG oX f
  rw [hF, hF, degreeFunction_self M.spheres, degreeFunction_self M.spheres,
    M.selfDegree_eq_of_isTorusExtension hG F hL h]

omit hG in
/-- **Exercise II (10.28), 6** (T. tom Dieck, *Transformation Groups*) for spaces with cell models
up to homotopy: the degree function of a self-map is the function given by an element of the
Burnside ring `A(G)`. -/
theorem HasCellModel.exists_ghost_eq_degreeFunction [IsTopologicalGroup G] [T2Space G]
    [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] (hX : HasCellModel G X d)
    (oX : RepOrientation X d) (f : GMap G X X) : ∃ a : LieBurnsideRing G,
      ∀ (K : SubgroupSpace G) (hK : SubgroupClassSpace.mk K ∈ finiteWeylClasses G),
        LieBurnsideRing.ghost G a ⟨.mk K, hK⟩ = degreeFunction oX oX f K.toSubgroup := by
  obtain ⟨T, _, _, M, oT, F, hF⟩ := hX.exists_selfMap hG.out oX f
  have := M.spherical.continuous
  obtain ⟨a, ha⟩ := M.degreeLocallyConstant_mem_range_ghost oT F
  exact ⟨a, fun K hK => (congrArg (fun z : ClassFunctionRing G => z ⟨.mk K, hK⟩) ha).trans
    (hF _).symm⟩

/-- **Display II (10.23)** (T. tom Dieck, *Transformation Groups*) for spaces with cell models up to
homotopy: `d(f^K) ≡ ∑ a(H, K) z(H) mod |WK|` for every function `z` on `φ(G)` with the values
`z(H) = d(f^H)`. The numbers `a(H, K)` do not depend on `X` and `f`. -/
theorem HasCellModel.degreeFunction_modEq_finsum [IsTopologicalGroup G] (hX : HasCellModel G X d)
    (oX : RepOrientation X d) (f : GMap G X X) (K : SubgroupSpace G)
    (hK : Finite (NormalizerQuotient K.toSubgroup)) {z : finiteWeylClasses G → ℤ}
    (hz : ∀ (H : SubgroupSpace G) (hH : SubgroupClassSpace.mk H ∈ finiteWeylClasses G),
      z ⟨.mk H, hH⟩ = degreeFunction oX oX f H.toSubgroup) :
    degreeFunction oX oX f K.toSubgroup ≡ ∑ᶠ c, largerClassCoeff K c * z c
      [ZMOD Nat.card (NormalizerQuotient K.toSubgroup)] := by
  obtain ⟨T, _, _, M, oT, F, hF⟩ := hX.exists_selfMap hG oX f
  have := M.spherical.continuous
  have h1 := M.degreeFunction_modEq_finsum hG oT F K hK
  rw [← hF] at h1
  refine h1.trans (congrArg (· % _) (finsum_congr fun ⟨c, hc⟩ => congrArg _ ?_))
  induction c using SubgroupClassSpace.ind with | h H =>
  exact ((hF _).symm.trans (hz H hc).symm)

/-! ### The homomorphism `D` -/

omit hG

section Invariant

variable [IsTopologicalGroup G] [T2Space G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

omit [T2Space G] in
/-- `G`-maps `X → Y` correspond to `G`-maps between the models with the same degree functions up to
signs. -/
theorem HasCellModel.exists_models (hX : HasCellModel G X d) (hY : HasCellModel G Y d) :
    ∃ (T T' : Type) (_ : TopologicalSpace T) (_ : TopologicalSpace T') (_ : MulAction G T)
      (_ : MulAction G T') (_ : CellModel G T d) (_ : CellModel G T' d)
      (F : GMap G X Y → GMap G T T'), GHomotopyEquivalent G X T ∧ GHomotopyEquivalent G Y T' ∧
        ∀ (f : GMap G X Y) (c : ClassFunctionRing G),
          HasLieDegrees d f c ↔ HasLieDegrees d (F f) c := by
  obtain ⟨oX⟩ := hX.nonempty_repOrientation hG.out
  obtain ⟨oY⟩ := hY.nonempty_repOrientation hG.out
  obtain ⟨T, _, _, ⟨φ, ψ, h1, h2⟩, ⟨M⟩⟩ := hX
  obtain ⟨T', _, _, ⟨φ', ψ', h1', h2'⟩, ⟨M'⟩⟩ := hY
  obtain ⟨oT⟩ := M.spherical.nonempty_repOrientation hG.out
  obtain ⟨oT'⟩ := M'.spherical.nonempty_repOrientation hG.out
  have key (f : GMap G X Y) (H : Subgroup G) : Associated (degreeFunction oX oY f H)
      (degreeFunction oT oT' (φ'.comp (f.comp ψ)) H) := by
    rw [degreeFunction_comp oT oY oT', degreeFunction_comp oT oX oY]
    exact ((associated_mul_unit_right _ _
      (.of_mul_eq_one _ (degreeFunction_mul_eq_one oX oT φ ψ h1 H))).trans
        (associated_unit_mul_right _ _
          (.of_mul_eq_one_right _ (degreeFunction_mul_eq_one oY oT' φ' ψ' h1' H))))
  exact ⟨T, T', _, _, _, _, M, M', fun f => φ'.comp (f.comp ψ), ⟨φ, ψ, h1, h2⟩, ⟨φ', ψ', h1', h2'⟩,
    fun f c => ⟨fun h => .of_orientation oT oT' fun K hK => (h oX oY K hK).trans (key f _),
      fun h => .of_orientation oX oY fun K hK => (h oT oT' K hK).trans (key f _).symm⟩⟩

omit [T2Space G] in
/-- Every `G`-map between spaces with cell models up to homotopy and the same dimension function has
a degree function in `C(G)`. -/
theorem HasCellModel.exists_hasLieDegrees (hX : HasCellModel G X d) (hY : HasCellModel G Y d)
    (f : GMap G X Y) : ∃ c : ClassFunctionRing G, HasLieDegrees d f c := by
  obtain ⟨T, T', _, _, _, _, M, M', F, -, -, hF⟩ := hX.exists_models hY
  obtain ⟨c, hc⟩ := HomotopyRep.exists_hasLieDegrees M.spherical M'.spherical (F f)
  exact ⟨c, (hF f c).mpr hc⟩

omit [T2Space G] in
/-- There are `G`-maps `X → Y` with degrees prime to `o(G)`. -/
theorem HasCellModel.exists_hasLieDegrees_isCoprime (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) : ∃ (f : GMap G X Y) (c : ClassFunctionRing G), HasLieDegrees d f c ∧
      ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ) := by
  obtain ⟨oX⟩ := hX.nonempty_repOrientation hG.out
  obtain ⟨oY⟩ := hY.nonempty_repOrientation hG.out
  obtain ⟨f, hf⟩ := hX.exists_isCoprime_degreeFunction hG.out hY oX oY
    (LieBurnsideRing.weylExponent_ne_zero G)
  obtain ⟨c, hc⟩ := hX.exists_hasLieDegrees hY f
  refine ⟨f, c, hc, fun ⟨x, hx⟩ => ?_⟩
  induction x using SubgroupClassSpace.ind with | h K =>
  exact (hf _ K.isClosed).of_isCoprime_of_dvd_left (hc oX oY K hx).dvd

/-- **Exercise II (10.28), 7** (T. tom Dieck, *Transformation Groups*) for spaces with cell models
up to homotopy: two `G`-maps `X → Y` with degrees prime to `o(G)` have the same class in
`Pic(G)`. -/
theorem HasCellModel.liePicardClass_eq (hX : HasCellModel G X d) (hY : HasCellModel G Y d)
    {f f' : GMap G X Y} {c c' : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hf' : HasLieDegrees d f' c')
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (hc' : ∀ x, IsCoprime (c' x) (LieBurnsideRing.weylExponent G : ℤ)) :
    liePicardClass c hc = liePicardClass c' hc' := by
  obtain ⟨T, T', _, _, _, _, M, M', F, -, -, hF⟩ := hX.exists_models hY
  exact ((hF f c).mp hf).liePicardClass_eq M M' ((hF f' c').mp hf') hc hc'

/-- **The proof of II (10.27)** (T. tom Dieck, *Transformation Groups*) for spaces with cell models
up to homotopy: if the degree function of a `G`-map `X → Y` with degrees prime to `o(G)` represents
`1` in `Pic(G)`, then `X * S(V)` and `Y * S(V)` are `G`-homotopy equivalent for a representation `V`
of `G`. -/
theorem HasCellModel.exists_linear_join (hX : HasCellModel G X d) (hY : HasCellModel G Y d)
    {f : GMap G X Y} {c : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ))
    (h1 : liePicardClass c hc = 1) : ∃ W : GSpaceCat.{0} G, GHType.mk (G := G) W ∈ linearTypes G ∧
      GHomotopyEquivalent G (PairJoin X W) (PairJoin Y W) := by
  obtain ⟨T, T', _, _, _, _, M, M', F, e, e', hF⟩ := hX.exists_models hY
  have := M.spherical.continuous
  have := M'.spherical.continuous
  obtain ⟨W, hW, h⟩ := HasLieDegrees.exists_linear_join (T := ⟨T⟩) (T' := ⟨T'⟩) M M'
    ((hF f c).mp hf) hc h1
  exact ⟨W, hW, (PairJoin.gHomotopyEquivalent e (.refl _ _)).trans (h.trans
    (PairJoin.gHomotopyEquivalent e' (.refl _ _)).symm)⟩

variable {A : AddSubmonoid (GHType.{0} G)} (hA : A ≤ cellModelTypes hG.out)

/-- The difference `[X] - [Y]` of the types of two spaces with cell models up to homotopy has
the class in `Pic(G)` of the degree function of any `G`-map `f : X → Y` with degrees prime to
`o(G)`. -/
theorem HasLieDegrees.isLieDegreeClass {X Y : GSpaceCat.{0} G} (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) (hXA : GHType.mk (G := G) X ∈ A) (hYA : GHType.mk (G := G) Y ∈ A)
    {f : GMap G X Y} {c : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ)) :
    IsLieDegreeClass A (RepGroup.of ⟨_, hXA⟩ - RepGroup.of ⟨_, hYA⟩) (liePicardClass c hc) := by
  obtain ⟨T, T', _, _, _, _, M, M', F, e, e', hF⟩ := hX.exists_models hY
  have := M.spherical.continuous
  have := M'.spherical.continuous
  let S : GSpaceCat.{0} G := ⟨T⟩
  let S' : GSpaceCat.{0} G := ⟨T'⟩
  have h1 : GHType.mk (G := G) X = GHType.mk (G := G) S := GHType.mk_eq_mk.mpr e
  have h2 : GHType.mk (G := G) Y = GHType.mk (G := G) S' := GHType.mk_eq_mk.mpr e'
  exact ⟨S, S', d, ⟨M⟩, ⟨M'⟩, h1 ▸ hXA, h2 ▸ hYA, F f, c, hc,
    congrArg₂ (fun a b => RepGroup.of a - RepGroup.of b) (Subtype.ext h1) (Subtype.ext h2),
    (hF f c).mp hf, rfl⟩

omit [CompactSpace G] [IsTopologicalGroup G] [T2Space G] hG in
/-- The dimension function of a space with a cell model up to homotopy. -/
theorem HasCellModel.hasDimensions (hX : HasCellModel G X d) : HasDimensions X d := by
  obtain ⟨T, _, _, e, ⟨M⟩⟩ := hX
  exact e.hasDimensions M.spherical.hasDimensions

omit [T2Space G] hG in
/-- Differences of types with the same dimension function belong to `v^∞(G)`. -/
theorem HasCellModel.sub_mem_ker_classDim (hA' : A ≤ continuousTypes G) {X Y : GSpaceCat.{0} G}
    (hX : HasCellModel G X d) (hY : HasCellModel G Y d) (hXA : GHType.mk (G := G) X ∈ A)
    (hYA : GHType.mk (G := G) Y ∈ A) :
    RepGroup.of ⟨_, hXA⟩ - RepGroup.of ⟨_, hYA⟩ ∈ (classDim hA').ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  refine ContinuousMap.ext fun x => ?_
  induction x using SubgroupClassSpace.ind with | h K =>
  rw [classDim_of hA' hXA hX.hasDimensions, classDim_of hA' hYA hY.hasDimensions]

/-- **The values of the homomorphism `D : v^∞(G) → Pic(G)`** (T. tom Dieck, *Transformation Groups*,
II (10.26)): `D([X] - [Y])` is the class of the degree function of any `G`-map `f : X → Y` with
degrees prime to `o(G)`. -/
theorem lieDegreeInvariant_eq_of_hasCellModel {X Y : GSpaceCat.{0} G} (hX : HasCellModel G X d)
    (hY : HasCellModel G Y d) (hXA : GHType.mk (G := G) X ∈ A) (hYA : GHType.mk (G := G) Y ∈ A)
    {f : GMap G X Y} {c : ClassFunctionRing G} (hf : HasLieDegrees d f c)
    (hc : ∀ x, IsCoprime (c x) (LieBurnsideRing.weylExponent G : ℤ)) :
    (lieDegreeInvariant hA ⟨_, hX.sub_mem_ker_classDim
      (hA.trans (cellModelTypes_le_continuousTypes hG.out)) hY hXA hYA⟩).toMul =
        liePicardClass c hc :=
  (lieDegreeInvariant_eq_iff hA _ _).mpr (hf.isLieDegreeClass hX hY hXA hYA hc)

/-- An inclusion of monoids `A ≤ B` does not change the classes in `Pic(G)`. -/
theorem IsLieDegreeClass.map {B : AddSubmonoid (GHType.{0} G)} (h : A ≤ B) {x : RepGroup A}
    {p : LiePicardGroup G} (hx : IsLieDegreeClass A x p) :
    IsLieDegreeClass B (RepGroup.map h x) p := by
  obtain ⟨T, T', d, hM, hM', hT, hT', f, c, hc, rfl, hf, hp⟩ := hx
  refine ⟨T, T', d, hM, hM', h hT, h hT', f, c, hc, ?_, hf, hp⟩
  rw [map_sub, RepGroup.map_of, RepGroup.map_of]
  rfl

/-- **The kernel of `D` for an arbitrary monoid `A`** of types of spaces with cell models: `D(x)` is
trivial if and only if `x` becomes zero in the group of the monoid which is generated by `A` and the
types of the unit spheres of the representations. -/
theorem lieDegreeInvariant_eq_zero_iff
    (x : (classDim (hA.trans (cellModelTypes_le_continuousTypes hG.out))).ker) :
    lieDegreeInvariant hA x = 0 ↔
      RepGroup.map (le_sup_left : A ≤ A ⊔ linearTypes G) x.1 = 0 := by
  have hB : A ⊔ linearTypes G ≤ cellModelTypes hG.out :=
    sup_le hA (linearTypes_le_cellModelTypes hG.out)
  have h1 := ((lieDegreeInvariant_eq_iff hA x _).mp rfl).map (le_sup_left : A ≤ A ⊔ linearTypes G)
  refine ⟨fun h => IsLieDegreeClass.eq_zero le_sup_right (h ▸ h1), fun h => ?_⟩
  have h2 := (lieDegreeInvariant_eq_iff hB 0 _).mpr (show IsLieDegreeClass _ (0 : RepGroup _) _ from
    h ▸ h1)
  rw [map_zero] at h2
  exact congrArg Additive.ofMul h2.symm

end Invariant

end TopComb.HomotopyRep
