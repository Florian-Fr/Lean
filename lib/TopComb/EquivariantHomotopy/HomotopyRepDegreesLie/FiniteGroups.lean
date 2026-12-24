module

public import TopComb.BurnsideRingLie.FiniteGroups
public import TopComb.EquivariantHomotopy.HomotopyRepDegreesLie.Injectivity

/-!
# The group `Pic(G)` and the homomorphism `D` for finite groups

For a finite group `G` there are two definitions of the group `Pic(G)` of T. tom Dieck,
*Transformation Groups*, II (10.24), and of the homomorphism `D : v^∞(G) → Pic(G)` of II (10.26):
one by functions on the set of conjugacy classes of subgroups and the Burnside ring of finite
`G`-sets, and one by locally constant functions on the space `φ(G)` and the Burnside ring of the
compact Lie group `G`. They agree.

* `TopComb.HomotopyRep.weylExponent_eq_weylLcm`: the two numbers `o(G)` are equal.
* `TopComb.HomotopyRep.finiteClassFunctionEquiv`: the two rings `C(G)` are isomorphic.
* `TopComb.HomotopyRep.finitePicardEquiv`: the two groups `Pic(G)` are isomorphic.
* `TopComb.HomotopyRep.lieDegreeInvariant_of_finite`: the two homomorphisms `D` agree.
* `TopComb.HomotopyRep.degreeInvariant_injective_of_lie`: the injectivity of `D` for finite groups
  as a special case of the theorem for compact Lie groups.
-/

@[expose] public section

noncomputable section

open Set MulAction

namespace TopComb.HomotopyRep

open GHType

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- Every class of subgroups of a finite group is a class in `φ(G)`. -/
theorem mk_mem_finiteWeylClasses_of_finite (K : SubgroupSpace G) :
    SubgroupClassSpace.mk K ∈ finiteWeylClasses G :=
  mk_mem_finiteWeylClasses_iff.mpr inferInstance

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

variable (G) in
/-- The two definitions of the number `o(G)`, the least common multiple of the orders `|WH|`, agree
for a finite group. -/
theorem weylExponent_eq_weylLcm : LieBurnsideRing.weylExponent G = weylLcm G := by
  refine Nat.dvd_antisymm (LieBurnsideRing.weylExponent_dvd_iff_subgroup.mpr fun H _ =>
    card_dvd_weylLcm H.toSubgroup) (Finset.lcm_dvd fun H _ => ?_)
  exact LieBurnsideRing.weylExponent_dvd_iff_subgroup.mp dvd_rfl ⟨H, isClosed_discrete _⟩
    inferInstance

omit hG in
variable (G) in
/-- The locally constant function on `φ(G)` given by a function on the set of conjugacy classes of
subgroups of a finite group. -/
def finiteClassFunctionHom : (OrbitType G → ℤ) →+* ClassFunctionRing G where
  toFun f :=
    have := LieBurnsideRing.discreteTopology_subgroupClassSpace (G := G)
    ⟨fun c => f c.1.toOrbitType, IsLocallyConstant.of_discrete _⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

omit hG in
variable (G) in
/-- Every locally constant function on `φ(G)` is given by a unique function on the set of conjugacy
classes. -/
theorem finiteClassFunctionHom_bijective : Function.Bijective (finiteClassFunctionHom G) := by
  refine ⟨fun f g h => funext fun o => ?_, fun f => ?_⟩
  · induction o using OrbitType.ind with | h H =>
    exact LocallyConstant.congr_fun h
      ⟨.mk ⟨H, isClosed_discrete _⟩, mk_mem_finiteWeylClasses_of_finite _⟩
  · exact ⟨fun o => f ⟨.mk ⟨o.out, isClosed_discrete _⟩, mk_mem_finiteWeylClasses_of_finite _⟩,
      LocallyConstant.ext fun c => congrArg f (Subtype.ext
        (SubgroupClassSpace.toOrbitType_injective (OrbitType.mk_out _)))⟩

omit hG in
variable (G) in
/-- **The ring `C(G)` of a finite group**: the functions on the set of conjugacy classes of
subgroups are the locally constant functions on the space `φ(G)`. -/
def finiteClassFunctionEquiv : (OrbitType G → ℤ) ≃+* ClassFunctionRing G :=
  .ofBijective (finiteClassFunctionHom G) (finiteClassFunctionHom_bijective G)

omit hG in
/-- The value at `(K)` of the function on `φ(G)` given by `f` is `f(K)`. -/
theorem finiteClassFunctionEquiv_apply (f : OrbitType G → ℤ) (c : finiteWeylClasses G) :
    finiteClassFunctionEquiv G f c = f c.1.toOrbitType := rfl

/-- Functions with values prime to `o(G)` correspond to each other. -/
theorem isCoprime_finiteClassFunctionEquiv {f : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) (c : finiteWeylClasses G) :
    IsCoprime (finiteClassFunctionEquiv G f c) (LieBurnsideRing.weylExponent G : ℤ) := by
  rw [weylExponent_eq_weylLcm]
  exact hf _

/-- Two functions have the same class for one of the definitions of `Pic(G)` if and only if they
have the same class for the other one. -/
theorem liePicardClass_finite_eq_iff {f g : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) (hg : ∀ o, IsCoprime (g o) (weylLcm G : ℤ)) :
    liePicardClass _ (isCoprime_finiteClassFunctionEquiv hf) =
      liePicardClass _ (isCoprime_finiteClassFunctionEquiv hg) ↔
        picardClass f hf = picardClass g hg := by
  rw [liePicardClass_eq_iff, picardClass_eq_iff, weylExponent_eq_weylLcm]
  let e := finiteClassFunctionEquiv G
  constructor
  · rintro ⟨ε, a, h⟩
    refine ⟨Units.map e.symm.toMonoidHom ε, (LieBurnsideRing.finiteEquiv G).symm a, fun o => ?_⟩
    induction o using OrbitType.ind with | h H =>
    let c : finiteWeylClasses G :=
      ⟨.mk ⟨H, isClosed_discrete _⟩, mk_mem_finiteWeylClasses_of_finite _⟩
    have h1 : e.symm ε.1 (OrbitType.mk H) = ε.1 c :=
      LocallyConstant.congr_fun (e.apply_symm_apply ε.1) c
    have h2 : BurnsideRing.ghostHom ((LieBurnsideRing.finiteEquiv G).symm a) (OrbitType.mk H) =
        LieBurnsideRing.ghost G a c :=
      congrArg (fun a => LieBurnsideRing.ghost G a c)
        ((LieBurnsideRing.finiteEquiv G).apply_symm_apply a)
    change _ ≡ e.symm ε.1 (OrbitType.mk H) * _ * _ [ZMOD _]
    rw [h1, h2]
    exact h c
  · rintro ⟨ε, a, h⟩
    exact ⟨Units.map e.toMonoidHom ε, LieBurnsideRing.finiteEquiv G a, fun c => h _⟩

variable (G) in
/-- The homomorphism between the two groups `Pic(G)` of a finite group. -/
def finitePicardHom : PicardGroup G →* LiePicardGroup G :=
  MonoidHom.mk' (fun x => liePicardClass _ (isCoprime_finiteClassFunctionEquiv
    (picardClass_surjective x).choose_spec.choose)) fun x y => by
    rw [← liePicardClass_mul]
    refine (liePicardClass_finite_eq_iff
      (picardClass_surjective (x * y)).choose_spec.choose fun o =>
      ((picardClass_surjective x).choose_spec.choose o).mul_left
        ((picardClass_surjective y).choose_spec.choose o)).mpr ?_
    refine (picardClass_surjective (x * y)).choose_spec.choose_spec.trans ?_
    refine Eq.trans ?_ (picardClass_mul (picardClass_surjective x).choose_spec.choose
      (picardClass_surjective y).choose_spec.choose).symm
    exact (congrArg₂ (· * ·) (picardClass_surjective x).choose_spec.choose_spec
      (picardClass_surjective y).choose_spec.choose_spec).symm

/-- The homomorphism sends the class of `f` to the class of `f`. -/
theorem finitePicardHom_picardClass {f : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) : finitePicardHom G (picardClass f hf) =
      liePicardClass _ (isCoprime_finiteClassFunctionEquiv hf) :=
  (liePicardClass_finite_eq_iff _ hf).mpr
    (picardClass_surjective (picardClass f hf)).choose_spec.choose_spec

variable (G) in
/-- The homomorphism between the two groups `Pic(G)` is bijective. -/
theorem finitePicardHom_bijective : Function.Bijective (finitePicardHom G) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := picardClass_surjective x
    obtain ⟨g, hg, rfl⟩ := picardClass_surjective y
    rw [finitePicardHom_picardClass, finitePicardHom_picardClass] at h
    exact (liePicardClass_finite_eq_iff hf hg).mp h
  · obtain ⟨f, hf, rfl⟩ := liePicardClass_surjective y
    obtain ⟨g, rfl⟩ := (finiteClassFunctionEquiv G).surjective f
    have hg (o) : IsCoprime (g o) (weylLcm G : ℤ) := by
      induction o using OrbitType.ind with | h H =>
      rw [← weylExponent_eq_weylLcm]
      exact hf ⟨.mk ⟨H, isClosed_discrete _⟩, mk_mem_finiteWeylClasses_of_finite _⟩
    exact ⟨picardClass g hg, finitePicardHom_picardClass hg⟩

variable (G) in
/-- **The two groups `Pic(G)` of a finite group** are isomorphic: the class of a function `f` on the
set of conjugacy classes corresponds to the class of the function on `φ(G)` given by `f`. -/
def finitePicardEquiv : PicardGroup G ≃* LiePicardGroup G :=
  .ofBijective (finitePicardHom G) (finitePicardHom_bijective G)

/-- The isomorphism sends the class of `f` to the class of `f`. -/
theorem finitePicardEquiv_picardClass {f : OrbitType G → ℤ}
    (hf : ∀ o, IsCoprime (f o) (weylLcm G : ℤ)) :
    finitePicardEquiv G (picardClass f hf) =
      liePicardClass _ (isCoprime_finiteClassFunctionEquiv hf) :=
  finitePicardHom_picardClass hf

/-! ### The homomorphism `D` -/

variable (G) in
/-- Homotopy representations of a finite group have cell models. -/
theorem homotopyTypes_le_cellModelTypes : homotopyTypes G ≤ cellModelTypes hG.out :=
  fun _ ⟨X, d, h, hX⟩ => ⟨X, closureDim d, h, X, _, _, .refl _ _, ⟨hX.toGeometric.cellModel hG.out⟩⟩

variable {T T' : Type} [TopologicalSpace T] [MulAction G T] [TopologicalSpace T'] [MulAction G T']
  {d : Subgroup G → ℕ}

omit hG in
/-- Degree functions in the two senses correspond to each other. -/
theorem HasDegrees.hasLieDegrees {f : GMap G T T'} {c : OrbitType G → ℤ} (h : HasDegrees d f c) :
    HasLieDegrees d f (finiteClassFunctionEquiv G c) := fun oT oT' K _ => h oT oT' K.toSubgroup

/-- The classes of an element of `V^∞(G)` in the two groups `Pic(G)` correspond to each other. -/
theorem IsDegreeClass.isLieDegreeClass {x : RepGroup (homotopyTypes G)} {p : PicardGroup G}
    (h : IsDegreeClass x p) : IsLieDegreeClass (homotopyTypes G) x (finitePicardEquiv G p) := by
  obtain ⟨X, Y, d, hX, hY, f, c, hc, rfl, hf, rfl⟩ := h
  have hd : closureDim d = d := funext fun H => closureDim_of_isClosed d (isClosed_discrete _)
  exact ⟨X, Y, d, ⟨hd ▸ hX.toGeometric.cellModel hG.out⟩, ⟨hd ▸ hY.toGeometric.cellModel hG.out⟩,
    _, _, f, _, isCoprime_finiteClassFunctionEquiv hc, rfl, hf.hasLieDegrees,
    (finitePicardEquiv_picardClass hc).symm⟩

/-- **The two homomorphisms `D : v^∞(G) → Pic(G)` of a finite group agree.** -/
theorem lieDegreeInvariant_of_finite
    (x : (Dim ((homotopyTypes_le G).trans (generalizedTypes_le G))).ker) :
    lieDegreeInvariant (homotopyTypes_le_cellModelTypes G)
      ⟨x.1, (ker_classDim ((homotopyTypes_le_cellModelTypes G).trans
        (cellModelTypes_le_continuousTypes hG.out))).ge x.2⟩ =
      .ofMul (finitePicardEquiv G (degreeInvariant G x).toMul) :=
  (lieDegreeInvariant_eq_iff (homotopyTypes_le_cellModelTypes G) _ _).mpr
    (exists_isDegreeClass x.2).choose_spec.isLieDegreeClass

variable (G) in
/-- **The theorem for finite groups as a special case**: the injectivity of `D : v^∞(G) → Pic(G)`
for a finite group follows from the theorem for compact Lie groups. The theorem for finite groups
is also proved directly, see `TopComb.HomotopyRep.degreeInvariant_injective`. -/
theorem degreeInvariant_injective_of_lie : Function.Injective (degreeInvariant G) :=
  (injective_iff_map_eq_zero _).mpr fun x hx => by
    have h1 := lieDegreeInvariant_of_finite x
    rw [hx] at h1
    have h2 := (injective_iff_map_eq_zero _).mp (lieDegreeInvariant_injective
      (homotopyTypes_le_cellModelTypes G) ((linearTypes_le_finiteHomotopyTypes G).trans
        (finiteHomotopyTypes_le G))) _ (h1.trans (congrArg _ (map_one (finitePicardEquiv G))))
    have h3 : x.1 = 0 := congrArg Subtype.val h2
    exact Subtype.ext h3

end TopComb.HomotopyRep
