module

public import TopComb.Index.FadellHusseini.VolovikovIndex
public import TopComb.Cohomology.BorelEulerCone
public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop

/-!
# Based nullhomotopy families and the Borel height transfer

The model sphere has two trivial and some sign coordinates, so that a fixed circle sits on it as
an equator. For a based self-map `b` of the circle, `NullSpace p b k` is the space of based
nullhomotopies of the inclusion composed with `b`, with the involution reversing them, and
`Pj p u k j` is the iterated family. A cone-drop step shows that a nonzero Borel base class
survives one precomposition step (`baseClass_injective_step`, `height_under_drop`).
-/

@[expose] public section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Set Topology Metric
open scoped unitInterval
namespace TopComb.Hedetniemi.Height

/-- The plane `ℝ²` of the two trivial coordinates. -/
abbrev V := EuclideanSpace ℝ (Fin 2)
/-- The space `ℝᵏ` of the sign coordinates. -/
abbrev W (k : ℕ) := EuclideanSpace ℝ (Fin k)
/-- The unit circle in the plane of the trivial coordinates. -/
abbrev FixedCircle := Metric.sphere (0 : V) 1
/-- The model sphere, the unit sphere of `ℝ² × ℝᵏ`. -/
abbrev ModelSphere (k : ℕ) := Metric.sphere (0 : V × W k) 1

variable {k : ℕ}

/-- The inclusion of the fixed circle as the equator of the model sphere. -/
def inclusion (x : FixedCircle) : ModelSphere k :=
  ⟨(x.1,0),by simp [Prod.norm_def]⟩

/-- The reflection of the model sphere negating the sign coordinates. -/
def reflect (x : ModelSphere k) : ModelSphere k :=
  ⟨(x.1.1,-x.1.2),by
    have hx := mem_sphere_zero_iff_norm.mp x.2
    rw [mem_sphere_zero_iff_norm,Prod.norm_def,norm_neg]
    exact hx⟩

theorem reflect_continuous : Continuous (reflect (k := k)) :=
  (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.neg).subtype_mk _

theorem reflect_involutive : Function.Involutive (reflect (k := k)) := by
  intro x
  apply Subtype.ext
  simp [reflect]

@[simp] theorem reflect_inclusion (x : FixedCircle) :
    reflect (inclusion (k := k) x) = inclusion x := by
  apply Subtype.ext
  simp [reflect,inclusion]

/-- The unnormalized straight-line contraction of `x` to `p`, pushed off the equator in direction
`z`. -/
def rawContract (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) (t : I) : V × W k :=
  ((1-(t:ℝ)) • x.1 + (t:ℝ) • p.1,
    ((t:ℝ)*(1-(t:ℝ))*‖x.1-p.1‖) • z.1)

theorem rawContract_nonzero (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) (t : I) :
    rawContract p x z t ≠ 0 := by
  have hp : p.1 ≠ 0 := by
    intro h
    have hp := mem_sphere_zero_iff_norm.mp p.2
    rw [h,norm_zero] at hp
    norm_num at hp
  have hx : x.1 ≠ 0 := by
    intro h
    have hx := mem_sphere_zero_iff_norm.mp x.2
    rw [h,norm_zero] at hx
    norm_num at hx
  have hz : z.1 ≠ 0 := by
    intro h
    have hz := mem_sphere_zero_iff_norm.mp z.2
    rw [h,norm_zero] at hz
    norm_num at hz
  by_cases ht0 : (t:ℝ)=0
  · intro h
    exact hx (by simpa [rawContract,ht0] using congrArg Prod.fst h)
  by_cases ht1 : (t:ℝ)=1
  · intro h
    exact hp (by simpa [rawContract,ht1] using congrArg Prod.fst h)
  by_cases hxp : x=p
  · subst x
    intro h
    exact hp (by simpa [rawContract,← add_smul] using congrArg Prod.fst h)
  have htp : 0 < (t:ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have htm : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
  have hd : 0 < ‖x.1-p.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hxp (Subtype.ext h)))
  have hpos : 0 < (t:ℝ)*(1-(t:ℝ))*‖x.1-p.1‖ := by positivity
  intro h
  exact (smul_ne_zero hpos.ne' hz) (congrArg Prod.snd h)

/-- The normalized contraction of `x` to `p` through the model sphere in direction `z`. -/
def contract (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) (t : I) : ModelSphere k :=
  ⟨NormedSpace.normalize (rawContract p x z t),
    mem_sphere_zero_iff_norm.mpr
        (NormedSpace.norm_normalize_eq_one_iff.mpr (rawContract_nonzero p x z t))⟩

theorem contract_continuous (p : FixedCircle) :
    Continuous (fun q : (Metric.sphere (0 : W k) 1) × FixedCircle × I => contract p q.2.1 q.1
        q.2.2) := by
  have hraw : Continuous (fun q : (Metric.sphere (0 : W k) 1) × FixedCircle × I =>
      rawContract p q.2.1 q.1 q.2.2) := by unfold rawContract; fun_prop
  exact ((hraw.norm.inv₀
      (fun q => norm_ne_zero_iff.mpr (rawContract_nonzero p q.2.1 q.1 q.2.2))).smul
          hraw).subtype_mk _

@[simp] theorem contract_zero (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) :
    contract p x z 0 = inclusion x := by
  apply Subtype.ext
  simp only [contract,rawContract,Set.Icc.coe_zero,sub_zero,one_smul,zero_smul,add_zero,
    zero_mul,inclusion,NormedSpace.normalize]
  rw [show ‖(x.1, (0:W k))‖ = 1 by simp [Prod.norm_def,mem_sphere_zero_iff_norm.mp x.2]]
  simp

@[simp] theorem contract_one (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) :
    contract p x z 1 = inclusion p := by
  apply Subtype.ext
  simp only [contract,rawContract,Set.Icc.coe_one,sub_self,zero_smul,one_smul,zero_add,
    one_mul,zero_mul,inclusion,NormedSpace.normalize]
  rw [show ‖(p.1, (0:W k))‖ = 1 by simp [Prod.norm_def,mem_sphere_zero_iff_norm.mp p.2]]
  simp

@[simp] theorem contract_basepoint (p : FixedCircle) (z : Metric.sphere (0 : W k) 1) (t : I) :
    contract p p z t = inclusion p := by
  apply Subtype.ext
  have he : rawContract p p z t=(p.1,0) := by
    simp [rawContract,← add_smul]
  change NormedSpace.normalize (rawContract p p z t) = (p.1,0)
  rw [he,NormedSpace.normalize,show ‖(p.1,(0:W k))‖=1 by simp
      [Prod.norm_def,mem_sphere_zero_iff_norm.mp p.2]]
  simp

theorem contract_neg (p x : FixedCircle) (z : Metric.sphere (0 : W k) 1) (t : I) :
    contract p x (-z) t = reflect (contract p x z t) := by
  apply Subtype.ext
  simp [contract,reflect,NormedSpace.normalize,rawContract,Prod.norm_def,smul_neg]

/-- The group of order two, written multiplicatively. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The space of nullhomotopies of `inclusion ∘ b` to the constant map at `p`, fixing `p`
throughout. -/
abbrev NullSpace (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ) : Type :=
  {H : C(FixedCircle × I,ModelSphere k) //
    (∀ x, H (x,0) = inclusion (b x)) ∧
    (∀ x, H (x,1) = inclusion p) ∧
    (∀ t, H (p,t) = inclusion p)}

/-- The reflection of the model sphere as a continuous map. -/
def reflectCM : C(ModelSphere k, ModelSphere k) := ⟨reflect,reflect_continuous⟩

/-- The reversal of a nullhomotopy by the reflection of the model sphere. -/
def flip {p : FixedCircle} {b : C(FixedCircle,FixedCircle)} (H : NullSpace p b k) :
    NullSpace p b k := by
  refine ⟨reflectCM.comp H.1,?_,?_,?_⟩
  · intro x
    change reflect (H.1 (x,0))=_
    rw [H.2.1,reflect_inclusion]
  · intro x
    change reflect (H.1 (x,1))=_
    rw [H.2.2.1,reflect_inclusion]
  · intro t
    change reflect (H.1 (p,t))=_
    rw [H.2.2.2,reflect_inclusion]

theorem flip_involutive {p : FixedCircle} {b : C(FixedCircle,FixedCircle)} :
    Function.Involutive (flip (p := p) (b := b) (k := k)) := by
  intro H
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact reflect_involutive (H.1 x)

theorem flip_continuous {p : FixedCircle} {b : C(FixedCircle,FixedCircle)} :
    Continuous (flip (p := p) (b := b) (k := k)) := by
  unfold flip
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact reflect_continuous.comp
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

instance (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ) :
    MulAction C2 (NullSpace p b k) where
  smul g H := if g=1 then H else flip H
  one_smul H := by change (if (1:C2)=1 then H else flip H)=H; simp
  mul_smul g h H := by
    change (if g*h=1 then H else flip H) =
      (if g=1 then (if h=1 then H else flip H) else flip (if h=1 then H else flip H))
    by_cases hg : g=1
    · subst g
      simp
    by_cases hh : h=1
    · subst h
      simp [hg]
    have he : ∀ (g h : C2), g≠1 → h≠1 → g*h=1 := by decide
    simp [hg,hh,he g h hg hh,flip_involutive H]

theorem nullSpace_smul (p : FixedCircle) (b : C(FixedCircle,FixedCircle))
    (g : C2) (H : NullSpace p b k) : g • H = if g=1 then H else flip H := rfl

instance (p : FixedCircle) (b : C(FixedCircle,FixedCircle)) (k : ℕ) :
    ContinuousConstSMul C2 (NullSpace p b k) where
  continuous_const_smul g := by
    by_cases h : g=1
    · subst g
      change Continuous (fun x : NullSpace p b k => x)
      fun_prop
    · change Continuous (fun H => if g=1 then H else flip H)
      simpa only [ite_eq_right h] using (flip_continuous (p := p) (b := b) (k := k))

/-- The nullhomotopy space of the inclusion of the fixed circle. -/
abbrev P0 (p : FixedCircle) (k : ℕ) := NullSpace p (ContinuousMap.id FixedCircle) k

/-- The family of nullhomotopies parametrized by the sphere `S^d` given by `contract`. -/
def familyMap (d : ℕ) (p : FixedCircle) : C(TopComb.Examples.Sphere d,P0 p (d+1)) := by
  let F : C(TopComb.Examples.Sphere d × FixedCircle × I, ModelSphere (d+1)) :=
    ⟨fun q => contract p q.2.1 q.1 q.2.2,contract_continuous p⟩
  refine ⟨fun z => ⟨F.curry z,?_,?_,?_⟩,F.curry.continuous.subtype_mk _⟩
  · intro x
    exact contract_zero p x z
  · intro x
    exact contract_one p x z
  · intro t
    exact contract_basepoint p z t

theorem familyMap_apply (d : ℕ) (p : FixedCircle) (z : TopComb.Examples.Sphere d)
    (x : FixedCircle) (t : I) :
    (familyMap d p z).1 (x,t) = contract p x z t := rfl

/-- The family `familyMap` as an equivariant map. -/
def familyEquivariant (d : ℕ) (p : FixedCircle) :
    EquivariantMap C2 (TopComb.Examples.Sphere d) (P0 p (d+1)) where
  toContinuousMap := familyMap d p
  map_smul' g z := by
    by_cases hg : g=1
    · simp [hg]
    · have hunit : ∀ g : C2, g≠1 → TopComb.FadellHusseini.toUnits g = -1 := by decide
      rw [TopComb.FadellHusseini.smul_sphere,hunit g hg,TauCeti.Sphere.neg_one_smul]
      change familyMap d p (-z) = g • familyMap d p z
      rw [nullSpace_smul,ite_eq_right hg]
      apply Subtype.ext
      apply ContinuousMap.ext
      rintro ⟨x,t⟩
      exact contract_neg p x z t

theorem p0_index_lower (d : ℕ) (p : FixedCircle) :
    ((d+1:ℕ):ℕ∞) ≤ TopComb.Volovikov.volovikovIndex 2 C2 (P0 p (d+1)) := by
  rw [← TopComb.Volovikov.volovikovIndex_sphere d]
  exact TopComb.Volovikov.volovikovIndex_anti (familyEquivariant d p)

theorem p0_baseClass_injective (d : ℕ) (p : FixedCircle) :
    Function.Injective (TopComb.Volovikov.borelPull 2 C2 (P0 p (d+1)) d) :=
  TopComb.Volovikov.le_volovikovIndex_iff.mp (p0_index_lower d p) d (by omega)

section Transfer

open CategoryTheory MonoidalCategory TauCeti AlgebraicTopology
open TopComb.BorelEuler TopComb.CyclicCohomologyRing
open TopComb.BorelCyclicDegrees
open TopComb.Volovikov.Periodicity (Cg Fp BG)

instance two_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable (X : Type) [TopologicalSpace X] [MulAction C2 X]

/-- The actual relative-to-base map for the fiberwise cone, using
the inverse of its deformation retraction onto BG. -/
def relativeBase (i : ℕ) : Rel 2 X i →ₗ[ZMod 2] Coh 2 i :=
  (LinearEquiv.ofBijective (coneBase 2 X i) (coneBase_bijective 2 X i)).symm.toLinearMap.comp
    ((conePair 2 X).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) i).hom

@[simp] theorem coneBase_relativeBase (i : ℕ) (z : Rel 2 X i) :
    coneBase 2 X i (relativeBase X i z) =
      (conePair 2 X).singularCohomologyπ (Fp 2) (ZMod 2) (Fp 2) i z := by
  unfold relativeBase
  exact (LinearEquiv.ofBijective (coneBase 2 X i) (coneBase_bijective 2 X i)).apply_symm_apply _

theorem baseClass_relativeBase (i : ℕ) (z : Rel 2 X i) :
    baseClass 2 X i (relativeBase X i z) = 0 := by
  rw [← coneBase_restrict,coneBase_relativeBase]
  exact ConcreteCategory.congr_hom
    ((conePair 2 X).singularCohomologyπ_comp_singularCohomologyMap (Fp 2) (ZMod 2) (Fp 2) i) z

theorem relativeBase_lift (i : ℕ) (u : Coh 2 i) (hu : baseClass 2 X i u = 0) :
    ∃ z : Rel 2 X i, relativeBase X i z = u := by
  have he := (conePair 2 X).singularCohomology_exact_space (Fp 2) (ZMod 2) (Fp 2) i
  rw [ShortComplex.moduleCat_exact_iff] at he
  obtain ⟨z,hz⟩ := he (coneBase 2 X i u) (by rw [coneBase_restrict,hu]; rfl)
  refine ⟨z,(coneBase_bijective 2 X i).1 ?_⟩
  rw [coneBase_relativeBase]
  exact hz

variable {X} {Y : Type} [TopologicalSpace Y] [MulAction C2 Y]

theorem cylinderMap_proj (f : EquivariantMap C2 X Y) :
    (MappingCylinder.proj (borelBaseProj C2 Y)).comp (cylinderMap 2 f) =
      MappingCylinder.proj (borelBaseProj C2 X) := by
  apply MappingCylinder.hom_ext
  · intro q
    simp only [ContinuousMap.comp_apply,cylinderMap,MappingCylinder.lift_mkCyl,
      MappingCylinder.proj_mkCyl]
    exact DFunLike.congr_fun (borelBaseProj_comp_borelMap f) q.2
  · intro y
    simp [cylinderMap]

theorem coneBase_pull (f : EquivariantMap C2 X Y) (i : ℕ) (u : Coh 2 i) :
    TopCat.singularCohomologyMap (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (TopPair.Hom.fst (coneMap 2 f)) i (coneBase 2 Y i u) = coneBase 2 X i u := by
  have he : TopPair.Hom.fst (coneMap 2 f)
      ≫ TopCat.ofHom (MappingCylinder.proj (borelBaseProj C2 Y)) =
      TopCat.ofHom (MappingCylinder.proj (borelBaseProj C2 X)) :=
    congrArg TopCat.ofHom (cylinderMap_proj f)
  unfold coneBase
  change TopCat.singularCohomologyMap (TopPair.Hom.fst (coneMap 2 f)) i
      (TopCat.singularCohomologyMap (TopCat.ofHom (MappingCylinder.proj (borelBaseProj C2 Y)))
          i u) = _
  erw [← ConcreteCategory.comp_apply,← TopCat.singularCohomologyMap_comp,he]
  rfl

theorem relativeBase_natural (f : EquivariantMap C2 X Y) (i : ℕ) (z : Rel 2 Y i) :
    relativeBase X i (conePull 2 f i z) = relativeBase Y i z := by
  apply (coneBase_bijective 2 X i).1
  rw [coneBase_relativeBase,← coneBase_pull f,coneBase_relativeBase]
  exact (ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R := Fp 2) (k := ZMod 2) (M := Fp 2)
      (coneMap 2 f) i) z).symm

theorem relativeBase_cup {a b c : ℕ} (h : a+b=c) (u : Coh 2 a) (z : Rel 2 X b) :
    relativeBase X c (coneCup 2 X h u z) =
      cup 2 a b c h u (relativeBase X b z) := by
  apply (coneBase_bijective 2 X c).1
  rw [coneBase_relativeBase,coneCup,TopPair.singularCohomologyπ_singularCup,← coneBase_relativeBase]
  unfold coneBase cup
  exact (TopCat.singularCup_naturality
    (TopCat.ofHom (MappingCylinder.proj (borelBaseProj C2 X))) (ZMod 2)
    (λ_ (Fp 2)).inv (λ_ (Fp 2)).hom a b c h u (relativeBase X b z))

/-- Precise drop interface: this is the consequence of the relative
Gysin sequence and the squaring calculation that needs to be proved
on the nullhomotopy spaces. It is deliberately kept as an explicit
hypothesis, not declared as an axiom or imported as a theorem. -/
def ConeDrop (f : EquivariantMap C2 X Y) (b : ℕ) (u : Coh 2 b) : Prop :=
  ∀ i (z : Rel 2 Y (b+i)), ∃ y : Rel 2 X i,
    conePull 2 f (b+i) z = coneCup 2 X (rfl : b+i=b+i) u y

/-- Actual relative Borel transfer. The drop assumption is the only
additional interface; no low-degree Serre spectral sequence vanishing
is necessary. -/
theorem baseClass_injective_step (f : EquivariantMap C2 X Y) (b i : ℕ) (w : Coh 2 b)
    (hdrop : ConeDrop f b w) (hinj : Function.Injective (baseClass 2 X i)) :
    Function.Injective (baseClass 2 Y (b+i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  obtain ⟨z,hz⟩ := relativeBase_lift Y (b+i) u hu
  obtain ⟨y,hy⟩ := hdrop i z
  have h0 : relativeBase X i y = 0 := hinj (by rw [baseClass_relativeBase,map_zero])
  rw [← hz,← relativeBase_natural f (b+i) z,hy,relativeBase_cup,h0,map_zero]

end Transfer

section Iteration

/-- A based circle map, iterated by precomposition. -/
def iterateCircle (u : C(FixedCircle,FixedCircle)) : ℕ → C(FixedCircle,FixedCircle)
  | 0 => ContinuousMap.id FixedCircle
  | j+1 => (iterateCircle u j).comp u

/-- The nullhomotopy space of the `j`-th iterate of `u` in sign dimension `k`. -/
abbrev Pj (p : FixedCircle) (u : C(FixedCircle,FixedCircle)) (k j : ℕ) :=
  NullSpace p (iterateCircle u j) k

/-- The map `(x, t) ↦ (u x, t)` of the cylinder over the fixed circle. -/
def precomposition (u : C(FixedCircle,FixedCircle)) : C(FixedCircle × I, FixedCircle × I) :=
  ⟨fun z => (u z.1,z.2), (u.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- Precomposition of a nullhomotopy of `b` with `u`, a nullhomotopy of `b ∘ u`. -/
def precomposeNull (p : FixedCircle) (u b : C(FixedCircle,FixedCircle)) (hu : u p = p)
    (H : NullSpace p b k) : NullSpace p (b.comp u) k := by
  refine ⟨H.1.comp (precomposition u),?_,?_,?_⟩
  · intro x
    exact H.2.1 (u x)
  · intro x
    exact H.2.2.1 (u x)
  · intro t
    change H.1 (u p,t) = _
    rw [hu]
    exact H.2.2.2 t

theorem precomposeNull_continuous (p : FixedCircle) (u b : C(FixedCircle,FixedCircle))
    (hu : u p = p) :
    Continuous (precomposeNull (k := k) p u b hu) := by
  unfold precomposeNull
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((precomposition u).continuous.comp continuous_snd))

/-- Precomposition with `u` as an equivariant map between consecutive iterated families. -/
def nextEquiv (p : FixedCircle) (u : C(FixedCircle,FixedCircle)) (hu : u p = p)
    (k j : ℕ) : EquivariantMap C2 (Pj p u k j) (Pj p u k (j+1)) where
  toFun := precomposeNull p u (iterateCircle u j) hu
  continuous_toFun := precomposeNull_continuous p u (iterateCircle u j) hu
  map_smul' g H := by
    by_cases hg : g=1
    · simp [hg]
    · rw [nullSpace_smul,ite_eq_right hg,nullSpace_smul,ite_eq_right hg]
      apply Subtype.ext
      apply ContinuousMap.ext
      intro v
      rfl

open TopComb.BorelEuler TopComb.CyclicCohomologyRing TopComb.BorelCyclicDegrees

/-- The actual sequence of based nullhomotopy spaces. From the initial
geometric equivariant sphere and the exact per-step drop, height
increases by b at each precomposition. -/
theorem height_under_drop (p : FixedCircle) (u : C(FixedCircle,FixedCircle)) (hu : u p = p)
    (d b r : ℕ) (w : Coh 2 b)
    (hdrop : ∀ j < r, ConeDrop (nextEquiv p u hu (d+1) j) b w) :
    Function.Injective (baseClass 2 (Pj p u (d+1) r) (d+r*b)) := by
  induction r with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    dsimp only [Pj,iterateCircle,baseClass,projB]
    exact p0_baseClass_injective d p
  | succ r ih =>
    have h0 := ih (fun j hj => hdrop j (by omega))
    have h1 := baseClass_injective_step (nextEquiv p u hu (d+1) r) b (d+r*b) w
      (hdrop r (by omega)) h0
    have e : b+(d+r*b) = d+(r+1)*b := by rw [Nat.add_mul,Nat.one_mul]; omega
    rw [← e]
    exact h1

/-- The class `w^15` survives, given the three relative-cone divisibility statements. -/
theorem w15_nonzero_under_drop (p : FixedCircle) (u : C(FixedCircle,FixedCircle)) (hu : u p = p)
    (s : Coh 2 1) (hs : s ≠ 0)
    (hdrop : ∀ j < 3, ConeDrop (nextEquiv p u hu 4 j) 4 (sPow 2 s 4)) :
    baseClass 2 (Pj p u 4 3) 15 (sPow 2 s 15) ≠ 0 := by
  have hinj : Function.Injective (baseClass 2 (Pj p u 4 3) 15) :=
    height_under_drop p u hu 3 4 3 (sPow 2 s 4) hdrop
  intro h
  exact sPow_ne_zero hs 15 (hinj (by rw [h,map_zero]))

end Iteration

section Squaring

/-- Fix the unit point of the circle and use the literal circle squaring
map in the compact geometric model. -/
def circlePt : FixedCircle := TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm 1

/-- The squaring map of the fixed circle. -/
def circleSquare : C(FixedCircle,FixedCircle) :=
  ⟨fun x => TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm
      ((TauCeti.EuclideanSpace.sphereHomeomorphCircle x)^2),
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.symm.continuous.comp
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle.continuous.pow 2)⟩

@[simp] theorem circleSquare_fixed : circleSquare circlePt = circlePt := by
  simp [circleSquare,circlePt]

theorem iterateCircle_square (r : ℕ) (x : FixedCircle) :
    TauCeti.EuclideanSpace.sphereHomeomorphCircle (iterateCircle circleSquare r x) =
      (TauCeti.EuclideanSpace.sphereHomeomorphCircle x)^(2^r) := by
  induction r generalizing x with
  | zero => simp [iterateCircle]
  | succ r ih =>
    change TauCeti.EuclideanSpace.sphereHomeomorphCircle
      (iterateCircle circleSquare r (circleSquare x)) = _
    rw [ih]
    simp only [circleSquare,ContinuousMap.coe_mk,Homeomorph.apply_symm_apply,← pow_mul]
    rw [pow_succ']
    
/-- A point of the nullhomotopy space fixed under reflection would give a
nullhomotopy within the fixed circle itself. -/
theorem fixed_nullhomotopy_circle {p : FixedCircle} {b : C(FixedCircle,FixedCircle)}
    (H : NullSpace p b k) (h : flip H = H) :
    ∃ F : C(FixedCircle × I,FixedCircle), (∀ x, F (x,0)=b x) ∧
      (∀ x, F (x,1)=p) := by
  have hz (v : FixedCircle × I) : (H.1 v).1.2 = 0 := by
    have he := congrArg (fun (K : NullSpace p b k) => (K.1 v).1.2) h
    change -(H.1 v).1.2 = (H.1 v).1.2 at he
    have ht : (2:ℝ) • (H.1 v).1.2 = 0 := by
      rw [two_smul]
      calc
        _ = -(H.1 v).1.2 + (H.1 v).1.2 := congrArg (fun a => a + (H.1 v).1.2) he.symm
        _ = 0 := neg_add_cancel _
    exact (smul_eq_zero.mp ht).resolve_left (by norm_num)
  have hn (v : FixedCircle × I) : ‖(H.1 v).1.1‖=1 := by
    have h1 := mem_sphere_zero_iff_norm.mp (H.1 v).2
    rw [Prod.norm_def,hz,norm_zero,max_eq_left (norm_nonneg _)] at h1
    exact h1
  let F : C(FixedCircle × I,FixedCircle) :=
    ⟨fun v => ⟨(H.1 v).1.1,mem_sphere_zero_iff_norm.mpr (hn v)⟩,
      ((continuous_subtype_val.comp H.1.continuous).fst).subtype_mk _⟩
  refine ⟨F,?_,?_⟩
  · intro x
    apply Subtype.ext
    change (H.1 (x,0)).1.1 = (b x).1
    rw [H.2.1]
    rfl
  · intro x
    apply Subtype.ext
    change (H.1 (x,1)).1.1 = p.1
    rw [H.2.2.1]
    rfl

/-- No nullhomotopy in `P_r` is fixed by the nonidentity action. The obstruction is the winding
number of the power map. -/
theorem Pj_square_free (k r : ℕ) (g : C2) (hg : g ≠ 1)
    (H : Pj circlePt circleSquare k r) : g • H ≠ H := by
  intro he
  rw [nullSpace_smul,ite_eq_right hg] at he
  obtain ⟨F,h0,h1⟩ := fixed_nullhomotopy_circle H he
  let hc := TauCeti.EuclideanSpace.sphereHomeomorphCircle
  let G : C(I × Circle,Circle) :=
      ⟨fun v => hc (F (hc.symm v.2,v.1)),
       hc.continuous.comp (F.continuous.comp
         ((hc.symm.continuous.comp continuous_snd).prodMk continuous_fst))⟩
  let P : C(Circle,Circle) := ⟨fun z => z ^ ((2^r : ℕ) : ℤ),continuous_zpow _⟩
  let Q : C(Circle,Circle) := ContinuousMap.const Circle 1
  have e0 : G.curry 0 = P := by
    apply ContinuousMap.ext
    intro z
    change hc (F (hc.symm z,0)) = z ^ ((2^r : ℕ) : ℤ)
    rw [h0,iterateCircle_square,hc.apply_symm_apply,zpow_natCast]
  have e1 : G.curry 1 = Q := by
    apply ContinuousMap.ext
    intro z
    change hc (F (hc.symm z,1)) = 1
    rw [h1]
    simp [hc,circlePt]
  have hjoin : Joined P Q := ⟨⟨G.curry,e0,e1⟩⟩
  have hd := hjoin.circleDegree_eq
  change P.circleDegree = Q.circleDegree at hd
  rw [show P.circleDegree = ((2^r : ℕ):ℤ) from ContinuousMap.circleDegree_zpow _,
    show Q.circleDegree = 0 from ContinuousMap.circleDegree_const _] at hd
  exact (by positivity : (0:ℤ)<((2^r:ℕ):ℤ)).ne' hd

open TopComb.BorelEuler TopComb.CyclicCohomologyRing TopComb.BorelCyclicDegrees

theorem concrete_w15_nonzero_under_drop
    (s : Coh 2 1) (hs : s ≠ 0)
    (hdrop : ∀ j < 3, ConeDrop (nextEquiv circlePt circleSquare circleSquare_fixed 4 j) 4
        (sPow 2 s 4)) :
    baseClass 2 (Pj circlePt circleSquare 4 3) 15 (sPow 2 s 15) ≠ 0 :=
  w15_nonzero_under_drop circlePt circleSquare circleSquare_fixed s hs hdrop

end Squaring

end TopComb.Hedetniemi.Height
