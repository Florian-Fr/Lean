module

public import TopComb.EquivariantHomotopy.StableLocalization.TotalGroups
public import TopComb.EquivariantHomotopy.StableTheoryLie.RepresentationRing
public import TopComb.EquivariantHomotopy.StableTheoryLie.VirtualDegrees
public import TopComb.EquivariantHomotopy.SuspensionLie.Stability
public import TopComb.EquivariantHomotopy.TheoryGradingsLie.SemisimpleRepresentations
public import TopComb.EquivariantHomotopy.StableCohomotopy.Realification
import Mathlib.LinearAlgebra.FreeModule.PID
import TopComb.EquivariantHomotopy.StableCohomotopy.GradingChange

/-!
# The degrees in `RO(G)` for a topological group

Let `G` be a topological group, for example a compact Lie group. Its real representation group
`RO(G)` is the Grothendieck group `contRepRing ℝ G` of the continuous real representations of finite
dimension. The homomorphism `R(G) × ℤ → RO(G)` forgets the complex structure and maps `1 ∈ ℤ` to the
trivial representation (T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, II §6, p. 145).

If `G` is compact, real representations with the same class are isomorphic, and the kernel of the
homomorphism is a free abelian group.

* `contRealClass`, `contRealClass_prod`: the class in `RO(G)` of a real representation.
* `contRealification`: the homomorphism `R(G) → RO(G)`.
* `contGradingToReal`, `contGradingToReal_degree`: the homomorphism `R(G) × ℤ → RO(G)`.
* `exists_realIso_of_contDegree`: the real isomorphism of an element of the kernel, for compact `G`.
* `free_ker_contGradingToReal`: the kernel is free, for compact `G`.
* `contRealDimension`: the homomorphism `RO(G) → ℤ`, `V ↦ dim_ℝ V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti Module

universe u v

namespace TopComb

open AdmissibleReps ContinuousReps

/-! ### Classes of products -/

/-- A continuous representation with an equivariant isomorphism to `X × Y` has the class
`[X] + [Y]`. -/
theorem ContinuousReps.class_eq_add {k : Type u} {G : Type v} [Field k] [TopologicalSpace k]
    [ContinuousAdd k] [Monoid G] [TopologicalSpace G] {X Y Z : ContFDRep k G}
    (e : Z.obj ≃ₗ[k] X.obj × Y.obj)
    (he : ∀ g z, e (Z.obj.ρ g z) = (X.obj.ρ g (e z).1, Y.obj.ρ g (e z).2)) :
    (SplitK0.of Z : contRepRing k G) = SplitK0.of X + SplitK0.of Y := by
  have he' : ∀ g p, e.symm (X.obj.ρ g p.1, Y.obj.ρ g p.2) = Z.obj.ρ g (e.symm p) := fun g p ↦ by
    rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply]
  let b : BinaryBicone X Y :=
    { pt := Z
      fst := ObjectProperty.homMk (repHom (LinearMap.fst k _ _ ∘ₗ e.toLinearMap)
        fun g z ↦ congrArg Prod.fst (he g z))
      snd := ObjectProperty.homMk (repHom (LinearMap.snd k _ _ ∘ₗ e.toLinearMap)
        fun g z ↦ congrArg Prod.snd (he g z))
      inl := ObjectProperty.homMk (repHom (e.symm.toLinearMap ∘ₗ LinearMap.inl k _ _)
        fun g x ↦ (congrArg (fun y ↦ e.symm (X.obj.ρ g x, y)) (map_zero (Y.obj.ρ g)).symm).trans
          (he' g (x, 0)))
      inr := ObjectProperty.homMk (repHom (e.symm.toLinearMap ∘ₗ LinearMap.inr k _ _)
        fun g y ↦ (congrArg (fun x ↦ e.symm (x, Y.obj.ρ g y)) (map_zero (X.obj.ρ g)).symm).trans
          (he' g (0, y)))
      inl_fst := ObjectProperty.hom_ext _ (repHom_ext fun x ↦
        congrArg Prod.fst (e.apply_symm_apply (x, 0)))
      inl_snd := ObjectProperty.hom_ext _ (repHom_ext fun x ↦
        congrArg Prod.snd (e.apply_symm_apply (x, 0)))
      inr_fst := ObjectProperty.hom_ext _ (repHom_ext fun x ↦
        congrArg Prod.fst (e.apply_symm_apply (0, x)))
      inr_snd := ObjectProperty.hom_ext _ (repHom_ext fun x ↦
        congrArg Prod.snd (e.apply_symm_apply (0, x))) }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b
    (ObjectProperty.hom_ext _ (repHom_ext fun z ↦ by
      change e.symm ((e z).1, 0) + e.symm (0, (e z).2) = z
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      exact e.symm_apply_apply z))
  exact (SplitK0.of_congr (biprod.uniqueUpToIso X Y hb)).trans (SplitK0.of_biprod X Y)

variable {G : Type v} [Group G] [TopologicalSpace G]

/-! ### Real representations -/

section RealClass

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V]
  (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [DistribMulAction G W] [SMulCommClass G ℝ W] [ContinuousSMul G W]

variable (G) in
/-- A continuous real representation as an object of the category of representations. -/
def contRealRep : ContFDRep ℝ G :=
  ⟨FDRep.of (Representation.ofDistribMulAction ℝ G V), FDRep.isContinuous_iff.2 fun f _ ↦
    (LinearMap.continuous_of_finiteDimensional (F' := ℝ) (E := V) f).comp
      (continuous_id.fun_smul continuous_const)⟩

variable (G) in
/-- **The class in `RO(G)`** of a continuous real representation. -/
def contRealClass : contRepRing ℝ G := SplitK0.of (contRealRep G V)

variable {V W}

/-- Isomorphic real representations have the same class. -/
theorem contRealClass_congr (e : V ≃ₗ[ℝ] W) (he : ∀ (g : G) v, e (g • v) = g • e v) :
    contRealClass G V = contRealClass G W :=
  SplitK0.of_congr (ObjectProperty.isoMk _ (LinearEquiv.toFDRepIso
    (X := (contRealRep G V).obj) (Y := (contRealRep G W).obj) e he))

variable (V W) in
/-- The class of a direct sum. -/
theorem contRealClass_prod :
    contRealClass G (V × W) = contRealClass G V + contRealClass G W :=
  ContinuousReps.class_eq_add (LinearEquiv.refl ℝ (V × W)) fun _ _ ↦ rfl

/-- **For a compact group real representations with the same class in `RO(G)` are isomorphic.** -/
theorem exists_iso_of_contRealClass_eq [IsTopologicalGroup G] [CompactSpace G]
    (h : contRealClass G V = contRealClass G W) :
    ∃ e : V ≃ₗ[ℝ] W, ∀ (g : G) v, e (g • v) = g • e v := by
  obtain ⟨i⟩ := ContinuousReps.nonempty_iso_of_class_eq h
  have h1 : ∀ v, repLinearMap i.inv.hom (repLinearMap i.hom.hom v) = v := fun v ↦
    congrArg (fun f : contRealRep G V ⟶ contRealRep G V ↦ repLinearMap f.hom v) i.hom_inv_id
  have h2 : ∀ w, repLinearMap i.hom.hom (repLinearMap i.inv.hom w) = w := fun w ↦
    congrArg (fun f : contRealRep G W ⟶ contRealRep G W ↦ repLinearMap f.hom w) i.inv_hom_id
  exact ⟨.ofLinearMap (repLinearMap i.hom.hom) (repLinearMap i.inv.hom) (LinearMap.ext h2)
    (LinearMap.ext h1), repLinearMap_smul i.hom.hom⟩

end RealClass

/-- The class of the trivial representation `ℝⁿ`. -/
theorem contRealClass_trivialRep (n : ℕ) :
    contRealClass G (TrivialRep G n) = n • contRealClass G (TrivialRep G 1) := by
  have h : ∀ (m : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V], finrank ℝ V = m →
      (∀ (g : G) (v : V), g • v = v) → contRealClass G (TrivialRep G m) = contRealClass G V :=
    fun m V _ _ _ _ _ _ hm hV ↦ contRealClass_congr
      (LinearEquiv.ofFinrankEq _ _ ((finrank_trivialRep m).trans hm.symm)) fun g v ↦ (hV g _).symm
  induction n with
  | zero =>
    have h1 := h 0 (TrivialRep G 0 × TrivialRep G 0)
      (by rw [finrank_prod, finrank_trivialRep]) fun _ _ ↦ rfl
    rw [contRealClass_prod] at h1
    rw [zero_smul]
    exact left_eq_add.1 h1
  | succ n ih =>
    have h1 := h (n + 1) (TrivialRep G n × TrivialRep G 1)
      (by rw [finrank_prod, finrank_trivialRep, finrank_trivialRep]) fun _ _ ↦ rfl
    rw [h1, contRealClass_prod, ih, succ_nsmul]

/-! ### Forgetting the complex structure -/

omit [TopologicalSpace G] in
/-- The operators of the underlying real representation. -/
theorem realifyRep_ρ_apply (V : FDRep ℂ G) (g : G) (v : V) :
    (realifyRep V).ρ g v = V.ρ g v := Representation.restrictScalars_apply ℝ V.ρ g v

/-- The real representation of a continuous complex representation is continuous. -/
theorem isContinuous_realifyRep (X : ContFDRep ℂ G) :
    FDRep.isContinuous ℝ G (realifyRep X.obj) := FDRep.isContinuous_iff.2 fun f v ↦ by
  let b := finBasis ℂ X.obj
  let l : X.obj →ₗ[ℝ] ℝ := f
  have h : ∀ g, l (X.obj.ρ g v) = ∑ i, l (b.coord i (X.obj.ρ g v) • b i) := fun g ↦ by
    rw [← map_sum]
    exact congrArg l (b.sum_repr _).symm
  refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).congr fun g ↦
    (h g).symm.trans (congrArg l (realifyRep_ρ_apply X.obj g v).symm)
  let m : ℂ →ₗ[ℝ] ℝ := l ∘ₗ (LinearMap.toSpanSingleton ℂ X.obj (b i)).restrictScalars ℝ
  exact (m.continuous_of_finiteDimensional).comp
    (FDRep.isContinuous_iff.1 X.property (b.coord i) v)

variable (G) in
/-- **Forgetting the complex structure** of a continuous representation. -/
def contRealifyFunctor : ContFDRep ℂ G ⥤ ContFDRep ℝ G where
  obj X := ⟨realifyRep X.obj, isContinuous_realifyRep X⟩
  map f := ObjectProperty.homMk (repHom (X := realifyRep _) (Y := realifyRep _)
    ((repLinearMap f.hom).restrictScalars ℝ) fun g x ↦
      (congrArg (repLinearMap f.hom) (realifyRep_ρ_apply _ g x)).trans
        ((repLinearMap_smul f.hom g x).trans (realifyRep_ρ_apply _ g _).symm))
  map_id _ := ObjectProperty.hom_ext _ (repHom_ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (repHom_ext fun _ ↦ rfl)

instance : (contRealifyFunctor G).Additive where
  map_add := ObjectProperty.hom_ext _ (repHom_ext fun _ ↦ rfl)

variable (G) in
/-- **The homomorphism `R(G) → RO(G)`** which forgets the complex structure of a continuous
representation. -/
def contRealification : (continuous G).RepGroup →+ contRepRing ℝ G :=
  (SplitK0.map (contRealifyFunctor G)).comp contRepRingEquiv.symm.toAddMonoidHom

/-- The class of a complex representation `V` maps to the class of the underlying real
representation. -/
theorem contRealification_classOf {V : ComplexRep G} (hV : V ∈ continuous G)
    [ContinuousSMul G V] : contRealification G (classOf hV) = contRealClass G V := by
  refine (congrArg (SplitK0.map (contRealifyFunctor G))
    ((AddEquiv.symm_apply_eq _).2 (contRepRingEquiv_of_toContFDRep hV).symm)).trans ?_
  refine (SplitK0.map_of (contRealifyFunctor G) (toContFDRep hV)).trans
    (SplitK0.of_congr (ObjectProperty.isoMk _ (LinearEquiv.toFDRepIso
      (X := realifyRep (toContFDRep hV).obj) (Y := (contRealRep G V).obj)
        (LinearEquiv.refl ℝ V) fun g v ↦ ?_)))
  exact realifyRep_ρ_apply (toContFDRep hV).obj g v

variable (G) in
/-- The homomorphism `ℤ → RO(G)`, which maps `1` to the trivial one-dimensional representation. -/
def contRealInt : ℤ →+ contRepRing ℝ G := zmultiplesHom _ (contRealClass G (TrivialRep G 1))

variable (G) in
/-- **The homomorphism `R(G) × ℤ → RO(G)`**: it forgets the complex structure and maps `1 ∈ ℤ` to
the trivial one-dimensional representation. -/
def contGradingToReal : (continuous G).RepGroup × ℤ →+ contRepRing ℝ G :=
  (contRealification G).coprod (contRealInt G)

/-- On `R(G)` the homomorphism forgets the complex structure. -/
theorem contGradingToReal_fst (x : (continuous G).RepGroup) :
    contGradingToReal G (x, 0) = contRealification G x := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, add_zero]

/-- On `ℤ` the homomorphism is `n ↦ n [ℝ]`. -/
theorem contGradingToReal_snd (n : ℤ) : contGradingToReal G (0, n) = contRealInt G n := by
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  rw [map_zero, zero_add]

/-- The space of a pair `(V, n)` over the continuous representations is a continuous
representation. -/
theorem continuousSMul_gradedRep (A : GradedRepOver (continuous G)) : ContinuousSMul G A.Space :=
  have := mem_continuous_iff.1 A.mem
  inferInstanceAs (ContinuousSMul G (A.rep × TrivialRep G A.n))

/-- The class of `V ⊕ ℝⁿ` in `RO(G)` is the image of the degree `(V, n)`. -/
theorem contGradingToReal_degree (A : GradedRepOver (continuous G)) [ContinuousSMul G A.Space] :
    contGradingToReal G A.degree = contRealClass G A.Space := by
  have := mem_continuous_iff.1 A.mem
  refine (AddMonoidHom.coprod_apply _ _ _).trans ?_
  refine Eq.trans ?_ (contRealClass_prod (G := G) A.rep (TrivialRep G A.n)).symm
  refine congrArg₂ (· + ·) (contRealification_classOf A.mem) ?_
  rw [contRealClass_trivialRep]
  exact natCast_zsmul _ _

section Compact

variable [IsTopologicalGroup G] [CompactSpace G]

/-- **The real isomorphism** of an element of the kernel of `R(G) × ℤ → RO(G)`, for a compact
group. -/
theorem exists_realIso_of_contDegree {P : DegreePairOver (continuous G)}
    (h : contGradingToReal G P.degree = 0) :
    ∃ e : P.1.Space ≃ₗ[ℝ] P.2.Space, ∀ (g : G) v, e (g • v) = g • e v := by
  have := continuousSMul_gradedRep P.1
  have := continuousSMul_gradedRep P.2
  refine exists_iso_of_contRealClass_eq ?_
  rwa [DegreePairOver.degree, map_sub, contGradingToReal_degree, contGradingToReal_degree,
    sub_eq_zero] at h

/-- The group of the continuous complex representations of a compact group is free. -/
instance free_repGroup : Module.Free ℤ (continuous G).RepGroup :=
  .of_equiv (contRepRingEquiv (G := G)).toIntLinearEquiv

/-- Subgroups of the group of degrees `R(G) × ℤ` of a compact group are free. -/
instance free_addSubgroup_degrees (K : AddSubgroup ((continuous G).RepGroup × ℤ)) :
    Module.Free ℤ K := by
  have h : Module.Free ℤ (AddSubgroup.toIntSubmodule K) :=
    Submodule.free_of_isPrincipalIdealRing _
  let e : AddSubgroup.toIntSubmodule K ≃+ K := .refl _
  exact .of_equiv e.toIntLinearEquiv

end Compact

/-! ### The dimension -/

variable (G) in
/-- **The homomorphism `RO(G) → ℤ`**, `V ↦ dim_ℝ V`. -/
def contRealDimension : contRepRing ℝ G →+ ℤ :=
  (realDimension G).comp (SplitK0.map (FDRep.isContinuous ℝ G).ι)

/-- The homomorphism `RO(G) → ℤ` maps the class of `V` to `dim_ℝ V`. -/
theorem contRealDimension_contRealClass (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] [ContinuousSMul G V] :
    contRealDimension G (contRealClass G V) = finrank ℝ V :=
  (congrArg (realDimension G) (SplitK0.map_of _ _)).trans (realDimension_realClass V)

end TopComb
