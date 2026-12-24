module

public import TopComb.Mackey.CoefficientSystems.OrdinaryTransformation
public import TopComb.AdditiveInvariant.GComplex.OneCell

/-!
# Homomorphisms of coefficient systems and transformations of ordinary homology theories

For a finite group `G` and an ordinary equivariant homology theory `E` the functor
`S ↦ E_0(S)` on the transitive `G`-sets is the coefficient system of `E`.

* `CoefficientHom.transformation`: a natural transformation `f` from a functor `N` to the
  coefficient system of `E` induces a transformation of homology theories `H_*(-; N) → E` on all
  pairs of `G`-spaces, which is `f` on the transitive `G`-sets
  (`CoefficientHom.transformation_unit`);
* `bijective_transformation_of_finite`: it is an isomorphism on the finite relative `G`-complexes
  if `f` is an isomorphism;
* `TransformationOn`, `CoefficientHom.classify`: hence every homomorphism from the coefficient
  system of `E` to the coefficient system of `E'` is induced by a transformation `E → E'` on the
  finite relative `G`-complexes, which is an isomorphism if the homomorphism is one;
* `Transformation.eq_of_finite`: two transformations `E → E'` which agree on the homogeneous spaces
  agree on the finite relative `G`-complexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Opposite HomologicalComplex

namespace TopComb

universe u w w' w₀

/-- **Homomorphisms on homology from relations**: a relation between chains and elements of `B`
which is additive, defined on all cycles and zero on boundaries gives a homomorphism from the
homology to `B`. -/
theorem exists_homologyHom_of_relation (K : ChainComplex (ModuleCat.{w} ℤ) ℕ) (n : ℕ) {B : Type*}
    [AddCommGroup B] (R : K.X n → B → Prop) (hadd : ∀ {z z' c c'}, R z c → R z' c' →
      R (z + z') (c + c')) (hneg : ∀ {z c}, R z c → R (-z) (-c))
    (htot : ∀ z, (∀ m, K.d n m z = 0) → ∃ c, R z c)
    (hb : ∀ (y : K.X (n + 1)) c, R (K.d (n + 1) n y) c → c = 0) :
    ∃ φ : K.homology n →+ B, ∀ (z : K.cycles n) c, R (K.iCycles n z) c →
      φ (K.homologyπ n z) = c := by
  have hu : ∀ {z c c'}, R z c → R z c' → c = c' := fun {z c c'} h h' => by
    have h1 := hadd h (hneg h')
    rw [add_neg_cancel, ← map_zero (K.d (n + 1) n).hom, ← sub_eq_add_neg] at h1
    exact sub_eq_zero.1 (hb 0 _ h1)
  choose φ hφ using fun z : K.cycles n => htot (K.iCycles n z) fun m =>
    K.moduleCat_d_iCycles_apply n m z
  let ψ : K.cycles n →+ B := AddMonoidHom.mk' φ fun x y => hu (hφ (x + y)) (by
    rw [map_add]
    exact hadd (hφ x) (hφ y))
  refine ⟨(K.homologyπ n).hom.toAddMonoidHom.liftOfSurjective (K.moduleCat_homologyπ_surjective n)
    ⟨ψ, fun z hz => ?_⟩, fun z c h => ?_⟩
  · obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff (m := n + 1) (by simp) z).1 hz
    refine hb y _ ?_
    have h1 := hφ z
    rw [← hy, moduleCat_iCycles_toCycles_apply] at h1
    rw [← hy]
    exact h1
  · exact (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans (hu (hφ z) h)

variable {G : Type u} [Group G]

open GSpacePair FinGSet SimplexFamily EquivariantHomologyTheory CoefficientSystem

namespace CoefficientHom

variable {N : OrbitSets G ⥤ ModuleCat.{w'} ℤ} {E : EquivariantHomologyTheory.{u, w} G}
  (f : CoefficientHom N E) (hE : E.IsOrdinary) {P Q : GSpacePair G}

theorem exists_homologyHom (P : GSpacePair G) (n : ℕ) (hE : E.IsOrdinary) :
    ∃ φ : ((chains N).obj P).homology n →+ (E.h (simplexDegree 0 n)).obj P,
      ∀ (z : ((chains N).obj P).cycles n) c, f.Represents n (((chains N).obj P).iCycles n z) c →
        φ (((chains N).obj P).homologyπ n z) = c :=
  exists_homologyHom_of_relation _ n (f.Represents n) (fun h h' => Represents.add f h h')
    (fun h => Represents.neg f h) (f.exists_represents hE n)
    fun y _ h => Represents.eq_zero_of_boundary f hE y h

/-- The homomorphism `H_n(X, A; N) → E_n(X, A)`. -/
def homologyHom (P : GSpacePair G) (n : ℕ) :
    ((chains N).obj P).homology n →+ (E.h (simplexDegree 0 n)).obj P :=
  (f.exists_homologyHom P n hE).choose

theorem homologyHom_eq {n : ℕ} (z : ((chains N).obj P).cycles n) {c}
    (h : f.Represents n (((chains N).obj P).iCycles n z) c) :
    f.homologyHom hE P n (((chains N).obj P).homologyπ n z) = c :=
  (f.exists_homologyHom P n hE).choose_spec z c h

theorem exists_represents_cycle {n : ℕ} (z : ((chains N).obj P).cycles n) :
    f.Represents n (((chains N).obj P).iCycles n z)
      (f.homologyHom hE P n (((chains N).obj P).homologyπ n z)) := by
  obtain ⟨c, hc⟩ := f.exists_represents hE n (((chains N).obj P).iCycles n z) fun m =>
    ((chains N).obj P).moduleCat_d_iCycles_apply n m z
  rwa [f.homologyHom_eq hE z hc]

theorem homologyHom_map (h : P ⟶ Q) (n : ℕ) (x : ((chains N).obj P).homology n) :
    f.homologyHom hE Q n (homologyMap ((chains N).map h) n x) =
      E.push _ h (f.homologyHom hE P n x) := by
  obtain ⟨z, rfl⟩ := ((chains N).obj P).moduleCat_homologyπ_surjective n x
  rw [moduleCat_homologyMap_homologyπ]
  refine f.homologyHom_eq hE _ ?_
  rw [moduleCat_iCycles_cyclesMap_apply]
  exact Represents.map f (f.exists_represents_cycle hE z) h

variable [Finite G]

theorem homologyHom_δ (P : GSpacePair G) (n : ℕ) (x : ((chains N).obj P).homology (n + 1)) :
    f.homologyHom hE _ n (((homologicalFunctor_chains N).shortExact P).δ (n + 1) n rfl x) =
      E.bd (simplexDegree 0 n) P (f.homologyHom hE P (n + 1) x) := by
  let S := ShortComplex.mk _ _ ((homologicalFunctor_chains N).comp_zero P)
  have hS : S.ShortExact := (homologicalFunctor_chains N).shortExact P
  obtain ⟨z₃, rfl⟩ := S.X₃.moduleCat_homologyπ_surjective (n + 1) x
  have hd := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS
  obtain ⟨x₂, hx₂⟩ :=
    (ModuleCat.epi_iff_surjective _).1 (hd (n + 1)).epi_g (S.X₃.iCycles (n + 1) z₃)
  have h0 : S.g.f n (S.X₂.d (n + 1) n x₂) = 0 := by
    refine (Hom.comm_apply S.g (n + 1) n x₂).symm.trans ?_
    exact (congrArg (S.X₃.d (n + 1) n) hx₂).trans (S.X₃.moduleCat_d_iCycles_apply (n + 1) n z₃)
  obtain ⟨x₁, hx₁⟩ := (ShortComplex.moduleCat_exact_iff _).1 (hd n).exact _ h0
  have hx₁ : S.f.f n x₁ = S.X₂.d (n + 1) n x₂ := hx₁
  let j := (ComplexShape.down ℕ).next n
  have hd₁ : S.X₁.d n j x₁ = 0 := (ModuleCat.mono_iff_injective _).1 (hd j).mono_f (by
    refine (Hom.comm_apply S.f n _ x₁).symm.trans ?_
    rw [hx₁]
    refine Eq.trans ?_ (map_zero _).symm
    exact ConcreteCategory.congr_hom (S.X₂.d_comp_d (n + 1) n _) x₂)
  let z₁ := S.X₁.moduleCatCyclesMk x₁ _ rfl hd₁
  have hz₁ : S.X₁.iCycles n z₁ = x₁ := iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have e1 := hS.moduleCat_δ_homologyπ (n + 1) n rfl z₃ x₂ hx₂ z₁ ((congrArg _ hz₁).trans hx₁)
  have h1 := f.exists_represents_cycle hE z₁
  rw [hz₁] at h1
  obtain ⟨c, hc, hc'⟩ := f.exists_represents_bd x₂ x₁ hx₁ h1 hE
  refine (congrArg (f.homologyHom hE _ n) e1).trans ?_
  rw [← hc']
  refine congrArg (E.bd (simplexDegree 0 n) P) (f.homologyHom_eq hE z₃ ?_).symm
  exact hx₂ ▸ hc

theorem simplexDegree_zero (n : ℕ) : simplexDegree 0 n = Int.ofNat n :=
  (simplexDegree_eq 0 n).trans (zero_add _)

/-- The homomorphisms `H_q(X, A; N) → E_q(X, A)` in all degrees. -/
def transformationApp : ∀ (q : ℤ) (P : GSpacePair G),
    ((homologyTheory N).h q).obj P →+ (E.h q).obj P
  | Int.ofNat n, P => (E.degreeCast (simplexDegree_zero n) P).toAddMonoidHom.comp
      (f.homologyHom hE P n)
  | Int.negSucc _, _ => 0

theorem transformationApp_map (q : ℤ) (h : P ⟶ Q) (x : ((homologyTheory N).h q).obj P) :
    f.transformationApp hE q Q ((homologyTheory N).push q h x) =
      E.push q h (f.transformationApp hE q P x) := by
  cases q with
  | ofNat n => exact (congrArg _ (f.homologyHom_map hE h n x)).trans (E.degreeCast_push _ h _)
  | negSucc n => exact (map_zero (E.push _ h)).symm

theorem transformationApp_δ_zero (P : GSpacePair G) (x : ((homologyTheory N).h 0).obj P) :
    E.bd (-1) P (f.transformationApp hE 0 P x) = 0 := by
  obtain ⟨y, rfl⟩ := (homologicalFunctor_chains N).surjective_zero P x
  refine (congrArg (E.bd (-1) P) (f.transformationApp_map hE 0 P.toPairMap y)).trans ?_
  exact (E.ex_pair (-1) P _).2 ⟨_, rfl⟩

/-- **The transformation of homology theories induced by a homomorphism of coefficient systems**
from the homology theory with coefficients in `N` to an ordinary theory `E`, on all pairs of
`G`-spaces. -/
def transformation : Transformation (homologyTheory N) E where
  app := f.transformationApp hE
  naturality q _ _ h x := f.transformationApp_map hE q h x
  app_δ
    | Int.ofNat n, P, x => (congrArg _ (f.homologyHom_δ hE P n x)).trans
        (E.degreeCast_bd (simplexDegree_zero n) (simplexDegree_zero (n + 1)) P _)
    | Int.negSucc 0, P, x => (f.transformationApp_δ_zero hE P x).symm
    | Int.negSucc (n + 1), P, _ =>
        ((congrArg (E.bd (Int.negSucc (n + 1)) P) (map_zero _)).trans (map_zero _)).symm

variable (N) in
/-- The cycle of the constant singular `0`-simplices with values in a transitive `G`-set `S`. -/
def unitCycle (S : OrbitSets G) (m : N.obj S) : ((chains N).obj (discrete S.obj.V)).cycles 0 :=
  ((chains N).obj (discrete S.obj.V)).moduleCatCyclesMk
    (gen N _ 0 S ((discrete S.obj.V).constSimplex 0) m) 0 (by simp) (by
      rw [((chains N).obj (discrete S.obj.V)).shape 0 0 (by simp)]
      rfl)

omit [Finite G] in
theorem iCycles_unitCycle (S : OrbitSets G) (m : N.obj S) :
    ((chains N).obj (discrete S.obj.V)).iCycles 0 (unitCycle N S m) =
      gen N _ 0 S ((discrete S.obj.V).constSimplex 0) m :=
  iCycles_moduleCatCyclesMk _ _ _ _ _ _

variable (N) in
/-- The class of the constant singular `0`-simplices with values in a transitive `G`-set `S`. -/
def unit (S : OrbitSets G) : N.obj S →+ ((homologyTheory N).h 0).obj (discrete S.obj.V) :=
  (((chains N).obj (discrete S.obj.V)).homologyπ 0).hom.toAddMonoidHom.comp
    (AddMonoidHom.mk' (unitCycle N S) fun x y =>
      ((chains N).obj (discrete S.obj.V)).moduleCat_iCycles_injective 0 (by
        rw [map_add, iCycles_unitCycle, iCycles_unitCycle, iCycles_unitCycle, map_add]))

/-- **The transformation is the given homomorphism on the transitive `G`-sets.** -/
theorem transformation_unit (S : OrbitSets G) (m : N.obj S) :
    (f.transformation hE).app 0 (discrete S.obj.V) (unit N S m) = f.app S m := by
  let P : GSpacePair G := discrete S.obj.V
  let α := P.constSimplex 0
  let W := generated α
  have : Finite S.obj.V := inferInstance
  refine f.homologyHom_eq hE (P := P) (n := 0) _ ?_
  refine ⟨W, isFinite_generated (S := S.obj.V) α,
    E.push 0 (simplexSetOf _ _ α (mem_generated α)) (f.app S m),
    E.cellClass 0 W (ofSub P) 0 (E.push 0 (simplexSetOf _ _ α (mem_generated α)) (f.app S m)),
    ?_, E.push_id _ _, ?_⟩
  · refine Eq.trans ?_ (congrArg (f.chainClass P 0) (iCycles_unitCycle S m)).symm
    exact (E.push_push 0 _ _ _).trans (f.chainClass_gen (P := P) 0 S α m).symm
  · refine (E.push_push 0 _ (evalMap P W 1) _).trans ((E.push_push 0 _ _ _).trans
      ((E.push_push 0 _ _ _).trans ?_))
    refine Eq.trans ?_ (E.push_id 0 (f.app S m))
    exact congrArg (fun φ => E.push 0 φ (f.app S m)) (hom_ext fun s => rfl)

/-- The map `T → S` of a `G`-map from `T` to the singular simplices of the discrete space `S`. -/
def valueMap {S T : OrbitSets G} {n : ℕ}
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex n) : T ⟶ S :=
  ObjectProperty.homMk (homOf (((discrete S.obj.V).simplexValue n).comp α))

omit [Finite G] in
theorem valueMap_eq {S T : OrbitSets G} {n : ℕ}
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex n) (φ : T ⟶ S)
    (h : ∀ t, α t (Classical.arbitrary _) = BurnsideCat.toHom φ.hom t) : valueMap α = φ :=
  ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom h)

omit [Finite G] in
theorem valueMap_comp {S T T' : OrbitSets G} {n : ℕ} (g : T' ⟶ T)
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex n) :
    valueMap (α.comp (BurnsideCat.toHom g.hom)) = g ≫ valueMap α :=
  valueMap_eq _ _ fun _ => rfl

omit [Finite G] in
theorem gen_valueMap {S T : OrbitSets G} {n : ℕ}
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex n) (m : N.obj T) :
    gen N _ n T α m = gen N _ n S ((discrete S.obj.V).constSimplex n) (N.map (valueMap α) m) := by
  refine Eq.trans ?_ (gen_map N (valueMap α) ((discrete S.obj.V).constSimplex n) m)
  exact congrArg (fun β => gen N (discrete S.obj.V) n T β m)
    (MulActionHom.ext fun t => ((discrete S.obj.V).constSimplex_simplexValue n (α t)).symm)

variable (N) in
/-- The homomorphism `C_n(S; N) → N(S)`, `α ⊗ m ↦ α_* m`. -/
def chainValue (S : OrbitSets G) (n : ℕ) : ((chains N).obj (discrete S.obj.V)).X n →+ N.obj S :=
  chainLift (fun _ α => (N.map (valueMap α)).hom.toAddMonoidHom)
    (fun _ _ h => (notMem_empty _ (h (orbitBase _) (Classical.arbitrary _))).elim)
    fun g α m => (congrArg (fun φ => N.map φ m) (valueMap_comp g α)).trans
      (ConcreteCategory.congr_hom (N.map_comp g (valueMap α)) m)

omit [Finite G] in
theorem chainValue_gen {S T : OrbitSets G} {n : ℕ}
    (α : T.obj.V →[G] (discrete S.obj.V : GSpacePair G).Simplex n) (m : N.obj T) :
    chainValue N S n (gen N _ n T α m) = N.map (valueMap α) m :=
  chainLift_gen (B := N.obj S) (fun _ α => (N.map (valueMap α)).hom.toAddMonoidHom) _
    (fun g α m => (congrArg (fun φ => N.map φ m) (valueMap_comp g α)).trans
      (ConcreteCategory.congr_hom (N.map_comp g (valueMap α)) m)) T α m

omit [Finite G] in
theorem chainValue_d (S : OrbitSets G) (y : ((chains N).obj (discrete S.obj.V)).X 1) :
    chainValue N S 0 (((chains N).obj (discrete S.obj.V)).d 1 0 y) = 0 := by
  refine DFunLike.congr_fun (f := (chainValue N S 0).comp
    (((chains N).obj (discrete S.obj.V)).d 1 0).hom.toAddMonoidHom) (g := 0)
    (chain_hom_ext fun T α m => ?_) y
  refine (congrArg (chainValue N S 0) (d_gen N T α m)).trans ?_
  have h : ∀ i, chainValue N S 0 (gen N _ 0 T (((discrete S.obj.V).face 0 i).comp α) m) =
      N.map (valueMap α) m := fun i => by
    refine (chainValue_gen _ m).trans (congrArg (fun φ : T ⟶ S => N.map φ m) ?_)
    refine valueMap_eq _ _ fun t => ?_
    exact (discrete S.obj.V).simplex_eq_const 1 (α t) _ _
  rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, h, h]
  simp

/-- **The coefficients of the theory with coefficients in `N`**: `N(S) ≅ H_0(S; N)`. -/
theorem bijective_unit (S : OrbitSets G) : Function.Bijective (unit N S) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
    obtain ⟨y, hy⟩ := (((chains N).obj (discrete S.obj.V)).moduleCat_homologyπ_eq_zero_iff
      (m := 1) (by simp) _).1 hm
    have h1 := congrArg (((chains N).obj (discrete S.obj.V)).iCycles 0) hy
    rw [moduleCat_iCycles_toCycles_apply] at h1
    have h2 := (chainValue_d S y).symm.trans
      (congrArg (chainValue N S 0) (h1.trans (iCycles_unitCycle S m)))
    refine Eq.trans ?_ (h2.trans (chainValue_gen _ m)).symm
    refine (ConcreteCategory.congr_hom (N.map_id S) m).symm.trans ?_
    exact congrArg (fun φ => N.map φ m) (valueMap_eq _ (𝟙 S) fun _ => rfl).symm
  · intro x
    obtain ⟨z, rfl⟩ := ((chains N).obj (discrete S.obj.V)).moduleCat_homologyπ_surjective 0 x
    obtain ⟨m, hm⟩ : ∃ m, ((chains N).obj (discrete S.obj.V)).iCycles 0 z =
        gen N _ 0 S ((discrete S.obj.V).constSimplex 0) m := by
      refine chain_induction (p := fun z => ∃ m, z =
        gen N _ 0 S ((discrete S.obj.V).constSimplex 0) m) ⟨0, (map_zero _).symm⟩ ?_ ?_ ?_ _
      · rintro _ _ ⟨m, rfl⟩ ⟨m', rfl⟩
        exact ⟨m + m', (map_add _ _ _).symm⟩
      · rintro _ ⟨m, rfl⟩
        exact ⟨-m, (map_neg _ _).symm⟩
      · exact fun T α m => ⟨_, gen_valueMap α m⟩
    refine ⟨m, congrArg (((chains N).obj (discrete S.obj.V)).homologyπ 0)
      (((chains N).obj (discrete S.obj.V)).moduleCat_iCycles_injective 0 ?_)⟩
    exact (iCycles_unitCycle S m).trans hm.symm

end CoefficientHom

/-! ### The coefficient system of a theory and the classification -/

namespace EquivariantHomologyTheory

variable (E : EquivariantHomologyTheory.{u, w} G) (E' : EquivariantHomologyTheory.{u, w'} G)

/-- **The coefficient system** `S ↦ E_0(S)` of an equivariant homology theory, on the category of
the transitive finite `G`-sets. -/
def coefficientSystem : OrbitSets G ⥤ ModuleCat.{w} ℤ :=
  orbitInclusion G ⋙ discreteFunctor G ⋙ E.h 0

/-- The identity of the coefficient system of `E`. -/
def coefficientId : CoefficientHom E.coefficientSystem E where
  app _ := AddMonoidHom.id _
  naturality _ _ := rfl

/-- The homomorphism of coefficient systems given by a transformation of homology theories. -/
def Transformation.onCoefficients {E : EquivariantHomologyTheory.{u, w} G}
    {E' : EquivariantHomologyTheory.{u, w'} G} (φ : Transformation E E') :
    CoefficientHom E.coefficientSystem E' where
  app S := φ.app 0 (discrete S.obj.V)
  naturality f m := φ.naturality 0 (discreteMap (BurnsideCat.toHom f.hom)) m

variable [Finite G]

/-- The transitive `G`-set `G/H`. -/
def homogeneousOrbit (H : Subgroup G) : OrbitSets G :=
  ⟨finObj G (G ⧸ H), ((1 : G) : G ⧸ H), fun t : G ⧸ H => MulAction.exists_smul_eq G _ t⟩

variable {E E'}

/-- **The transformation `H_*(-; N) → E` is an isomorphism on the finite relative `G`-complexes** if
the homomorphisms `N(G/H) → E_0(G/H)` are isomorphisms (tom Dieck, p. 161). -/
theorem _root_.TopComb.CoefficientHom.bijective_transformation_of_finite
    {N : OrbitSets G ⥤ ModuleCat.{w'} ℤ} (f : CoefficientHom N E) (hE : E.IsOrdinary)
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H)))
    [TopologicalSpace G] [DiscreteTopology G] {X : Type u} [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {C D : Set X} (K : RelGCWComplex G C D) [Finite (Σ n, K.cell n)] (q : ℤ) :
    Function.Bijective ((f.transformation hE).app q K.spacePair) :=
  (f.transformation hE).bijective_of_finite_ordinary K (isOrdinary_homologyTheory N) hE
    (fun H => by
      have h1 := CoefficientHom.bijective_unit (N := N) (homogeneousOrbit H)
      have h2 : (f.transformation hE).app 0 (discrete (homogeneousOrbit H).obj.V) ∘
          CoefficientHom.unit N (homogeneousOrbit H) = f.app (homogeneousOrbit H) :=
        funext (f.transformation_unit hE _)
      exact (Function.Bijective.of_comp_iff _ h1).1 (h2 ▸ hf H)) q

/-- **The finite relative `G`-complexes**, up to isomorphism of pairs. This contains the pairs
`(X, A)` of a finite `G`-complex and a subcomplex. -/
def IsFiniteRelComplex [TopologicalSpace G] (P : GSpacePair G) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : MulAction G X) (_ : ContinuousSMul G X)
    (C D : Set X) (K : RelGCWComplex G C D), Finite (Σ n, K.cell n) ∧ Nonempty (K.spacePair ≅ P)

variable (E E') in
/-- **A natural transformation of homology theories on a class of pairs**: homomorphisms
`E_q(X, A) → E'_q(X, A)` for the pairs of the class, natural for the `G`-maps between them and
compatible with the connecting homomorphisms. -/
structure TransformationOn (p : GSpacePair G → Prop) where
  /-- The homomorphisms `E_q(X, A) → E'_q(X, A)`. -/
  app : ∀ (q : ℤ) (P : GSpacePair G), p P → (E.h q).obj P →+ (E'.h q).obj P
  naturality : ∀ (q : ℤ) {P Q : GSpacePair G} (hP : p P) (hQ : p Q) (f : P ⟶ Q) (x : (E.h q).obj P),
    app q Q hQ (E.push q f x) = E'.push q f (app q P hP x)
  app_δ : ∀ (q : ℤ) (P : GSpacePair G) (hP : p P) (hA : p ((absSub G).obj P))
    (x : (E.h (q + 1)).obj P),
      app q ((absSub G).obj P) hA (E.bd q P x) = E'.bd q P (app (q + 1) P hP x)

variable (hE : E.IsOrdinary) (hE' : E'.IsOrdinary)

theorem bijective_transformation_coefficientId [TopologicalSpace G] [DiscreteTopology G]
    {P : GSpacePair G} (hP : IsFiniteRelComplex P) (q : ℤ) :
    Function.Bijective ((E.coefficientId.transformation hE).app q P) := by
  obtain ⟨X, _, _, _, C, D, K, _, ⟨e⟩⟩ := hP
  refine ((E.coefficientId.transformation hE).bijective_iff_of_push q e.hom ?_ ?_).1
    (E.coefficientId.bijective_transformation_of_finite hE (fun _ => Function.bijective_id) K q)
  · exact (homologyTheory E.coefficientSystem).excisiveMaps.of_iso e q
  · exact E.excisiveMaps.of_iso e q

theorem isFiniteRelComplex_discrete [TopologicalSpace G] [DiscreteTopology G] (H : Subgroup G) :
    IsFiniteRelComplex (discrete (G ⧸ H) : GSpacePair G) := by
  refine ⟨G ⧸ H, inferInstance, inferInstance, inferInstance, univ, ∅,
    orbitComplex H (isClosed_discrete _),
    (FiniteGComplex.orbit H (isClosed_discrete _)).finite, ⟨?_⟩⟩
  have : DiscreteTopology (orbitComplex H (isClosed_discrete _)).spacePair.carrier :=
    inferInstanceAs (DiscreteTopology (univ : Set (G ⧸ H)))
  exact isoOfDiscrete (Equiv.Set.univ (G ⧸ H)) (fun _ _ => rfl) fun _ => Iff.rfl

/-- **The transformation `φ' ∘ φ⁻¹`** on a class of pairs on which the values of `φ` are
isomorphisms. -/
def TransformationOn.ofZigzag {B : EquivariantHomologyTheory.{u, w₀} G}
    (φ : Transformation B E) (φ' : Transformation B E') (p : GSpacePair G → Prop)
    (h : ∀ P, p P → ∀ q, Function.Bijective (φ.app q P)) : TransformationOn E E' p where
  app q P hP := (φ'.app q P).comp (AddEquiv.ofBijective (φ.app q P) (h P hP q)).symm.toAddMonoidHom
  naturality q P Q hP hQ f x := by
    obtain ⟨x, rfl⟩ := (h P hP q).2 x
    refine Eq.trans ?_ ((φ'.naturality q f x).trans (congrArg (fun y => E'.push q f (φ'.app q P y))
      ((AddEquiv.ofBijective (φ.app q P) (h P hP q)).symm_apply_apply x).symm))
    refine congrArg (φ'.app q Q) ((AddEquiv.symm_apply_eq _).2 ?_)
    exact (φ.naturality q f x).symm
  app_δ q P hP hA x := by
    obtain ⟨x, rfl⟩ := (h P hP (q + 1)).2 x
    refine Eq.trans ?_ ((φ'.app_δ q P x).trans (congrArg (fun y => E'.bd q P (φ'.app (q + 1) P y))
      ((AddEquiv.ofBijective (φ.app (q + 1) P) (h P hP (q + 1))).symm_apply_apply x).symm))
    refine congrArg (φ'.app q _) ((AddEquiv.symm_apply_eq _).2 ?_)
    exact (φ.app_δ q P x).symm

omit [Finite G] in
theorem TransformationOn.ofZigzag_app {B : EquivariantHomologyTheory.{u, w₀} G}
    (φ : Transformation B E) (φ' : Transformation B E') (p : GSpacePair G → Prop)
    (h : ∀ P, p P → ∀ q, Function.Bijective (φ.app q P)) (q : ℤ) (P : GSpacePair G) (hP : p P)
    (x : (B.h q).obj P) : (ofZigzag φ φ' p h).app q P hP (φ.app q P x) = φ'.app q P x :=
  congrArg (φ'.app q P) ((AddEquiv.ofBijective (φ.app q P) (h P hP q)).symm_apply_apply x)

section Classification

variable [TopologicalSpace G] [DiscreteTopology G] (f : CoefficientHom E.coefficientSystem E')

/-- **The natural transformation of a homomorphism of coefficient systems** (tom Dieck, p. 161): let
`E` and `E'` be ordinary equivariant homology theories. A natural transformation
`E_0(G/H) → E'_0(G/H)` on the transitive `G`-sets extends to a natural transformation `E → E'` on
the finite relative `G`-complexes, compatible with the connecting homomorphisms. -/
def _root_.TopComb.CoefficientHom.classify : TransformationOn E E' IsFiniteRelComplex :=
  .ofZigzag (E.coefficientId.transformation hE) (f.transformation hE') _
    fun _ hP => bijective_transformation_coefficientId hE hP

/-- The transformation of a homomorphism `f` of coefficient systems is `f` on the homogeneous
spaces. -/
theorem _root_.TopComb.CoefficientHom.classify_discrete (S : OrbitSets G)
    (hP : IsFiniteRelComplex (discrete S.obj.V)) (m : E.coefficientSystem.obj S) :
    (f.classify hE hE').app 0 (discrete S.obj.V) hP m = f.app S m := by
  have h1 := E.coefficientId.transformation_unit hE S m
  refine Eq.trans ?_ (f.transformation_unit hE' S m)
  refine Eq.trans ?_ (TransformationOn.ofZigzag_app _ (f.transformation hE') _
    (fun _ hP => bijective_transformation_coefficientId hE hP) 0 _ hP _)
  exact congrArg ((f.classify hE hE').app 0 (discrete S.obj.V) hP) h1.symm

/-- **An isomorphism of the coefficient systems induces an isomorphism of the theories** on the
finite relative `G`-complexes. -/
theorem _root_.TopComb.CoefficientHom.bijective_classify
    (hf : ∀ H : Subgroup G, Function.Bijective (f.app (homogeneousOrbit H))) (q : ℤ)
    {P : GSpacePair G} (hP : IsFiniteRelComplex P) :
    Function.Bijective ((f.classify hE hE').app q P hP) := by
  have h1 : Function.Bijective ((f.transformation hE').app q P) := by
    obtain ⟨X, _, _, _, C, D, K, _, ⟨e⟩⟩ := hP
    refine ((f.transformation hE').bijective_iff_of_push q e.hom ?_ ?_).1
      (f.bijective_transformation_of_finite hE' hf K q)
    · exact (homologyTheory E.coefficientSystem).excisiveMaps.of_iso e q
    · exact E'.excisiveMaps.of_iso e q
  exact h1.comp (AddEquiv.bijective _)

end Classification

/-! ### Uniqueness -/

section Uniqueness

variable {N : OrbitSets G ⥤ ModuleCat.{w₀} ℤ}

/-- The composite of a homomorphism to the coefficient system of `E` with a transformation. -/
def _root_.TopComb.CoefficientHom.comp (f : CoefficientHom N E) (φ : Transformation E E') :
    CoefficientHom N E' where
  app S := (φ.app 0 (discrete S.obj.V)).comp (f.app S)
  naturality g m := (congrArg _ (f.naturality g m)).trans
    (φ.naturality 0 (discreteMap (BurnsideCat.toHom g.hom)) (f.app _ m))

omit [Finite G] in
theorem Transformation.app_cellClass (φ : Transformation E E') {X : Type u} [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (W V : SimplexFamily G X) (q : ℤ) (n : ℕ)
    (l : (E.h q).obj (W.simplexSet V n)) :
    φ.app _ _ (E.cellClass q W V n l) = E'.cellClass q W V n (φ.app q _ l) := by
  refine (φ.naturality _ (W.characteristicMap V n) _).trans ?_
  exact congrArg (E'.push _ (W.characteristicMap V n)) (φ.app_simplexClass q _ n l)

omit [Finite G] in
theorem _root_.TopComb.CoefficientHom.chainClass_comp (f : CoefficientHom N E)
    (φ : Transformation E E') (P : GSpacePair G) (n : ℕ) (z : ((chains N).obj P).X n) :
    (f.comp φ).chainClass P n z = φ.app 0 _ (f.chainClass P n z) := by
  refine DFunLike.congr_fun (g := (φ.app 0 _).comp (f.chainClass P n))
    (chain_hom_ext fun S α m => ?_) z
  refine ((f.comp φ).chainClass_gen n S α m).trans ?_
  refine Eq.trans ?_ (congrArg (φ.app 0 _) (f.chainClass_gen n S α m)).symm
  exact (φ.naturality 0 _ _).symm

/-- The transformations induced by homomorphisms of coefficient systems are compatible with
transformations of ordinary theories. -/
theorem _root_.TopComb.CoefficientHom.transformation_comp (f : CoefficientHom N E)
    (φ : Transformation E E') (q : ℤ) (P : GSpacePair G) (x : ((homologyTheory N).h q).obj P) :
    ((f.comp φ).transformation hE').app q P x = φ.app q P ((f.transformation hE).app q P x) := by
  cases q with
  | negSucc n => exact (map_zero _).symm
  | ofNat n =>
    obtain ⟨z, rfl⟩ := ((chains N).obj P).moduleCat_homologyπ_surjective n x
    have h1 : (f.comp φ).homologyHom hE' P n (((chains N).obj P).homologyπ n z) =
        φ.app _ P (f.homologyHom hE P n (((chains N).obj P).homologyπ n z)) := by
      refine (f.comp φ).homologyHom_eq hE' z ?_
      obtain ⟨W, hW, l, x, h1, h2, h3⟩ := f.exists_represents_cycle hE z
      refine ⟨W, hW, φ.app 0 _ l, φ.app _ _ x, ?_, ?_, ?_⟩
      · rw [CoefficientHom.chainClass_comp, ← h1]
        exact (φ.naturality 0 _ l).symm
      · refine (φ.naturality _ _ x).symm.trans ((congrArg (φ.app _ _) h2).trans ?_)
        exact φ.app_cellClass W (ofSub P) 0 n l
      · rw [← h3]
        exact (φ.naturality _ _ x).symm
    have h2 : ∀ {q q' : ℤ} (h : q = q') (y : (E.h q).obj P),
        E'.degreeCast h P (φ.app q P y) = φ.app q' P (E.degreeCast h P y) := by
      rintro q _ rfl y
      rfl
    exact (congrArg _ h1).trans (h2 (CoefficientHom.simplexDegree_zero n) _)

/-- The isomorphism of `G/G_s` with a transitive `G`-set. -/
def orbitDiscrete (S : OrbitSets G) : (discrete (G ⧸ stabilizer G (orbitBase S)) : GSpacePair G) ≅
    discrete S.obj.V :=
  isoOfDiscrete (Equiv.ofBijective (ofQuotientStabilizer G (orbitBase S))
    ⟨injective_ofQuotientStabilizer G _, fun t => by
      obtain ⟨g, hg⟩ := S.property.choose_spec t
      exact ⟨(QuotientGroup.mk g : G ⧸ stabilizer G (orbitBase S)), hg⟩⟩)
    (fun g x => ofQuotientStabilizer_smul G _ g x) fun _ => Iff.rfl

include hE hE' in
/-- **Uniqueness of transformations** (tom Dieck, p. 161): two transformations of ordinary
equivariant homology theories which agree on the homogeneous spaces in degree `0` agree on the
finite relative `G`-complexes. -/
theorem Transformation.eq_of_finite [TopologicalSpace G] [DiscreteTopology G]
    (φ φ' : Transformation E E')
    (h : ∀ (H : Subgroup G) x, φ.app 0 (discrete (G ⧸ H)) x = φ'.app 0 (discrete (G ⧸ H)) x)
    {P : GSpacePair G} (hP : IsFiniteRelComplex P) (q : ℤ) (x : (E.h q).obj P) :
    φ.app q P x = φ'.app q P x := by
  obtain ⟨y, rfl⟩ := (bijective_transformation_coefficientId hE hP q).2 x
  have h1 : E.coefficientId.comp φ = E.coefficientId.comp φ' := by
    have h2 : (E.coefficientId.comp φ).app = (E.coefficientId.comp φ').app := by
      refine funext fun S => AddMonoidHom.ext fun m => ?_
      change φ.app 0 _ m = φ'.app 0 _ m
      obtain ⟨m, rfl⟩ := (E.excisiveMaps.of_iso (orbitDiscrete S) 0).2 m
      exact (φ.naturality 0 _ m).trans ((congrArg _ (h _ m)).trans (φ'.naturality 0 _ m).symm)
    cases h3 : E.coefficientId.comp φ
    cases h4 : E.coefficientId.comp φ'
    rw [h3, h4] at h2
    congr
  rw [← CoefficientHom.transformation_comp hE hE', ← CoefficientHom.transformation_comp hE hE', h1]

end Uniqueness

end EquivariantHomologyTheory

end TopComb
