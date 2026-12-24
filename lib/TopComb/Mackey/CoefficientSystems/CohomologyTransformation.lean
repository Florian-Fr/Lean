module

public import TopComb.Mackey.CoefficientSystems.CoefficientCohomology
public import TopComb.Mackey.CoefficientSystems.CohomologyCocycles
public import TopComb.Mackey.CoefficientSystems.OrdinaryClassification

/-!
# From additive ordinary cohomology theories to cohomology with coefficients

Let `G` be a finite group, `E` an additive ordinary equivariant cohomology theory, `M` a
contravariant functor on the transitive `G`-sets and `f : E^0(S) → M(S)` a natural transformation.
A cochain `c ∈ E^0(S_n(X), S_n(A))` gives the cochain `α ↦ f(α^* c)` with values in `M`
(`CoefficientCohom.cochain`), and the cochains representing the elements of `E^n(X, A)` define a
transformation `E → H^*(-; M)` of cohomology theories on all pairs of `G`-spaces
(`CoefficientCohom.transformation`). It is `f` on the transitive `G`-sets
(`CoefficientCohom.transformation_eq_unit`, `CoefficientCohom.bijective_unit`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction Opposite HomologicalComplex

namespace TopComb

universe u w w' w₀

/-- **Homomorphisms to homology from relations**: a relation between the elements of `A` and the
cycles of a complex which is additive, defined on all of `A` and relates `0` to boundaries only
gives a homomorphism from `A` to the homology. -/
theorem exists_hom_homology_of_relation (K : CochainComplex (ModuleCat.{w} ℤ) ℕ) (n : ℕ)
    {A : Type*} [AddCommGroup A] (R : A → K.X n → Prop) (hadd : ∀ {a a' z z'}, R a z → R a' z' →
      R (a + a') (z + z')) (hneg : ∀ {a z}, R a z → R (-a) (-z)) (htot : ∀ a, ∃ z, R a z)
    (hcyc : ∀ {a z}, R a z → ∀ m, K.d n m z = 0)
    (hb : ∀ w : K.cycles n, R 0 (K.iCycles n w) → K.homologyπ n w = 0) :
    ∃ φ : A →+ K.homology n, ∀ a (w : K.cycles n), R a (K.iCycles n w) →
      φ a = K.homologyπ n w := by
  have hu : ∀ {a} {w w' : K.cycles n}, R a (K.iCycles n w) → R a (K.iCycles n w') →
      K.homologyπ n w = K.homologyπ n w' := fun {a w w'} h h' => by
    have h1 := hadd h (hneg h')
    rw [add_neg_cancel, ← map_neg, ← map_add] at h1
    have h2 := hb _ h1
    rwa [map_add, map_neg, ← sub_eq_add_neg, sub_eq_zero] at h2
  have h1 : ∀ a, ∃ w : K.cycles n, R a (K.iCycles n w) := fun a => by
    obtain ⟨z, hz⟩ := htot a
    refine ⟨K.moduleCatCyclesMk z _ rfl (hcyc hz _), ?_⟩
    rwa [iCycles_moduleCatCyclesMk]
  choose ψ hψ using h1
  refine ⟨AddMonoidHom.mk' (fun a => K.homologyπ n (ψ a)) fun a b => ?_, fun a w h => hu (hψ a) h⟩
  rw [← map_add]
  refine hu (hψ _) ?_
  rw [map_add]
  exact hadd (hψ a) (hψ b)

variable {G : Type u} [Group G]

open GSpacePair FinGSet SimplexFamily EquivariantCohomologyTheory CoefficientSystem

/-- The identification of the groups of a cohomology theory in equal degrees. -/
def EquivariantCohomologyTheory.degreeCast (E : EquivariantCohomologyTheory.{u, w} G) {q q' : ℤ}
    (h : q = q') (P : GSpacePair G) : (E.h q).obj (op P) ≃+ (E.h q').obj (op P) :=
  h ▸ AddEquiv.refl _

theorem EquivariantCohomologyTheory.degreeCast_pull (E : EquivariantCohomologyTheory.{u, w} G)
    {q q' : ℤ} (h : q = q') {P Q : GSpacePair G} (f : P ⟶ Q) (x : (E.h q).obj (op Q)) :
    E.degreeCast h P (E.pull q f x) = E.pull q' f (E.degreeCast h Q x) := by
  subst h
  rfl

theorem EquivariantCohomologyTheory.degreeCast_cobd (E : EquivariantCohomologyTheory.{u, w} G)
    {q q' : ℤ} (h : q = q') (h' : q + 1 = q' + 1) (P : GSpacePair G)
    (x : (E.h q).obj (op ((absSub G).obj P))) :
    E.degreeCast h' P (E.cobd q P x) = E.cobd q' P (E.degreeCast h _ x) := by
  subst h
  rfl

/-- **A homomorphism from the coefficient system** `S ↦ E^0(S)` of an equivariant cohomology theory
to a contravariant functor on the transitive `G`-sets. -/
structure CoefficientCohom (E : EquivariantCohomologyTheory.{u, w} G)
    (M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{w'} ℤ) where
  /-- The homomorphisms `E^0(S) → M(S)`. -/
  app : ∀ S : OrbitSets G, (E.h 0).obj (op (discrete S.obj.V)) →+ M.obj (op S)
  naturality : ∀ {S T : OrbitSets G} (f : S ⟶ T) (x : (E.h 0).obj (op (discrete T.obj.V))),
    app S (E.pull 0 (discreteMap (BurnsideCat.toHom f.hom)) x) = M.map f.op (app T x)

namespace CoefficientCohom

variable {E : EquivariantCohomologyTheory.{u, w} G}
  {M : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{max u w'} ℤ} (f : CoefficientCohom E M) {P Q : GSpacePair G}

/-- The value `f(α^* c)` of an element `c ∈ E^0(S_n(X), S_n(A))` on a `G`-map `α` from a transitive
`G`-set to the singular simplices. -/
def cochainValue {n : ℕ} (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n)))
    (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) : M.obj (op S) :=
  f.app S (E.pull 0 (simplexSetOf (all G P.carrier) (ofSub P) α fun _ => trivial) c)

theorem cochainValue_eq_zero {n : ℕ}
    (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n))) (S : OrbitSets G)
    (α : S.obj.V →[G] P.Simplex n) (h : ∀ s, α s ∈ P.simplexSub n) : f.cochainValue c S α = 0 := by
  rw [cochainValue, E.pull_eq_zero_of_mem 0 _ h, map_zero]

theorem cochainValue_comp {n : ℕ}
    (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n))) {S T : OrbitSets G}
    (g : S ⟶ T) (α : T.obj.V →[G] P.Simplex n) :
    f.cochainValue c S (α.comp (BurnsideCat.toHom g.hom)) = M.map g.op (f.cochainValue c T α) := by
  rw [cochainValue, cochainValue, ← f.naturality, pull_pull]
  rfl

variable (P) in
/-- The cochain with values in `M` of an element of `E^0(S_n(X), S_n(A))`. -/
def cochain (n : ℕ) : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n)) →+
    ((cochains.{u, w'} M).obj (op P)).X n where
  toFun c := cochainMk (f.cochainValue c) (f.cochainValue_eq_zero c) (f.cochainValue_comp c)
  map_zero' := val_ext fun S α => by
    rw [val_cochainMk, map_zero, cochainValue, map_zero, map_zero]
  map_add' c c' := val_ext fun S α => by
    rw [val_cochainMk, map_add, val_cochainMk, val_cochainMk, cochainValue, map_add, map_add]
    rfl

theorem val_cochain (n : ℕ) (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n)))
    (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) :
    val S α (f.cochain P n c) = f.cochainValue c S α :=
  val_cochainMk (f.cochainValue c) (f.cochainValue_eq_zero c) (f.cochainValue_comp c) S α

theorem cochain_cobd (n : ℕ) (c : (E.h 0).obj (op ((all G P.carrier).simplexSet (ofSub P) n))) :
    f.cochain P (n + 1) (E.simplexSetCobd 0 _ _ n c) =
      ((cochains.{u, w'} M).obj (op P)).d n (n + 1) (f.cochain P n c) := by
  refine val_ext fun S α => ?_
  rw [val_cochain, val_d, cochainValue, simplexSetCobd_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, map_zsmul, pull_pull, val_cochain]
  rfl

theorem cochain_pull (h : P ⟶ Q) (n : ℕ)
    (c : (E.h 0).obj (op ((all G Q.carrier).simplexSet (ofSub Q) n))) :
    f.cochain P n (E.pull 0 (CoefficientHom.simplexSetPairMap h n) c) =
      ((cochains.{u, w'} M).map h.op).f n (f.cochain Q n c) := by
  refine val_ext fun S α => ?_
  rw [val_cochain, val_map, val_cochain, cochainValue, pull_pull]
  rfl

variable (hE : E.IsOrdinary) (hA : E.IsAdditive)

theorem exists_homologyHom (P : GSpacePair G) (n : ℕ) (hE : E.IsOrdinary) (hA : E.IsAdditive) :
    ∃ φ : (E.h (simplexDegree 0 n)).obj (op P) →+ ((cochains.{u, w'} M).obj (op P)).homology n,
      ∀ x (w : ((cochains.{u, w'} M).obj (op P)).cycles n),
        (∃ c, E.IsRepresented n x c ∧ f.cochain P n c =
          ((cochains.{u, w'} M).obj (op P)).iCycles n w) →
        φ x = ((cochains.{u, w'} M).obj (op P)).homologyπ n w := by
  refine exists_hom_homology_of_relation _ n
    (fun x z => ∃ c, E.IsRepresented n x c ∧ f.cochain P n c = z) ?_ ?_ ?_ ?_ ?_
  · rintro x x' _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', hc.add hc', map_add _ _ _⟩
  · rintro x _ ⟨c, hc, rfl⟩
    exact ⟨-c, hc.neg, map_neg _ _⟩
  · intro x
    obtain ⟨c, hc⟩ := exists_isRepresented hE hA n x
    exact ⟨_, c, hc, rfl⟩
  · rintro x _ ⟨c, hc, rfl⟩ m
    by_cases h : n + 1 = m
    · subst h
      rw [← cochain_cobd, hc.cobd_eq_zero, map_zero]
    · rw [((cochains.{u, w'} M).obj (op P)).shape n m h]
      rfl
  · rintro w ⟨c, hc, hw⟩
    cases n with
    | zero =>
      have h1 : w = 0 := ((cochains.{u, w'} M).obj (op P)).moduleCat_iCycles_injective 0 (by
        rw [← hw, hc.eq_zero hE hA, map_zero, map_zero])
      rw [h1, map_zero]
    | succ n =>
      obtain ⟨b, rfl⟩ := hc.eq_cobd hE hA
      refine (((cochains.{u, w'} M).obj (op P)).moduleCat_homologyπ_eq_zero_iff (m := n)
        (by simp) w).2 ⟨f.cochain P n b, ?_⟩
      refine ((cochains.{u, w'} M).obj (op P)).moduleCat_iCycles_injective (n + 1) ?_
      rw [moduleCat_iCycles_toCycles_apply, ← hw, cochain_cobd]

/-- The homomorphism `E^n(X, A) → H^n(X, A; M)`. -/
def homologyHom (P : GSpacePair G) (n : ℕ) :
    (E.h (simplexDegree 0 n)).obj (op P) →+ ((cochains.{u, w'} M).obj (op P)).homology n :=
  (f.exists_homologyHom P n hE hA).choose

theorem homologyHom_eq {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)} {c}
    (hc : E.IsRepresented n x c) {w : ((cochains.{u, w'} M).obj (op P)).cycles n}
    (hw : f.cochain P n c = ((cochains.{u, w'} M).obj (op P)).iCycles n w) :
    f.homologyHom hE hA P n x = ((cochains.{u, w'} M).obj (op P)).homologyπ n w :=
  (f.exists_homologyHom P n hE hA).choose_spec x w ⟨c, hc, hw⟩

/-- The cycle of a representing cochain. -/
def cycle {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)} {c} (hc : E.IsRepresented n x c) :
    ((cochains.{u, w'} M).obj (op P)).cycles n :=
  ((cochains.{u, w'} M).obj (op P)).moduleCatCyclesMk (f.cochain P n c) (n + 1) (by simp) (by
    rw [← cochain_cobd, hc.cobd_eq_zero, map_zero])

theorem iCycles_cycle {n : ℕ} {x : (E.h (simplexDegree 0 n)).obj (op P)} {c}
    (hc : E.IsRepresented n x c) :
    ((cochains.{u, w'} M).obj (op P)).iCycles n (f.cycle hc) = f.cochain P n c :=
  iCycles_moduleCatCyclesMk _ _ _ _ _ _

theorem homologyHom_pull (h : P ⟶ Q) (n : ℕ) (x : (E.h (simplexDegree 0 n)).obj (op Q)) :
    f.homologyHom hE hA P n (E.pull _ h x) =
      homologyMap ((cochains.{u, w'} M).map h.op) n (f.homologyHom hE hA Q n x) := by
  obtain ⟨c, hc⟩ := exists_isRepresented hE hA n x
  rw [f.homologyHom_eq hE hA hc (f.iCycles_cycle hc).symm, moduleCat_homologyMap_homologyπ]
  refine f.homologyHom_eq hE hA (hc.pull h) ?_
  rw [moduleCat_iCycles_cyclesMap_apply, iCycles_cycle, cochain_pull]

variable [Finite G]

theorem homologyHom_cobd (P : GSpacePair G) (n : ℕ)
    (x : (E.h (simplexDegree 0 n)).obj (op ((absSub G).obj P))) :
    f.homologyHom hE hA P (n + 1) (E.cobd (simplexDegree 0 n) P x) =
      ((splitHomologicalFunctor_liftedSystem.{u, w'} G).shortExact_cochainSequence M P).δ
        n (n + 1) rfl (f.homologyHom hE hA _ n x) := by
  obtain ⟨a, ha⟩ := exists_isRepresented hE hA n x
  obtain ⟨c, rfl⟩ := surjective_pull_simplexSet P n a
  obtain ⟨b, hb⟩ := exists_pull_simplexSet P (n + 1) (E.simplexSetCobd 0 _ _ n c) (by
    refine (E.pull_simplexSetCobd 0 P.inclMap.toMap P.inclMap.map_smul (fun _ _ _ => trivial)
      (fun _ _ => comp_mem_ofSub P.inclMap) n c).trans ?_
    exact ha.cobd_eq_zero)
  have hb' := ha.cobd hE hA hb
  rw [f.homologyHom_eq hE hA ha (f.iCycles_cycle ha).symm]
  refine (f.homologyHom_eq hE hA hb' (f.iCycles_cycle hb').symm).trans (Eq.symm ?_)
  refine ((splitHomologicalFunctor_liftedSystem.{u, w'} G).shortExact_cochainSequence
    M P).moduleCat_δ_homologyπ n (n + 1) rfl (f.cycle ha) (f.cochain _ n c) ?_ (f.cycle hb') ?_
  · exact (f.cochain_pull P.inclMap n c).symm.trans (f.iCycles_cycle ha).symm
  · refine (congrArg _ (f.iCycles_cycle hb')).trans ?_
    refine (f.cochain_pull P.toPairMap (n + 1) b).symm.trans ?_
    rw [hb]
    exact f.cochain_cobd n c

/-- The homomorphisms `E^q(X, A) → H^q(X, A; M)` in all degrees. -/
def transformationApp : ∀ (q : ℤ) (P : GSpacePair G),
    (E.h q).obj (op P) →+ ((cohomologyTheory.{u, w'} M).h q).obj (op P)
  | Int.ofNat n, P => (f.homologyHom hE hA P n).comp
      (E.degreeCast (CoefficientHom.simplexDegree_zero n).symm P).toAddMonoidHom
  | Int.negSucc _, _ => (0 : _ →+ PUnit)

theorem transformationApp_pull (q : ℤ) (h : P ⟶ Q) (x : (E.h q).obj (op Q)) :
    f.transformationApp hE hA q P (E.pull q h x) =
      (cohomologyTheory.{u, w'} M).pull q h (f.transformationApp hE hA q Q x) := by
  cases q with
  | ofNat n => exact (congrArg _ (E.degreeCast_pull _ h x)).trans (f.homologyHom_pull hE hA h n _)
  | negSucc n => rfl

theorem transformationApp_δ_zero (P : GSpacePair G)
    (x : (E.h (-1)).obj (op ((absSub G).obj P))) :
    f.transformationApp hE hA 0 P (E.cobd (-1) P x) = 0 := by
  refine (splitHomologicalFunctor_liftedSystem.{u, w'} G).injective_cohomology_zero M P ?_
  refine (f.transformationApp_pull hE hA 0 P.toPairMap (E.cobd (-1) P x)).symm.trans ?_
  refine (congrArg (f.transformationApp hE hA 0 _) ((E.ex_pair (-1) P _).2 ⟨x, rfl⟩)).trans ?_
  exact (map_zero _).trans (map_zero ((functorCohomology _ M 0).map _).hom).symm

/-- **The transformation of cohomology theories induced by a homomorphism of coefficient systems**
from an additive ordinary theory `E` to the cohomology theory with coefficients in `M`, on all
pairs of `G`-spaces. -/
def transformation : Transformation E (cohomologyTheory.{u, w'} M) where
  app := f.transformationApp hE hA
  naturality q _ _ h x := f.transformationApp_pull hE hA q h x
  app_δ
    | Int.ofNat n, P, x => (congrArg _ (E.degreeCast_cobd
        (CoefficientHom.simplexDegree_zero n).symm
        (CoefficientHom.simplexDegree_zero (n + 1)).symm P x)).trans
          (f.homologyHom_cobd hE hA P n _)
    | Int.negSucc 0, P, x => f.transformationApp_δ_zero hE hA P x
    | Int.negSucc (_ + 1), _, _ => rfl

end CoefficientCohom

end TopComb
