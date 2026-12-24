module

public import TopComb.SerreSecondPage.BalancedTheory
public import TopComb.SerreSecondPage.CocycleClasses
public import TauCeti.AlgebraicTopology.Cohomology.Relative

/-!
# Cocycles in the theory of the balanced products

The classes of `TopComb.balancedTheory A k` are represented by cocycles
(`TopComb.balancedClass`). The operations of the theory are computed on cocycles:
`pull_balancedClass`, `cobd_balancedClass`. The multiplication by an element of `k` is a
transformation of the theory (`TopComb.balancedScalar`). For a `G`-space `Y`, that is, a pair with
empty subspace, the groups of the theory are the cohomology groups of `(Y ×_G X, Y ×_G A)`
(`TopComb.absoluteClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite Simplicial Set Topology TauCeti HomologicalComplex

namespace TopComb

variable {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
  (A : SubMulAction G X) (k : Type) [CommRing k]

/-- The cochains `Hom(C_*(Y ×_G X, Y ×_G A ∪ B ×_G X), k)` for a pair `P = (Y, B)`. -/
abbrev balancedCochains (P : GSpacePair G) : CochainComplex (ModuleCat ℤ) ℕ :=
  (functorCochains (balancedChains A k) (ModuleCat.of k k)).obj (op P)

variable {A k}

/-- The restriction of cochains along a map of pairs. -/
def cochainPull {P Q : GSpacePair G} (f : P ⟶ Q) (n : ℕ) :
    (balancedCochains A k Q).X n →+ (balancedCochains A k P).X n :=
  (((functorCochains (balancedChains A k) (ModuleCat.of k k)).map f.op).f n).hom.toAddMonoidHom

theorem cochainPull_eq {P Q : GSpacePair G} (f : P ⟶ Q) {n : ℕ}
    (z : ((balancedChains A k).obj Q).X n ⟶ ModuleCat.of k k) :
    cochainPull f n z = ((balancedChains A k).map f).f n ≫ z := rfl

theorem cochainPull_comp {P Q R : GSpacePair G} (f : P ⟶ Q) (g : Q ⟶ R) {n : ℕ}
    (z : (balancedCochains A k R).X n) :
    cochainPull (f ≫ g) n z = cochainPull f n (cochainPull g n z) := by
  refine (cochainPull_eq (f ≫ g) z).trans ?_
  rw [(balancedChains A k).map_comp, HomologicalComplex.comp_f]
  exact Category.assoc _ _ _

theorem cochainPull_id {P : GSpacePair G} {n : ℕ} (z : (balancedCochains A k P).X n) :
    cochainPull (𝟙 P) n z = z := by
  refine (cochainPull_eq (𝟙 P) z).trans ?_
  rw [(balancedChains A k).map_id]
  exact Category.id_comp _

theorem cochainPull_d {P Q : GSpacePair G} (f : P ⟶ Q) {n m : ℕ}
    (z : (balancedCochains A k Q).X n) :
    cochainPull f m ((balancedCochains A k Q).d n m z) =
      (balancedCochains A k P).d n m (cochainPull f n z) :=
  (ConcreteCategory.congr_hom
    (((functorCochains (balancedChains A k) (ModuleCat.of k k)).map f.op).comm n m) z).symm

/-- The product of a cochain with an element of `k`. -/
def cochainSmul (r : k) (P : GSpacePair G) (n : ℕ) :
    (balancedCochains A k P).X n →+ (balancedCochains A k P).X n where
  toFun z := show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from
    r • (show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from z)
  map_zero' := smul_zero (A := ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k) r
  map_add' z z' := smul_add r (show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from z) z'

theorem cochainSmul_d (r : k) (P : GSpacePair G) (n m : ℕ) (z : (balancedCochains A k P).X n) :
    cochainSmul r P m ((balancedCochains A k P).d n m z) =
      (balancedCochains A k P).d n m (cochainSmul r P n z) :=
  (Linear.comp_smul _ _ _ (((balancedChains A k).obj P).d m n) r
    (show ((balancedChains A k).obj P).X n ⟶ ModuleCat.of k k from z)).symm

theorem cochainSmul_pull (r : k) {P Q : GSpacePair G} (f : P ⟶ Q) (n : ℕ)
    (z : (balancedCochains A k Q).X n) :
    cochainSmul r P n (cochainPull f n z) = cochainPull f n (cochainSmul r Q n z) :=
  (Linear.comp_smul _ _ _ (((balancedChains A k).map f).f n) r
    (show ((balancedChains A k).obj Q).X n ⟶ ModuleCat.of k k from z)).symm

theorem d_cochainPull_eq_zero {P Q : GSpacePair G} (f : P ⟶ Q) {n : ℕ}
    {z : (balancedCochains A k Q).X n} (hz : (balancedCochains A k Q).d n (n + 1) z = 0) :
    (balancedCochains A k P).d n (n + 1) (cochainPull f n z) = 0 := by
  rw [← cochainPull_d, hz, map_zero]

theorem d_cochainSmul_eq_zero (r : k) {P : GSpacePair G} {n : ℕ}
    {z : (balancedCochains A k P).X n} (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    (balancedCochains A k P).d n (n + 1) (cochainSmul r P n z) = 0 := by
  rw [← cochainSmul_d, hz, map_zero]

variable [ContinuousConstSMul G X]

/-- **The class of a cocycle** in the theory of the balanced products. -/
def balancedClass {P : GSpacePair G} {n : ℕ} (z : (balancedCochains A k P).X n)
    (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    ((balancedTheory A k).h (n : ℤ)).obj (op P) :=
  kerClass (K := balancedCochains A k P) z hz

theorem exists_balancedClass {P : GSpacePair G} {n : ℕ}
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op P)) :
    ∃ z hz, balancedClass (A := A) (k := k) (P := P) z hz = c :=
  exists_kerClass (K := balancedCochains A k P) c

theorem balancedClass_eq_zero_iff {P : GSpacePair G} {n : ℕ} (z : (balancedCochains A k P).X n)
    (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    balancedClass z hz = 0 ↔
      ∃ w : (balancedCochains A k P).X (n - 1), (balancedCochains A k P).d (n - 1) n w = z :=
  kerClass_eq_zero_iff (K := balancedCochains A k P) z hz

theorem balancedClass_congr {P : GSpacePair G} {n : ℕ} {z z' : (balancedCochains A k P).X n}
    (h : z = z') (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    balancedClass z hz = balancedClass z' (h ▸ hz) :=
  kerClass_congr (K := balancedCochains A k P) h hz

theorem balancedClass_add {P : GSpacePair G} {n : ℕ} {z z' : (balancedCochains A k P).X n}
    (hz : (balancedCochains A k P).d n (n + 1) z = 0)
    (hz' : (balancedCochains A k P).d n (n + 1) z' = 0)
    (h : (balancedCochains A k P).d n (n + 1) (z + z') = 0) :
    balancedClass (z + z') h = balancedClass z hz + balancedClass z' hz' :=
  kerClass_add (K := balancedCochains A k P) hz hz' h

theorem pull_balancedClass {P Q : GSpacePair G} (f : P ⟶ Q) {n : ℕ}
    (z : (balancedCochains A k Q).X n) (hz : (balancedCochains A k Q).d n (n + 1) z = 0) :
    (balancedTheory A k).pull n f (balancedClass z hz) =
      balancedClass (cochainPull f n z) (d_cochainPull_eq_zero f hz) :=
  homologyMap_kerClass (K := balancedCochains A k Q)
    ((functorCochains (balancedChains A k) (ModuleCat.of k k)).map f.op) z hz

/-- **The connecting homomorphism on cocycles**: if `y` is a cochain on `Y` whose restriction to `B`
is the cocycle `z` and whose coboundary comes from the relative cochain `x` of `(Y, B)`, then the
connecting homomorphism maps the class of `z` to the class of `x`. -/
theorem cobd_balancedClass (P : GSpacePair G) {n : ℕ}
    (z : (balancedCochains A k ((GSpacePair.absSub G).obj P)).X n)
    (hz : (balancedCochains A k ((GSpacePair.absSub G).obj P)).d n (n + 1) z = 0)
    (y : (balancedCochains A k ((GSpacePair.absSpace G).obj P)).X n)
    (hy : cochainPull P.inclMap n y = z) (x : (balancedCochains A k P).X (n + 1))
    (hx : cochainPull P.toPairMap (n + 1) x =
      (balancedCochains A k ((GSpacePair.absSpace G).obj P)).d n (n + 1) y)
    (hdx : (balancedCochains A k P).d (n + 1) (n + 1 + 1) x = 0) :
    (balancedTheory A k).cobd n P (balancedClass z hz) = balancedClass x hdx :=
  δ_kerClass ((splitHomologicalFunctor_balancedChains A k).shortExact_cochainSequence
    (ModuleCat.of k k) P) z hz y hy x hx hdx

/-! ### Exactness for cochains -/

theorem injective_cochainPull_toPairMap (P : GSpacePair G) (n : ℕ) :
    Function.Injective (cochainPull (A := A) (k := k) P.toPairMap n) :=
  (ModuleCat.mono_iff_injective _).1 ((shortExact_iff_degreewise_shortExact _).1
    ((splitHomologicalFunctor_balancedChains A k).shortExact_cochainSequence
      (ModuleCat.of k k) P) n).mono_f

theorem surjective_cochainPull_inclMap (P : GSpacePair G) (n : ℕ) :
    Function.Surjective (cochainPull (A := A) (k := k) P.inclMap n) :=
  (ModuleCat.epi_iff_surjective _).1 ((shortExact_iff_degreewise_shortExact _).1
    ((splitHomologicalFunctor_balancedChains A k).shortExact_cochainSequence
      (ModuleCat.of k k) P) n).epi_g

/-- A cochain on `Y` comes from `(Y, B)` if and only if it vanishes on `B`. -/
theorem exists_cochainPull_toPairMap_iff (P : GSpacePair G) {n : ℕ}
    (y : (balancedCochains A k ((GSpacePair.absSpace G).obj P)).X n) :
    (∃ z, cochainPull P.toPairMap n z = y) ↔ cochainPull P.inclMap n y = 0 :=
  (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    ((shortExact_iff_degreewise_shortExact _).1
      ((splitHomologicalFunctor_balancedChains A k).shortExact_cochainSequence
        (ModuleCat.of k k) P) n).exact) y).symm

/-! ### The multiplication by elements of the ring -/

/-- The multiplication by `r ∈ k` in the groups of the theory. -/
def balancedScalarApp (r : k) (q : ℤ) (P : GSpacePair G) :
    ((balancedTheory A k).h q).obj (op P) →+ ((balancedTheory A k).h q).obj (op P) :=
  match q with
  | Int.ofNat n => homologyAddMap (K := balancedCochains A k P) (L := balancedCochains A k P)
      (cochainSmul r P) (cochainSmul_d r P) n
  | Int.negSucc _ => 0

theorem balancedScalarApp_class (r : k) {P : GSpacePair G} {n : ℕ}
    (z : (balancedCochains A k P).X n) (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    balancedScalarApp r n P (balancedClass z hz) =
      balancedClass (cochainSmul r P n z) (d_cochainSmul_eq_zero r hz) :=
  homologyAddMap_kerClass (cochainSmul r P) (cochainSmul_d r P) z hz

theorem balancedScalarApp_pull (r : k) (n : ℕ) {P Q : GSpacePair G} (f : P ⟶ Q)
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op Q)) :
    balancedScalarApp r n P ((balancedTheory A k).pull n f c) =
      (balancedTheory A k).pull n f (balancedScalarApp r n Q c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  rw [pull_balancedClass, balancedScalarApp_class, balancedScalarApp_class, pull_balancedClass]
  exact balancedClass_congr (cochainSmul_pull r f n z) _

theorem balancedScalarApp_cobd (r : k) (n : ℕ) (P : GSpacePair G)
    (c : ((balancedTheory A k).h (n : ℤ)).obj (op ((GSpacePair.absSub G).obj P))) :
    balancedScalarApp r (n + 1 : ℕ) P ((balancedTheory A k).cobd n P c) =
      (balancedTheory A k).cobd n P (balancedScalarApp r n _ c) := by
  obtain ⟨z, hz, rfl⟩ := exists_balancedClass c
  obtain ⟨y, hy⟩ := surjective_cochainPull_inclMap P n z
  obtain ⟨x, hx⟩ := (exists_cochainPull_toPairMap_iff P _).2
    ((cochainPull_d P.inclMap (m := n + 1) y).trans ((congrArg _ hy).trans hz))
  have hdx : (balancedCochains A k P).d (n + 1) (n + 1 + 1) x = 0 :=
    injective_cochainPull_toPairMap P _ (by
      rw [cochainPull_d, hx, map_zero]
      exact HomologicalComplex.d_comp_d_apply _ _ _ _ y)
  refine (congrArg _ (cobd_balancedClass P z hz y hy x hx hdx)).trans ?_
  rw [balancedScalarApp_class, balancedScalarApp_class]
  refine (cobd_balancedClass P _ (d_cochainSmul_eq_zero r hz) (cochainSmul r _ n y) ?_
    (cochainSmul r _ _ x) ?_ (d_cochainSmul_eq_zero r hdx)).symm
  · rw [← cochainSmul_pull, hy]
  · rw [← cochainSmul_pull, hx, cochainSmul_d]

variable (A) in
/-- **The multiplication by `r ∈ k`** as a transformation of the theory. -/
def balancedScalar (r : k) : EquivariantCohomologyTheory.Transformation (balancedTheory A k)
    (balancedTheory A k) where
  app := balancedScalarApp r
  naturality q _ _ f c := match q with
    | Int.ofNat n => balancedScalarApp_pull r n f c
    | Int.negSucc _ => rfl
  app_δ q P c := match q with
    | Int.ofNat n => balancedScalarApp_cobd r n P c
    | Int.negSucc _ => map_zero _

theorem balancedScalar_class (r : k) {P : GSpacePair G} {n : ℕ} (z : (balancedCochains A k P).X n)
    (hz : (balancedCochains A k P).d n (n + 1) z = 0) :
    (balancedScalar A r).app n P (balancedClass z hz) =
      balancedClass (cochainSmul r P n z) (d_cochainSmul_eq_zero r hz) :=
  balancedScalarApp_class r z hz

end TopComb
