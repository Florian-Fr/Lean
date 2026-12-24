module

public import TopComb.Mackey.BredonHomology.CohomologyMackeyStructure

/-!
# Bredon homology and cohomology in degree zero

For a Mackey functor `M` of a finite group `G` and a finite `G`-set `S`, the groups
`H_0(S × P; M)` and `H^0(S × P; M)` of the point `P` are identified with `M(S)`, compatibly with
both kinds of induced maps (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, II (9.6) and
p. 163): `MackeyFunctor.bredonHomologyZeroEquiv`, `MackeyFunctor.bredonCohomologyZeroEquiv`.

* `MackeyFunctor.chainAugmentation`: the isomorphism `C_0(S × P; M) ≅ M(S)`, `(a, γ) ⊗ m ↦ a_* m`;
* `MackeyFunctor.cochainAugmentation`: the isomorphism `C^0(S × P; M) ≅ M(S)`, the evaluation at
  the simplex `(id, γ)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite

namespace TopComb

universe u v v' w w'

section ZeroDifferentials

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] [CategoryWithHomology C]
  {c : ComplexShape ι}

/-- The homology of a complex in a degree with zero differentials is the object of the complex. -/
def homologyIsoOfZero (K : HomologicalComplex C c) (i : ι) (h₁ : ∀ j, K.d i j = 0)
    (h₂ : ∀ j, K.d j i = 0) : K.homology i ≅ K.X i :=
  haveI := K.isIso_homologyι i _ rfl (h₁ _)
  haveI := K.isIso_pOpcycles _ i rfl (h₂ _)
  asIso (K.homologyι i) ≪≫ (asIso (K.pOpcycles i)).symm

theorem homologyIsoOfZero_naturality {K L : HomologicalComplex C c} (φ : K ⟶ L) (i : ι)
    (h₁ : ∀ j, K.d i j = 0) (h₂ : ∀ j, K.d j i = 0) (h₁' : ∀ j, L.d i j = 0)
    (h₂' : ∀ j, L.d j i = 0) :
    HomologicalComplex.homologyMap φ i ≫ (homologyIsoOfZero L i h₁' h₂').hom =
      (homologyIsoOfZero K i h₁ h₂).hom ≫ φ.f i := by
  have := K.isIso_pOpcycles _ i rfl (h₂ _)
  have := L.isIso_pOpcycles _ i rfl (h₂' _)
  have h : HomologicalComplex.opcyclesMap φ i ≫ inv (L.pOpcycles i) =
      inv (K.pOpcycles i) ≫ φ.f i := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← HomologicalComplex.p_opcyclesMap,
      IsIso.inv_hom_id_assoc]
  change HomologicalComplex.homologyMap φ i ≫ L.homologyι i ≫ inv (L.pOpcycles i) =
    (K.homologyι i ≫ inv (K.pOpcycles i)) ≫ φ.f i
  rw [HomologicalComplex.homologyι_naturality_assoc, h, Category.assoc]

end ZeroDifferentials

variable {G : Type u} [Group G]

open GSpacePair FinGSet

/-- **A natural equivalence of Mackey functors**: isomorphisms `M(S) ≅ N(S)` which commute with
the covariant and the contravariant induced maps. -/
structure MackeyFunctor.NatEquiv (M : MackeyFunctor.{u, v, w} G) (N : MackeyFunctor.{u, v', w} G)
    where
  /-- The isomorphism on a finite `G`-set. -/
  equiv : ∀ S : Action FintypeCat.{w} G, M.obj S ≃+ N.obj S
  equiv_push : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (x : M.obj S),
    equiv T (M.push f x) = N.push f (equiv S x)
  equiv_pull : ∀ {S T : Action FintypeCat.{w} G} (f : S ⟶ T) (x : M.obj T),
    equiv S (M.pull f x) = N.pull f (equiv T x)

variable (G) in
/-- The point as a `G`-space. -/
abbrev GSpacePair.point : GSpacePair G :=
  GSpacePair.discrete PUnit.{u + 1}

instance (S : Action FintypeCat.{u} G) : DiscreteTopology (prodObj S (point G)).carrier :=
  letI : TopologicalSpace S.V := ⊥
  haveI : DiscreteTopology S.V := ⟨rfl⟩
  inferInstanceAs (DiscreteTopology (S.V × (point G).carrier))

instance (n : ℕ) : Subsingleton ((point G).Simplex n) :=
  ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _⟩

/-- The `G`-map from a finite `G`-set to the singular simplices of a point. -/
def pointSimplex (V : Action FintypeCat.{u} G) (n : ℕ) : V.V →[G] (point G).Simplex n where
  toFun _ := ContinuousMap.const _ PUnit.unit
  map_smul' _ _ := Subsingleton.elim _ _

theorem eq_pointSimplex {V : Action FintypeCat.{u} G} {n : ℕ}
    (γ : V.V →[G] (point G).Simplex n) : γ = pointSimplex V n :=
  MulActionHom.ext fun _ => Subsingleton.elim _ _

/-- `S` as a discrete `G`-space is the product of `S` with a point. -/
def discreteIsoProd (S : Action FintypeCat.{u} G) :
    (discreteFunctor G).obj S ≅ prodObj S (point G) where
  hom := ⟨@ContinuousMap.mk _ _ ⊥ _ (fun s => (s, PUnit.unit)) continuous_bot,
    fun _ _ => rfl, fun h => h.elim⟩
  inv := ⟨@ContinuousMap.mk _ _ _ ⊥ (fun x => x.1) (continuous_prodObj_fst S (point G)),
    fun _ _ => rfl, fun h => h.elim⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem discreteIsoProd_naturality {S T : Action FintypeCat.{u} G} (f : S ⟶ T) :
    (discreteFunctor G).map f ≫ (discreteIsoProd T).hom =
      (discreteIsoProd S).hom ≫ prodMap f (𝟙 (point G)) :=
  rfl

namespace MackeyFunctor

variable (M : MackeyFunctor.{u, u, u} G) {S T V W : Action FintypeCat.{u} G}

theorem push_eq_zero_of_mem_simplexSub {n : ℕ} (V : Action FintypeCat.{u} G) (a : V ⟶ S)
    (γ : V.V →[G] (point G).Simplex n) (h : ∀ v, γ v ∈ (point G).simplexSub n) :
    M.push a = 0 := by
  have : IsEmpty V.V := ⟨fun v => (h v (Classical.arbitrary _)).elim⟩
  have := M.subsingleton_of_isEmpty V
  exact AddMonoidHom.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- The homomorphism `C_0(S × P; M) → M(S)`, `(a, γ) ⊗ m ↦ a_* m`. -/
def chainAugmentationHom (S : Action FintypeCat.{u} G) :
    (M.bredonChains.obj (prodObj S (point G))).X 0 →+ M.obj S :=
  M.prodClassLift (fun _ a _ => M.push a) M.push_eq_zero_of_mem_simplexSub
    fun f a _ m => M.push_comp_apply f a m

theorem chainAugmentationHom_class (a : V ⟶ S) (γ : V.V →[G] (point G).Simplex 0) (m : M.obj V) :
    M.chainAugmentationHom S (M.prodClass a γ m) = M.push a m :=
  M.prodClassLift_class (fun _ a _ => M.push a) M.push_eq_zero_of_mem_simplexSub
    (fun f a _ m => M.push_comp_apply f a m) a γ m

theorem prodClass_point {n : ℕ} (a : V ⟶ S) (γ : V.V →[G] (point G).Simplex n) (m : M.obj V) :
    M.prodClass (𝟙 S) (pointSimplex S n) (M.push a m) = M.prodClass a γ m := by
  refine (M.prodClass_push a (𝟙 S) (pointSimplex S n) m).symm.trans ?_
  rw [Category.comp_id, eq_pointSimplex γ, eq_pointSimplex (MulActionHom.comp _ _)]

/-- **The isomorphism `C_0(S × P; M) ≅ M(S)`**. -/
def chainAugmentation (S : Action FintypeCat.{u} G) :
    (M.bredonChains.obj (prodObj S (point G))).X 0 ≃+ M.obj S where
  toFun := M.chainAugmentationHom S
  invFun := M.prodClass (𝟙 S) (pointSimplex S 0)
  map_add' := map_add _
  left_inv := DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := (M.prodClass (𝟙 S) (pointSimplex S 0)).comp (M.chainAugmentationHom S))
    (ψ := AddMonoidHom.id _) fun V a γ m => by
      rw [AddMonoidHom.comp_apply, M.chainAugmentationHom_class, M.prodClass_point a γ m]
      rfl)
  right_inv m := by rw [M.chainAugmentationHom_class, M.push_id_apply]

theorem chainAugmentation_push (p : S ⟶ T)
    (x : (M.bredonChains.obj (prodObj S (point G))).X 0) :
    M.chainAugmentation T ((M.bredonChains.map (prodMap p (𝟙 (point G)))).f 0 x) =
      M.push p (M.chainAugmentation S x) :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := (M.chainAugmentationHom T).comp
      ((M.bredonChains.map (prodMap p (𝟙 (point G)))).f 0).hom.toAddMonoidHom)
    (ψ := (M.push p).comp (M.chainAugmentationHom S)) fun V a γ m => by
      refine (congrArg (M.chainAugmentationHom T) (M.prodClass_mapPair p (𝟙 _) a γ m)).trans ?_
      rw [M.chainAugmentationHom_class, AddMonoidHom.comp_apply, M.chainAugmentationHom_class,
        M.push_comp_apply]) x

theorem chainAugmentation_pull (p : S ⟶ T)
    (x : (M.bredonChains.obj (prodObj T (point G))).X 0) :
    M.chainAugmentation S (M.chainTransfer p (point G) 0 x) =
      M.pull p (M.chainAugmentation T x) :=
  DFunLike.congr_fun (M.prodClass_hom_ext
    (φ := (M.chainAugmentationHom S).comp (M.chainTransfer p (point G) 0))
    (ψ := (M.pull p).comp (M.chainAugmentationHom T)) fun V a γ m => by
      have hp := IsPullback.of_hasPullback a p
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, M.chainTransfer_class hp,
        M.chainAugmentationHom_class, M.chainAugmentationHom_class]
      exact DFunLike.congr_fun (M.mackey hp.flip) m) x

/-- The homomorphism `C^0(S × P; M) → M(S)`, the evaluation at the simplex `(id, γ)`. -/
def cochainAugmentation (S : Action FintypeCat.{u} G) :
    M.CochainGroup (prodObj S (point G)) 0 ≃+ M.obj S where
  toFun := cochainValue (𝟙 S) (pointSimplex S 0)
  invFun m := cochainMk (fun _ a _ => M.pull a m)
    (fun V a γ h => by
      have : IsEmpty V.V := ⟨fun v => (h v (Classical.arbitrary _)).elim⟩
      have := M.subsingleton_of_isEmpty V
      exact Subsingleton.elim _ _)
    fun f a _ => (M.pull_comp_apply f a m).symm
  map_add' := map_add _
  left_inv c := cochain_ext fun V a γ => by
    rw [cochainValue_mk, pull_cochainValue, Category.comp_id, eq_pointSimplex γ,
      eq_pointSimplex (MulActionHom.comp _ _)]
  right_inv m := by
    rw [cochainValue_mk, M.pull_id_apply]

theorem cochainAugmentation_pull (p : S ⟶ T)
    (c : M.CochainGroup (prodObj T (point G)) 0) :
    M.cochainAugmentation S ((M.bredonCochains.map (prodMap p (𝟙 (point G))).op).f 0 c) =
      M.pull p (M.cochainAugmentation T c) := by
  refine (cochainValue_map p (𝟙 _) (𝟙 S) (pointSimplex S 0) c).trans ?_
  refine Eq.trans ?_ (pull_cochainValue p (𝟙 T) (pointSimplex T 0) c).symm
  rw [Category.comp_id, Category.id_comp, eq_pointSimplex (MulActionHom.comp _ _),
    eq_pointSimplex (MulActionHom.comp (pointSimplex T 0) _)]

theorem cochainAugmentation_push (p : S ⟶ T)
    (c : M.CochainGroup (prodObj S (point G)) 0) :
    M.cochainAugmentation T (M.cochainTransfer p (point G) 0 c) =
      M.push p (M.cochainAugmentation S c) := by
  refine (cochainTransfer_value (IsPullback.of_horiz_isIso ⟨by simp⟩ :
    IsPullback (𝟙 S) p p (𝟙 T)).flip (pointSimplex T 0) c).trans ?_
  rw [eq_pointSimplex (MulActionHom.comp _ _)]
  rfl

theorem bredonChains_d_eq_zero (S : Action FintypeCat.{u} G) (j : ℕ) :
    (M.bredonChains.obj (prodObj S (point G))).d j 0 = 0 := by
  by_cases h : j = 1
  · subst h
    exact (congrArg (functorTensor M.covariantModule).map
      (bredonSystem_d_one_zero (prodObj S (point G)))).trans (Functor.map_zero _ _ _)
  · exact HomologicalComplex.shape _ _ _ fun h' => h (by simpa using h'.symm)

theorem bredonCochains_d_eq_zero (S : Action FintypeCat.{u} G) (j : ℕ) :
    (M.bredonCochains.obj (op (prodObj S (point G)))).d 0 j = 0 := by
  by_cases h : j = 1
  · subst h
    exact (congrArg (fun φ => ((linearYoneda ℤ _).obj M.contravariantModule).map (Quiver.Hom.op φ))
      (bredonSystem_d_one_zero (prodObj S (point G)))).trans (Functor.map_zero _ _ _)
  · exact HomologicalComplex.shape _ _ _ fun h' => h (by simpa using h'.symm)

theorem bredonChains_d_zero (P : GSpacePair G) (j : ℕ) : (M.bredonChains.obj P).d 0 j = 0 :=
  HomologicalComplex.shape _ _ _ (by simp)

theorem bredonCochains_d_zero (P : GSpacePair G) (j : ℕ) :
    (M.bredonCochains.obj (op P)).d j 0 = 0 :=
  HomologicalComplex.shape _ _ _ (by simp)

/-- The isomorphism `H_0(S × P; M) ≅ C_0(S × P; M)`. -/
def bredonHomologyZeroIso (S : Action FintypeCat.{u} G) :
    (M.bredonHomology 0).obj (prodObj S (point G)) ≅
      (M.bredonChains.obj (prodObj S (point G))).X 0 :=
  homologyIsoOfZero _ 0 (M.bredonChains_d_zero _)
    (M.bredonChains_d_eq_zero S)

/-- The isomorphism `H^0(S × P; M) ≅ C^0(S × P; M)`. -/
def bredonCohomologyZeroIso (S : Action FintypeCat.{u} G) :
    (M.bredonCohomology 0).obj (op (prodObj S (point G))) ≅
      (M.bredonCochains.obj (op (prodObj S (point G)))).X 0 :=
  homologyIsoOfZero _ 0 (M.bredonCochains_d_eq_zero S) (M.bredonCochains_d_zero _)

/-- **`H_0(S × P; M) ≅ M(S)`** for a finite `G`-set `S`. -/
def bredonHomologyZeroEquiv (S : Action FintypeCat.{u} G) :
    (M.bredonHomology 0).obj (prodObj S (point G)) ≃+ M.obj S :=
  (M.bredonHomologyZeroIso S).toLinearEquiv.toAddEquiv.trans (M.chainAugmentation S)

/-- **`H^0(S × P; M) ≅ M(S)`** for a finite `G`-set `S`. -/
def bredonCohomologyZeroEquiv (S : Action FintypeCat.{u} G) :
    (M.bredonCohomology 0).obj (op (prodObj S (point G))) ≃+ M.obj S :=
  (M.bredonCohomologyZeroIso S).toLinearEquiv.toAddEquiv.trans (M.cochainAugmentation S)

theorem bredonHomologyZeroEquiv_push (p : S ⟶ T)
    (x : (M.bredonHomology 0).obj (prodObj S (point G))) :
    M.bredonHomologyZeroEquiv T ((M.bredonHomology 0).map (prodMap p (𝟙 (point G))) x) =
      M.push p (M.bredonHomologyZeroEquiv S x) :=
  (congrArg (M.chainAugmentation T) (ConcreteCategory.congr_hom (homologyIsoOfZero_naturality
    (M.bredonChains.map (prodMap p (𝟙 (point G)))) 0 (M.bredonChains_d_zero _)
      (M.bredonChains_d_eq_zero S) (M.bredonChains_d_zero _)
      (M.bredonChains_d_eq_zero T)) x)).trans (M.chainAugmentation_push p _)

theorem bredonHomologyZeroEquiv_pull (p : S ⟶ T)
    (x : (M.bredonHomology 0).obj (prodObj T (point G))) :
    M.bredonHomologyZeroEquiv S
        (HomologicalComplex.homologyMap (M.chainTransferHom p (point G)) 0 x) =
      M.pull p (M.bredonHomologyZeroEquiv T x) :=
  (congrArg (M.chainAugmentation S) (ConcreteCategory.congr_hom (homologyIsoOfZero_naturality
    (M.chainTransferHom p (point G)) 0 (M.bredonChains_d_zero _)
      (M.bredonChains_d_eq_zero T) (M.bredonChains_d_zero _)
      (M.bredonChains_d_eq_zero S)) x)).trans (M.chainAugmentation_pull p _)

theorem bredonCohomologyZeroEquiv_pull (p : S ⟶ T)
    (x : (M.bredonCohomology 0).obj (op (prodObj T (point G)))) :
    M.bredonCohomologyZeroEquiv S ((M.bredonCohomology 0).map (prodMap p (𝟙 (point G))).op x) =
      M.pull p (M.bredonCohomologyZeroEquiv T x) :=
  (congrArg (M.cochainAugmentation S) (ConcreteCategory.congr_hom (homologyIsoOfZero_naturality
    (M.bredonCochains.map (prodMap p (𝟙 (point G))).op) 0 (M.bredonCochains_d_eq_zero T)
      (M.bredonCochains_d_zero _) (M.bredonCochains_d_eq_zero S)
      (M.bredonCochains_d_zero _)) x)).trans (M.cochainAugmentation_pull p _)

theorem bredonCohomologyZeroEquiv_push (p : S ⟶ T)
    (x : (M.bredonCohomology 0).obj (op (prodObj S (point G)))) :
    M.bredonCohomologyZeroEquiv T (M.cohomologyTransferApp p (point G) 0 x) =
      M.push p (M.bredonCohomologyZeroEquiv S x) :=
  (congrArg (M.cochainAugmentation T) (ConcreteCategory.congr_hom (homologyIsoOfZero_naturality
    (M.cochainTransferHom p (point G)) 0 (M.bredonCochains_d_eq_zero S)
      (M.bredonCochains_d_zero _) (M.bredonCochains_d_eq_zero T)
      (M.bredonCochains_d_zero _)) x)).trans (M.cochainAugmentation_push p _)

/-- **`H_0(S; M) ≅ M(S)`** for a finite `G`-set `S`, as a discrete `G`-space. -/
def bredonHomologyDiscreteEquiv (S : Action FintypeCat.{u} G) :
    (M.bredonHomology 0).obj ((discreteFunctor G).obj S) ≃+ M.obj S :=
  ((M.bredonHomology 0).mapIso (discreteIsoProd S)).toLinearEquiv.toAddEquiv.trans
    (M.bredonHomologyZeroEquiv S)

/-- **`H_0(?; M)` is naturally equivalent to `M_*`** on finite `G`-sets. -/
theorem bredonHomologyDiscreteEquiv_push (p : S ⟶ T)
    (x : (M.bredonHomology 0).obj ((discreteFunctor G).obj S)) :
    M.bredonHomologyDiscreteEquiv T ((M.bredonHomology 0).map ((discreteFunctor G).map p) x) =
      M.push p (M.bredonHomologyDiscreteEquiv S x) :=
  (congrArg (M.bredonHomologyZeroEquiv T) (ConcreteCategory.congr_hom
    (map_comp_eq_map_comp (M.bredonHomology 0) (discreteIsoProd_naturality p)) x)).trans
      (M.bredonHomologyZeroEquiv_push p _)

/-- **`H^0(S; M) ≅ M(S)`** for a finite `G`-set `S`, as a discrete `G`-space. -/
def bredonCohomologyDiscreteEquiv (S : Action FintypeCat.{u} G) :
    (M.bredonCohomology 0).obj (op ((discreteFunctor G).obj S)) ≃+ M.obj S :=
  ((M.bredonCohomology 0).mapIso (discreteIsoProd S).symm.op).toLinearEquiv.toAddEquiv.trans
    (M.bredonCohomologyZeroEquiv S)

theorem discreteIsoProd_inv_naturality (p : S ⟶ T) :
    prodMap p (𝟙 (point G)) ≫ (discreteIsoProd T).inv =
      (discreteIsoProd S).inv ≫ (discreteFunctor G).map p :=
  rfl

/-- **`H^0(?; M)` is naturally equivalent to `M^*`** on finite `G`-sets. -/
theorem bredonCohomologyDiscreteEquiv_pull (p : S ⟶ T)
    (x : (M.bredonCohomology 0).obj (op ((discreteFunctor G).obj T))) :
    M.bredonCohomologyDiscreteEquiv S
        ((M.bredonCohomology 0).map ((discreteFunctor G).map p).op x) =
      M.pull p (M.bredonCohomologyDiscreteEquiv T x) :=
  (congrArg (M.bredonCohomologyZeroEquiv S) (ConcreteCategory.congr_hom
    (map_comp_eq_map_comp (M.bredonCohomology 0)
      (congrArg Quiver.Hom.op (discreteIsoProd_inv_naturality p)).symm) x)).trans
        (M.bredonCohomologyZeroEquiv_pull p _)

variable [Finite G]

/-- **`H_0(−; M)` with the Mackey structure is naturally equivalent to `M`**
(tom Dieck, *Transformation Groups*, II (9.6)). -/
def bredonHomologyZeroNatEquiv :
    (M.bredonHomologyMackeyStructure.mackeyFunctor 0 (point G)).NatEquiv M where
  equiv := M.bredonHomologyZeroEquiv
  equiv_push := M.bredonHomologyZeroEquiv_push
  equiv_pull := M.bredonHomologyZeroEquiv_pull

/-- **`H^0(−; M)` with the Mackey structure is naturally equivalent to `M`**
(tom Dieck, *Transformation Groups*, II (9.6)). -/
def bredonCohomologyZeroNatEquiv :
    (M.bredonCohomologyMackeyStructure.mackeyFunctor 0 (point G)).NatEquiv M where
  equiv := M.bredonCohomologyZeroEquiv
  equiv_push := M.bredonCohomologyZeroEquiv_push
  equiv_pull := M.bredonCohomologyZeroEquiv_pull

end MackeyFunctor

end TopComb
