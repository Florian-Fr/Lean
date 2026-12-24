module

public import TopComb.Mackey.BredonHomology.Chains
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# The Bredon chain functors are projective over the orbit category

For a finite group `G` and a pair `(X, A)` of `G`-spaces, the functor
`S ↦ C_n(Hom_G(S, X), Hom_G(S, A))`, restricted to the transitive `G`-sets, is a projective object
of the category of contravariant functors from transitive `G`-sets to abelian groups
(`projective_orbitSystem`): it is the direct sum of the representable functors of the `G`-orbits
of singular `n`-simplices of `X` which do not lie in `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MulAction Opposite Simplicial

namespace TopComb

universe u

variable {G : Type u} [Group G]

namespace FinGSet

section OrbitObject

variable {Y : Type u} [MulAction G Y]

/-- The points of an orbit of a `G`-set, as a sub-`G`-set. -/
def OrbitPoints (o : orbitRel.Quotient G Y) : Type u :=
  {y : Y // (Quotient.mk (orbitRel G Y) y) = o}

theorem mk_smul_eq (g : G) (y : Y) :
    (Quotient.mk (orbitRel G Y) (g • y)) = Quotient.mk (orbitRel G Y) y :=
  Quotient.sound ⟨g, rfl⟩

instance (o : orbitRel.Quotient G Y) : MulAction G (OrbitPoints o) where
  smul g y := ⟨g • y.1, (mk_smul_eq g y.1).trans y.2⟩
  one_smul y := Subtype.ext (one_smul G y.1)
  mul_smul g h y := Subtype.ext (mul_smul g h y.1)

instance [Finite G] (o : orbitRel.Quotient G Y) : Finite (OrbitPoints o) := by
  induction o using Quotient.inductionOn with
  | h x =>
    refine Finite.of_surjective
      (fun g : G => (⟨g • x, mk_smul_eq g x⟩ : OrbitPoints (Quotient.mk (orbitRel G Y) x)))
      fun y => ?_
    obtain ⟨g, hg⟩ := Quotient.exact y.2
    exact ⟨g, Subtype.ext hg⟩

/-- The inclusion of an orbit. -/
def orbitPointsIncl (o : orbitRel.Quotient G Y) : OrbitPoints o →[G] Y where
  toFun := Subtype.val
  map_smul' _ _ := rfl

variable [Finite G]

/-- An orbit of an arbitrary `G`-set as a transitive finite `G`-set, for a finite group `G`. -/
def orbitObject (o : orbitRel.Quotient G Y) : OrbitSets G :=
  ⟨finObj G (OrbitPoints o), by
    induction o using Quotient.inductionOn with
    | h x =>
      refine ⟨⟨x, rfl⟩, fun y => ?_⟩
      obtain ⟨g, hg⟩ := Quotient.exact y.2
      exact ⟨g, Subtype.ext hg⟩⟩

/-- The inclusion of an orbit as a `G`-map out of the object `orbitObject o`. -/
def orbitObjectIncl (o : orbitRel.Quotient G Y) : (orbitObject o).obj.V →[G] Y where
  toFun := Subtype.val
  map_smul' _ _ := rfl

/-- The factorization of a `G`-map with values in one orbit. -/
def orbitFactor {S : OrbitSets G} (α : S.obj.V →[G] Y) (o : orbitRel.Quotient G Y)
    (h : ∀ s, Quotient.mk (orbitRel G Y) (α s) = o) : S ⟶ orbitObject o :=
  ObjectProperty.homMk (homOf ⟨fun s => (⟨α s, h s⟩ : OrbitPoints o),
    fun g s => Subtype.ext (map_smul α g s)⟩)

theorem orbitFactor_incl {S : OrbitSets G} (α : S.obj.V →[G] Y) (o : orbitRel.Quotient G Y)
    (h : ∀ s, Quotient.mk (orbitRel G Y) (α s) = o) :
    (orbitObjectIncl o).comp (BurnsideCat.toHom (orbitFactor α o h).hom) = α :=
  MulActionHom.ext fun _ => rfl

theorem comp_orbitFactor {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] Y)
    (o : orbitRel.Quotient G Y) (h : ∀ s, Quotient.mk (orbitRel G Y) (α s) = o) :
    f ≫ orbitFactor α o h = orbitFactor (α.comp (BurnsideCat.toHom f.hom)) o fun _ => h _ :=
  ObjectProperty.hom_ext _ (MackeyFunctor.hom_ext_toHom fun _ => rfl)

omit [Finite G] in
/-- A `G`-map out of a transitive `G`-set has values in one orbit. -/
theorem mk_apply_eq (S : OrbitSets G) (α : S.obj.V →[G] Y) (s t : S.obj.V) :
    Quotient.mk (orbitRel G Y) (α s) = Quotient.mk (orbitRel G Y) (α t) := by
  obtain ⟨x, hx⟩ := S.property
  obtain ⟨g, rfl⟩ := hx s
  obtain ⟨h, rfl⟩ := hx t
  rw [map_smul, map_smul, mk_smul_eq, mk_smul_eq]

/-- A base point of a transitive `G`-set. -/
def orbitBase (S : OrbitSets G) : S.obj.V :=
  S.property.choose

end OrbitObject

end FinGSet

open FinGSet GSpacePair

variable (G) in
/-- The Bredon chain functors `S ↦ C_*(Hom_G(S, X), Hom_G(S, A))` on the transitive `G`-sets. -/
def orbitSystem : GSpacePair G ⥤ ChainComplex ((OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ) ℕ :=
  bredonSystem G ⋙
    ((Functor.whiskeringLeft _ _ _).obj (orbitInclusion G).op).mapHomologicalComplex _

variable {P : GSpacePair G} {n : ℕ}

/-- The natural transformation from the Bredon chain functors over the orbits with prescribed
values on the generators. -/
def orbitSystemLift (N : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ)
    (φ : ∀ S : OrbitSets G, (S.obj.V →[G] P.Simplex n) → N.obj (op S))
    (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
    (hn : ∀ {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n),
      N.map f.op (φ T α) = φ S (α.comp (BurnsideCat.toHom f.hom))) :
    ((orbitSystem G).obj P).X n ⟶ N where
  app S := ModuleCat.ofHom (functorIntLinear (bredonLift (φ S.unop) (hφ S.unop)))
  naturality S T f := by
    refine ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
      (bredon_hom_ext (P := P) (n := n) (S := S.unop.obj) fun α => ?_))
    have h1 := bredonGen_map (P := P) (n := n) f.unop.hom α
    refine (congrArg (bredonLift (φ T.unop) (hφ T.unop)) h1).trans ?_
    refine (bredonLift_gen _ _ _).trans ((hn f.unop α).symm.trans ?_)
    exact (congrArg (N.map f) (bredonLift_gen (φ S.unop) (hφ S.unop) α)).symm

theorem orbitSystemLift_gen (N : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ)
    (φ : ∀ S : OrbitSets G, (S.obj.V →[G] P.Simplex n) → N.obj (op S))
    (hφ : ∀ S α, (∀ s, α s ∈ P.simplexSub n) → φ S α = 0)
    (hn : ∀ {S T : OrbitSets G} (f : S ⟶ T) (α : T.obj.V →[G] P.Simplex n),
      N.map f.op (φ T α) = φ S (α.comp (BurnsideCat.toHom f.hom))) (S : OrbitSets G)
    (α : S.obj.V →[G] P.Simplex n) :
    (orbitSystemLift N φ hφ hn).app (op S) (bredonGen P n S.obj α) = φ S α :=
  bredonLift_gen (φ S) (hφ S) α

theorem orbitSystem_hom_ext {N : (OrbitSets G)ᵒᵖ ⥤ ModuleCat.{u} ℤ}
    {φ ψ : ((orbitSystem G).obj P).X n ⟶ N}
    (h : ∀ (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n),
      φ.app (op S) (bredonGen P n S.obj α) = ψ.app (op S) (bredonGen P n S.obj α)) : φ = ψ :=
  NatTrans.ext (funext fun S => ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (bredon_hom_ext (P := P) (n := n) (S := S.unop.obj) fun α => h S.unop α)))

/-- **The Bredon chain functors are projective over the orbit category.** -/
instance projective_orbitSystem [Finite G] (P : GSpacePair G) (n : ℕ) :
    Projective (((orbitSystem G).obj P).X n) where
  factors {N' N} f e he := by
    have hsurj : ∀ S, Function.Surjective (e.app S) := fun S =>
      (ModuleCat.epi_iff_surjective _).1 ((NatTrans.epi_iff_epi_app e).1 he S)
    have hex : ∀ o : orbitRel.Quotient G (P.Simplex n), ∃ x : N'.obj (op (orbitObject o)),
        e.app _ x = f.app (op (orbitObject o)) (bredonGen P n _ (orbitObjectIncl o)) ∧
          ((∀ y, orbitObjectIncl o y ∈ P.simplexSub n) → x = 0) := by
      intro o
      by_cases h : ∀ y, orbitObjectIncl o y ∈ P.simplexSub n
      · refine ⟨0, ?_, fun _ => rfl⟩
        exact (map_zero _).trans ((congrArg (f.app (op (orbitObject o)))
          (bredonGen_eq_zero h)).trans (map_zero (f.app (op (orbitObject o))).hom)).symm
      · obtain ⟨x, hx⟩ := hsurj _ (f.app (op (orbitObject o)) (bredonGen P n _ (orbitObjectIncl o)))
        exact ⟨x, hx, fun h' => absurd h' h⟩
    choose x hx hx0 using hex
    let φ : ∀ S : OrbitSets G, (S.obj.V →[G] P.Simplex n) → N'.obj (op S) := fun S α =>
      N'.map (orbitFactor α _ fun s => mk_apply_eq S α s (orbitBase S)).op (x _)
    have hφ : ∀ (S : OrbitSets G) (α : S.obj.V →[G] P.Simplex n) (o)
        (h : ∀ s, Quotient.mk (orbitRel G _) (α s) = o),
        φ S α = N'.map (orbitFactor α o h).op (x o) := by
      intro S α o h
      obtain rfl := h (orbitBase S)
      rfl
    refine ⟨orbitSystemLift N' φ ?_ ?_, orbitSystem_hom_ext fun S α => ?_⟩
    · intro S α h
      change N'.map _ (x _) = 0
      rw [hx0, map_zero]
      intro y
      obtain ⟨g, hg⟩ := Quotient.exact y.2
      have : orbitObjectIncl _ y = g • α (orbitBase S) := hg.symm
      rw [this]
      exact smul_mem_simplexSub g (h _)
    · intro S T f α
      rw [hφ S (α.comp (BurnsideCat.toHom f.hom)) _ fun s => mk_apply_eq T α _ (orbitBase T),
        ← comp_orbitFactor f α _ fun s => mk_apply_eq T α s (orbitBase T), op_comp, N'.map_comp]
      rfl
    · refine (congrArg (e.app (op S)) (orbitSystemLift_gen _ _ _ _ S α)).trans ?_
      have h1 := ConcreteCategory.congr_hom (e.naturality
        (orbitFactor α _ fun s => mk_apply_eq S α s (orbitBase S)).op) (x _)
      have h2 := ConcreteCategory.congr_hom (f.naturality
        (orbitFactor α _ fun s => mk_apply_eq S α s (orbitBase S)).op)
        (bredonGen P n _ (orbitObjectIncl _))
      refine h1.trans ((congrArg (N.map _) (hx _)).trans (h2.symm.trans ?_))
      refine congrArg (f.app (op S)) ((bredonGen_map (P := P) (n := n) _ _).trans ?_)
      exact congrArg (bredonGen P n S.obj) (orbitFactor_incl α _ _)

end TopComb
