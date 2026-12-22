module

public import TopComb.Mackey.Hyperelementary
public import TopComb.BurnsideRing.BlockIdempotents

/-!
# Burnside scalars and localization of Mackey functors

For a finite group and a Mackey functor on finite G-sets, pull back the Burnside ring of
the point to act on every value. We verify the restriction and transfer identities of
tom Dieck, *Transformation Groups*, IV (10.1), (10.2), (10.5). In particular they hold
after localization at the integers prime to p.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace TopComb.MackeyFunctor

open BurnsideOver BurnsideCat BurnsideRing FinGSet

universe u

variable {G : Type u} [Group G] [Finite G]
  (M : MackeyFunctor.{u, u, u} G) {S T : Action FintypeCat.{u} G}

/-- The point in the category of finite G-sets. -/
abbrev point (G : Type u) [Group G] [Finite G] := ⊤_ (Action FintypeCat.{u} G)

/-- The ring of the point acts through its pullback to the base. -/
def scalarsAt (S : Action FintypeCat.{u} G) : BurnsideRing G →+* BurnsideOver G S.V := by
  letI := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (point G))
  let φ := toHom (terminal.from S)
  exact
    { (BurnsideOver.pull φ).comp (pointEquiv (G := G) (point G).V).symm.toAddMonoidHom with
      map_one' := by
        change BurnsideOver.pull φ ((pointEquiv (G := G) (point G).V).symm 1) = 1
        rw [map_one, pull_one]
      map_mul' := fun a b => by
        change BurnsideOver.pull φ ((pointEquiv (G := G) (point G).V).symm (a * b)) = _
        rw [map_mul, pull_mul]
        rfl }

lemma pull_scalarsAt (f : S ⟶ T) (a : BurnsideRing G) :
    BurnsideOver.pull (toHom f) (scalarsAt T a) = scalarsAt S a := by
  let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (point G))
  let b := (pointEquiv (G := G) (point G).V).symm a
  change BurnsideOver.pull (toHom f) (BurnsideOver.pull (toHom (terminal.from T)) b) =
    BurnsideOver.pull (toHom (terminal.from S)) b
  rw [← pull_comp', ← terminal.comp_from f]
  rfl

lemma scalarsAt_point_classOf (T : Action FintypeCat.{u} G) :
    scalarsAt (point G) (classOf T.V) = classOver T.V (toHom (terminal.from T)) := by
  let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (point G))
  change BurnsideOver.pull (toHom (terminal.from (point G)))
    ((pointEquiv (G := G) (point G).V).symm (classOf T.V)) = _
  rw [show terminal.from (point G) = 𝟙 (point G) from terminal.hom_ext _ _,
    ← pointEquiv_classOver T.V (toHom (terminal.from T)), RingEquiv.symm_apply_apply]
  exact pull_id' _

/-- The canonical action of A(G) on a Mackey value. -/
scoped instance burnsideRingModule (S : Action FintypeCat.{u} G) :
    Module (BurnsideRing G) (M.obj S) where
  smul a x := M.burnsideAct S (scalarsAt S a) x
  one_smul x := by
    change M.burnsideAct S (scalarsAt S 1) x = x
    rw [map_one]
    exact M.burnsideModule.one_act S x
  mul_smul a b x := by
    change M.burnsideAct S (scalarsAt S (a * b)) x = _
    rw [map_mul]
    exact M.burnsideModule.mul_act S _ _ x
  add_smul a b x := by
    change M.burnsideAct S (scalarsAt S (a + b)) x = _
    rw [map_add, map_add]
    rfl
  zero_smul x := by
    change M.burnsideAct S (scalarsAt S 0) x = _
    rw [map_zero, map_zero]
    rfl
  smul_add a x y := map_add (M.burnsideAct S (scalarsAt S a)) x y
  smul_zero a := map_zero (M.burnsideAct S (scalarsAt S a))

/-- IV (10.1), the action on the source of a finite G-map is via restriction. -/
theorem pull_smul (f : S ⟶ T) (a : BurnsideRing G) (x : M.obj T) :
    M.pull f (a • x) = a • M.pull f x := by
  change M.pull f (M.burnsideAct T (scalarsAt T a) x) =
    M.burnsideAct S (scalarsAt S a) (M.pull f x)
  rw [← pull_scalarsAt f]
  exact M.burnsideModule.act.pull_mul f _ _

theorem push_smul (f : S ⟶ T) (a : BurnsideRing G) (x : M.obj S) :
    M.push f (a • x) = a • M.push f x := by
  change M.push f (M.burnsideAct S (scalarsAt S a) x) =
    M.burnsideAct T (scalarsAt T a) (M.push f x)
  rw [← pull_scalarsAt f]
  exact (M.burnsideModule.act.mul_push f _ _).symm

/-- The scalar obtained at G/H corresponds to restriction along the subgroup inclusion. -/
theorem scalarsAt_quotObj (H : Subgroup G) (a : BurnsideRing G) :
    scalarsAt (quotObj G H) a = (quotientEquiv H).symm (res H.subtype a) := by
  let := uniqueOfIsTerminal (terminalIsTerminal : IsTerminal (point G))
  let b := (pointEquiv (G := G) (point G).V).symm a
  have h : toHom (terminal.from (quotObj G H)) = toPoint (G := G) (point G).V (G ⧸ H) := by
    ext
    exact Subsingleton.elim _ _
  change BurnsideOver.pull (toHom (terminal.from (quotObj G H))) b = _
  rw [h]
  apply (quotientEquiv H).injective
  exact (quotientEquiv_pull (H := H) b).trans ((congrArg (res H.subtype)
    (RingEquiv.apply_symm_apply _ a)).trans (RingEquiv.apply_symm_apply _ _).symm)

/-- IV (10.1) with the A(H)-action written through the fibre equivalence. -/
theorem pull_quotObj_smul (H : Subgroup G) (a : BurnsideRing G) (x : M.obj (point G)) :
    M.pull (terminal.from (quotObj G H)) (a • x) =
      M.burnsideAct (quotObj G H) ((quotientEquiv H).symm (res H.subtype a))
        (M.pull (terminal.from (quotObj G H)) x) := by
  rw [pull_smul, ← scalarsAt_quotObj]
  rfl

/-- IV (10.2), restriction followed by induction acts by the orbit class. -/
theorem push_pull_point (T : Action FintypeCat.{u} G) (x : M.obj (point G)) :
    M.push (terminal.from T) (M.pull (terminal.from T) x) = classOf (G := G) T.V • x := by
  change _ = M.burnsideAct (point G) (scalarsAt (point G) (classOf T.V)) x
  rw [scalarsAt_point_classOf, burnsideAct_classOver]
  rfl

/-- IV (10.5), the analogous formula for the projection of a product with any G-set. -/
theorem push_pull_fst (T : Action FintypeCat.{u} G) (x : M.obj S) :
    let f := pullback.fst (terminal.from S) (terminal.from T)
    M.push f (M.pull f x) = classOf (G := G) T.V • x := by
  change _ = M.burnsideAct S (scalarsAt S (classOf T.V)) x
  rw [← pull_scalarsAt (terminal.from S), scalarsAt_point_classOf, pull_classOver_pullback,
    burnsideAct_classOver]
  rfl

/-- Restriction linear over the Burnside ring of the point. -/
def pullLinear (f : S ⟶ T) : M.obj T →ₗ[BurnsideRing G] M.obj S :=
  { M.pull f with map_smul' := M.pull_smul f }

/-- Transfer linear over the Burnside ring of the point. -/
def pushLinear (f : S ⟶ T) : M.obj S →ₗ[BurnsideRing G] M.obj T :=
  { M.push f with map_smul' := M.push_smul f }

variable (D : Submonoid (BurnsideRing G))

/-- Invert the scalars in D on the value at S. -/
abbrev locValue (S : Action FintypeCat.{u} G) := LocalizedModule D (M.obj S)

/-- Restriction after localization. -/
def locPull (f : S ⟶ T) : M.locValue D T →ₗ[Localization D] M.locValue D S :=
  LocalizedModule.map D (M.pullLinear f)

/-- Transfer after localization. -/
def locPush (f : S ⟶ T) : M.locValue D S →ₗ[Localization D] M.locValue D T :=
  LocalizedModule.map D (M.pushLinear f)

theorem locPush_locPull_point (T : Action FintypeCat.{u} G) (x : M.locValue D (point G)) :
    M.locPush D (terminal.from T) (M.locPull D (terminal.from T) x) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    rw [locPull, locPush, LocalizedModule.map_mk, LocalizedModule.map_mk,
      IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    exact congrArg (fun y => LocalizedModule.mk y d) (M.push_pull_point T x)

theorem locPush_locPull_fst (T : Action FintypeCat.{u} G) (x : M.locValue D S) :
    let f := pullback.fst (terminal.from S) (terminal.from T)
    M.locPush D f (M.locPull D f x) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • x := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    dsimp only
    rw [locPull, locPush, LocalizedModule.map_mk, LocalizedModule.map_mk,
      IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    exact congrArg (fun y => LocalizedModule.mk y d) (M.push_pull_fst T x)

theorem locMackey {U V : Action FintypeCat.{u} G} {F : U ⟶ S} {J : U ⟶ T} {h : S ⟶ V}
    {f : T ⟶ V} (c : IsPullback F J h f) (x : M.locValue D T) :
    M.locPush D F (M.locPull D J x) = M.locPull D h (M.locPush D f x) := by
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [locPull, locPush, LocalizedModule.map_mk]
    exact congrArg (fun y => LocalizedModule.mk y d) (DFunLike.congr_fun (M.mackey c) x)

/-- The two projections used to define stable elements. -/
abbrev left (T : Action FintypeCat.{u} G) :=
  pullback.fst (terminal.from T) (terminal.from T)
abbrev right (T : Action FintypeCat.{u} G) :=
  pullback.snd (terminal.from T) (terminal.from T)

/-- Stable elements, the equalizer in degree zero in the augmented complex IV (10.4). -/
def stableValues (T : Action FintypeCat.{u} G) : Submodule (Localization D) (M.locValue D T) :=
  LinearMap.ker (M.locPull D (left T) - M.locPull D (right T))

theorem mem_stableValues {y : M.locValue D T} :
    y ∈ M.stableValues D T ↔ M.locPull D (left T) y = M.locPull D (right T) y := by
  rw [stableValues, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

theorem locPull_mem_stableValues (T : Action FintypeCat.{u} G) (x : M.locValue D (point G)) :
    M.locPull D (terminal.from T) x ∈ M.stableValues D T := by
  rw [mem_stableValues]
  induction x using LocalizedModule.induction_on with
  | h x d =>
    simp only [locPull, LocalizedModule.map_mk]
    apply congrArg (fun y => LocalizedModule.mk y d)
    change M.pull (left T) (M.pull (terminal.from T) x) =
      M.pull (right T) (M.pull (terminal.from T) x)
    rw [← pull_comp_apply, ← pull_comp_apply, terminal.hom_ext (left T ≫ terminal.from T)
      (right T ≫ terminal.from T)]

/-- On stable elements, restriction after transfer is also multiplication by [T]. -/
theorem locPull_locPush_of_stable {y : M.locValue D T} (hy : y ∈ M.stableValues D T) :
    M.locPull D (terminal.from T) (M.locPush D (terminal.from T) y) =
      algebraMap (BurnsideRing G) (Localization D) (classOf T.V) • y := by
  rw [← locMackey M D (IsPullback.of_hasPullback (terminal.from T) (terminal.from T))]
  change M.locPush D (left T) (M.locPull D (right T) y) = _
  rw [← (M.mem_stableValues D).mp hy]
  exact M.locPush_locPull_fst D T y

/-- IV (10.7). Inverting [T] identifies the value at the point with the stable elements
at T by restriction. In particular take T = G/H and localize at any prime avoiding [G/H]. -/
def stableValuesEquiv (T : Action FintypeCat.{u} G) (hT : classOf (G := G) T.V ∈ D) :
    M.locValue D (point G) ≃ₗ[Localization D] M.stableValues D T :=
  LinearEquiv.ofBijective
    ((M.locPull D (terminal.from T)).codRestrict _ (M.locPull_mem_stableValues D T)) (by
      have hu := IsLocalization.map_units (Localization D) (⟨_, hT⟩ : D)
      constructor
      · intro x y h
        apply hu.smul_bijective.1
        change algebraMap _ (Localization D) (classOf T.V) • x =
          algebraMap _ (Localization D) (classOf T.V) • y
        rw [← locPush_locPull_point, ← locPush_locPull_point]
        exact congrArg (M.locPush D (terminal.from T)) (congrArg Subtype.val h)
      · intro y
        obtain ⟨z, hz⟩ := hu.smul_bijective.2 y
        refine ⟨M.locPush D (terminal.from T) z, Subtype.ext ?_⟩
        exact (M.locPull_locPush_of_stable D z.2).trans (congrArg Subtype.val hz))

lemma stableValuesEquiv_apply (T : Action FintypeCat.{u} G) (hT : classOf (G := G) T.V ∈ D)
    (x : M.locValue D (point G)) :
    (M.stableValuesEquiv D T hT x : M.locValue D T) = M.locPull D (terminal.from T) x := rfl

end TopComb.MackeyFunctor
