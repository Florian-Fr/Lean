module

public import TopComb.EquivariantDiagonal.ManifoldEvaluation
public import TopComb.SerreGeneralGroups.CupProducts
public import TopComb.TopologicalPach.CompactModTwo

/-!
# Classes of relative cocycles and relative cycles modulo two

A cocycle `φ` of the pair `(X, A)`, given as a function on the singular simplices of `X` that
vanishes on the simplices in `A`, has a class `TopComb.EquivariantDiagonal.cls A φ` in the relative
cohomology `Hⁿ(X, A; ℤ/2)`; every class is of this form (`exists_cls_eq`), and it is zero exactly
if `φ` is a relative coboundary (`cls_eq_zero_iff`). A singular chain `c` whose boundary lies in `A`
has a class in `Hₙ(X, A; ℤ/2)` on which `cls A φ` has the value `ev φ c`, and this class is zero
only if `∂c` is the boundary of a chain in `A` (`exists_relativeClass`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set TauCeti Simplicial Opposite TopComb TopComb.InvolutionDegree
open HomologicalComplex Module AlgebraicTopology

namespace TopComb.EquivariantDiagonal

set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

local notation "kk" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The pair `(X, A)`. -/
abbrev pr (A : Set X) : TopPair.{0} := TopPair.ofSubset (X := TopCat.of X) A

/-- The relative singular cohomology `Hⁿ(X, A; ℤ/2)`. -/
abbrev RelCoh (A : Set X) (n : ℕ) : ModuleCat.{0} (ZMod 2) :=
  (pr A).singularCohomology kk (ZMod 2) kk n

/-- The relative singular homology `Hₙ(X, A; ℤ/2)`. -/
abbrev RelHom (A : Set X) (n : ℕ) : ModuleCat.{0} (ZMod 2) := (pr A).singularHomology kk n

/-- The class of a relative cocycle. -/
def cls (A : Set X) (φ : Cochain X n) (h : Van A φ ∧ cobd n φ = 0) : RelCoh A n :=
  relClass (ZMod 2) (TopPair.toSSetPair.obj (pr A)) n ⟨φ, h⟩

theorem cls_eq_zero_iff {A : Set X} {φ : Cochain X n} (h : Van A φ ∧ cobd n φ = 0) :
    cls A φ h = 0 ↔ Cob A φ :=
  relClass_eq_zero_iff (P := TopPair.toSSetPair.obj (pr A)) ⟨φ, h⟩

theorem cls_congr {A : Set X} {φ ψ : Cochain X n} (e : φ = ψ) (h : Van A φ ∧ cobd n φ = 0)
    (h' : Van A ψ ∧ cobd n ψ = 0) : cls A φ h = cls A ψ h' := by
  subst e
  rfl

theorem cls_add {A : Set X} {φ ψ : Cochain X n} (h : Van A φ ∧ cobd n φ = 0)
    (h' : Van A ψ ∧ cobd n ψ = 0) (h'' : Van A (φ + ψ) ∧ cobd n (φ + ψ) = 0) :
    cls A (φ + ψ) h'' = cls A φ h + cls A ψ h' :=
  map_add (relClass (ZMod 2) (TopPair.toSSetPair.obj (pr A)) n) ⟨φ, h⟩ ⟨ψ, h'⟩

theorem exists_cls_eq {A : Set X} (a : RelCoh A n) : ∃ φ h, cls (n := n) A φ h = a := by
  obtain ⟨⟨φ, h⟩, rfl⟩ := surjective_relClass (k := ZMod 2)
    (P := TopPair.toSSetPair.obj (pr A)) (n := n) a
  exact ⟨φ, h, rfl⟩

/-- A pair without cohomology in degree `n` has no relative cocycles that are not coboundaries. -/
theorem acyclic_iff {A : Set X} : Acyclic A n ↔ Subsingleton (RelCoh A n) := by
  constructor
  · refine fun h => ⟨fun a b => ?_⟩
    obtain ⟨φ, h1, rfl⟩ := exists_cls_eq a
    obtain ⟨ψ, h2, rfl⟩ := exists_cls_eq b
    rw [(cls_eq_zero_iff h1).2 (h φ h1.1 h1.2), (cls_eq_zero_iff h2).2 (h ψ h2.1 h2.2)]
  · intro h φ h1 h2
    exact (cls_eq_zero_iff ⟨h1, h2⟩).1 (Subsingleton.elim _ _)

/-- The map of pairs induced by a continuous map. -/
abbrev prMap {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) : pr A ⟶ pr B :=
  TopPair.ofSubsetMap (TopCat.ofHom f) hf

/-- The pullback of the class of a cocycle is the class of the pullback. -/
theorem map_cls {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : MapsTo f A B) (φ : Cochain Y n)
    (h : Van B φ ∧ cobd n φ = 0) (h' : Van A (pull f φ) ∧ cobd n (pull f φ) = 0) :
    TopPair.singularCohomologyMap (prMap f hf) n (cls B φ h) = cls A (pull f φ) h' := by
  have h1 := congrArg (fun g => g.hom (cls B φ h))
    (TopPair.singularCohomologyMap_eq (R := kk) (k := ZMod 2) (M := kk) (prMap f hf) n)
  refine h1.trans ((homologyMap_relClass (TopPair.toSSetPair.map (prMap f hf)) ⟨φ, h⟩).trans ?_)
  refine congrArg (relClass (ZMod 2) (TopPair.toSSetPair.obj (pr A)) n) (Subtype.ext ?_)
  funext σ
  refine congrArg φ ?_
  have h2 : (TopPair.toSSetPair.map (prMap f hf)).right = TopCat.toSSet.map (TopCat.ofHom f) := by
    rw [TopPair.toSSetPair_map_right, TopPair.ofSubsetMap_fst]
  exact congrArg (fun g : TopCat.toSSet.obj (TopCat.of X) ⟶ TopCat.toSSet.obj (TopCat.of Y) =>
    g.app (op ⦋n⦌) σ) h2

/-- The conditions on the pullback of a relative cocycle. -/
theorem pull_cocycle {A : Set X} {B : Set Y} {f : C(X, Y)} (hf : MapsTo f A B) {φ : Cochain Y n}
    (h : Van B φ ∧ cobd n φ = 0) : Van A (pull f φ) ∧ cobd n (pull f φ) = 0 :=
  ⟨h.1.pull hf, by rw [cobd_pull, h.2]; rfl⟩

/-- Homotopic maps of pairs pull a cocycle back to cocycles with the same class. -/
theorem cls_pull_eq {A : Set X} {B : Set Y} {f g : C(X, Y)} (F : f.Homotopy g)
    (hF : ∀ (τ : unitInterval) (x : X), x ∈ A → F (τ, x) ∈ B) (φ : Cochain Y n)
    (h : Van B φ ∧ cobd n φ = 0) (h' : Van A (pull f φ) ∧ cobd n (pull f φ) = 0)
    (h'' : Van A (pull g φ) ∧ cobd n (pull g φ) = 0) :
    cls A (pull f φ) h' = cls A (pull g φ) h'' := by
  have hf : MapsTo f A B := fun x hx => F.apply_zero x ▸ hF 0 x hx
  have hg : MapsTo g A B := fun x hx => F.apply_one x ▸ hF 1 x hx
  rw [← map_cls f hf φ h h', ← map_cls g hg φ h h'']
  exact congrArg (fun u => u.hom (cls B φ h)) ((TopPair.ofSubsetHomotopy (X := TopCat.of X)
    (Y := TopCat.of Y) (g₀ := TopCat.ofHom f) (g₁ := TopCat.ofHom g) (B := A) (B' := B) F
      hF).congr_singularCohomologyMap kk (ZMod 2) kk n)

/-- **The class of a relative cycle.** -/
theorem exists_relativeClass {A : Set X} {c : Chain X (n + 1)}
    (hc : bd X n c ∈ InvolutionDegree.supp A n) :
    ∃ ζ : RelHom A (n + 1),
      (∀ φ h, (pr A).singularKronecker (ZMod 2) (n + 1) (cls (n := n + 1) A φ h) ζ = ev φ c) ∧
      (ζ = 0 → ∃ w ∈ InvolutionDegree.supp A (n + 1), bd X n c = bd X n w) := by
  let P := TopPair.toSSetPair.obj (pr A)
  let K := P.chainComplex kk
  let p : ∀ j, Chain X j →ₗ[ZMod 2] K.X j := fun j => ((P.chainComplexπ kk).f j).hom
  have hp : ∀ j (x : Chain X (j + 1)), K.d (j + 1) j (p (j + 1) x) = p j (bd X j x) := fun j x =>
    ConcreteCategory.congr_hom ((P.chainComplexπ kk).comm (j + 1) j) x
  have hp0 : ∀ j (x : Chain A j), p j (push (incl A) j x) = 0 := fun j x =>
    ConcreteCategory.congr_hom (P.chainComplex_condition_f kk j) x
  have hpk : ∀ j (x : Chain X j), p j x = 0 → x ∈ InvolutionDegree.supp A j := fun j x hx => by
    have hS := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ _
      (P.chainComplex_condition_f kk j)) (P.isColimitCokernelCoforkChainComplexX kk j)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS x hx
    exact mem_supp_iff_exists.2 ⟨y, hy⟩
  have hps : ∀ j, Function.Surjective (p j) := fun j =>
    (ModuleCat.epi_iff_surjective ((P.chainComplexπ kk).f j)).1 inferInstance
  have hd : K.d (n + 1) n (p (n + 1) c) = 0 := by
    obtain ⟨c', hc'⟩ := mem_supp_iff_exists.1 hc
    rw [hp, ← hc', hp0]
  let z := K.moduleCatCyclesMk (p (n + 1) c) n (by simp) hd
  refine ⟨K.homologyπ (n + 1) z, fun φ h => ?_, fun h => ?_⟩
  · let x : (relCochains (ZMod 2) P).X (n + 1) := ofRelValues (P := P) h.1
    have hx : relValues P (n + 1) x = φ := relValues_ofRelValues _
    have h1 := ConcreteCategory.congr_hom (TopPair.singularKronecker_homologyπ (R := kk) (M := kk)
      (pr A) (ZMod 2) (n + 1) ((relCochains (ZMod 2) P).moduleCatCyclesMk x (n + 1 + 1)
        (CochainComplex.next ℕ (n + 1)) (d_ofRelValues (P := P) ⟨φ, h⟩))) z
    refine h1.trans ?_
    have h2 : K.iCycles (n + 1) z = p (n + 1) c := iCycles_moduleCatCyclesMk _ _ _ _ _ _
    have h3 : (relCochains (ZMod 2) P).iCycles (n + 1) ((relCochains (ZMod 2) P).moduleCatCyclesMk x
        (n + 1 + 1) (CochainComplex.next ℕ (n + 1)) (d_ofRelValues (P := P) ⟨φ, h⟩)) = x :=
      iCycles_moduleCatCyclesMk _ _ _ _ _ _
    have h4 : ((P.chainComplexπ kk).f (n + 1) ≫ (show K.X (n + 1) ⟶ kk from x)) =
        (cochainValuesEquiv (ZMod 2) kk (TopCat.toSSet.obj (TopCat.of X)) (n + 1)).symm φ := by
      refine (cochainValuesEquiv (ZMod 2) kk (TopCat.toSSet.obj (TopCat.of X)) (n + 1)).injective ?_
      refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ φ).symm
      exact (relValues_eq_cochainValuesEquiv (P := pr A) x).symm.trans hx
    refine (congrArg₂ (fun (u : K.X (n + 1) ⟶ kk) v => u v) h3 h2).trans ?_
    exact congrArg (fun u : Chain X (n + 1) →ₗ[ZMod 2] ZMod 2 => u c)
      (congrArg ModuleCat.Hom.hom h4)
  · obtain ⟨y, hy⟩ := (K.moduleCat_homologyπ_eq_zero_iff (n := n + 1) (m := n + 2) (by simp) z).1 h
    obtain ⟨y', rfl⟩ := hps _ y
    have h1 : p (n + 1) (bd X (n + 1) y') = p (n + 1) c := by
      rw [← hp]
      have h2 := congrArg (K.iCycles (n + 1)) hy
      rwa [moduleCat_iCycles_toCycles_apply, iCycles_moduleCatCyclesMk] at h2
    refine ⟨c + bd X (n + 1) y', hpk _ _ ?_, ?_⟩
    · rw [map_add, h1, SmithComplex.add_self]
    · rw [map_add, bd_bd, add_zero]

end TopComb.EquivariantDiagonal
