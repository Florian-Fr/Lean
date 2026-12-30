module

public import TopComb.PosetTowers.Representation

/-!
# Solving the two systems in Lift

Theorem 54 of Dey–Russold, arXiv:2505.08755. The local solution operators
need only be right inverses on the images. They need not commute with
structure maps. Each column is solved at its own grade.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

/-- Column at its birth grade. -/
def initial (A : Grading X) (i : A.Labels) : X.obj (A.birth i) :=
  A.columns.basis _ ⟨i,le_rfl⟩

/-- Solve `g b = f` one column at a time, then propagate upward in the poset. -/
def liftColumn (A : Grading X) (f : X ⟶ Z) (L : ∀ s, Z.obj s →ₗ[k] Y.obj s) : X ⟶ Y :=
  A.extend fun i => L _ ((f.app _).hom (initial A i))

theorem lift_initial (A : Grading X) (f : X ⟶ Z) (L : ∀ s, Z.obj s →ₗ[k] Y.obj s)
    (i : A.Labels) :
    ((liftColumn A f L).app _).hom (initial A i) = L _ ((f.app _).hom (initial A i)) :=
  (A.extend_basis (Y := Y) _ _ i le_rfl).trans (structureMap_refl Y _ _)

theorem solve_column (A : Grading X) (f : X ⟶ Z) (g : Y ⟶ Z)
    (L : ∀ s, Z.obj s →ₗ[k] Y.obj s)
    (hL : ∀ s x, x ∈ LinearMap.range (g.app s).hom → (g.app s).hom (L s x) = x)
    (hf : ∀ s x, (f.app s).hom x ∈ LinearMap.range (g.app s).hom)
    (s : P) (x : X.obj s) :
    (g.app s).hom (((liftColumn A f L).app s).hom x) = (f.app s).hom x := by
  refine LinearMap.congr_fun (f := (g.app s).hom ∘ₗ ((liftColumn A f L).app s).hom)
    (g := (f.app s).hom) ((A.columns.basis s).ext ?_) x
  rintro ⟨i,h⟩
  rw [LinearMap.comp_apply, liftColumn, A.extend_basis, app_structureMap, hL _ _ (hf _ _),
    ← app_structureMap, initial, A.columns.map_basis_of_mem h i le_rfl h]

variable {S : Segment P k} (U : Generators S.R) (V : Resolution S.C) (W : Resolution S.L)

/-- Linear combinations of representatives of the active simplices give
the generator lifts. A local solution in the left relation module gives
the lift on the middle relations. -/
def liftData (D : ∀ s, S.C.obj s →ₗ[k] V.G.obj s) (E : ∀ s, S.L.obj s →ₗ[k] W.G.obj s)
    (hD : ∀ s x, (V.α.app s).hom (D s x) = x) (hE : ∀ s x, (W.α.app s).hom (E s x) = x)
    (L : ∀ s, W.G.obj s →ₗ[k] W.R.obj s)
    (hL : ∀ s x, x ∈ LinearMap.range (W.p.app s).hom → (W.p.app s).hom (L s x) = x) :
    Lifts S := by
  let d := liftColumn U.graded (U.α ≫ S.d) D
  let e := liftColumn V.graded (V.α ≫ S.e) E
  have hd := solve_column U.graded (U.α ≫ S.d) V.α D
    (fun s x _ => hD s x) (fun s _ => V.onto s _)
  have he := solve_column V.graded (V.α ≫ S.e) W.α E
    (fun s x _ => hE s x) (fun s _ => W.onto s _)
  refine ⟨U,V,W,d,e,liftColumn V.rel (V.p ≫ e) L,hd,he,
    solve_column V.rel (V.p ≫ e) W.p L hL ?_⟩
  intro s x
  rw [W.first s, LinearMap.mem_ker, comp_val]
  unfold e
  rw [he, comp_val, V.first.zero, map_zero]

/-- Solve the correction system for arbitrary generator lifts. -/
def liftCorrection (F : Lifts S) (L : ∀ s, F.W.G.obj s →ₗ[k] F.W.R.obj s)
    (hL : ∀ s x, x ∈ LinearMap.range (F.W.p.app s).hom → (F.W.p.app s).hom (L s x) = x) :
    Correction F := by
  refine ⟨liftColumn F.U.graded (F.d ≫ F.e) L,solve_column _ _ _ _ hL ?_⟩
  intro s x
  rw [F.W.first s, LinearMap.mem_ker, comp_val, F.lift_e, F.lift_d, S.zero]

/-- The two systems in Theorem 54 give the projective block complex (16). -/
theorem lift_piRep (D : ∀ s, S.C.obj s →ₗ[k] V.G.obj s)
    (E : ∀ s, S.L.obj s →ₗ[k] W.G.obj s)
    (hD : ∀ s x, (V.α.app s).hom (D s x) = x) (hE : ∀ s x, (W.α.app s).hom (E s x) = x)
    (L : ∀ s, W.G.obj s →ₗ[k] W.R.obj s)
    (hL : ∀ s x, x ∈ LinearMap.range (W.p.app s).hom → (W.p.app s).hom (L s x) = x) :
    IsPiRep S (liftCorrection (liftData U V W D E hD hE L hL) L hL).segment :=
  Correction.isPiRep _

end TopComb.TowerBases
