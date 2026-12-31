import RandomThresholds.PruningGraphUniversal

/-! The actual word group of a graph of triangular spaces joined by
connector edges is the genuine free product of the vertex-space groups
and cyclic chord groups, established by the actual universal cover. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

/-- The actual evaluation homomorphism from the assembled based
edge-word group to its free product of genuine local groups. -/
def graphEval (b : Sigma V) :
    (graphAssembly V E F X A src dst P).WordClass b b →* GAGroup (J := J) V E F X a :=
  (graphAssembly V E F X A src dst P).evalLoop
    (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P) b

theorem graphEval_surjective (hA : A.IsTree) (b : Sigma V) :
    Function.Surjective (graphEval V E F X a p A src dst P b) := by
  intro g
  obtain ⟨w,hw⟩ := graphAssemblyCover_connected V E F X a p A src dst P hA (1,b) (g,b)
  have hproj := (graphAssembly V E F X A src dst P).project_cover_walk
    (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P) hw
  have hval := (graphAssembly V E F X A src dst P).cover_walk_eq_lift
    (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P) hw
  refine ⟨WordClass.mk hproj,?_⟩
  change wordValue (graphVoltage V E F X a p A) (w.map projectCoverDart) = g
  simpa only [one_mul] using hval.2.symm

theorem graphEval_ker (hA : A.IsTree) (b : Sigma V) (w : (graphAssembly V E F X A src dst P).WordClass b b)
    (hw : graphEval V E F X a p A src dst P b w = 1) : w = 1 := by
  induction w using Quotient.inductionOn with
  | _ w =>
    change wordValue (graphVoltage V E F X a p A) w.1 = 1 at hw
    have hl := (graphAssembly V E F X A src dst P).liftWalk
      (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P) w.2 1
    rw [hw,mul_one] at hl
    have hn := graphAssemblyCover_null V E F X a p A src dst P hA hl
    have hp := (graphAssembly V E F X A src dst P).project_cover_pathRel
      (graphVoltage V E F X a p A) (graphVoltage_face V E F X a p A src dst P) hn
    have hmap (g : GAGroup (J := J) V E F X a) (w : List (Dart (AssemblyEdge E A (J := J)))) :
        (liftWord (graphVoltage V E F X a p A) g w).map projectCoverDart = w := by
      induction w generalizing g with
      | nil => rfl
      | cons d w ih =>
        change projectCoverDart (liftDart _ g d) :: _ = d :: w
        rw [project_liftDart,ih]
    rw [hmap] at hp
    exact WordClass.sound hp

theorem graphEval_injective (hA : A.IsTree) (b : Sigma V) :
    Function.Injective (graphEval V E F X a p A src dst P b) := by
  intro g h he
  have hk : graphEval V E F X a p A src dst P b (g*h⁻¹) = 1 := by
    rw [map_mul,map_inv,he,mul_inv_cancel]
  exact eq_of_mul_inv_eq_one (graphEval_ker V E F X a p A src dst P hA b _ hk)

/-- Actual isomorphism of the assembled based loop group with the
free product of vertex-space groups and one infinite cyclic generator
per non-tree edge, with the above prescribed voltage evaluation. -/
noncomputable def graphFreeProductEquiv (hA : A.IsTree) (b : Sigma V) :
    (graphAssembly V E F X A src dst P).WordClass b b ≃* GAGroup (J := J) V E F X a :=
  MulEquiv.ofBijective (graphEval V E F X a p A src dst P b)
    ⟨graphEval_injective V E F X a p A src dst P hA b,
    graphEval_surjective V E F X a p A src dst P hA b⟩

#print axioms graphEval_surjective
#print axioms graphEval_injective
#print axioms graphFreeProductEquiv

end RandomThresholds.Pruning
