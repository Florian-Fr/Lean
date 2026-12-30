module

public import TopComb.TowerScatter.Lists

/-!
# Computing a sparse demand and its graveyard entry

Steps 1(a) and 2(a) of Lift in §4 of arXiv:2505.08755. A row
increment adds one to the selected coordinate and one to the extra
entry. This works also for repeated rows that cancel. One read of
the row label and two increments are charged for each occurrence.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open TopComb.TowerBases TopComb.ForestResolution TopComb.TowerWork
open scoped Classical

universe u

namespace TopComb.TowerScatter

variable {P : Type u} [PartialOrder P] {k : Type} [Field k] {X Y Z : Diagram P k}

variable (A : Grading X) {s : P}

/-- The stored coordinates, the extra vertex and the work counter. -/
structure Register where
  /-- Ordinary entries, indexed by global row labels. -/
  coeff : A.Labels →₀ k
  /-- Entry at the graveyard. -/
  extra : k
  /-- Number of label reads and arithmetic updates. -/
  steps : ℕ

/-- The empty register. -/
def clear : Register A := ⟨0,0,0⟩

/-- Process a single row label. -/
def tick (r : Register A) (j : Row A s) : Register A :=
  ⟨r.coeff.update j.val (r.coeff j.val + 1),r.extra + 1,r.steps + 3⟩

theorem tick_coeff (r : Register A) (j : Row A s) :
    (tick A r j).coeff = r.coeff + Finsupp.single j.val 1 := by
  ext i
  simp only [tick,Finsupp.update_apply,Finsupp.add_apply,Finsupp.single_apply]
  by_cases h : i = j.val
  · subst i; simp
  simp [h,Ne.symm h]

/-- Read the whole demand at one grade. -/
def consume (L : List (Row A s)) (r : Register A) := L.foldl (tick A) r

/-- The ordinary demand expressed as a vector at grade `s`. -/
def vector (s : P) (r : Register A) : X.obj s :=
  Finsupp.linearCombination k (A.columns.gen s) r.coeff

/-- The extra entry equals the sum of the other entries. -/
def Balanced (r : Register A) := r.extra = r.coeff.sum (fun _ x => x)

theorem tick_balanced (r : Register A) (j : Row A s) (h : Balanced A r) :
    Balanced A (tick A r j) := by
  unfold Balanced at *
  rw [tick_coeff,Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl,← h]
  rfl

theorem tick_vector (r : Register A) (j : Row A s) :
    vector A s (tick A r j) = vector A s r + A.columns.basis s j := by
  rw [vector,tick_coeff,map_add,Finsupp.linearCombination_single,
    A.columns.gen_of_mem j.property,one_smul]
  rfl

theorem consume_spec (L : List (Row A s)) (r : Register A) (h : Balanced A r) :
    vector A s (consume A L r) = vector A s r + value A s L ∧
    Balanced A (consume A L r) ∧ (consume A L r).steps = r.steps + 3 * L.length := by
  induction L generalizing r with
  | nil =>
    rw [value_nil,add_zero,List.length_nil,mul_zero,add_zero]
    exact ⟨rfl,h,rfl⟩
  | cons j L ih =>
    obtain ⟨hv,hb,hw⟩ := ih (tick A r j) (tick_balanced A r j h)
    rw [tick_vector] at hv
    rw [value_cons,← add_assoc]
    refine ⟨hv,hb,?_⟩
    change (consume A L (tick A r j)).steps = _
    rw [hw,List.length_cons]
    change r.steps + 3 + 3 * L.length = _
    ring

theorem clear_balanced : Balanced A (clear A) := by simp [Balanced,clear]

theorem clear_vector (s : P) : vector A s (clear A) = 0 := by
  rw [vector,clear]
  exact map_zero _

theorem consume_coord (L : List (Row A s)) (r : Register A) (i : A.Labels) :
    (consume A L r).coeff i = r.coeff i + A.columns.coord s i (value A s L) := by
  induction L generalizing r with
  | nil => rw [value_nil,map_zero,add_zero]; rfl
  | cons j L ih =>
    change (consume A L (tick A r j)).coeff i = _
    rw [ih,tick_coeff,Finsupp.add_apply,Finsupp.single_apply,value_cons,map_add,
      ← show A.columns.gen s j.val = A.columns.basis s j from
        A.columns.gen_of_mem j.property]
    rw [A.columns.coord_gen,add_assoc]
    simp only [Set.mem_Ici,j.property,and_true]

end TopComb.TowerScatter
