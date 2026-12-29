module

public import PaperLib.Topology.Homotopy.SectionalCategory
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# Higher topological complexity and strict motion planners

Sampling at equally spaced times and the diagonal have the same local
section criterion. For the strict planner, add sampling times one at a
time. A cutoff in time leaves previous values unchanged while the new
value is moved along the prescribed homotopy.
-/

noncomputable section

universe u v

namespace TopComb.HSpaceComplexity

open Set Topology ContinuousMap TauCeti
open scoped unitInterval ENat

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {n : ℕ}

/-- Subdivision times after the initial point. -/
def time (i : Fin n) : I := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact ⟨((i.val + 1 : ℕ) : ℝ) / n, (div_pos (by positivity) pos).le,
    (div_le_one pos).mpr (by exact_mod_cast i.isLt)⟩

lemma time_ne (i : Fin n) : time i ≠ 0 := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact fun h => (div_pos (by positivity : (0 : ℝ) < ↑(i.val + 1 : ℕ)) pos).ne'
    (congrArg Subtype.val h)

lemma inj_time : Function.Injective (@time n) := by
  intro i j e
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have eq : (↑(i.val + 1 : ℕ) : ℝ) = ↑(j.val + 1 : ℕ) :=
    (div_left_inj₀ pos.ne').mp (congrArg Subtype.val e)
  exact Fin.ext (Nat.add_right_cancel (by exact_mod_cast eq : i.val + 1 = j.val + 1))

/-- The evaluation map at the initial point and all later subdivision times. -/
def sample (X : Type*) [TopologicalSpace X] (n : ℕ) :
    C(C(I, X), X × (Fin n → X)) :=
  ⟨fun γ => (γ 0, fun i => γ (time i)), by fun_prop⟩

/-- Normalized higher topological complexity at order `n + 1`, indexed by the
number of intervals. The value is infinite if no finite cover exists. -/
def complexity (X : Type*) [TopologicalSpace X] (n : ℕ) : ℕ∞ :=
  sectionalCategory (sample X n)

/-- The diagonal, with the first coordinate distinguished. -/
def diag (X : Type*) [TopologicalSpace X] (n : ℕ) :
    C(X, X × (Fin n → X)) := ⟨fun x => (x, fun _ => x), by fun_prop⟩

/-- Interpolate a fixed starting map and a finite family of homotopic maps. -/
lemma interpolate (f : C(Z, X)) (g : Fin n → C(Z, X)) (h : ∀ i, f.Homotopic (g i))
    (S : Finset (Fin n)) :
    ∃ P : C(Z × I, X), (∀ z, P (z, 0) = f z) ∧ ∀ i ∈ S, ∀ z, P (z, time i) = g i z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f.comp ContinuousMap.fst, fun _ => rfl, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨P, start, old⟩ := ih
    have closed : IsClosed (insert 0 (time '' (↑S : Set (Fin n)))) :=
      (((S.finite_toSet).image time).insert _).isClosed
    have dis : Disjoint (insert 0 (time '' (↑S : Set (Fin n)))) {time i} := by
      refine disjoint_singleton_right.mpr ?_
      rintro (e | ⟨j, m, eq⟩)
      · exact time_ne i e
      · exact hi (inj_time eq ▸ m)
    obtain ⟨a, za, oa, ha⟩ := exists_continuous_zero_one_of_isClosed closed isClosed_singleton dis
    let t : C(I, I) := ⟨fun u => ⟨a u, ha u⟩, by fun_prop⟩
    let F : P.Homotopy (f.comp ContinuousMap.fst) := {
      toFun q := P (q.2.1, unitInterval.symm q.1 * q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left z := by simp
      map_one_left z := by simp [start] }
    let H := F.trans ((h i).some.compContinuousMap ContinuousMap.fst)
    refine ⟨⟨fun z => H (t z.2, z), H.continuous.comp
      ((t.continuous.comp continuous_snd).prodMk continuous_id)⟩, ?_, ?_⟩
    · intro z
      have eq : t 0 = 0 := Subtype.ext (za (Or.inl rfl))
      simp only [coe_mk, eq, Homotopy.apply_zero, start]
    · intro j m z
      rcases Finset.mem_insert.mp m with rfl | k
      · have eq : t (time j) = 1 := Subtype.ext (oa rfl)
        simp only [coe_mk, eq, Homotopy.apply_one]
        rfl
      · have eq : t (time j) = 0 := Subtype.ext (za (Or.inr ⟨j, k, rfl⟩))
        simp only [coe_mk, eq, Homotopy.apply_zero, old j k]

/-- A homotopy section of the diagonal gives a strict motion planner. -/
lemma strict_of_diag {U : Set (X × (Fin n → X))} (h : (diag X n).HasHomotopySectionOn U) :
    ∃ s : C(U, C(I, X)), (sample X n).comp s = subtypeVal U := by
  obtain ⟨d, H⟩ := h
  let f := ContinuousMap.fst.comp (subtypeVal U)
  let g (i : Fin n) : C(U, X) := ⟨fun z => z.1.2 i, by fun_prop⟩
  have left : d.Homotopic f := (Homotopic.refl ContinuousMap.fst).comp H
  have both (i : Fin n) : f.Homotopic (g i) := by
    let ev : C(X × (Fin n → X), X) := ⟨fun z => z.2 i, by fun_prop⟩
    exact left.symm.trans ((Homotopic.refl ev).comp H)
  obtain ⟨P, z, t⟩ := interpolate f g both Finset.univ
  exact ⟨P.curry, ContinuousMap.ext fun a =>
    Prod.ext (z a) (funext fun i => t i (Finset.mem_univ _) a)⟩

/-- A homotopy section of the evaluation map gives one of the diagonal. -/
lemma diag_of_sample {U : Set (X × (Fin n → X))}
    (h : (sample X n).HasHomotopySectionOn U) : (diag X n).HasHomotopySectionOn U := by
  obtain ⟨s, hs⟩ := h
  let f : C(U, X) := ⟨fun z => s z 0, by fun_prop⟩
  have g : ((diag X n).comp f).Homotopic ((sample X n).comp s) := by
    exact ⟨{
      toFun q := (s q.2 0, fun i => s q.2 (q.1 * time i))
      continuous_toFun := by fun_prop
      map_zero_left z := Prod.ext rfl (funext fun i => by simp [diag, f])
      map_one_left z := Prod.ext rfl (funext fun i => by simp [sample]) }⟩
  exact ⟨f, g.trans hs⟩

/-- The local homotopy sections and strict planners exist on exactly the same sets. -/
theorem planner_iff {U : Set (X × (Fin n → X))} :
    (sample X n).HasHomotopySectionOn U ↔
      ∃ s : C(U, C(I, X)), (sample X n).comp s = subtypeVal U :=
  ⟨fun h => strict_of_diag (diag_of_sample h),
   fun ⟨s, h⟩ => HasHomotopySectionOn.of_comp_eq s h⟩

/-- The diagonal description of higher topological complexity. -/
theorem complexity_eq (X : Type*) [TopologicalSpace X] (n : ℕ) :
    complexity X n = sectionalCategory (diag X n) := by
  apply congrArg (fun a : ℕ∞ => a - 1)
  apply le_antisymm
  · refine le_iInf₂ fun _ ⟨c⟩ => SectionalCover.sectionalCategoryCount_le
      ⟨c.opens, c.subset_iUnion, fun i => planner_iff.mpr (strict_of_diag
        (c.hasHomotopySection i))⟩
  · refine le_iInf₂ fun _ ⟨c⟩ => SectionalCover.sectionalCategoryCount_le
      ⟨c.opens, c.subset_iUnion, fun i => diag_of_sample (c.hasHomotopySection i)⟩

end TopComb.HSpaceComplexity
