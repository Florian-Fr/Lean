module

public import TopComb.TowerBases.Collapse
public import TopComb.TowerBases.Connectivity

/-!
# The presentation produced by Collapse and Generator

At each grade the algorithm tests the rows received from the immediate
predecessors, with collapsed rows tested before duplicates. The table of
accepted relation columns gives a minimal presentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

variable {D : Coordinate X} {A : Generators X} (C : Representative D A)
variable [Finite P]

theorem candidates_finite (hf : IsPointwiseFinite X) (s : P) :
    (C.candidates s).Finite := by
  let _ := Fintype.ofFinite P
  let _ : ∀ t, Fintype (D.index t) := fun t => by
    have := hf t
    have := (D.basis t).linearIndependent.finite
    exact Fintype.ofFinite _
  let g (i : Σ t : {t // t ⋖ s}, D.index t.val) := C.incoming i.1.property i.2
  refine (Set.finite_range g).subset ?_
  rintro x ⟨_,t,h,i,rfl⟩
  exact ⟨⟨⟨t,h⟩,i⟩,rfl⟩

/-- Test singletons first. The greedy scan traverses lists from the right. -/
def schedule (hf : IsPointwiseFinite X) (s : P) : List ((ker A.α).obj s) :=
  let S := (candidates_finite C hf s).toFinset
  let death (x : (ker A.α).obj s) := ∃ i, x.val = A.graded.columns.basis s i
  (S.filter (fun x => ¬ death x)).toList ++ (S.filter death).toList

theorem schedule_eq (hf : IsPointwiseFinite X) (s : P) :
    {x | x ∈ schedule C hf s} = C.candidates s := by
  ext x
  simp only [Set.mem_ofPred_eq,schedule,List.mem_append,Finset.mem_toList,Finset.mem_filter,
    Set.Finite.mem_toFinset]
  tauto

/-- The columns born at the specified grade, in the kernel of the augmentation. -/
def born (R : Resolution X) (s : P) : Set ((ker R.α).obj s) :=
  {x | ∃ i, R.rel.birth i = s ∧ (R.p.app s).hom (R.rel.columns.gen s i) = x.val}

/-- An active representative at every simplex and an order of the incident
columns yielding the given presentation by the greedy scan. -/
def Scanned (D : Coordinate X) (R : Resolution X) : Prop :=
  ∃ C : Representative D R.toGenerators, C.Coherent ∧
    ∃ L : ∀ s, List ((ker R.α).obj s), (∀ s, {x | x ∈ L s} = C.candidates s) ∧
      ∀ s, born R s = greedy (rad (ker R.α) s) (L s)

/-- Correctness of the presentation for every choice of the candidate order. -/
theorem scan_order (hc : C.Coherent) (ha : Cover A.α) (hs : Simplicial D A)
    (L : ∀ s, List ((ker A.α).obj s)) (hl : ∀ s, {x | x ∈ L s} = C.candidates s) :
    ∃ R : Resolution X, Graphic D R ∧ Scanned D R := by
  have hg (s) : rad (ker A.α) s ⊔ Submodule.span k {x | x ∈ L s} = ⊤ := by
    rw [hl]
    exact C.candidates_span ha hs s
  let B := scan L hg
  obtain ⟨Q,hm,-⟩ := reduce_cycles (A := A) (B := B.generators) ha B.cover
    (fun _ => Set.univ) (by intro; rw [Submodule.span_univ, sup_top_eq])
  let R : Resolution X :=
    ⟨A,B.source,Q.G,B.grade,Q.graded,B.aug ≫ incl A.α,Q.α ≫ incl _,
      Generators.exact_ker _ B.generators,Generators.exact_ker _ Q⟩
  refine ⟨R,⟨hm,hs,?_⟩,C,hc,L,hl,?_⟩
  · rintro ⟨s,i⟩
    change Edge (A.graded.columns.basis s) ((B.aug.app s).hom (B.unit s i)).val
    rw [B.aug_unit]
    apply C.candidate_edge
    rw [← hl]
    exact scan_mem L hg s i
  · intro s
    ext x
    constructor
    · rintro ⟨⟨t,i⟩,he,hx⟩
      change t = s at he
      subst t
      rw [R.rel.columns.gen_of_mem (show R.rel.birth ⟨s,i⟩ ≤ s from le_rfl)] at hx
      change ((B.aug.app s).hom (B.unit s i)).val = x.val at hx
      rw [B.aug_unit] at hx
      exact (show B.value s i = x from Subtype.ext hx) ▸ i.property
    · intro hx
      let i : B.index s := ⟨x,hx⟩
      refine ⟨⟨s,i⟩,rfl,?_⟩
      rw [R.rel.columns.gen_of_mem (show R.rel.birth ⟨s,i⟩ ≤ s from le_rfl)]
      exact congrArg Subtype.val (B.aug_unit s i)

theorem scanned (hf : IsPointwiseFinite X) (D : Coordinate X) :
    ∃ R : Resolution X, Graphic D R ∧ Scanned D R := by
  obtain ⟨A,ha,hs⟩ := simplex_cover hf D
  obtain ⟨R⟩ := representative D A hs
  exact scan_order _ (active_coherent R) ha hs (schedule _ hf) (schedule_eq _ hf)

/-- Theorems 24 and 45 for the Hasse diagram scan on a simplicial tower. -/
theorem scanned_chain (k : Type) [Field k] [CharP k 2]
    {V : P → Type u} [∀ s, LinearOrder (V s)] [∀ s, Finite (V s)] (T : Tower V) (n : ℕ) :
    ∃ R : Resolution (T.chains k n), Graphic (simplices k T n) R ∧
      Scanned (simplices k T n) R :=
  scanned (T.chains_finite k n) _

end TopComb.TowerBases
