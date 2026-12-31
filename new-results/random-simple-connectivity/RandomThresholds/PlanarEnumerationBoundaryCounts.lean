import RandomThresholds.PlanarEnumerationBoundaryArcs
import Mathlib.Order.Interval.Set.Nat
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V] {A B D : PC V} {x y z : V}

def boundaryEdges (K : PC V) : Set (Finset V) := {r | K.IsBoundaryRidge 2 r}

omit [Finite V] in theorem boundaryEdges_orderedDisk {m : ℕ} (K : OrderedDisk V m) :
    boundaryEdges K.disk = Set.range (fun i : Fin (m+3) => ({K.order i,K.order (i+1)} : Finset V)) := by
  ext r
  constructor
  · intro hr
    have hc := (isRidge_iff.mp hr.1).2
    have hm : r ∈ K.disk.pseudomanifoldBoundary 2 :=
      mem_pseudomanifoldBoundary_iff.mpr ⟨card_pos.mp (by omega),_,hr,Subset.rfl⟩
    obtain ⟨_,i,hsub⟩ := (K.boundary r).mp hm
    refine ⟨i,?_⟩
    exact (eq_of_subset_of_card_le hsub (by rw [hc,card_pair (fun h => fin_ne_add_one i (K.injective h))])).symm
  · rintro ⟨i,rfl⟩
    exact orderedDisk_boundary_edge K i

omit [Finite V] in theorem boundaryEdges_card {m : ℕ} (K : OrderedDisk V m) :
    (boundaryEdges K.disk).ncard = m+3 := by
  rw [boundaryEdges_orderedDisk]
  simpa using Set.ncard_range_of_injective (cycle_edge_injective K.injective)

omit [Finite V] in theorem boundaryEdges_nat_range {m : ℕ} (K : OrderedDisk V m) :
    boundaryEdges K.disk = diskEdge K.order '' {i : ℕ | i<m+3} := by
  rw [boundaryEdges_orderedDisk]
  ext r
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i.val,i.isLt,?_⟩
    unfold diskEdge
    rw [cycleIndex_succ m i.val i.isLt]
    have he : cycleIndex m i.val = i := Fin.ext (cycleIndex_val_lt i.isLt)
    rw [he]
  · rintro ⟨i,hi,rfl⟩
    change i<m+3 at hi
    refine ⟨cycleIndex m i,?_⟩
    unfold diskEdge
    rw [cycleIndex_succ m i hi]

omit [Finite V] in theorem diskEdge_injOn {m : ℕ} {c : Fin (m+3) → V}
    (hc : Function.Injective c) : Set.InjOn (diskEdge c) {i : ℕ | i<m+3} := by
  intro i hi j hj he
  change i<m+3 at hi
  change j<m+3 at hj
  unfold diskEdge at he
  rw [cycleIndex_succ m i hi,cycleIndex_succ m j hj] at he
  have hh := congrArg Fin.val (cycle_edge_injective hc he)
  rwa [cycleIndex_val_lt hi,cycleIndex_val_lt hj] at hh

omit [Finite V] in
/-- The boundary of either piece is its cut chord together with precisely
the old boundary edges belonging to that piece. -/
theorem split_side_boundary
    (hun : A ⊔ B ⊔ simplex {x,y,z} = D)
    (hAB : A ⊓ B = simplex {z})
    (hAF : A ⊓ simplex {x,y,z} = simplex {x,z})
    (hAc : A.IsBoundaryRidge 2 {x,z}) (r : Finset V) :
    A.IsBoundaryRidge 2 r ↔ r={x,z} ∨ (D.IsBoundaryRidge 2 r ∧ r∈A) := by
  have helper : r∈A → r.card=2 → r≠{x,z} →
      (A.IsBoundaryRidge 2 r ↔ D.IsBoundaryRidge 2 r) := by
    intro hr hc hn
    have hrB : r∉B := by
      intro hm
      have hh : r∈A⊓B := mem_inf.mpr ⟨hr,hm⟩
      rw [hAB,mem_simplex] at hh
      have h := card_le_card hh.2
      rw [hc,card_singleton] at h
      omega
    have hrF : r∉simplex ({x,y,z} : Finset V) := by
      intro hm
      have hh : r∈A⊓simplex {x,y,z} := mem_inf.mpr ⟨hr,hm⟩
      rw [hAF,mem_simplex] at hh
      exact hn (eq_of_subset_of_card_le hh.2 (by have := card_insert_le x ({z} : Finset V); simp at this; omega))
    rw [← hun,boundary_union_of_notMem hc hrF,boundary_union_of_notMem hc hrB]
  by_cases h : r={x,z}
  · subst r; exact ⟨fun _ => Or.inl rfl,fun _ => hAc⟩
  · simp only [h,false_or]
    constructor
    · intro hr
      obtain ⟨hm,hc⟩ := isRidge_iff.mp hr.1
      exact ⟨(helper hm hc h).mp hr,hm⟩
    · rintro ⟨hr,hm⟩
      exact (helper hm (isRidge_iff.mp hr.1).2 h).mpr hr

omit [Finite V] in theorem root_split_boundary_sets {m : ℕ} (K : OrderedDisk V m) (k : ℕ)
    (hk : 1<k) (hkn : k<m+3)
    {A B : PC V}
    (hA : A.IsCombinatorialBall 2) (hB : B.IsCombinatorialBall 2)
    (hun : A ⊔ B ⊔ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} = K.disk)
    (hAB : A ⊓ B = simplex {K.order (cycleIndex m k)})
    (hAF : A ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 0,K.order (cycleIndex m k)})
    (hBF : B ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 1,K.order (cycleIndex m k)})
    (hAc : A.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hBc : B.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)})
    (hDac : ¬ K.disk.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hDbc : ¬ K.disk.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)}) :
    boundaryEdges A = insert {K.order 0, K.order (cycleIndex m k)} (diskEdge K.order '' Set.Ico k (m+3)) ∧
    boundaryEdges B = insert {K.order 1, K.order (cycleIndex m k)} (diskEdge K.order '' Set.Ico 1 k) := by
  let c := K.order
  let ca : Finset V := {c 0,c (cycleIndex m k)}
  let cb : Finset V := {c 1,c (cycleIndex m k)}
  have hArc := root_split_arcs K k hk hkn hA hB hun hAB hAF hBF hAc hBc hDac hDbc
  have hB1 : ({c 1} : Finset V) ∈ B := (B.isRelLowerSet_faces (isRidge_iff.mp hBc.1).1).2
    (by simp [c]) (by simp)
  have hA0 : ({c 0} : Finset V) ∈ A := (A.isRelLowerSet_faces (isRidge_iff.mp hAc.1).1).2
    (by simp [c]) (by simp)
  have h0n : ({c 0} : Finset V) ∉ B := by
    intro hm
    have hh : ({c 0} : Finset V) ∈ A⊓B := mem_inf.mpr ⟨hA0,hm⟩
    rw [hAB,mem_simplex] at hh
    have he := K.injective (mem_singleton.mp (singleton_subset_iff.mp hh.2))
    have he' := congrArg Fin.val he
    rw [cycleIndex_val_lt hkn] at he'
    simp at he'
    omega
  have h1n : ({c 1} : Finset V) ∉ A := by
    intro hm
    have hh : ({c 1} : Finset V) ∈ A⊓B := mem_inf.mpr ⟨hm,hB1⟩
    rw [hAB,mem_simplex] at hh
    have he := K.injective (mem_singleton.mp (singleton_subset_iff.mp hh.2))
    have he' := congrArg Fin.val he
    rw [cycleIndex_val_lt hkn] at he'
    simp at he'
    omega
  have hdis : ∀ i, i<m+3 → ¬ (diskEdge c i∈A ∧ diskEdge c i∈B) := by
    intro i hi hh
    have hm : diskEdge c i∈A⊓B := mem_inf.mpr hh
    rw [hAB,mem_simplex] at hm
    have hc := card_le_card hm.2
    rw [diskEdge_card K.injective hi,card_singleton] at hc
    omega
  have heA : boundaryEdges A = insert ca (diskEdge c '' Set.Ico k (m+3)) := by
    ext r
    change A.IsBoundaryRidge 2 r ↔ _
    rw [split_side_boundary hun hAB hAF hAc,Set.mem_insert_iff]
    constructor
    · rintro (rfl | ⟨hr,hm⟩)
      · exact Or.inl rfl
      · right
        have hr' : r∈boundaryEdges K.disk := hr
        rw [boundaryEdges_nat_range] at hr'
        obtain ⟨i,hi,rfl⟩ := hr'
        change i<m+3 at hi
        refine ⟨i,⟨?_,hi⟩,rfl⟩
        by_contra! hn
        by_cases hzero : i=0
        · subst i
          exact h1n ((A.isRelLowerSet_faces hm).2 (by simp [diskEdge,cycleIndex_zero,cycleIndex_one,c]) (by simp))
        · exact hdis i hi ⟨hm,hArc.1 i (by omega) hn⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact Or.inl rfl
      · right
        exact ⟨(show diskEdge c i∈boundaryEdges K.disk from
          (boundaryEdges_nat_range K).symm ▸ ⟨i,hi.2,rfl⟩),hArc.2 i hi.1 hi.2⟩
  have heB : boundaryEdges B = insert cb (diskEdge c '' Set.Ico 1 k) := by
    ext r
    change B.IsBoundaryRidge 2 r ↔ _
    have hun' : B ⊔ A ⊔ simplex ({c 1,c 0,c (cycleIndex m k)} : Finset V) = K.disk := by
      rw [sup_comm B A]
      simpa [Finset.insert_comm,c] using hun
    have hBF' : B ⊓ simplex ({c 1,c 0,c (cycleIndex m k)} : Finset V) = simplex cb := by
      simpa [cb,c,Finset.insert_comm] using hBF
    rw [split_side_boundary hun' ((inf_comm _ _).trans hAB) hBF' hBc,Set.mem_insert_iff]
    constructor
    · rintro (rfl | ⟨hr,hm⟩)
      · exact Or.inl rfl
      · right
        have hr' : r∈boundaryEdges K.disk := hr
        rw [boundaryEdges_nat_range] at hr'
        obtain ⟨i,hi,rfl⟩ := hr'
        change i<m+3 at hi
        have hpos : 0 < i := by
          by_contra! hz
          have he : i=0 := by omega
          subst i
          exact h0n ((B.isRelLowerSet_faces hm).2 (by simp [diskEdge,cycleIndex_zero,cycleIndex_one,c]) (by simp))
        refine ⟨i,⟨by omega,?_⟩,rfl⟩
        by_contra! hn
        exact hdis i hi ⟨hArc.2 i hn hi,hm⟩
    · rintro (rfl | ⟨i,hi,rfl⟩)
      · exact Or.inl rfl
      · right
        exact ⟨(show diskEdge c i∈boundaryEdges K.disk from
          (boundaryEdges_nat_range K).symm ▸ ⟨i,lt_trans hi.2 hkn,rfl⟩),
          hArc.1 i (by have := hi.1; omega) hi.2⟩
  exact ⟨heA,heB⟩

omit [Finite V] in theorem root_split_boundary_counts {m : ℕ} (K : OrderedDisk V m) (k : ℕ)
    (hk : 1<k) (hkn : k<m+3)
    {A B : PC V}
    (hA : A.IsCombinatorialBall 2) (hB : B.IsCombinatorialBall 2)
    (hun : A ⊔ B ⊔ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} = K.disk)
    (hAB : A ⊓ B = simplex {K.order (cycleIndex m k)})
    (hAF : A ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 0,K.order (cycleIndex m k)})
    (hBF : B ⊓ simplex {K.order 0,K.order 1,K.order (cycleIndex m k)} =
      simplex {K.order 1,K.order (cycleIndex m k)})
    (hAc : A.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hBc : B.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)})
    (hDac : ¬ K.disk.IsBoundaryRidge 2 {K.order 0,K.order (cycleIndex m k)})
    (hDbc : ¬ K.disk.IsBoundaryRidge 2 {K.order 1,K.order (cycleIndex m k)}) :
    (boundaryEdges A).ncard = m+4-k ∧ (boundaryEdges B).ncard = k := by
  let c := K.order
  let ca : Finset V := {c 0,c (cycleIndex m k)}
  let cb : Finset V := {c 1,c (cycleIndex m k)}
  obtain ⟨heA,heB⟩ := root_split_boundary_sets K k hk hkn hA hB hun hAB hAF hBF hAc hBc hDac hDbc
  have haN : ca ∉ diskEdge c '' Set.Ico k (m+3) := by
    rintro ⟨i,hi,he⟩
    apply hDac
    have hm : diskEdge c i∈boundaryEdges K.disk :=
      (boundaryEdges_nat_range K).symm ▸ ⟨i,hi.2,rfl⟩
    change diskEdge c i = _ at he
    rw [he] at hm
    exact hm
  have hbN : cb ∉ diskEdge c '' Set.Ico 1 k := by
    rintro ⟨i,hi,he⟩
    apply hDbc
    have hm : diskEdge c i∈boundaryEdges K.disk :=
      (boundaryEdges_nat_range K).symm ▸ ⟨i,lt_trans hi.2 hkn,rfl⟩
    change diskEdge c i = _ at he
    rw [he] at hm
    exact hm
  have haF : Set.Finite (diskEdge c '' Set.Ico k (m+3)) := (Set.finite_Ico _ _).image _
  have hbF : Set.Finite (diskEdge c '' Set.Ico 1 k) := (Set.finite_Ico _ _).image _
  rw [heA,heB,Set.ncard_insert_of_notMem haN haF,Set.ncard_insert_of_notMem hbN hbF]
  have hinjA : Set.InjOn (diskEdge c) (Set.Ico k (m+3)) :=
    (diskEdge_injOn K.injective).mono (fun _ h => h.2)
  have hinjB : Set.InjOn (diskEdge c) (Set.Ico 1 k) :=
    (diskEdge_injOn K.injective).mono (fun _ h => lt_trans h.2 hkn)
  rw [hinjA.ncard_image,hinjB.ncard_image,Set.ncard_Ico_nat,Set.ncard_Ico_nat]
  omega

#print axioms root_split_boundary_sets
#print axioms root_split_boundary_counts
end RandomThresholds.PlanarEnumeration
