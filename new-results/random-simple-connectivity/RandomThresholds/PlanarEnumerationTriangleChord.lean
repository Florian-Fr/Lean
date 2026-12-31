import RandomThresholds.PlanarEnumerationInteriorCount
namespace RandomThresholds.PlanarEnumeration
open Finset PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex
open TopComb.TriangulatedSurfaces
variable {V : Type} [LinearOrder V] [Finite V] {A B D : PC V} {e : Finset V}

omit [Finite V] in theorem chord_side_boundary (hu : A⊔B=D) (hI : A⊓B=simplex e)
    (hc : e.card=2) (he : A.IsBoundaryRidge 2 e) (r : Finset V) :
    A.IsBoundaryRidge 2 r ↔ r=e ∨ (D.IsBoundaryRidge 2 r ∧ r∈A) := by
  by_cases h : r=e
  · subst r
    exact ⟨fun _ => Or.inl rfl,fun _ => he⟩
  · simp only [h,false_or]
    have helper : r∈A → r.card=2 → (A.IsBoundaryRidge 2 r ↔ D.IsBoundaryRidge 2 r) := by
      intro hr hrc
      have hn : r∉B := by
        intro hb
        have hh : r∈A⊓B := mem_inf.mpr ⟨hr,hb⟩
        rw [hI,mem_simplex] at hh
        exact h (eq_of_subset_of_card_le hh.2 (by omega))
      rw [← hu,boundary_union_of_notMem hrc hn]
    constructor
    · intro hr
      have hh := isRidge_iff.mp hr.1
      exact ⟨(helper hh.1 hh.2).mp hr,hh.1⟩
    · rintro ⟨hd,ha⟩
      exact (helper ha (isRidge_iff.mp hd.1).2).mpr hd

/-- Cutting the 0−2 chord produces a triangular polygon on the short
boundary arc and the complementary polygon on the long boundary arc. -/
theorem triangle_chord_arc_sets {m : ℕ} (K : OrderedDisk V (m+1))
    {P Q : PC V} (_hP : P.IsCombinatorialBall 2) (hQ : Q.IsCombinatorialBall 2)
    (hu : P⊔Q=K.disk)
    (hI : P⊓Q=simplex {K.order 0,K.order 2})
    (hPc : P.IsBoundaryRidge 2 {K.order 0,K.order 2})
    (hQc : Q.IsBoundaryRidge 2 {K.order 0,K.order 2})
    (hfirst : ({K.order 0,K.order 1}:Finset V)∈P) :
    boundaryEdges P = {{K.order 0,K.order 1},{K.order 1,K.order 2},{K.order 0,K.order 2}} ∧
    boundaryEdges Q = insert {K.order 0,K.order 2} (diskEdge K.order '' Set.Ico 2 (m+1+3)) := by
  let c := K.order
  let x := c 0
  let z := c 1
  let y := c 2
  let e : Finset V := {x,y}
  have h2val : (2:Fin (m+1+3)).val=2 := by change 2%(m+1+3)=2; exact Nat.mod_eq_of_lt (by omega)
  have hxy : x≠y := by
    intro h
    have hh := congrArg Fin.val (K.injective h)
    change (0:Fin (m+1+3)).val=(2:Fin (m+1+3)).val at hh
    rw [h2val] at hh; simp at hh
  have hec : e.card=2 := card_pair hxy
  have hroot0 : diskEdge c 0={x,z} := by simp [diskEdge,cycleIndex_zero,cycleIndex_one,x,z]
  have hroot1 : diskEdge c 1={z,y} := by
    have he : cycleIndex (m+1) (1+1)=2 := Fin.ext (cycleIndex_val_lt (by omega))
    rw [diskEdge,cycleIndex_one,he]
  have hbd : ∀ i, i < m+1+3 → K.disk.IsBoundaryRidge 2 (diskEdge c i) := by
    intro i hi
    unfold diskEdge
    rw [cycleIndex_succ _ _ hi]
    exact orderedDisk_boundary_edge K _
  have hcover : ∀ i, i < m+1+3 → diskEdge c i∈P ∨ diskEdge c i∈Q := by
    intro i hi
    have hh := (isRidge_iff.mp (hbd i hi).1).1
    rwa [← hu,mem_sup] at hh
  have hne : ∀ i, i < m+1+3 → diskEdge c i≠e := by
    intro i hi he
    have h : e∈cycleEdgeRange c := by
      rw [cycleEdgeRange_nat]
      exact ⟨i,hi,he⟩
    have hn : e∉cycleEdgeRange c := by
      apply pair_not_cycle_edge K.injective
      all_goals intro hh; have hh' := congrArg Fin.val hh
      · rw [h2val] at hh'; simp at hh'
      · rw [h2val] at hh'; simp at hh'
      · have hlast : (2:Fin (m+1+3))≠Fin.last (m+1+2) := by
          intro h
          have h' := congrArg Fin.val h
          rw [h2val,Fin.val_last] at h'
          omega
        rw [Fin.val_add_one,ite_eq_right hlast,h2val] at hh'
        simp at hh'
    exact hn h
  have hdis : ∀ i, i < m+1+3 → ¬ (diskEdge c i∈P ∧ diskEdge c i∈Q) := by
    intro i hi hh
    have hm : diskEdge c i∈P⊓Q := mem_inf.mpr hh
    rw [hI,mem_simplex] at hm
    exact hne i hi (eq_of_subset_of_card_le hm.2 (by rw [diskEdge_card K.injective hi,card_pair hxy]))
  have hsame : ∀ i, i+1 < m+1+3 → i+1≠2 →
      ¬ (diskEdge c i∈P ∧ diskEdge c (i+1)∈Q) ∧
      ¬ (diskEdge c i∈Q ∧ diskEdge c (i+1)∈P) := by
    intro i hi hn
    have hne0 : c (cycleIndex (m+1) (i+1))≠x := by
      intro he
      have hh := congrArg Fin.val (K.injective he)
      rw [cycleIndex_val_lt hi] at hh; simp at hh
    have hne2 : c (cycleIndex (m+1) (i+1))≠y := by
      intro he
      have hh := congrArg Fin.val (K.injective he)
      rw [cycleIndex_val_lt hi,h2val] at hh; exact hn hh
    have h1 : ({c (cycleIndex (m+1) (i+1))}:Finset V)⊆diskEdge c i := by simp [diskEdge]
    have h2 : ({c (cycleIndex (m+1) (i+1))}:Finset V)⊆diskEdge c (i+1) := by simp [diskEdge]
    constructor
    · rintro ⟨hp,hq⟩
      have hm : ({c (cycleIndex (m+1) (i+1))}:Finset V)∈P⊓Q :=
        mem_inf.mpr ⟨(P.isRelLowerSet_faces hp).2 h1 (by simp),(Q.isRelLowerSet_faces hq).2 h2 (by simp)⟩
      rw [hI,mem_simplex] at hm
      have hh := singleton_subset_iff.mp hm.2
      simp only [mem_insert,mem_singleton] at hh
      exact hh.elim hne0 hne2
    · rintro ⟨hq,hp⟩
      have hm : ({c (cycleIndex (m+1) (i+1))}:Finset V)∈P⊓Q :=
        mem_inf.mpr ⟨(P.isRelLowerSet_faces hp).2 h2 (by simp),(Q.isRelLowerSet_faces hq).2 h1 (by simp)⟩
      rw [hI,mem_simplex] at hm
      have hh := singleton_subset_iff.mp hm.2
      simp only [mem_insert,mem_singleton] at hh
      exact hh.elim hne0 hne2
  have h0P : diskEdge c 0∈P := hroot0.symm ▸ hfirst
  have h1P : diskEdge c 1∈P := by
    rcases hcover 1 (by omega) with h | h
    · exact h
    · exact False.elim ((hsame 0 (by omega) (by omega)).1 ⟨h0P,h⟩)
  have htailQ : diskEdge c 2∈Q := by
    rcases hcover 2 (by omega) with h | h
    · exfalso
      have ht : ∀ i, i < m+1+3 → diskEdge c i∈P := by
        intro i
        induction i with
        | zero => exact fun _ => h0P
        | succ i ih =>
          intro hi
          by_cases hone : i=0
          · subst i; exact h1P
          · by_cases htwo : i=1
            · subst i; exact h
            · have hp := ih (by omega)
              rcases hcover (i+1) hi with hp' | hq'
              · exact hp'
              · exact False.elim ((hsame i hi (by omega)).1 ⟨hp,hq'⟩)
      have hQset : boundaryEdges Q={e} := by
        ext r
        change Q.IsBoundaryRidge 2 r ↔ _
        rw [chord_side_boundary ((sup_comm _ _).trans hu) ((inf_comm _ _).trans hI) hec hQc,Set.mem_singleton_iff]
        constructor
        · rintro (rfl | ⟨hr,hrQ⟩)
          · rfl
          · have hm : r∈boundaryEdges K.disk := hr
            rw [boundaryEdges_nat_range] at hm
            obtain ⟨i,hi,rfl⟩ := hm
            exact False.elim (hdis i hi ⟨ht i hi,hrQ⟩)
        · exact Or.inl
      obtain ⟨b,S,hS⟩ := exists_orderedDisk Q hQ
      have hcard := boundaryEdges_card S
      rw [hS,hQset,Set.ncard_singleton] at hcard
      omega
    · exact h
  have htQ : ∀ i, 2 ≤ i → i < m+1+3 → diskEdge c i∈Q := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hlo hi
      by_cases he : i=1
      · subst i; exact htailQ
      · have hq := ih (by omega) (by omega)
        rcases hcover (i+1) hi with hp' | hq'
        · exact False.elim ((hsame i hi (by omega)).2 ⟨hq,hp'⟩)
        · exact hq'
  constructor
  · ext r
    change P.IsBoundaryRidge 2 r ↔ _
    rw [chord_side_boundary hu hI hec hPc,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hr,hp⟩)
      · exact Or.inr (Or.inr rfl)
      · have hm : r∈boundaryEdges K.disk := hr
        rw [boundaryEdges_nat_range] at hm
        obtain ⟨i,hi,rfl⟩ := hm
        by_cases he : i=0
        · subst i; exact Or.inl hroot0
        · by_cases he : i=1
          · subst i; exact Or.inr (Or.inl hroot1)
          · exact False.elim (hdis i hi ⟨hp,htQ i (by omega) hi⟩)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨hroot0 ▸ hbd 0 (by omega),hfirst⟩
      · exact Or.inr ⟨hroot1 ▸ hbd 1 (by omega),hroot1 ▸ h1P⟩
      · exact Or.inl rfl
  · ext r
    change Q.IsBoundaryRidge 2 r ↔ _
    rw [chord_side_boundary ((sup_comm _ _).trans hu) ((inf_comm _ _).trans hI) hec hQc,Set.mem_insert_iff]
    constructor
    · rintro (rfl | ⟨hr,hq⟩)
      · exact Or.inl rfl
      · right
        have hm : r∈boundaryEdges K.disk := hr
        rw [boundaryEdges_nat_range] at hm
        obtain ⟨i,hi,rfl⟩ := hm
        refine ⟨i,⟨?_,hi⟩,rfl⟩
        by_contra! hn
        have hh : i=0 ∨ i=1 := by omega
        rcases hh with rfl | rfl
        · exact hdis 0 hi ⟨h0P,hq⟩
        · exact hdis 1 hi ⟨h1P,hq⟩
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hbd i hi.2,htQ i hi.1 hi.2⟩

#print axioms triangle_chord_arc_sets
end RandomThresholds.PlanarEnumeration
