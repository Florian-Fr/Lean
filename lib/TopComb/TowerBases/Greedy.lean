module

public import TopComb.TowerBases.Cover

/-!
# Greedy column selection modulo earlier grades

The rightmost column is processed first. At each step discard a column
in the span of the preceding ones, allowing relations inherited from
smaller grades in every span test.
-/

@[expose] public section

noncomputable section

open CategoryTheory Module TopComb.PersistenceModules TopComb.PosetTowers
open scoped Classical

universe u

namespace TopComb.TowerBases

variable {P : Type u} [PartialOrder P] {k : Type} [Field k]
variable {X Y Z : Diagram P k}

section Local

variable {V : Type u} [AddCommGroup V] [Module k V]

/-- The incidence cycle test and the reduction of syzygies use the same scan
with different lists and different inherited subspaces. -/
def greedy (M : Submodule k V) : List V → Set V
  | [] => ∅
  | x :: xs =>
    let S := greedy M xs
    if M.mkQ x ∈ Submodule.span k (M.mkQ '' S) then S else insert x S

theorem greedy_subset (M : Submodule k V) (xs : List V) : greedy M xs ⊆ {x | x ∈ xs} := by
  induction xs with
  | nil => exact Set.empty_subset _
  | cons x xs ih =>
    rw [greedy]
    split
    · exact fun _ h => List.mem_cons_of_mem _ (ih h)
    · rintro v (rfl|h)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem greedy_independent (M : Submodule k V) (xs : List V) :
    LinearIndepOn k M.mkQ (greedy M xs) := by
  induction xs with
  | nil => exact linearIndepOn_empty _ _
  | cons x xs ih =>
    rw [greedy]
    split
    · exact ih
    · exact ih.insert (by assumption)

theorem greedy_span (M : Submodule k V) (xs : List V) :
    Submodule.span k (M.mkQ '' greedy M xs) = Submodule.span k (M.mkQ '' {x | x ∈ xs}) := by
  induction xs with
  | nil => simp [greedy]
  | cons x xs ih =>
    have he : {y | y ∈ x :: xs} = insert x {y | y ∈ xs} := by ext; simp
    rw [he,Set.image_insert_eq,greedy]
    split
    · rename_i h
      rw [ih] at h
      rw [Submodule.span_insert_eq_span h,ih]
    · rw [Set.image_insert_eq,Submodule.span_insert,Submodule.span_insert,ih]

theorem greedy_test (M : Submodule k V) (S : Set V) (x : V) :
    M.mkQ x ∈ Submodule.span k (M.mkQ '' S) ↔ x ∈ M ⊔ Submodule.span k S := by
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy := (Submodule.Quotient.eq M).mp he.symm
    exact Submodule.mem_sup.mpr ⟨_,hxy,_,hy,sub_add_cancel _ _⟩
  · intro h
    obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨y,hy,by rw [map_add, show M.mkQ z = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hz,zero_add]⟩

end Local

variable (L : ∀ s, List (X.obj s))
    (h : ∀ s, rad X s ⊔ Submodule.span k {x | x ∈ L s} = ⊤)

/-- Selection at all grades. The indices are the columns accepted by the scan. -/
def scan (h : ∀ s, rad X s ⊔ Submodule.span k {x | x ∈ L s} = ⊤) : Choice X := by
  let v (s : P) := (rad X s).mkQ ∘ (Subtype.val : greedy (rad X s) (L s) → X.obj s)
  have ht (s : P) : ⊤ ≤ Submodule.span k (Set.range (v s)) := by
    have hr : Set.range (v s) = (rad X s).mkQ '' greedy (rad X s) (L s) := by
      simp [v,Set.range_comp]
    rw [hr,greedy_span,← Submodule.map_span,(Submodule.map_mkQ_eq_top _ _).mpr (h s)]
  have hf (s : P) : Finite (greedy (rad X s) (L s)) :=
    Set.finite_coe_iff.mpr ((List.finite_toSet _).subset (greedy_subset _ _))
  have hi (s : P) : LinearIndependent k (v s) := greedy_independent _ _
  exact ⟨fun s => greedy (rad X s) (L s),hf,fun _ => Subtype.val,
    fun s => Basis.mk (hi s) (ht s),fun s i => (Basis.mk_apply (hi s) (ht s) i).symm⟩

theorem scan_mem (s : P) (i : (scan L h).index s) : (scan L h).value s i ∈ L s :=
  greedy_subset _ _ (show i.val ∈ greedy (rad X s) (L s) from i.property)

end TopComb.TowerBases
