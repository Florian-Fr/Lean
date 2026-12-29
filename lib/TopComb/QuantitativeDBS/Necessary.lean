module

public import TopComb.QuantitativeDBS.Facets

/-! # Tightening the rows of a strict system -/

@[expose] public section
noncomputable section
namespace TopComb.QuantitativeDBS
open Finset
open scoped Classical

open AlgebraicHelly
variable {n k h : ℕ} {I : Type}

/-- On a finite set, a strict inequality can be replaced by a stronger weak
inequality with exactly the same trace. -/
theorem tighten (s : Finset (Fin n → ℝ)) (g : Row n) :
    ∃ a : Row n, (∀ x ∈ half a, g x < 0) ∧ ∀ x ∈ s, g x < 0 → x ∈ half a := by
  let U := insert (-1 : ℝ) ((s.filter fun x => g x < 0).image g)
  obtain ⟨b,hb,hmax⟩ := exists_max_image U id ⟨_,mem_insert_self ..⟩
  have h : b < 0 := by
    rcases mem_insert.mp hb with rfl|h
    · norm_num
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2
  refine ⟨g - fixed b,fun x hx => ?_,fun x hx h' => ?_⟩
  · exact lt_of_le_of_lt (sub_nonpos.mp (show g x - b ≤ 0 from hx)) h
  · change g x - b ≤ 0
    exact sub_nonpos.mpr (hmax _ (mem_insert_of_mem
      (mem_image_of_mem g (mem_filter.mpr ⟨hx,h'⟩))))

theorem necessary [Fintype I] (g : I → Row n) (T : Finset (Fin n → ℝ))
    (ht : #T = k) (he : points {x | ∀ i, g i x < 0} = T)
    (p : I → Fin n → ℝ) (hp : ∀ i, p i ∈ lattice n ∧ p i ∉ T)
    (hw : ∀ i j, j ≠ i → g j (p i) < 0) : Fintype.card I ≤ number n k := by
  let Z := T ∪ univ.image p
  choose a ha using fun i => tighten Z (g i)
  have heq : points (cut (half ∘ a) univ) = T := by
    ext x
    constructor
    · intro hx
      rw [← he]
      exact ⟨hx.1,fun i => (ha i).1 _ (hx.2 i (mem_univ _))⟩
    · intro hx
      have h' := mem_union_left (univ.image p) (show x ∈ T from hx)
      rw [← he] at hx
      exact ⟨hx.1,fun i _ => (ha i).2 _ h' (hx.2 i)⟩
  obtain ⟨s,_,hs,hst⟩ := rows_number n k a _ T ht heq
  have hu : univ ⊆ s := by
    intro i _
    by_contra hn
    have h : p i ∈ points (cut (half ∘ a) s) := by
      refine ⟨(hp i).1,fun j hj => (ha j).2 _ ?_ (hw i j (by rintro rfl; contradiction))⟩
      exact mem_union_right _ (mem_image_of_mem p (mem_univ _))
    rw [hst] at h
    exact (hp i).2 h
  rw [← card_univ]
  exact (card_le_card hu).trans hs

/-- Theorem 2 of arXiv:1405.2480, sharp constant for one integer point. -/
theorem one_point (n : ℕ) : number n 1 = 2 * (2^n - 1) := by
  refine le_antisymm ?_ ?_
  · refine (number_le n 1).trans ?_
    unfold limit
    norm_num
    have : 0 < 2^n := by positivity
    omega
  rw [← labels]
  have h : points {x | ∀ a : Label n, test a x < 0} = (({0} : Finset (Fin n → ℝ)) : Set _) := by
    ext x
    constructor
    · intro hx
      have hm : x ∈ points (body n) := ⟨hx.1,fun i => (hx.2 i).le⟩
      rcases body_points hm with rfl|⟨a,rfl⟩
      · simp
      exact ((hx.2 a).ne (test_tight a)).elim
    · simp only [coe_singleton,Set.mem_singleton_iff]
      rintro rfl
      exact ⟨zero_grid n,test_zero⟩
  exact necessary test {0} (card_singleton _) h witness
    (fun i => ⟨witness_mem i,by simpa using witness_nonzero i⟩) test_strict

end TopComb.QuantitativeDBS
