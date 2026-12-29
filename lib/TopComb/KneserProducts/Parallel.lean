module

public import TopComb.KneserProducts.Graphs

@[expose] public section

/-!
# Parallel copies of a set system

Replace each ground element by at least two copies. For each original edge,
take every choice of one copy of each element of that edge. This includes
the edge sets of copies of a simple graph in a multigraph with multiplicities
at least two. Adjacent vertices of the Kneser graph are edge-disjoint copies.
-/

noncomputable section

namespace TopComb.KneserProducts

open Finset
open scoped ENat

variable {X I : Type} [DecidableEq I] {col : X → I} {F : Set (Finset I)}

/-- Members choose one copy per class of an original edge. -/
def parallel (col : X → I) (F : Set (Finset I)) : Set (Finset X) :=
  {s | s.image col ∈ F ∧ Set.InjOn col ↑s}

/-- All copies whose classes meet the given subset. -/
def saturation [Fintype X] (col : X → I) (S : Finset X) :=
  univ.filter fun x => col x ∈ S.image col

lemma lift_parallel {S : Finset X} {e : Finset I} (m : e ∈ F) (sub : e ⊆ S.image col) :
    ∃ t ∈ parallel col F, t ⊆ S := by
  classical
  choose f hf eq using fun i : ↥e => mem_image.mp (sub i.property)
  let t := univ.image f
  have image : t.image col = e := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨x, mx, rfl⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp mx
      rw [eq]
      exact j.property
    · intro hi
      exact ⟨_, mem_image_of_mem _ (mem_univ (⟨i, hi⟩ : ↥e)), eq _⟩
  refine ⟨t, ⟨image.symm ▸ m, ?_⟩, ?_⟩
  · intro x hx y hy h
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    rw [eq, eq] at h
    exact congrArg f (Subtype.ext h)
  · intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    exact hf a

variable [Fintype X]

lemma coloring_complement {S : Finset X} (avoid : ∀ t ∈ parallel col F, ¬ t ⊆ S) :
    familyChromatic 2 (parallel col F) ≤ Fintype.card X - (saturation col S).card := by
  classical
  apply familyChromatic_le
  apply familyColorable_of_meets_finset le_rfl (univ \ saturation col S)
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  intro s hs
  by_contra! bad
  have sub : s.image col ⊆ S.image col := by
    intro i hi
    obtain ⟨x, mx, rfl⟩ := mem_image.mp hi
    simpa [saturation] using bad x mx
  obtain ⟨t, ht, st⟩ := lift_parallel hs.1 sub
  exact avoid t ht st

variable [Fintype I]

lemma saturation_bound [LinearOrder X] {A : Fin 2 → Finset X}
    (mult : ∀ i, 2 ≤ (univ.filter fun x => col x = i).card)
    (ord : ∀ a b x, a < x → x < b → col a = col b → col x = col a)
    (alt : IsAlternatingTuple A) :
    2 * ((A 0).card + (A 1).card) ≤
      (saturation col (A 0)).card + (saturation col (A 1)).card := by
  let fib (S : Finset X) (i : I) := S.filter fun x => col x = i
  have eq (S : Finset X) : S.card = ∑ i, (fib S i).card :=
    card_eq_sum_card_fiberwise (f := col) fun _ _ => mem_univ _
  rw [eq (A 0), eq (A 1), eq (saturation _ _), eq (saturation _ _), ← sum_add_distrib,
    ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  have sat (j : Fin 2) (h : 0 < (fib (A j) i).card) :
      fib (saturation col (A j)) i = fib univ i := by
    obtain ⟨x, hx⟩ := card_pos.mp h
    have mi : i ∈ (A j).image col := mem_image.mpr ⟨x, mem_filter.mp hx⟩
    ext y
    simp only [fib, saturation, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp fun e => e.symm ▸ mi
  have all : (fib (A 0) i).card + (fib (A 1) i).card ≤ (fib univ i).card := by
    have dis := disjoint_filter_filter (p := fun x => col x = i)
      (q := fun x => col x = i) (alt.1 0 1 (by decide))
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset_filter _ (subset_univ _))
      (filter_subset_filter _ (subset_univ _)))
  have bound (j : Fin 2) : (fib (A j) i).card ≤ ∑ k ∈ univ.erase j, (fib (A k) i).card + 1 :=
    alt.card_filter_le (fun a b x h₁ h₂ ea eb => (ord a b x h₁ h₂ (ea.trans eb.symm)).trans ea) j
  have l := bound 0
  have r := bound 1
  rw [show (univ : Finset (Fin 2)).erase 0 = {1} by decide, sum_singleton] at l
  rw [show (univ : Finset (Fin 2)).erase 1 = {0} by decide, sum_singleton] at r
  have n : 2 ≤ (fib univ i).card := mult i
  by_cases a : 0 < (fib (A 0) i).card
  · rw [sat 0 a]
    by_cases b : 0 < (fib (A 1) i).card
    · rw [sat 1 b]
      omega
    · omega
  · by_cases b : 0 < (fib (A 1) i).card
    · rw [sat 1 b]
      omega
    · omega

/-- The altermatic bound is attained for parallel copies of any nonempty-edge family. -/
theorem parallel_altermatic (ne : ∅ ∉ F)
    (mult : ∀ i, 2 ≤ (univ.filter fun x => col x = i).card) :
    (kneserGraph (parallel col F)).chromaticNumber = altermatic (kneserGraph (parallel col F)) := by
  have emp : ∅ ∉ parallel col F := fun h => ne (by simpa using h.1)
  refine le_antisymm ?_ (altermatic_le _)
  apply le_trans _ (deficit_le emp)
  rw [chromaticNumber_kneserGraph_eq_familyChromatic emp, ENat.natCast_le_natCast]
  obtain ⟨_, ord⟩ := exists_linearOrder_forall_fiber col
  obtain ⟨A, _, alt, avoid, size⟩ := exists_eq_alternationOn (r := 2) (m := 0)
    (by decide) emp univ
  have sat := saturation_bound mult ord alt
  have le (i) := coloring_complement ((familyColorable_zero_iff_avoids two_pos).mp avoid i)
  have bound := alternationNumber_le_orderAlternation 2 0 (parallel col F)
  unfold orderAlternation at bound
  rw [Fin.sum_univ_two] at size
  have := le 0
  have := le 1
  omega

/-- Graph products of the multigraph families of §3.2(1), for arbitrary edge patterns. -/
theorem parallel_product {Y J : Type} [DecidableEq J] [Fintype Y] [Fintype J]
    {d : Y → J} {H : Set (Finset J)} (ne : ∅ ∉ F) (nh : ∅ ∉ H)
    (mult : ∀ i, 2 ≤ (univ.filter fun x => col x = i).card)
    (copies : ∀ j, 2 ≤ (univ.filter fun x => d x = j).card) :
    (tensor (kneserGraph (parallel col F)) (kneserGraph (parallel d H))).chromaticNumber =
      min (kneserGraph (parallel col F)).chromaticNumber
        (kneserGraph (parallel d H)).chromaticNumber :=
  tensor_chromatic (parallel_altermatic ne mult) (parallel_altermatic nh copies)

end TopComb.KneserProducts
