module

public import NeuralCodes.ListModel

/-!
# Combining a list of link tests into a single complex

For two nonvoid complexes identify one vertex of each and keep the other labels disjoint.
If either complex is void, return the void complex. This operation preserves the upper bound
on dimension. With the point as the empty product, it combines a list of contractibility
or collapsibility tests into one test.
-/

@[expose] public section

open PreAbstractSimplicialComplex Finset

namespace NeuralCodes

namespace JoinQueries

/-- Identify the first label with zero. Other labels are odd on one side and even on the other. -/
def label (b : Bool) (L : Rows) (i : ℕ) :=
  if i = L.flatten.headI then 0 else 2 * i + (if b then 1 else 2)

theorem label_injective (b : Bool) (L : Rows) : Function.Injective (label b L) := by
  intro i j he
  unfold label at he
  split_ifs at he <;> omega

def renamed (b : Bool) (L : Rows) : Rows := L.map (List.map (label b L))

def pair (L R : Rows) : Rows :=
  if L.flatten = [] ∨ R.flatten = [] then [] else renamed true L ++ renamed false R

open Primrec in
private theorem primrec_renamed (b : Bool) : Primrec (renamed b) := by
  have hl : Primrec₂ (label b) := Primrec.ite
    (Primrec.eq.comp snd (list_headI.comp (list_flatten.comp fst)))
    (const 0) (nat_add.comp (nat_mul.comp (const 2) snd) (const (if b then 1 else 2)))
  exact list_map .id (list_map snd (hl.comp (fst.comp fst) snd))

open Primrec in
theorem primrec_pair : Primrec₂ pair := by
  have he := Primrec.eq.comp (list_flatten (α := ℕ)) (const [])
  exact Primrec.ite ((he.comp fst).or (he.comp snd)) (const [])
    (list_append.comp ((primrec_renamed true).comp fst) ((primrec_renamed false).comp snd))

private theorem words_renamed (b : Bool) (L : Rows) :
    wordSet (renamed b L) = (wordSet L).image (Finset.image (label b L)) := by
  have h (s : List ℕ) : (s.map (label b L)).toFinset = s.toFinset.image (label b L) := by
    ext x
    simp
  ext σ
  simp [wordSet, renamed, h, Function.comp_def]

theorem complex_renamed (b : Bool) (L : Rows) :
    listComplex (renamed b L) = (listComplex L).map (label b L) := by
  rw [listComplex, words_renamed]
  exact downClosure_image _ _

private theorem complex_append (L R : Rows) :
    listComplex (L ++ R) = listComplex L ⊔ listComplex R := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_sup, listComplex, mem_downClosure, wordSet, List.map_append,
    List.toFinset_append, mem_coe, mem_union]
  grind

theorem complex_pair {L R : Rows} (hL : L.flatten ≠ []) (hR : R.flatten ≠ []) :
    listComplex (pair L R) =
      (listComplex L).map (label true L) ⊔ (listComplex R).map (label false R) := by
  simp only [pair, hL, hR, or_self, ite_false, complex_append, complex_renamed]

private theorem shared_vertex (b : Bool) {L : Rows} (hne : L.flatten ≠ []) :
    {0} ∈ (listComplex L).map (label b L) := by
  have hm : L.flatten.headI ∈ L.flatten := by
    generalize L.flatten = l at *
    cases l with
    | nil => contradiction
    | cons => exact List.mem_cons_self ..
  obtain ⟨s, hs, hi⟩ := List.mem_flatten.mp hm
  refine mem_map_iff.mpr ⟨{L.flatten.headI}, ?_, by simp [label]⟩
  exact mem_downClosure.mpr ⟨singleton_nonempty _, s.toFinset,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩),
    singleton_subset_iff.mpr (List.mem_toFinset.mpr hi)⟩

theorem intersection {L R : Rows} (hL : L.flatten ≠ []) (hR : R.flatten ≠ []) :
    (listComplex L).map (label true L) ⊓ (listComplex R).map (label false R) = point 0 := by
  refine SetLike.ext fun σ => ?_
  rw [mem_inf, mem_point]
  constructor
  · rintro ⟨hl, hr⟩
    have hn := (PreAbstractSimplicialComplex.isRelLowerSet_faces _ hl).1
    obtain ⟨s, -, hs⟩ := mem_map_iff.mp hl
    obtain ⟨t, -, ht⟩ := mem_map_iff.mp hr
    have hz (i) (hi : i ∈ σ) : i = 0 := by
      obtain ⟨x, -, hx⟩ := mem_image.mp (hs.symm ▸ hi : i ∈ s.image (label true L))
      obtain ⟨y, -, hy⟩ := mem_image.mp (ht.symm ▸ hi : i ∈ t.image (label false R))
      simp only [label, ite_true, Bool.false_eq_true, ite_false] at hx hy
      split_ifs at hx hy <;> omega
    obtain ⟨i, hi⟩ := hn
    exact Subset.antisymm (fun x hx => mem_singleton.mpr (hz x hx))
      (singleton_subset_iff.mpr (hz i hi ▸ hi))
  · rintro rfl
    exact ⟨shared_vertex _ hL, shared_vertex _ hR⟩

theorem bot_of_flatten {L : Rows} (he : L.flatten = []) : listComplex L = ⊥ := by
  refine SetLike.ext fun σ => ⟨fun h => ?_, fun h => False.elim h⟩
  obtain ⟨⟨x, hx⟩, c, hc, hsub⟩ := mem_downClosure.mp h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
  have hm := List.mem_flatten.mpr ⟨s, hs, List.mem_toFinset.mp (hsub hx)⟩
  simp [he] at hm

theorem point_zero : listComplex [[0]] = point 0 := by
  refine SetLike.ext fun σ => ?_
  simp only [listComplex, mem_downClosure, wordSet, List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq, mem_coe, mem_singleton, exists_eq_left, mem_point]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact Subset.antisymm h (singleton_subset_iff.mpr (mem_singleton.mp (h hx) ▸ hx))
  · rintro rfl
    exact ⟨singleton_nonempty _, Subset.rfl⟩

end JoinQueries

open JoinQueries

/-- Combine many tests by iterating the union along a vertex, with a point for no tests. -/
def combine (tests : List Rows) : Rows := tests.foldr JoinQueries.pair [[0]]

theorem primrec_combine : Primrec combine :=
  Primrec.list_foldr (h := fun _ p => JoinQueries.pair p.1 p.2)
    .id (.const [[0]]) (primrec_pair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))

theorem combine_iff (P : _root_.PreAbstractSimplicialComplex ℕ → Prop)
    (hb : ¬ P ⊥) (hp : P (point 0))
    (hm : ∀ K (f : ℕ → ℕ), Function.Injective f → (P (K.map f) ↔ P K))
    (hw : ∀ M N, M ⊓ N = point 0 → (P (M ⊔ N) ↔ P M ∧ P N)) (tests : List Rows) :
    P (listComplex (combine tests)) ↔ ∀ L ∈ tests, P (listComplex L) := by
  induction tests with
  | nil => simpa [combine, point_zero] using hp
  | cons L tests ih =>
    change P (listComplex (JoinQueries.pair L (combine tests))) ↔ _
    rw [List.forall_mem_cons, ← ih]
    by_cases hL : L.flatten = []
    · simp [JoinQueries.pair, hL, bot_of_flatten hL, bot_of_flatten (L := []) rfl, hb]
    by_cases hR : (combine tests).flatten = []
    · simp [JoinQueries.pair, hR, bot_of_flatten hR, bot_of_flatten (L := []) rfl, hb]
    rw [complex_pair hL hR, hw _ _ (intersection hL hR),
      hm _ _ (label_injective _ _), hm _ _ (label_injective _ _)]

theorem sparseLists_combine {k : ℕ} (hk : 1 ≤ k) {tests : List Rows}
    (ht : ∀ L ∈ tests, sparseLists k L) : sparseLists k (combine tests) := by
  induction tests with
  | nil => simpa [combine, sparseLists, wordSet] using hk
  | cons L tests ih =>
    rw [List.forall_mem_cons] at ht
    have hr := ih ht.2
    change sparseLists k (JoinQueries.pair L (combine tests))
    unfold JoinQueries.pair
    split
    · simp [sparseLists, wordSet]
    · intro σ hσ
      rw [show wordSet (renamed true L ++ renamed false (combine tests)) =
          wordSet (renamed true L) ∪ wordSet (renamed false (combine tests)) by simp [wordSet],
        words_renamed, words_renamed, mem_union] at hσ
      rcases hσ with h | h
      · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
        exact card_image_le.trans (ht.1 s hs)
      · obtain ⟨s, hs, rfl⟩ := mem_image.mp h
        exact card_image_le.trans (hr s hs)

end NeuralCodes
