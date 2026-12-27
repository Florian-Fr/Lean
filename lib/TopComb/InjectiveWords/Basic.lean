module

public import TopComb.PosetFibers.FiberTheorem
public import Mathlib.Data.List.OfFn

/-!
# Posets and complexes of injective words

An *injective word* on `V` is a nonempty list of different elements of `V`. Injective words are
ordered by `w ≤ w'` if `w` is a subword (`List.Sublist`) of `w'`. A *complex of injective words* is
the order complex of a set of injective words.

* `TopComb.InjectiveWords.InjWord V`: the partially ordered set of the injective words on `V`.
* `TopComb.InjectiveWords.wordComplex W`: the order complex `Δ(W)` of a set `W` of injective words,
  as a complex on the vertex set `InjWord V`. Its polyhedron is homeomorphic to the realization of
  the order complex of the type `W` (`TopComb.InjectiveWords.wordComplexHomeomorph`).
* `TopComb.InjectiveWords.generatedComplex l`: the complex `X(l₁, …, l_m)` of the subwords of the
  words in a family. For permutations it is `TopComb.InjectiveWords.permutationComplex σ`, where the
  permutation `σ` of `Fin n` is the word `σ 0, σ 1, …, σ (n - 1)`.
* `TopComb.InjectiveWords.complexWords K`: the set `M(K)` of the injective words whose letters form
  a face of the simplicial complex `K`, and `TopComb.InjectiveWords.injectiveWordComplex K`: the
  complex of injective words `Γ(K) = Δ(M(K))` of `K`.
* `TopComb.InjectiveWords.lettersHom K`: the monotone map from `M(K)` to the poset of the faces of
  `K` that maps a word to the set of its letters.

These are Definitions 1.1, 1.4 and 1.7 of W. Chachólski, R. Levi, R. Meshulam, *On the topology of
complexes of injective words*, arXiv:1908.03394.
-/

@[expose] public section

noncomputable section

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.AbstractSimplicialComplex
open TauCeti.SetLike (Face)
open TopComb.Nerve

namespace TopComb.InjectiveWords

variable {V : Type*} {ι : Type*}

/-- The injective words on `V`: the nonempty lists of different elements of `V`. -/
@[ext]
structure InjWord (V : Type*) where
  /-- The list of the letters of the word. -/
  toList : List V
  /-- The letters are different. -/
  nodup : toList.Nodup
  /-- The word is not empty. -/
  ne_nil : toList ≠ []

namespace InjWord

instance : DecidableEq (InjWord V) := Classical.decEq _

/-- Injective words are ordered by the subword relation. -/
instance : PartialOrder (InjWord V) where
  le w w' := w.toList.Sublist w'.toList
  le_refl _ := List.Sublist.refl _
  le_trans _ _ _ := List.Sublist.trans
  le_antisymm _ _ h h' := InjWord.ext (h.antisymm h')

theorem le_iff {w w' : InjWord V} : w ≤ w' ↔ w.toList.Sublist w'.toList := Iff.rfl

/-- The set of the letters of a word. -/
def letters (w : InjWord V) : Finset V := ⟨w.toList, w.nodup⟩

@[simp] theorem mem_letters {w : InjWord V} {v : V} : v ∈ w.letters ↔ v ∈ w.toList := Iff.rfl

@[simp] theorem card_letters (w : InjWord V) : w.letters.card = w.toList.length := rfl

theorem letters_nonempty (w : InjWord V) : w.letters.Nonempty :=
  List.exists_mem_of_ne_nil _ w.ne_nil

/-- A subword has fewer letters. -/
theorem letters_mono : Monotone (letters : InjWord V → Finset V) := fun _ _ h _ hv =>
  List.Sublist.subset h hv

/-- A subword with the same letters is the word itself. -/
theorem eq_of_le_of_letters_subset {w w' : InjWord V} (h : w ≤ w')
    (h' : w'.letters ⊆ w.letters) : w = w' :=
  InjWord.ext (List.Sublist.eq_of_length_le h (Finset.card_le_card h'))

theorem letters_strictMono : StrictMono (letters : InjWord V → Finset V) := fun _ _ h =>
  (letters_mono h.le).lt_of_not_ge fun h' => h.ne (eq_of_le_of_letters_subset h.le h')

/-- The word with one letter. -/
def single (v : V) : InjWord V := ⟨[v], List.nodup_singleton v, List.cons_ne_nil _ _⟩

@[simp] theorem letters_single (v : V) : (single v).letters = {v} := rfl

theorem single_le_iff {v : V} {w : InjWord V} : single v ≤ w ↔ v ∈ w.letters :=
  List.singleton_sublist

/-- There are finitely many injective words on a finite set. -/
instance [Finite V] : Finite (InjWord V) := by
  classical
  have := Fintype.ofFinite V
  have : Finite {l : List V // l.Nodup} := inferInstance
  exact Finite.of_injective (fun w : InjWord V => (⟨w.toList, w.nodup⟩ : {l : List V // l.Nodup}))
    fun w w' h => InjWord.ext (congrArg Subtype.val h)

/-- The injective words whose letters belong to a finite set. -/
theorem finite_setOf_letters_subset (s : Finset V) : {w : InjWord V | w.letters ⊆ s}.Finite := by
  classical
  refine Set.Finite.of_injOn (f := toList) (t := {l | ∃ t ∈ s.powerset, l ∈ t.toList.permutations})
    (fun w hw => ⟨w.letters, Finset.mem_powerset.2 hw, ?_⟩)
    (fun w _ w' _ h => InjWord.ext h) ?_
  · rw [List.mem_permutations]
    exact (List.perm_ext_iff_of_nodup w.nodup (Finset.nodup_toList _)).2 fun _ => by simp
  · exact (Set.Finite.biUnion s.powerset.finite_toSet fun t _ => List.finite_toSet _).subset
      fun l ⟨t, ht, hl⟩ => Set.mem_biUnion ht hl

end InjWord

/-! ### The complex of a set of words -/

/-- The complex `Δ(W)` of a set `W` of injective words: the order complex of `W`, as a complex on
the vertex set of all injective words. Definition 1.1 of arXiv:1908.03394. -/
def wordComplex (W : Set (InjWord V)) : PreAbstractSimplicialComplex (InjWord V) :=
  fullSub (orderComplex (InjWord V)).toPreAbstractSimplicialComplex W

/-- The polyhedron of `Δ(W)` is the realization of the order complex of the poset `W`. -/
def wordComplexHomeomorph (W : Set (InjWord V)) :
    Realization (orderComplex W) ≃ₜ Poly (wordComplex W) :=
  (orderComplexHomeomorph (OrderEmbedding.subtype (· ∈ W))).trans
    (congrHomeomorph (by rw [show Set.range (OrderEmbedding.subtype (· ∈ W)) = W from
      Subtype.range_coe]; rfl))

/-- The nonempty subwords of the words `l k`: the set `W(l₁, …, l_m)`. -/
def generatedWords (l : ι → List V) : Set (InjWord V) := {w | ∃ k, w.toList.Sublist (l k)}

theorem mem_generatedWords {l : ι → List V} {w : InjWord V} :
    w ∈ generatedWords l ↔ ∃ k, w.toList.Sublist (l k) := Iff.rfl

theorem isLowerSet_generatedWords (l : ι → List V) : IsLowerSet (generatedWords l) :=
  fun _ _ h ⟨k, hk⟩ => ⟨k, List.Sublist.trans h hk⟩

/-- For injective words `w k` the set `W(w₁, …, w_m)` is the lower closure of these words. -/
theorem generatedWords_toList (w : ι → InjWord V) :
    generatedWords (fun k => (w k).toList) = {u | ∃ k, u ≤ w k} := rfl

/-- The complex `X(l₁, …, l_m)` generated by a family of words: the order complex of the poset of
their nonempty subwords. -/
def generatedComplex (l : ι → List V) : PreAbstractSimplicialComplex (InjWord V) :=
  wordComplex (generatedWords l)

/-- The permutation complex `X(σ₁, …, σ_m)`, where a permutation `σ` of `Fin n` is identified with
the word `σ 0, σ 1, …, σ (n - 1)`. Definition 1.4 of arXiv:1908.03394. -/
def permutationComplex {n : ℕ} (σ : ι → Equiv.Perm (Fin n)) :
    PreAbstractSimplicialComplex (InjWord (Fin n)) :=
  generatedComplex fun k => List.ofFn (σ k)

/-- A word is a subword of a permutation if and only if the positions of its letters increase. -/
theorem sublist_ofFn_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {l : List (Fin n)} :
    l.Sublist (List.ofFn σ) ↔ l.Pairwise fun a b => σ.symm a < σ.symm b := by
  have h : (List.ofFn σ).Pairwise fun a b => σ.symm a < σ.symm b := by
    rw [List.pairwise_ofFn]
    intro i j hij
    simpa using hij
  refine ⟨fun hl => h.sublist hl, fun hl => ?_⟩
  have hasymm : ∀ a b : Fin n, σ.symm a < σ.symm b → σ.symm b < σ.symm a → a = b :=
    fun a b h h' => (h.asymm h').elim
  refine List.sublist_of_subperm_of_pairwise ?_ hl h
  have hnd : l.Nodup := hl.imp fun hab => by
    rintro rfl
    exact hab.false
  exact hnd.subperm fun a _ => (List.mem_ofFn' _ _).2 ⟨σ.symm a, σ.apply_symm_apply a⟩

/-! ### The complex of injective words of a simplicial complex -/

/-- The set `M(K)` of the injective words whose letters form a face of `K`. -/
def complexWords (K : PreAbstractSimplicialComplex V) : Set (InjWord V) := {w | w.letters ∈ K}

@[simp] theorem mem_complexWords {K : PreAbstractSimplicialComplex V} {w : InjWord V} :
    w ∈ complexWords K ↔ w.letters ∈ K := Iff.rfl

/-- `M(K)` is the union of the sets of the injective words on the faces of `K`. -/
theorem complexWords_eq_iUnion (K : PreAbstractSimplicialComplex V) :
    complexWords K = ⋃ σ ∈ K, {w : InjWord V | w.letters ⊆ σ} := by
  ext w
  simp only [mem_complexWords, Set.mem_iUnion, exists_prop]
  exact ⟨fun h => ⟨_, h, Finset.Subset.refl _⟩, fun ⟨_, hσ, h⟩ =>
    (K.isRelLowerSet_faces hσ).2 h w.letters_nonempty⟩

theorem isLowerSet_complexWords (K : PreAbstractSimplicialComplex V) :
    IsLowerSet (complexWords K) := fun _ w h hw =>
  (K.isRelLowerSet_faces hw).2 (InjWord.letters_mono h) w.letters_nonempty

theorem finite_complexWords {K : PreAbstractSimplicialComplex V} (hK : K.faces.Finite) :
    (complexWords K).Finite := by
  rw [complexWords_eq_iUnion]
  exact hK.biUnion fun σ _ => InjWord.finite_setOf_letters_subset σ

/-- The complex of injective words `Γ(K) = Δ(M(K))` of a simplicial complex `K`. Definition 1.7 of
arXiv:1908.03394. -/
def injectiveWordComplex (K : PreAbstractSimplicialComplex V) :
    PreAbstractSimplicialComplex (InjWord V) :=
  wordComplex (complexWords K)

/-- The map `M(K) → P(K)` to the poset of the faces of `K` that maps a word to the set of its
letters. -/
def lettersHom (K : PreAbstractSimplicialComplex V) : complexWords K →o Face K where
  toFun w := ⟨w.1.letters, w.2⟩
  monotone' _ _ h := InjWord.letters_mono h

@[simp] theorem lettersHom_val (K : PreAbstractSimplicialComplex V) (w : complexWords K) :
    (lettersHom K w).1 = w.1.letters := rfl

theorem strictMono_lettersHom (K : PreAbstractSimplicialComplex V) : StrictMono (lettersHom K) :=
  fun _ _ h => InjWord.letters_strictMono h

/-- Every face of `K` is the set of the letters of a word. -/
theorem lettersHom_surjective (K : PreAbstractSimplicialComplex V) :
    Function.Surjective (lettersHom K) := fun σ => by
  have hne : σ.1.toList ≠ [] := by
    simpa using (K.isRelLowerSet_faces σ.2).1.ne_empty
  let w : InjWord V := ⟨σ.1.toList, σ.1.nodup_toList, hne⟩
  have hw : w.letters = σ.1 := Finset.ext fun v => Finset.mem_toList
  exact ⟨⟨w, mem_complexWords.2 (hw ▸ σ.2)⟩, Subtype.ext hw⟩

end TopComb.InjectiveWords
