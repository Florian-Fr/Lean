module

public import TopComb.Evasive.Nonevasive
public import PaperLib.AlgebraicTopology.SimplicialComplex.Shellability

/-!
# Vertex-decomposable, shellable and constructible complexes

D. N. Kozlov, *Combinatorial Algebraic Topology*, Section 13.4, pp. 242–243. Vertex-decomposable
complexes were introduced by J. S. Provan and L. J. Billera, *Decompositions of simplicial complexes
related to diameters of convex polyhedra*, Math. Oper. Res. 5 (1980), 576–594.

Complexes are given by their nonempty faces, so the complex `{∅}` whose only simplex is the empty
one is `⊥`. Shellability is that of pure complexes, `PreAbstractSimplicialComplex.IsShellable K d`,
where `d` is the dimension.

* `TopComb.IsVertexDecomposable`: the least class of complexes that contains `⊥` and every pure
  complex with a vertex `v` such that `K ∖ {v}` and `lk_K v` belong to the class.
* `TopComb.IsConstructible K n`: `K` is constructible of dimension `n - 1`. The simplices with `n`
  vertices are constructible of dimension `n - 1`, for `n ≥ 0`, and if `Y` and `Z` are constructible
  of dimension `n` and `Y ∩ Z` is constructible of dimension `n - 1`, then `Y ∪ Z` is constructible
  of dimension `n`.
* `TopComb.isShellable_sup_simplex`, `TopComb.IsShellable.induction`: shellable complexes are
  obtained from `⊥` by attaching simplices along nonempty unions of facets of their boundary.
* `TopComb.IsVertexDecomposable.isShellable`: **vertex-decomposable complexes are shellable**.
* `TopComb.IsShellable.isConstructible`: **shellable complexes are constructible**.

Examples which show that the implications cannot be reversed, and that nonevasive complexes need not
be vertex-decomposable, are in `TopComb.Evasive.DecomposableExamples`.
-/

@[expose] public section

open PreAbstractSimplicialComplex

namespace TopComb

variable {ι : Type*}

/-! ### Vertex-decomposable complexes -/

open Classical in
/-- **Vertex-decomposable complexes.** The complex `⊥` is vertex-decomposable, and a pure complex
`K` is vertex-decomposable if there is a vertex `v` such that both the link of `v` in `K` and
`K ∖ {v}` are vertex-decomposable. -/
inductive IsVertexDecomposable : PreAbstractSimplicialComplex ι → Prop
  /-- The complex without vertices is vertex-decomposable. -/
  | bot : IsVertexDecomposable ⊥
  /-- The recursive step. -/
  | step {K : PreAbstractSimplicialComplex ι} (v : ι) (hpure : ∃ d, K.IsPure d)
      (hv : ({v} : Finset ι) ∈ K) (hlink : IsVertexDecomposable (link K {v}))
      (hdel : IsVertexDecomposable (deletion K {v})) : IsVertexDecomposable K

/-- The complex `⊥` is pure of every dimension. -/
theorem isPure_bot (d : ℕ) : (⊥ : PreAbstractSimplicialComplex ι).IsPure d :=
  isPure_iff.2 fun _ h => h.elim

/-- The complex `⊥` is shellable of every dimension, by the empty shelling. -/
theorem isShellable_bot (d : ℕ) : (⊥ : PreAbstractSimplicialComplex ι).IsShellable d :=
  isShellable_iff.2 ⟨0, Fin.elim0, isShellingOrder_iff.2 ⟨fun i => i.elim0, fun i => i.elim0⟩,
    (ofFacets_zero _).symm⟩

/-- Vertex-decomposable complexes are pure. -/
theorem IsVertexDecomposable.exists_isPure {K : PreAbstractSimplicialComplex ι}
    (h : IsVertexDecomposable K) : ∃ d, K.IsPure d := by
  cases h with
  | bot => exact ⟨0, isPure_bot 0⟩
  | step _ hpure => exact hpure

section Decidable

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}

/-- The recursive step, for any decision procedure for equality. -/
theorem IsVertexDecomposable.of_link_deletion {v : ι} (hpure : ∃ d, K.IsPure d)
    (hv : ({v} : Finset ι) ∈ K) (hlink : IsVertexDecomposable (link K {v}))
    (hdel : IsVertexDecomposable (deletion K {v})) : IsVertexDecomposable K := by
  refine .step v hpure hv ?_ hdel
  convert hlink

/-- Induction over vertex-decomposable complexes. -/
@[elab_as_elim]
theorem IsVertexDecomposable.induction
    {motive : ∀ K : PreAbstractSimplicialComplex ι, IsVertexDecomposable K → Prop}
    (bot : motive ⊥ .bot)
    (step : ∀ (K : PreAbstractSimplicialComplex ι) (v : ι) (hpure : ∃ d, K.IsPure d)
      (hv : ({v} : Finset ι) ∈ K) (hlink : IsVertexDecomposable (link K {v}))
      (hdel : IsVertexDecomposable (deletion K {v})),
      motive _ hlink → motive _ hdel → motive K (.of_link_deletion hpure hv hlink hdel))
    {K : PreAbstractSimplicialComplex ι} (h : IsVertexDecomposable K) : motive K h := by
  induction h with
  | bot => exact bot
  | @step K v hpure hv hlink hdel ih₁ ih₂ =>
    have e : @link ι (fun a b => Classical.propDecidable (a = b)) K {v} = link K {v} := by
      congr!
    exact step K v hpure hv (e ▸ hlink) hdel (by simpa only [← e] using ih₁) ih₂

/-- **The recursion for vertex-decomposable complexes.** -/
theorem isVertexDecomposable_iff : IsVertexDecomposable K ↔ (∃ d, K.IsPure d) ∧ (K = ⊥ ∨
    ∃ v, ({v} : Finset ι) ∈ K ∧ IsVertexDecomposable (link K {v}) ∧
      IsVertexDecomposable (deletion K {v})) := by
  constructor
  · intro h
    induction h using IsVertexDecomposable.induction with
    | bot => exact ⟨⟨0, isPure_bot 0⟩, Or.inl rfl⟩
    | step K v hpure hv hlink hdel _ _ => exact ⟨hpure, Or.inr ⟨v, hv, hlink, hdel⟩⟩
  · rintro ⟨hpure, rfl | ⟨v, hv, hlink, hdel⟩⟩
    exacts [.bot, .of_link_deletion hpure hv hlink hdel]

/-- **Simplices are vertex-decomposable.** -/
theorem isVertexDecomposable_simplex (V : Finset ι) : IsVertexDecomposable (simplex V) := by
  induction V using Finset.induction_on with
  | empty => exact simplex_empty (ι := ι) ▸ .bot
  | insert v V hv ih =>
    have hdel : deletion (simplex (insert v V)) {v} = simplex V := by
      refine SetLike.ext fun σ => ?_
      rw [mem_deletion, mem_simplex, mem_simplex, Finset.singleton_subset_iff, and_assoc]
      refine and_congr_right' ⟨fun h => ?_, fun h => ⟨h.trans (Finset.subset_insert _ _),
        fun hvσ => hv (h hvσ)⟩⟩
      exact (Finset.subset_insert_iff_of_notMem h.2).1 h.1
    have hlink : link (simplex (insert v V)) {v} = simplex V := by
      refine SetLike.ext fun σ => ?_
      rw [mem_link_nonempty, mem_simplex, mem_simplex, Finset.disjoint_singleton_right]
      refine and_congr_right' ⟨fun h => ?_, fun h => ⟨fun hvσ => hv (h hvσ),
        Finset.Nonempty.inr (Finset.singleton_nonempty v), Finset.union_subset
          (h.trans (Finset.subset_insert _ _))
          (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))⟩⟩
      exact (Finset.subset_insert_iff_of_notMem h.1).1 (Finset.subset_union_left.trans h.2.2)
    refine .of_link_deletion (v := v) ⟨V.card, isPure_simplex (Finset.card_insert_of_notMem hv)⟩ ?_
      (hlink ▸ ih) (hdel ▸ ih)
    exact mem_simplex.2 ⟨Finset.singleton_nonempty v,
      Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)⟩

end Decidable

/-! ### Constructible complexes -/

/-- **Constructible complexes.** `IsConstructible K n` says that `K` is constructible of dimension
`n - 1`; the parameter `n` is the number of vertices of the maximal simplices. A simplex is
constructible, including the empty simplex, for which `n = 0`. If `Y` and `Z` are constructible of
dimension `n` and `Y ∩ Z` is constructible of dimension `n - 1`, then `Y ∪ Z` is constructible of
dimension `n`. -/
inductive IsConstructible : PreAbstractSimplicialComplex ι → ℕ → Prop
  /-- Simplices are constructible. -/
  | simplex (V : Finset ι) : IsConstructible (simplex V) V.card
  /-- The recursive step. -/
  | sup {Y Z : PreAbstractSimplicialComplex ι} {n : ℕ} (hY : IsConstructible Y (n + 1))
      (hZ : IsConstructible Z (n + 1)) (hYZ : IsConstructible (Y ⊓ Z) n) :
      IsConstructible (Y ⊔ Z) (n + 1)

namespace IsConstructible

variable {K : PreAbstractSimplicialComplex ι} {n d : ℕ}

/-- A simplex with `n` vertices is constructible of dimension `n - 1`. -/
theorem of_simplex {V : Finset ι} (hV : V.card = n) :
    IsConstructible (PreAbstractSimplicialComplex.simplex V) n :=
  hV ▸ .simplex V

/-- The complex `⊥` is constructible of dimension `-1`. -/
theorem bot : IsConstructible (⊥ : PreAbstractSimplicialComplex ι) 0 := by
  rw [← simplex_empty]
  exact .simplex ∅

/-- Every face of a constructible complex is contained in a simplex with `n` vertices. -/
theorem exists_card_eq (h : IsConstructible K n) :
    ∀ σ ∈ K, ∃ τ ∈ K, σ ⊆ τ ∧ τ.card = n := by
  induction h with
  | simplex V =>
    intro σ hσ
    obtain ⟨hne, hsub⟩ := mem_simplex.1 hσ
    exact ⟨V, mem_simplex.2 ⟨hne.mono hsub, Finset.Subset.rfl⟩, hsub, rfl⟩
  | sup _ _ _ ih₁ ih₂ _ =>
    rintro σ (hσ | hσ)
    · obtain ⟨τ, hτ, h⟩ := ih₁ σ hσ
      exact ⟨τ, Or.inl hτ, h⟩
    · obtain ⟨τ, hτ, h⟩ := ih₂ σ hσ
      exact ⟨τ, Or.inr hτ, h⟩

/-- **Constructible complexes are pure.** -/
theorem isPure (h : IsConstructible K (d + 1)) : K.IsPure d := isPure_iff.2 h.exists_card_eq

/-- Constructible complexes are finite. -/
theorem finite_faces (h : IsConstructible K n) : K.faces.Finite := by
  induction h with
  | simplex V => exact finite_faces_simplex V
  | sup _ _ _ ih₁ ih₂ _ => exact ih₁.union ih₂

/-- The only constructible complex of dimension `-1` is `⊥`. -/
theorem eq_bot_of_zero (h : IsConstructible K 0) : K = ⊥ := by
  refine eq_bot_iff.2 fun σ hσ => ?_
  obtain ⟨τ, hτ, -, hcard⟩ := h.exists_card_eq σ hσ
  exact absurd (Finset.card_eq_zero.1 hcard) (K.isRelLowerSet_faces hτ).1.ne_empty

/-- A constructible complex of dimension at least `0` is different from `⊥`. -/
theorem ne_bot (h : IsConstructible K (n + 1)) : K ≠ ⊥ := by
  generalize hm : n + 1 = m at h
  induction h generalizing n with
  | simplex V =>
    have hV : V.Nonempty := Finset.card_pos.1 (hm ▸ Nat.succ_pos n)
    exact fun h => (h ▸ (mem_simplex.2 ⟨hV, Finset.Subset.rfl⟩ :
      V ∈ PreAbstractSimplicialComplex.simplex V) : V ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim
  | sup _ _ _ ih₁ _ _ => exact fun h => ih₁ rfl (eq_bot_iff.2 (le_sup_left.trans h.le))

end IsConstructible

/-! ### Attaching simplices -/

section Attach

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {s : Finset ι} {d : ℕ}

/-- **Attaching a simplex to a shellable complex.** Let `K` be shellable of dimension `d` and let
`s` have `d + 1` elements. If `K` is empty, or if the intersection of `K` with the simplex `s` is a
nonempty union of facets of the boundary of `s`, then the union of `K` and the simplex `s` is
shellable. (For `d = 0` the empty set is the only facet of the boundary.) -/
theorem isShellable_sup_simplex (hK : K.IsShellable d) (hs : s.card = d + 1)
    (hne : K ≠ ⊥ → ∃ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K)
    (hK' : ∀ σ ∈ K, σ ⊆ s → ∃ x ∈ s, σ ⊆ s.erase x ∧ s.erase x ∈ K) :
    (K ⊔ simplex s).IsShellable d := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 hK
  rw [isShellingOrder_iff_finset] at hF
  have hFmem : ∀ i σ, σ.Nonempty → σ ⊆ F i → σ ∈ ofFacets F := fun i σ hσ h =>
    mem_ofFacets_iff.2 ⟨hσ, i, h⟩
  have hsK : s ∉ ofFacets F := fun h => by
    obtain ⟨x, hx, hsub, -⟩ := hK' s h Finset.Subset.rfl
    exact Finset.notMem_erase x s (hsub hx)
  -- a facet of the boundary of `s` in `K` is the intersection of `s` with one of the facets
  have key : ∀ x ∈ s, s.erase x ∈ ofFacets F → ∃ k, F k ∩ s = s.erase x := fun x hx h => by
    obtain ⟨-, k, hk⟩ := mem_ofFacets_iff.1 h
    refine ⟨k, Finset.Subset.antisymm (fun y hy => ?_)
      (Finset.subset_inter hk (Finset.erase_subset _ _))⟩
    refine Finset.mem_erase.2 ⟨fun e => hsK (hFmem k s ⟨x, hx⟩ ?_), (Finset.mem_inter.1 hy).2⟩
    rw [← Finset.insert_erase hx]
    exact Finset.insert_subset (e ▸ (Finset.mem_inter.1 hy).1) hk
  refine isShellable_iff.2 ⟨m + 1, Fin.snoc F s, isShellingOrder_iff_finset.2 ⟨?_, ?_⟩, ?_⟩
  · refine Fin.lastCases ?_ fun i => ?_
    · simpa using hs
    · simpa using hF.1 i
  · intro i j
    refine Fin.lastCases (fun hij => ?_) (fun j hij => ?_) j
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hij.ne
      suffices h : ∃ k, ∃ x ∈ s, F i ∩ s ⊆ F k ∩ s ∧ F k ∩ s = s.erase x by
        obtain ⟨k, x, hx, h₁, h₂⟩ := h
        exact ⟨k.castSucc, x, Fin.castSucc_lt_last k, by simpa using hx, by simpa using h₁,
          by simpa using h₂⟩
      rcases (F i ∩ s).eq_empty_or_nonempty with he | hne'
      · have hFi : (F i).Nonempty := Finset.card_pos.1 (hF.1 i ▸ Nat.succ_pos d)
        obtain ⟨x, hx, h | h⟩ := hne fun h =>
          (h ▸ hFmem i _ hFi Finset.Subset.rfl : F i ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim
        · exact ⟨i, x, hx, Finset.Subset.rfl, he.trans h.symm⟩
        · obtain ⟨k, hk⟩ := key x hx h
          exact ⟨k, x, hx, he ▸ Finset.empty_subset _, hk⟩
      · obtain ⟨x, hx, hsub, h⟩ := hK' _ (hFmem i _ hne' Finset.inter_subset_left)
          Finset.inter_subset_right
        obtain ⟨k, hk⟩ := key x hx h
        exact ⟨k, x, hx, hk ▸ hsub, hk⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hij.trans (Fin.castSucc_lt_last j)).ne
      obtain ⟨k, x, hkj, hx, h₁, h₂⟩ := hF.2 i j (Fin.castSucc_lt_castSucc_iff.1 hij)
      exact ⟨k.castSucc, x, Fin.castSucc_lt_castSucc_iff.2 hkj, by simpa using hx,
        by simpa using h₁, by simpa using h₂⟩
  · refine SetLike.ext fun σ => ?_
    rw [mem_sup, mem_simplex, mem_ofFacets_iff, mem_ofFacets_iff, Fin.exists_fin_succ',
      ← and_or_left]
    simp

/-- **Induction over shellable complexes.** A property of complexes that holds for `⊥`, and is
preserved if a simplex is attached along a nonempty union of facets of its boundary, holds for all
shellable complexes. -/
theorem IsShellable.induction {motive : PreAbstractSimplicialComplex ι → Prop} (bot : motive ⊥)
    (step : ∀ (K : PreAbstractSimplicialComplex ι) (s : Finset ι), K.IsShellable d → motive K →
      s.card = d + 1 → (K ≠ ⊥ → ∃ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K) →
      (∀ σ ∈ K, σ ⊆ s → ∃ x ∈ s, σ ⊆ s.erase x ∧ s.erase x ∈ K) → motive (K ⊔ simplex s))
    (h : K.IsShellable d) : motive K := by
  obtain ⟨m, F, hF, rfl⟩ := isShellable_iff.1 h
  clear h
  induction m with
  | zero =>
    rw [ofFacets_zero]
    exact bot
  | succ m ih =>
    rw [isShellingOrder_iff_finset] at hF
    have hinit : IsShellingOrder d (fun i : Fin m => F i.castSucc) := by
      refine isShellingOrder_iff_finset.2 ⟨fun i => hF.1 _, fun i j hij => ?_⟩
      obtain ⟨k, x, hkj, hx, h₁, h₂⟩ := hF.2 _ _ (Fin.castSucc_lt_castSucc_iff.2 hij)
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hkj.trans (Fin.castSucc_lt_last j)).ne
      exact ⟨k, x, Fin.castSucc_lt_castSucc_iff.1 hkj, hx, h₁, h₂⟩
    -- each earlier facet meets the last one in a subset of a common facet of the boundary
    have key : ∀ i : Fin m, ∃ x ∈ F (Fin.last m), F i.castSucc ∩ F (Fin.last m) ⊆
        (F (Fin.last m)).erase x ∧ ((F (Fin.last m)).erase x = ∅ ∨
          (F (Fin.last m)).erase x ∈ ofFacets fun i : Fin m => F i.castSucc) := fun i => by
      obtain ⟨k, x, hk, hx, h₁, h₂⟩ := hF.2 _ _ (Fin.castSucc_lt_last i)
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hk.ne
      refine ⟨x, hx, h₂ ▸ h₁, ?_⟩
      rcases ((F (Fin.last m)).erase x).eq_empty_or_nonempty with he | hne
      · exact Or.inl he
      · exact Or.inr (mem_ofFacets_iff.2 ⟨hne, k, h₂ ▸ Finset.inter_subset_left⟩)
    have hsup : ofFacets F =
        (ofFacets fun i : Fin m => F i.castSucc) ⊔ simplex (F (Fin.last m)) := by
      refine SetLike.ext fun σ => ?_
      rw [mem_sup, mem_simplex, mem_ofFacets_iff, mem_ofFacets_iff, Fin.exists_fin_succ',
        ← and_or_left]
    rw [hsup]
    refine step _ _ (isShellable_iff.2 ⟨m, _, hinit, rfl⟩) (ih _ hinit) (hF.1 _) (fun hne => ?_)
      fun σ hσ hσs => ?_
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact absurd (ofFacets_zero _) hne
      · obtain ⟨x, hx, -, h⟩ := key ⟨0, hm⟩
        exact ⟨x, hx, h⟩
    · obtain ⟨hσne, i, hi⟩ := mem_ofFacets_iff.1 hσ
      obtain ⟨x, hx, h₁, h₂⟩ := key i
      have hsub := (Finset.subset_inter hi hσs).trans h₁
      exact ⟨x, hx, hsub, h₂.resolve_left (hσne.mono hsub).ne_empty⟩

end Attach

/-! ### Vertex-decomposable complexes are shellable -/

section Shellable

variable [DecidableEq ι] {K D L : PreAbstractSimplicialComplex ι} {v : ι} {d : ℕ}

/-- The complex generated by the simplices `τ ∪ {v}` for `τ ∈ L`; it is empty if `L` is. -/
def coneFaces (L : PreAbstractSimplicialComplex ι) (v : ι) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ τ ∈ L, σ ⊆ insert v τ}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hsub hne =>
    ⟨hne, hσ.2.imp fun _ h => ⟨h.1, hsub.trans h.2⟩⟩⟩

/-- Membership in `coneFaces`. -/
theorem mem_coneFaces {σ : Finset ι} :
    σ ∈ coneFaces L v ↔ σ.Nonempty ∧ ∃ τ ∈ L, σ ⊆ insert v τ := Iff.rfl

/-- The complex `coneFaces ⊥ v` is `⊥`. -/
theorem coneFaces_bot : coneFaces (⊥ : PreAbstractSimplicialComplex ι) v = ⊥ :=
  eq_bot_iff.2 fun _ hσ => let ⟨_, _, h, _⟩ := hσ; h

/-- Attaching a simplex `t` to `L` attaches the simplex `t ∪ {v}` to `coneFaces L v`. -/
theorem coneFaces_sup_simplex {t : Finset ι} (ht : t.Nonempty) :
    coneFaces (L ⊔ simplex t) v = coneFaces L v ⊔ simplex (insert v t) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_sup, mem_simplex, mem_coneFaces, mem_coneFaces, ← and_or_left]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨τ, hτ | hτ, h⟩
    · exact Or.inl ⟨τ, hτ, h⟩
    · exact Or.inr (h.trans (Finset.insert_subset_insert _ (mem_simplex.1 hτ).2))
  · rintro (⟨τ, hτ, h⟩ | h)
    · exact ⟨τ, Or.inl hτ, h⟩
    · exact ⟨t, Or.inr (mem_simplex.2 ⟨ht, Finset.Subset.rfl⟩), h⟩

/-- **Attaching a cone to a shellable complex.** Let `L` be shellable of dimension `d` and let `D`
be shellable of dimension `d + 1`, both without the vertex `v`. If `D = ⊥` or `L ⊆ D`, then the
union of `D` and the cone over `L` with apex `v` is shellable of dimension `d + 1`. -/
theorem isShellable_sup_coneFaces (hD : D.IsShellable (d + 1)) (hL : L.IsShellable d)
    (hvD : ∀ σ ∈ D, v ∉ σ) (hvL : ∀ σ ∈ L, v ∉ σ) (hLD : D = ⊥ ∨ L ≤ D) :
    (D ⊔ coneFaces L v).IsShellable (d + 1) := by
  revert hvL hLD
  refine IsShellable.induction (motive := fun L => (∀ σ ∈ L, v ∉ σ) → (D = ⊥ ∨ L ≤ D) →
    (D ⊔ coneFaces L v).IsShellable (d + 1)) ?_ ?_ hL
  · intro _ _
    rwa [coneFaces_bot, sup_bot_eq]
  · intro L t _ ih ht hne hL' hvL hLD
    have htne : t.Nonempty := Finset.card_pos.1 (ht ▸ Nat.succ_pos d)
    have htmem : t ∈ L ⊔ simplex t := Or.inr (mem_simplex.2 ⟨htne, Finset.Subset.rfl⟩)
    have hvt : v ∉ t := hvL t htmem
    have hins : ∀ x ∈ t, (insert v t).erase x = insert v (t.erase x) := fun x hx =>
      Finset.erase_insert_of_ne fun e => hvt (e ▸ hx)
    -- if `L` is not empty, a facet of the boundary of `t` is in `L` or empty
    have hcone : ∀ x ∈ t, (∃ τ ∈ L, t.erase x ⊆ τ) →
        (insert v t).erase x ∈ D ⊔ coneFaces L v := fun x hx ⟨τ, hτ, h⟩ => by
      rw [hins x hx]
      exact Or.inr ⟨Finset.insert_nonempty _ _, τ, hτ, Finset.insert_subset_insert v h⟩
    have hcone' : (∃ τ, τ ∈ L) →
        ∃ x ∈ t, (insert v t).erase x ∈ D ⊔ coneFaces L v := fun ⟨τ, hτ⟩ => by
      obtain ⟨x, hx, h | h⟩ := hne fun h => (h ▸ hτ : τ ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim
      · exact ⟨x, hx, hcone x hx ⟨τ, hτ, h ▸ Finset.empty_subset _⟩⟩
      · exact ⟨x, hx, hcone x hx ⟨_, h, Finset.Subset.rfl⟩⟩
    have htD : (∃ σ, σ ∈ D) → t ∈ D := fun ⟨σ, hσ⟩ =>
      (hLD.resolve_left fun h => (h ▸ hσ : σ ∈ (⊥ : PreAbstractSimplicialComplex ι)).elim) htmem
    rw [coneFaces_sup_simplex htne, ← sup_assoc]
    refine isShellable_sup_simplex (ih (fun σ hσ => hvL σ (Or.inl hσ))
      (hLD.imp_right le_sup_left.trans)) (by rw [Finset.card_insert_of_notMem hvt, ht])
      (fun h => ?_) ?_
    · obtain ⟨σ, hσ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 h)
      rcases hσ with hσ | ⟨-, τ, hτ, -⟩
      · refine ⟨v, Finset.mem_insert_self _ _, Or.inr ?_⟩
        rw [Finset.erase_insert hvt]
        exact Or.inl (htD ⟨σ, hσ⟩)
      · obtain ⟨x, hx, h⟩ := hcone' ⟨τ, hτ⟩
        exact ⟨x, Finset.mem_insert_of_mem hx, Or.inr h⟩
    · rintro σ (hσ | ⟨hσne, τ, hτ, hστ⟩) hσs
      · refine ⟨v, Finset.mem_insert_self _ _, ?_⟩
        rw [Finset.erase_insert hvt]
        exact ⟨(Finset.subset_insert_iff_of_notMem (hvD σ hσ)).1 hσs, Or.inl (htD ⟨σ, hσ⟩)⟩
      · rcases (σ.erase v).eq_empty_or_nonempty with he | he
        · obtain ⟨x, hx, h⟩ := hcone' ⟨τ, hτ⟩
          refine ⟨x, Finset.mem_insert_of_mem hx, fun y hy => ?_, h⟩
          have hyv : y = v := by
            by_contra hyv
            exact Finset.notMem_empty y (he ▸ Finset.mem_erase.2 ⟨hyv, hy⟩)
          rw [hins x hx, hyv]
          exact Finset.mem_insert_self _ _
        · obtain ⟨x, hx, hsub, h⟩ := hL' (σ.erase v)
            ((L.isRelLowerSet_faces hτ).2 (Finset.subset_insert_iff.1 hστ) he)
            (Finset.subset_insert_iff.1 hσs)
          refine ⟨x, Finset.mem_insert_of_mem hx, ?_, hcone x hx ⟨_, h, Finset.Subset.rfl⟩⟩
          rw [hins x hx]
          exact Finset.subset_insert_iff.2 hsub

/-- A complex in which the link of the vertex `v` is not `⊥` is the union of the deletion of `v` and
the cone over the link. -/
theorem deletion_sup_coneFaces_link (h : link K {v} ≠ ⊥) :
    deletion K {v} ⊔ coneFaces (link K {v}) v = K := by
  refine le_antisymm (sup_le deletion_le ?_) fun σ hσ => ?_
  · rintro σ ⟨hne, τ, hτ, hsub⟩
    refine (K.isRelLowerSet_faces (mem_link_nonempty.1 hτ).2.2).2 ?_ hne
    rwa [Finset.union_comm, ← Finset.insert_eq]
  · by_cases hvσ : v ∈ σ
    · refine Or.inr ⟨⟨v, hvσ⟩, ?_⟩
      rcases (σ.erase v).eq_empty_or_nonempty with he | he
      · obtain ⟨τ, hτ, -⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.2 h)
        refine ⟨τ, hτ, ?_⟩
        rw [← Finset.insert_erase hvσ, he]
        exact Finset.insert_subset_insert v (Finset.empty_subset τ)
      · exact ⟨_, erase_mem_link_singleton hσ hvσ he, (Finset.insert_erase hvσ).ge⟩
    · exact Or.inl (mem_deletion.2 ⟨hσ, fun h => hvσ (Finset.singleton_subset_iff.1 h)⟩)

omit [DecidableEq ι] in
/-- **Vertex-decomposable complexes are shellable.** A shelling of `K ∖ {v}`, followed by the cones
with apex `v` over the facets of a shelling of the link of `v`, is a shelling of `K`. If `K` is a
cone with apex `v`, only the second part is needed. -/
theorem IsVertexDecomposable.isShellable (h : IsVertexDecomposable K) (hd : K.IsPure d) :
    K.IsShellable d := by
  classical
  induction h using IsVertexDecomposable.induction generalizing d with
  | bot => exact isShellable_bot d
  | step K v _ hv _ hdel ih₁ ih₂ =>
    have hvD : ∀ σ ∈ deletion K {v}, v ∉ σ := fun σ hσ hvσ =>
      (mem_deletion.1 hσ).2 (Finset.singleton_subset_iff.2 hvσ)
    have hvL : ∀ σ ∈ link K {v}, v ∉ σ := fun σ hσ hvσ =>
      Finset.disjoint_singleton_right.1 (mem_link_nonempty.1 hσ).2.1 hvσ
    rcases d with _ | d
    · -- `K` consists of points
      have hcard : ∀ σ ∈ K, σ.card = 1 := fun σ hσ =>
        le_antisymm (hd.card_le hσ) (Finset.card_pos.2 (K.isRelLowerSet_faces hσ).1)
      have hD : (deletion K {v}).IsPure 0 := isPure_iff.2 fun σ hσ =>
        ⟨σ, hσ, Finset.Subset.rfl, hcard σ (deletion_le hσ)⟩
      have hK : deletion K {v} ⊔ simplex {v} = K := by
        refine le_antisymm (sup_le deletion_le (simplex_le_iff.2 fun _ => hv)) fun σ hσ => ?_
        obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (hcard σ hσ)
        by_cases hwv : w = v
        · exact Or.inr (hwv ▸ mem_simplex.2 ⟨Finset.singleton_nonempty _, Finset.Subset.rfl⟩)
        · refine Or.inl (mem_deletion.2 ⟨hσ, fun h => hwv ?_⟩)
          exact (Finset.mem_singleton.1 (Finset.singleton_subset_iff.1 h)).symm
      rw [← hK]
      refine isShellable_sup_simplex (ih₂ hD) (Finset.card_singleton v)
        (fun _ => ⟨v, Finset.mem_singleton_self v, Or.inl (Finset.erase_singleton v)⟩)
        fun σ hσ hsub => ?_
      obtain ⟨w, hw⟩ := (K.isRelLowerSet_faces (deletion_le hσ)).1
      exact absurd (Finset.mem_singleton.1 (hsub hw) ▸ hw) (hvD σ hσ)
    · have hL : (link K {v}).IsPure d := by simpa using hd.link (σ := {v})
      have hLne : link K {v} ≠ ⊥ := fun h => by
        have := (hd.link_eq_bot_iff hv).1 h
        simp at this
      by_cases hD : (deletion K {v}).IsPure (d + 1)
      · rw [← deletion_sup_coneFaces_link hLne]
        exact isShellable_sup_coneFaces (ih₂ hD) (ih₁ hL) hvD hvL
          (Or.inr (link_le_deletion_of_nonempty (Finset.singleton_nonempty v)))
      · -- every facet contains `v`, so `K` is a cone
        obtain ⟨e, he⟩ := hdel.exists_isPure
        have hfacet : ∀ τ ∈ K, τ.card = d + 1 + 1 → v ∈ τ := fun τ hτ hcard => by
          by_contra hvτ
          have hτD : τ ∈ deletion K {v} :=
            mem_deletion.2 ⟨hτ, fun h => hvτ (Finset.singleton_subset_iff.1 h)⟩
          obtain ⟨ω, hω, -, hωcard⟩ := he.exists_coface hτD
          have h₁ := he.card_le hτD
          have h₂ := hd.card_le (deletion_le hω)
          have hed : e = d + 1 := by omega
          exact hD (hed ▸ he)
        have hcone : deletion K {v} ≤ coneFaces (link K {v}) v := fun σ hσ => by
          obtain ⟨τ, hτ, hστ, hcard⟩ := hd.exists_coface (deletion_le hσ)
          have hvτ := hfacet τ hτ hcard
          refine ⟨(K.isRelLowerSet_faces (deletion_le hσ)).1, τ.erase v,
            erase_mem_link_singleton hτ hvτ (Finset.card_pos.1 ?_), ?_⟩
          · rw [Finset.card_erase_of_mem hvτ, hcard]
            omega
          · rwa [Finset.insert_erase hvτ]
        have hK := deletion_sup_coneFaces_link hLne
        rw [sup_eq_right.2 hcone, ← bot_sup_eq (coneFaces _ _)] at hK
        rw [← hK]
        exact isShellable_sup_coneFaces
          (isShellable_bot _) (ih₁ hL) (fun _ h => h.elim) hvL (Or.inl rfl)

end Shellable

/-! ### Shellable complexes are constructible -/

section Constructible

variable [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The union of the facets `s ∖ {x}`, for `x ∈ R`, of the boundary of the simplex `s`. -/
def facetUnion (s R : Finset ι) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ∃ x ∈ R, σ ⊆ s.erase x}
  isRelLowerSet_faces := fun _ hσ => ⟨hσ.1, fun _ hsub hne =>
    ⟨hne, hσ.2.imp fun _ h => ⟨h.1, hsub.trans h.2⟩⟩⟩

/-- Membership in `facetUnion`. -/
theorem mem_facetUnion {s R σ : Finset ι} :
    σ ∈ facetUnion s R ↔ σ.Nonempty ∧ ∃ x ∈ R, σ ⊆ s.erase x := Iff.rfl

/-- **Nonempty unions of facets of the boundary of a simplex are constructible.** -/
theorem isConstructible_facetUnion {s R : Finset ι} {n : ℕ} (hs : s.card = n + 1) (hR : R ⊆ s)
    (hne : R.Nonempty) : IsConstructible (facetUnion s R) n := by
  induction hne using Finset.Nonempty.cons_induction generalizing s n with
  | singleton x =>
    have hx := Finset.singleton_subset_iff.1 hR
    have h : facetUnion s {x} = simplex (s.erase x) :=
      SetLike.ext fun σ => by simp [mem_facetUnion]
    rw [h]
    exact .of_simplex (by rw [Finset.card_erase_of_mem hx, hs, Nat.add_sub_cancel])
  | cons x R hx hne ih =>
    rw [Finset.cons_eq_insert, Finset.insert_subset_iff] at hR
    have hcard : (s.erase x).card = n := by
      rw [Finset.card_erase_of_mem hR.1, hs, Nat.add_sub_cancel]
    have hsub : R ⊆ s.erase x := fun y hy => Finset.mem_erase.2 ⟨fun e => hx (e ▸ hy), hR.2 hy⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (hcard ▸ (Finset.card_pos.2 (hne.mono hsub)).ne')
    have h₁ : facetUnion s (Finset.cons x R hx) = facetUnion s R ⊔ simplex (s.erase x) := by
      refine SetLike.ext fun σ => ?_
      rw [mem_sup, mem_simplex, mem_facetUnion, mem_facetUnion, ← and_or_left,
        Finset.cons_eq_insert, Finset.exists_mem_insert, or_comm]
    have h₂ : facetUnion s R ⊓ simplex (s.erase x) = facetUnion (s.erase x) R := by
      refine SetLike.ext fun σ => ?_
      rw [mem_inf, mem_simplex, mem_facetUnion, mem_facetUnion]
      constructor
      · rintro ⟨⟨hσ, y, hy, h⟩, -, h'⟩
        exact ⟨hσ, y, hy, fun z hz => Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase (h hz), h' hz⟩⟩
      · rintro ⟨hσ, y, hy, h⟩
        exact ⟨⟨hσ, y, hy, h.trans (Finset.erase_subset_erase y (Finset.erase_subset x s))⟩, hσ,
          h.trans (Finset.erase_subset _ _)⟩
    rw [h₁]
    exact .sup (ih hs hR.2) (.of_simplex hcard) (h₂ ▸ ih hcard hsub)

omit [DecidableEq ι] in
/-- **Shellable complexes are constructible.** -/
theorem IsShellable.isConstructible (h : K.IsShellable d) (hK : K ≠ ⊥) :
    IsConstructible K (d + 1) := by
  classical
  refine (IsShellable.induction (motive := fun K => K = ⊥ ∨ IsConstructible K (d + 1))
    (Or.inl rfl) (fun K s _ ih hs hne hK' => Or.inr ?_) h).resolve_left hK
  rcases ih with rfl | ih
  · rw [bot_sup_eq]
    exact .of_simplex hs
  · have hinf : K ⊓ simplex s = facetUnion s (s.filter fun x => s.erase x = ∅ ∨ s.erase x ∈ K) := by
      refine SetLike.ext fun σ => ?_
      rw [mem_inf, mem_simplex, mem_facetUnion]
      constructor
      · rintro ⟨hσ, hσne, hσs⟩
        obtain ⟨x, hx, hsub, h⟩ := hK' σ hσ hσs
        exact ⟨hσne, x, Finset.mem_filter.2 ⟨hx, Or.inr h⟩, hsub⟩
      · rintro ⟨hσne, x, hx, hsub⟩
        have h := (Finset.mem_filter.1 hx).2.resolve_left (hσne.mono hsub).ne_empty
        exact ⟨(K.isRelLowerSet_faces h).2 hsub hσne, hσne, hsub.trans (Finset.erase_subset _ _)⟩
    obtain ⟨x, hx, h⟩ := hne ih.ne_bot
    refine .sup ih (.of_simplex hs) (hinf ▸ isConstructible_facetUnion hs (Finset.filter_subset _ _)
      ⟨x, Finset.mem_filter.2 ⟨hx, h⟩⟩)

end Constructible

end TopComb
