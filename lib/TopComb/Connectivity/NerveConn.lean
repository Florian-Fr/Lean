module

public import TopComb.Connectivity.GlueComplex
public import TopComb.Nerve.Polyhedron
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# A connectivity nerve theorem by gluing

Let `X i`, `i ∈ S`, be finitely many subcomplexes (precomplexes on `α`), and let `anti` be a
partial pairing of the indices ("antipodal" indices; each index has at most one partner, and
antipodal subcomplexes are disjoint). Call a set of indices *admissible* if it contains no
antipodal pair. Suppose that for every admissible nonempty `J ⊆ S` with `|J| ≤ c + 1` the
intersection `⋂ i ∈ J, X i` is `(c - |J|)`-connected (`IsConnBelow (c + 1 - |J|)`), and that
`S` has an index without partner in `S` or at least `c + 1` antipodal pairs. Then `⋃ i ∈ S, X i`
is `(c - 1)`-connected (`TopComb.isConnBelow_poly_biSup_of_antiRel`).

This is the case of A. Björner's connectivity nerve theorem (*Nerves, fibers and homotopy groups*,
J. Combin. Theory Ser. A 102 (2003), Theorem 6; *Topological methods*, Theorem 10.6 (ii)) in which
the nerve contains the full `c`-skeleton of the join of a simplex (the unpaired indices) with the
boundary of a cross-polytope (the antipodal pairs): such a nerve is `(c - 1)`-connected. Every
application of Björner's theorem in arXiv:2210.11316 (Lemma 12, and through it Meshulam's theorem
and Kahle's Lemma 4.2, covers by closed vertex stars) is of this form. The proof is an induction
on the number of subcomplexes with the gluing lemma `TopComb.isConnBelow_poly_sup`: an unpaired
subcomplex plays the role of a cone point of the nerve, and an antipodal pair that of a
suspension. With no antipodal pairs and the full simplex as ambient complex, this is
`TopComb.isConnBelow_poly_biSup` (`Connectivity/GlueCover.lean`).

* `TopComb.NerveConn.mem_biInf_finset`, `TopComb.NerveConn.mem_biSup_finset`: faces of finite
  intersections and unions of precomplexes, for index types in any universe.
* `TopComb.NerveConn.AntiRel`: the axioms of a partial pairing; `TopComb.NerveConn.Adm`:
  admissible index sets.
* `TopComb.isConnBelow_poly_biSup_of_antiRel`: the theorem.
-/

@[expose] public section

noncomputable section

open TopologicalSpace AbstractSimplicialComplex

namespace TopComb

namespace NerveConn

section Lattice

variable {α ι : Type*}

/-- A face of `⨅ i ∈ J, X i` is a nonempty set that is a face of every `X i`, `i ∈ J`. -/
theorem mem_biInf_finset {X : ι → PreAbstractSimplicialComplex α} {J : Finset ι}
    {σ : Finset α} : σ ∈ (⨅ i ∈ J, X i) ↔ σ.Nonempty ∧ ∀ i ∈ J, σ ∈ X i := by
  constructor
  · intro h
    exact ⟨((⨅ i ∈ J, X i).isRelLowerSet_faces h).1, fun i hi => (iInf₂_le i hi : _ ≤ X i) h⟩
  · rintro ⟨hne, h⟩
    have hle : PreAbstractSimplicialComplex.simplex σ ≤ ⨅ i ∈ J, X i :=
      le_iInf₂ fun i hi => fun τ hτ => ((X i).isRelLowerSet_faces (h i hi)).2
        (PreAbstractSimplicialComplex.mem_simplex.1 hτ).2
        (PreAbstractSimplicialComplex.mem_simplex.1 hτ).1
    exact hle (PreAbstractSimplicialComplex.mem_simplex.2 ⟨hne, subset_rfl⟩)

/-- A face of `⨆ i ∈ S, X i` is a face of some `X i`, `i ∈ S`. -/
theorem mem_biSup_finset {X : ι → PreAbstractSimplicialComplex α} {S : Finset ι}
    {σ : Finset α} : σ ∈ (⨆ i ∈ S, X i) ↔ ∃ i ∈ S, σ ∈ X i := by
  rw [mem_iSup_iff]
  simp only [mem_iSup_iff, exists_prop]

private theorem mem_inf_iff {A B : PreAbstractSimplicialComplex α} {σ : Finset α} :
    σ ∈ A ⊓ B ↔ σ ∈ A ∧ σ ∈ B :=
  Iff.rfl

private theorem mem_sup_iff' {A B : PreAbstractSimplicialComplex α} {σ : Finset α} :
    σ ∈ A ⊔ B ↔ σ ∈ A ∨ σ ∈ B :=
  Iff.rfl

private theorem biInf_singleton (X : ι → PreAbstractSimplicialComplex α) (i : ι) :
    (⨅ j ∈ ({i} : Finset ι), X j) = X i := by
  refine SetLike.ext fun σ => ?_
  rw [mem_biInf_finset]
  simp only [Finset.mem_singleton, forall_eq]
  exact ⟨fun h => h.2, fun h => ⟨((X i).isRelLowerSet_faces h).1, h⟩⟩

private theorem biSup_singleton (X : ι → PreAbstractSimplicialComplex α) (i : ι) :
    (⨆ j ∈ ({i} : Finset ι), X j) = X i := by
  refine SetLike.ext fun σ => ?_
  rw [mem_biSup_finset]
  simp

/-- A partial pairing of indices: symmetric, irreflexive, and every index has at most one
partner. -/
structure AntiRel (anti : ι → ι → Prop) : Prop where
  symm : ∀ i j, anti i j → anti j i
  irrefl : ∀ i, ¬ anti i i
  unique : ∀ i j j', anti i j → anti i j' → j = j'

/-- An admissible set of indices contains no antipodal pair. -/
def Adm (anti : ι → ι → Prop) (J : Finset ι) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ¬ anti i j

theorem Adm.mono {anti : ι → ι → Prop} {J J' : Finset ι} (h : Adm anti J) (hJ : J' ⊆ J) :
    Adm anti J' :=
  fun i hi j hj => h i (hJ hi) j (hJ hj)

/-- A nonempty precomplex has a nonempty polyhedron. -/
theorem nonempty_poly_of_mem {P : PreAbstractSimplicialComplex α} {σ : Finset α} (hσ : σ ∈ P) :
    Nonempty (Nerve.Poly P) := by
  obtain ⟨x, hx⟩ := (P.isRelLowerSet_faces hσ).1
  have hx' : ({x} : Finset α) ∈ P :=
    (P.isRelLowerSet_faces hσ).2 (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty x)
  refine ⟨⟨(⊤ : AbstractSimplicialComplex α).vertex x, ?_⟩⟩
  rw [mem_poly, support_vertex]
  exact hx'

end Lattice

variable {α : Type} {ι : Type*} [DecidableEq ι] {anti : ι → ι → Prop} [DecidableRel anti]

/-- **One gluing step.** If `⋃ i ∈ S ∖ {y}, X i` and `X y` are `m`-connected and the intersection
`⋃ i, X i ∩ X y` (over the `i ∈ S ∖ {y}` not antipodal to `y`) is `(m - 1)`-connected, then
`⋃ i ∈ S, X i` is `m`-connected. -/
theorem isConnBelow_poly_biSup_step
    (X : ι → PreAbstractSimplicialComplex α) (hX : ∀ i j, anti i j → X i ⊓ X j = ⊥)
    {S : Finset ι} {y : ι} (hy : y ∈ S) {m : ℕ}
    (h₁ : IsConnBelow (m + 1) (Nerve.Poly (⨆ i ∈ S.erase y, X i)))
    (h₂ : IsConnBelow (m + 1) (Nerve.Poly (X y)))
    (h₃ : IsConnBelow m
      (Nerve.Poly (⨆ i ∈ (S.erase y).filter (fun i => ¬ anti y i), X i ⊓ X y))) :
    IsConnBelow (m + 1) (Nerve.Poly (⨆ i ∈ S, X i)) := by
  have e₁ : (⨆ i ∈ S.erase y, X i) ⊔ X y = ⨆ i ∈ S, X i := by
    refine SetLike.ext fun σ => ?_
    rw [mem_sup_iff', mem_biSup_finset, mem_biSup_finset]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Finset.mem_of_mem_erase hi, h⟩
      · exact ⟨y, hy, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hiy : i = y
      · exact Or.inr (hiy ▸ h)
      · exact Or.inl ⟨i, Finset.mem_erase.2 ⟨hiy, hi⟩, h⟩
  have e₂ : (⨆ i ∈ S.erase y, X i) ⊓ X y =
      ⨆ i ∈ (S.erase y).filter (fun i => ¬ anti y i), X i ⊓ X y := by
    refine SetLike.ext fun σ => ?_
    rw [mem_inf_iff, mem_biSup_finset, mem_biSup_finset]
    constructor
    · rintro ⟨⟨i, hi, h⟩, hσ⟩
      refine ⟨i, Finset.mem_filter.2 ⟨hi, fun hyi => ?_⟩, h, hσ⟩
      have : σ ∈ X y ⊓ X i := ⟨hσ, h⟩
      rw [hX y i hyi] at this
      exact this
    · rintro ⟨i, hi, h, hσ⟩
      exact ⟨⟨i, (Finset.mem_filter.1 hi).1, h⟩, hσ⟩
  rw [← e₁]
  exact isConnBelow_poly_sup ⊤ h₁ h₂ (e₂ ▸ h₃)

end NerveConn

open NerveConn

variable {α : Type} {ι : Type*} [DecidableEq ι] {anti : ι → ι → Prop} [DecidableRel anti]

/-- **Connectivity nerve theorem, gluing form.** Let `X i`, `i ∈ S`, be precomplexes, and `anti`
a partial pairing of the indices with antipodal precomplexes disjoint. Suppose that every
nonempty admissible `J ⊆ S` with `|J| ≤ c + 1` has `(c - |J|)`-connected intersection
`⋂ i ∈ J, X i`, and that `S` contains an index without partner in `S`, or `|S| ≥ 2c + 2`. Then
`⋃ i ∈ S, X i` is `(c - 1)`-connected. This is Björner's connectivity nerve theorem (Theorem 13
of arXiv:2210.11316) for covers whose nerve contains the `c`-skeleton of the join of a simplex
with the boundary of a cross-polytope. With no antipodal pairs this is
`TopComb.isConnBelow_poly_biSup` for the full simplex. -/
theorem isConnBelow_poly_biSup_of_antiRel (ha : AntiRel anti)
    (X : ι → PreAbstractSimplicialComplex α) (hX : ∀ i j, anti i j → X i ⊓ X j = ⊥)
    (c : ℕ) (S : Finset ι) (hS : (∃ i ∈ S, ∀ j ∈ S, ¬ anti i j) ∨ 2 * c + 2 ≤ S.card)
    (hint : ∀ J ⊆ S, J.Nonempty → J.card ≤ c + 1 → Adm anti J →
      IsConnBelow (c + 1 - J.card) (Nerve.Poly (⨅ i ∈ J, X i))) :
    IsConnBelow c (Nerve.Poly (⨆ i ∈ S, X i)) := by
  suffices H : ∀ n, ∀ (X : ι → PreAbstractSimplicialComplex α),
      (∀ i j, anti i j → X i ⊓ X j = ⊥) → ∀ (c : ℕ) (S : Finset ι), S.card = n →
      ((∃ i ∈ S, ∀ j ∈ S, ¬ anti i j) ∨ 2 * c + 2 ≤ S.card) →
      (∀ J ⊆ S, J.Nonempty → J.card ≤ c + 1 → Adm anti J →
        IsConnBelow (c + 1 - J.card) (Nerve.Poly (⨅ i ∈ J, X i))) →
      IsConnBelow c (Nerve.Poly (⨆ i ∈ S, X i)) from H _ X hX c S rfl hS hint
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro X hX c S hn hS hint
  -- a single subcomplex
  have hsingle : ∀ i ∈ S, IsConnBelow c (Nerve.Poly (X i)) := by
    intro i hi
    have h := hint {i} (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
      (by simp) (fun a haJ b hbJ => by
        rw [Finset.mem_singleton] at haJ hbJ
        subst haJ hbJ
        exact ha.irrefl _)
    rw [biInf_singleton, Finset.card_singleton, Nat.add_sub_cancel] at h
    exact h
  have hSne : S.Nonempty := by
    rcases hS with ⟨i, hi, -⟩ | hcard
    · exact ⟨i, hi⟩
    · exact Finset.card_pos.1 (by omega)
  cases c with
  | zero =>
    obtain ⟨i, hi⟩ := hSne
    obtain ⟨⟨x, hx⟩⟩ := (isConnBelow_zero _).1 (hsingle i hi)
    exact (isConnBelow_zero _).2 ⟨⟨x, (le_iSup₂ (f := fun j (_ : j ∈ S) => X j) i hi) hx⟩⟩
  | succ m =>
  -- the intersections with `X y`, for gluing `X y` last
  have hint' : ∀ y ∈ S, ∀ J ⊆ (S.erase y).filter (fun i => ¬ anti y i), J.Nonempty →
      J.card ≤ m + 1 → Adm anti J →
      IsConnBelow (m + 1 - J.card) (Nerve.Poly (⨅ i ∈ J, X i ⊓ X y)) := by
    intro y hy J hJ hJne hJc hJa
    have hyJ : y ∉ J := fun h => (Finset.mem_erase.1 (Finset.mem_filter.1 (hJ h)).1).1 rfl
    have heq : (⨅ i ∈ J, X i ⊓ X y) = ⨅ i ∈ insert y J, X i := by
      refine SetLike.ext fun σ => ?_
      rw [mem_biInf_finset, mem_biInf_finset]
      simp only [mem_inf_iff, Finset.mem_insert, forall_eq_or_imp]
      constructor
      · rintro ⟨hne, h⟩
        obtain ⟨j, hj⟩ := hJne
        exact ⟨hne, (h j hj).2, fun i hi => (h i hi).1⟩
      · rintro ⟨hne, hy', h⟩
        exact ⟨hne, fun i hi => ⟨h i hi, hy'⟩⟩
    have hadm : Adm anti (insert y J) := by
      intro a haJ b hbJ
      have hJy : ∀ j ∈ J, ¬ anti y j := fun j hj => (Finset.mem_filter.1 (hJ hj)).2
      rw [Finset.mem_insert] at haJ hbJ
      rcases haJ with rfl | haJ <;> rcases hbJ with rfl | hbJ
      · exact ha.irrefl _
      · exact hJy _ hbJ
      · exact fun h => hJy _ haJ (ha.symm _ _ h)
      · exact hJa _ haJ _ hbJ
    have h := hint (insert y J)
      (Finset.insert_subset hy (hJ.trans ((Finset.filter_subset _ _).trans
        (Finset.erase_subset _ _))))
      (Finset.insert_nonempty y J) (by rw [Finset.card_insert_of_notMem hyJ]; omega) hadm
    rw [heq]
    rw [Finset.card_insert_of_notMem hyJ] at h
    have e : m + 1 + 1 - (J.card + 1) = m + 1 - J.card := by omega
    rw [e] at h
    exact h
  have hX' : ∀ y, ∀ i j, anti i j → (X i ⊓ X y) ⊓ (X j ⊓ X y) = ⊥ := by
    intro y i j hij
    exact le_bot_iff.1 ((inf_le_inf inf_le_left inf_le_left).trans (hX i j hij).le)
  have hcard_lt : ∀ y ∈ S, ((S.erase y).filter (fun i => ¬ anti y i)).card < n := by
    intro y hy
    rw [← hn]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) (Finset.card_erase_lt_of_mem hy)
  by_cases hA : ∃ i ∈ S, ∀ j ∈ S, ¬ anti i j
  · obtain ⟨i₀, hi₀, hi₀'⟩ := hA
    by_cases hS1 : ∃ y ∈ S, y ≠ i₀
    · obtain ⟨y, hy, hyi⟩ := hS1
      refine isConnBelow_poly_biSup_step X hX hy ?_ (hsingle y hy) ?_
      · refine ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hy) X hX (m + 1) _ rfl
          (Or.inl ⟨i₀, Finset.mem_erase.2 ⟨hyi.symm, hi₀⟩,
            fun j hj => hi₀' j (Finset.mem_of_mem_erase hj)⟩) fun J hJ => ?_
        exact hint J (hJ.trans (Finset.erase_subset _ _))
      · refine ih _ (hcard_lt y hy) (fun i => X i ⊓ X y) (hX' y) m _ rfl
          (Or.inl ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyi.symm, hi₀⟩,
            fun h => hi₀' y hy (ha.symm y i₀ h)⟩,
            fun j hj => hi₀' j (Finset.mem_of_mem_erase (Finset.mem_filter.1 hj).1)⟩)
          (hint' y hy)
    · push Not at hS1
      have : S = {i₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi₀, hS1⟩
      subst this
      rw [biSup_singleton]
      exact hsingle i₀ hi₀
  · push Not at hA
    have hcard : 2 * (m + 1) + 2 ≤ S.card := hS.resolve_left (by
      push Not
      exact hA)
    obtain ⟨y, hy⟩ := hSne
    obtain ⟨y', hy', hyy'⟩ := hA y hy
    have hy'y : anti y' y := ha.symm y y' hyy'
    refine isConnBelow_poly_biSup_step X hX hy' ?_ (hsingle y' hy') ?_
    · refine ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hy') X hX (m + 1) _ rfl
        (Or.inl ⟨y, Finset.mem_erase.2 ⟨fun h => ha.irrefl y (h ▸ hyy'), hy⟩,
          fun j hj hyj => (Finset.mem_erase.1 hj).1 (ha.unique y j y' hyj hyy')⟩) fun J hJ => ?_
      exact hint J (hJ.trans (Finset.erase_subset _ _))
    · refine ih _ (hcard_lt y' hy') (fun i => X i ⊓ X y') (hX' y') m _ rfl (Or.inr ?_)
        (hint' y' hy')
      have hsub : ((S.erase y').erase y) ⊆ (S.erase y').filter (fun i => ¬ anti y' i) := by
        intro i hi
        refine Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hi, fun h => ?_⟩
        exact (Finset.mem_erase.1 hi).1 (ha.unique y' i y h hy'y)
      have hyS : y ∈ S.erase y' := Finset.mem_erase.2 ⟨fun h => ha.irrefl y (h ▸ hyy'), hy⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hyS, Finset.card_erase_of_mem hy'] at h1
      omega

end TopComb
