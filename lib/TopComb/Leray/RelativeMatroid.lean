module

public import TopComb.Leray.Relative
public import TopComb.Leray.RelativeFacewise

/-!
# The relative topological colorful Helly theorem

Let `X` and `Y` be complexes on a finite set `V` and let `M` be a matroid on `V` whose independent
sets are faces of `X`. Suppose that the faces of the Alexander dual of `Y` are independent in `M`,
so that `Y^∨ ⊆ M ⊆ X`. Then some face `σ` of `X` has a complement of rank at most the relative Leray
number `L_Y(X)` (`TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber`). The face can be chosen in
`Y` or equal to `V` (`TopComb.Leray.IsRelativeLeray.exists_eRk_compl_le`).

* For the matroid of the partial transversals of a partition of `V` this gives a color class that
  is a face, if there are more than `L_Y(X)` classes
  (`TopComb.Leray.IsRelativeLeray.exists_colorClass_mem`).
* For `Y = 2^V` the condition on `Y` is empty, and the statements are those of G. Kalai and
  R. Meshulam on `d`-Leray complexes: `TopComb.Leray.exists_eRk_compl_le_lerayNumber` (compare
  `TopComb.Leray.IsLeray.exists_eRk_compl_le`) and
  `TopComb.Leray.IsLeray.exists_colorClass_mem_of_injOn` (compare
  `TopComb.Leray.IsLeray.exists_colorClass_mem`).

If the complement of a face `σ` of `X` is dependent in `M`, then `σ` is a face of `Y`, and the
homology of the link of `σ` vanishes in all degrees at least `L_Y(X)`. The theorem follows from the
face-wise criterion `TopComb.Leray.exists_indep_notMem_of_acyc_link`.

## References

* G. Kalai, R. Meshulam, *Relative Leray numbers via spectral sequences*, arXiv:2002.06630.
* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α] {K : Type*} [Field K]

/-- **The relative topological colorful Helly theorem** (Theorem 1.6 of arXiv:2002.06630, for a
bound `d` of the relative Leray number). Let `X` and `Y` be complexes on the finite ground set `V`
of a matroid `M`, and let `X` be `d`-Leray relative to `Y` over a field. If the faces of the
Alexander dual of `Y` are independent in `M` and the independent sets of `M` are faces of `X`, then
there is a face `σ` of `X` such that `V ∖ σ` has rank at most `d`, and `σ` can be chosen as a face
of `Y` or equal to `V`. -/
theorem IsRelativeLeray.exists_eRk_compl_le [Finite α] {d : ℕ} {V : Finset α}
    {X Y : Set (Finset α)} (hd : IsRelativeLeray K d V Y X) (hX : IsLowerSet X)
    (hXV : ∀ s ∈ X, s ⊆ V) (hY : IsLowerSet Y) (M : Matroid α) (hV : M.E = V)
    (hYM : ∀ s ∈ dualOn V Y, M.Indep s) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ σ ∈ X, (σ ∈ Y ∨ σ = V) ∧ M.eRk (M.E \ σ) ≤ d := by
  by_contra hcon
  push Not at hcon
  have hVX : V ∉ X := fun h => by
    have h1 := hcon V h (.inr rfl)
    rw [hV, Set.sdiff_self, Matroid.eRk_empty] at h1
    exact absurd h1 (by simp)
  obtain ⟨s, hs, hsX⟩ := exists_indep_notMem_of_acyc_link K hX M
    (fun s hs => by rw [hV]; exact coe_subset.2 (hXV s hs))
    (fun s hs h => hVX (by rw [hV, coe_inj] at h; rwa [← h]))
    (fun σ hσ hdep n hn => by
      have hσY : σ ∈ Y := by
        by_contra hσY
        refine hdep ?_
        rw [hV, ← coe_sdiff]
        refine hYM _ ⟨sdiff_subset, ?_⟩
        rwa [Finset.sdiff_sdiff_eq_self (hXV σ hσ)]
      have h1 := (hcon σ hσ (.inl hσY)).trans_le hn
      rw [Nat.cast_lt] at h1
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact (isRelativeLeray_iff_link hX hXV hY).1 hd σ hσY (d + i) (Nat.le_add_right d i))
  exact hsX (hM s hs)

/-- **The relative topological colorful Helly theorem** (Theorem 1.6 of arXiv:2002.06630). Let `X`
and `Y` be complexes on the finite ground set `V` of a matroid `M` such that `Y^∨ ⊆ M ⊆ X`, where
`Y^∨` is the Alexander dual of `Y` on `V`. Then there is a face `σ` of `X` such that the rank of
`V ∖ σ` is at most the relative Leray number `L_Y(X)` over a field. -/
theorem exists_eRk_compl_le_relativeLerayNumber (K : Type*) [Field K] [Finite α] {V : Finset α}
    {X Y : Set (Finset α)} (hX : IsLowerSet X) (hXV : ∀ s ∈ X, s ⊆ V) (hY : IsLowerSet Y)
    (M : Matroid α) (hV : M.E = V) (hYM : ∀ s ∈ dualOn V Y, M.Indep s)
    (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ σ ∈ X, M.eRk (M.E \ σ) ≤ relativeLerayNumber K V Y X := by
  obtain ⟨d, h1, hd⟩ := exists_relativeLerayNumber_eq K V Y X
  obtain ⟨σ, hσ, -, h⟩ := hd.exists_eRk_compl_le hX hXV hY M hV hYM hM
  exact ⟨σ, hσ, by rwa [h1]⟩

/-- **A color class that is a face, relative form.** Let `X` and `Y` be complexes on the finite set
`V`, and let `X` be `d`-Leray relative to `Y` over a field. Color `V` with at least `d + 1` colors.
If every set with at most one vertex of each color is a face of `X`, and every face of the Alexander
dual of `Y` has at most one vertex of each color, then all vertices of some color together form a
face of `X`. This is Theorem 1.6 of arXiv:2002.06630 for a partition matroid. -/
theorem IsRelativeLeray.exists_colorClass_mem [Finite α] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : ℕ} {V : Finset α} {X Y : Set (Finset α)} (hd : IsRelativeLeray K d V Y X)
    (hX : IsLowerSet X) (hXV : ∀ s ∈ X, s ⊆ V) (hY : IsLowerSet Y) (hκ : d < Fintype.card κ)
    (c : α → κ) (hYc : ∀ s ∈ dualOn V Y, Set.InjOn c s)
    (h : ∀ s ⊆ V, Set.InjOn c s → s ∈ X) :
    ∃ k, V.filter (fun a => c a = k) ∈ X := by
  let M : Matroid α := (Matroid.freeOn Set.univ).comapOn V c
  have hM : ∀ s : Finset α, M.Indep s ↔ s ⊆ V ∧ Set.InjOn c s := fun s => by
    simp only [M, Matroid.comapOn_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ, true_and,
      coe_subset, and_comm]
  obtain ⟨σ, hσ, -, hr⟩ := hd.exists_eRk_compl_le hX hXV hY M rfl
    (fun s hs => (hM s).2 ⟨hs.1, hYc s hs⟩) (fun s hs => h s ((hM s).1 hs).1 ((hM s).1 hs).2)
  -- a color that does not occur outside `σ`
  change (((Matroid.freeOn Set.univ).comap c).restrict V).eRk (V \ σ) ≤ d at hr
  rw [Matroid.restrict_eRk_eq _ Set.sdiff_subset, Matroid.eRk_comap,
    Matroid.eRk_freeOn (Set.subset_univ _)] at hr
  obtain ⟨k, hk⟩ : ∃ k, k ∉ c '' ((V : Set α) \ σ) := by
    by_contra hall
    push Not at hall
    rw [Set.eq_univ_of_forall hall, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Nat.cast_le] at hr
    omega
  refine ⟨k, hX (fun a ha => ?_) hσ⟩
  by_contra haσ
  exact hk ⟨a, ⟨(mem_filter.1 ha).1, haσ⟩, (mem_filter.1 ha).2⟩

/-! ### Leray complexes -/

/-- **The Kalai–Meshulam theorem** (Theorem 1.4 of arXiv:2002.06630; G. Kalai, R. Meshulam, *A
topological colorful Helly theorem* (2005)) as the case `Y = 2^V` of
`TopComb.Leray.exists_eRk_compl_le_relativeLerayNumber`: if the independent sets of a matroid `M` on
a finite set are faces of the complex `X`, then there is a face `σ` of `X` whose complement in the
ground set has rank at most the Leray number of `X` over a field. For a bound of the Leray number
and faces outside the ground set see `TopComb.Leray.IsLeray.exists_eRk_compl_le`. -/
theorem exists_eRk_compl_le_lerayNumber (K : Type*) [Field K] [Finite α] {X : Set (Finset α)}
    (hX : IsLowerSet X) (M : Matroid α) (hM : ∀ s : Finset α, M.Indep s → s ∈ X) :
    ∃ σ ∈ X, M.eRk (M.E \ σ) ≤ lerayNumber K X := by
  obtain ⟨V, hV⟩ : ∃ V : Finset α, M.E = V := ⟨M.E.toFinite.toFinset, by simp⟩
  obtain ⟨σ, hσ, h⟩ := exists_eRk_compl_le_relativeLerayNumber K
    (X := induced X V) (Y := {σ | σ ⊆ V}) (isLowerSet_induced hX V) (fun _ hs => hs.2)
    (fun _ _ hts hs => hts.trans hs) M hV
    (fun _ hs => absurd sdiff_subset (mem_dualOn.1 hs).2)
    (fun s hs => ⟨hM s hs, by rw [← coe_subset, ← hV]; exact hs.subset_ground⟩)
  rw [relativeLerayNumber_powerset (X := induced X V) fun _ hs => hs.2] at h
  exact ⟨σ, hσ.1, h.trans (lerayNumber_induced_le X V)⟩

/-- **The topological colorful Helly theorem** (Theorem 1.3 of arXiv:2002.06630; G. Kalai, R.
Meshulam, *A topological colorful Helly theorem* (2005)) as the case `Y = 2^V` of
`TopComb.Leray.IsRelativeLeray.exists_colorClass_mem`: if the finite set `V` is colored with at
least `d + 1` colors and the `d`-Leray complex `X` on `V` contains the join of the color classes,
then some color class is a face of `X`. -/
theorem IsLeray.exists_colorClass_mem_of_injOn [Finite α] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : ℕ} {V : Finset α} {X : Set (Finset α)} (hd : IsLeray K d X) (hX : IsLowerSet X)
    (hXV : ∀ s ∈ X, s ⊆ V) (hκ : d < Fintype.card κ) (c : α → κ)
    (h : ∀ s ⊆ V, Set.InjOn c s → s ∈ X) :
    ∃ k, V.filter (fun a => c a = k) ∈ X :=
  (hd.isRelativeLeray V {σ | σ ⊆ V}).exists_colorClass_mem hX hXV
    (fun _ _ hts hs => hts.trans hs) hκ c
    (fun _ hs => absurd sdiff_subset (mem_dualOn.1 hs).2) h

end TopComb.Leray
