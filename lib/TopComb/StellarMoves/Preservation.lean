module

public import TopComb.StellarMoves.FaceNumbers
public import TopComb.Evasive.Decomposable
public import TopComb.LocalHomology.Munkres
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner

/-!
# Properties of complexes that are preserved by stellar subdivisions

Let `K` be a simplicial complex, `σ` a face and `v` a point that is not a vertex of `K`. The stellar
subdivision `sd K = stellarSubdivision K σ v` has the following properties.

* `TopComb.StellarMoves.isShellable_stellarSubdivision`: **if `K` is shellable, then `sd K` is
  shellable.** A facet `s` with `σ ⊆ s` is replaced by the simplices `v ⋆ (s ∖ x)` for `x ∈ σ`;
  first come the `x` for which `s ∖ x` belongs to an earlier facet.
* `TopComb.StellarMoves.isCohenMacaulay_stellarSubdivision_iff`: `sd K` is Cohen–Macaulay if and
  only if `K` is, by the topological invariance of this property.
* `TopComb.StellarMoves.hNumber_le_hNumber_stellarSubdivision_of_isCohenMacaulay`: the `h`-numbers
  of a Cohen–Macaulay complex do not decrease.
* `TopComb.StellarMoves.isFlag_stellarSubdivision_pair`: subdivisions of flag complexes at edges are
  flag complexes. `TopComb.StellarMoves.card_le_two_of_isFlag_stellarSubdivision`: for larger faces
  `sd K` is never a flag complex.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex

namespace TopComb.StellarMoves

variable {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}
  {σ s T ρ : Finset ι} {v x y : ι} {d : ℕ}

/-! ### Shellability -/

/-- The subdivision of a union is the union of the subdivisions. -/
theorem stellarSubdivision_sup :
    stellarSubdivision (K ⊔ L) σ v = stellarSubdivision K σ v ⊔ stellarSubdivision L σ v := by
  refine SetLike.ext fun τ => ?_
  rw [PreAbstractSimplicialComplex.mem_sup, mem_stellarSubdivision_iff, mem_stellarSubdivision_iff,
    mem_stellarSubdivision_iff,
    PreAbstractSimplicialComplex.mem_sup, PreAbstractSimplicialComplex.mem_sup]
  tauto

/-- The union of the subdivision of `K` and the simplices `v ⋆ (s ∖ y)` for `y ∈ T`. -/
def partialSubdivision (K : PreAbstractSimplicialComplex ι) (σ s T : Finset ι) (v : ι) :
    PreAbstractSimplicialComplex ι where
  faces := {ρ | ρ.Nonempty ∧ (ρ ∈ stellarSubdivision K σ v ∨ ∃ y ∈ T, ρ ⊆ insert v (s.erase y))}
  isRelLowerSet_faces := fun _ h => ⟨h.1, fun _ hsub hne => ⟨hne,
    h.2.imp (fun h' => mem_of_subset h' hsub hne) fun ⟨y, hy, h'⟩ => ⟨y, hy, hsub.trans h'⟩⟩⟩

theorem mem_partialSubdivision : ρ ∈ partialSubdivision K σ s T v ↔
    ρ.Nonempty ∧ (ρ ∈ stellarSubdivision K σ v ∨ ∃ y ∈ T, ρ ⊆ insert v (s.erase y)) :=
  Iff.rfl

theorem partialSubdivision_empty : partialSubdivision K σ s ∅ v = stellarSubdivision K σ v := by
  refine SetLike.ext fun ρ => ?_
  rw [mem_partialSubdivision]
  constructor
  · rintro ⟨-, h | ⟨y, hy, -⟩⟩
    exacts [h, absurd hy (notMem_empty _)]
  · exact fun h => ⟨nonempty_of_mem h, .inl h⟩

theorem partialSubdivision_insert : partialSubdivision K σ s (insert x T) v =
    partialSubdivision K σ s T v ⊔ PreAbstractSimplicialComplex.simplex (insert v (s.erase x)) := by
  refine SetLike.ext fun ρ => ?_
  rw [PreAbstractSimplicialComplex.mem_sup, mem_simplex, mem_partialSubdivision,
    mem_partialSubdivision]
  simp only [Finset.mem_insert, exists_eq_or_imp]
  rw [← and_or_left]
  exact and_congr Iff.rfl (or_assoc.trans (or_congr Iff.rfl or_comm)).symm

/-- All simplices `v ⋆ (s ∖ y)` for `y ∈ σ` together form the subdivision of the simplex `s`. -/
theorem partialSubdivision_self (hσ : σ.Nonempty) (hσs : σ ⊆ s) :
    partialSubdivision K σ s σ v =
      stellarSubdivision (K ⊔ PreAbstractSimplicialComplex.simplex s) σ v := by
  rw [stellarSubdivision_sup]
  refine SetLike.ext fun ρ => ?_
  rw [mem_partialSubdivision, PreAbstractSimplicialComplex.mem_sup,
    mem_stellarSubdivision_iff (K := PreAbstractSimplicialComplex.simplex s)]
  have key : ρ.Nonempty → ((∃ y ∈ σ, ρ ⊆ insert v (s.erase y)) ↔
      ρ.erase v ⊆ s ∧ ¬ σ ⊆ ρ.erase v) := by
    intro _
    constructor
    · rintro ⟨y, hy, h⟩
      have h' := Finset.subset_insert_iff.1 h
      exact ⟨h'.trans (erase_subset _ _), fun h2 => notMem_erase y s (h' (h2 hy))⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h2
      exact ⟨y, hy, Finset.subset_insert_iff.2 (Finset.subset_erase.2 ⟨h1, hy'⟩)⟩
  constructor
  · rintro ⟨hne, h | h⟩
    · exact .inl h
    · obtain ⟨h1, h2⟩ := (key hne).1 h
      by_cases hv : v ∈ ρ
      · exact .inr (.inr ⟨hv, h2, mem_simplex.2 ⟨hσ.mono subset_union_right, union_subset h1 hσs⟩⟩)
      · rw [erase_eq_of_notMem hv] at h1 h2
        exact .inr (.inl ⟨hv, mem_simplex.2 ⟨hne, h1⟩, h2⟩)
  · rintro (h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨nonempty_of_mem h, .inl h⟩
    · obtain ⟨hne, h2⟩ := mem_simplex.1 h2
      exact ⟨hne, .inr ((key hne).2 (by rw [erase_eq_of_notMem h1]; exact ⟨h2, h3⟩))⟩
    · exact ⟨⟨v, h1⟩, .inr ((key ⟨v, h1⟩).2
        ⟨subset_union_left.trans (mem_simplex.1 h3).2, h2⟩)⟩

/-- One step of the shelling of the subdivision: `s` is a facet that is attached to `K`, and the
simplices `v ⋆ (s ∖ y)` for `y ∈ T` are present. The simplex `v ⋆ (s ∖ x)` can be attached if
`s ∖ x ∈ K`, or if all `y ∈ σ` with `s ∖ y ∈ K` belong to `T`. -/
theorem isShellable_partialSubdivision_insert (hσ : σ.Nonempty) (hσs : σ ⊆ s) (hvs : v ∉ s)
    (hvK : ({v} : Finset ι) ∉ K) (hs : s.card = d + 1)
    (hne : K ≠ ⊥ → ∃ x ∈ s, s.erase x = ∅ ∨ s.erase x ∈ K)
    (hK : ∀ ρ ∈ K, ρ ⊆ s → ∃ x ∈ s, ρ ⊆ s.erase x ∧ s.erase x ∈ K)
    (hT : T ⊆ σ) (hx : x ∈ σ) (hxT : x ∉ T) (hR : s.erase x ∈ K ∨ ∀ y ∈ σ, s.erase y ∈ K → y ∈ T)
    (h : (partialSubdivision K σ s T v).IsShellable d) :
    (partialSubdivision K σ s (insert x T) v).IsShellable d := by
  have hxs := hσs hx
  have hvt : v ∉ s.erase x := fun h => hvs (mem_of_mem_erase h)
  have hv1 : ∀ {y}, y ∈ s → y ≠ v := fun hy h => hvs (h ▸ hy)
  -- the facets of the boundary of the simplex that are present
  have f1 : ∀ y ∈ T, (insert v (s.erase x)).erase y ∈ partialSubdivision K σ s T v := by
    intro y hy
    have hyv := hv1 (hσs (hT hy))
    refine mem_partialSubdivision.2 ⟨⟨v, mem_erase.2 ⟨hyv.symm, mem_insert_self _ _⟩⟩,
      .inr ⟨y, hy, fun z hz => ?_⟩⟩
    rw [mem_erase, mem_insert, mem_erase] at hz
    rw [mem_insert, mem_erase]
    tauto
  have f2 : ∀ y ∈ s, y ∉ σ → s.erase y ∈ K →
      (insert v (s.erase x)).erase y ∈ partialSubdivision K σ s T v := by
    intro y hy hyσ h
    have hyv := hv1 hy
    have hne' : ((insert v (s.erase x)).erase y).Nonempty :=
      ⟨v, mem_erase.2 ⟨hyv.symm, mem_insert_self _ _⟩⟩
    refine mem_partialSubdivision.2 ⟨hne', .inl ?_⟩
    rw [mem_stellarSubdivision_iff]
    have e : ((insert v (s.erase x)).erase y).erase v = (s.erase x).erase y := by
      rw [erase_right_comm, erase_insert hvt]
    rw [e]
    refine .inr ⟨mem_erase.2 ⟨hyv.symm, mem_insert_self _ _⟩, fun h' => ?_, ?_⟩
    · exact notMem_erase x s (mem_of_mem_erase (h' hx))
    · refine mem_of_subset h (union_subset ?_ fun z hz => ?_) (hσ.mono subset_union_right)
      · exact erase_subset_erase _ (erase_subset _ _)
      · exact mem_erase.2 ⟨fun h' => hyσ (h' ▸ hz), hσs hz⟩
  have f3 : s.erase x ∈ K → (insert v (s.erase x)).erase v ∈ partialSubdivision K σ s T v := by
    intro h
    rw [erase_insert hvt]
    refine mem_partialSubdivision.2 ⟨nonempty_of_mem h, .inl ?_⟩
    exact (mem_stellarSubdivision_iff_of_notMem hvt).2 ⟨h, fun h' => notMem_erase x s (h' hx)⟩
  -- a facet `s ∖ y` in `K` gives a facet of the boundary
  have f4 : ∀ y ∈ s, y ≠ x → s.erase y ∈ K →
      (insert v (s.erase x)).erase y ∈ partialSubdivision K σ s T v ∨ s.erase x ∈ K := by
    intro y hy hyx h
    by_cases hyσ : y ∈ σ
    · rcases hR with hR | hR
      · exact .inr hR
      · exact .inl (f1 y (hR y hyσ h))
    · exact .inl (f2 y hy hyσ h)
  have hmemt : ∀ y ∈ s, y ≠ x → y ∈ insert v (s.erase x) := fun y hy h =>
    mem_insert_of_mem (mem_erase.2 ⟨h, hy⟩)
  rw [partialSubdivision_insert]
  refine isShellable_sup_simplex h ?_ ?_ ?_
  · rw [card_insert_of_notMem hvt, card_erase_of_mem hxs, hs, Nat.add_sub_cancel]
  · intro hbot
    rcases T.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · have hKne : K ≠ ⊥ := by
        rintro rfl
        refine hbot ?_
        rw [partialSubdivision_empty]
        refine eq_bot_iff.2 fun ρ hρ => ?_
        rcases mem_stellarSubdivision_iff.1 hρ with h | h
        exacts [h.2.1, h.2.2.elim]
      obtain ⟨y, hy, h1 | h1⟩ := hne hKne
      · refine ⟨v, mem_insert_self _ _, .inl ?_⟩
        rw [erase_insert hvt]
        have : x = y := by
          by_contra h2
          exact notMem_empty x (h1 ▸ mem_erase.2 ⟨h2, hxs⟩)
        rwa [this]
      · by_cases hyx : y = x
        · exact ⟨v, mem_insert_self _ _, .inr (f3 (hyx ▸ h1))⟩
        · rcases f4 y hy hyx h1 with h2 | h2
          · exact ⟨y, hmemt y hy hyx, .inr h2⟩
          · exact ⟨v, mem_insert_self _ _, .inr (f3 h2)⟩
    · exact ⟨y, hmemt y (hσs (hT hy)) fun h => hxT (h ▸ hy), .inr (f1 y hy)⟩
  · intro ρ hρ hρt
    obtain ⟨hρne, hρ | ⟨y, hy, hρy⟩⟩ := mem_partialSubdivision.1 hρ
    · rcases mem_stellarSubdivision_iff.1 hρ with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have h4 := (subset_insert_iff_of_notMem h1).1 hρt
        obtain ⟨y, hy, h5, h6⟩ := hK ρ h2 (h4.trans (erase_subset _ _))
        have key : s.erase x ∈ K → ∃ z ∈ insert v (s.erase x),
            ρ ⊆ (insert v (s.erase x)).erase z ∧
              (insert v (s.erase x)).erase z ∈ partialSubdivision K σ s T v := fun h =>
          ⟨v, mem_insert_self _ _, by rwa [erase_insert hvt], f3 h⟩
        by_cases hyx : y = x
        · exact key (hyx ▸ h6)
        · rcases f4 y hy hyx h6 with h7 | h7
          · exact ⟨y, hmemt y hy hyx,
              subset_erase.2 ⟨hρt, fun h => notMem_erase y s (h5 h)⟩, h7⟩
          · exact key h7
      · obtain ⟨y, hy, h5, h6⟩ := hK _ h3 (union_subset
          ((subset_insert_iff.1 hρt).trans (erase_subset _ _)) hσs)
        have hyσ : y ∉ σ := fun h => notMem_erase y s (h5 (mem_union_right _ h))
        have hyx : y ≠ x := fun h => hyσ (h ▸ hx)
        refine ⟨y, hmemt y hy hyx, subset_erase.2 ⟨hρt, fun h => ?_⟩, f2 y hy hyσ h6⟩
        exact notMem_erase y s (h5 (mem_union_left _ (mem_erase.2 ⟨hv1 hy, h⟩)))
    · have hys := hσs (hT hy)
      refine ⟨y, hmemt y hys fun h => hxT (h ▸ hy), subset_erase.2 ⟨hρt, fun h => ?_⟩, f1 y hy⟩
      exact (mem_insert.1 (hρy h)).elim (hv1 hys) (notMem_erase y s)

/-- **Stellar subdivisions of shellable complexes are shellable.** -/
theorem isShellable_stellarSubdivision (hK : K.IsShellable d) (hσ : σ.Nonempty)
    (hv : ({v} : Finset ι) ∉ K) : (stellarSubdivision K σ v).IsShellable d := by
  revert hv
  refine IsShellable.induction
    (motive := fun K => ({v} : Finset ι) ∉ K → (stellarSubdivision K σ v).IsShellable d)
    ?_ ?_ hK
  · intro _
    have : stellarSubdivision (⊥ : PreAbstractSimplicialComplex ι) σ v = ⊥ := by
      refine eq_bot_iff.2 fun ρ hρ => ?_
      rcases mem_stellarSubdivision_iff.1 hρ with h | h
      exacts [h.2.1, h.2.2.elim]
    rw [this]
    exact isShellable_bot d
  · intro K s _ ih hs hne hK' hv
    have hvK : ({v} : Finset ι) ∉ K := fun h => hv (.inl h)
    have hvs : v ∉ s := fun h =>
      hv (.inr (mem_simplex.2 ⟨by simp, Finset.singleton_subset_iff.2 h⟩))
    have ih := ih hvK
    by_cases hσs : σ ⊆ s
    · -- first the points `x` with `s ∖ x ∈ K`
      classical
      have step1 : ∀ T ⊆ σ.filter (fun y => s.erase y ∈ K),
          (partialSubdivision K σ s T v).IsShellable d := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; rwa [partialSubdivision_empty]
        | insert x T hxT ihT =>
          intro hT
          obtain ⟨hx, hT'⟩ := Finset.insert_subset_iff.1 hT
          rw [Finset.mem_filter] at hx
          exact isShellable_partialSubdivision_insert hσ hσs hvs hvK hs hne hK'
            (hT'.trans (filter_subset _ _)) hx.1 hxT (.inl hx.2) (ihT hT')
      have step2 : ∀ T ⊆ σ.filter (fun y => s.erase y ∉ K),
          (partialSubdivision K σ s (T ∪ σ.filter (fun y => s.erase y ∈ K)) v).IsShellable d := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; rw [empty_union]; exact step1 _ Finset.Subset.rfl
        | insert x T hxT ihT =>
          intro hT
          obtain ⟨hx, hT'⟩ := Finset.insert_subset_iff.1 hT
          rw [Finset.mem_filter] at hx
          rw [Finset.insert_union]
          refine isShellable_partialSubdivision_insert hσ hσs hvs hvK hs hne hK'
            (union_subset (hT'.trans (filter_subset _ _)) (filter_subset _ _)) hx.1 ?_ (.inr ?_)
            (ihT hT')
          · intro h
            rcases mem_union.1 h with h | h
            exacts [hxT h, hx.2 (Finset.mem_filter.1 h).2]
          · exact fun y hy h => mem_union_right _ (Finset.mem_filter.2 ⟨hy, h⟩)
      have h := step2 _ Finset.Subset.rfl
      rwa [union_comm, Finset.filter_union_filter_not_eq, partialSubdivision_self hσ hσs] at h
    · have e : stellarSubdivision (PreAbstractSimplicialComplex.simplex s) σ v =
        PreAbstractSimplicialComplex.simplex s :=
        stellarSubdivision_eq_self_of_notMem
          (fun h => hvs (Finset.singleton_subset_iff.1 (mem_simplex.1 h).2)) hσ
          fun h => hσs (mem_simplex.1 h).2
      have hmem : ∀ ρ, ρ ⊆ s → (ρ ∈ stellarSubdivision K σ v ↔ ρ ∈ K) := fun ρ hρ => by
        rw [mem_stellarSubdivision_iff_of_notMem fun h => hvs (hρ h)]
        exact and_iff_left fun h => hσs (h.trans hρ)
      rw [stellarSubdivision_sup, e]
      refine isShellable_sup_simplex ih hs (fun hbot => ?_) fun ρ hρ hρs => ?_
      · have hKne : K ≠ ⊥ := by
          rintro rfl
          refine hbot (eq_bot_iff.2 fun ρ hρ => ?_)
          rcases mem_stellarSubdivision_iff.1 hρ with h | h
          exacts [h.2.1, h.2.2.elim]
        obtain ⟨x, hx, h⟩ := hne hKne
        exact ⟨x, hx, h.imp_right (hmem _ (erase_subset _ _)).2⟩
      · obtain ⟨x, hx, h1, h2⟩ := hK' ρ ((hmem ρ hρs).1 hρ) hρs
        exact ⟨x, hx, h1, (hmem _ (erase_subset _ _)).2 h2⟩

/-! ### The Cohen–Macaulay property -/

/-- **The Cohen–Macaulay property and stellar equivalence.** -/
theorem isCohenMacaulay_iff_of_stellarEquivalent [Finite ι] {R : Type} [CommRing R]
    (h : StellarEquivalent K L) : IsCohenMacaulay R K ↔ IsCohenMacaulay R L :=
  h.nonempty_homeomorph.elim LocalHomology.isCohenMacaulay_congr

/-- **A stellar subdivision is Cohen–Macaulay if and only if the complex is.** -/
theorem isCohenMacaulay_stellarSubdivision_iff [Finite ι] {R : Type} [CommRing R]
    (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K) :
    IsCohenMacaulay R (stellarSubdivision K σ v) ↔ IsCohenMacaulay R K :=
  (isCohenMacaulay_iff_of_stellarEquivalent (stellarEquivalent_stellarSubdivision hσ hv)).symm

/-- **The `h`-numbers of a Cohen–Macaulay complex do not decrease** under stellar subdivisions. -/
theorem hNumber_le_hNumber_stellarSubdivision_of_isCohenMacaulay {R : Type*} [CommRing R]
    [Nontrivial R] (h : IsCohenMacaulay R K) (hK : K.faces.Finite) (hpure : K.IsPure d) (hσ : σ ∈ K)
    (hv : ({v} : Finset ι) ∉ K) (j : ℕ) :
    K.hNumber (d + 1) j ≤ (stellarSubdivision K σ v).hNumber (d + 1) j := by
  refine hNumber_le_hNumber_stellarSubdivision hK hσ hv (fun τ hτ => hpure.card_le hτ)
    (fun i => ?_) j
  by_cases hl : link K σ = ⊥
  · rw [hl, (hpure.link_eq_bot_iff hσ).1 hl, Nat.sub_self]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hNumber_zero]; exact zero_le_one
    · rw [hNumber_eq_zero_of_lt hi]
  · have hcard := hpure.card_le_of_link_ne_bot hl
    rw [show d + 1 - σ.card = d - σ.card + 1 by omega]
    exact FaceNumbers.hNumber_nonneg_of_isCohenMacaulay (h.link σ) (finite_faces_link hK σ)
      hpure.link hl i

/-! ### Flag complexes -/

/-- **Subdivisions of flag complexes at edges are flag complexes.** -/
theorem isFlag_stellarSubdivision_pair {a b : ι} (hK : K.IsFlag) (hab : ({a, b} : Finset ι) ∈ K)
    (hv : ({v} : Finset ι) ∉ K) : (stellarSubdivision K {a, b} v).IsFlag := by
  have hvab := notMem_of_singleton_notMem hv hab
  rw [isFlag_iff]
  intro τ hτ h
  have hsub : ¬ ({a, b} : Finset ι) ⊆ τ := fun h' => by
    have h1 := h (insert_nonempty _ _) h' card_le_two
    exact ((mem_stellarSubdivision_iff_of_notMem hvab).1 h1).2 Finset.Subset.rfl
  have h1 : ∀ ω : Finset ι, ω.Nonempty → ω ⊆ τ → v ∉ ω → ω.card ≤ 2 → ω ∈ K :=
    fun ω hω h2 h3 h4 => ((mem_stellarSubdivision_iff_of_notMem h3).1 (h hω h2 h4)).1
  by_cases hvτ : v ∈ τ
  · rw [mem_stellarSubdivision_iff]
    refine .inr ⟨hvτ, fun h' => hsub (h'.trans (erase_subset _ _)), ?_⟩
    have h2 : ∀ y ∈ τ.erase v, {y} ∪ ({a, b} : Finset ι) ∈ K := by
      intro y hy
      obtain ⟨hyv, hyτ⟩ := mem_erase.1 hy
      have h3 := h (τ := {v, y}) (insert_nonempty _ _)
        (Finset.insert_subset hvτ (Finset.singleton_subset_iff.2 hyτ)) card_le_two
      rw [insert_mem_stellarSubdivision_iff (by simpa using hyv.symm)] at h3
      exact h3.2
    refine isFlag_iff.1 hK ((insert_nonempty _ _).mono subset_union_right) fun ω hω h3 h4 => ?_
    by_cases h5 : ω ⊆ τ.erase v
    · exact h1 ω hω (h5.trans (erase_subset _ _)) (fun h' => notMem_erase v τ (h5 h')) h4
    · obtain ⟨z, hz, hz'⟩ := Finset.not_subset.1 h5
      have hzab := (mem_union.1 (h3 hz)).resolve_left hz'
      by_cases h6 : ω ⊆ {a, b}
      · exact mem_of_subset hab h6 hω
      · obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h6
        have hyτ := (mem_union.1 (h3 hy)).resolve_right hy'
        refine mem_of_subset (h2 y hyτ) (fun w hw => ?_) hω
        have hzy : z ≠ y := fun h' => hy' (h' ▸ hzab)
        have e : ({z, y} : Finset ι) = ω := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · exact Finset.insert_subset hz (Finset.singleton_subset_iff.2 hy)
          · rwa [card_pair hzy]
        rw [← e, mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        exacts [mem_union_right _ hzab, mem_union_left _ (Finset.mem_singleton_self _)]
  · rw [mem_stellarSubdivision_iff_of_notMem hvτ]
    exact ⟨isFlag_iff.1 hK hτ fun ω hω h2 h3 => h1 ω hω h2 (fun h' => hvτ (h2 h')) h3, hsub⟩

/-- **Only subdivisions at vertices and edges can be flag complexes**, because the face `σ` is a
minimal set that is not a face of the subdivision. -/
theorem card_le_two_of_isFlag_stellarSubdivision (hσ : σ ∈ K) (hv : ({v} : Finset ι) ∉ K)
    (h : (stellarSubdivision K σ v).IsFlag) : σ.card ≤ 2 := by
  by_contra hcard
  have hvσ := notMem_of_singleton_notMem hv hσ
  have h1 : σ ∈ stellarSubdivision K σ v := by
    refine isFlag_iff.1 h (nonempty_of_mem hσ) fun τ hτ h2 h3 => ?_
    rw [mem_stellarSubdivision_iff_of_notMem fun h' => hvσ (h2 h')]
    exact ⟨mem_of_subset hσ h2 hτ, fun h' => hcard ((card_le_card h').trans h3)⟩
  exact ((mem_stellarSubdivision_iff_of_notMem hvσ).1 h1).2 Finset.Subset.rfl

end TopComb.StellarMoves
