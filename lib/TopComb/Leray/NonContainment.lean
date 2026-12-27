module

public import TopComb.CohenMacaulay.Join
public import TopComb.Leray.AlexanderDual
public import TopComb.Simplicial.Homology.ColorfulFace

/-!
# Highly connected complexes are not contained in Leray complexes

Let `C` and `X` be simplicial complexes on the same finite set `V`. If the homology of the links of
`C` vanishes in high degrees and the homology of the subcomplexes of `X` induced on the complements
of the faces of `C` vanishes in low degrees, then `X` is not contained in `C`.

* `TopComb.Leray.IsPredLeray R d C`: `C` is *`(d - 1)`-Leray*, that is, the reduced homology of all
  links of faces of `C` vanishes in the degrees at least `d - 1`. For `d = 0` this includes the
  degree `-1`. For a finite complex and `d = e + 1` this is `TopComb.Leray.IsLeray R e C`, see
  `TopComb.Leray.isPredLeray_succ_iff`.
* `TopComb.Leray.IsNearPredLeray R d C`: `C` is *near-`(d - 1)`-Leray*, that is, the reduced
  homology of `C` vanishes in the degrees at least `d`, and that of the links of the nonempty faces
  vanishes in the degrees at least `d - 1`.
* `TopComb.Leray.IsNearPredLeray.exists_notMem`: if `C` is near-`(d - 1)`-Leray, `X` is
  homologically `(d - 1)`-connected and the subcomplex of `X` induced on `V ∖ σ` is homologically
  `(d - 2)`-connected for all `σ ∈ C`, then some face of `X` is not in `C`.
* `TopComb.Leray.IsPredLeray.exists_notMem`: if `C` is `(d - 1)`-Leray, the first condition on `X`
  is not needed. `TopComb.Leray.IsLeray.exists_notMem` is the same statement for `IsLeray`.
* `TopComb.Leray.exists_mem_notMem_of_link`: the common form, where the bound for the degrees may
  depend on the face `σ`.

Here `Acyc R S m` says that the cycles of `S` on faces with `m` vertices bound, that is, the reduced
homology of `S` vanishes in degree `m - 1`. The complexes are families of finite sets closed under
subsets; a family without faces has no homology at all, so `X` has to be nonempty.

The proof takes two copies of `V` and the join of the Alexander dual of `C` on the first copy with
`X` on the second copy. The two copies of a vertex have the same color. By Alexander duality and the
formula for the homology of a join, the rainbow simplex lemma
(`TopComb.SetChain.exists_face_image_eq_univ`) applies. A rainbow face consists of a face `σ` of `X`
and of the set `V ∖ σ` in the dual of `C`, so that `σ ∉ C`.

## References

* G. Kalai, R. Meshulam, *A topological colorful Helly theorem*, Adv. Math. 191 (2005), 305–311.
* A. F. Holmsen, *The intersection of a matroid and an oriented matroid*, Adv. Math. 290 (2016),
  1–14.
* P. V. M. Blagojević, R. N. Karasev, B. Zsigri, *Cone and constrained colorful Carathéodory
  theorems*, arXiv:2607.06172.
-/

@[expose] public section

noncomputable section

open Finset Finsupp TopComb.SetChain

namespace TopComb.Leray

variable {α : Type*} [LinearOrder α]

/-! ### The Leray conditions with a shifted index -/

section Definitions

variable (R : Type*) [CommRing R]

/-- The complex `C` is **`(d - 1)`-Leray** over `R`: for every face `σ` of `C`, including the empty
one, the reduced homology of the link of `σ` vanishes in all degrees at least `d - 1`. In terms of
`Acyc`, cycles on faces with `m ≥ d` vertices bound. For `d = 0` the degree `-1` is included; this
holds only for the complex without faces. -/
def IsPredLeray (d : ℕ) (C : Set (Finset α)) : Prop :=
  ∀ σ ∈ C, ∀ m, d ≤ m → Acyc R (link C σ) m

/-- The complex `C` is **near-`(d - 1)`-Leray** over `R`: its reduced homology vanishes in all
degrees at least `d`, and for every nonempty face `σ` the reduced homology of the link of `σ`
vanishes in all degrees at least `d - 1`. In terms of `Acyc`, cycles of `C` on faces with `m > d`
vertices bound, and cycles of the links on faces with `m ≥ d` vertices bound. -/
def IsNearPredLeray (d : ℕ) (C : Set (Finset α)) : Prop :=
  (∀ m, d < m → Acyc R C m) ∧ ∀ σ ∈ C, σ.Nonempty → ∀ m, d ≤ m → Acyc R (link C σ) m

variable {R} {C : Set (Finset α)} {d : ℕ}

theorem IsPredLeray.isNearPredLeray (h : IsPredLeray R d C) (hne : C.Nonempty)
    (hC : IsLowerSet C) : IsNearPredLeray R d C := by
  obtain ⟨s, hs⟩ := hne
  refine ⟨fun m hm => ?_, fun σ hσ _ => h σ hσ⟩
  simpa using h ∅ (hC (empty_subset s) hs) m hm.le

/-- A finite complex is `((d + 1) - 1)`-Leray if and only if it is `d`-Leray. -/
theorem isPredLeray_succ_iff (hC : IsLowerSet C) (hfin : C.Finite) :
    IsPredLeray R (d + 1) C ↔ IsLeray R d C := by
  rw [isLeray_iff_link hC hfin]
  refine forall₂_congr fun σ _ => ⟨fun h i hi => h (i + 1) (by omega), fun h m hm => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact h i (by omega)

theorem IsPredLeray.mono (h : IsPredLeray R d C) {e : ℕ} (he : d ≤ e) : IsPredLeray R e C :=
  fun σ hσ m hm => h σ hσ m (he.trans hm)

theorem IsNearPredLeray.mono (h : IsNearPredLeray R d C) {e : ℕ} (he : d ≤ e) :
    IsNearPredLeray R e C :=
  ⟨fun m hm => h.1 m (he.trans_lt hm), fun σ hσ hne m hm => h.2 σ hσ hne m (he.trans hm)⟩

/-- The complex whose only face is the empty set has homology in degree `-1`. -/
theorem not_acyc_singleton_empty [Nontrivial R] : ¬ Acyc R ({∅} : Set (Finset α)) 0 := by
  intro h
  obtain ⟨y, hy, hyz⟩ := h (single ∅ 1) ((supp_iff R).2 fun s hs => by
    have : s = ∅ := by
      by_contra hne
      exact hs (by simp [Ne.symm hne])
    simp [this]) (by simp [bdFace, bd_single])
  have hy0 : y = 0 := by
    ext s
    by_contra hs
    have := (supp_iff R).1 hy s hs
    rw [this.1] at this
    simp at this
  rw [hy0, map_zero] at hyz
  simpa using DFunLike.congr_fun hyz ∅

/-- The complex without faces is the only complex that is `(0 - 1)`-Leray. -/
theorem isPredLeray_zero_iff [Nontrivial R] [Finite α] :
    IsPredLeray R 0 C ↔ C = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨σ, hσ, hmax⟩ := C.toFinite.exists_maximal (Set.nonempty_iff_ne_empty.2 hne)
    have h1 : link C σ = {∅} := by
      ext s
      rw [mem_link, Set.mem_singleton_iff]
      refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
      · exact h1.eq_bot_of_le (subset_union_left.trans (hmax h2 subset_union_right))
      · rintro rfl
        simpa using hσ
    exact not_acyc_singleton_empty (R := R) (h1 ▸ h σ hσ 0 le_rfl)
  · rintro rfl σ hσ
    exact absurd hσ (Set.notMem_empty σ)

end Definitions

/-! ### Complexes that are not contained in each other -/

variable [Fintype α] {K : Type*} [Field K]

/-- The common form of the two theorems below. Let `C` and `X` be complexes on a finite set `V`,
where `X` has a face. Suppose that for every face `σ` of `C` there is a number `e` such that the
cycles of the link of `σ` in `C` on faces with at least `e` vertices bound, and the cycles of the
subcomplex of `X` induced on `V ∖ σ` on faces with less than `e` vertices bound. Then some face of
`X` is not in `C`. -/
theorem exists_mem_notMem_of_link {C X : Set (Finset α)} (hC : IsLowerSet C) (hX : IsLowerSet X)
    (hne : X.Nonempty)
    (h : ∀ σ ∈ C, ∃ e, (∀ m, e ≤ m → Acyc K (link C σ) m) ∧
      ∀ m < e, Acyc K (Leray.induced X (univ \ σ)) m) : ∃ σ ∈ X, σ ∉ C := by
  classical
  have h0X : ∅ ∈ X := let ⟨s, hs⟩ := hne; hX (empty_subset s) hs
  -- `V` is not a face of `C`
  have hV : univ ∉ C := by
    intro hV
    obtain ⟨e, h1, h2⟩ := h _ hV
    have h3 : link C univ = {∅} := by
      ext s
      rw [mem_link, Set.mem_singleton_iff]
      refine ⟨fun h => ?_, ?_⟩
      · exact h.1.eq_bot_of_le (subset_univ s)
      · rintro rfl
        simpa using hV
    have h4 : induced X (univ \ univ) = {∅} := by
      ext s
      rw [mem_induced, sdiff_self, Set.mem_singleton_iff]
      exact ⟨fun h => subset_empty.1 h.2, fun h => ⟨h ▸ h0X, h ▸ empty_subset _⟩⟩
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact not_acyc_singleton_empty (R := K) (h3 ▸ h1 0 le_rfl)
    · exact not_acyc_singleton_empty (R := K) (h4 ▸ h2 0 he)
  let D := dualOn univ C
  have hD : IsLowerSet D := isLowerSet_dualOn univ hC
  -- the two copies of `V`
  let i : α ↪o α ⊕ₗ α := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inl a))
    fun a b h => Sum.Lex.inl_lt_inl_iff.2 h
  let j : α ↪o α ⊕ₗ α := OrderEmbedding.ofStrictMono (fun a => toLex (Sum.inr a))
    fun a b h => Sum.Lex.inr_lt_inr_iff.2 h
  have hij : ∀ a b, i a < j b := fun a b => Sum.Lex.inl_lt_inr a b
  let f : α ⊕ₗ α → α := fun x => Sum.elim id id (ofLex x)
  let Z : Set (Finset (α ⊕ₗ α)) :=
    {u | ∃ s ∈ D, ∃ t ∈ X, s.map i.toEmbedding ∪ t.map j.toEmbedding = u}
  have h0D : ∅ ∈ D := ⟨empty_subset _, by simpa using hV⟩
  suffices hZ : ∀ U : Finset α, U.Nonempty → Acyc K (colorFaces Z f U) (#U - 1) by
    -- a rainbow face
    obtain ⟨u, ⟨s, hs, t, ht, rfl⟩, -, hu⟩ :=
      exists_face_image_eq_univ K (S := Z) ⟨∅, h0D, ∅, h0X, by simp⟩ f hZ
    refine ⟨t, ht, fun htC => hs.2 (hC (fun x hx => ?_) htC)⟩
    have hx' : x ∉ s := (mem_sdiff.1 hx).2
    obtain ⟨y, hy, hyx⟩ := mem_image.1 (hu ▸ mem_univ x)
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
      exact absurd ha (by rwa [show a = x from hyx])
    · obtain ⟨a, ha, rfl⟩ := mem_map.1 hy
      rwa [show x = a from hyx.symm]
  -- the subcomplex of the colors in `U` is a join
  intro U hU
  have hU' : univ \ (univ \ U) = U := by simp
  have hjoin : ∀ v, v ∈ colorFaces Z f U ↔ ∃ s ∈ induced D U, ∃ t ∈ induced X U,
      s.map i.toEmbedding ∪ t.map j.toEmbedding = v := by
    intro v
    constructor
    · rintro ⟨⟨s, hs, t, ht, rfl⟩, h2⟩
      exact ⟨s, ⟨hs, fun a ha => h2 (i a) (mem_union_left _ (mem_map_of_mem _ ha))⟩, t,
        ⟨ht, fun a ha => h2 (j a) (mem_union_right _ (mem_map_of_mem _ ha))⟩, rfl⟩
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨⟨s, hs.1, t, ht.1, rfl⟩, fun v hv => ?_⟩
      rcases mem_union.1 hv with hv | hv
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hv
        exact hs.2 ha
      · obtain ⟨a, ha, rfl⟩ := mem_map.1 hv
        exact ht.2 ha
  have hdown : ∀ {Y : Set (Finset α)}, IsLowerSet Y → ∀ s ∈ induced Y U, ∀ t ⊆ s,
      t ∈ induced Y U := fun hY s hs t ht => isLowerSet_induced hY U ht hs
  have hUpos := hU.card_pos
  by_cases hUC : univ \ U ∈ C
  · obtain ⟨e, h1, h2⟩ := h _ hUC
    rw [hU'] at h2
    refine acyc_join (m := #U - e) (n := e) hij (hdown hD) (hdown hX) hjoin (fun k hk => ?_) h2
      (by omega)
    have h3 := dualOn_link (X := C) (subset_univ (univ \ U))
    rw [hU'] at h3
    have h4 : induced D U = dualOn U (link C (univ \ U)) := h3.symm
    rw [h4, acyc_dualOn_iff K (n := #U - k - 1) (fun s hs => ?_) (by omega)]
    · exact h1 _ (by omega)
    · intro x hx
      by_contra hxU
      exact disjoint_left.1 hs.1 hx (by simpa using hxU)
  · refine acyc_join (m := #U) (n := 0) hij (hdown hD) (hdown hX) hjoin (fun k _ => ?_)
      (fun k hk => absurd hk (Nat.not_lt_zero k)) (by omega)
    have h3 : induced D U = {s | s ⊆ U} := by
      ext s
      refine ⟨fun h => h.2, fun hs => ⟨⟨subset_univ s, fun h => hUC (hC ?_ h)⟩, hs⟩⟩
      exact sdiff_subset_sdiff (Subset.refl _) hs
    rw [h3]
    exact acyc_subsets K hU k

/-- **Highly connected complexes and near-Leray complexes.** Let `C` and `X` be simplicial complexes
on a finite set `V`, given by their faces, where `X` has a face. Suppose that `C` is
near-`(d - 1)`-Leray over a field `K`, that `X` is homologically `(d - 1)`-connected (its reduced
homology with coefficients in `K` vanishes in the degrees `-1, …, d - 1`), and that for every face
`σ` of `C` the subcomplex of `X` induced on `V ∖ σ` is homologically `(d - 2)`-connected. Then `X`
is not contained in `C`. This is the first part of Theorem 3.2 of arXiv:2607.06172, after Kalai,
Meshulam and Holmsen. -/
theorem IsNearPredLeray.exists_notMem {C X : Set (Finset α)} {d : ℕ}
    (h : IsNearPredLeray K d C) (hC : IsLowerSet C) (hX : IsLowerSet X) (hne : X.Nonempty)
    (hXd : ∀ m ≤ d, Acyc K X m)
    (hXσ : ∀ σ ∈ C, σ.Nonempty → ∀ m < d, Acyc K (Leray.induced X (univ \ σ)) m) :
    ∃ σ ∈ X, σ ∉ C := by
  refine exists_mem_notMem_of_link (K := K) hC hX hne fun σ hσ => ?_
  rcases σ.eq_empty_or_nonempty with rfl | hσne
  · refine ⟨d + 1, fun m hm => ?_, fun m hm => ?_⟩
    · rw [link_empty]
      exact h.1 m hm
    · have : induced X (univ \ ∅) = X := by
        ext s
        simp [mem_induced]
      rw [this]
      exact hXd m (by omega)
  · exact ⟨d, h.2 σ hσ hσne, hXσ σ hσ hσne⟩

/-- **Highly connected complexes and Leray complexes.** Let `C` and `X` be simplicial complexes on a
finite set `V`, given by their faces, where `X` has a face. Suppose that `C` is `(d - 1)`-Leray over
a field `K` and that for every face `σ` of `C` the subcomplex of `X` induced on `V ∖ σ` is
homologically `(d - 2)`-connected: its reduced homology with coefficients in `K` vanishes in the
degrees `-1, …, d - 2`. Then `X` is not contained in `C`. This is the second part of Theorem 3.2 of
arXiv:2607.06172, after Kalai and Meshulam. -/
theorem IsPredLeray.exists_notMem {C X : Set (Finset α)} {d : ℕ} (h : IsPredLeray K d C)
    (hC : IsLowerSet C) (hX : IsLowerSet X) (hne : X.Nonempty)
    (hXσ : ∀ σ ∈ C, ∀ m < d, Acyc K (Leray.induced X (univ \ σ)) m) : ∃ σ ∈ X, σ ∉ C :=
  exists_mem_notMem_of_link hC hX hne fun σ hσ => ⟨d, h σ hσ, hXσ σ hσ⟩

/-- The second part of Theorem 3.2 of arXiv:2607.06172 for `IsLeray`: let `C` be a `d`-Leray complex
on a finite set `V`, and let `X` be a complex with a face such that for every face `σ` of `C` the
subcomplex of `X` induced on `V ∖ σ` is homologically `(d - 1)`-connected. Then `X` is not contained
in `C`. -/
theorem IsLeray.exists_notMem {C X : Set (Finset α)} {d : ℕ} (h : IsLeray K d C)
    (hC : IsLowerSet C) (hX : IsLowerSet X) (hne : X.Nonempty)
    (hXσ : ∀ σ ∈ C, ∀ m ≤ d, Acyc K (Leray.induced X (univ \ σ)) m) : ∃ σ ∈ X, σ ∉ C :=
  ((isPredLeray_succ_iff hC C.toFinite).2 h).exists_notMem hC hX hne fun σ hσ m hm =>
    hXσ σ hσ m (Nat.lt_succ_iff.1 hm)

end TopComb.Leray
