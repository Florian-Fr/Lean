module

public import TopComb.MonomialIdeals.Monomial
public import TopComb.Leray.Join
public import TopComb.PolyhedralProducts.CardHomology

/-!
# Pairs of complexes without relative homology

For complexes `S' ⊆ S`, given as families of finite sets closed under subsets, the reduced homology
does not change if every chain of `S` with boundary in `S'` is homologous, relative to its boundary,
to a chain of `S'`. This condition can be verified on the fibers of the map `s ↦ s ∩ A` for a set
`A` of vertices.

* `TopComb.MonomialIdeals.IsRelAcyclic R S S'`: the pair `(S, S')` has no relative homology.
* `TopComb.MonomialIdeals.IsRelAcyclic.finrank_eq`: then the reduced homology groups of `S` and `S'`
  have the same dimensions.
* `TopComb.MonomialIdeals.isRelAcyclic_of_fibers`: **the fiber lemma**: the pair has no relative
  homology if for every `τ ⊆ A` the family of the sets `σ` disjoint from `A` with `σ ∪ τ ∈ S ∖ S'`
  has no reduced homology.

* `TopComb.MonomialIdeals.finrank_homologyOfCard_eq_of_fibers`: the form for a complex on the
  disjoint union of two sets of vertices.

This is an algebraic form of the matchings of discrete Morse theory and of the theorem on fibers of
D. Quillen, *Homotopy properties of the poset of nontrivial p-subgroups of a group*, Adv. Math. 28
(1978).
-/

@[expose] public section

open Finset Finsupp TopComb.SetChain TopComb.FaceRing

namespace TopComb.MonomialIdeals

variable {α : Type*} [LinearOrder α]

/-- The pair `(S, S')` has no relative homology: every chain of `S` with boundary in `S'` is a chain
of `S'` up to the boundary of a chain of `S`. -/
def IsRelAcyclic (R : Type*) [CommRing R] (S S' : Set (Finset α)) : Prop :=
  ∀ n z, supp R S n z → (∀ s, bd R z s ≠ 0 → s ∈ S') →
    ∃ y, supp R S (n + 1) y ∧ supp R S' n (z - bd R y)

section Ring

variable {R : Type*} [CommRing R] {S S' S'' : Set (Finset α)}

theorem isRelAcyclic_refl (S : Set (Finset α)) : IsRelAcyclic R S S := fun n z hz _ =>
  ⟨0, supp_zero R S (n + 1), by rwa [map_zero, sub_zero]⟩

theorem IsRelAcyclic.trans (h : IsRelAcyclic R S S') (h' : IsRelAcyclic R S' S'')
    (hsub : S' ⊆ S) (hsub' : S'' ⊆ S') : IsRelAcyclic R S S'' := by
  intro n z hz hbz
  obtain ⟨y, hy, hzy⟩ := h n z hz fun s hs => hsub' (hbz s hs)
  obtain ⟨y', hy', hzy'⟩ := h' n _ hzy (by rwa [map_sub, bd_bd, sub_zero])
  refine ⟨y + y', supp_add R hy (supp_mono R hsub hy'), ?_⟩
  rwa [map_add, ← sub_sub]

end Ring

section Field

variable {k : Type*} [Field k] {S S' : Set (Finset α)}

/-- **Invariance of the homology.** If the pair `(S, S')` has no relative homology, then the reduced
homology groups of `S'` and `S` have the same dimensions. -/
theorem IsRelAcyclic.finrank_eq (h : IsRelAcyclic k S S') (hsub : S' ⊆ S) (j : ℕ) :
    Module.finrank k (homologyOfCard k S j) = Module.finrank k (homologyOfCard k S' j) := by
  let i : cyclesOfCard k S' j →ₗ[k] cyclesOfCard k S j :=
    Submodule.inclusion (inf_le_inf_right _ (Finsupp.supported_mono fun s hs => ⟨hsub hs.1, hs.2⟩))
  let f : cyclesOfCard k S' j →ₗ[k] homologyOfCard k S j :=
    LinearMap.comp (cardClass (k := k) S j) i
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := cardClass_surjective S j y
    obtain ⟨y, hy, hzy⟩ := h j z.1 z.2.1 fun s hs => absurd (DFunLike.congr_fun z.2.2 s) hs
    refine ⟨⟨z.1 - bd k y, hzy, ?_⟩, ?_⟩
    · change bd k (z.1 - bd k y) = 0
      rw [map_sub, bd_bd, sub_zero]
      exact z.2.2
    · rw [← sub_eq_zero]
      change cardClass S j _ - cardClass S j z = 0
      rw [← map_sub]
      refine cardClass_eq_zero_iff.mpr ⟨-y, Submodule.neg_mem _ hy, ?_⟩
      change _ = (z.1 - bd k y) - z.1
      rw [map_neg]
      abel
  have hker : LinearMap.ker f = LinearMap.ker (cardClass (k := k) S' j) := by
    ext z
    have e1 : z ∈ LinearMap.ker f ↔ z.1 ∈ boundariesOfCard k S j := cardClass_eq_zero_iff
    have e2 : z ∈ LinearMap.ker (cardClass (k := k) S' j) ↔ z.1 ∈ boundariesOfCard k S' j :=
      cardClass_eq_zero_iff
    rw [e1, e2]
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨y, -, hwy⟩ := h (j + 1) w hw fun s hs => ((supp_iff k).mp z.2.1 s (by rwa [← hwz])).1
      exact ⟨_, hwy, by rw [map_sub, bd_bd, sub_zero, hwz]⟩
    · rintro ⟨w, hw, hwz⟩
      exact ⟨w, supp_mono k hsub hw, hwz⟩
  exact (equivOfKerEq (R := k) (Z := cyclesOfCard k S' j) (V := homologyOfCard k S j)
    (V' := homologyOfCard k S' j) f (cardClass (k := k) S' j) hf (cardClass_surjective S' j)
    hker).finrank_eq

end Field

/-! ### The fiber lemma -/

section Fibers

variable [Fintype α] {k : Type*} [Field k] {S S' : Set (Finset α)}

theorem exists_of_bd_ne_zero {z : Finset α →₀ k} {s : Finset α} (hs : bd k z s ≠ 0) :
    ∃ t, z t ≠ 0 ∧ s ⊆ t := by
  rw [bd_apply] at hs
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  exact ⟨_, right_ne_zero_of_mul hv, subset_insert v s⟩

/-- The coefficients of a chain at the sets that contain `τ`, with signs. -/
noncomputable def fiberChain (τ : Finset α) (z : Finset α →₀ k) : Finset α →₀ k :=
  Finsupp.equivFunOnFinite.symm fun σ => if Disjoint σ τ then coSign k τ σ * z (σ ∪ τ) else 0

theorem fiberChain_apply (τ : Finset α) (z : Finset α →₀ k) (σ : Finset α) :
    fiberChain τ z σ = if Disjoint σ τ then coSign k τ σ * z (σ ∪ τ) else 0 := rfl

/-- The coefficients of the boundary at the sets that contain `τ`. -/
theorem bd_fiberChain (τ : Finset α) (z : Finset α →₀ k) {σ : Finset α} (hσ : Disjoint σ τ) :
    bd k (fiberChain τ z) σ = coSign k τ σ * bd k z (σ ∪ τ) := by
  rw [bd_apply, bd_apply, Finset.mul_sum]
  refine (Finset.sum_subset (sdiff_subset_sdiff subset_rfl subset_union_left) ?_).symm.trans
    (Finset.sum_congr rfl fun v hv => ?_)
  · intro v hv hv'
    have h1 : v ∈ τ := by
      by_contra h2
      exact hv' (mem_sdiff.mpr ⟨mem_univ v, fun h3 => (mem_union.mp h3).elim
        (mem_sdiff.mp hv).2 h2⟩)
    rw [fiberChain_apply, ite_eq_right fun h2 => disjoint_left.mp h2 (mem_insert_self v σ) h1,
      mul_zero]
  · obtain ⟨hvσ, hvτ⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hv).2)
    have hdis : Disjoint (insert v σ) τ := disjoint_insert_left.mpr ⟨hvτ, hσ⟩
    rw [fiberChain_apply, ite_eq_left hdis, ← insert_union, sgn_union hdis, coSign, coSign,
      prod_insert hvσ]
    have := shiftSign_sq (k := k) τ v
    linear_combination (0 : k) * this

/-- The pair `(S, S')` has no relative homology if the sets in `S ∖ S'` contain a set `τ`, and the
family of the sets `σ` disjoint from `τ` with `σ ∪ τ ∈ S ∖ S'` has no reduced homology. -/
theorem isRelAcyclic_of_fiber (hS : IsLowerSet S) (hS' : IsLowerSet S') (τ : Finset α)
    (hτ : ∀ s ∈ S, s ∉ S' → τ ⊆ s) (hlow : ∀ s ∈ S, s ∉ S' → ∀ t ⊆ s, τ ⊆ t → t ∉ S')
    (hF : ∀ n, Acyc k {σ | Disjoint σ τ ∧ σ ∪ τ ∈ S ∧ σ ∪ τ ∉ S'} n) : IsRelAcyclic k S S' := by
  classical
  intro n z hz hbz
  have hz' := (supp_iff k).mp hz
  -- the part of `z` outside `S'`
  let z₁ := z.filter (· ∉ S')
  have hz₁ : ∀ s, z₁ s = if s ∉ S' then z s else 0 := fun s => rfl
  have hz₀ : supp k S' n (z - z₁) := (supp_iff k).mpr fun s hs => by
    rw [Finsupp.sub_apply, hz₁] at hs
    split_ifs at hs with h
    · rw [sub_zero] at hs
      exact ⟨h, (hz' s hs).2⟩
    · exact absurd (sub_self _) hs
  have hz₁S : ∀ s, z₁ s ≠ 0 → s ∈ S ∧ s ∉ S' ∧ s.card = n := fun s hs => by
    rw [hz₁] at hs
    split_ifs at hs with h
    · exact absurd rfl hs
    · exact ⟨(hz' s hs).1, h, (hz' s hs).2⟩
  have hbz₁ : ∀ s, bd k z₁ s ≠ 0 → s ∈ S' := fun s hs => by
    by_contra h
    have h1 : bd k z s = 0 := not_not.mp (mt (hbz s) h)
    have h2 : bd k (z - z₁) s = 0 := by
      by_contra h2
      obtain ⟨t, ht, hst⟩ := exists_of_bd_ne_zero h2
      exact h (hS' hst ((supp_iff k).mp hz₀ t ht).1)
    rw [map_sub, Finsupp.sub_apply, h1, zero_sub, neg_eq_zero] at h2
    exact hs h2
  by_cases hn : τ.card ≤ n
  swap
  · refine ⟨0, supp_zero k _ _, ?_⟩
    have : z₁ = 0 := by
      ext s
      by_contra hs
      obtain ⟨h1, h2, h3⟩ := hz₁S s hs
      have := card_le_card (hτ s h1 h2)
      omega
    rwa [map_zero, sub_zero, ← sub_zero z, ← this]
  have hc : supp k {σ | Disjoint σ τ ∧ σ ∪ τ ∈ S ∧ σ ∪ τ ∉ S'} (n - τ.card) (fiberChain τ z₁) :=
    (supp_iff k).mpr fun σ hσ => by
      rw [fiberChain_apply] at hσ
      split_ifs at hσ with h
      · obtain ⟨h1, h2, h3⟩ := hz₁S _ (right_ne_zero_of_mul hσ)
        rw [card_union_of_disjoint h] at h3
        exact ⟨⟨h, h1, h2⟩, by omega⟩
      · exact absurd rfl hσ
  have hbc : bd k (fiberChain τ z₁) = 0 := by
    ext σ
    by_contra hσ
    obtain ⟨ρ, hρ, hσρ⟩ := exists_of_bd_ne_zero hσ
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := (supp_iff k).mp hc ρ hρ
    have h4 : Disjoint σ τ := h1.mono_left hσρ
    rw [bd_fiberChain τ z₁ h4] at hσ
    exact hlow _ h2 h3 _ (union_subset_union_left hσρ) subset_union_right
      (hbz₁ _ (right_ne_zero_of_mul hσ))
  obtain ⟨d, hd, hdc⟩ := hF _ _ hc hbc
  have hd' := (supp_iff k).mp hd
  let y : Finset α →₀ k := Finsupp.equivFunOnFinite.symm fun s =>
    if τ ⊆ s then coSign k τ (s \ τ) * d (s \ τ) else 0
  have hy : ∀ s, y s = if τ ⊆ s then coSign k τ (s \ τ) * d (s \ τ) else 0 := fun s => rfl
  have hyd : fiberChain τ y = d := by
    ext σ
    rw [fiberChain_apply]
    split_ifs with h
    · rw [hy, ite_eq_left subset_union_right, union_sdiff_cancel_right h, ← mul_assoc,
        coSign_mul_self, one_mul]
    · by_contra h1
      exact h (hd' σ (Ne.symm h1)).1.1
  have hyS : supp k S (n + 1) y := (supp_iff k).mpr fun s hs => by
    rw [hy] at hs
    split_ifs at hs with h
    · obtain ⟨⟨-, h1, -⟩, h2⟩ := hd' _ (right_ne_zero_of_mul hs)
      rw [sdiff_union_of_subset h] at h1
      rw [card_sdiff_of_subset h] at h2
      have := card_le_card h
      exact ⟨h1, by omega⟩
    · exact absurd rfl hs
  refine ⟨y, hyS, ?_⟩
  have h1 : supp k S n (z - bd k y) :=
    supp_sub k hz (supp_bd k (Leray.isLowerSet_iff_forall_subset.mp hS) hyS)
  refine (supp_iff k).mpr fun s hs => ?_
  obtain ⟨h2, h3⟩ := (supp_iff k).mp h1 s hs
  refine ⟨?_, h3⟩
  by_contra h4
  refine hs ?_
  have h5 := hτ s h2 h4
  have h6 := bd_fiberChain (k := k) τ y (σ := s \ τ) sdiff_disjoint
  rw [hyd, hdc, fiberChain_apply, ite_eq_left sdiff_disjoint, sdiff_union_of_subset h5, hz₁,
    ite_eq_left h4] at h6
  rw [Finsupp.sub_apply, sub_eq_zero]
  have h7 := congrArg (coSign k τ (s \ τ) * ·) h6
  simpa only [← mul_assoc, coSign_mul_self, one_mul] using h7

/-- **The fiber lemma.** Let `S' ⊆ S` be complexes on a finite set of vertices, `A` a set of
vertices, and assume that the membership in `S'` of a set in `S` depends only on its intersection
with `A`. If for every `τ ⊆ A` that is in `S` and not in `S'` the family of the sets `σ` disjoint
from `A` with `σ ∪ τ ∈ S` has no reduced homology, then the pair `(S, S')` has no relative homology.
-/
theorem isRelAcyclic_of_fibers (hS : IsLowerSet S) (hS' : IsLowerSet S') (hsub : S' ⊆ S)
    (A : Finset α) (hA : ∀ s ∈ S, s ∩ A ∈ S' → s ∈ S')
    (hF : ∀ τ ⊆ A, τ ∈ S → τ ∉ S' → ∀ n, Acyc k {σ | Disjoint σ A ∧ σ ∪ τ ∈ S} n) :
    IsRelAcyclic k S S' := by
  classical
  -- the sets in `S` that are in `S'` or whose intersection with `A` is in `𝓕`
  let T : Finset (Finset α) → Set (Finset α) := fun 𝓕 => {s | s ∈ S' ∨ (s ∈ S ∧ s ∩ A ∈ 𝓕)}
  suffices h : ∀ n, ∀ 𝓕 : Finset (Finset α), 𝓕.card = n → (∀ s ∈ 𝓕, ∀ t ⊆ s, t ∈ 𝓕) →
      IsRelAcyclic k (T 𝓕) S' by
    have h1 := h _ A.powerset rfl fun s hs t ht =>
      mem_powerset.mpr (ht.trans (mem_powerset.mp hs))
    have h2 : T A.powerset = S := Set.ext fun s =>
      ⟨fun h => h.elim (fun h => hsub h) fun h => h.1,
        fun h => .inr ⟨h, mem_powerset.mpr inter_subset_right⟩⟩
    rwa [h2] at h1
  intro n
  induction n with
  | zero =>
    intro 𝓕 h𝓕 _
    obtain rfl := card_eq_zero.mp h𝓕
    have : T ∅ = S' := Set.ext fun s => ⟨fun h => h.elim id fun h => absurd h.2 (notMem_empty _),
      .inl⟩
    rw [this]
    exact isRelAcyclic_refl _
  | succ n ih =>
    intro 𝓕 h𝓕 hlow
    obtain ⟨τ, hτ, hmax⟩ := 𝓕.exists_maximal (card_pos.mp (by omega))
    have hmax' : ∀ s ∈ 𝓕, τ ⊆ s → s = τ := fun s hs h => (hmax hs h).antisymm h
    have hlow' : ∀ s ∈ 𝓕.erase τ, ∀ t ⊆ s, t ∈ 𝓕.erase τ := fun s hs t ht => by
      obtain ⟨h1, h2⟩ := mem_erase.mp hs
      refine mem_erase.mpr ⟨?_, hlow s h2 t ht⟩
      rintro rfl
      exact h1 (hmax' s h2 ht)
    have hTlow : ∀ 𝓕 : Finset (Finset α), (∀ s ∈ 𝓕, ∀ t ⊆ s, t ∈ 𝓕) → IsLowerSet (T 𝓕) :=
      fun 𝓕 h s t hts hs => hs.elim (fun h1 => .inl (hS' hts h1)) fun h1 =>
        .inr ⟨hS hts h1.1, h _ h1.2 _ (inter_subset_inter_right hts)⟩
    have hTsub : T (𝓕.erase τ) ⊆ T 𝓕 := fun s hs => hs.imp id fun h => ⟨h.1, mem_of_mem_erase h.2⟩
    have hdiff : ∀ s, s ∈ T 𝓕 → s ∉ T (𝓕.erase τ) → s ∈ S ∧ s ∉ S' ∧ s ∩ A = τ := fun s h1 h2 => by
      have h3 : s ∉ S' := fun h => h2 (.inl h)
      obtain ⟨h4, h5⟩ := h1.resolve_left h3
      exact ⟨h4, h3, by_contra fun h6 => h2 (.inr ⟨h4, mem_erase.mpr ⟨h6, h5⟩⟩)⟩
    refine IsRelAcyclic.trans ?_ (ih (𝓕.erase τ) (by rw [card_erase_of_mem hτ]; omega) hlow')
      hTsub fun s => .inl
    refine isRelAcyclic_of_fiber (hTlow 𝓕 hlow) (hTlow _ hlow') τ (fun s h1 h2 => ?_)
      (fun s h1 h2 t hts hτt h3 => ?_) fun m => ?_
    · rw [← (hdiff s h1 h2).2.2]
      exact inter_subset_left
    · obtain ⟨h4, h5, h6⟩ := hdiff s h1 h2
      have h7 : t ∩ A = τ := (h6 ▸ inter_subset_inter_right hts : t ∩ A ⊆ τ).antisymm
        (subset_inter hτt (h6 ▸ inter_subset_right))
      rcases h3 with h3 | h3
      · refine h5 (hA s h4 (hS' ?_ h3))
        rw [h6]
        exact hτt
      · exact (mem_erase.mp h3.2).1 h7
    · by_cases hτA : τ ⊆ A ∧ τ ∈ S ∧ τ ∉ S'
      · obtain ⟨h1, h2, h3⟩ := hτA
        convert hF τ h1 h2 h3 m using 1
        ext σ
        constructor
        · rintro ⟨h4, h5, h6⟩
          obtain ⟨h7, h8, h9⟩ := hdiff _ h5 h6
          refine ⟨disjoint_left.mpr fun v hv hvA => ?_, h7⟩
          have : v ∈ τ := h9 ▸ mem_inter.mpr ⟨mem_union_left _ hv, hvA⟩
          exact disjoint_left.mp h4 hv this
        · rintro ⟨h4, h5⟩
          have h7 : (σ ∪ τ) ∩ A = τ := by
            rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp h4, empty_union,
              inter_eq_left.mpr h1]
          refine ⟨h4.mono_right h1, .inr ⟨h5, by rwa [h7]⟩, ?_⟩
          rintro (h8 | h8)
          · exact h3 (hS' subset_union_right h8)
          · exact (mem_erase.mp h8.2).1 h7
      · have : {σ | Disjoint σ τ ∧ σ ∪ τ ∈ T 𝓕 ∧ σ ∪ τ ∉ T (𝓕.erase τ)} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun σ hσ => hτA ?_
          obtain ⟨h4, h5, h6⟩ := hdiff _ hσ.2.1 hσ.2.2
          have h7 : τ ⊆ A := h6 ▸ inter_subset_right
          exact ⟨h7, hS subset_union_right h4, fun h => h5 (hA _ h4 (by rwa [h6]))⟩
        rw [this]
        exact Leray.acyc_of_card_ne fun s hs => absurd hs (Set.notMem_empty s)

variable {β β' : Type*} [LinearOrder β] [LinearOrder β'] [Fintype β] [Fintype β']

omit [LinearOrder β'] in
/-- Let the vertices of `J` be divided into two classes, which are the images of `f` and `g`. If for
every nonempty set `t` in the second class the family of the sets in the first class whose union
with `t` is in `J` has no reduced homology, then `J` has the same homology as its faces in the first
class. -/
theorem finrank_homologyOfCard_first {J : Set (Finset α)} (hJ : IsLowerSet J) (h0 : ∅ ∈ J)
    {f : β → α} {g : β' → α} (hf : Function.Injective f)
    (hfg : ∀ x, x ∈ Set.range f ↔ x ∉ Set.range g)
    (h : ∀ t : Finset β', t.Nonempty → t.image g ∈ J →
      ∀ n, Acyc k {s : Finset β | s.image f ∪ t.image g ∈ J} n) (j : ℕ) :
    Module.finrank k (homologyOfCard k J j) =
      Module.finrank k (homologyOfCard k {s : Finset β | s.image f ∈ J} j) := by
  classical
  let J' : Set (Finset α) := {u | u ∈ J ∧ ∀ x ∈ u, x ∈ Set.range f}
  have hJ' : IsLowerSet J' := fun u u' hu h => ⟨hJ hu h.1, fun x hx => h.2 x (hu hx)⟩
  have hrange : ∀ u : Finset α, (∀ x ∈ u, x ∈ Set.range f) → ∃ s : Finset β, s.image f = u :=
    fun u hu => by
      obtain ⟨s, -, hs⟩ := subset_image_iff.mp
        (show u ⊆ univ.image f from fun x hx => by simpa using hu x hx)
      exact ⟨s, hs⟩
  have h1 : IsRelAcyclic k J J' := by
    refine isRelAcyclic_of_fibers hJ hJ' (fun u hu => hu.1) (univ.image g)
      (fun u hu hu' => ⟨hu, ?_⟩)
      fun τ hτ hτJ hτJ' n => ?_
    · intro x hx
      by_contra hxf
      obtain ⟨y, rfl⟩ := not_not.mp (mt (hfg x).mpr hxf)
      exact hxf (hu'.2 _ (mem_inter.mpr ⟨hx, mem_image_of_mem g (mem_univ y)⟩))
    · obtain ⟨t, -, rfl⟩ := subset_image_iff.mp hτ
      have ht : t.Nonempty := by
        by_contra ht
        rw [not_nonempty_iff_eq_empty.mp ht, image_empty] at hτJ'
        exact hτJ' ⟨h0, fun x hx => absurd hx (notMem_empty x)⟩
      refine (acyc_iff_of_image k hf (S := {s : Finset β | s.image f ∪ t.image g ∈ J})
        fun u => ?_).mpr (h t ht hτJ n)
      constructor
      · rintro ⟨hu, hu'⟩
        obtain ⟨s, rfl⟩ := hrange u fun x hx => (hfg x).mpr fun ⟨y, hy⟩ =>
          disjoint_left.mp hu hx (hy ▸ mem_image_of_mem g (mem_univ y))
        exact ⟨s, hu', rfl⟩
      · rintro ⟨s, hs, rfl⟩
        refine ⟨disjoint_left.mpr fun x hx hx' => ?_, hs⟩
        obtain ⟨y, -, rfl⟩ := mem_image.mp hx
        obtain ⟨z, -, hz⟩ := mem_image.mp hx'
        exact (hfg _).mp ⟨y, rfl⟩ ⟨z, hz⟩
  rw [h1.finrank_eq (fun u hu => hu.1) j]
  refine PolyhedralProducts.finrank_homologyOfCard_of_image hf
    (fun s hs t ht => hJ (image_subset_image ht) hs) (by rwa [Set.mem_ofPred_eq, image_empty])
    (fun u => ?_) j
  constructor
  · rintro ⟨hu, hu'⟩
    obtain ⟨s, rfl⟩ := hrange u hu'
    exact ⟨s, hu, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hs, fun x hx => by
      obtain ⟨y, -, rfl⟩ := mem_image.mp hx
      exact ⟨y, rfl⟩⟩

open Leray in
/-- **A two-sided fiber lemma.** Let `J` be a complex on the disjoint union of two finite sets of
vertices. If for every nonempty face `t` of `J` in one of the two sets the family of the sets `s` in
the other one with `s ∪ t ∈ J` has no reduced homology, then the subcomplexes of the faces in the
first set and of the faces in the second set have reduced homology of the same dimensions. For the
complex of the sets `s ∪ t` with a relation between all elements of `s` and `t`, this is the duality
of Dowker. -/
theorem finrank_homologyOfCard_eq_of_fibers {J : Set (Finset (β ⊕ₗ β'))} (hJ : IsLowerSet J)
    (h0 : ∅ ∈ J)
    (h1 : ∀ t : Finset β', t.Nonempty → t.image inrLex ∈ J →
      ∀ n, Acyc k {s : Finset β | s.image inlLex ∪ t.image inrLex ∈ J} n)
    (h2 : ∀ s : Finset β, s.Nonempty → s.image inlLex ∈ J →
      ∀ n, Acyc k {t : Finset β' | t.image inrLex ∪ s.image inlLex ∈ J} n) (j : ℕ) :
    Module.finrank k (homologyOfCard k {s : Finset β | s.image inlLex ∈ J} j) =
      Module.finrank k (homologyOfCard k {t : Finset β' | t.image inrLex ∈ J} j) := by
  refine (finrank_homologyOfCard_first hJ h0 inlLex_injective (fun x => ?_) h1 j).symm.trans
    (finrank_homologyOfCard_first hJ h0 inrLex_injective (fun x => ?_) h2 j)
  · rcases lexSum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact iff_of_true ⟨a, rfl⟩ fun ⟨b, hb⟩ => inlLex_ne_inrLex a b hb.symm
    · exact iff_of_false (fun ⟨a, ha⟩ => inlLex_ne_inrLex a b ha) (fun h => h ⟨b, rfl⟩)
  · rcases lexSum_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact iff_of_false (fun ⟨b, hb⟩ => inlLex_ne_inrLex a b hb.symm) (fun h => h ⟨a, rfl⟩)
    · exact iff_of_true ⟨b, rfl⟩ fun ⟨a, ha⟩ => inlLex_ne_inrLex a b ha

end Fibers

end TopComb.MonomialIdeals
