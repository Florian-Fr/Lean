module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.DehnSommerville
public import TopComb.CohenMacaulay.Purity
public import TopComb.CohenMacaulay.TopHomology

/-!
# Spheres are Eulerian

A complex `K` of dimension `d` is an *Eulerian sphere* (`PreAbstractSimplicialComplex.IsEulerianSphere`)
if `K` and the links of its faces have the Euler characteristics of spheres of the same dimension.
Such complexes satisfy the Dehn–Sommerville equations
(`PreAbstractSimplicialComplex.IsEulerianSphere.hNumber_sub_eq`).

* `TopComb.FaceNumbers.finrank_cyclesOfCard_zmod_two`: if every face of codimension one lies in exactly
  two facets and any two facets are joined by a sequence of adjacent facets, the group of top cycles
  modulo `2` has order two.
* `TopComb.FaceNumbers.isEulerianSphere_of_isCohenMacaulay_zmod_two`: **a finite pure complex that is
  Cohen–Macaulay over `𝔽₂` and in which each face of codimension one lies in exactly two facets is an
  Eulerian sphere**.
-/

@[expose] public section

open Finset PreAbstractSimplicialComplex TauCeti TauCeti.PreAbstractSimplicialComplex
  TopComb.SetChain

namespace TopComb.FaceNumbers

/-! ### Top cycles modulo two -/

section TopCycles

variable {ι : Type*} [LinearOrder ι] {S : Set (Finset ι)}

theorem bdFace_zmod_two_apply (τ ρ : Finset ι) :
    bdFace (ZMod 2) τ ρ = if ρ ⊆ τ ∧ τ.card = ρ.card + 1 then 1 else 0 := by
  have hsgn : ∀ v, sgn (ZMod 2) τ v = 1 := fun v => by
    rw [sgn, show (-1 : ZMod 2) = 1 from by decide, one_pow]
  rw [bdFace_apply]
  simp only [hsgn]
  split_ifs with h
  · obtain ⟨v, hv⟩ : ∃ v, τ \ ρ = {v} := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset h.1]; omega)
    have hvτ : v ∈ τ ∧ v ∉ ρ := Finset.mem_sdiff.mp (hv ▸ Finset.mem_singleton_self v)
    have herase : τ.erase v = ρ := by
      ext w
      rw [Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra h3
        exact h1 (Finset.mem_singleton.mp (hv ▸ Finset.mem_sdiff.mpr ⟨h2, h3⟩))
      · exact fun hw => ⟨fun h' => hvτ.2 (h' ▸ hw), h.1 hw⟩
    have hother : ∀ w ∈ τ, w ≠ v → (if τ.erase w = ρ then (1 : ZMod 2) else 0) = 0 := by
      intro w hw hwv
      refine ite_eq_right fun h' => ?_
      have hwρ : w ∈ ρ := herase ▸ Finset.mem_erase.mpr ⟨hwv, hw⟩
      rw [← h'] at hwρ
      exact Finset.notMem_erase w τ hwρ
    rw [Finset.sum_eq_single v hother fun h' => absurd hvτ.1 h', ite_eq_left herase]
  · refine Finset.sum_eq_zero fun v hv => ite_eq_right fun h' =>
      h ⟨by rw [← h']; exact Finset.erase_subset v τ, ?_⟩
    rw [← h', Finset.card_erase_of_mem hv]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    omega

/-- The value at `ρ` of the boundary modulo two of a chain on the faces with `n` vertices, if `ρ`
lies in exactly two of them. -/
theorem bd_zmod_two_apply {n : ℕ} {c : Finset ι →₀ ZMod 2} (hc : supp (ZMod 2) S n c)
    {ρ τ₁ τ₂ : Finset ι} (hρ : ρ.card + 1 = n) (hne : τ₁ ≠ τ₂)
    (hτ : {τ | τ ∈ S ∧ ρ ⊆ τ ∧ τ.card = n} = {τ₁, τ₂}) :
    bd (ZMod 2) c ρ = c τ₁ + c τ₂ := by
  have h1 : bd (ZMod 2) c ρ = ∑ τ ∈ c.support, c τ * bdFace (ZMod 2) τ ρ := by
    rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun τ _ => by rw [Finsupp.smul_apply, smul_eq_mul]
  have hmem : ∀ τ, τ ∈ S ∧ ρ ⊆ τ ∧ τ.card = n ↔ τ = τ₁ ∨ τ = τ₂ := fun τ => by
    have h := Set.ext_iff.mp hτ τ
    rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  have h2 : ∑ τ ∈ c.support, c τ * bdFace (ZMod 2) τ ρ =
      ∑ τ ∈ {τ₁, τ₂}, c τ * bdFace (ZMod 2) τ ρ := by
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
    · intro τ hτs hτn
      obtain ⟨hS, hcard⟩ := (supp_iff _).mp hc τ (Finsupp.mem_support_iff.mp hτs)
      rw [bdFace_zmod_two_apply, ite_eq_right, mul_zero]
      exact fun h => hτn (by simpa using (hmem τ).mp ⟨hS, h.1, hcard⟩)
    · intro τ _ hτs
      rw [Finsupp.notMem_support_iff.mp hτs, zero_mul]
  have h3 : ∀ τ, τ = τ₁ ∨ τ = τ₂ → bdFace (ZMod 2) τ ρ = 1 := fun τ h => by
    obtain ⟨-, hs, hcard⟩ := (hmem τ).mpr h
    rw [bdFace_zmod_two_apply, ite_eq_left ⟨hs, by omega⟩]
  rw [h1, h2, Finset.sum_pair hne, h3 _ (.inl rfl), h3 _ (.inr rfl), mul_one, mul_one]

/-- **The top cycles modulo two of a closed strongly connected pseudomanifold.** If each face with
`n - 1` vertices lies in exactly two faces with `n` vertices, and any two faces with `n` vertices are
joined by a sequence in which neighbours have `n - 1` common vertices, then the space of cycles
modulo two on the faces with `n` vertices is one-dimensional. -/
theorem finrank_cyclesOfCard_zmod_two (hfin : S.Finite) (hS : ∀ s ∈ S, ∀ t ⊆ s, t ∈ S) {n : ℕ}
    {σ₀ : Finset ι} (hσ₀ : σ₀ ∈ faces S n)
    (h2 : ∀ ρ ∈ S, ρ.card + 1 = n → {τ | τ ∈ S ∧ ρ ⊆ τ ∧ τ.card = n}.ncard = 2)
    (hconn : ∀ τ ∈ faces S n, Relation.ReflTransGen
      (fun σ τ => σ ∈ faces S n ∧ τ ∈ faces S n ∧ n ≤ (σ ∩ τ).card + 1) σ₀ τ) :
    Module.finrank (ZMod 2) (cyclesOfCard (ZMod 2) S n) = 1 := by
  have hf : (faces S n).Finite := hfin.subset fun s hs => hs.1
  -- The sum of all facets.
  let c₀ : Finset ι →₀ ZMod 2 := Finsupp.indicator hf.toFinset fun _ _ => 1
  have hc₀ : ∀ τ ∈ faces S n, c₀ τ = 1 := fun τ hτ =>
    Finsupp.indicator_of_mem (hf.mem_toFinset.mpr hτ) _
  have hc₀' : ∀ τ ∉ faces S n, c₀ τ = 0 := fun τ hτ =>
    Finsupp.indicator_of_notMem (fun h => hτ (hf.mem_toFinset.mp h)) _
  have hc₀s : supp (ZMod 2) S n c₀ := (supp_iff _).mpr fun τ hτ => by
    by_contra h
    exact hτ (hc₀' τ h)
  have hcyc : c₀ ∈ cyclesOfCard (ZMod 2) S n := by
    refine ⟨hc₀s, ?_⟩
    refine LinearMap.mem_ker.mpr (Finsupp.ext fun ρ => ?_)
    by_cases hρ : ρ ∈ S ∧ ρ.card + 1 = n
    · obtain ⟨τ₁, τ₂, hne, hτ⟩ := Set.ncard_eq_two.mp (h2 ρ hρ.1 hρ.2)
      have hmem : ∀ τ, τ = τ₁ ∨ τ = τ₂ → c₀ τ = 1 := fun τ h => by
        have : τ ∈ {τ | τ ∈ S ∧ ρ ⊆ τ ∧ τ.card = n} := hτ ▸ h
        exact hc₀ τ ⟨this.1, this.2.2⟩
      rw [bd_zmod_two_apply hc₀s hρ.2 hne hτ, hmem _ (.inl rfl), hmem _ (.inr rfl)]
      exact CharTwo.add_self_eq_zero 1
    · rw [bd, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      obtain ⟨hτS, hcard⟩ := (supp_iff _).mp hc₀s τ (Finsupp.mem_support_iff.mp hτ)
      rw [Finsupp.smul_apply, bdFace_zmod_two_apply,
        ite_eq_right fun h => hρ ⟨hS τ hτS ρ h.1, by omega⟩, smul_zero]
  refine finrank_eq_one (⟨c₀, hcyc⟩ : cyclesOfCard (ZMod 2) S n) (fun h => ?_)
    fun c => ⟨c.1 σ₀, ?_⟩
  · have h1 : c₀ σ₀ = 0 := DFunLike.congr_fun (congrArg Subtype.val h) σ₀
    rw [hc₀ σ₀ hσ₀] at h1
    exact one_ne_zero h1
  · -- A cycle is constant along the sequences of adjacent facets.
    obtain ⟨c, hcs, hbd⟩ := c
    have hconst : ∀ τ ∈ faces S n, c τ = c σ₀ := by
      intro τ hτ
      induction hconn τ hτ with
      | refl => rfl
      | @tail σ τ _ hστ ih =>
        rw [← ih hστ.1]
        obtain ⟨⟨hσS, hσc⟩, ⟨hτS, hτc⟩, hcard⟩ := hστ
        rcases eq_or_ne σ τ with rfl | hne
        · rfl
        have hlt : (σ ∩ τ).card < n := by
          rw [← hσc]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
            fun h => hne (Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.mp h) ?_)⟩)
          rw [hσc, hτc]
        have hρ : (σ ∩ τ).card + 1 = n := by omega
        obtain ⟨τ₁, τ₂, hne', hτ'⟩ :=
          Set.ncard_eq_two.mp (h2 _ (hS σ hσS _ Finset.inter_subset_left) hρ)
        have h1 : σ = τ₁ ∨ σ = τ₂ := by
          have : σ ∈ ({τ₁, τ₂} : Set (Finset ι)) := hτ' ▸ ⟨hσS, Finset.inter_subset_left, hσc⟩
          simpa using this
        have h3 : τ = τ₁ ∨ τ = τ₂ := by
          have : τ ∈ ({τ₁, τ₂} : Set (Finset ι)) := hτ' ▸ ⟨hτS, Finset.inter_subset_right, hτc⟩
          simpa using this
        have h4 : c τ₁ + c τ₂ = 0 := by
          rw [← bd_zmod_two_apply hcs hρ hne' hτ', LinearMap.mem_ker.mp hbd]
          rfl
        have h5 : c τ₁ = c τ₂ := by rw [← sub_eq_zero, CharTwo.sub_eq_add, h4]
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl
        · rfl
        · exact h5.symm
        · exact h5
        · rfl
    refine Subtype.ext (Finsupp.ext fun τ => ?_)
    change c σ₀ * c₀ τ = c τ
    by_cases hτ : τ ∈ faces S n
    · rw [hc₀ τ hτ, mul_one, hconst τ hτ]
    · rw [hc₀' τ hτ, mul_zero]
      by_contra h
      exact hτ ((supp_iff _).mp hcs τ (Ne.symm h))

end TopCycles

/-! ### Eulerian spheres -/

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι} {d : ℕ}

/-- The reduced Euler characteristic of a finite complex as an alternating sum. -/
theorem one_sub_eulerChar_eq_sum (hK : K.faces.Finite) {n : ℕ} (hn : ∀ σ ∈ K, σ.card ≤ n) :
    1 - K.eulerChar = ∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * ((faces (augFaces K) j).ncard : ℤ) := by
  have h1 : 1 - K.eulerChar = -K.reducedEulerChar := by rw [reducedEulerChar_def]; ring
  rcases n with _ | n
  · have h2 : faces (augFaces K) 1 = ∅ := Set.eq_empty_of_forall_notMem fun s hs => by
      rcases hs.1 with rfl | h'
      · exact absurd hs.2 (by simp)
      · exact absurd (hn s h') (by rw [hs.2]; omega)
    rw [h1, neg_reducedEulerChar_eq_sum_ncard hK (d := 0) fun σ hσ => (hn σ hσ).trans zero_le_one,
      Finset.sum_range_succ, h2, Set.ncard_empty, Nat.cast_zero, mul_zero, add_zero]
  · rw [h1, neg_reducedEulerChar_eq_sum_ncard hK hn]

/-- If the reduced homology modulo two vanishes below the top degree, each face of codimension one
lies in exactly two facets, and any two facets are joined by a sequence of adjacent facets, the
complex has the Euler characteristic of a sphere. -/
theorem one_sub_eulerChar_eq [DecidableEq ι] (hK : K.faces.Finite) {n : ℕ}
    (hn : ∀ σ ∈ K, σ.card ≤ n) (hac : IsAcyclicBelow (ZMod 2) K n) {σ₀ : Finset ι}
    (hσ₀ : σ₀ ∈ augFaces K) (hc : σ₀.card = n)
    (h2 : ∀ ρ ∈ augFaces K, ρ.card + 1 = n → {τ | τ ∈ augFaces K ∧ ρ ⊆ τ ∧ τ.card = n}.ncard = 2)
    (hconn : ∀ τ ∈ augFaces K, τ.card = n → Relation.ReflTransGen
      (fun σ τ => (σ ∈ augFaces K ∧ σ.card = n) ∧ (τ ∈ augFaces K ∧ τ.card = n) ∧
        n ≤ (σ ∩ τ).card + 1) σ₀ τ) :
    1 - K.eulerChar = (-1) ^ n := by
  obtain ⟨o⟩ := exists_linearOrder ι
  have hdec : ‹DecidableEq ι› = o.toDecidableEq := Subsingleton.elim _ _
  subst hdec
  have hfin : (augFaces K).Finite := (hK.insert ∅).subset fun σ hσ => hσ
  have h1 := finrank_cyclesOfCard (k := ZMod 2) augFaces_down hfin (isAcyclicBelow_iff.mp hac)
  rw [finrank_cyclesOfCard_zmod_two hfin augFaces_down ⟨hσ₀, hc⟩ h2
    fun τ hτ => hconn τ hτ.1 hτ.2] at h1
  rw [one_sub_eulerChar_eq_sum hK hn, ← h1, Nat.cast_one, mul_one]

/-- The condition on the faces of codimension one passes to links. -/
theorem ncard_link_eq_two [DecidableEq ι] {n : ℕ}
    (h2 : ∀ ρ ∈ augFaces K, ρ.card + 1 = n → {τ | τ ∈ augFaces K ∧ ρ ⊆ τ ∧ τ.card = n}.ncard = 2)
    {σ : Finset ι} (hσ : σ ∈ augFaces K) (hσn : σ.card ≤ n) :
    ∀ ρ ∈ augFaces (link K σ), ρ.card + 1 = n - σ.card →
      {τ | τ ∈ augFaces (link K σ) ∧ ρ ⊆ τ ∧ τ.card = n - σ.card}.ncard = 2 := by
  intro ρ hρ hc
  obtain ⟨hdis, hρσ⟩ := (mem_augFaces_link hσ).mp hρ
  rw [← h2 (ρ ∪ σ) hρσ (by rw [Finset.card_union_of_disjoint hdis]; omega)]
  refine Set.ncard_congr (fun τ _ => τ ∪ σ) ?_ ?_ ?_
  · rintro τ ⟨hτ, hs, hτc⟩
    obtain ⟨h1, h3⟩ := (mem_augFaces_link hσ).mp hτ
    exact ⟨h3, Finset.union_subset_union_left hs,
      by rw [Finset.card_union_of_disjoint h1]; omega⟩
  · rintro τ τ' ⟨hτ, -, -⟩ ⟨hτ', -, -⟩ h
    rw [← Finset.union_sdiff_cancel_right ((mem_augFaces_link hσ).mp hτ).1, h,
      Finset.union_sdiff_cancel_right ((mem_augFaces_link hσ).mp hτ').1]
  · rintro τ ⟨hτ, hs, hτc⟩
    have hστ : σ ⊆ τ := Finset.subset_union_right.trans hs
    refine ⟨τ \ σ, ⟨(mem_augFaces_link hσ).mpr ⟨Finset.sdiff_disjoint, ?_⟩, ?_, ?_⟩, ?_⟩
    · rwa [Finset.sdiff_union_of_subset hστ]
    · exact Finset.subset_sdiff.mpr ⟨Finset.subset_union_left.trans hs, hdis⟩
    · rw [Finset.card_sdiff_of_subset hστ, hτc]
    · exact Finset.sdiff_union_of_subset hστ

/-- **Cohen–Macaulay pseudomanifolds modulo two are Eulerian spheres.** Let `K` be a finite pure
complex of dimension `d` that is Cohen–Macaulay over `𝔽₂`, such that each face with `d` vertices
(the empty face, if `d = 0`) lies in exactly two faces with `d + 1` vertices. Then `K` and the links
of its faces have the Euler characteristics of spheres. These complexes are the spheres in the sense
of homology modulo two. -/
theorem isEulerianSphere_of_isCohenMacaulay_zmod_two [DecidableEq ι]
    (hCM : IsCohenMacaulay (ZMod 2) K) (hK : K.faces.Finite) (hpure : K.IsPure d) (hne : K ≠ ⊥)
    (h2 : ∀ ρ ∈ augFaces K, ρ.card = d →
      {τ | τ ∈ augFaces K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.ncard = 2) :
    K.IsEulerianSphere (d + 1) := by
  have h2' : ∀ ρ ∈ augFaces K, ρ.card + 1 = d + 1 →
      {τ | τ ∈ augFaces K ∧ ρ ⊆ τ ∧ τ.card = d + 1}.ncard = 2 := fun ρ hρ hc =>
    h2 ρ hρ (Nat.succ_injective hc)
  have key : ∀ σ ∈ augFaces K, 1 - (link K σ).eulerChar = (-1 : ℤ) ^ (d + 1 - σ.card) := by
    intro σ hσ
    have hσd : σ.card ≤ d + 1 := hσ.elim (fun h => by simp [h]) hpure.card_le
    have hfin : (link K σ).faces.Finite := hK.subset fun τ hτ => (mem_link.mp hτ).1
    have hle : ∀ τ ∈ link K σ, τ.card ≤ d + 1 - σ.card := by
      intro τ hτ
      obtain ⟨h1, h3⟩ := (mem_link_iff_of_nonempty
        ((link K σ).isRelLowerSet_faces hτ).1).mp hτ
      have := hpure.card_le h3
      rw [Finset.card_union_of_disjoint h1] at this
      omega
    have hac := (isCohenMacaulay_iff_of_isPure hpure hne).mp hCM σ hσ
    rcases Nat.eq_or_lt_of_le hσd with hσd' | hσd'
    · refine one_sub_eulerChar_eq hfin hle hac empty_mem_augFaces (by rw [hσd']; simp)
        (ncard_link_eq_two h2' hσ hσd) fun τ _ hτ => ?_
      rw [hσd', Nat.sub_self, Finset.card_eq_zero] at hτ
      rw [hτ]
    · obtain ⟨τ₀, hτ₀, hτc⟩ := exists_mem_link_card_eq hpure hne hσ (Nat.lt_succ_iff.mp hσd')
      have hpure' : (link K σ).IsPure (d - σ.card) := by
        have hmax : Maximal (· ∈ link K σ) τ₀ := ⟨hτ₀, fun τ hτ hs =>
          (Finset.eq_of_subset_of_card_le hs (by rw [hτc]; exact hle τ hτ)).ge⟩
        have := (hCM.link σ).isPure hmax
        rwa [hτc, show d + 1 - σ.card - 1 = d - σ.card by omega] at this
      have hn : d + 1 - σ.card = d - σ.card + 1 := by omega
      refine one_sub_eulerChar_eq hfin hle hac (.inr hτ₀) hτc
        (ncard_link_eq_two h2' hσ hσd) fun τ hτ hc => ?_
      have hτ' : τ ∈ link K σ :=
        (mem_augFaces_of_nonempty (Finset.card_pos.mp (by omega))).mp hτ
      refine Relation.ReflTransGen.mono ?_ _ _
        ((hCM.link σ).facet_reachable hpure' hτ₀ hτ' (by omega) (by omega))
      rintro α β ⟨h1, h3, h4, h5, h6⟩
      exact ⟨⟨.inr h1, by omega⟩, ⟨.inr h3, by omega⟩, by omega⟩
  refine (isEulerianSphere_def K _).mpr ⟨hK, fun σ hσ => hpure.card_le hσ, ?_,
    fun σ hσ => key σ (.inr hσ)⟩
  have := key ∅ empty_mem_augFaces
  rwa [link_empty, Finset.card_empty, Nat.sub_zero] at this

end TopComb.FaceNumbers
