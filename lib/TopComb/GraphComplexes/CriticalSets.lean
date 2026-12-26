module

public import TopComb.Morse.LinkDeletion

/-!
# Acyclic matchings inside a family of finite sets

Let `𝓕` be a family of finite subsets of a set `ι`, for instance the family of the edge sets of the
graphs with a given property. `TopComb.HasCriticalSets 𝓕 C` means that there is an acyclic matching
of the finite subsets of `ι` which pairs only members of `𝓕`, and whose critical members of `𝓕` are
the members that belong to `C`. The family contains the empty set if it comes from a simplicial
complex, so the empty set takes part in the matching. This makes it possible to treat families that
are not closed under subsets, for instance the fibres of a monotone map.

* `TopComb.HasCriticalSets.of_toggle`: if a family is closed under adding and removing `x`, then all
  its members can be paired.
* `TopComb.HasCriticalSets.patch`: matchings on the fibres of a monotone map.
* `TopComb.HasCriticalSets.image`: the sets `s ∪ f(τ)` for an injective map `f` and a fixed set `s`.
* `TopComb.HasCriticalSets.union_insert`: the sets with and without a fixed element.
* `TopComb.HasCriticalSets.sum_neg_one_pow`: the sum of the signs of the members of a family is the
  sum of the signs of the critical members.
* `TopComb.HasCriticalSets.hasSphereMatching`: if the family consists of the empty set and the faces
  of a complex `K`, and all critical sets have `d + 1` elements, then `K` has a matching with one
  critical vertex and these critical faces of dimension `d`, so `K` is a wedge of spheres.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 11.1, pp. 179–187.
-/

@[expose] public section

open TauCeti.SetLike PreAbstractSimplicialComplex

namespace TopComb

open PosetMatching

universe u v

variable {ι : Type u} {κ : Type v}

/-- There is an acyclic matching of finite subsets of `ι` that pairs only members of `𝓕`, such that
a member of `𝓕` is critical if and only if it belongs to `C`. -/
def HasCriticalSets (𝓕 C : Set (Finset ι)) : Prop :=
  ∃ N : PosetMatching (Finset ι), N.IsAcyclic ∧ ∀ σ, σ ∈ N.critical ↔ (σ ∈ 𝓕 → σ ∈ C)

namespace HasCriticalSets

variable {𝓕 𝓕' C C' : Set (Finset ι)}

/-- Only the members of the family matter. -/
theorem congr (h : HasCriticalSets 𝓕 C) (h𝓕 : ∀ σ, σ ∈ 𝓕' ↔ σ ∈ 𝓕)
    (hC : ∀ σ ∈ 𝓕, σ ∈ C' ↔ σ ∈ C) : HasCriticalSets 𝓕' C' := by
  obtain ⟨N, hN, hcrit⟩ := h
  exact ⟨N, hN, fun σ => (hcrit σ).trans (by
    rw [h𝓕]
    exact forall_congr' fun hσ => (hC σ hσ).symm)⟩

/-- **Toggling an element.** If the family is closed under adding and removing `x`, all its members
are paired. -/
theorem of_toggle [DecidableEq ι] (x : ι) (h : ∀ σ ∈ 𝓕, insert x σ ∈ 𝓕 ∧ σ.erase x ∈ 𝓕) :
    HasCriticalSets 𝓕 ∅ := by
  classical
  let N : PosetMatching (Finset ι) :=
    { lower := {σ | σ ∈ 𝓕 ∧ x ∉ σ}
      up := fun σ => if σ ∈ 𝓕 ∧ x ∉ σ then insert x σ else σ
      covBy_up := fun σ hσ => by
        rw [ite_eq_left (show σ ∈ 𝓕 ∧ x ∉ σ from hσ)]
        exact Finset.covBy_insert hσ.2
      up_notMem := fun σ hσ h => by
        rw [ite_eq_left (show σ ∈ 𝓕 ∧ x ∉ σ from hσ)] at h
        exact h.2 (Finset.mem_insert_self x σ)
      injOn_up := fun σ hσ τ hτ e => by
        simp only [ite_eq_left (show σ ∈ 𝓕 ∧ x ∉ σ from hσ),
          ite_eq_left (show τ ∈ 𝓕 ∧ x ∉ τ from hτ)] at e
        rw [← Finset.erase_insert hσ.2, e, Finset.erase_insert hτ.2]
      up_of_notMem := fun σ hσ => ite_eq_right hσ }
  have hup : ∀ σ ∈ N.lower, N.up σ = insert x σ := fun σ hσ => ite_eq_left hσ
  refine ⟨N, isAcyclic_of_monotone (f := fun σ => σ.erase x)
    (fun σ τ h => Finset.erase_subset_erase x h) (fun σ hσ => ?_) (fun σ τ h e => h.2.2.1 ?_),
    fun σ => ?_⟩
  · rw [hup σ hσ, Finset.erase_insert_eq_erase]
  · simpa [Finset.erase_eq_of_notMem h.1.2, Finset.erase_eq_of_notMem h.2.1.2] using e
  · constructor
    · rintro ⟨h₁, h₂⟩ hσ
      by_cases hx : x ∈ σ
      · have hl : σ.erase x ∈ N.lower := ⟨(h σ hσ).2, Finset.notMem_erase x σ⟩
        exact (h₂ ⟨_, hl, by rw [hup _ hl, Finset.insert_erase hx]⟩).elim
      · exact (h₁ ⟨hσ, hx⟩).elim
    · intro hσ
      refine ⟨fun hl => hσ hl.1, ?_⟩
      rintro ⟨τ, hτ, rfl⟩
      rw [hup τ hτ] at hσ
      exact hσ (h τ hτ.1).1

/-- A family in which every member is critical. -/
theorem of_subset (h : 𝓕 ⊆ C) : HasCriticalSets 𝓕 C :=
  ⟨default, fun σ hσ => by
    have key : ∀ τ, ¬ Relation.TransGen (default : PosetMatching (Finset ι)).Step σ τ := by
      intro τ hτ
      cases hτ with
      | single h => exact h.1
      | tail _ h => exact h.1
    exact key σ hσ, fun σ => iff_of_true ⟨id, by rintro ⟨_, ⟨⟩, _⟩⟩ fun hσ => h hσ⟩

/-- **Patchwork.** Matchings on the fibres of a monotone map give a matching on the family. -/
theorem patch {Q : Type*} [PartialOrder Q] (φ : Finset ι →o Q)
    (h : ∀ q, HasCriticalSets {σ | σ ∈ 𝓕 ∧ φ σ = q} C) : HasCriticalSets 𝓕 C := by
  choose N hN hcrit using h
  refine ⟨PosetMatching.patch φ fun q => (N q).restrict (φ ⁻¹' {q}),
    isAcyclic_patch fun q => (hN q).comap _, fun σ => ?_⟩
  have hinv : (N (φ σ)).IsInvariant (φ ⁻¹' {φ σ}) :=
    isInvariant_of_forall_notMem_critical fun τ hτ => by
      rw [hcrit] at hτ
      push Not at hτ
      exact hτ.1.2
  rw [mem_critical_patch rfl, hinv.mem_critical_restrict, hcrit]
  exact ⟨fun h hσ => h ⟨hσ, rfl⟩, fun h hσ => h hσ.1⟩

/-- **The sets `s ∪ f(τ)`.** Let `f` be an injective map and `s` a finite set that does not meet
the image of `f`. A matching on a family of subsets of `κ` gives one on the family of the sets
`s ∪ f(τ)`. -/
theorem image [DecidableEq ι] {𝓕 C : Set (Finset κ)} (h : HasCriticalSets 𝓕 C) (f : κ ↪ ι)
    (s : Finset ι) (hs : ∀ k, f k ∉ s) :
    HasCriticalSets ((fun τ => s ∪ τ.map f) '' 𝓕) ((fun τ => s ∪ τ.map f) '' C) := by
  classical
  obtain ⟨N, hN, hcrit⟩ := h
  -- the sets between `s` and `s ∪ range f` are a fibre of a monotone map
  let φ : Finset ι →o Prop × Prop := ⟨fun σ => (s ⊆ σ, ∃ x ∈ σ, x ∉ s ∧ ∀ k, f k ≠ x),
    fun σ τ h => ⟨fun h' => h'.trans h, fun ⟨x, hx, h'⟩ => ⟨x, h hx, h'⟩⟩⟩
  have hφ : ∀ σ, φ σ = (True, False) ↔ ∃ τ : Finset κ, s ∪ τ.map f = σ := by
    intro σ
    constructor
    · intro hσ
      have h₁ : s ⊆ σ := of_eq_true (congrArg Prod.fst hσ)
      have h₂ : ¬ ∃ x ∈ σ, x ∉ s ∧ ∀ k, f k ≠ x := of_eq_false (congrArg Prod.snd hσ)
      push Not at h₂
      refine ⟨σ.preimage f f.injective.injOn, ?_⟩
      ext x
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro (hx | ⟨k, hk, rfl⟩)
        exacts [h₁ hx, hk]
      · intro hx
        by_cases hxs : x ∈ s
        · exact .inl hxs
        · obtain ⟨k, rfl⟩ := h₂ x hx hxs
          exact .inr ⟨k, hx, rfl⟩
    · rintro ⟨τ, rfl⟩
      refine Prod.ext (eq_true Finset.subset_union_left) (eq_false ?_)
      rintro ⟨x, hx, hxs, hk⟩
      rcases Finset.mem_union.1 hx with hx | hx
      · exact hxs hx
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hx
        exact hk k rfl
  have hle : ∀ τ τ' : Finset κ, s ∪ τ.map f ⊆ s ∪ τ'.map f ↔ τ ⊆ τ' := by
    refine fun τ τ' => ⟨fun h k hk => ?_, fun h =>
      Finset.union_subset_union_right (Finset.map_subset_map.2 h)⟩
    have := h (Finset.mem_union_right _ (Finset.mem_map_of_mem f hk))
    rcases Finset.mem_union.1 this with h' | h'
    · exact (hs k h').elim
    · obtain ⟨k', hk', e⟩ := Finset.mem_map.1 h'
      exact f.injective e ▸ hk'
  have hinj : ∀ τ τ' : Finset κ, s ∪ τ.map f = s ∪ τ'.map f → τ = τ' := fun τ τ' e =>
    Finset.Subset.antisymm ((hle _ _).1 e.subset) ((hle _ _).1 e.superset)
  let g : (φ ⁻¹' {(True, False)} : Set (Finset ι)) → Finset κ := fun σ => ((hφ σ.1).1 σ.2).choose
  have hg : ∀ σ, s ∪ (g σ).map f = σ.1 := fun σ => ((hφ σ.1).1 σ.2).choose_spec
  let e : (φ ⁻¹' {(True, False)} : Set (Finset ι)) ↪o Finset κ :=
    OrderEmbedding.ofMapLEIff g fun σ σ' => by
      rw [← hle, hg, hg]
      exact Iff.rfl
  have he : N.IsInvariant (Set.range e) := by
    refine isInvariant_of_forall_notMem_critical fun τ _ => ?_
    exact ⟨⟨s ∪ τ.map f, (hφ _).2 ⟨τ, rfl⟩⟩, hinj _ _ (hg _)⟩
  let M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set (Finset ι)) := fun q =>
    if h : q = (True, False) then h ▸ N.comap e else default
  have hM : M (True, False) = N.comap e := dite_eq_left rfl
  have hM' : ∀ q, q ≠ (True, False) → M q = default := fun q hq => dite_eq_right hq
  refine ⟨PosetMatching.patch φ M, isAcyclic_patch fun q => ?_, fun σ => ?_⟩
  · by_cases hq : q = (True, False)
    · subst hq
      exact hM ▸ hN.comap e
    · rw [hM' q hq]
      intro a ha
      cases ha with
      | single h => exact h.1
      | tail _ h => exact h.2.1
  · by_cases hσ : φ σ = (True, False)
    · rw [mem_critical_patch hσ, hM, mem_critical_comap_of_isInvariant he, hcrit]
      have h' : s ∪ (g ⟨σ, hσ⟩).map f = σ := hg ⟨σ, hσ⟩
      have key : ∀ D : Set (Finset κ), σ ∈ (fun τ => s ∪ τ.map f) '' D ↔ g ⟨σ, hσ⟩ ∈ D :=
        fun D => ⟨fun ⟨τ, hτ, e⟩ => hinj τ _ (e.trans h'.symm) ▸ hτ, fun h => ⟨_, h, h'⟩⟩
      rw [key, key]
      exact Iff.rfl
    · rw [mem_critical_patch rfl, hM' _ hσ]
      refine iff_of_true ⟨id, by rintro ⟨_, ⟨⟩, _⟩⟩ ?_
      rintro ⟨τ, -, rfl⟩
      exact (hσ ((hφ _).2 ⟨τ, rfl⟩)).elim

/-- **Sets with and without a fixed element `e`.** Let `𝓕` and `𝓕'` be families of sets that do not
contain `e`. Matchings on `𝓕` and on `𝓕'` give one on the family of the members of `𝓕` and the sets
`σ ∪ {e}` for `σ` in `𝓕'`. -/
theorem union_insert [DecidableEq ι] {e : ι} (h : HasCriticalSets 𝓕 C) (h' : HasCriticalSets 𝓕' C')
    (h𝓕 : ∀ σ ∈ 𝓕, e ∉ σ) (h𝓕' : ∀ σ ∈ 𝓕', e ∉ σ) :
    HasCriticalSets {σ | (e ∉ σ ∧ σ ∈ 𝓕) ∨ (e ∈ σ ∧ σ.erase e ∈ 𝓕')}
      {σ | (e ∉ σ ∧ σ ∈ C) ∨ (e ∈ σ ∧ σ.erase e ∈ C')} := by
  classical
  obtain ⟨N, hN, hcrit⟩ := h
  obtain ⟨N', hN', hcrit'⟩ := h'
  let φ : Finset ι →o Prop := ⟨fun σ => e ∈ σ, fun _ _ h h' => h h'⟩
  let g₀ : (φ ⁻¹' {False} : Set (Finset ι)) ↪o Finset ι := OrderEmbedding.subtype _
  let g₁ : (φ ⁻¹' {True} : Set (Finset ι)) ↪o Finset ι :=
    OrderEmbedding.ofMapLEIff (fun σ => σ.1.erase e) fun σ τ => by
      have hσ : e ∈ σ.1 := of_eq_true σ.2
      have hτ : e ∈ τ.1 := of_eq_true τ.2
      refine ⟨fun h => ?_, Finset.erase_subset_erase e⟩
      rw [← Subtype.coe_le_coe, ← Finset.insert_erase hσ, ← Finset.insert_erase hτ]
      exact Finset.insert_subset_insert e h
  have h₀ : N.IsInvariant (Set.range g₀) := isInvariant_of_forall_notMem_critical fun σ hσ => by
    rw [hcrit] at hσ
    push Not at hσ
    exact ⟨⟨σ, eq_false (h𝓕 σ hσ.1)⟩, rfl⟩
  have h₁ : N'.IsInvariant (Set.range g₁) := isInvariant_of_forall_notMem_critical fun σ hσ => by
    rw [hcrit'] at hσ
    push Not at hσ
    exact ⟨⟨insert e σ, eq_true (Finset.mem_insert_self e σ)⟩,
      Finset.erase_insert (h𝓕' σ hσ.1)⟩
  let M : ∀ q, PosetMatching (φ ⁻¹' {q} : Set (Finset ι)) := fun q =>
    if h : q = True then h ▸ N'.comap g₁ else
      (show q = False from eq_false fun hq => h (eq_true hq)) ▸ N.comap g₀
  have hM₁ : M True = N'.comap g₁ := dite_eq_left rfl
  have hM₀ : M False = N.comap g₀ := dite_eq_right false_ne_true
  refine ⟨PosetMatching.patch φ M, isAcyclic_patch fun q => ?_, fun σ => ?_⟩
  · by_cases hq : q
    · obtain rfl := eq_true hq
      exact hM₁ ▸ hN'.comap g₁
    · obtain rfl := eq_false hq
      exact hM₀ ▸ hN.comap g₀
  · by_cases hσ : e ∈ σ
    · rw [mem_critical_patch (show φ σ = True from eq_true hσ), hM₁,
        mem_critical_comap_of_isInvariant h₁, hcrit']
      simp only [Set.mem_ofPred_eq, hσ, not_true, false_and, true_and, false_or]
      exact Iff.rfl
    · rw [mem_critical_patch (show φ σ = False from eq_false hσ), hM₀,
        mem_critical_comap_of_isInvariant h₀, hcrit]
      simp only [Set.mem_ofPred_eq, hσ, not_false_eq_true, false_and, true_and, or_false]
      exact Iff.rfl

/-- The sum of the signs of the members of a family is the sum of the signs of the critical
members. -/
theorem sum_neg_one_pow [Fintype ι] [DecidablePred (· ∈ 𝓕)] {C : Finset (Finset ι)}
    (h : HasCriticalSets 𝓕 C) (hC : ∀ σ ∈ C, σ ∈ 𝓕) :
    ∑ σ with σ ∈ 𝓕, (-1 : ℤ) ^ σ.card = ∑ σ ∈ C, (-1 : ℤ) ^ σ.card := by
  classical
  obtain ⟨N, -, hcrit⟩ := h
  have h₁ : ∀ σ, σ ∉ N.critical → σ ∈ 𝓕 := fun σ hσ => by
    rw [hcrit] at hσ
    push Not at hσ
    exact hσ.1
  rw [Finset.sum_filter, N.sum_eq_sum_critical]
  · rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.ext fun σ => ?_) fun _ _ => rfl
    rw [Finset.mem_filter, hcrit]
    exact ⟨fun h => h.2.1 h.2.2, fun h => ⟨Finset.mem_univ _, fun _ => h, hC σ h⟩⟩
  · intro σ hσ
    rw [ite_eq_left (h₁ _ fun hc => hc.1 hσ), ite_eq_left (h₁ _ fun hc => hc.2 (up_mem_upper hσ))]
    obtain ⟨x, hx, h⟩ := Finset.covBy_iff_exists_insert.1 (N.covBy_up hσ)
    rw [← h, Finset.card_insert_of_notMem hx, pow_succ, mul_neg_one]

/-- **From critical sets to spheres.** Let the family `𝓕` consist of the empty set and the faces of
`K`. If there is a matching on `𝓕` whose critical sets are `β` nonempty sets with `d + 1`
elements, then there is an acyclic matching on the faces of `K` with one critical vertex, the
partner of the empty set, and `β` critical faces of dimension `d`. -/
theorem hasSphereMatching {K : PreAbstractSimplicialComplex ι} {C : Finset (Finset ι)} {d β : ℕ}
    (h : HasCriticalSets {σ | σ = ∅ ∨ σ ∈ K} (C : Set (Finset ι)))
    (hC : ∀ σ ∈ C, σ ∈ K ∧ σ.card = d + 1) (hβ : C.card = β) : HasSphereMatching K d β := by
  classical
  obtain ⟨N, hN, hcrit⟩ := h
  have h0C : ∅ ∉ C := fun h0 => by simpa using (hC _ h0).2
  have h0 : ∅ ∈ N.lower := by
    have h₁ : ∅ ∉ N.critical := fun h => h0C ((hcrit _).1 h (.inl rfl))
    by_contra h₂
    refine h₁ ⟨h₂, ?_⟩
    rintro ⟨τ, hτ, e⟩
    exact Finset.not_ssubset_empty _ (e ▸ lt_up hτ)
  obtain ⟨v, hv⟩ : ∃ v, N.up ∅ = {v} := by
    have h := N.covBy_up h0
    rw [Finset.covBy_iff_exists_insert] at h
    obtain ⟨v, -, h⟩ := h
    exact ⟨v, by rw [← h]; rfl⟩
  have hvN : {v} ∉ N.critical := fun h => h.2 (hv ▸ up_mem_upper h0)
  rw [hcrit] at hvN
  push Not at hvN
  have hvK : ({v} : Finset ι) ∈ K := hvN.1.resolve_left (Finset.singleton_ne_empty v)
  -- remove the pair of the empty set
  let N' : PosetMatching (Finset ι) :=
    { lower := {σ | σ ∈ N.lower ∧ σ ≠ ∅}
      up := fun σ => if σ = ∅ then σ else N.up σ
      covBy_up := fun σ hσ => by
        rw [ite_eq_right hσ.2]
        exact N.covBy_up hσ.1
      up_notMem := fun σ hσ h => by
        rw [ite_eq_right hσ.2] at h
        exact N.up_notMem hσ.1 h.1
      injOn_up := fun σ hσ τ hτ e => by
        simp only [ite_eq_right hσ.2, ite_eq_right hτ.2] at e
        exact N.injOn_up hσ.1 hτ.1 e
      up_of_notMem := fun σ hσ => by
        by_cases h : σ = ∅
        · exact ite_eq_left h
        · rw [ite_eq_right h]
          exact N.up_of_notMem fun h' => hσ ⟨h', h⟩ }
  have hup : ∀ σ, σ ≠ ∅ → N'.up σ = N.up σ := fun σ hσ => ite_eq_right hσ
  have hcrit' : ∀ σ, σ ∈ N'.critical ↔ σ ∈ N.critical ∨ σ = ∅ ∨ σ = {v} := by
    intro σ
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases hσ : σ = ∅
      · exact .inr (.inl hσ)
      by_cases hσv : σ = {v}
      · exact .inr (.inr hσv)
      refine .inl ⟨fun h => h₁ ⟨h, hσ⟩, ?_⟩
      rintro ⟨τ, hτ, rfl⟩
      have hτ0 : τ ≠ ∅ := by rintro rfl; exact hσv hv
      exact h₂ ⟨τ, ⟨hτ, hτ0⟩, hup τ hτ0⟩
    · have hsub : ∀ σ, σ ∈ N'.upper → σ ∈ N.upper ∧ σ ≠ {v} := by
        rintro _ ⟨τ, hτ, rfl⟩
        rw [hup τ hτ.2]
        exact ⟨up_mem_upper hτ.1, fun e => hτ.2 (N.injOn_up hτ.1 h0 (e.trans hv.symm))⟩
      rintro (h | rfl | rfl)
      · exact ⟨fun h' => h.1 h'.1, fun h' => h.2 (hsub _ h').1⟩
      · refine ⟨fun h => h.2 rfl, fun h => ?_⟩
        obtain ⟨τ, hτ, e⟩ := (hsub _ h).1
        exact Finset.not_ssubset_empty _ (e ▸ lt_up hτ)
      · exact ⟨fun h => N.up_notMem h0 (hv ▸ h.1), fun h => (hsub _ h).2 rfl⟩
  refine ⟨N', ?_, v, C, hvK, hvN.2, hC, hβ, fun σ => ?_⟩
  · refine fun a ha => hN a (Relation.TransGen.mono (fun σ τ h => ?_) _ _ ha)
    refine ⟨h.1.1, h.2.1.1, h.2.2.1, ?_⟩
    rw [← hup τ h.2.1.2]
    exact h.2.2.2
  · rw [hcrit', hcrit]
    constructor
    · rintro (h | rfl | rfl) hσ
      · exact .inr (h (.inr hσ))
      · exact ((K.isRelLowerSet_faces hσ).1.ne_empty rfl).elim
      · exact .inl rfl
    · intro h
      by_cases h0 : σ = ∅
      · exact .inr (.inl h0)
      by_cases hσv : σ = {v}
      · exact .inr (.inr hσv)
      exact .inl fun hσ => (h (hσ.resolve_left h0)).resolve_left hσv

end HasCriticalSets

end TopComb
