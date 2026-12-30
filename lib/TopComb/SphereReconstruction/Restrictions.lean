module

public import TopComb.SphereReconstruction.FirstFacet

/-!
# Reconstruction by restriction stars

Reduction of Theorem 1.2 of arXiv:2401.04220 to a property of the stars in successive tails.
The induction compares the substars of a restriction star directly. A deletion can be certified
by any later star containing the facet and all of its remaining neighbors.
-/

@[expose] public section

open Set TopComb.Polytopes

namespace TopComb.SphereReconstruction

variable {V : Type*}

/-- The principal frame of the restriction face of `t` uses all later neighbors. -/
def Restriction (G : SimpleGraph V) (r : V → ℕ) (t : V) (H : Set V) : Prop :=
  t ∈ H ∧ G.neighborSet t ∩ H = {w | G.Adj t w ∧ r t < r w}

/-- A sufficient condition for the deletions of Section 5 of arXiv:2401.04220. Each set
between the restriction star and its tail, strictly larger than the star, has a vertex
whose remaining frame lies in a later star. The witnessing star may extend outside the set. -/
def Prunable (G : SimpleGraph V) (𝒮 : Set (Set V)) (r : V → ℕ) : Prop :=
  ∀ t, ∀ H ∈ 𝒮, Restriction G r t H → ∀ W, H ⊂ W → (∀ v ∈ W, r t ≤ r v) →
    ∃ v ∈ W, ∃ U ∈ 𝒮, (∀ u ∈ U, r t < r u) ∧ v ∈ U ∧ G.neighborSet v ∩ W ⊆ U

variable {G : SimpleGraph V} {𝒮 𝒯 : Set (Set V)} {r : V → ℕ} {H K S : Set V} {t : V}

theorem IsStarSystem.exists_restriction (h : IsStarSystem G 𝒮) (r : V → ℕ) (t : V) :
    ∃ H ∈ 𝒮, Restriction G r t H :=
  h.frame t _ fun _ hw => hw.1

theorem Restriction.le (h : Restriction G r t H) (hs : Shells G 𝒮 r) (hH : H ∈ 𝒮) :
    ∀ x ∈ H, r t ≤ r x := by
  intro x hx
  by_contra! hn
  obtain ⟨u, hu, htu, hlt⟩ := hs.2 H hH t h.1 x hx hn
  exact hlt.asymm ((Set.ext_iff.mp h.2 _).mp ⟨htu, hu⟩).2

theorem Restriction.subset (h : Restriction G r t H) (hs : Shells G 𝒮 r)
    (a : IsStarSystem G 𝒮) (hH : H ∈ 𝒮) (hS : S ∈ 𝒮) (ht : t ∈ S)
    (hmin : ∀ x ∈ S, r t ≤ r x) : S ⊆ H := by
  apply a.mono _ hS _ hH _ ⟨ht, h.1⟩
  rintro x ⟨hadj, hx⟩
  exact ((Set.ext_iff.mp h.2 x).mpr ⟨hadj, (hmin x hx).lt_of_ne
    (hs.1.ne (show G.Adj t x from hadj).ne)⟩).2

variable [Finite V]

theorem IsStarSystem.eq_of_subset (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (hs : Shells G 𝒮 r)
    (hH : H ∈ 𝒮) (h : Restriction G r t H) (hK : K ∈ 𝒯) (k : Restriction G r t K)
    (hsub : K ⊆ H) : H = K := by
  refine Set.Subset.antisymm (hs.closed hH h.1 (h.le hs hH) k.1 ?_) hsub
  rintro v ⟨hv, hv'⟩
  have he : G.neighborSet v ∩ K = G.neighborSet v ∩ H := by
    refine eq_of_subset_of_ncard_le (inter_subset_inter_right _ hsub) ?_
    rw [a.regular _ hH v hv t h.1, b.regular _ hK v hv' t k.1, h.2, k.2]
  exact he.symm.trans_subset inter_subset_right

/-- The backward induction for Lemma 5.1 of arXiv:2401.04220 under the deletion criterion.
Only the union of the two restriction stars needs to be tested. -/
theorem Prunable.eq_restriction (hp : Prunable G 𝒮 r)
    (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯) (hs : Shells G 𝒮 r) (ht : Shells G 𝒯 r)
    (hknown : ∀ U, (∀ u ∈ U, r t < r u) → (U ∈ 𝒮 ↔ U ∈ 𝒯))
    (hH : H ∈ 𝒮) (h : Restriction G r t H) (hK : K ∈ 𝒯) (k : Restriction G r t K) :
    H = K := by
  apply a.eq_of_subset b hs hH h hK k
  by_contra hn
  have hlt : H ⊂ H ∪ K :=
    ⟨subset_union_left, fun h' => hn (subset_union_right.trans h')⟩
  have hmin : ∀ v ∈ H ∪ K, r t ≤ r v := fun v hv =>
    hv.elim (h.le hs hH v) (k.le ht hK v)
  obtain ⟨v, hv, U, hU, hu, hvu, hnbr⟩ := hp t H hH h _ hlt hmin
  apply lt_irrefl (r t)
  apply hu
  rcases hv with hv | hv
  · exact a.mono H hH U hU v ⟨hv, hvu⟩
      ((inter_subset_inter_right _ subset_union_left).trans hnbr) h.1
  · exact b.mono K hK U ((hknown U hu).mp hU) v ⟨hv, hvu⟩
      ((inter_subset_inter_right _ subset_union_right).trans hnbr) k.1

/-- The reduction in Theorem 1.2 of arXiv:2401.04220. It suffices at each rank to identify
the restriction star from the stars strictly later in the shelling. -/
theorem IsStarSystem.eq_of_restrictions (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯)
    (hs : Shells G 𝒮 r) (ht : Shells G 𝒯 r)
    (hstep : ∀ t, (∀ U, (∀ u ∈ U, r t < r u) → (U ∈ 𝒮 ↔ U ∈ 𝒯)) →
      ∀ H ∈ 𝒮, Restriction G r t H → ∀ K ∈ 𝒯, Restriction G r t K → H = K) :
    𝒮 = 𝒯 := by
  classical
  by_contra hn
  let W := {t | ∃ S : Set V, t ∈ S ∧ (∀ u ∈ S, r t ≤ r u) ∧ ¬(S ∈ 𝒮 ↔ S ∈ 𝒯)}
  have haux : ∀ S, ¬(S ∈ 𝒮 ↔ S ∈ 𝒯) → ∃ v ∈ W, v ∈ S := by
    intro S hS
    have hne : S.Nonempty := by
      by_cases hm : S ∈ 𝒮
      · exact a.nonempty S hm
      exact b.nonempty S (by_contra fun h' => hS (iff_of_false hm h'))
    obtain ⟨v, hv, hm⟩ := S.toFinite.exists_minimalFor r _ hne
    exact ⟨v, ⟨S, hv, fun u hu => (le_total (r v) (r u)).elim id (hm hu), hS⟩, hv⟩
  have hW : W.Nonempty := by
    obtain ⟨S, hS⟩ := Set.ext_iff.not.mp hn |> not_forall.mp
    obtain ⟨v, hv, -⟩ := haux S hS
    exact ⟨v, hv⟩
  obtain ⟨t, ⟨S, hS, hmin, hne⟩, hm⟩ := W.toFinite.exists_maximalFor r _ hW
  have hknown : ∀ U, (∀ u ∈ U, r t < r u) → (U ∈ 𝒮 ↔ U ∈ 𝒯) := by
    intro U hu
    by_contra h
    obtain ⟨u, huw, hu'⟩ := haux U h
    exact (hu u hu').not_ge (hm huw (hu u hu').le)
  obtain ⟨H, hH, h⟩ := a.exists_restriction r t
  obtain ⟨K, hK, k⟩ := b.exists_restriction r t
  obtain rfl := hstep t hknown H hH h K hK k
  have hsmall : ∀ U, U ⊆ H → t ∉ U → (U ∈ 𝒮 ↔ U ∈ 𝒯) := by
    intro U hsub hn'
    exact hknown U fun u hu => (h.le hs hH _ (hsub hu)).lt_of_ne (hs.1.ne fun he =>
      hn' (he.symm ▸ hu))
  apply hne
  constructor
  · intro hm'
    exact a.through_first b hs ht hK (h.le hs hH) hsmall hm'
      (h.subset hs a hH hm' hS hmin)
  · intro hm'
    exact b.through_first a ht hs hH (k.le ht hK) (fun U hU hn' => (hsmall U hU hn').symm)
      hm' (k.subset ht b hK hm' hS hmin)

/-- Theorem 1.2 of arXiv:2401.04220 for star systems with the deletion property. -/
theorem Prunable.unique (hp : Prunable G 𝒮 r)
    (a : IsStarSystem G 𝒮) (b : IsStarSystem G 𝒯) (hs : Shells G 𝒮 r)
    {q : V → ℕ} (ht : Shells G 𝒯 q) : 𝒮 = 𝒯 := by
  have ht' := hs.transfer a b ht
  exact a.eq_of_restrictions b hs ht' fun _ hknown _ hH h _ hK k =>
    hp.eq_restriction a b hs ht' hknown hH h hK k

end TopComb.SphereReconstruction
