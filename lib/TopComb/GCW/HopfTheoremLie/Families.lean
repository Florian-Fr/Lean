module

public import TopComb.GCW.HopfTheorem.Classification
public import TopComb.TransformationGroups.OrbitTypeSets

/-!
# Closed families of subgroups of a compact group

For a compact group `G` and closed subgroups we show the properties of closed families of subgroups
which `TopComb.GCW.HopfTheorem.Gluing` contains for finite groups.

* `TopComb.mapConjSubgroup_eq_of_le`: a closed subgroup is not conjugate to a proper subgroup of
  itself; `TopComb.mapConjSubgroup_eq_of_le_of_le`: subconjugation is antisymmetric on conjugacy
  classes.
* `TopComb.notMem_aboveFamily_of_isClosed`: a closed subgroup `H` does not belong to the family of
  the subgroups larger than a conjugate of `H`.
* `TopComb.isotropyIn_induction`: induction over the orbit types of a `G`-space with finitely many
  orbit types, larger isotropy groups first (T. tom Dieck, *Transformation Groups*, p. 122).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

open RelGCWComplex (isotropyIn)

variable {G : Type} [Group G]

section Closed

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isClosed_mapConjSubgroup {H : Subgroup G} (hH : IsClosed (H : Set G)) (g : G) :
    IsClosed (mapConjSubgroup g H : Set G) :=
  isClosed_map_conj hH g

variable [CompactSpace G] {H L : Subgroup G}

/-- A closed subgroup of a compact group is not conjugate to a proper subgroup of itself. -/
theorem mapConjSubgroup_eq_of_le (hH : IsClosed (H : Set G)) {g : G}
    (h : mapConjSubgroup g H ≤ H) : mapConjSubgroup g H = H :=
  (eq_of_le_of_map_conj_eq (isClosed_mapConjSubgroup hH g) h rfl).symm

/-- If a conjugate of `H` lies in `L` and a conjugate of `L` lies in `H`, then both inclusions are
equalities. -/
theorem mapConjSubgroup_eq_of_le_of_le (hL : IsClosed (L : Set G)) {g k : G}
    (h : mapConjSubgroup g H ≤ L) (h' : mapConjSubgroup k L ≤ H) : mapConjSubgroup g H = L := by
  have h1 : mapConjSubgroup (g * k) L ≤ L := by
    rw [mapConjSubgroup_mul]
    exact (mapConjSubgroup_mono g h').trans h
  refine le_antisymm h ?_
  rw [← mapConjSubgroup_eq_of_le hL h1, mapConjSubgroup_mul]
  exact mapConjSubgroup_mono g h'

/-- A closed subgroup `H` of a compact group does not contain a conjugate of `H` as a proper
subgroup. -/
theorem notMem_aboveFamily_of_isClosed (hH : IsClosed (H : Set G)) : H ∉ aboveFamily H := by
  rintro ⟨g, h⟩
  exact h.ne (mapConjSubgroup_eq_of_le hH h.le)

/-- `X(𝔉)^H = X^{>H}` for the family `𝔉` of the subgroups larger than a conjugate of `H`. -/
theorem isotropyIn_aboveFamily_inter {X : Type} [MulAction G X] (hH : IsClosed (H : Set G)) :
    isotropyIn (X := X) (aboveFamily H) ∩ MulAction.fixedPoints H X = fixedAbove H X :=
  isotropyIn_inter_fixedPoints (notMem_aboveFamily_of_isClosed hH) fun _ ↦ mem_aboveFamily_of_lt

end Closed

section Union

variable {𝔉 𝔊 : Set (Subgroup G)}

theorem IsClosedFamily.union (h𝔉 : IsClosedFamily 𝔉) (h𝔊 : IsClosedFamily 𝔊) :
    IsClosedFamily (𝔉 ∪ 𝔊) where
  conj L hL g := hL.imp (h𝔉.conj L · g) (h𝔊.conj L · g)
  mono L hL L' h := hL.imp (h𝔉.mono L · L' h) (h𝔊.mono L · L' h)

theorem IsClosedFamily.inter (h𝔉 : IsClosedFamily 𝔉) (h𝔊 : IsClosedFamily 𝔊) :
    IsClosedFamily (𝔉 ∩ 𝔊) where
  conj L hL g := ⟨h𝔉.conj L hL.1 g, h𝔊.conj L hL.2 g⟩
  mono L hL L' h := ⟨h𝔉.mono L hL.1 L' h, h𝔊.mono L hL.2 L' h⟩

theorem isClosedFamily_empty : IsClosedFamily (∅ : Set (Subgroup G)) :=
  ⟨fun _ h ↦ absurd h (notMem_empty _), fun _ h ↦ absurd h (notMem_empty _)⟩

theorem isClosedFamily_univ : IsClosedFamily (univ : Set (Subgroup G)) :=
  ⟨fun _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩

end Union

section Induction

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {X : Type} [MulAction G X]

/-- **Induction over orbit types** (tom Dieck, p. 122). Let `X` be a `G`-space with finitely many
orbit types and closed isotropy groups. A property of subspaces of `X` which holds for `X(𝔉₀)`, and
holds for `X(𝔉 ∪ (H))` if it holds for `X(𝔉)`, where `H` is an isotropy group outside the closed
family `𝔉` and all larger subgroups belong to `𝔉`, holds for `X`. -/
theorem isotropyIn_induction (hiso : ∀ H ∈ isotropyTypes G X, IsClosed (H : Set G))
    (hfin : (range (orbitTypeOf G : X → OrbitType G)).Finite) {P : Set X → Prop}
    {𝔉₀ : Set (Subgroup G)} (h𝔉₀ : IsClosedFamily 𝔉₀) (h0 : P (isotropyIn 𝔉₀))
    (step : ∀ (𝔉 : Set (Subgroup G)) (H : Subgroup G), IsClosedFamily 𝔉 → 𝔉₀ ⊆ 𝔉 →
      H ∈ isotropyTypes G X → H ∉ 𝔉 → (∀ L, H < L → L ∈ 𝔉) → P (isotropyIn 𝔉) →
      P (isotropyIn (addClass 𝔉 H))) : P univ := by
  let S : Set (Subgroup G) → Set (OrbitType G) := fun 𝔉 ↦
    {o | ∃ x : X, MulAction.stabilizer G x ∉ 𝔉 ∧ orbitTypeOf G x = o}
  have hS (𝔉) : (S 𝔉).Finite := hfin.subset (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)
  suffices h : ∀ (n : ℕ) (𝔉 : Set (Subgroup G)), IsClosedFamily 𝔉 → 𝔉₀ ⊆ 𝔉 → P (isotropyIn 𝔉) →
      (S 𝔉).ncard = n → P univ from h _ 𝔉₀ h𝔉₀ le_rfl h0 rfl
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro 𝔉 h𝔉 hsub hP hn
  rcases (S 𝔉).eq_empty_or_nonempty with he | hne
  · rwa [show (univ : Set X) = isotropyIn 𝔉 from (eq_univ_of_forall fun x ↦ by
      by_contra hx
      exact (he ▸ (⟨x, hx, rfl⟩ : orbitTypeOf G x ∈ S 𝔉) :
        orbitTypeOf G x ∈ (∅ : Set (OrbitType G)))).symm]
  obtain ⟨_, ⟨x, hx, rfl⟩, hmax⟩ := (hS 𝔉).exists_maximal hne
  let H := MulAction.stabilizer G x
  have hH : IsClosed (H : Set G) := hiso H ⟨x, rfl⟩
  let 𝔊 := 𝔉 ∪ aboveFamily H
  have h𝔊 : IsClosedFamily 𝔊 := h𝔉.union isClosedFamily_aboveFamily
  -- the points with isotropy group larger than a conjugate of `H` lie in `X(𝔉)`
  have he : isotropyIn (X := X) 𝔊 = isotropyIn 𝔉 := by
    refine Subset.antisymm ?_ fun y hy ↦ Or.inl hy
    rintro y (hy | ⟨g, hg⟩)
    · exact hy
    · by_contra hy'
      have h1 : orbitTypeOf G x ≤ orbitTypeOf G y := orbitType_mk_le_mk_iff.2 ⟨g, hg.le⟩
      obtain ⟨k, hk⟩ := orbitType_mk_le_mk_iff.1 (hmax ⟨y, hy', rfl⟩ h1)
      exact hg.ne (mapConjSubgroup_eq_of_le_of_le (hiso _ ⟨y, rfl⟩) hg.le hk)
  have hH𝔊 : H ∉ 𝔊 := fun h ↦ h.elim hx (notMem_aboveFamily_of_isClosed hH)
  have hH' : ∀ L, H < L → L ∈ 𝔊 := fun L hL ↦ .inr (mem_aboveFamily_of_lt hL)
  have hs : 𝔉 ⊆ addClass 𝔊 H := subset_union_left.trans subset_union_left
  refine ih _ ?_ (addClass 𝔊 H) (h𝔊.addClass hH') (hsub.trans hs)
    (step 𝔊 H h𝔊 (hsub.trans subset_union_left) ⟨x, rfl⟩ hH𝔊 hH' (he.symm ▸ hP)) rfl
  rw [← hn]
  refine ncard_lt_ncard ⟨fun o ⟨y, hy, hyo⟩ ↦ ⟨y, fun h ↦ hy (hs h), hyo⟩, fun h ↦ ?_⟩ (hS 𝔉)
  obtain ⟨y, hy, hyo⟩ := h (⟨x, hx, rfl⟩ : orbitTypeOf G x ∈ S 𝔉)
  obtain ⟨g, hg⟩ := orbitType_mk_eq_mk_iff.1 hyo.symm
  exact hy (.inr ⟨g, hg⟩)

end Induction

end TopComb
