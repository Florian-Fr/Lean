module

public import TopComb.Cech.Finitistic
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.ShrinkingLemma

/-!
# Finite closed coverings of finitistic spaces

A paracompact Hausdorff finitistic space `X` (`Cech.Finitistic`) has, for every property `p` of
open sets that holds locally, passes to open subsets and to unions of disjoint families, a finite
closed covering `F₀, …, F_d` whose members lie in open sets with the property `p`
(`Cech.Finitistic.exists_closed_cover`). For `p` the existence of a section of a bundle, this is
the covering of a finitistic base by `d + 1` closed sets over which the bundle has sections.

**Proof** (C. Ostrand's construction). A refinement of the covering by the open sets with `p`
has dimension `d`; let `(φ_V)` be a subordinate partition of unity. For a finite set `T` of
members, the set `O_T` of points `x` with `φ_V(x) > 0` and `φ_V(x) > φ_W(x)` for all `V ∈ T`,
`W ∉ T`, is open (the partition is locally finite), lies in every `V ∈ T`, and `O_T ∩ O_T' = ∅`
for `T ≠ T'` of the same size. The sets `O_T` with `|T| = k + 1` form, for `k ≤ d`, a disjoint
family, and every `x` lies in `O_T` for `T` the set of members with `φ_V(x) > 0`, a face of the
nerve. A closed shrinking of the `d + 1` unions gives the covering.
-/

@[expose] public section

noncomputable section

open Set Topology Filter

namespace TopComb.Cech

universe u

section Ostrand

variable {ι X : Type*} [TopologicalSpace X] (f : PartitionOfUnity ι X)

/-- **Ostrand's sets**: the points where the members of `T` carry the strictly largest values of
the partition of unity `f`, all positive. -/
def ostrandSet (T : Finset ι) : Set X :=
  {x | ∀ i ∈ T, 0 < f i x ∧ ∀ j ∉ T, f j x < f i x}

theorem isOpen_ostrandSet (T : Finset ι) : IsOpen (ostrandSet f T) := by
  classical
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨N, hN, hfin⟩ := f.locallyFinite x
  let J := hfin.toFinset
  have h₁ : ∀ i ∈ T, {y | 0 < f i y} ∈ 𝓝 x := fun i hi =>
    (isOpen_lt continuous_const (f i).continuous).mem_nhds (hx i hi).1
  have h₂ : ∀ i ∈ T, ∀ j ∈ J, {y | j ∉ T → f j y < f i y} ∈ 𝓝 x := fun i hi j _ => by
    by_cases hj : j ∈ T
    · exact univ_mem' fun y => absurd hj
    · exact mem_of_superset ((isOpen_lt (f j).continuous (f i).continuous).mem_nhds
        ((hx i hi).2 j hj)) fun y hy _ => hy
  refine mem_of_superset (inter_mem hN (inter_mem ((biInter_finset_mem T).2 h₁)
    ((biInter_finset_mem T).2 fun i hi => (biInter_finset_mem J).2 (h₂ i hi))))
    fun y ⟨hyN, hy₁, hy₂⟩ i hi => ⟨mem_iInter₂.1 hy₁ i hi, fun j hj => ?_⟩
  by_cases hjJ : j ∈ J
  · exact mem_iInter₂.1 (mem_iInter₂.1 hy₂ i hi) j hjJ hj
  · have hy0 : f j y = 0 := by
      by_contra hne
      exact hjJ (hfin.mem_toFinset.2 ⟨y, hne, hyN⟩)
    rw [hy0]
    exact mem_iInter₂.1 hy₁ i hi

theorem disjoint_ostrandSet {T T' : Finset ι} (hT : T ≠ T') (hc : T.card = T'.card) :
    Disjoint (ostrandSet f T) (ostrandSet f T') := by
  have h₁ : ∃ i ∈ T, i ∉ T' := by
    by_contra h
    push Not at h
    exact hT (Finset.eq_of_subset_of_card_le h hc.ge)
  have h₂ : ∃ j ∈ T', j ∉ T := by
    by_contra h
    push Not at h
    exact hT (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨i, hi, hi'⟩ := h₁
  obtain ⟨j, hj, hj'⟩ := h₂
  refine disjoint_left.2 fun x hx hx' => ?_
  exact lt_asymm ((hx i hi).2 j hj') ((hx' j hj).2 i hi')

theorem ostrandSet_subset {U : ι → Set X} (hf : f.IsSubordinate U) {T : Finset ι} {i : ι}
    (hi : i ∈ T) : ostrandSet f T ⊆ U i := fun _ hx =>
  hf i (subset_closure (Function.mem_support.2 (hx i hi).1.ne'))

/-- The members of the partition of unity that are positive at `x`. -/
def posFinset (x : X) : Finset ι :=
  (f.locallyFinite.point_finite x).toFinset

theorem mem_posFinset {x : X} {i : ι} : i ∈ posFinset f x ↔ 0 < f i x := by
  rw [posFinset, Set.Finite.mem_toFinset, mem_ofPred_eq, Function.mem_support]
  exact ⟨fun h => lt_of_le_of_ne (f.nonneg i x) (Ne.symm h), ne_of_gt⟩

theorem mem_ostrandSet_posFinset (x : X) : x ∈ ostrandSet f (posFinset f x) := fun i hi =>
  ⟨(mem_posFinset f).1 hi, fun j hj => by
    have : f j x = 0 := le_antisymm (not_lt.1 fun h => hj ((mem_posFinset f).2 h)) (f.nonneg j x)
    rw [this]
    exact (mem_posFinset f).1 hi⟩

theorem posFinset_nonempty (x : X) : (posFinset f x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i, f i x = 0 := fun i => le_antisymm
    (not_lt.1 fun hi => by simpa [h] using (mem_posFinset f (x := x) (i := i)).2 hi)
    (f.nonneg i x)
  have := f.sum_eq_one (mem_univ x)
  rw [finsum_eq_zero_of_forall_eq_zero h0] at this
  exact zero_ne_one this

end Ostrand

variable {X : Type u} [TopologicalSpace X]

/-- **Finite closed coverings of finitistic spaces.** Let `X` be a paracompact Hausdorff
finitistic space and `p` a property of open sets that holds on a neighbourhood of every point,
passes to open subsets and to unions of disjoint families of open sets. Then `X` is the union of
finitely many closed sets `F k`, each contained in an open set with the property `p`. -/
theorem Finitistic.exists_closed_cover [ParacompactSpace X] [T2Space X] (hX : Finitistic X)
    (p : Set X → Prop) (hloc : ∀ x, ∃ W, IsOpen W ∧ x ∈ W ∧ p W)
    (hmono : ∀ W W', IsOpen W' → W' ⊆ W → p W → p W')
    (hunion : ∀ 𝒲 : Set (Set X), (∀ W ∈ 𝒲, IsOpen W ∧ p W) → 𝒲.PairwiseDisjoint id →
      p (⋃₀ 𝒲)) :
    ∃ n : ℕ, ∃ F : Fin n → Set X, (∀ k, IsClosed (F k)) ∧ (⋃ k, F k) = univ ∧
      ∀ k, ∃ W, IsOpen W ∧ F k ⊆ W ∧ p W := by
  classical
  let 𝒰 : Covering X := GCovering.ofSets {W | IsOpen W ∧ p W} (fun _ h => h.1)
    (eq_univ_of_forall fun x => by
      obtain ⟨W, hW, hx, hp⟩ := hloc x
      exact ⟨W, ⟨hW, hp⟩, hx⟩)
  obtain ⟨𝒱, h𝒱, d, hd⟩ := hX 𝒰
  have hcov : (univ : Set X) ⊆ ⋃ V : 𝒱.Vertex, V.val := fun x _ => by
    obtain ⟨W, hW, hx⟩ := mem_sUnion.1 (𝒱.sUnion_eq.ge (mem_univ x))
    exact mem_iUnion.2 ⟨⟨W, hW, x, hx⟩, hx⟩
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun V : 𝒱.Vertex => V.val) (fun V => 𝒱.isOpen _ V.mem) hcov
  -- the property on the sets of Ostrand
  have hpT : ∀ T : Finset 𝒱.Vertex, T.Nonempty → p (ostrandSet f T) := by
    rintro T ⟨V, hV⟩
    obtain ⟨W, ⟨hWo, hWp⟩, hVW⟩ := h𝒱 V.val V.mem
    exact hmono W _ (isOpen_ostrandSet f T) ((ostrandSet_subset f hf hV).trans hVW) hWp
  let O : Fin (d + 1) → Set X := fun k =>
    ⋃₀ {S | ∃ T : Finset 𝒱.Vertex, T.card = k + 1 ∧ S = ostrandSet f T}
  have hOo : ∀ k, IsOpen (O k) := fun k => isOpen_sUnion fun _ ⟨T, _, hS⟩ =>
    hS ▸ isOpen_ostrandSet f T
  have hOp : ∀ k, p (O k) := fun k => hunion _ (fun S ⟨T, hT, hS⟩ => hS ▸
      ⟨isOpen_ostrandSet f T, hpT T (Finset.card_pos.1 (by omega))⟩)
    fun S ⟨T, hT, hS⟩ S' ⟨T', hT', hS'⟩ hne => by
      subst hS hS'
      exact disjoint_ostrandSet f (fun h => hne (h ▸ rfl)) (hT.trans hT'.symm)
  have hOU : ⋃ k, O k = univ := by
    refine eq_univ_of_forall fun x => ?_
    have hne := posFinset_nonempty f x
    have hcard : (posFinset f x).card ≤ d + 1 := by
      refine hd _ ⟨hne, x, mem_iInter₂.2 fun V hV => ?_⟩
      exact ostrandSet_subset f hf hV (mem_ostrandSet_posFinset f x)
    have hpos := Finset.card_pos.2 hne
    refine mem_iUnion.2 ⟨⟨(posFinset f x).card - 1, by omega⟩, ?_⟩
    exact ⟨_, ⟨posFinset f x, by simp only; omega, rfl⟩, mem_ostrandSet_posFinset f x⟩
  obtain ⟨F, hFU, hFc, hFO⟩ := exists_iUnion_eq_closed_subset hOo (fun x => toFinite _) hOU
  exact ⟨d + 1, F, hFc, hFU, fun k => ⟨O k, hOo k, hFO k, hOp k⟩⟩

end TopComb.Cech
