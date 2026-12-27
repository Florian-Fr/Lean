module

public import Mathlib.Data.List.TFAE
public import TopComb.AbstractConvexity.ConvexPosition

/-!
# Strong Helly, Carathéodory and Radon numbers

The classical invariants of a convexity space have strong versions. A finite family of convex sets
has the *strong Helly* property for `d` if some subfamily of at most `d` members has the same
intersection; a finite set of points has the *strong Carathéodory* property for `d` if some subset
of at most `d` points has the same hull; a *strong Radon partition* of a set of points is a
partition into two nonempty parts such that the hull of one part is contained in the hull of the
other part. The best bounds agree, and they are equal to the VC dimension of the convex sets.

* `TopComb.AbstractConvexity.strongInvariants_tfae`: ten equivalent conditions for `d ≥ 1`, among
  them the bound `d` for the VC dimension, the comatching number, the strong Helly number of the
  convex sets or of a generating family, the strong Carathéodory number, the bound `d + 1` for the
  strong Radon number, and the existence of decompositions into layers of at most `d` elements.
* `TopComb.AbstractConvexity.strongInvariants_eq`: the equality of the corresponding numbers.
* `TopComb.AbstractConvexity.VCDimLE.partitionBound`: **the bound of R. E. Jamison**
  `r_t ≤ d (t - 1) + 1` for the partition numbers.

## References

* M. Cho, A. F. Holmsen, A. Jung, H. Liu, *Strong invariants and Tverberg numbers in convexity
  spaces*, arXiv:2607.29403.
* R. E. Jamison, *Partition numbers for trees and ordered sets*, Pacific J. Math. 96 (1981),
  115–140.
-/

@[expose] public section

open Finset
open scoped Function

namespace TopComb.AbstractConvexity

variable {X α β ι : Type*} {C : Convex.ClosureSpace X} {𝓕 𝓖 : Set (Set X)} {d m n t : ℕ}

/-! ### The strong Helly property and comatchings -/

/-- `StrongHellyBound 𝓕 d`: every finite subfamily `F` of `𝓕` contains at most `d` sets with the
same intersection as `F`. In other words, the strong Helly number of `𝓕` is at most `d`. -/
def StrongHellyBound (𝓕 : Set (Set X)) (d : ℕ) : Prop :=
  ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓕 →
    ∃ G ⊆ F, #G ≤ d ∧ ⋂₀ (G : Set (Set X)) = ⋂₀ (F : Set (Set X))

/-- `StrongHellyBound 𝓕 d` is monotone in `d`. -/
theorem StrongHellyBound.mono (h : StrongHellyBound 𝓕 m) (hmn : m ≤ n) : StrongHellyBound 𝓕 n :=
  fun F hF => (h F hF).imp fun _ hG => ⟨hG.1, hG.2.1.trans hmn, hG.2.2⟩

open scoped Classical in
/-- No proper subfamily of the sets of a comatching has the same intersection. -/
theorem card_le_of_sInter_eq {p : Fin m → X} {A : Fin m → Set X} (hp : ∀ i j, p i ∈ A j ↔ i ≠ j)
    {G : Finset (Set X)} (hG : G ⊆ univ.image A)
    (h : ⋂₀ (G : Set (Set X)) = ⋂₀ (univ.image A : Finset (Set X))) : m ≤ #G := by
  have hinj : Function.Injective A := fun i j hij => by
    by_contra hne
    exact (hp i i).1 (hij ▸ (hp i j).2 hne) rfl
  have hGe : G = univ.image A := by
    refine hG.antisymm fun B hB => ?_
    obtain ⟨j, -, rfl⟩ := mem_image.1 hB
    by_contra hj
    have h1 : p j ∈ ⋂₀ (G : Set (Set X)) := fun B hB' => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hG hB')
      refine (hp j i).2 ?_
      rintro rfl
      exact hj hB'
    rw [h] at h1
    exact (hp j j).1 (h1 _ (mem_coe.2 hB)) rfl
  rw [hGe, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]

/-- **The strong Helly number of a family of sets is its comatching number.** This holds for all
families of subsets of a set. -/
theorem strongHellyBound_iff_not_hasComatching :
    StrongHellyBound 𝓕 d ↔ ¬ HasComatching 𝓕 (d + 1) := by
  classical
  constructor
  · rintro h ⟨p, A, hA, hp⟩
    obtain ⟨G, hG, hGd, hGe⟩ := h (univ.image A) (by
      rw [coe_image, coe_univ, Set.image_univ]
      exact Set.range_subset_iff.2 hA)
    have := card_le_of_sInter_eq hp hG hGe
    omega
  · intro h F hF
    obtain ⟨G, hG, hGe, p, A, hA, hp, -⟩ := exists_subfamily_comatching F
    refine ⟨G, hG, ?_, hGe⟩
    by_contra! hlt
    exact h (HasComatching.anti ⟨p, A, fun i => hF (hG (hA i)), hp⟩ hlt)

/-- The comatching number of the convex sets is their VC dimension. -/
theorem vcDimLE_iff_not_hasComatching : VCDimLE C.sets d ↔ ¬ HasComatching C.sets (d + 1) := by
  rw [vcDimLE_iff_forall_convexPosition, hasComatching_sets_iff]
  push Not
  constructor
  · rintro h T hT hc
    have := h T hc
    omega
  · intro h T hT
    by_contra! hlt
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    exact h T' hc (hT.mono (coe_subset.2 hT'))

/-- **The strong Helly number of a generating family is the VC dimension of the convex sets.** -/
theorem IsGenerating.strongHellyBound_iff (h : IsGenerating C 𝓖) :
    StrongHellyBound 𝓖 d ↔ VCDimLE C.sets d := by
  rw [strongHellyBound_iff_not_hasComatching, h.hasComatching_iff, vcDimLE_iff_not_hasComatching]

/-! ### The strong Carathéodory property -/

variable (C) in
/-- `StrongCaratheodoryBound C d`: every finite set `S` of points contains at most `d` points with
the same hull as `S`. In other words, the strong Carathéodory number is at most `d`. -/
def StrongCaratheodoryBound (d : ℕ) : Prop :=
  ∀ S : Finset X, ∃ T ⊆ S, #T ≤ d ∧ C.hull (T : Set X) = C.hull (S : Set X)

/-- `StrongCaratheodoryBound C d` is monotone in `d`. -/
theorem StrongCaratheodoryBound.mono (h : StrongCaratheodoryBound C m) (hmn : m ≤ n) :
    StrongCaratheodoryBound C n :=
  fun S => (h S).imp fun _ hT => ⟨hT.1, hT.2.1.trans hmn, hT.2.2⟩

/-- If a point lies in the hull of the other points, then it can be omitted. -/
theorem hull_diff_singleton_eq {S : Set X} {y : X} (h : y ∈ C.hull (S \ {y})) :
    C.hull (S \ {y}) = C.hull S := by
  refine (C.hull_mono Set.sdiff_subset).antisymm (C.hull_min (fun x hx => ?_) (C.hull_mem _))
  by_cases hxy : x = y
  · exact hxy ▸ h
  · exact C.subset_hull _ ⟨hx, hxy⟩

/-- **The strong Carathéodory number is the VC dimension of the convex sets.** -/
theorem strongCaratheodoryBound_iff : StrongCaratheodoryBound C d ↔ VCDimLE C.sets d := by
  classical
  constructor
  · refine fun h => vcDimLE_iff_forall_convexPosition.2 fun S hS => ?_
    obtain ⟨T, hT, hTd, hTe⟩ := h S
    suffices S ⊆ T from (card_le_card this).trans hTd
    intro y hy
    by_contra hyT
    have h1 : (T : Set X) ⊆ (S : Set X) \ {y} := fun x hx => ⟨hT hx, by
      rintro rfl
      exact hyT hx⟩
    exact hS y hy (C.hull_mono h1 (hTe ▸ C.subset_hull _ hy))
  · intro h S
    obtain ⟨T, hT, hmin⟩ := exists_min_image
      (S.powerset.filter fun T : Finset X => C.hull (T : Set X) = C.hull (S : Set X)) card
      ⟨S, mem_filter.2 ⟨mem_powerset_self S, rfl⟩⟩
    obtain ⟨hTS, hTe⟩ := mem_filter.1 hT
    rw [mem_powerset] at hTS
    refine ⟨T, hTS, ?_, hTe⟩
    by_contra! hlt
    obtain ⟨y, hy, hyT⟩ := h.exists_mem_hull_diff hlt
    refine absurd (hmin (T.erase y) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hTS),
      ?_⟩)) (not_le.2 (card_erase_lt_of_mem hy))
    rw [coe_erase, hull_diff_singleton_eq hyT, hTe]

/-- The strong Carathéodory property for families of points, which may coincide. -/
theorem StrongCaratheodoryBound.exists_image (h : StrongCaratheodoryBound C d) (x : ι → X)
    (I : Finset ι) :
    ∃ J ⊆ I, #J ≤ d ∧ C.hull (x '' (J : Set ι)) = C.hull (x '' (I : Set ι)) := by
  classical
  obtain ⟨T, hT, hTd, hTe⟩ := h (I.image x)
  obtain ⟨J, hJ, hinj, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (s := (I : Set ι)) T
    fun y hy => mem_image.1 (hT hy)
  rw [card_image_of_injOn hinj] at hTd
  exact ⟨J, hJ, hTd, by simpa using hTe⟩

/-! ### Strong Radon partitions -/

variable (C) in
/-- A *strong Radon partition* of a set `S` of points is a partition of `S` into two nonempty parts
such that the hull of the first part is contained in the hull of the second part. -/
def HasStrongRadonPartition (S : Set X) : Prop :=
  ∃ A B : Set X, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧ C.hull A ⊆ C.hull B

/-- A set of points has a strong Radon partition if and only if it is not in convex position. -/
theorem hasStrongRadonPartition_iff {S : Set X} :
    HasStrongRadonPartition C S ↔ ¬ ConvexPosition C S := by
  constructor
  · rintro ⟨A, B, ⟨y, hy⟩, -, hd, rfl, hAB⟩ hS
    refine hS y (Or.inl hy) (C.hull_mono ?_ (hAB (C.subset_hull _ hy)))
    refine fun x hx => ⟨Or.inr hx, ?_⟩
    rintro rfl
    exact Set.disjoint_left.1 hd hy hx
  · intro h
    simp only [ConvexPosition, not_forall, not_not] at h
    obtain ⟨y, hy, hyS⟩ := h
    refine ⟨{y}, S \ {y}, Set.singleton_nonempty y, ?_, Set.disjoint_sdiff_right,
      Set.union_sdiff_cancel (Set.singleton_subset_iff.2 hy),
      C.hull_min (Set.singleton_subset_iff.2 hyS) (C.hull_mem _)⟩
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    rw [h0, C.hull_empty] at hyS
    exact hyS

variable (C) in
/-- `StrongRadonBound C n`: every finite set of at least `n` points has a strong Radon partition. In
other words, the strong Radon number is at most `n`. -/
def StrongRadonBound (n : ℕ) : Prop :=
  ∀ S : Finset X, n ≤ #S → HasStrongRadonPartition C (S : Set X)

/-- `StrongRadonBound C n` is monotone in `n`. -/
theorem StrongRadonBound.mono (h : StrongRadonBound C m) (hmn : m ≤ n) : StrongRadonBound C n :=
  fun S hS => h S (hmn.trans hS)

/-- **The strong Radon number is the VC dimension of the convex sets plus one.** -/
theorem strongRadonBound_succ_iff : StrongRadonBound C (d + 1) ↔ VCDimLE C.sets d := by
  simp only [StrongRadonBound, hasStrongRadonPartition_iff, vcDimLE_iff_forall_convexPosition]
  exact forall_congr' fun S => ⟨fun h hS => by
    by_contra! hlt
    exact h hlt hS, fun h hS hc => absurd (h hc) (by omega)⟩

/-! ### Decompositions into layers -/

/-- A *layered decomposition* of a finite set `Y` with respect to a function `φ` on finite sets: a
partition of `Y` into nonempty blocks `P 1, …, P t` of at most `d` elements such that
`φ (P 1) ≤ ⋯ ≤ φ (P t)`. -/
def HasLayers [Preorder β] (φ : Finset α → β) (d : ℕ) (Y : Finset α) : Prop :=
  ∃ (t : ℕ) (P : Fin t → Finset α), (∀ i, (P i).Nonempty) ∧ (∀ i, #(P i) ≤ d) ∧
    Pairwise (Disjoint on P) ∧ (∀ y, y ∈ Y ↔ ∃ i, y ∈ P i) ∧ Monotone fun i => φ (P i)

/-- The layers in the opposite order. -/
theorem HasLayers.of_toDual [Preorder β] {φ : Finset α → β} {Y : Finset α}
    (h : HasLayers (fun P => OrderDual.toDual (φ P)) d Y) : HasLayers φ d Y := by
  obtain ⟨t, P, h0, hd, hdis, hY, hmono⟩ := h
  exact ⟨t, P ∘ Fin.rev, fun i => h0 _, fun i => hd _,
    fun i j hij => hdis (Fin.rev_injective.ne hij),
    fun y => (hY y).trans ⟨fun ⟨i, hi⟩ => ⟨i.rev, by simpa using hi⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩,
    fun i j hij => hmono (Fin.rev_le_rev.2 hij)⟩

/-- **Construction of layers.** If every nonempty subset `Z` of `Y` contains a nonempty block of at
most `d` elements on which `φ` is at most as large as on all subsets of `Z`, then `Y` has a layered
decomposition: choose such a block in the set of remaining elements again and again. -/
theorem hasLayers_of_forall [Preorder β] {φ : Finset α → β} {Y : Finset α}
    (h : ∀ Z ⊆ Y, Z.Nonempty → ∃ B ⊆ Z, B.Nonempty ∧ #B ≤ d ∧ ∀ B' ⊆ Z, φ B ≤ φ B') :
    HasLayers φ d Y := by
  classical
  induction Y using Finset.strongInduction with
  | H Y ih =>
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
      fun i => i.elim0⟩
  obtain ⟨B, hB, hB0, hBd, hBφ⟩ := h Y subset_rfl hY
  obtain ⟨t, P, h0, hd, hdis, hP, hmono⟩ := ih (Y \ B) (sdiff_ssubset hB hB0) fun Z hZ =>
    h Z (hZ.trans sdiff_subset)
  have hPY (i) : P i ⊆ Y \ B := fun y hy => (hP y).2 ⟨i, hy⟩
  have hBP (i) : Disjoint B (P i) := disjoint_of_subset_right (hPY i) disjoint_sdiff
  refine ⟨t + 1, Fin.cons B P, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun y => ?_,
    fun i j hij => ?_⟩
  · cases i using Fin.cases <;> simp [hB0, h0]
  · cases i using Fin.cases <;> simp [hBd, hd]
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa [Function.onFun] using hBP _
    · simpa [Function.onFun] using (hBP _).symm
    · simpa [Function.onFun] using hdis (fun h => hij (congrArg Fin.succ h))
  · have h1 := hP y
    rw [mem_sdiff] at h1
    rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← h1]
    constructor
    · intro hy
      by_cases hyB : y ∈ B
      · exact Or.inl hyB
      · exact Or.inr ⟨hy, hyB⟩
    · rintro (hy | hy)
      · exact hB hy
      · exact hy.1
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j => simpa using hBφ _ ((hPY j).trans sdiff_subset)
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j => simpa using hmono (Fin.succ_le_succ_iff.1 hij)

/-- A family with the strong Helly property for `d ≥ 1` has layered decompositions with respect to
intersections. -/
theorem StrongHellyBound.hasLayers (h : StrongHellyBound 𝓕 d) (hd : 1 ≤ d) {F : Finset (Set X)}
    (hF : (F : Set (Set X)) ⊆ 𝓕) :
    HasLayers (fun G : Finset (Set X) => ⋂₀ (G : Set (Set X))) d F := by
  refine hasLayers_of_forall fun Z hZ ⟨A, hA⟩ => ?_
  obtain ⟨G, hG, hGd, hGe⟩ := h Z ((coe_subset.2 hZ).trans hF)
  rcases G.eq_empty_or_nonempty with rfl | hG0
  · refine ⟨{A}, singleton_subset_iff.2 hA, singleton_nonempty A, by simpa using hd,
      fun B' hB' => ?_⟩
    have h1 : ⋂₀ (Z : Set (Set X)) = Set.univ := by simpa using hGe.symm
    exact (Set.subset_univ _).trans (h1.symm.subset.trans (Set.sInter_mono (coe_subset.2 hB')))
  · exact ⟨G, hG, hG0, hGd, fun B' hB' => hGe.subset.trans (Set.sInter_mono (coe_subset.2 hB'))⟩

/-- If the finite subfamilies of `𝓕` have layered decompositions with respect to intersections, then
`𝓕` has the strong Helly property: the first layer has the smallest intersection. -/
theorem strongHellyBound_of_hasLayers (h : ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓕 →
    HasLayers (fun G : Finset (Set X) => ⋂₀ (G : Set (Set X))) d F) : StrongHellyBound 𝓕 d := by
  intro F hF
  obtain ⟨t, P, -, hd, -, hP, hmono⟩ := h F hF
  rcases t with _ | t
  · have : F = ∅ := eq_empty_of_forall_notMem fun y hy => ((hP y).1 hy).choose.elim0
    exact ⟨∅, empty_subset _, by simp, by rw [this]⟩
  · have h0 : P 0 ⊆ F := fun y hy => (hP y).2 ⟨0, hy⟩
    refine ⟨P 0, h0, hd 0, Set.Subset.antisymm (fun x hx A hA => ?_)
      (Set.sInter_mono (coe_subset.2 h0))⟩
    obtain ⟨i, hi⟩ := (hP A).1 hA
    exact hmono (Fin.zero_le i) hx A hi

/-- **Layers of a family of points.** If the strong Carathéodory number is at most `d`, then every
finite family of points, which may coincide, has a layered decomposition with respect to hulls. -/
theorem StrongCaratheodoryBound.hasLayers (h : StrongCaratheodoryBound C d) (x : ι → X)
    (I : Finset ι) : HasLayers (fun J : Finset ι => C.hull (x '' (J : Set ι))) d I := by
  refine HasLayers.of_toDual (hasLayers_of_forall fun Z _ ⟨i, hi⟩ => ?_)
  obtain ⟨J, hJ, hJd, hJe⟩ := h.exists_image x Z
  refine ⟨J, hJ, ?_, hJd, fun B' hB' => ?_⟩
  · rw [nonempty_iff_ne_empty]
    rintro rfl
    rw [coe_empty, Set.image_empty, C.hull_empty] at hJe
    have := C.subset_hull _ (Set.mem_image_of_mem x (mem_coe.2 hi))
    rw [← hJe] at this
    exact this
  · exact (C.hull_mono (Set.image_mono (coe_subset.2 hB'))).trans hJe.symm.subset

/-- If the finite sets of points have layered decompositions with respect to hulls, then the strong
Carathéodory number is at most `d`: the last layer has the largest hull. -/
theorem strongCaratheodoryBound_of_hasLayers
    (h : ∀ Y : Finset X, HasLayers (fun S : Finset X => C.hull (S : Set X)) d Y) :
    StrongCaratheodoryBound C d := by
  intro Y
  obtain ⟨t, P, -, hd, -, hP, hmono⟩ := h Y
  rcases t with _ | t
  · have : Y = ∅ := eq_empty_of_forall_notMem fun y hy => ((hP y).1 hy).choose.elim0
    exact ⟨∅, empty_subset _, by simp, by rw [this]⟩
  · have h0 : P (Fin.last t) ⊆ Y := fun y hy => (hP y).2 ⟨_, hy⟩
    refine ⟨P (Fin.last t), h0, hd _, (C.hull_mono (coe_subset.2 h0)).antisymm
      (C.hull_min (fun y hy => ?_) (C.hull_mem _))⟩
    obtain ⟨i, hi⟩ := (hP y).1 hy
    exact hmono (Fin.le_last i) (C.subset_hull _ hi)

/-! ### The equivalence of the strong invariants -/

/-- **Equivalence of the strong invariants** (Theorem 3.4 of arXiv:2607.29403). Let `𝓖` be a
generating family of a convexity space and `d ≥ 1`. The following are equivalent:

1. the family of convex sets has VC dimension at most `d`;
2. every set of points in convex position has at most `d` elements;
3. the comatching number of the convex sets is at most `d`;
4. every finite family of convex sets contains at most `d` sets with the same intersection;
5. the same for finite subfamilies of `𝓖`;
6. every set of `d + 1` points has a strong Radon partition;
7. every finite set of points contains at most `d` points with the same hull;
8. every finite set of points has a partition into nonempty blocks of at most `d` points with
   increasing hulls;
9. every finite subfamily of `𝓖` has a partition into nonempty blocks of at most `d` sets with
   increasing intersections;
10. the same for finite families of convex sets. -/
theorem strongInvariants_tfae (h𝓖 : IsGenerating C 𝓖) (hd : 1 ≤ d) : List.TFAE [
    VCDimLE C.sets d,
    ∀ S : Set X, ConvexPosition C S → S.encard ≤ d,
    ¬ HasComatching C.sets (d + 1),
    StrongHellyBound C.sets d,
    StrongHellyBound 𝓖 d,
    ∀ S : Finset X, #S = d + 1 → HasStrongRadonPartition C (S : Set X),
    StrongCaratheodoryBound C d,
    ∀ Y : Finset X, HasLayers (fun S : Finset X => C.hull (S : Set X)) d Y,
    ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ 𝓖 →
      HasLayers (fun G : Finset (Set X) => ⋂₀ (G : Set (Set X))) d F,
    ∀ F : Finset (Set X), (F : Set (Set X)) ⊆ C.sets →
      HasLayers (fun G : Finset (Set X) => ⋂₀ (G : Set (Set X))) d F] := by
  tfae_have 1 → 2 := by
    intro h S hS
    by_contra! hlt
    obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
    have hfin : T.Finite := Set.finite_of_encard_eq_coe (k := d + 1) (by simpa using hTc)
    have h1 := vcDimLE_iff_forall_convexPosition.1 h hfin.toFinset (by simpa using hS.mono hT)
    rw [hfin.encard_eq_coe_toFinset_card] at hTc
    have h2 : #hfin.toFinset = d + 1 := by exact_mod_cast hTc
    omega
  tfae_have 2 → 1 := fun h => vcDimLE_iff_forall_convexPosition.2 fun T hT => by
    simpa using h T hT
  tfae_have 1 ↔ 3 := vcDimLE_iff_not_hasComatching
  tfae_have 1 ↔ 4 := (isGenerating_sets C).strongHellyBound_iff.symm
  tfae_have 1 ↔ 5 := h𝓖.strongHellyBound_iff.symm
  tfae_have 1 → 6 := fun h S hS => strongRadonBound_succ_iff.2 h S hS.ge
  tfae_have 6 → 1 := by
    refine fun h => vcDimLE_iff_forall_convexPosition.2 fun T hT => ?_
    by_contra! hlt
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    exact hasStrongRadonPartition_iff.1 (h T' hc) (hT.mono (coe_subset.2 hT'))
  tfae_have 1 ↔ 7 := strongCaratheodoryBound_iff.symm
  tfae_have 7 → 8 := fun h Y => by simpa using h.hasLayers id Y
  tfae_have 8 → 7 := strongCaratheodoryBound_of_hasLayers
  tfae_have 5 → 9 := fun h F hF => h.hasLayers hd hF
  tfae_have 9 → 5 := strongHellyBound_of_hasLayers
  tfae_have 4 → 10 := fun h F hF => h.hasLayers hd hF
  tfae_have 10 → 4 := strongHellyBound_of_hasLayers
  tfae_finish

/-! ### The numbers -/

/-- The infimum of the natural numbers with a monotone property `P` is at most `n` if and only if
`P n` holds. -/
theorem iInf_natCast_le_iff {P : ℕ → Prop} (hP : Monotone P) :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ n ↔ P n := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (k : ℕ) (_ : P k), (k : ℕ∞) := le_iInf₂ fun k hk => by
    rw [Nat.cast_le]
    by_contra! hlt
    exact hn (hP (Nat.lt_succ_iff.1 hlt) hk)
  have h2 := h1.trans h
  rw [Nat.cast_le] at h2
  omega

/-- Two elements of `ℕ∞` with the same natural numbers as upper bounds are equal. -/
theorem enat_eq_of_forall_le_natCast_iff {a b : ℕ∞} (h : ∀ n : ℕ, a ≤ n ↔ b ≤ n) : a = b := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne b ⊤ with rfl | hb
    · exact le_top
    · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hb
      exact (h n).2 le_rfl
  · rcases eq_or_ne a ⊤ with rfl | ha
    · exact le_top
    · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 ha
      exact (h n).1 le_rfl

/-- The *VC dimension* of a family `𝓕` of subsets of `X`: the largest size of a finite set of points
all of whose subsets are traces of members of `𝓕`, in `ℕ∞`. -/
noncomputable def vcDimension (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨆ (T : Finset X) (_ : ∀ S ⊆ T, ∃ γ ∈ 𝓕, ∀ x ∈ T, x ∈ γ ↔ x ∈ S), (#T : ℕ∞)

/-- The *comatching number* of a family `𝓕` of sets: the largest size of a comatching, in `ℕ∞`. -/
noncomputable def comatchingNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨆ (m : ℕ) (_ : HasComatching 𝓕 m), (m : ℕ∞)

/-- The *strong Helly number* of a family `𝓕` of sets: the least `d` such that every finite
subfamily `F` contains at most `d` sets with the same intersection as `F`, in `ℕ∞`. -/
noncomputable def strongHellyNumber (𝓕 : Set (Set X)) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : StrongHellyBound 𝓕 d), (d : ℕ∞)

variable (C) in
/-- The *strong Carathéodory number* of a convexity space: the least `d` such that every finite set
`S` contains at most `d` points with the same hull as `S`, in `ℕ∞`. -/
noncomputable def strongCaratheodoryNumber : ℕ∞ :=
  ⨅ (d : ℕ) (_ : StrongCaratheodoryBound C d), (d : ℕ∞)

variable (C) in
/-- The *strong Radon number* of a convexity space: the least `n` such that every finite set of at
least `n` points has a strong Radon partition, in `ℕ∞`. -/
noncomputable def strongRadonNumber : ℕ∞ :=
  ⨅ (n : ℕ) (_ : StrongRadonBound C n), (n : ℕ∞)

/-- `vcDimension 𝓕 ≤ d` means that no `d + 1` points are shattered. -/
theorem vcDimension_le_iff : vcDimension 𝓕 ≤ d ↔ VCDimLE 𝓕 d := by
  simp only [vcDimension, iSup_le_iff, Nat.cast_le]
  constructor
  · intro h T hT
    by_contra! hcon
    have := h T hcon
    omega
  · intro h T hT
    by_contra! hlt
    obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    obtain ⟨S, hS, h'⟩ := h T' hc
    obtain ⟨γ, hγ, hx⟩ := hT S (hS.trans hT')
    exact h' γ hγ fun x hxT => hx x (hT' hxT)

/-- `comatchingNumber 𝓕 ≤ d` means that there is no comatching of size `d + 1`. -/
theorem comatchingNumber_le_iff : comatchingNumber 𝓕 ≤ d ↔ ¬ HasComatching 𝓕 (d + 1) := by
  simp only [comatchingNumber, iSup_le_iff, Nat.cast_le]
  refine ⟨fun h h' => absurd (h _ h') (by omega), fun h m hm => ?_⟩
  by_contra! hlt
  exact h (hm.anti hlt)

/-- `strongHellyNumber 𝓕 ≤ d` means that `d` has the strong Helly property. -/
theorem strongHellyNumber_le_iff : strongHellyNumber 𝓕 ≤ d ↔ StrongHellyBound 𝓕 d :=
  iInf_natCast_le_iff fun _ _ hmn h => h.mono hmn

/-- `strongCaratheodoryNumber C ≤ d` means that `d` has the strong Carathéodory property. -/
theorem strongCaratheodoryNumber_le_iff :
    strongCaratheodoryNumber C ≤ d ↔ StrongCaratheodoryBound C d :=
  iInf_natCast_le_iff fun _ _ hmn h => h.mono hmn

/-- `strongRadonNumber C ≤ n` means that at least `n` points have a strong Radon partition. -/
theorem strongRadonNumber_le_iff : strongRadonNumber C ≤ n ↔ StrongRadonBound C n :=
  iInf_natCast_le_iff fun _ _ hmn h => h.mono hmn

/-- The strong Helly number of a family of sets is its comatching number. -/
theorem strongHellyNumber_eq_comatchingNumber (𝓕 : Set (Set X)) :
    strongHellyNumber 𝓕 = comatchingNumber 𝓕 :=
  enat_eq_of_forall_le_natCast_iff fun n => by
    rw [strongHellyNumber_le_iff, comatchingNumber_le_iff, strongHellyBound_iff_not_hasComatching]

/-- The strong Helly number of a generating family is the VC dimension of the convex sets. -/
theorem IsGenerating.strongHellyNumber_eq (h : IsGenerating C 𝓖) :
    strongHellyNumber 𝓖 = vcDimension C.sets :=
  enat_eq_of_forall_le_natCast_iff fun n => by
    rw [strongHellyNumber_le_iff, vcDimension_le_iff, h.strongHellyBound_iff]

variable (C) in
/-- **The strong invariants of a convexity space agree** (Theorem 1.1 of arXiv:2607.29403): the VC
dimension of the family of convex sets is equal to the strong Helly number, to the strong
Carathéodory number, to the comatching number and to the strong Radon number minus one. -/
theorem strongInvariants_eq :
    strongHellyNumber C.sets = vcDimension C.sets ∧
      strongCaratheodoryNumber C = vcDimension C.sets ∧
      comatchingNumber C.sets = vcDimension C.sets ∧
      strongRadonNumber C = vcDimension C.sets + 1 := by
  refine ⟨(isGenerating_sets C).strongHellyNumber_eq, enat_eq_of_forall_le_natCast_iff fun n => ?_,
    enat_eq_of_forall_le_natCast_iff fun n => ?_, enat_eq_of_forall_le_natCast_iff fun n => ?_⟩
  · rw [strongCaratheodoryNumber_le_iff, vcDimension_le_iff, strongCaratheodoryBound_iff]
  · rw [comatchingNumber_le_iff, vcDimension_le_iff, vcDimLE_iff_not_hasComatching]
  · rw [strongRadonNumber_le_iff]
    rcases n with _ | n
    · refine iff_of_false (fun h => ?_) (by simp)
      obtain ⟨A, B, ⟨a, ha⟩, -, -, hAB, -⟩ := h ∅ (by simp)
      have h1 : a ∈ A ∪ B := Or.inl ha
      rw [hAB] at h1
      simp at h1
    · rw [strongRadonBound_succ_iff, ← vcDimension_le_iff, Nat.cast_add, Nat.cast_one,
        ENat.add_le_add_iff_right ENat.one_ne_top]

/-! ### Partition numbers -/

/-- **The bound of R. E. Jamison for the partition numbers** (Theorem 3.7 of arXiv:2607.29403): if
the family of convex sets has VC dimension at most `d`, then any `d (t - 1) + 1` points, which may
coincide, can be divided into `t` parts whose hulls have a common point. The points have at least
`t` layers of at most `d` points, and the smallest hull is contained in the hulls of all layers. -/
theorem VCDimLE.partitionBound (h : VCDimLE C.sets d) (ht : 1 ≤ t) :
    PartitionBound C t (d * (t - 1) + 1) := by
  classical
  intro x
  obtain ⟨k, P, h0, hd, hdis, hP, hmono⟩ :=
    (strongCaratheodoryBound_iff.2 h).hasLayers x univ
  have hk : t ≤ k := by
    have h1 : #(univ : Finset (Fin (d * (t - 1) + 1))) ≤ ∑ i, #(P i) := by
      refine (card_le_card fun y _ => ?_).trans card_biUnion_le
      obtain ⟨i, hi⟩ := (hP y).1 (mem_univ y)
      exact mem_biUnion.2 ⟨i, mem_univ i, hi⟩
    have h2 : ∑ i, #(P i) ≤ k * d := by
      simpa using sum_le_card_nsmul (univ : Finset (Fin k)) (fun i => #(P i)) d fun i _ => hd i
    rw [card_univ, Fintype.card_fin] at h1
    by_contra! hlt
    have h3 : k * d ≤ d * (t - 1) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left d (by omega)
    omega
  obtain ⟨y, hy⟩ := h0 ⟨0, by omega⟩
  refine ⟨fun i => if hi : ∃ j : Fin t, i ∈ P (Fin.castLE hk j) then hi.choose else ⟨0, ht⟩, x y,
    Set.mem_iInter.2 fun j => ?_⟩
  have h1 : x y ∈ C.hull (x '' (P (Fin.castLE hk j) : Set _)) :=
    hmono (a := ⟨0, by omega⟩) (Fin.mk_le_of_le_val (Nat.zero_le _))
      (C.subset_hull _ (Set.mem_image_of_mem x (mem_coe.2 hy)))
  refine C.hull_mono (Set.image_mono fun i hi => ?_) h1
  have hi' : ∃ j : Fin t, i ∈ P (Fin.castLE hk j) := ⟨j, hi⟩
  simp only [Set.mem_preimage, dite_eq_left hi', Set.mem_singleton_iff]
  by_contra hne
  exact disjoint_left.1 (hdis ((Fin.castLE_injective hk).ne hne)) hi'.choose_spec hi

/-- **The bound of R. E. Jamison** (Theorem 3.7 of arXiv:2607.29403) in terms of the partition
number: `r_t ≤ d (t - 1) + 1` if the family of convex sets has VC dimension at most `d`. -/
theorem partitionNumber_le_of_vcDimLE (h : VCDimLE C.sets d) (ht : 1 ≤ t) :
    partitionNumber C t ≤ (d * (t - 1) + 1 : ℕ) :=
  (partitionNumber_le_iff ht).2 (h.partitionBound ht)

end TopComb.AbstractConvexity
