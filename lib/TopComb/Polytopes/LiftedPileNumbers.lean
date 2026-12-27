module

public import TopComb.Polytopes.LiftedPiles
public import TopComb.Polytopes.FaceDictionary

/-!
# The numbers of faces of a lifted pile of cubes

* `TopComb.Polytopes.freeCoords A`: the coordinates `i` such that `A i` has at least two elements.
* `TopComb.Polytopes.affineDim_face_of_isLowerLabel`, `…_of_isUpperLabel`, `…_of_isSideLabel`: the
  dimension of the face with the label `A` is the number of the free coordinates; for a vertical
  face with a free coordinate `i` such that `z i ≥ 2` it is greater by one.
* `TopComb.Polytopes.affineDim_liftedPile`: the lifted pile over a box in `ℝᵈ` has dimension `d + 1`
  if `z i ≥ 2` for some `i`.
* `TopComb.Polytopes.faceCount_liftedPile`: **the numbers of faces.** With
  `W k = binom d k - binom u k`, where `u` is the number of the `i` with `z i = 1`
  (`TopComb.Polytopes.card_wideSets_add`), the number of faces of dimension `k` is the number of
  cells of dimension `k` of the pile, plus `2 ^ (d - k) * W k`, plus `2 ^ (d - k + 1) * W (k - 1)`.

## References

* G. M. Ziegler, *Lectures on Polytopes*, Examples 5.4 and 5.5.
-/

@[expose] public section

open Set Convex

namespace TopComb.Polytopes

/-! ### Dimensions of sets in a product with the line -/

section Vertical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Set (E × ℝ)}

private theorem affineDim_fst_add : ∃ g : vectorSpan ℝ F →ₗ[ℝ] E, (∀ v, g v = v.1.1) ∧
    affineDim (Prod.fst '' F) + Module.finrank ℝ (LinearMap.ker g) = affineDim F := by
  refine ⟨(LinearMap.fst ℝ E ℝ).domRestrict (vectorSpan ℝ F), fun v => rfl, ?_⟩
  have h1 : vectorSpan ℝ (Prod.fst '' F) =
      (vectorSpan ℝ F).map (LinearMap.fst ℝ E ℝ) :=
    ((LinearMap.fst ℝ E ℝ).toAffineMap.map_vectorSpan (s := F)).symm
  rw [affineDim, affineDim, h1, ← LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.fst ℝ E ℝ).domRestrict (vectorSpan ℝ F)), LinearMap.range_domRestrict]

/-- The projection of a set without vertical directions has the same dimension. -/
theorem affineDim_eq_fst_image (h : ∀ v ∈ vectorSpan ℝ F, v.1 = 0 → v.2 = 0) :
    affineDim F = affineDim (Prod.fst '' F) := by
  obtain ⟨g, hg, hd⟩ := affineDim_fst_add (F := F)
  have h1 : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    rw [hg] at hv
    exact Subtype.ext (Prod.ext hv (h v.1 v.2 hv))
  rw [h1, finrank_bot, add_zero] at hd
  exact hd.symm

/-- The projection of a set with a vertical direction has a smaller dimension. -/
theorem affineDim_eq_fst_image_add_one {v : E × ℝ} (hv : v ∈ vectorSpan ℝ F) (h1 : v.1 = 0)
    (h2 : v.2 ≠ 0) : affineDim F = affineDim (Prod.fst '' F) + 1 := by
  obtain ⟨g, hg, hd⟩ := affineDim_fst_add (F := F)
  have h3 : Module.finrank ℝ (LinearMap.ker g) = 1 := by
    refine finrank_eq_one (⟨⟨v, hv⟩, by rw [LinearMap.mem_ker, hg]; exact h1⟩ : LinearMap.ker g)
      (fun h => h2 ?_) fun w => ⟨w.1.1.2 / v.2, ?_⟩
    · exact congrArg (fun w : LinearMap.ker g => w.1.1.2) h
    · have hw : w.1.1.1 = 0 := by
        rw [← hg]
        exact LinearMap.mem_ker.1 w.2
      refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
      · change (w.1.1.2 / v.2) • v.1 = w.1.1.1
        rw [h1, hw, smul_zero]
      · change (w.1.1.2 / v.2) * v.2 = w.1.1.2
        exact div_mul_cancel₀ _ h2
  omega

end Vertical

/-! ### The dimensions of the faces -/

variable {ι : Type*} [Fintype ι] {z : ι → ℕ} {f : ι → ℝ → ℝ} {A : ι → Finset ℕ}

/-- **The free coordinates** of a label: the `i` such that `A i` has at least two elements. -/
def freeCoords (A : ι → Finset ℕ) : Finset ι := Finset.univ.filter fun i => 2 ≤ (A i).card

@[simp] theorem mem_freeCoords {i : ι} : i ∈ freeCoords A ↔ 2 ≤ (A i).card := by
  simp [freeCoords]

private theorem affineDim_hull_cast {B : Finset ℕ} (hB : B.Nonempty) :
    affineDim (convexHull ℝ ((fun m : ℕ => (m : ℝ)) '' B)) = if 2 ≤ B.card then 1 else 0 := by
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · exact (Submodule.finrank_le _).trans (Module.finrank_self ℝ).le
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
      rw [← affineDim_segment (E := ℝ) (Nat.cast_injective.ne hab)]
      exact affineDim_mono ((convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ ⟨a, ha, rfl⟩) (subset_convexHull ℝ _ ⟨b, hb, rfl⟩))
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1
      (le_antisymm (by omega) (Finset.card_pos.2 hB))
    simp

/-- The projection of the convex hull of the points with the labels in a box. -/
theorem fst_image_convexHull_labelBox (f : ι → ℝ → ℝ) (A : ι → Finset ℕ) :
    Prod.fst '' convexHull ℝ (pilePoint f '' labelBox A) =
      univ.pi fun i => convexHull ℝ ((fun m : ℕ => (m : ℝ)) '' A i) := by
  have h1 := (LinearMap.fst ℝ (ι → ℝ) ℝ).image_convexHull (pilePoint f '' labelBox A)
  rw [LinearMap.coe_fst] at h1
  rw [h1, ← convexHull_pi]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩ i -
    exact ⟨m i, hm i, rfl⟩
  · intro h
    choose m hm hx using fun i => h i (mem_univ i)
    exact ⟨_, ⟨m, hm, rfl⟩, funext hx⟩

theorem affineDim_fst_image_labelBox (f : ι → ℝ → ℝ) (hA : ∀ i, (A i).Nonempty) :
    affineDim (Prod.fst '' convexHull ℝ (pilePoint f '' labelBox A)) = (freeCoords A).card := by
  rw [fst_image_convexHull_labelBox, affineDim_pi fun i =>
      ((Finset.coe_nonempty.2 (hA i)).image _).convexHull,
    Finset.sum_congr rfl fun i _ => affineDim_hull_cast (hA i), freeCoords, Finset.card_filter]

/-- A face that is not vertical. -/
private theorem affineDim_face_of_ne_zero {c : ι → ℝ} {s : ℝ} (hs : s ≠ 0)
    (hA : ∀ i, maxSet (fun m => c i * m + s * f i m) (z i) = A i) (hne : ∀ i, (A i).Nonempty) :
    affineDim (convexHull ℝ (pilePoint f '' labelBox A)) = (freeCoords A).card := by
  rw [← affineDim_fst_image_labelBox f hne]
  refine affineDim_eq_fst_image fun v hv h0 => ?_
  have h1 : vectorSpan ℝ (convexHull ℝ (pilePoint f '' labelBox A)) ≤
      LinearMap.ker (pileFunctional c s).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← (setOf_max_eq_convexHull c s hA).1] at hx hy
    have h2 := (hx.2 y hy.1).antisymm (hy.2 x hx.1)
    change pileFunctional c s (x - y) = 0
    rw [map_sub, h2, sub_self]
  have h2 : pileFunctional c s v = 0 := h1 hv
  rw [pileFunctional_apply, h0] at h2
  simpa [hs] using h2

variable (hz : ∀ i, 1 ≤ z i) (hf : ∀ i, ∀ k : ℕ, 2 * f i (k + 1) < f i k + f i (k + 2))
include hz hf

/-- **The dimension of a lower face.** -/
theorem affineDim_face_of_isLowerLabel (hA : ∀ i, IsLowerLabel (z i) (A i)) :
    affineDim (convexHull ℝ (pilePoint f '' labelBox A)) = (freeCoords A).card := by
  choose c hc using fun i => exists_maxSet_eq_of_isLowerLabel (hz i) (hf i) (hA i)
  exact affineDim_face_of_ne_zero (by norm_num) hc fun i => (hA i).nonempty

/-- **The dimension of an upper face.** -/
theorem affineDim_face_of_isUpperLabel (hA : ∀ i, IsUpperLabel (z i) (A i)) :
    affineDim (convexHull ℝ (pilePoint f '' labelBox A)) = (freeCoords A).card := by
  choose c hc using fun i => exists_maxSet_eq_of_isUpperLabel (hz i) (hf i) (hA i)
  exact affineDim_face_of_ne_zero one_ne_zero hc fun i => (hA i).nonempty

omit hz in
/-- **The dimension of a vertical face** with a free coordinate `i` such that `z i ≥ 2`. -/
theorem affineDim_face_of_isSideLabel (hA : ∀ i, IsSideLabel (z i) (A i))
    (hw : ∃ i ∈ freeCoords A, 2 ≤ z i) :
    affineDim (convexHull ℝ (pilePoint f '' labelBox A)) = (freeCoords A).card + 1 := by
  classical
  obtain ⟨i, hi, hzi⟩ := hw
  have hAi : A i = Finset.range (z i + 1) := by
    rw [mem_freeCoords] at hi
    rcases hA i with h | h | h
    · simp [h] at hi
    · simp [h] at hi
    · exact h
  obtain ⟨m, hm⟩ := labelBox_nonempty fun i => (hA i).nonempty
  let p : ℕ → (ι → ℝ) × ℝ := fun k => pilePoint f (Function.update m i k)
  have hp : ∀ k ≤ 2, p k ∈ convexHull ℝ (pilePoint f '' labelBox A) := fun k hk => by
    refine subset_convexHull ℝ _ ⟨_, fun j => ?_, rfl⟩
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, hAi, Finset.mem_range]
      omega
    · rw [Function.update_of_ne hj]
      exact hm j
  rw [← affineDim_fst_image_labelBox f fun i => (hA i).nonempty]
  refine affineDim_eq_fst_image_add_one (v := (p 0 - p 1) + (p 2 - p 1))
    (Submodule.add_mem _ (vsub_mem_vectorSpan ℝ (hp 0 (by norm_num)) (hp 1 (by norm_num)))
      (vsub_mem_vectorSpan ℝ (hp 2 le_rfl) (hp 1 (by norm_num)))) ?_ ?_
  · funext j
    change ((Function.update m i 0 j : ℕ) : ℝ) - (Function.update m i 1 j : ℕ) +
      ((Function.update m i 2 j : ℕ) - (Function.update m i 1 j : ℕ)) = 0
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self]
      norm_num
    · simp only [Function.update_of_ne hj]
      ring
  · change (∑ j, f j (Function.update m i 0 j : ℕ)) - ∑ j, f j (Function.update m i 1 j : ℕ) +
      (∑ j, f j (Function.update m i 2 j : ℕ) - ∑ j, f j (Function.update m i 1 j : ℕ)) ≠ 0
    have h1 : ∀ k, ∑ j, f j (Function.update m i k j : ℕ) =
        f i (k : ℕ) + ∑ j ∈ Finset.univ.erase i, f j (m j) := fun k => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [h1, h1, h1]
    have h2 := hf i 0
    push_cast at h2 ⊢
    rw [zero_add, zero_add] at h2
    linarith

/-- **The dimension of the lifted pile** is `d + 1` if `z i ≥ 2` for some `i`. -/
theorem affineDim_liftedPile (hw : ∃ i, 2 ≤ z i) :
    affineDim (liftedPile z f) = Fintype.card ι + 1 := by
  have hfree : ∀ i, i ∈ freeCoords fun i => Finset.range (z i + 1) := fun i => by
    rw [mem_freeCoords, Finset.card_range]
    have := hz i
    omega
  have h1 := affineDim_face_of_isSideLabel hf (z := z)
    (A := fun i => Finset.range (z i + 1)) (fun i => .inr (.inr rfl))
    (hw.imp fun i hi => ⟨hfree i, hi⟩)
  have h2 : labelBox (fun i => Finset.range (z i + 1)) = {m | ∀ i, m i ≤ z i} := by
    ext m
    simp [labelBox]
  have h3 : freeCoords (fun i => Finset.range (z i + 1)) = Finset.univ :=
    Finset.eq_univ_of_forall hfree
  rwa [h2, h3, Finset.card_univ] at h1

/-! ### The numbers of faces -/

omit hz hf in
/-- A label that is not a lower label has a free coordinate `i` with `z i ≥ 2`, and conversely. -/
theorem wide_iff_not_lower (hz : ∀ i, 1 ≤ z i)
    (hA : (∀ i, IsUpperLabel (z i) (A i)) ∨ ∀ i, IsSideLabel (z i) (A i)) :
    (∃ i ∈ freeCoords A, 2 ≤ z i) ↔ ¬ ∀ i, IsLowerLabel (z i) (A i) := by
  constructor
  · rintro ⟨i, hi, hzi⟩ h
    rw [mem_freeCoords] at hi
    have h1 : 0 ∈ A i ∧ z i ∈ A i := by
      rcases hA with hA | hA <;> rcases hA i with h' | h' | h' <;> rw [h'] at hi ⊢ <;> simp at hi ⊢
    rcases h i with ⟨k, -, hk⟩ | ⟨k, -, hk⟩ <;> rw [hk] at h1 <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 <;> omega
  · intro h
    by_contra! hcon
    refine h fun i => ?_
    have hzi := hz i
    have h1 : 2 ≤ (A i).card → z i = 1 := fun hi => by
      have := hcon i (mem_freeCoords.2 hi)
      omega
    rcases hA with hA | hA <;> rcases hA i with h' | h' | h'
    · exact .inl ⟨0, Nat.zero_le _, h'⟩
    · exact .inl ⟨_, le_rfl, h'⟩
    · have h2 : z i = 1 := h1 (by rw [h', Finset.card_pair (by omega)])
      exact .inr ⟨0, by omega, by rw [h', h2]⟩
    · exact .inl ⟨0, Nat.zero_le _, h'⟩
    · exact .inl ⟨_, le_rfl, h'⟩
    · have h2 : z i = 1 := h1 (by rw [h', Finset.card_range]; omega)
      exact .inr ⟨0, by omega, by rw [h', h2]; rfl⟩

omit hz hf in
/-- A label with a free coordinate `i` with `z i ≥ 2` is not both an upper label and a side
label. -/
theorem not_upper_and_side_of_wide (hw : ∃ i ∈ freeCoords A, 2 ≤ z i)
    (h : ∀ i, IsUpperLabel (z i) (A i)) : ¬ ∀ i, IsSideLabel (z i) (A i) := by
  obtain ⟨i, hi, hzi⟩ := hw
  intro h'
  rw [mem_freeCoords] at hi
  have h1 : A i = {0, z i} := by
    rcases h i with h2 | h2 | h2
    · simp [h2] at hi
    · simp [h2] at hi
    · exact h2
  have h2 : A i = Finset.range (z i + 1) := by
    rcases h' i with h2 | h2 | h2
    · simp [h2] at hi
    · simp [h2] at hi
    · exact h2
  have h3 : 1 ∈ A i := by
    rw [h2, Finset.mem_range]
    omega
  rw [h1, Finset.mem_insert, Finset.mem_singleton] at h3
  omega

section Count

variable [DecidableEq ι]

omit hz hf in
/-- **Counting labels**: the number of the families `A` with `A i` in `O₁ i`, a list of sets with
one element, or in `O₂ i`, a list of sets with at least two elements, such that the set of the free
coordinates belongs to `𝒯`. -/
theorem card_labels {O₁ O₂ : ι → Finset (Finset ℕ)} (h₁ : ∀ i, ∀ B ∈ O₁ i, B.card < 2)
    (h₂ : ∀ i, ∀ B ∈ O₂ i, 2 ≤ B.card) (𝒯 : Finset (Finset ι)) :
    {A : ι → Finset ℕ | (∀ i, A i ∈ O₁ i ∨ A i ∈ O₂ i) ∧ freeCoords A ∈ 𝒯}.ncard =
      ∑ T ∈ 𝒯, ∏ i, if i ∈ T then (O₂ i).card else (O₁ i).card := by
  have hfree : ∀ (T : Finset ι) (A : ι → Finset ℕ),
      A ∈ Fintype.piFinset (fun i => if i ∈ T then O₂ i else O₁ i) → freeCoords A = T := by
    intro T A hA
    ext i
    rw [mem_freeCoords]
    have := Fintype.mem_piFinset.1 hA i
    split_ifs at this with h
    · exact iff_of_true (h₂ i _ this) h
    · exact iff_of_false (h₁ i _ this).not_ge h
  have h : {A : ι → Finset ℕ | (∀ i, A i ∈ O₁ i ∨ A i ∈ O₂ i) ∧ freeCoords A ∈ 𝒯} =
      (𝒯.biUnion fun T => Fintype.piFinset fun i => if i ∈ T then O₂ i else O₁ i :
        Finset (ι → Finset ℕ)) := by
    ext A
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨hA, hT⟩
      refine ⟨_, hT, Fintype.mem_piFinset.2 fun i => ?_⟩
      split_ifs with hi
      · rw [mem_freeCoords] at hi
        exact (hA i).resolve_left fun h' => (h₁ i _ h').not_ge hi
      · rw [mem_freeCoords] at hi
        exact (hA i).resolve_right fun h' => hi (h₂ i _ h')
    · rintro ⟨T, hT, hA⟩
      refine ⟨fun i => ?_, (hfree T A hA).symm ▸ hT⟩
      have := Fintype.mem_piFinset.1 hA i
      split_ifs at this
      exacts [.inr this, .inl this]
  rw [h, ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
  · intro T _ T' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun A hA hA' => hne ((hfree T A hA).symm.trans (hfree T' A hA'))

omit hz hf in
/-- The sets of `k` coordinates that contain a coordinate `i` with `z i ≥ 2`. -/
def wideSets (z : ι → ℕ) (k : ℕ) : Finset (Finset ι) :=
  (Finset.powersetCard k Finset.univ).filter fun T => ∃ i ∈ T, 2 ≤ z i

omit hf [DecidableEq ι] in
/-- The number of the sets of `k` coordinates that contain a coordinate `i` with `z i ≥ 2`. -/
theorem card_wideSets_add (k : ℕ) : (wideSets z k).card +
    (Finset.univ.filter fun i => z i = 1).card.choose k = (Fintype.card ι).choose k := by
  rw [← Finset.card_powersetCard, ← Finset.card_univ, ← Finset.card_powersetCard, wideSets,
    ← Finset.card_filter_add_card_filter_not (s := Finset.powersetCard k Finset.univ)
      fun T : Finset ι => ∃ i ∈ T, 2 ≤ z i]
  congr 2
  ext T
  rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Finset.subset_univ _, h2⟩, ?_⟩
    rintro ⟨i, hi, hzi⟩
    have := (Finset.mem_filter.1 (h1 hi)).2
    omega
  · rintro ⟨⟨-, h2⟩, h1⟩
    refine ⟨fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩, h2⟩
    by_contra hne
    exact h1 ⟨i, hi, by have := hz i; omega⟩

omit hz hf in
private theorem ncard_lowerLabels (k : ℕ) :
    {A | (∀ i, IsLowerLabel (z i) (A i)) ∧ (freeCoords A).card = k}.ncard =
      ∑ T ∈ Finset.powersetCard k Finset.univ, ∏ i, if i ∈ T then z i else z i + 1 := by
  have h := card_labels (O₁ := fun i => (Finset.range (z i + 1)).image fun k => {k})
    (O₂ := fun i => (Finset.range (z i)).image fun k => {k, k + 1}) (by simp)
    (by
      intro i B hB
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hB
      rw [Finset.card_pair (by omega)]) (Finset.powersetCard k Finset.univ)
  have hinj : Function.Injective fun k : ℕ => ({k, k + 1} : Finset ℕ) := fun a b hab => by
    have hab' : ({a, a + 1} : Finset ℕ) = {b, b + 1} := hab
    have h1 : a ∈ ({b, b + 1} : Finset ℕ) := hab' ▸ Finset.mem_insert_self _ _
    have h2 : b ∈ ({a, a + 1} : Finset ℕ) := hab' ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    omega
  simp only [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_range] at h
  rw [← h]
  congr 1
  ext A
  simp [IsLowerLabel, Finset.mem_powersetCard, eq_comm]

omit hf in
private theorem ncard_wideLabels {R : ℕ → Finset ℕ → Prop} {B : ℕ → Finset ℕ}
    (hR : ∀ n A, R n A ↔ A = {0} ∨ A = {n} ∨ A = B n) (hB : ∀ n, 1 ≤ n → 2 ≤ (B n).card) (k : ℕ) :
    {A | (∀ i, R (z i) (A i)) ∧ (∃ i ∈ freeCoords A, 2 ≤ z i) ∧ (freeCoords A).card = k}.ncard =
      2 ^ (Fintype.card ι - k) * (wideSets z k).card := by
  have h := card_labels (O₁ := fun i => {{0}, {z i}}) (O₂ := fun i => {B (z i)}) (by simp)
    (fun i A hA => Finset.mem_singleton.1 hA ▸ hB _ (hz i)) (wideSets z k)
  have h1 : ∀ T ∈ wideSets z k, (∏ i, if i ∈ T then ({B (z i)} : Finset (Finset ℕ)).card else
      ({{0}, {z i}} : Finset (Finset ℕ)).card) = 2 ^ (Fintype.card ι - k) := by
    intro T hT
    have hc : T.card = k := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2
    have h2 : ∀ i, ({{0}, {z i}} : Finset (Finset ℕ)).card = 2 := fun i =>
      Finset.card_pair fun h' => by
        have := Finset.singleton_injective h'
        have := hz i
        omega
    simp only [h2, Finset.card_singleton]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.filter_not,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ]
    simp [hc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm] at h
  rw [← h]
  congr 1
  ext A
  simp only [mem_ofPred_eq, hR, wideSets, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  tauto

/-- **The numbers of faces of a lifted pile** over a box in `ℝᵈ`: the number of the faces of
dimension `k` is the number of the cells of dimension `k` of the pile, plus the numbers of the upper
and of the vertical faces that are not lower faces. -/
theorem faceCount_liftedPile (k : ℕ) : faceCount (liftedPile z f) k =
    ∑ T ∈ Finset.powersetCard k Finset.univ, (∏ i, if i ∈ T then z i else z i + 1) +
      2 ^ (Fintype.card ι - k) * (wideSets z k).card +
      if k = 0 then 0 else 2 ^ (Fintype.card ι - (k - 1)) * (wideSets z (k - 1)).card := by
  let L : Set (ι → Finset ℕ) := {A | (∀ i, IsLowerLabel (z i) (A i)) ∧ (freeCoords A).card = k}
  let U : Set (ι → Finset ℕ) := {A | (∀ i, IsUpperLabel (z i) (A i)) ∧
    (∃ i ∈ freeCoords A, 2 ≤ z i) ∧ (freeCoords A).card = k}
  let S : Set (ι → Finset ℕ) := {A | (∀ i, IsSideLabel (z i) (A i)) ∧
    (∃ i ∈ freeCoords A, 2 ≤ z i) ∧ (freeCoords A).card + 1 = k}
  have hL := ncard_lowerLabels (z := z) k
  have hU : U.ncard = 2 ^ (Fintype.card ι - k) * (wideSets z k).card :=
    ncard_wideLabels hz (R := IsUpperLabel) (B := fun n => {0, n}) (fun n A => Iff.rfl)
      (fun n hn => by rw [Finset.card_pair (by omega)]) k
  have hS : S.ncard =
      if k = 0 then 0 else 2 ^ (Fintype.card ι - (k - 1)) * (wideSets z (k - 1)).card := by
    split_ifs with hk
    · have h1 : S = ∅ := eq_empty_of_forall_notMem fun A hA => by
        have := hA.2.2
        omega
      rw [h1, ncard_empty]
    · rw [← ncard_wideLabels hz (R := IsSideLabel) (B := fun n => Finset.range (n + 1))
        (fun n A => Iff.rfl) (fun n hn => by rw [Finset.card_range]; omega) (k - 1)]
      congr 1
      ext A
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      omega
  -- the faces of dimension `k`
  have hfaces : {F | IsKFace (liftedPile z f) k F} =
      (fun A => convexHull ℝ (pilePoint f '' labelBox A)) '' (L ∪ U ∪ S) := by
    ext F
    rw [mem_ofPred_eq, isKFace_iff, ← and_assoc, isFace_liftedPile_iff hz hf]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hd⟩
      refine ⟨A, ?_, rfl⟩
      by_cases hlow : ∀ i, IsLowerLabel (z i) (A i)
      · exact .inl (.inl ⟨hlow, by rwa [affineDim_face_of_isLowerLabel hz hf hlow] at hd⟩)
      rcases hA with hA | hA | hA
      · exact absurd hA hlow
      · exact .inl (.inr ⟨hA, (wide_iff_not_lower hz (.inl hA)).2 hlow,
          by rwa [affineDim_face_of_isUpperLabel hz hf hA] at hd⟩)
      · have hw := (wide_iff_not_lower hz (.inr hA)).2 hlow
        exact .inr ⟨hA, hw, by rwa [affineDim_face_of_isSideLabel hf hA hw] at hd⟩
    · rintro ⟨A, ((⟨hA, hd⟩ | ⟨hA, -, hd⟩) | ⟨hA, hw, hd⟩), rfl⟩
      · exact ⟨⟨A, .inl hA, rfl⟩, (affineDim_face_of_isLowerLabel hz hf hA).trans hd⟩
      · exact ⟨⟨A, .inr (.inl hA), rfl⟩, (affineDim_face_of_isUpperLabel hz hf hA).trans hd⟩
      · exact ⟨⟨A, .inr (.inr hA), rfl⟩, (affineDim_face_of_isSideLabel hf hA hw).trans hd⟩
  have hlabel : ∀ A ∈ L ∪ U ∪ S, IsPileLabel z A := by
    rintro A ((hA | hA) | hA)
    exacts [.inl hA.1, .inr (.inl hA.1), .inr (.inr hA.1)]
  have hinj : InjOn (fun A => convexHull ℝ (pilePoint f '' labelBox A)) (L ∪ U ∪ S) := by
    intro A hA B hB h
    have hA' := hlabel A hA
    have hB' := hlabel B hB
    have h' : convexHull ℝ (pilePoint f '' labelBox A) =
      convexHull ℝ (pilePoint f '' labelBox B) := h
    refine labelBox_injective hA'.nonempty hB'.nonempty
      (Set.ext fun m => ⟨fun hm => ?_, fun hm => ?_⟩)
    · rw [← pilePoint_mem_iff hz hf hB' (hA'.le hm), ← h', pilePoint_mem_iff hz hf hA' (hA'.le hm)]
      exact hm
    · rw [← pilePoint_mem_iff hz hf hA' (hB'.le hm), h', pilePoint_mem_iff hz hf hB' (hB'.le hm)]
      exact hm
  have hfin : (L ∪ U ∪ S).Finite := by
    refine Finite.of_finite_image ?_ hinj
    rw [← hfaces]
    exact (isPolytope_liftedPile z f).finite_faces.subset fun F hF => (isKFace_iff.1 hF).1
  have hd1 : Disjoint L U := disjoint_left.2 fun A hA hA' =>
    (wide_iff_not_lower hz (.inl hA'.1)).1 hA'.2.1 hA.1
  have hd2 : Disjoint (L ∪ U) S := disjoint_left.2 fun A hA hA' => by
    rcases hA with hA | hA
    · exact (wide_iff_not_lower hz (.inr hA'.1)).1 hA'.2.1 hA.1
    · exact not_upper_and_side_of_wide hA.2.1 hA.1 hA'.1
  have hcount : faceCount (liftedPile z f) k = {F | IsKFace (liftedPile z f) k F}.ncard := by
    rw [faceCount_def, ← Nat.card_coe_set_eq]
    rfl
  rw [hcount, hfaces, hinj.ncard_image,
    ncard_union_eq hd2 (hfin.subset subset_union_left) (hfin.subset subset_union_right),
    ncard_union_eq hd1 (hfin.subset (subset_union_left.trans subset_union_left))
      (hfin.subset (subset_union_right.trans subset_union_left)), hU, hS]
  exact congrArg (· + _ + _) hL

end Count

end TopComb.Polytopes
