module

public import TopComb.MatroidGeometry.FlatLattice
public import TopComb.MatroidGeometry.ModularCircuits

/-!
# The axioms for flats

Let `ℱ` be a family of subsets of a finite set `E` that contains `E` and is closed under
intersections. By a theorem of Crapo, `ℱ` is the set of flats of a matroid on `E` if and only if for
every `X ∈ ℱ` the sets `Y \ X`, where `Y` runs over the elements of `ℱ` that cover `X`, form a
partition of `E \ X`. If every element of `ℱ` is an intersection of maximal proper elements, then it
suffices to consider those `X` for which the longest chains of `ℱ` above `X` have length two.

## Main definitions

* `IsPartitionFamily s T`: the sets `s i` are nonempty, disjoint and have the union `T`.
* `HasFlatSeparation E X`: the sets `Y \ X` for the covers `Y` of `X` form a partition of `E \ X`.
* `HasSeparation x`: Crapo's separation property for an element `x` of a poset, in terms of the
  atoms.
* `IsIntersectionGenerated E ℱ`: `ℱ` contains `E`, is closed under intersections, and its elements
  are intersections of maximal proper elements.

## Main results

* `hasFlatSeparation_of_isFlat`: the flats of a matroid have the separation property.
* `exists_matroid_isFlat_iff_coheight_two`: it suffices to consider the elements of coheight two.
* `exists_matroid_isFlat_iff_hasFlatSeparation`: Crapo's axioms for flats.
* `hasSeparation_iff_hasFlatSeparation`: the comparison of the two separation properties.
* `exists_matroid_isFlat_iff_atoms`: the axioms in terms of the atoms of `ℱ`.

## Implementation notes

For the second result the complements of the maximal proper elements of `ℱ` are the circuits of a
matroid by elimination between modular pairs, and `ℱ` is the set of flats of the dual matroid.

## References

* H. H. Crapo, *Structure theory for geometric lattices*, Rend. Sem. Mat. Univ. Padova 38 (1967),
  14–22.
* E. Delucchi, *Modular elimination in matroids and oriented matroids*, European J. Combin. 32
  (2011), 339–343, arXiv:1002.2357.
* J. Oxley, *Matroid theory*, 2nd edition, Oxford University Press, 2011, Section 1.4.
-/

@[expose] public section

open Set Matroid

namespace TopComb.MatroidGeometry

variable {α : Type*} {M : Matroid α} {E K : Set α} {ℱ : Set (Set α)}

/-! ### Cocircuits and flats -/

/-- The complement of a cocircuit is a flat. -/
theorem isFlat_ground_sdiff (hK : M.IsCocircuit K) : M.IsFlat (M.E \ K) := by
  refine isFlat_iff_closure_eq.2 (Subset.antisymm (fun e he => ⟨M.closure_subset_ground _ he,
    fun heK => ?_⟩) (M.subset_closure _ sdiff_subset))
  obtain ⟨C, hCs, hC, heC⟩ := exists_isCircuit_of_mem_closure he fun h => h.2 heK
  exact hC.inter_isCocircuit_ne_singleton hK (e := e) (Subset.antisymm
    (fun x hx => (hCs hx.1).resolve_right fun h => h.2 hx.2) (singleton_subset_iff.2 ⟨heC, heK⟩))

/-- An element outside a flat `F` is in a cocircuit that is disjoint from `F`. -/
theorem exists_isCocircuit_of_notMem_isFlat {F : Set α} (hF : M.IsFlat F) {e : α} (he : e ∈ M.E)
    (heF : e ∉ F) : ∃ K, M.IsCocircuit K ∧ e ∈ K ∧ Disjoint F K :=
  exists_isCocircuit_of_notMem_closure hF.subset_ground he (by rwa [hF.closure])

/-! ### The separation property -/

/-- The sets `s i` form a **partition** of `T`: they are nonempty, pairwise disjoint, and their
union is `T`. -/
structure IsPartitionFamily {ι β : Type*} (s : ι → Set β) (T : Set β) : Prop where
  /-- The sets are nonempty. -/
  nonempty : ∀ i, (s i).Nonempty
  /-- An element is in at most one of the sets. -/
  eq_of_mem : ∀ {i j x}, x ∈ s i → x ∈ s j → i = j
  /-- The union is `T`. -/
  iUnion_eq : ⋃ i, s i = T

theorem IsPartitionFamily.exists_mem {ι β : Type*} {s : ι → Set β} {T : Set β}
    (h : IsPartitionFamily s T) {x : β} (hx : x ∈ T) : ∃ i, x ∈ s i :=
  mem_iUnion.1 (h.iUnion_eq.symm.subset hx)

/-- **The separation property of flats** for an element `X` of a family `ℱ` of subsets of `E`: the
sets `Y \ X` for the elements `Y` of `ℱ` that cover `X` form a partition of `E \ X`. -/
def HasFlatSeparation (E : Set α) (X : ℱ) : Prop :=
  IsPartitionFamily (fun Y : {Y : ℱ // X ⋖ Y} => ((Y : ℱ) : Set α) \ X) (E \ X)

/-- The atoms of a poset: the elements that cover the least element. -/
def posetAtoms (P : Type*) [PartialOrder P] : Set P := {a | ∃ b, IsBot b ∧ b ⋖ a}

theorem mem_posetAtoms_iff {P : Type*} [PartialOrder P] [OrderBot P] {a : P} :
    a ∈ posetAtoms P ↔ IsAtom a := by
  rw [← bot_covBy_iff]
  exact ⟨fun ⟨b, hb, h⟩ => (isBot_iff_eq_bot.1 hb) ▸ h, fun h => ⟨⊥, isBot_bot, h⟩⟩

/-- **Crapo's separation property** for an element `x` of a poset: the sets of the atoms below `y`
that are not below `x`, where `y` runs over the elements that cover `x`, form a partition of the set
of the atoms that are not below `x`. -/
def HasSeparation {P : Type*} [PartialOrder P] (x : P) : Prop :=
  IsPartitionFamily (fun y : {y : P // x ⋖ y} => {a ∈ posetAtoms P | a ≤ y} \ {a | a ≤ x})
    (posetAtoms P \ {a | a ≤ x})

/-- The family `ℱ` of subsets of `E` is **intersection-generated**: it contains `E`, is closed under
intersections, and every element is the intersection of maximal elements of `ℱ \ {E}`. The set `E`
is the empty intersection. -/
structure IsIntersectionGenerated (E : Set α) (ℱ : Set (Set α)) : Prop where
  /-- The elements are subsets of `E`. -/
  subset_ground : ∀ F ∈ ℱ, F ⊆ E
  /-- The set `E` is an element. -/
  ground_mem : E ∈ ℱ
  /-- The family is closed under intersections. -/
  inter_mem : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ
  /-- The elements are intersections of maximal proper elements. -/
  exists_eq_inter : ∀ F ∈ ℱ, ∃ 𝒯 ⊆ {H | Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H}, F = E ∩ ⋂₀ 𝒯

/-- An element of an intersection-generated family that does not contain `e ∈ E` is contained in a
maximal proper element that does not contain `e`. -/
theorem IsIntersectionGenerated.exists_maximal (h : IsIntersectionGenerated E ℱ) {F : Set α}
    (hF : F ∈ ℱ) {e : α} (he : e ∈ E) (heF : e ∉ F) :
    ∃ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ F ⊆ H ∧ e ∉ H := by
  obtain ⟨𝒯, h𝒯, rfl⟩ := h.exists_eq_inter F hF
  have h1 : ¬∀ H ∈ 𝒯, e ∈ H := fun h => heF ⟨he, h⟩
  push Not at h1
  obtain ⟨H, hH, heH⟩ := h1
  exact ⟨H, h𝒯 hH, inter_subset_right.trans (sInter_subset_of_mem hH), heH⟩

/-- A family that is closed under intersections of two elements is closed under finite
intersections. -/
theorem inter_sInter_mem (hE : E ∈ ℱ) (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ) {𝒯 : Set (Set α)}
    (hfin : 𝒯.Finite) (h𝒯 : 𝒯 ⊆ ℱ) : E ∩ ⋂₀ 𝒯 ∈ ℱ := by
  induction 𝒯, hfin using Set.Finite.induction_on with
  | empty => simpa using hE
  | @insert F 𝒯 _ _ ih =>
    rw [sInter_insert, inter_left_comm]
    exact hinter _ (h𝒯 (mem_insert _ _)) _ (ih ((subset_insert _ _).trans h𝒯))

/-! ### The flats of a matroid have the separation property -/

/-- **The flats of a matroid have the separation property.** Let `ℱ` be the set of flats of a
matroid. For every flat `X` the sets `Y \ X`, where `Y` runs over the flats that cover `X`, form a
partition of the complement of `X`. -/
theorem hasFlatSeparation_of_isFlat (h : ∀ F, M.IsFlat F ↔ F ∈ ℱ) (X : ℱ) :
    HasFlatSeparation M.E X := by
  obtain rfl : ℱ = {F | M.IsFlat F} := Set.ext fun F => (h F).symm
  have hcov : ∀ {e : α} (he : e ∈ M.E), e ∉ (X : Set α) →
      X ⋖ (⟨M.closure (insert e X), M.isFlat_closure _⟩ : {F | M.IsFlat F}) := fun he heX =>
    covBy_closure_insert X he heX
  have hmem : ∀ {e : α}, e ∈ M.E → e ∈ M.closure (insert e X) := fun he =>
    M.subset_closure _ (insert_subset he X.2.subset_ground) (mem_insert _ _)
  -- a cover of `X` that contains `e` is the closure of `X ∪ {e}`
  have huniq : ∀ {e : α} (Y : {F | M.IsFlat F}), X ⋖ Y → e ∈ (Y : Set α) \ X →
      Y = ⟨M.closure (insert e X), M.isFlat_closure _⟩ := fun {e} Y hY he => by
    have h1 := hcov (Y.2.subset_ground he.1) he.2
    exact ((hY.eq_or_eq h1.le (closure_subset_of_subset_flat Y.2
      (insert_subset he.1 hY.le))).resolve_left h1.lt.ne').symm
  refine ⟨fun Y => ?_, fun {Y Z e} hY hZ => ?_, Subset.antisymm (iUnion_subset fun Y =>
    sdiff_subset_sdiff_left Y.1.2.subset_ground) fun e he => ?_⟩
  · obtain ⟨e, he, heX⟩ := exists_of_ssubset (show (X : Set α) ⊂ (Y : {F | M.IsFlat F}) from Y.2.lt)
    exact ⟨e, he, heX⟩
  · exact Subtype.ext ((huniq Y.1 Y.2 hY).trans (huniq Z.1 Z.2 hZ).symm)
  · exact mem_iUnion.2 ⟨⟨_, hcov he.1 he.2⟩, hmem he.1, he.2⟩

/-! ### Reduction to coheight two -/

/-- Let `ℱ` be intersection-generated, and let the separation property hold for the elements of
coheight two. Then the complements of the maximal proper elements have the elimination property
for modular pairs. -/
theorem IsIntersectionGenerated.hasElimination (h : IsIntersectionGenerated E ℱ)
    (hsep : ∀ X : ℱ, Order.coheight X = 2 → HasFlatSeparation E X) {A B : Set α}
    (hAB : IsModularPairIn {C | ∃ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ C = E \ H} A B)
    (hanti : IsAntichain (· ⊆ ·) {C | ∃ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ C = E \ H}) :
    HasElimination {C | ∃ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ C = E \ H} A B := by
  have hiff := (isModularPairIn_iff hanti hAB.1 hAB.2.1 hAB.ne).1 hAB
  have hne := hAB.ne
  obtain ⟨⟨H₁, hH₁, rfl⟩, ⟨H₂, hH₂, rfl⟩, -⟩ := hAB
  rw [← sdiff_inter] at hiff
  let X : ℱ := ⟨H₁ ∩ H₂, h.inter_mem _ hH₁.prop.1 _ hH₂.prop.1⟩
  let T : ℱ := ⟨E, h.ground_mem⟩
  let Y₁ : ℱ := ⟨H₁, hH₁.prop.1⟩
  have hXY : X < Y₁ := lt_of_le_of_ne inter_subset_left fun h' => hne (by
    have h1 : H₁ ⊆ H₂ := inter_eq_left.1 (congrArg Subtype.val h')
    rw [hH₁.eq_of_subset hH₂.prop h1])
  have hYT : Y₁ < T := lt_of_le_of_ne (h.subset_ground _ hH₁.prop.1) fun h' =>
    hH₁.prop.2 (congrArg Subtype.val h')
  have hXc : Order.coheight X = 2 := by
    refine le_antisymm ((Order.coheight_le_coe_iff (n := 2)).2 fun Y hY => ?_) ?_
    · refine ((Order.coheight_le_coe_iff (n := 1)).2 fun Z hZ => ?_).trans_lt
        (Nat.cast_lt.2 one_lt_two)
      suffices hZT : Z = T by
        rw [hZT, (Order.coheight_eq_zero (x := T)).2 fun W _ => h.subset_ground _ W.2]
        exact Nat.cast_pos.2 one_pos
      -- otherwise two maximal elements that contain `Y` have an intersection larger than `X`
      by_contra hZT
      obtain ⟨z, hz, hzZ⟩ := exists_of_ssubset (lt_of_le_of_ne (h.subset_ground _ Z.2)
        fun h' => hZT (Subtype.ext h'))
      obtain ⟨H, hH, hZH, -⟩ := h.exists_maximal Z.2 hz hzZ
      obtain ⟨y, hy, hyY⟩ := exists_of_ssubset (show (Y : Set α) ⊂ Z from hZ)
      obtain ⟨G, hG, hYG, hyG⟩ := h.exists_maximal Y.2 (h.subset_ground _ Z.2 hy) hyY
      have hXG : H₁ ∩ H₂ ⊆ H ∩ G := subset_inter
        ((show H₁ ∩ H₂ ⊆ (Z : Set α) from hY.le.trans hZ.le).trans hZH)
        ((show H₁ ∩ H₂ ⊆ (Y : Set α) from hY.le).trans hYG)
      have h1 := hiff _ ⟨H, hH, rfl⟩ _ ⟨G, hG, rfl⟩ (fun h' => ?_)
        (by rw [← sdiff_inter]; exact sdiff_subset_sdiff_right hXG)
      · rw [← sdiff_inter] at h1
        obtain ⟨x, hxY, hxX⟩ := exists_of_ssubset (show H₁ ∩ H₂ ⊂ (Y : Set α) from hY)
        have h2 : x ∈ E \ (H₁ ∩ H₂) := ⟨h.subset_ground _ Y.2 hxY, hxX⟩
        exact (h1 ▸ h2).2 ⟨hZH (hZ.le hxY), hYG hxY⟩
      · have h2 : y ∈ E \ G := ⟨h.subset_ground _ Z.2 hy, hyG⟩
        exact (h' ▸ h2).2 (hZH hy)
    · have h1 := Order.coheight_add_one_le hYT
      have h2 := Order.coheight_add_one_le hXY
      exact (one_add_one_eq_two (R := ℕ∞) ▸ add_le_add_left (le_add_self.trans h1) 1).trans h2
  intro e he
  rw [← sdiff_inter]
  have heX : e ∈ E \ (H₁ ∩ H₂) := ⟨he.1.1, fun h' => he.1.2 h'.1⟩
  obtain ⟨⟨Y, hY⟩, heY, -⟩ := (hsep X hXc).exists_mem heX
  have hXY' : H₁ ∩ H₂ ⊆ (Y : Set α) := hY.le
  have hYE : (Y : Set α) ≠ E := fun h' => hY.2 hXY (hYT.trans_eq (Subtype.ext h'.symm))
  obtain ⟨y, hy, hyY⟩ := exists_of_ssubset (lt_of_le_of_ne (h.subset_ground _ Y.2) hYE)
  obtain ⟨H, hH, hYH, -⟩ := h.exists_maximal Y.2 hy hyY
  exact ⟨_, ⟨H, hH, rfl⟩, subset_sdiff_singleton (sdiff_subset_sdiff_right (hXY'.trans hYH))
    fun h' => h'.2 (hYH heY)⟩

/-- **The axioms for flats in coheight two.** Let `ℱ` be an intersection-generated family of subsets
of a finite set `E`. It is the set of flats of a matroid on `E` if and only if for every `X ∈ ℱ`
such that the longest chains of `ℱ` above `X` have length two, the sets `Y \ X` for the covers `Y`
of `X` form a partition of `E \ X`. Theorem 2 of arXiv:1002.2357,
there in terms of the atoms of `ℱ`. -/
theorem exists_matroid_isFlat_iff_coheight_two (hEfin : E.Finite)
    (h : IsIntersectionGenerated E ℱ) :
    (∃ M : Matroid α, M.E = E ∧ ∀ F, M.IsFlat F ↔ F ∈ ℱ) ↔
      ∀ X : ℱ, Order.coheight X = 2 → HasFlatSeparation E X := by
  constructor
  · rintro ⟨M, rfl, hM⟩ X -
    exact hasFlatSeparation_of_isFlat hM X
  intro hsep
  let 𝒞 : Set (Set α) := {C | ∃ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ C = E \ H}
  have hsub : ∀ {H}, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H → H ⊆ E := fun hH =>
    h.subset_ground _ hH.prop.1
  have hanti : IsAntichain (· ⊆ ·) 𝒞 := by
    rintro _ ⟨H, hH, rfl⟩ _ ⟨G, hG, rfl⟩ hne hHG
    refine hne ?_
    rw [hG.eq_of_subset hH.prop fun x hx => by_contra fun hxH => (hHG ⟨hsub hG hx, hxH⟩).2 hx]
  have h0 : ∅ ∉ 𝒞 := by
    rintro ⟨H, hH, h0⟩
    exact hH.prop.2 ((hsub hH).antisymm (sdiff_eq_empty.1 h0.symm))
  obtain ⟨N, hNE, hN⟩ := (exists_matroid_isCircuit_iff hEfin (by
    rintro _ ⟨H, -, rfl⟩
    exact sdiff_subset) h0 hanti).2 fun A B hAB => h.hasElimination hsep hAB hanti
  have hK : ∀ C, N✶.IsCocircuit C ↔ C ∈ 𝒞 := fun C => N.dual_isCocircuit_iff.trans (hN C)
  refine ⟨N✶, hNE, fun F => ⟨fun hF => ?_, fun hF => ?_⟩⟩
  · -- a flat is the intersection of the maximal proper elements that contain it
    have hF' : F = E ∩ ⋂₀ {H | Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ F ⊆ H} := by
      refine (subset_inter (hF.subset_ground.trans hNE.subset)
        (subset_sInter fun _ => And.right)).antisymm fun e he => ?_
      by_contra heF
      obtain ⟨K, hK', heK, hd⟩ := exists_isCocircuit_of_notMem_isFlat hF (hNE.symm ▸ he.1) heF
      obtain ⟨H, hH, rfl⟩ := (hK K).1 hK'
      refine heK.2 (he.2 H ⟨hH, fun x hx => ?_⟩)
      by_contra hxH
      exact disjoint_left.1 hd hx ⟨hNE ▸ hF.subset_ground hx, hxH⟩
    have h1 : {H | Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ F ⊆ H} ⊆ ℱ := fun H hH => hH.1.prop.1
    rw [hF']
    exact inter_sInter_mem h.ground_mem h.inter_mem
      (hEfin.finite_subsets.subset (h1.trans h.subset_ground)) h1
  · obtain ⟨𝒯, h𝒯, rfl⟩ := h.exists_eq_inter F hF
    refine isFlat_iff_closure_eq.2 (Subset.antisymm (fun e he => ?_) (N✶.subset_closure _
      (inter_subset_left.trans hNE.symm.subset)))
    refine ⟨hNE ▸ N✶.closure_subset_ground _ he, fun H hH => ?_⟩
    have h1 := isFlat_ground_sdiff ((hK _).2 ⟨H, h𝒯 hH, rfl⟩)
    rw [show N✶.E = E from hNE, sdiff_sdiff_cancel_left (hsub (h𝒯 hH))] at h1
    exact closure_subset_of_subset_flat h1 (inter_subset_right.trans (sInter_subset_of_mem hH)) he

/-- If a family of subsets of a finite set `E` that contains `E` and is closed under intersections
has the separation property, then it is intersection-generated. -/
theorem isIntersectionGenerated_of_hasFlatSeparation (hEfin : E.Finite)
    (hsub : ∀ F ∈ ℱ, F ⊆ E) (hE : E ∈ ℱ) (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ)
    (hsep : ∀ X : ℱ, HasFlatSeparation E X) : IsIntersectionGenerated E ℱ := by
  refine ⟨hsub, hE, hinter, ?_⟩
  suffices H : ∀ F ∈ ℱ, ∀ x ∈ E, (∀ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H → F ⊆ H → x ∈ H) →
      x ∈ F from fun F hF => ⟨{H | Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H ∧ F ⊆ H},
    fun _ => And.left,
    (subset_inter (hsub F hF) (subset_sInter fun _ => And.right)).antisymm fun x hx =>
      H F hF x hx.1 fun H hH hFH => hx.2 H ⟨hH, hFH⟩⟩
  by_contra! hbad
  let 𝒢 : Set (Set α) := {F ∈ ℱ | ∃ x ∈ E, (∀ H, Maximal (fun H => H ∈ ℱ ∧ H ≠ E) H → F ⊆ H →
    x ∈ H) ∧ x ∉ F}
  have h𝒢 : 𝒢.Finite := hEfin.finite_subsets.subset ((sep_subset _ _).trans hsub)
  obtain ⟨F, ⟨hF, x, hxE, hx, hxF⟩, hmax⟩ := h𝒢.exists_maximal hbad
  have hpart := hsep ⟨F, hF⟩
  -- the element `x` is in every cover of `F`
  have hcov : ∀ Y : {Y : ℱ // ⟨F, hF⟩ ⋖ Y}, x ∈ ((Y : ℱ) : Set α) \ F := fun Y => by
    refine ⟨?_, hxF⟩
    by_contra hxY
    have hFY : F ⊂ (Y : ℱ) := Y.2.lt
    exact hFY.not_subset (hmax ⟨Y.1.2, x, hxE, fun H hH hYH =>
      hx H hH (hFY.subset.trans hYH), hxY⟩ hFY.subset)
  -- so there is one cover, and it is `E`
  obtain ⟨Y, hxY⟩ := hpart.exists_mem ⟨hxE, hxF⟩
  have hYE : ((Y : ℱ) : Set α) = E := (hsub _ Y.1.2).antisymm fun y hy => by
    by_cases hyF : y ∈ F
    · exact Y.2.le hyF
    · obtain ⟨Z, hyZ⟩ := hpart.exists_mem ⟨hy, hyF⟩
      exact hpart.eq_of_mem (hcov Z) hxY ▸ hyZ.1
  refine hxF (hx F ⟨⟨hF, fun h => hxF (h ▸ hxE)⟩, fun G hG hFG => ?_⟩ subset_rfl)
  by_contra hGF
  refine Y.2.2 (show (⟨F, hF⟩ : ℱ) < ⟨G, hG.1⟩ from ⟨hFG, hGF⟩)
    (lt_of_le_of_ne ((hsub G hG.1).trans hYE.symm.subset) fun h => hG.2 ?_)
  exact (congrArg Subtype.val h).trans hYE

/-- **Crapo's axioms for flats.** Let `ℱ` be a family of subsets of a finite set `E` that contains
`E` and is closed under intersections. It is the set of flats of a matroid on `E` if and only if for
every `X ∈ ℱ` the sets `Y \ X` for the covers `Y` of `X` form a partition of `E \ X`. Lemma 1 of
arXiv:1002.2357, there in terms of the atoms of `ℱ`. -/
theorem exists_matroid_isFlat_iff_hasFlatSeparation (hEfin : E.Finite) (hsub : ∀ F ∈ ℱ, F ⊆ E)
    (hE : E ∈ ℱ) (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ) :
    (∃ M : Matroid α, M.E = E ∧ ∀ F, M.IsFlat F ↔ F ∈ ℱ) ↔
      ∀ X : ℱ, HasFlatSeparation E X := by
  constructor
  · rintro ⟨M, rfl, hM⟩ X
    exact hasFlatSeparation_of_isFlat hM X
  · exact fun h => (exists_matroid_isFlat_iff_coheight_two hEfin
      (isIntersectionGenerated_of_hasFlatSeparation hEfin hsub hE hinter h)).2 fun X _ => h X

/-! ### The separation property in terms of atoms -/

/-- A family of subsets of a finite set that is closed under intersections has a least element. -/
theorem exists_isBot (hEfin : E.Finite) (hsub : ∀ F ∈ ℱ, F ⊆ E) (hE : E ∈ ℱ)
    (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ) : ∃ B : ℱ, IsBot B :=
  ⟨⟨E ∩ ⋂₀ ℱ, inter_sInter_mem hE hinter (hEfin.finite_subsets.subset hsub) subset_rfl⟩,
    fun F => inter_subset_right.trans (sInter_subset_of_mem F.2)⟩

/-- **Comparison of the separation properties.** Let every element of `E` that is not in all
elements of `ℱ` be in an atom of `ℱ`. Then the separation property for the atoms is equivalent to
the separation property for the elements of `E`. -/
theorem hasSeparation_iff_hasFlatSeparation (hsub : ∀ F ∈ ℱ, F ⊆ E)
    (hinter : ∀ F ∈ ℱ, ∀ G ∈ ℱ, F ∩ G ∈ ℱ)
    (hatoms : ∀ e ∈ E, (∀ F ∈ ℱ, e ∈ F) ∨ ∃ A ∈ posetAtoms ℱ, e ∈ (A : Set α)) (X : ℱ) :
    HasSeparation X ↔ HasFlatSeparation E X := by
  -- an atom that has an element in `F \ X` is contained in `F`
  have hle : ∀ {A F : ℱ} {e : α}, A ∈ posetAtoms ℱ → e ∈ (A : Set α) → e ∉ (X : Set α) →
      e ∈ (F : Set α) → A ≤ F := by
    rintro A F e ⟨B, hB, hBA⟩ heA heX heF
    let G : ℱ := ⟨A ∩ F, hinter _ A.2 _ F.2⟩
    rcases hBA.eq_or_eq (hB G) (inter_subset_left : (G : Set α) ⊆ A) with h | h
    · exact absurd (hB X (h ▸ (⟨heA, heF⟩ : e ∈ (G : Set α)))) heX
    · exact h.symm.le.trans (inter_subset_right : (G : Set α) ⊆ F)
  have hex : ∀ {e : α}, e ∈ E → e ∉ (X : Set α) → ∃ A ∈ posetAtoms ℱ, e ∈ (A : Set α) :=
    fun he heX => (hatoms _ he).resolve_left fun h => heX (h X X.2)
  have hex' : ∀ {A F : ℱ}, A ≤ F → ¬A ≤ X → ∃ e ∈ (A : Set α), e ∉ (X : Set α) ∧
      e ∈ (F : Set α) := fun hAF hAX => by
    obtain ⟨e, he, heX⟩ := not_subset.1 hAX
    exact ⟨e, he, heX, hAF he⟩
  constructor
  · refine fun h => ⟨fun Y => ?_, fun {Y Z e} hY hZ => ?_, Subset.antisymm (iUnion_subset fun Y =>
      sdiff_subset_sdiff_left (hsub _ Y.1.2)) fun e he => ?_⟩
    · obtain ⟨A, hA, hAX⟩ := h.nonempty Y
      obtain ⟨e, -, heX, heY⟩ := hex' hA.2 hAX
      exact ⟨e, heY, heX⟩
    · obtain ⟨A, hA, heA⟩ := hex (hsub _ Y.1.2 hY.1) hY.2
      have hAX : ¬A ≤ X := fun h => hY.2 (h heA)
      exact h.eq_of_mem (x := A) ⟨⟨hA, hle hA heA hY.2 hY.1⟩, hAX⟩
        ⟨⟨hA, hle hA heA hZ.2 hZ.1⟩, hAX⟩
    · obtain ⟨A, hA, heA⟩ := hex he.1 he.2
      obtain ⟨Y, hY⟩ := h.exists_mem (x := A) ⟨hA, fun h => he.2 (h heA)⟩
      exact mem_iUnion.2 ⟨Y, hY.1.2 heA, he.2⟩
  · refine fun h => ⟨fun Y => ?_, fun {Y Z A} hY hZ => ?_, Subset.antisymm (iUnion_subset fun Y =>
      sdiff_subset_sdiff_left (sep_subset _ _)) fun A hA => ?_⟩
    · obtain ⟨e, heY, heX⟩ := h.nonempty Y
      obtain ⟨A, hA, heA⟩ := hex (hsub _ Y.1.2 heY) heX
      exact ⟨A, ⟨hA, hle hA heA heX heY⟩, fun h => heX (h heA)⟩
    · obtain ⟨e, heA, heX, heY⟩ := hex' hY.1.2 hY.2
      exact h.eq_of_mem (x := e) ⟨heY, heX⟩ ⟨hZ.1.2 heA, heX⟩
    · obtain ⟨e, heA, heX, -⟩ := hex' le_rfl hA.2
      obtain ⟨Y, hY⟩ := h.exists_mem ⟨hsub _ A.2 heA, heX⟩
      exact mem_iUnion.2 ⟨Y, ⟨hA.1, hle hA.1 heA heX hY.1⟩, hA.2⟩

/-- **The axioms for flats in terms of the atoms.** Let `ℱ` be an intersection-generated family of
subsets of a finite set `E`. It is the set of flats of a matroid on `E` if and only if every element
of `E` that is not in all elements of `ℱ` is in an atom of `ℱ`, and Crapo's separation property
holds for all `X ∈ ℱ` such that the longest chains of `ℱ` above `X` have length two. Theorem 2 of
arXiv:1002.2357, there without the condition on the atoms. -/
theorem exists_matroid_isFlat_iff_atoms (hEfin : E.Finite) (h : IsIntersectionGenerated E ℱ) :
    (∃ M : Matroid α, M.E = E ∧ ∀ F, M.IsFlat F ↔ F ∈ ℱ) ↔
      (∀ e ∈ E, (∀ F ∈ ℱ, e ∈ F) ∨ ∃ A ∈ posetAtoms ℱ, e ∈ (A : Set α)) ∧
        ∀ X : ℱ, Order.coheight X = 2 → HasSeparation X := by
  constructor
  · rintro ⟨M, rfl, hM⟩
    have hatoms : ∀ e ∈ M.E, (∀ F ∈ ℱ, e ∈ F) ∨ ∃ A ∈ posetAtoms ℱ, e ∈ (A : Set α) := by
      intro e he
      obtain ⟨B, hB⟩ := exists_isBot hEfin h.subset_ground h.ground_mem h.inter_mem
      by_cases heB : e ∈ (B : Set α)
      · exact Or.inl fun F hF => hB ⟨F, hF⟩ heB
      · obtain ⟨Y, hY⟩ := (hasFlatSeparation_of_isFlat hM B).exists_mem ⟨he, heB⟩
        exact Or.inr ⟨Y.1, ⟨B, hB, Y.2⟩, hY.1⟩
    exact ⟨hatoms, fun X _ => (hasSeparation_iff_hasFlatSeparation h.subset_ground h.inter_mem
      hatoms X).2 (hasFlatSeparation_of_isFlat hM X)⟩
  · rintro ⟨hatoms, hsep⟩
    exact (exists_matroid_isFlat_iff_coheight_two hEfin h).2 fun X hX =>
      (hasSeparation_iff_hasFlatSeparation h.subset_ground h.inter_mem hatoms X).1 (hsep X hX)

end TopComb.MatroidGeometry
