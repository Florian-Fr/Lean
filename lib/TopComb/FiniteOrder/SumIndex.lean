module

public import TopComb.FiniteOrder.PairAdditivity
public import TopComb.FiniteOrder.SumCollapse
public import TopComb.Homotopy.MooreSpaces.ConeHomology
public import TopComb.ClassifyingSpaces.Circle.UniversalCircle
public import TauCeti.Topology.Homotopy.PuncturedStarConvex

@[expose] public section

/-!
# The index of a connected sum

Let `M # N` be formed with balls `e₁ : E → M` and `e₂ : E → N`, `E = ℝᵈ⁺¹`, and let `A` be an open
subset of `M` which does not meet `e₁(E)`; its preimage `A'` under the collapse `q₁ : M # N → M` is
a copy of `A`. If `Hᵏ⁻¹(A; ℝ) = Hᵏ(A; ℝ) = 0`, `2k = d + 1`, then the index of `(M # N, A')` with
respect to `ν` is the sum of the index of `(M, A)` with respect to `ν ∘ q₁^*` and the index of
`(N, e₂(E))` with respect to `ν ∘ q₂^*` (`TopComb.FiniteOrder.pairIndex_connectedSum`).
-/

noncomputable section

open Set Function Topology TauCeti Module TopologicalSpace
open TopComb.FramedManifolds TauCeti.ConnectedSum

namespace TopComb.FiniteOrder

section General

variable {k : Type} [CommRing k] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z}

/-- If `f` and `g ∘ f` induce isomorphisms of the cohomology of pairs, then so does `g`. -/
theorem bijective_pairPull_of_comp_left {f : C(X, Y)} {g : C(Y, Z)} (hf : MapsTo f A B)
    (hg : MapsTo g B C) (n : ℕ) (h₁ : Bijective (pairPull (k := k) f hf n))
    (h₂ : Bijective (pairPull (k := k) (g.comp f) (hg.comp hf) n)) :
    Bijective (pairPull (k := k) g hg n) := by
  have h3 : ⇑(pairPull (k := k) (g.comp f) (hg.comp hf) n) =
      pairPull (k := k) f hf n ∘ pairPull (k := k) g hg n :=
    funext fun a ↦ (pairPull_pairPull f hf g hg n a).symm
  rw [h3] at h₂
  exact (Bijective.of_comp_iff' h₁ _).1 h₂

theorem restrictPair_pairPull {f : C(X, Y)} {A' : Set X} (h : A' ⊆ A) (hf : MapsTo f A B) (n : ℕ)
    (a : PairH k Y B n) : restrictPair h n (pairPull f hf n a) = pairPull f (hf.mono_left h) n a :=
  pairPull_pairPull _ _ _ _ _ a

theorem pairPull_restrictPair {f : C(X, Y)} {B' : Set Y} (h : B' ⊆ B) (hf : MapsTo f A B') (n : ℕ)
    (a : PairH k Y B n) : pairPull f hf n (restrictPair h n a) = pairPull f (hf.mono_right h) n a :=
  pairPull_pairPull f hf (ContinuousMap.id Y) (mapsTo_id_of_subset h) n a

/-- The index of a pair and the pull-back along a map that induces isomorphisms for larger
subspaces. -/
theorem pairIndex_restrict {f : C(X, Y)} {A₀ B₀ : Set Y} (h : A₀ ⊆ B₀) {m d : ℕ} (hm : m + m = d)
    (b₁ : Bijective (restrictPair (k := ℝ) h m))
    (b₂ : Bijective (pairPull (k := ℝ) f (mapsTo_preimage f B₀) m)) (h' : f ⁻¹' A₀ ⊆ f ⁻¹' B₀)
    (ν : PairH ℝ X (f ⁻¹' A₀) d →ₗ[ℝ] ℝ) :
    pairIndex (f ⁻¹' B₀) hm (ν ∘ₗ restrictPair h' d) =
      pairIndex A₀ hm (ν ∘ₗ pairPull f (mapsTo_preimage f A₀) d) := by
  have h1 : (ν ∘ₗ restrictPair h' d) ∘ₗ pairPull f (mapsTo_preimage f B₀) d =
      (ν ∘ₗ pairPull f (mapsTo_preimage f A₀) d) ∘ₗ restrictPair h d :=
    LinearMap.ext fun a ↦ congrArg ν ((restrictPair_pairPull h' _ d a).trans
      (pairPull_restrictPair h _ d a).symm)
  have h2 := pairIndex_comp_pairPull hm f _ b₂ (ν ∘ₗ restrictPair h' d)
  have h3 := pairIndex_comp_pairPull hm _ _ b₁ (ν ∘ₗ pairPull f (mapsTo_preimage f A₀) d)
  rw [← h2, h1]
  exact h3

/-- Vanishing of the cohomology is invariant under homeomorphisms onto subsets. -/
theorem subsingleton_absH_of_range {e : X → Y} (he : IsEmbedding e) (hB : range e = B) {n : ℕ}
    (h : Subsingleton (AbsH k X n)) : Subsingleton (AbsH k B n) :=
  (bijective_absPull_homeomorph (k := k) (he.toHomeomorph.trans (.setCongr hB)) n).1.subsingleton

/-- The cohomology of `ℝᵈ⁺¹ ∖ 0` vanishes in positive degrees different from `d`. -/
theorem subsingleton_absH_compl_zero {d i : ℕ} (hi : 0 < i) (hid : i ≠ d) :
    Subsingleton (AbsH k ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have h1 := MooreSpace.subsingleton_cohomology_sphere k (m := d) (i := j) hid
  exact (MooreSpace.bijective_cohomologyMap (complSingletonHomotopyEquivSphere
    (0 : EuclideanSpace ℝ (Fin (d + 1)))) k (j + 1)).2.subsingleton

/-- The cohomology of a ball vanishes in positive degrees. -/
theorem subsingleton_absH_ball {d i : ℕ} (hi : 0 < i) :
    Subsingleton (AbsH k (EuclideanSpace ℝ (Fin (d + 1))) i) :=
  subsingleton_cohomologyGroup_of_contractible k (TopCat.of _) hi.ne'

end General

variable {d : ℕ} {M N : Type} [TopologicalSpace M] [T2Space M] [TopologicalSpace N] [T2Space N]
  {e₁ : EuclideanSpace ℝ (Fin (d + 1)) → M} {e₂ : EuclideanSpace ℝ (Fin (d + 1)) → N}
  (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂) {A : Set M}

section Pairs

variable {k : Type} [CommRing k]

/-- **Excision for the collapse to** `M`. If `B` is an open subset of `M` that contains the ball
`e₁(E)`, then the collapse induces an isomorphism from `Hⁿ(M, B)` to the cohomology of `M # N`
relative to the preimage of `B`. -/
theorem bijective_pairPull_collapseLeft {B : Set M} (hB : IsOpen B) (hB' : range e₁ ⊆ B) (n : ℕ) :
    Bijective (pairPull (k := k) (collapseLeft h₁ h₂) (A := collapseLeft h₁ h₂ ⁻¹' B) (B := B)
      (mapsTo_preimage _ _) n) := by
  let f : C(puncture e₁, ConnectedSum e₁ e₂) := ⟨inl e₁ e₂, continuous_inl e₁ e₂⟩
  let A₀ : Set (puncture e₁) := Subtype.val ⁻¹' B
  have hf : MapsTo f A₀ (collapseLeft h₁ h₂ ⁻¹' B) := fun x hx ↦ by
    change collapseLeft h₁ h₂ (inl e₁ e₂ x) ∈ B
    rwa [collapseLeft_inl]
  refine bijective_pairPull_of_comp_left (f := f) (A := A₀) hf _ n ?_ ?_
  · refine bijective_pairPull_of_union (isOpenEmbedding_inl h₁ h₂)
      (hB.preimage (collapseLeft h₁ h₂).continuous) (fun z ↦ ?_) (fun x ↦ ?_) n
    · refine (mem_range_inl_or_inr z).imp id fun hz ↦ ?_
      exact hB' ((collapseLeft_mem_range_iff h₁ h₂).2 hz)
    · change collapseLeft h₁ h₂ (inl e₁ e₂ x) ∈ B ↔ _
      rw [collapseLeft_inl]
      rfl
  · have h3 : (collapseLeft h₁ h₂).comp f = ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext fun x ↦ collapseLeft_inl h₁ h₂ x
    have h4 : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(puncture e₁, M)) A₀ B :=
      fun x hx ↦ hx
    rw [pairPull_congr h3 _ h4]
    refine bijective_pairPull_of_union (puncture e₁).isOpen.isOpenEmbedding_subtypeVal hB
      (fun z ↦ ?_) (fun _ ↦ Iff.rfl) n
    by_cases hz : z = e₁ 0
    · exact .inr (hB' ⟨0, hz.symm⟩)
    · exact .inl ⟨⟨z, mem_puncture.2 hz⟩, rfl⟩

/-- **Excision for the collapse to** `N`. -/
theorem bijective_pairPull_collapseRight {B : Set N} (hB : IsOpen B) (hB' : range e₂ ⊆ B) (n : ℕ) :
    Bijective (pairPull (k := k) (collapseRight h₁ h₂) (A := collapseRight h₁ h₂ ⁻¹' B) (B := B)
      (mapsTo_preimage _ _) n) := by
  let f : C(puncture e₂, ConnectedSum e₁ e₂) := ⟨inr e₁ e₂, continuous_inr e₁ e₂⟩
  let A₀ : Set (puncture e₂) := Subtype.val ⁻¹' B
  have hf : MapsTo f A₀ (collapseRight h₁ h₂ ⁻¹' B) := fun x hx ↦ by
    change collapseRight h₁ h₂ (inr e₁ e₂ x) ∈ B
    rwa [collapseRight_inr]
  refine bijective_pairPull_of_comp_left (f := f) (A := A₀) hf _ n ?_ ?_
  · refine bijective_pairPull_of_union (isOpenEmbedding_inr h₁ h₂)
      (hB.preimage (collapseRight h₁ h₂).continuous) (fun z ↦ ?_) (fun x ↦ ?_) n
    · refine (mem_range_inl_or_inr z).symm.imp id fun hz ↦ ?_
      exact hB' ((collapseRight_mem_range_iff h₁ h₂).2 hz)
    · change collapseRight h₁ h₂ (inr e₁ e₂ x) ∈ B ↔ _
      rw [collapseRight_inr]
      rfl
  · have h3 : (collapseRight h₁ h₂).comp f = ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext fun x ↦ collapseRight_inr h₁ h₂ x
    have h4 : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(puncture e₂, N)) A₀ B :=
      fun x hx ↦ hx
    rw [pairPull_congr h3 _ h4]
    refine bijective_pairPull_of_union (puncture e₂).isOpen.isOpenEmbedding_subtypeVal hB
      (fun z ↦ ?_) (fun _ ↦ Iff.rfl) n
    by_cases hz : z = e₂ 0
    · exact .inr (hB' ⟨0, hz.symm⟩)
    · exact .inl ⟨⟨z, mem_puncture.2 hz⟩, rfl⟩

end Pairs

section Vanishing

variable {k : Type} [CommRing k]

include h₁ in
omit [T2Space M] in
/-- The cohomology of the disjoint union of `A` and the ball `e₁(E)`. -/
theorem subsingleton_absH_union_ball (hA : IsOpen A) (hd : Disjoint A (range e₁)) {i : ℕ}
    (hi : 0 < i) (S : Subsingleton (AbsH k A i)) :
    Subsingleton (AbsH k (A ∪ range e₁ : Set M) i) := by
  have hb : Subsingleton (AbsH k (EuclideanSpace ℝ (Fin (d + 1))) i) := subsingleton_absH_ball hi
  refine subsingleton_absH_of_disjoint (U := Subtype.val ⁻¹' A) (V := Subtype.val ⁻¹' range e₁)
    (hA.preimage continuous_subtype_val) (h₁.isOpen_range.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x ↦ x.2) (hd.preimage _) ?_ ?_
  · refine subsingleton_absH_of_range (e := inclusion subset_union_left)
      (IsEmbedding.inclusion _) ?_ S
    rw [range_inclusion]
    rfl
  · have h3 : Subsingleton (AbsH k (range e₁) i) := subsingleton_absH_of_range h₁.isEmbedding rfl hb
    refine subsingleton_absH_of_range (e := inclusion subset_union_right)
      (IsEmbedding.inclusion _) ?_ h3
    rw [range_inclusion]
    rfl

include h₁ h₂ in
/-- The intersection of the two pieces of `M # N` is a copy of `E ∖ 0`. -/
theorem subsingleton_absH_neck {i : ℕ} (hi : 0 < i) (hid : i ≠ d) :
    Subsingleton (AbsH k (range (inl e₁ e₂) ∩ range (inr e₁ e₂) : Set (ConnectedSum e₁ e₂)) i) := by
  have hm : ∀ v : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))), e₁ v ∈ puncture e₁ := fun v ↦
    mem_puncture.2 (h₁.injective.ne v.2)
  let j : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) → ConnectedSum e₁ e₂ :=
    fun v ↦ inl e₁ e₂ ⟨e₁ v, hm v⟩
  have hj : IsEmbedding j := (isOpenEmbedding_inl h₁ h₂).isEmbedding.comp
    (IsEmbedding.of_comp (h₁.continuous.comp continuous_subtype_val |>.subtype_mk hm)
      continuous_subtype_val (h₁.isEmbedding.comp IsEmbedding.subtypeVal))
  refine subsingleton_absH_of_range hj ?_ (subsingleton_absH_compl_zero hi hid)
  ext z
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mem_range_self _, (inl_mem_range_inr_iff h₁ h₂).2 ⟨v, rfl⟩⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨v, hv⟩ := (inl_mem_range_inr_iff h₁ h₂).1 hx
    refine ⟨⟨v, fun h ↦ mem_puncture.1 x.2 (by rw [← hv, show v = 0 from h])⟩, ?_⟩
    exact congrArg (inl e₁ e₂) (Subtype.ext hv)

/-- The copy of `A` in `M # N`. -/
theorem subsingleton_absH_preimage (hd : Disjoint A (range e₁)) {i : ℕ}
    (S : Subsingleton (AbsH k A i)) : Subsingleton (AbsH k (collapseLeft h₁ h₂ ⁻¹' A) i) := by
  have hm : ∀ x : A, (x : M) ∈ puncture e₁ := fun x ↦
    mem_puncture.2 fun h ↦ disjoint_left.1 hd x.2 ⟨0, h.symm⟩
  refine subsingleton_absH_of_range (e := fun x : A ↦ inl e₁ e₂ ⟨x, hm x⟩)
    ((isOpenEmbedding_inl h₁ h₂).isEmbedding.comp (IsEmbedding.of_comp
      (continuous_subtype_val.subtype_mk hm) continuous_subtype_val IsEmbedding.subtypeVal)) ?_ S
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    change collapseLeft h₁ h₂ _ ∈ A
    rw [collapseLeft_inl]
    exact x.2
  · intro hz
    rcases mem_range_inl_or_inr z with ⟨x, rfl⟩ | h
    · refine ⟨⟨x, ?_⟩, rfl⟩
      rwa [mem_preimage, collapseLeft_inl] at hz
    · exact (disjoint_left.1 hd hz ((collapseLeft_mem_range_iff h₁ h₂).2 h)).elim

end Vanishing

/-- The preimage of `A` under the collapse to `M` is mapped into the ball by the collapse to `N`. -/
theorem mapsTo_collapseRight (hd : Disjoint A (range e₁)) :
    MapsTo (collapseRight h₁ h₂) (collapseLeft h₁ h₂ ⁻¹' A) (range e₂) := fun z hz ↦ by
  refine (collapseRight_mem_range_iff h₁ h₂).2 ((mem_range_inl_or_inr z).resolve_right fun h ↦ ?_)
  exact disjoint_left.1 hd hz ((collapseLeft_mem_range_iff h₁ h₂).2 h)

/-- **The index of a connected sum.** Let `A` be an open subset of `M` with
`Hᵏ⁻¹(A; ℝ) = Hᵏ(A; ℝ) = 0`, `2k = d + 1`, that does not meet the ball `e₁(E)`, and let `A'` be its
copy in `M # N`. For each functional `ν` on `Hᵈ⁺¹(M # N, A'; ℝ)` the index is the sum of the index
of `(M, A)` with respect to `ν ∘ q₁^*` and of the index of `(N, e₂(E))` with respect to
`ν ∘ q₂^*`. -/
theorem pairIndex_connectedSum (hA : IsOpen A) (hd : Disjoint A (range e₁)) {i k : ℕ}
    (hi : i + 1 = k) (hi₀ : 0 < i) (hk : k + k = d + 1) (S₁ : Subsingleton (AbsH ℝ A i))
    (S₂ : Subsingleton (AbsH ℝ A k)) [FiniteDimensional ℝ (AbsH ℝ M k)]
    [FiniteDimensional ℝ (AbsH ℝ N k)]
    (ν : PairH ℝ (ConnectedSum e₁ e₂) (collapseLeft h₁ h₂ ⁻¹' A) (d + 1) →ₗ[ℝ] ℝ) :
    pairIndex (collapseLeft h₁ h₂ ⁻¹' A) hk ν =
      pairIndex A hk (ν ∘ₗ pairPull (collapseLeft h₁ h₂) (mapsTo_preimage _ _) (d + 1)) +
      pairIndex (range e₂) hk
        (ν ∘ₗ pairPull (collapseRight h₁ h₂) (mapsTo_collapseRight h₁ h₂ hd) (d + 1)) := by
  let q₁ := collapseLeft h₁ h₂
  let q₂ := collapseRight h₁ h₂
  let B : Set M := A ∪ range e₁
  let A' : Set (ConnectedSum e₁ e₂) := q₁ ⁻¹' A
  let U : Set (ConnectedSum e₁ e₂) := q₁ ⁻¹' B
  let V : Set (ConnectedSum e₁ e₂) := q₂ ⁻¹' range e₂
  have hB : IsOpen B := hA.union h₁.isOpen_range
  have hU : IsOpen U := hB.preimage q₁.continuous
  have hV : IsOpen V := h₂.isOpen_range.preimage q₂.continuous
  have hVr : V = range (inl e₁ e₂) := Set.ext fun z ↦ collapseRight_mem_range_iff h₁ h₂
  have hUr : ∀ z, z ∈ U ↔ z ∈ A' ∨ z ∈ range (inr e₁ e₂) := fun z ↦
    or_congr Iff.rfl (collapseLeft_mem_range_iff h₁ h₂)
  have hUV : U ∪ V = univ := eq_univ_of_forall fun z ↦ by
    rcases mem_range_inl_or_inr z with h | h
    · exact .inr (hVr ▸ h)
    · exact .inl ((hUr z).2 (.inr h))
  have hAU : A' ⊆ U := fun z hz ↦ .inl hz
  have hAV : A' ⊆ V := mapsTo_collapseRight h₁ h₂ hd
  have hAr : Disjoint A' (range (inr e₁ e₂)) := disjoint_left.2 fun z hz h ↦
    disjoint_left.1 hd hz ((collapseLeft_mem_range_iff h₁ h₂).2 h)
  -- the cohomology of the subspaces in the degrees `k - 1` and `k`
  have vA' : ∀ {j : ℕ}, Subsingleton (AbsH ℝ A j) → Subsingleton (AbsH ℝ A' j) := fun S ↦
    subsingleton_absH_preimage h₁ h₂ hd S
  have vUV : ∀ {j : ℕ}, 0 < j → j ≠ d → Subsingleton (AbsH ℝ A j) →
      Subsingleton (AbsH ℝ (U ∩ V : Set (ConnectedSum e₁ e₂)) j) := fun {j} hj hjd S ↦ by
    have e : ∀ {C D : Set (ConnectedSum e₁ e₂)} (h : C ⊆ D),
        range (inclusion h) = (Subtype.val ⁻¹' C : Set D) := fun h ↦ range_inclusion h
    have i₁ : A' ⊆ U ∩ V := fun z hz ↦ ⟨hAU hz, hAV hz⟩
    have i₂ : range (inl e₁ e₂) ∩ range (inr e₁ e₂) ⊆ U ∩ V := fun z hz ↦
      ⟨(hUr z).2 (.inr hz.2), hVr ▸ hz.1⟩
    refine subsingleton_absH_of_disjoint (U := Subtype.val ⁻¹' A')
      (V := Subtype.val ⁻¹' (range (inl e₁ e₂) ∩ range (inr e₁ e₂)))
      ((hA.preimage q₁.continuous).preimage continuous_subtype_val)
      (((isOpenEmbedding_inl h₁ h₂).isOpen_range.inter
        (isOpenEmbedding_inr h₁ h₂).isOpen_range).preimage continuous_subtype_val)
      (eq_univ_of_forall fun z ↦ ((hUr z).1 z.2.1).imp id fun h ↦ ⟨hVr ▸ z.2.2, h⟩)
      ((hAr.mono_right inter_subset_right).preimage _) ?_ ?_
    · exact subsingleton_absH_of_range (IsEmbedding.inclusion i₁) (e i₁) (vA' S)
    · exact subsingleton_absH_of_range (IsEmbedding.inclusion i₂) (e i₂)
        (subsingleton_absH_neck h₁ h₂ hj hjd)
  have tA' : Bijective (toAbs (k := ℝ) A' k) := bijective_toAbs hi (vA' S₁) (vA' S₂)
  have tA : Bijective (toAbs (k := ℝ) A k) := bijective_toAbs hi S₁ S₂
  have tB : Bijective (toAbs (k := ℝ) B k) := bijective_toAbs hi
    (subsingleton_absH_union_ball h₁ hA hd hi₀ S₁)
    (subsingleton_absH_union_ball h₁ hA hd (by omega) S₂)
  have tC : Bijective (toAbs (k := ℝ) (range e₂) k) := bijective_toAbs hi
    (subsingleton_absH_of_range h₂.isEmbedding rfl (subsingleton_absH_ball hi₀))
    (subsingleton_absH_of_range h₂.isEmbedding rfl (subsingleton_absH_ball (by omega)))
  have bU : Bijective (pairPull (k := ℝ) q₁ (mapsTo_preimage q₁ B) k) :=
    bijective_pairPull_collapseLeft h₁ h₂ hB subset_union_right k
  have bV : Bijective (pairPull (k := ℝ) q₂ (mapsTo_preimage q₂ (range e₂)) k) :=
    bijective_pairPull_collapseRight h₁ h₂ h₂.isOpen_range Subset.rfl k
  have hb : Bijective ((restrictPair (k := ℝ) hAU k).coprod (restrictPair hAV k)) := by
    have h3 := bijective_toAbs_coprod (k := ℝ) hU hV hUV hi (vUV hi₀ (by omega) S₁)
      (vUV (by omega) (by omega) S₂)
    have h4 : ⇑((toAbs (k := ℝ) U k).coprod (toAbs V k)) =
        toAbs (k := ℝ) A' k ∘ ((restrictPair hAU k).coprod (restrictPair hAV k)) :=
      funext fun ⟨a, b⟩ ↦ by
        rw [comp_apply, LinearMap.coprod_apply, LinearMap.coprod_apply, map_add,
          toAbs_restrictPair, toAbs_restrictPair]
    rw [h4] at h3
    exact (Bijective.of_comp_iff' tA' _).1 h3
  have : FiniteDimensional ℝ (PairH ℝ M B k) := .of_injective _ tB.1
  have : FiniteDimensional ℝ (PairH ℝ N (range e₂) k) := .of_injective _ tC.1
  have : FiniteDimensional ℝ (PairH ℝ (ConnectedSum e₁ e₂) U k) := .of_surjective _ bU.2
  have : FiniteDimensional ℝ (PairH ℝ (ConnectedSum e₁ e₂) V k) := .of_surjective _ bV.2
  rw [pairIndex_eq_add hU hV hUV hAU hAV hk hb ν]
  refine congrArg₂ (· + ·) ?_ ?_
  · -- the forms of `(M # N, U)`, `(M, B)` and `(M, A)`
    have hAB : A ⊆ B := subset_union_left
    have bAB : Bijective (restrictPair (k := ℝ) hAB k) := by
      have h4 : ⇑(toAbs (k := ℝ) B k) = toAbs (k := ℝ) A k ∘ restrictPair hAB k :=
        funext fun a ↦ (toAbs_restrictPair hAB k a).symm
      rw [h4] at tB
      exact (Bijective.of_comp_iff' tA _).1 tB
    exact pairIndex_restrict hAB hk bAB bU hAU ν
  · refine (pairIndex_comp_pairPull hk q₂ _ bV _).symm.trans ?_
    exact congrArg _ (LinearMap.ext fun a ↦ congrArg ν (restrictPair_pairPull hAV _ _ a))

end TopComb.FiniteOrder
