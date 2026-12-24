module

public import TopComb.Nerve.FiberLemma
public import TopComb.Nerve.TwoOutOfThree

/-!
# Sets with a common comparable element

For a poset `P`, let `comparableComplex P` be the simplicial complex of the nonempty finite subsets
of `P` that have a common comparable element, that is, for which some `w` is comparable to all
elements. It contains the order complex `Δ(P)`. It is the nerve of the cover of `Δ(P)` by the closed
stars of its vertices.

* `HasComparableApex P`: for every face `A` of `comparableComplex P` there is an element `c` that is
  comparable to all elements of `A` and to all elements `w` with the same property. Geometrically,
  the intersections of closed stars in `Δ(P)` are empty or cones.
* `exists_homotopyEquiv_orderComplexMap_inclusion`: under this condition the inclusion
  `Δ(P) ⊆ comparableComplex P` induces a homotopy equivalence of the barycentric subdivisions. The
  homotopy inverse is given by the simplicial map `A ↦ c` from the barycentric subdivision of
  `comparableComplex P` to `Δ(P)`; `P` can be infinite.
* `hasComparableApex_face`: the face poset of a simplicial complex satisfies the condition. If the
  faces in `A` have a common vertex, `c` is their intersection. Otherwise the faces that are
  comparable to all elements of `A` are closed under intersections, and `c` is the smallest one.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: proof of Theorem 18.2,
  pp. 311–312, which uses the nerve lemma for the cover by closed stars.
-/

@[expose] public section

open Finset AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex TauCeti.SetLike
open PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex.SimplicialMap
open scoped ContinuousMap

namespace TopComb.Nerve

section Poset

variable (P : Type*) [PartialOrder P]

/-- The nonempty finite subsets of a poset that have a common comparable element. -/
def comparableComplex : AbstractSimplicialComplex P where
  faces := {A | A.Nonempty ∧ ∃ w, ∀ a ∈ A, a ≤ w ∨ w ≤ a}
  isRelLowerSet_faces := fun _ hA =>
    ⟨hA.1, fun _ hB hne => ⟨hne, hA.2.imp fun _ hw a ha => hw a (hB ha)⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, v, fun _ ha => Or.inl (mem_singleton.1 ha).le⟩

variable {P}

theorem mem_comparableComplex {A : Finset P} :
    A ∈ comparableComplex P ↔ A.Nonempty ∧ ∃ w, ∀ a ∈ A, a ≤ w ∨ w ≤ a := Iff.rfl

/-- Every finite chain has a common comparable element. -/
theorem orderComplex_le_comparableComplex : orderComplex P ≤ comparableComplex P := fun A hA => by
  obtain ⟨w, hw⟩ := (mem_orderComplex_iff.1 hA).1
  exact ⟨⟨w, hw⟩, w, fun a ha => le_or_le_of_mem_orderComplex hA ha hw⟩

variable (P) in
/-- For every finite set `A` with a common comparable element there is an element that is comparable
to all elements of `A` and to all common comparable elements of `A`. -/
def HasComparableApex : Prop :=
  ∀ A ∈ comparableComplex P, ∃ c, (∀ a ∈ A, a ≤ c ∨ c ≤ a) ∧
    ∀ w, (∀ a ∈ A, a ≤ w ∨ w ≤ a) → c ≤ w ∨ w ≤ c

variable (P) in
/-- The inclusion of the order complex into `comparableComplex`, as a simplicial map. -/
def orderComplexInclusion [DecidableEq P] :
    SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (comparableComplex P).toPreAbstractSimplicialComplex where
  toFun := id
  map_face' _ hA := by
    rw [image_id]
    exact orderComplex_le_comparableComplex hA

@[simp] theorem orderComplexInclusion_apply [DecidableEq P] (p : P) :
    orderComplexInclusion P p = p := rfl

/-- The image of a point of a closed simplex `ρ` under a simplicial map is supported on the image of
`ρ`. -/
private theorem support_realizationMap_faceInclusion {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    (φ : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (ρ : Face K) (x : StandardSimplex ρ.1) :
    (φ.realizationMap (faceInclusion K ρ x)).1.support ⊆ ρ.1.image φ := by
  rw [SimplicialMap.realizationMap_val, faceInclusion_val]
  exact Finsupp.mapDomain_support.trans (image_subset_image (StandardSimplex.support_subset x))

/-- The subdivision homeomorphism sends the simplex of a chain into its largest face. -/
private theorem support_subdivision_faceInclusion {α : Type*} [DecidableEq α]
    (K : AbstractSimplicialComplex α)
    (ρ : Face (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      K.toPreAbstractSimplicialComplex)) {A : Finset α} (hA : ∀ B ∈ ρ.1, B.1 ⊆ A)
    (x : StandardSimplex ρ.1) :
    (barycentricSubdivisionRealizationHomeomorph K (faceInclusion _ ρ x)).1.support ⊆ A := by
  rw [barycentricSubdivisionRealizationHomeomorph_apply, barycentricSubdivisionRealizationMap_val,
    faceInclusion_val]
  exact support_barycentricSubdivisionLinearMap_subset K _ fun B hB =>
    hA B (StandardSimplex.support_subset x hB)

/-- Equal maps are homotopic. -/
private theorem homotopic_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f = g) : f.Homotopic g := h ▸ .refl f

/-- **The inclusion of the order complex is a homotopy equivalence.** If the intersections of closed
stars have apices, the inclusion of `Δ(P)` into `comparableComplex P` induces a homotopy equivalence
of the barycentric subdivisions. -/
theorem exists_homotopyEquiv_orderComplexMap_inclusion [DecidableEq P]
    [DecidableEq (Face (comparableComplex P).toPreAbstractSimplicialComplex)]
    (h : HasComparableApex P) :
    ∃ e : (orderComplex (Face (orderComplex P).toPreAbstractSimplicialComplex)).Realization ≃ₕ
        (orderComplex (Face (comparableComplex P).toPreAbstractSimplicialComplex)).Realization,
      e.toFun = (orderComplexMap (faceOrderHom (orderComplexInclusion P))).realizationMap := by
  classical
  have h' (A : Face (comparableComplex P).toPreAbstractSimplicialComplex) := h A.1 A.2
  choose c hc hc' using h'
  -- the simplicial map from the subdivision of `comparableComplex P` to `Δ(P)`
  have hchain {ρ : Finset (Face (comparableComplex P).toPreAbstractSimplicialComplex)}
      (hρ : ρ ∈ orderComplex (Face (comparableComplex P).toPreAbstractSimplicialComplex))
      {A B : Face (comparableComplex P).toPreAbstractSimplicialComplex}
      (hA : A ∈ ρ) (hB : B ∈ ρ) : c A ≤ c B ∨ c B ≤ c A := by
    rcases le_or_le_of_mem_orderComplex hρ hA hB with hAB | hAB
    · exact hc' A _ fun a ha => hc B a (hAB ha)
    · exact (hc' B _ fun a ha => hc A a (hAB ha)).symm
  let g : SimplicialMap
      (orderComplex (Face (comparableComplex P).toPreAbstractSimplicialComplex)
        ).toPreAbstractSimplicialComplex (orderComplex P).toPreAbstractSimplicialComplex :=
    { toFun := c
      map_face' := fun ρ hρ => mem_orderComplex_iff'.2 ⟨(mem_orderComplex_iff.1 hρ).1.image _, by
        intro p hp q hq
        obtain ⟨A, hA, rfl⟩ := mem_image.1 hp
        obtain ⟨B, hB, rfl⟩ := mem_image.1 hq
        exact hchain hρ hA hB⟩ }
  let i := (orderComplexInclusion P).realizationMap
  let s := (orderComplexMap (faceOrderHom (orderComplexInclusion P))).realizationMap
  let hΔ := barycentricSubdivisionRealizationHomeomorph (orderComplex P)
  let hN := barycentricSubdivisionRealizationHomeomorph (comparableComplex P)
  let hΔ' : C(_, (orderComplex P).Realization) := ⟨hΔ, hΔ.continuous⟩
  let hN' : C(_, (comparableComplex P).Realization) := ⟨hN, hN.continuous⟩
  let kΔ : C((orderComplex P).Realization, _) := ⟨hΔ.symm, hΔ.symm.continuous⟩
  let kN : C((comparableComplex P).Realization, _) := ⟨hN.symm, hN.symm.continuous⟩
  let G := g.realizationMap
  -- the square of the two subdivision homeomorphisms
  have h₀ : (i.comp hΔ').Homotopic (hN'.comp s) := by
    have := homotopic_realizationMap_comp_barycentricSubdivision (orderComplexInclusion P)
    convert this using 1
    refine ContinuousMap.ext fun x => ?_
    change hN (s x) = hN _
    refine congrArg hN ?_
    refine Subtype.ext ?_
    refine (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).trans
      (Eq.trans ?_ (@SimplicialMap.realizationMap_val _ _ (_) _ _ _ _).symm)
    exact congrArg (Finsupp.mapDomain · x.1) ((@coe_orderComplexMap _ _ _ _ (_) _).trans
      (@coe_orderComplexMap _ _ _ _ (_) _).symm)
  -- `i ∘ g` is contiguous to the subdivision homeomorphism of `comparableComplex P`
  have h₁ : (i.comp G).Homotopic hN' := by
    refine homotopic_of_forall_support_subset _ _ fun ρ => ?_
    obtain ⟨A, hA, hmax⟩ := IsChain.exists_isGreatest (mem_orderComplex_iff.1 ρ.2).2
      ρ.1.finite_toSet (mem_orderComplex_iff.1 ρ.2).1
    refine ⟨A.1 ∪ ρ.1.image c, ⟨A.2.1.mono subset_union_left, c A, ?_⟩,
      fun x => ⟨?_, ?_⟩⟩
    · intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact hc A a ha
      · obtain ⟨B, hB, rfl⟩ := mem_image.1 ha
        exact hchain ρ.2 hB hA
    · refine Finset.Subset.trans ?_ subset_union_right
      have := support_realizationMap_faceInclusion ((orderComplexInclusion P).comp g) ρ x
      rw [SimplicialMap.realizationMap_comp, SimplicialMap.coe_comp] at this
      exact this
    · exact (support_subdivision_faceInclusion (comparableComplex P) ρ (A := A.1)
        (fun B hB => face_le_iff.1 (hmax hB)) x).trans subset_union_left
  -- `g ∘ s` is contiguous to the subdivision homeomorphism of `Δ(P)`
  have h₂ : (G.comp s).Homotopic hΔ' := by
    refine homotopic_of_forall_support_subset _ _ fun ρ => ?_
    obtain ⟨A, hA, hmax⟩ := IsChain.exists_isGreatest (mem_orderComplex_iff.1 ρ.2).2
      ρ.1.finite_toSet (mem_orderComplex_iff.1 ρ.2).1
    let j (B : Face (orderComplex P).toPreAbstractSimplicialComplex) :
        Face (comparableComplex P).toPreAbstractSimplicialComplex :=
      ⟨B.1, orderComplex_le_comparableComplex B.2⟩
    refine ⟨A.1 ∪ ρ.1.image fun B => c (j B), mem_orderComplex_iff'.2
      ⟨(mem_orderComplex_iff.1 A.2).1.mono subset_union_left, ?_⟩, fun x => ⟨?_, ?_⟩⟩
    · have key {a : P} (ha : a ∈ A.1) {B} (hB : B ∈ ρ.1) : c (j B) ≤ a ∨ a ≤ c (j B) :=
        hc' (j B) a fun b hb => le_or_le_of_mem_orderComplex A.2 (hmax hB hb) ha
      intro p hp q hq
      rcases mem_union.1 hp with hp | hp <;> rcases mem_union.1 hq with hq | hq
      · exact le_or_le_of_mem_orderComplex A.2 hp hq
      · obtain ⟨B, hB, rfl⟩ := mem_image.1 hq
        exact (key hp hB).symm
      · obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
        exact key hq hB
      · obtain ⟨B, hB, rfl⟩ := mem_image.1 hp
        obtain ⟨C, hC, rfl⟩ := mem_image.1 hq
        rcases le_or_le_of_mem_orderComplex ρ.2 hB hC with hBC | hBC
        · exact hc' (j B) _ fun a ha => hc (j C) a (hBC ha)
        · exact (hc' (j C) _ fun a ha => hc (j B) a (hBC ha)).symm
    · refine Finset.Subset.trans ?_ subset_union_right
      have := support_realizationMap_faceInclusion
        (g.comp (orderComplexMap (faceOrderHom (orderComplexInclusion P)))) ρ x
      rw [SimplicialMap.realizationMap_comp, SimplicialMap.coe_comp] at this
      refine this.trans (image_congr fun B _ => ?_).le
      have hB : faceOrderHom (orderComplexInclusion P) B = j B := Subtype.ext <| by
        rw [coe_faceOrderHom_apply]
        exact image_id
      exact congrArg c ((orderComplexMap_apply _ B).trans hB)
    · exact (support_subdivision_faceInclusion (orderComplex P) ρ (A := A.1)
        (fun B hB => face_le_iff.1 (hmax hB)) x).trans subset_union_left
  refine ⟨⟨s, kΔ.comp G, ?_, ?_⟩, rfl⟩
  · have := (ContinuousMap.Homotopic.refl kΔ).comp h₂
    refine this.trans (homotopic_of_eq (ContinuousMap.ext fun x => ?_))
    exact hΔ.symm_apply_apply x
  · have h₃ : (hN'.comp (s.comp (kΔ.comp G))).Homotopic
        hN' := by
      have := h₀.symm.comp (ContinuousMap.Homotopic.refl (kΔ.comp G))
      refine (this.trans (homotopic_of_eq (ContinuousMap.ext fun x => ?_))).trans h₁
      exact congrArg i (hΔ.apply_symm_apply (G x))
    have := (ContinuousMap.Homotopic.refl kN).comp h₃
    refine ((homotopic_of_eq (ContinuousMap.ext fun x => ?_)).trans this).trans
      (homotopic_of_eq (ContinuousMap.ext fun x => ?_))
    · exact (hN.symm_apply_apply _).symm
    · exact hN.symm_apply_apply x

end Poset

/-- **Closed stars in a barycentric subdivision.** The face poset of a simplicial complex satisfies
`HasComparableApex`: every nonempty intersection of closed stars of vertices of the barycentric
subdivision is a cone. -/
theorem hasComparableApex_face {α : Type*} (K : PreAbstractSimplicialComplex α) :
    HasComparableApex (Face K) := by
  classical
  rintro A ⟨⟨a₀, ha₀⟩, w₀, hw₀⟩
  by_cases hI : ∃ v, ∀ a ∈ A, v ∈ a.1
  · -- the intersection of the elements of `A`
    obtain ⟨v, hv⟩ := hI
    let I : Finset α := a₀.1.filter fun v => ∀ a ∈ A, v ∈ a.1
    have hIK : I ∈ K := (K.isRelLowerSet_faces a₀.2).2 (filter_subset _ _)
      ⟨v, mem_filter.2 ⟨hv a₀ ha₀, hv⟩⟩
    have hIA {a : Face K} (ha : a ∈ A) : I ⊆ a.1 := fun u hu => (mem_filter.1 hu).2 a ha
    refine ⟨⟨I, hIK⟩, fun a ha => Or.inr (hIA ha), fun w hw => ?_⟩
    by_cases h : ∃ a ∈ A, a ≤ w
    · obtain ⟨a, ha, haw⟩ := h
      exact Or.inl ((hIA ha).trans haw)
    · push Not at h
      have h' (a) (ha : a ∈ A) : w ≤ a := (hw a ha).resolve_left (h a ha)
      exact Or.inr fun u hu => mem_filter.2 ⟨h' a₀ ha₀ hu, fun a ha => h' a ha hu⟩
  · -- the smallest element that is comparable to all elements of `A`
    have hcap (w w' : Face K) (hw : ∀ a ∈ A, a ≤ w ∨ w ≤ a) (hw' : ∀ a ∈ A, a ≤ w' ∨ w' ≤ a) :
        ∃ u : Face K, u.1 = w.1 ∩ w'.1 ∧ ∀ a ∈ A, a ≤ u ∨ u ≤ a := by
      have hne : (w.1 ∩ w'.1).Nonempty := by
        by_cases h : ∃ a ∈ A, a ≤ w ∧ a ≤ w'
        · obtain ⟨a, -, h₁, h₂⟩ := h
          exact (K.isRelLowerSet_faces.prop_of_mem a.2).mono (subset_inter h₁ h₂)
        · exfalso
          push Not at h
          -- each element of `A` contains `w` or `w'`; if one contains only one of them, then one
          -- of `w`, `w'` contains the other one
          by_cases h₁ : ∀ a ∈ A, w ≤ a
          · obtain ⟨u, hu⟩ := K.isRelLowerSet_faces.prop_of_mem w.2
            exact hI ⟨u, fun a ha => h₁ a ha hu⟩
          · push Not at h₁
            obtain ⟨a, ha, haw⟩ := h₁
            have haw : a ≤ w := (hw a ha).resolve_right haw
            have hwa' : w' ≤ a := (hw' a ha).resolve_left (h a ha haw)
            obtain ⟨u, hu⟩ := K.isRelLowerSet_faces.prop_of_mem w'.2
            refine hI ⟨u, fun b hb => ?_⟩
            rcases hw' b hb with hbw | hbw
            · exact absurd hbw (h b hb (hbw.trans (hwa'.trans haw)))
            · exact hbw hu
      refine ⟨⟨w.1 ∩ w'.1, (K.isRelLowerSet_faces w.2).2 inter_subset_left hne⟩, rfl, ?_⟩
      intro a ha
      rcases hw a ha with h₁ | h₁
      · rcases hw' a ha with h₂ | h₂
        · exact Or.inl (subset_inter h₁ h₂)
        · exact Or.inr (inter_subset_right.trans h₂)
      · exact Or.inr (inter_subset_left.trans h₁)
    obtain ⟨c, hc, hmin⟩ := (measure fun w : Face K => #w.1).wf.has_min
      {w | ∀ a ∈ A, a ≤ w ∨ w ≤ a} ⟨w₀, hw₀⟩
    refine ⟨c, hc, fun w hw => Or.inl ?_⟩
    obtain ⟨u, hu, hu'⟩ := hcap c w hc hw
    have h₁ : c.1 ∩ w.1 = c.1 :=
      eq_of_subset_of_card_le inter_subset_left (hu ▸ not_lt.1 (hmin u hu'))
    exact inter_eq_left.1 h₁

end TopComb.Nerve
