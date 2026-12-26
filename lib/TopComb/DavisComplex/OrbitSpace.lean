module

public import TopComb.DavisComplex.FixedPoints
public import TopComb.DavisComplex.OrbitComplex
public import TopComb.Shelling.RankSelection
public import TopComb.Smith.Realization

/-!
# The action of a Coxeter group on the space of the Davis complex

Let `cs : CoxeterSystem M W` be a Coxeter system. The group `W` acts on the realization of the Davis
complex. The action of every subgroup is regular in the sense of G. Bredon, so orbit spaces and
fixed point sets can be computed from the poset of spherical cosets.

* `TopComb.DavisComplex.isRegularAction_davisComplex`: the action is regular.
* `TopComb.DavisComplex.orbitSpaceHomeomorph`: the orbit space of a subgroup `Γ` is the order
  complex of the poset of the orbits.
* `TopComb.DavisComplex.orbitPosetTopIso`: for `Γ = W` this is the poset of the spherical sets, so
  the orbit space is a chamber. `TopComb.DavisComplex.contractibleSpace_orbitSpace_top`: it is
  contractible.
* `TopComb.DavisComplex.finite_stabilizer_point`: the stabilizers of the points are finite.
* `TopComb.DavisComplex.contractibleSpace_fixedPoints`: **the set of the points that are fixed by a
  finite subgroup is contractible**, and `TopComb.DavisComplex.nonempty_fixedPoints_iff` shows that
  it is empty for an infinite subgroup.

## References

* G. E. Bredon, *Introduction to compact transformation groups*, Academic Press, 1972.
* M. W. Davis, *The geometry and topology of Coxeter groups*, Princeton University Press, 2008.
-/

@[expose] public section

open Set MulAction TauCeti TauCeti.AbstractSimplicialComplex AbstractSimplicialComplex

namespace TopComb.DavisComplex

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open SphericalCoset

attribute [local instance] AbstractSimplicialComplex.realizationMulAction
  isSimplicialAction_orderComplex_of_covariant

/-- **The action on the Davis complex is regular**: if the vertices of a face are moved by elements
of a subgroup to vertices of one face, then one element of this subgroup moves all vertices in the
same way. -/
instance isRegularAction_davisComplex (Γ : Subgroup W) :
    Smith.IsRegularAction (davisComplex cs) Γ where
  smul_mem g _ hσ := IsSimplicialAction.smul_mem (K := davisComplex cs) g hσ
  conditionB H s hs t ht f hf := by
    obtain ⟨hne, hch⟩ := mem_orderComplex_iff.1 hs
    obtain ⟨C, hC, hmin⟩ := s.exists_minimal hne
    refine ⟨f C, fun D hD => ?_⟩
    have hCD : C ≤ D := (hch.total hC hD).elim id fun h => hmin hD h
    have htype (E : SphericalCoset cs) : ((f E : Γ) • E).type = E.type := type_smul _ E
    have h₁ : (f C : Γ) • C ≤ (f D : Γ) • D := by
      rcases (mem_orderComplex_iff.1 ht).2.total (hf C hC) (hf D hD) with h | h
      · exact h
      · refine (eq_of_le_of_type_eq h ((type_mono h).antisymm ?_)).ge
        rw [htype, htype]
        exact type_mono hCD
    have h₂ : (f C : Γ) • C ≤ (f C : Γ) • D := smul_le_smul_iff.mpr hCD
    obtain ⟨w, hw⟩ := ((f C : Γ) • C).nonempty
    have h₃ : ((f C : Γ) • D).type = ((f D : Γ) • D).type := (type_smul _ D).trans (htype D).symm
    exact le_antisymm ((le_iff_type_subset (h₂ hw) (h₁ hw)).mpr h₃.le)
      ((le_iff_type_subset (h₁ hw) (h₂ hw)).mpr h₃.ge)

/-! ### Orbit spaces -/

/-- The complex of the orbits is the order complex of the poset of orbits. -/
theorem quotient_davisComplex (Γ : Subgroup W) :
    (davisComplex cs).quotient Γ = orderComplex (OrbitPoset cs Γ) := by
  classical
  refine SetLike.ext fun σ => ?_
  rw [mem_quotient_iff_image, mem_orderComplex_iff']
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨h₁, h₂⟩ := mem_orderComplex_iff'.1 hτ
    refine ⟨h₁.image _, ?_⟩
    simp only [Finset.forall_mem_image]
    exact fun C hC D hD => (h₂ C hC D hD).imp (fun h => (orbitMap cs Γ).monotone h)
      fun h => (orbitMap cs Γ).monotone h
  · rintro ⟨hne, hch⟩
    obtain ⟨a, ha, hmin⟩ := σ.exists_minimal hne
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    have hlift (b : OrbitPoset cs Γ) (hb : b ∈ σ) :
        ∃ D : SphericalCoset cs, C ≤ D ∧ orbitMap cs Γ D = b := by
      obtain ⟨D, rfl⟩ := orbitMap_surjective b
      have h : orbitMap cs Γ C ≤ orbitMap cs Γ D := (hch _ ha _ hb).elim id fun h => hmin hb h
      obtain ⟨x, hx, h'⟩ := orbitMap_le_iff.mp h
      exact ⟨x • D, h', orbitMap_eq_iff.mpr ⟨⟨x, hx⟩, rfl⟩⟩
    have : Nonempty (SphericalCoset cs) := ⟨C⟩
    choose! f hf hf' using hlift
    obtain ⟨w, hw⟩ := C.nonempty
    have hmono {b b' : OrbitPoset cs Γ} (hb : b ∈ σ) (hb' : b' ∈ σ) (h : b ≤ b') : f b ≤ f b' := by
      refine (le_iff_type_subset (hf b hb hw) (hf b' hb' hw)).mpr ?_
      obtain ⟨D, D', h₁, h₂, h₃⟩ := h
      have h₄ : (f b).type = D.type := congrArg orbitType ((hf' b hb).trans h₁.symm)
      have h₅ : (f b').type = D'.type := congrArg orbitType ((hf' b' hb').trans h₂.symm)
      rw [h₄, h₅]
      exact type_mono h₃
    refine ⟨σ.image f, mem_orderComplex_iff'.2 ⟨hne.image _, ?_⟩, ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun b hb b' hb' => (hch b hb b' hb').imp (hmono hb hb') (hmono hb' hb)
    · rw [Finset.image_image]
      exact (Finset.image_congr fun b hb => hf' b hb).trans Finset.image_id

/-- **The orbit space of a subgroup of a Coxeter group on the Davis complex** is the order complex
of the poset of the orbits. -/
noncomputable def orbitSpaceHomeomorph (Γ : Subgroup W) :
    orbitRel.Quotient Γ (davisComplex cs).Realization ≃ₜ
      (orderComplex (OrbitPoset cs Γ)).Realization :=
  (Smith.realizationQuotientHomeomorph (davisComplex cs) Γ).trans
    (quotient_davisComplex cs Γ ▸ Homeomorph.refl _)

/-- The orbits of the whole Coxeter group correspond to the spherical sets. -/
noncomputable def orbitPosetTopIso :
    OrbitPoset cs (⊤ : Subgroup W) ≃o {T : Set B // IsSpherical cs T} where
  toFun a := ⟨orbitType a, by
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    exact C.isSpherical_type⟩
  invFun T := orbitMap cs ⊤ (mk 1 T.1 T.2)
  left_inv a := by
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    obtain ⟨x, hx⟩ := exists_smul_eq_iff.mpr
      (type_mk (1 : W) C.type C.isSpherical_type).symm
    exact orbitMap_eq_iff.mpr ⟨⟨x, trivial⟩, hx⟩
  right_inv T := Subtype.ext (type_mk 1 T.1 T.2)
  map_rel_iff' {a b} := by
    obtain ⟨C, rfl⟩ := orbitMap_surjective a
    obtain ⟨D, rfl⟩ := orbitMap_surjective b
    change C.type ⊆ D.type ↔ _
    rw [orbitMap_le_iff]
    refine ⟨fun h => ?_, fun ⟨x, _, hx⟩ => by simpa using type_mono hx⟩
    obtain ⟨w, hw⟩ := C.nonempty
    obtain ⟨u, hu⟩ := D.nonempty
    have hw' : w ∈ (w * u⁻¹) • D := mem_smul_iff.mpr (by simpa using hu)
    exact ⟨_, trivial, (le_iff_type_subset hw hw').mpr (by rwa [type_smul])⟩

/-- The orbit space of a Coxeter group on the Davis complex is contractible. -/
theorem contractibleSpace_orbitSpace_top :
    ContractibleSpace (orbitRel.Quotient (⊤ : Subgroup W) (davisComplex cs).Realization) := by
  classical
  have := contractibleSpace_chamber cs 1
  exact (((orbitSpaceHomeomorph cs ⊤).trans
    (Nerve.orderComplexHomeomorphOfOrderIso (orbitPosetTopIso cs))).trans
      (Nerve.orderComplexHomeomorphOfOrderIso (chamberIso cs 1))).contractibleSpace

/-! ### Stabilizers and fixed points -/

variable {cs}

/-- A point is fixed by a subgroup if and only if all vertices of its carrier are fixed. -/
theorem forall_smul_eq_iff {G : Subgroup W} {x : (davisComplex cs).Realization} :
    (∀ g : G, g • x = x) ↔ (x.1.support : Set (SphericalCoset cs)) ⊆ fixedCosets cs G := by
  classical
  have hA : Smith.ConditionA (davisComplex cs) G := Smith.IsRegularAction.conditionA
  have h := Set.ext_iff.mp (Smith.range_fixedRealizationMap hA) x
  rw [Set.mem_ofPred_eq] at h
  refine h.symm.trans ((mem_range_restrictInclusion_realizationMap _ _ x).trans ?_)
  exact forall₂_congr fun C _ => ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g g.2⟩

/-- **The points that are fixed by a finite subgroup form a contractible space.** Together with
`TopComb.DavisComplex.nonempty_fixedPoints_iff` this says that the Davis complex is a classifying
space for proper actions of `W`. -/
theorem contractibleSpace_fixedPoints [Finite B] (G : Subgroup W) [Finite G] :
    ContractibleSpace {x : (davisComplex cs).Realization // ∀ g : G, g • x = x} := by
  classical
  have h : ContractibleSpace ((davisComplex cs).restrict (fixedCosets cs G)).Realization := by
    have h : (davisComplex cs).restrict (fixedCosets cs G) = orderComplex (fixedCosets cs G) :=
      SetLike.ext fun σ => by
        rw [← AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          AbstractSimplicialComplex.restrict_toPreAbstractSimplicialComplex]
        exact SetLike.ext_iff.mp (restrict_orderComplex _) σ
    rw [h]
    exact contractibleSpace_fixedCosets G
  exact ((Homeomorph.subtype (Homeomorph.refl _) fun x => forall_smul_eq_iff).trans
    ((davisComplex cs).restrictRealizationHomeomorph (fixedCosets cs G)).symm).contractibleSpace

/-- A subgroup of a Coxeter group has a fixed point on the Davis complex if and only if it is
finite. -/
theorem nonempty_fixedPoints_iff (G : Subgroup W) :
    (∃ x : (davisComplex cs).Realization, ∀ g : G, g • x = x) ↔ Finite G := by
  classical
  refine Iff.trans ⟨fun ⟨x, hx⟩ => ?_, fun ⟨C, hC⟩ => ?_⟩ (finite_subgroup_iff cs G).symm
  · obtain ⟨C, hC⟩ := (mem_orderComplex_iff.mp (support_mem _ x)).1
    exact ⟨C, forall_smul_eq_iff.mp hx hC⟩
  · refine ⟨(davisComplex cs).vertex C, forall_smul_eq_iff.mpr fun D hD => ?_⟩
    have : D = C := by simpa using hD
    exact this ▸ hC

/-- The stabilizers of the points of the Davis complex are finite. -/
theorem finite_stabilizer_point (x : (davisComplex cs).Realization) :
    Finite (stabilizer W x) :=
  (nonempty_fixedPoints_iff _).mp ⟨x, fun g => g.2⟩

end TopComb.DavisComplex
