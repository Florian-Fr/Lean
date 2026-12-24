module

public import TopComb.ClassifyingSpaces.Circle.TorusModel

/-!
# The classifying space of a finite product of groups

For topological groups `G i`, `i` in a finite index set, with the projections `prᵢ : ∏ G i → G i`
the map `(B prᵢ)ᵢ : B(∏ G i) → ∏ B(G i)` of Milnor's classifying spaces is a homotopy equivalence.

* `TopComb.isNumerablePrincipal_piGroups`: a finite product of numerable principal spaces for the
  groups `G i` is a numerable principal space for `∏ G i`;
* `TopComb.piProj`: the projection of a product group to a factor as a continuous homomorphism;
* `TopComb.piClassifyingEquiv`: the homotopy equivalence, with the components `B prᵢ`
  (`TopComb.piClassifyingEquiv_apply`).

This generalizes `TopComb.torusClassifyingEquiv` (T. tom Dieck, *Transformation Groups*, de Gruyter
1987, III.2, p. 184) from the circle to arbitrary groups.
-/

@[expose] public section

noncomputable section

open MulAction Set

namespace TopComb

section Partition

variable {ι : Type} [Fintype ι] {P : ι → Type*} [∀ i, TopologicalSpace (P i)]

/-- The product functions `x ↦ ∏ i, ρᵢ (k i) (x i)` of partitions of unity sum up to one. -/
theorem finsum_prod_partitions (ρ : ∀ i, PartitionOfUnity ℕ (P i)) (x : ∀ i, P i) :
    ∑ᶠ k : ι → ℕ, ∏ i, ρ i (k i) (x i) = 1 := by
  classical
  let t (i : ι) := (ρ i).finsupport (x i)
  have ht (i : ι) (n : ℕ) (hn : n ∉ t i) : ρ i n (x i) = 0 := by
    by_contra h
    exact hn (((ρ i).mem_finsupport (x i)).2 h)
  rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset t)]
  · refine (Finset.prod_univ_sum t fun i n ↦ ρ i n (x i)).symm.trans ?_
    exact Finset.prod_eq_one fun i _ ↦ (ρ i).sum_finsupport (mem_univ (x i))
  · intro k hk
    refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ ?_)
    by_contra h
    exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (ht i _ h))

/-- The product partition of unity on a finite product of spaces. -/
def piPartition (ρ : ∀ i, PartitionOfUnity ℕ (P i)) : PartitionOfUnity (ι → ℕ) (∀ i, P i) where
  toFun k := ⟨fun x ↦ ∏ i, ρ i (k i) (x i),
    continuous_finsetProd _ fun i _ ↦ (ρ i (k i)).continuous.comp (continuous_apply i)⟩
  locallyFinite' x := by
    choose U hU hfin using fun i ↦ (ρ i).locallyFinite (x i)
    refine ⟨Set.pi univ U, set_pi_mem_nhds finite_univ fun i _ ↦ hU i,
      (Set.Finite.pi' hfin).subset ?_⟩
    rintro k ⟨y, hy, hyU⟩ i
    refine ⟨y i, fun h ↦ hy ?_, hyU i (mem_univ i)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  nonneg' k x := Finset.prod_nonneg fun i _ ↦ (ρ i).nonneg (k i) (x i)
  sum_eq_one' x _ := finsum_prod_partitions ρ x
  sum_le_one' x := (finsum_prod_partitions ρ x).le

/-- The values of the product partition of unity. -/
theorem piPartition_apply (ρ : ∀ i, PartitionOfUnity ℕ (P i)) (k : ι → ℕ) (x : ∀ i, P i) :
    piPartition ρ k x = ∏ i, ρ i (k i) (x i) := rfl

variable {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, MulAction (G i) (P i)]

/-- **Products of numerable principal spaces.** A finite product of numerable principal spaces `P i`
for groups `G i` is a numerable principal space for the product group. -/
theorem isNumerablePrincipal_piGroups (h : ∀ i, MilnorJoin.IsNumerablePrincipal (G i) (P i)) :
    MilnorJoin.IsNumerablePrincipal (∀ i, G i) (∀ i, P i) := by
  choose ρ hρ s hs using fun i ↦ MilnorJoin.isNumerablePrincipal_iff.1 (h i)
  have hpos {k : ι → ℕ} {x : ∀ i, P i} (hx : 0 < piPartition ρ k x) (i : ι) :
      0 < ρ i (k i) (x i) := by
    refine lt_of_le_of_ne ((ρ i).nonneg _ _) fun h0 ↦ hx.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
  refine Dold.isNumerablePrincipal_of_partition (piPartition ρ) (fun k g x ↦ ?_) fun k ↦ ?_
  · exact Finset.prod_congr rfl fun i _ ↦ hρ i (k i) (g i) (x i)
  · refine ⟨⟨fun x i ↦ s i (k i) ⟨x.1 i, hpos x.2 i⟩, continuous_pi fun i ↦ ?_⟩, ?_⟩
    · exact (s i (k i)).continuous.comp
        (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
    · exact fun g x hx ↦ funext fun i ↦ hs i (k i) (g i) ⟨x.1 i, hpos x.2 i⟩ (hpos hx i)

end Partition

section Classifying

variable {ι : Type} [Fintype ι] (G : ι → Type*) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

variable {G} in
omit [Fintype ι] in
/-- The projection of a product group to its `i`-th factor. -/
def piProj (i : ι) : (∀ i, G i) →ₜ* G i where
  toMonoidHom := Pi.evalMonoidHom _ i
  continuous_toFun := continuous_apply i

omit [Fintype ι] in
/-- The map `E(∏ G i) → ∏ E(G i)` with components `E prᵢ`. -/
def piForward : C(MilnorJoin (∀ i, G i), ∀ i, MilnorJoin (G i)) :=
  ContinuousMap.pi fun i ↦ MilnorJoin.mapHom (piProj i)

omit [Fintype ι] in
/-- The map `E(∏ G i) → ∏ E(G i)` is equivariant. -/
theorem piForward_smul (g : ∀ i, G i) (x) : piForward G (g • x) = g • piForward G x :=
  funext fun i ↦ MilnorJoin.mapHom_smul (piProj (G := G) i) g x

/-- The space `∏ E(G i)` is a numerable principal space for `∏ G i`. -/
theorem exists_piBackward : MilnorJoin.IsNumerablePrincipal (∀ i, G i) (∀ i, MilnorJoin (G i)) :=
  isNumerablePrincipal_piGroups fun _ ↦ ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩

/-- An equivariant map `∏ E(G i) → E(∏ G i)`. -/
def piBackward : C(∀ i, MilnorJoin (G i), MilnorJoin (∀ i, G i)) := (exists_piBackward G).choose

/-- The map `∏ E(G i) → E(∏ G i)` is equivariant. -/
theorem piBackward_smul (g : ∀ i, G i) (x) : piBackward G (g • x) = g • piBackward G x :=
  (exists_piBackward G).choose_spec g x

omit [Fintype ι] in
/-- Every self-map of `∏ E(G i)` that is equivariant for `∏ G i` is equivariantly homotopic to the
identity. -/
theorem piTotal_homotopic_id (f : C(∀ i, MilnorJoin (G i), ∀ i, MilnorJoin (G i)))
    (hf : ∀ (g : ∀ i, G i) x, f (g • x) = g • f x) :
    f.HomotopicWith (ContinuousMap.id _) fun p ↦ ∀ (g : ∀ i, G i) x, p (g • x) = g • p x := by
  have h (i : ι) : ((ContinuousMap.eval i).comp f).HomotopicWith (ContinuousMap.eval i)
      fun p ↦ ∀ (g : ∀ i, G i) x, p (g • x) = g i • p x := by
    let : MulAction (∀ i, G i) (G i) := MulAction.compHom (G i) (Pi.evalMonoidHom _ i)
    exact MilnorJoin.equivariant_homotopy (K := ∀ i, G i) (L := G i)
      (fun g x ↦ congrFun (hf g x) i) fun g x ↦ rfl
  let H (i : ι) := (h i).some
  refine ⟨⟨⟨⟨fun z i ↦ H i z, continuous_pi fun i ↦ (H i).continuous⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t g x ↦ funext fun i ↦ (H i).prop' t g x⟩⟩
  · exact funext fun i ↦ (H i).toHomotopy.map_zero_left x
  · exact funext fun i ↦ (H i).toHomotopy.map_one_left x

variable [∀ i, IsTopologicalGroup (G i)]

/-- The homotopy equivalence `B(∏ G i) ≃ (∏ E(G i))/∏ G i`. -/
def piOrbitEquiv : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (∀ i, G i))
    (orbitRel.Quotient (∀ i, G i) (∀ i, MilnorJoin (G i))) :=
  { toFun := MilnorJoin.onOrbits (piForward G) (piForward_smul G)
    invFun := MilnorJoin.onOrbits (piBackward G) (piBackward_smul G)
    left_inv := MilnorJoin.homotopy_onOrbits (F₀ := (piBackward G).comp (piForward G))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (MilnorJoin.equivariant_homotopy (fun a x ↦ by
        simp only [ContinuousMap.comp_apply, piForward_smul, piBackward_smul]) fun _ _ ↦ rfl)
    right_inv := MilnorJoin.homotopy_onOrbits (F₀ := (piForward G).comp (piBackward G))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (piTotal_homotopic_id G _ fun a x ↦ by
        simp only [ContinuousMap.comp_apply, piForward_smul, piBackward_smul]) }

omit [Fintype ι] in
/-- The homeomorphism `(∏ E(G i))/∏ G i ≅ ∏ B(G i)`. -/
def piOrbitHomeomorph : orbitRel.Quotient (∀ i, G i) (∀ i, MilnorJoin (G i)) ≃ₜ
    (∀ i, MilnorJoin.Base (G i)) :=
  let q : (∀ i, MilnorJoin (G i)) → ∀ i, MilnorJoin.Base (G i) := fun x i ↦ Quotient.mk _ (x i)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ ↦ MulAction.isOpenQuotientMap_quotientMk
  have hr {x y : ∀ i, MilnorJoin (G i)} :
      q x = q y ↔ orbitRel (∀ i, G i) (∀ i, MilnorJoin (G i)) x y := by
    constructor
    · intro h
      choose g hg using fun i ↦ Quotient.exact (congrFun h i)
      exact ⟨g, funext hg⟩
    · rintro ⟨g, rfl⟩
      exact funext fun i ↦ Quotient.sound ⟨g i, rfl⟩
  (Equiv.ofBijective (Quotient.lift q fun _ _ h ↦ hr.2 h)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (hr.1 h),
      fun y ↦ (hq.surjective y).imp' (Quotient.mk _) fun _ h ↦ h⟩).toHomeomorphOfContinuousOpen
    (hq.continuous.quotient_lift _)
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel (∀ i, G i) (∀ i, MilnorJoin (G i))))
      continuous_quotient_mk' Quotient.mk_surjective hq.isOpenMap)

/-- **The classifying space of a finite product of groups.** The map
`(B prᵢ)ᵢ : B(∏ G i) → ∏ B(G i)` is a homotopy equivalence. -/
def piClassifyingEquiv : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (∀ i, G i))
    (∀ i, MilnorJoin.Base (G i)) :=
  (piOrbitEquiv G).trans (piOrbitHomeomorph G).toHomotopyEquiv

/-- The components of the homotopy equivalence are the maps `B prᵢ`. -/
theorem piClassifyingEquiv_apply (x : MilnorJoin.Base (∀ i, G i)) (i : ι) :
    piClassifyingEquiv G x i = classifyingMap (piProj i) x :=
  Quotient.inductionOn x fun _ ↦ rfl

end Classifying

end TopComb
