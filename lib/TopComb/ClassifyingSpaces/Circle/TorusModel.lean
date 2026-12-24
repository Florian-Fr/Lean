module

public import TopComb.ClassifyingSpaces.Circle.Numeration
public import TopComb.TransformationGroups.NumerableCharts
public import TopComb.TransformationGroups.UniversalTwisted
public import TopComb.TransformationGroups.UniversalTwistedMilnor
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The classifying space of a torus

A continuous homomorphism `φ : G → H` induces a map `Eφ` of Milnor's joins and a map `Bφ : BG → BH`
of classifying spaces. For the torus `Tⁿ = (S¹)ⁿ` with the projections `prᵢ : Tⁿ → S¹` we show that

`(B pr₁, …, B prₙ) : BTⁿ → (BS¹)ⁿ`

is a homotopy equivalence (T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.2, p. 184).

* `TopComb.MilnorJoin.mapHom`, `TopComb.classifyingMap`: the maps `Eφ` and `Bφ`;
* `TopComb.isNumerablePrincipal_pi`: the product of numerable principal circle spaces is numerable
  principal for the torus;
* `TopComb.torusClassifyingEquiv`: the homotopy equivalence `BTⁿ ≃ (BS¹)ⁿ`.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

namespace TopComb

section Functor

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- The map `Eφ : EG → EH` of Milnor's joins given by a continuous homomorphism `φ`: it applies `φ`
to the labels. -/
def MilnorJoin.mapHom (φ : G →ₜ* H) : C(MilnorJoin G, MilnorJoin H) where
  toFun x := { x with label := fun n h ↦ φ (x.label n h) }
  continuous_toFun := MilnorJoin.continuous MilnorJoin.continuous_weight fun n ↦
    φ.continuous_toFun.comp (MilnorJoin.continuous_label n)

/-- The map `Eφ` is equivariant along `φ`. -/
theorem MilnorJoin.mapHom_smul (φ : G →ₜ* H) (g : G) (x : MilnorJoin G) :
    MilnorJoin.mapHom φ (g • x) = φ g • MilnorJoin.mapHom φ x :=
  MilnorJoin.ext (fun _ ↦ rfl) fun _ _ _ ↦ map_mul φ _ _

/-- The map `Bφ : BG → BH` of classifying spaces given by a continuous homomorphism `φ`. -/
def classifyingMap (φ : G →ₜ* H) : C(MilnorJoin.Base G, MilnorJoin.Base H) where
  toFun := Quotient.map (MilnorJoin.mapHom φ) fun _ _ ⟨g, hg⟩ ↦
    ⟨φ g, by rw [← hg]; exact (MilnorJoin.mapHom_smul φ g _).symm⟩
  continuous_toFun :=
    (continuous_quotient_mk'.comp (MilnorJoin.mapHom φ).continuous).quotient_lift _

/-- The map `Bφ` on the class of a point. -/
@[simp] theorem classifyingMap_mk (φ : G →ₜ* H) (x : MilnorJoin G) :
    classifyingMap φ (Quotient.mk _ x) = Quotient.mk _ (MilnorJoin.mapHom φ x) := rfl

end Functor

section Product

variable {ι : Type} [Fintype ι] {P : ι → Type*} [∀ i, TopologicalSpace (P i)]
  [∀ i, MulAction Circle (P i)]

/-- The product partition of unity on a finite product of spaces with numerations. -/
private def productPartition (N : ∀ i, CircleNumeration (P i)) :
    PartitionOfUnity (ι → ℕ) (∀ i, P i) where
  toFun k := ⟨fun x ↦ ∏ i, (N i).rho (k i) (x i),
    continuous_finsetProd _ fun i _ ↦ ((N i).rho (k i)).continuous.comp (continuous_apply i)⟩
  locallyFinite' x := by
    choose U hU hfin using fun i ↦ (N i).rho.locallyFinite (x i)
    refine ⟨Set.pi univ U, set_pi_mem_nhds finite_univ fun i _ ↦ hU i,
      (Set.Finite.pi' hfin).subset ?_⟩
    rintro k ⟨y, hy, hyU⟩ i
    refine ⟨y i, fun h ↦ hy ?_, hyU i (mem_univ i)⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  nonneg' k x := Finset.prod_nonneg fun i _ ↦ (N i).rho.nonneg (k i) (x i)
  sum_eq_one' x _ := sum_prod N x
  sum_le_one' x := (sum_prod N x).le
where
  /-- The product functions sum up to one. -/
  sum_prod (N : ∀ i, CircleNumeration (P i)) (x : ∀ i, P i) :
      ∑ᶠ k : ι → ℕ, ∏ i, (N i).rho (k i) (x i) = 1 := by
    classical
    let t (i : ι) := (N i).rho.finsupport (x i)
    have ht (i : ι) (n : ℕ) (hn : n ∉ t i) : (N i).rho n (x i) = 0 := by
      by_contra h
      exact hn (((N i).rho.mem_finsupport (x i)).2 h)
    rw [finsum_eq_sum_of_support_subset (s := Fintype.piFinset t)]
    · refine (Finset.prod_univ_sum t fun i n ↦ (N i).rho n (x i)).symm.trans ?_
      exact Finset.prod_eq_one fun i _ ↦ (N i).rho.sum_finsupport (mem_univ (x i))
    · intro k hk
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i ↦ ?_)
      by_contra h
      exact hk (Finset.prod_eq_zero (Finset.mem_univ i) (ht i _ h))

/-- **Products of numerable circle spaces.** A finite product of circle spaces with numerations is a
numerable principal space for the torus. -/
theorem isNumerablePrincipal_pi (N : ∀ i, CircleNumeration (P i)) :
    MilnorJoin.IsNumerablePrincipal (ι → Circle) (∀ i, P i) := by
  have hpos {k : ι → ℕ} {x : ∀ i, P i} (h : 0 < productPartition N k x) (i : ι) :
      0 < (N i).rho (k i) (x i) := by
    refine lt_of_le_of_ne ((N i).rho.nonneg _ _) fun h0 ↦ h.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0.symm
  refine Dold.isNumerablePrincipal_of_partition (productPartition N) (fun k g x ↦ ?_) fun k ↦ ?_
  · exact Finset.prod_congr rfl fun i _ ↦ (N i).rho_smul (k i) (g i) (x i)
  · refine ⟨⟨fun x i ↦ (N i).coord (k i) ⟨x.1 i, hpos x.2 i⟩, continuous_pi fun i ↦ ?_⟩, ?_⟩
    · exact ((N i).coord (k i)).continuous.comp
        (((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
    · exact fun g x hx ↦ funext fun i ↦
        (N i).coord_smul (k i) (g i) ⟨x.1 i, hpos x.2 i⟩ (hpos hx i)

end Product

section Torus

variable (n : ℕ)

/-- The projection of the torus to its `i`-th factor. -/
def torusProj {n : ℕ} (i : Fin n) : (Fin n → Circle) →ₜ* Circle where
  toMonoidHom := Pi.evalMonoidHom _ i
  continuous_toFun := continuous_apply i

/-- The total space `(ES¹)ⁿ`. -/
abbrev TorusTotal : Type := Fin n → MilnorJoin Circle

/-- The map `ETⁿ → (ES¹)ⁿ` with components `E prᵢ`. -/
def torusForward : C(MilnorJoin (Fin n → Circle), TorusTotal n) :=
  ContinuousMap.pi fun i ↦ MilnorJoin.mapHom (torusProj i)

/-- The map `ETⁿ → (ES¹)ⁿ` is equivariant. -/
theorem torusForward_smul (g : Fin n → Circle) (x) :
    torusForward n (g • x) = g • torusForward n x :=
  funext fun i ↦ MilnorJoin.mapHom_smul (torusProj i) g x

/-- The space `(ES¹)ⁿ` is a numerable principal space for the torus. -/
theorem exists_torusBackward : MilnorJoin.IsNumerablePrincipal (Fin n → Circle) (TorusTotal n) :=
  isNumerablePrincipal_pi fun _ ↦
    (CircleNumeration.nonempty ⟨ContinuousMap.id _, fun _ _ ↦ rfl⟩).some

/-- An equivariant map `(ES¹)ⁿ → ETⁿ`. -/
def torusBackward : C(TorusTotal n, MilnorJoin (Fin n → Circle)) :=
  (exists_torusBackward n).choose

/-- The map `(ES¹)ⁿ → ETⁿ` is equivariant. -/
theorem torusBackward_smul (g : Fin n → Circle) (x) :
    torusBackward n (g • x) = g • torusBackward n x :=
  (exists_torusBackward n).choose_spec g x

/-- Every self-map of `(ES¹)ⁿ` that is equivariant for the torus is equivariantly homotopic to the
identity. -/
theorem torusTotal_homotopic_id (f : C(TorusTotal n, TorusTotal n))
    (hf : ∀ (g : Fin n → Circle) x, f (g • x) = g • f x) :
    f.HomotopicWith (ContinuousMap.id _) fun p ↦ ∀ (g : Fin n → Circle) x, p (g • x) = g • p x := by
  have h (i : Fin n) : ((ContinuousMap.eval i).comp f).HomotopicWith (ContinuousMap.eval i)
      fun p ↦ ∀ (g : Fin n → Circle) x, p (g • x) = g i • p x := by
    let : MulAction (Fin n → Circle) Circle := MulAction.compHom Circle (Pi.evalMonoidHom _ i)
    exact MilnorJoin.equivariant_homotopy (K := Fin n → Circle) (L := Circle)
      (fun g x ↦ congrFun (hf g x) i) fun g x ↦ rfl
  let H (i : Fin n) := (h i).some
  refine ⟨⟨⟨⟨fun z i ↦ H i z, continuous_pi fun i ↦ (H i).continuous⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t g x ↦ funext fun i ↦ (H i).prop' t g x⟩⟩
  · exact funext fun i ↦ (H i).toHomotopy.map_zero_left x
  · exact funext fun i ↦ (H i).toHomotopy.map_one_left x

/-- The homotopy equivalence `BTⁿ ≃ (ES¹)ⁿ/Tⁿ`. -/
def torusOrbitEquiv : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (Fin n → Circle))
    (orbitRel.Quotient (Fin n → Circle) (TorusTotal n)) :=
  { toFun := MilnorJoin.onOrbits (torusForward n) (torusForward_smul n)
    invFun := MilnorJoin.onOrbits (torusBackward n) (torusBackward_smul n)
    left_inv := MilnorJoin.homotopy_onOrbits (F₀ := (torusBackward n).comp (torusForward n))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (MilnorJoin.equivariant_homotopy (fun a x ↦ by
        simp only [ContinuousMap.comp_apply, torusForward_smul, torusBackward_smul]) fun _ _ ↦ rfl)
    right_inv := MilnorJoin.homotopy_onOrbits (F₀ := (torusForward n).comp (torusBackward n))
      (F₁ := ContinuousMap.id _) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (torusTotal_homotopic_id n _ fun a x ↦ by
        simp only [ContinuousMap.comp_apply, torusForward_smul, torusBackward_smul]) }

/-- The homeomorphism `(ES¹)ⁿ/Tⁿ ≅ (BS¹)ⁿ`. -/
def torusOrbitHomeomorph :
    orbitRel.Quotient (Fin n → Circle) (TorusTotal n) ≃ₜ (Fin n → MilnorJoin.Base Circle) :=
  let q : TorusTotal n → Fin n → MilnorJoin.Base Circle := fun x i ↦ Quotient.mk _ (x i)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ ↦ MulAction.isOpenQuotientMap_quotientMk
  have hr {x y : TorusTotal n} : q x = q y ↔ orbitRel (Fin n → Circle) (TorusTotal n) x y := by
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
    (IsOpenMap.of_comp (f := Quotient.mk (orbitRel (Fin n → Circle) (TorusTotal n)))
      continuous_quotient_mk' Quotient.mk_surjective hq.isOpenMap)

/-- **The classifying space of the torus.** The map `(B pr₁, …, B prₙ) : BTⁿ → (BS¹)ⁿ` is a homotopy
equivalence. -/
def torusClassifyingEquiv : ContinuousMap.HomotopyEquiv (MilnorJoin.Base (Fin n → Circle))
    (Fin n → MilnorJoin.Base Circle) :=
  (torusOrbitEquiv n).trans (torusOrbitHomeomorph n).toHomotopyEquiv

/-- The components of the homotopy equivalence are the maps `B prᵢ`. -/
theorem torusClassifyingEquiv_apply (x : MilnorJoin.Base (Fin n → Circle)) (i : Fin n) :
    torusClassifyingEquiv n x i = classifyingMap (torusProj i) x :=
  Quotient.inductionOn x fun _ ↦ rfl

end Torus

end TopComb
