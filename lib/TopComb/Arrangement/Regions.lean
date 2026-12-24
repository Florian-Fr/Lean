module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Instances.Sign
public import TopComb.Arrangement.BettiNumbers
public import TopComb.Arrangement.HyperplaneMatroid

/-!
# The regions of a real hyperplane arrangement

Let `f i`, for `i` in a finite set, be linear forms on a finite-dimensional real vector space `V`,
and let `M` be the complement of the subspaces `ker (f i)`. The components of `M` are the nonempty
sets on which every form has a constant sign.

* `TopComb.arrangementRegion`: the set of the points `y` such that `f i y` and `f i x` have the same
  sign for all `i`. For `x ∈ M` it is convex and open, it is contained in `M`, and it is the
  component of `x` in `M` (`TopComb.image_connectedComponent_eq_arrangementRegion`).
* `TopComb.finite_connectedComponents_arrangementComplement`: there are finitely many components.
* `TopComb.nonempty_homotopyEquiv_connectedComponents`: `M` is homotopy equivalent to the discrete
  set of its components. Hence all Betti numbers in positive degrees vanish, and the sum of the
  Betti numbers is the number of components.
* `TopComb.finsum_bettiNumber_complexify_eq_natCard`: the sum of the Betti numbers of the complement
  of the complexification of a real hyperplane arrangement is the number of components of the
  complement of the real arrangement.
* `TopComb.finsum_bettiNumber_braidArrangement`: for the complex braid arrangement in `ℂ^d` the sum
  of the Betti numbers is `d!`.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Module TauCeti
open scoped ContinuousMap

namespace TopComb

section Regions

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ι → V →ₗ[ℝ] ℝ)

/-- **The region** of a point `x` for a family of linear forms: the points `y` such that `f i y` and
`f i x` have the same sign for all `i`. -/
def arrangementRegion (x : V) : Set V := {y | ∀ i, SignType.sign (f i y) = SignType.sign (f i x)}

/-- The points of the region of `x` are the points at which every form has the same sign as at `x`.
-/
theorem mem_arrangementRegion {x y : V} :
    y ∈ arrangementRegion f x ↔ ∀ i, SignType.sign (f i y) = SignType.sign (f i x) := Iff.rfl

/-- Every point belongs to its region. -/
theorem self_mem_arrangementRegion (x : V) : x ∈ arrangementRegion f x := fun _ => rfl

/-- The regions are convex. -/
theorem convex_arrangementRegion (x : V) : Convex ℝ (arrangementRegion f x) := by
  have h : arrangementRegion f x = ⋂ i, f i ⁻¹' {t | SignType.sign t = SignType.sign (f i x)} := by
    ext y
    simp only [mem_iInter]
    rfl
  rw [h]
  refine convex_iInter fun i => Convex.linear_preimage ?_ (f i)
  rcases lt_trichotomy (f i x) 0 with hx | hx | hx
  · simpa only [sign_neg hx, sign_eq_neg_one_iff] using! convex_Iio (0 : ℝ)
  · simpa only [hx, sign_zero, sign_eq_zero_iff] using! convex_singleton (0 : ℝ)
  · simpa only [sign_pos hx, sign_eq_one_iff] using! convex_Ioi (0 : ℝ)

variable {f}

/-- The points of the complement of the kernels are the points at which no form vanishes. -/
theorem mem_complement_ker {x : V} :
    x ∈ arrangementComplement (fun i => LinearMap.ker (f i)) ↔ ∀ i, f i x ≠ 0 := by
  simp only [mem_arrangementComplement, LinearMap.mem_ker, ne_eq]

/-- The region of a point of the complement is contained in the complement. -/
theorem arrangementRegion_subset {x : V}
    (hx : x ∈ arrangementComplement fun i => LinearMap.ker (f i)) :
    arrangementRegion f x ⊆ arrangementComplement fun i => LinearMap.ker (f i) := fun y hy => by
  rw [mem_complement_ker] at hx ⊢
  exact fun i h => hx i (sign_eq_zero_iff.1 ((hy i).symm.trans (sign_eq_zero_iff.2 h)))

variable (f)

/-- The signs of the linear forms at the points of the complement. -/
def arrangementSigns (x : arrangementComplement fun i => LinearMap.ker (f i)) : ι → SignType :=
  fun i => SignType.sign (f i x)

/-- The signs of the linear forms are locally constant on the complement. -/
theorem continuous_arrangementSigns [FiniteDimensional ℝ V] : Continuous (arrangementSigns f) :=
  continuous_pi fun i => continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := SignType.sign) (f := fun y : arrangementComplement fun i =>
      LinearMap.ker (f i) => f i y) (continuousAt_sign_of_ne_zero (mem_complement_ker.1 x.2 i))
      ((f i).continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt

variable {f}

/-- **The components of the complement**: the component of a point `x` is its region. -/
theorem image_connectedComponent_eq_arrangementRegion [FiniteDimensional ℝ V]
    (x : arrangementComplement fun i => LinearMap.ker (f i)) :
    Subtype.val '' connectedComponent x = arrangementRegion f x := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨y, hy, rfl⟩ i
    have h := ((isPreconnected_connectedComponent (x := x)).image _
      (continuous_arrangementSigns f).continuousOn).subsingleton
        (mem_image_of_mem _ hy) (mem_image_of_mem _ mem_connectedComponent)
    exact congrFun h i
  · have hsub := arrangementRegion_subset x.2
    have hpre : IsPreconnected (Subtype.val ⁻¹' arrangementRegion f x :
        Set (arrangementComplement fun i => LinearMap.ker (f i))) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
      exact (convex_arrangementRegion f x).isPreconnected
    exact ⟨⟨y, hsub hy⟩, hpre.subset_connectedComponent (self_mem_arrangementRegion f x.1) hy, rfl⟩

/-- Two points of the complement are in the same component if and only if every linear form has the
same sign at both points. -/
theorem connectedComponents_mk_eq_iff [FiniteDimensional ℝ V]
    {x y : arrangementComplement fun i => LinearMap.ker (f i)} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      arrangementSigns f x = arrangementSigns f y := by
  rw [ConnectedComponents.coe_eq_coe']
  constructor
  · intro h
    exact funext ((image_connectedComponent_eq_arrangementRegion y).le ⟨x, h, rfl⟩)
  · intro h
    obtain ⟨z, hz, hzx⟩ := (image_connectedComponent_eq_arrangementRegion y).ge (congrFun h)
    exact Subtype.ext hzx ▸ hz

variable [Finite ι]

/-- The regions of the points of the complement are open. -/
theorem isOpen_arrangementRegion [FiniteDimensional ℝ V] {x : V}
    (hx : x ∈ arrangementComplement fun i => LinearMap.ker (f i)) :
    IsOpen (arrangementRegion f x) := by
  have h : arrangementRegion f x = ⋂ i, f i ⁻¹' {t | SignType.sign t = SignType.sign (f i x)} := by
    ext y
    simp only [mem_iInter]
    rfl
  rw [h]
  refine isOpen_iInter_of_finite fun i =>
    IsOpen.preimage (f i).continuous_of_finiteDimensional ?_
  rcases lt_or_gt_of_ne (mem_complement_ker.1 hx i) with hx | hx
  · simpa only [sign_neg hx, sign_eq_neg_one_iff] using! isOpen_Iio (a := (0 : ℝ))
  · simpa only [sign_pos hx, sign_eq_one_iff] using! isOpen_Ioi (a := (0 : ℝ))

/-- The complement of the kernels of finitely many linear forms is homotopy equivalent to the
discrete set of the sign vectors of its points. -/
theorem nonempty_homotopyEquiv_range_arrangementSigns [FiniteDimensional ℝ V] :
    Nonempty (arrangementComplement (fun i => LinearMap.ker (f i)) ≃ₕ
      range (arrangementSigns f)) := by
  let M := arrangementComplement fun i => LinearMap.ker (f i)
  let p : C(M, range (arrangementSigns f)) :=
    ⟨rangeFactorization (arrangementSigns f), (continuous_arrangementSigns f).subtype_mk _⟩
  have hp : Function.Surjective p := rangeFactorization_surjective
  let r : C(range (arrangementSigns f), M) := ⟨Function.surjInv hp, continuous_of_discreteTopology⟩
  have hr : ∀ d, p (r d) = d := Function.surjInv_eq hp
  have key : ∀ (t : unitInterval) (x : M),
      ((1 - t.1) • (r (p x)).1 + t.1 • x.1 : V) ∈ M := fun t x => by
    refine arrangementRegion_subset x.2 (convex_arrangementRegion f x.1 ?_
      (self_mem_arrangementRegion f x.1) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 t.1))
    exact fun i => congrFun (congrArg Subtype.val (hr (p x))) i
  refine ⟨⟨p, r, ⟨⟨⟨fun a => ⟨_, key a.1 a.2⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩, ?_⟩⟩
  · refine Continuous.subtype_mk ?_ _
    have h₁ : Continuous fun a : unitInterval × M => (r (p a.2)).1 :=
      continuous_subtype_val.comp (r.continuous.comp (p.continuous.comp continuous_snd))
    fun_prop
  · refine Subtype.ext ?_
    change ((1 - (0 : ℝ)) • (r (p x)).1 + (0 : ℝ) • x.1 : V) = (r (p x)).1
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · refine Subtype.ext ?_
    change ((1 - (1 : ℝ)) • (r (p x)).1 + (1 : ℝ) • x.1 : V) = x.1
    rw [sub_self, zero_smul, one_smul, zero_add]
  · rw [show p.comp r = ContinuousMap.id _ from ContinuousMap.ext hr]

omit [Finite ι] in
/-- The components of the complement of the kernels of linear forms correspond to the sign vectors
of the points of the complement. -/
theorem nonempty_connectedComponents_equiv [FiniteDimensional ℝ V] :
    Nonempty (ConnectedComponents (arrangementComplement fun i => LinearMap.ker (f i)) ≃
      range (arrangementSigns f)) := by
  let g : ConnectedComponents (arrangementComplement fun i => LinearMap.ker (f i)) →
      range (arrangementSigns f) :=
    Quotient.lift (rangeFactorization (arrangementSigns f)) fun x y h =>
      Subtype.ext (connectedComponents_mk_eq_iff.1 (Quotient.sound h))
  refine ⟨Equiv.ofBijective g ⟨fun a b hab => ?_, fun ⟨_, x, hx⟩ => ⟨ConnectedComponents.mk x, ?_⟩⟩⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact connectedComponents_mk_eq_iff.2 (congrArg Subtype.val hab)
  · exact Subtype.ext hx

end Regions

/-! ### Hyperplane arrangements -/

section Hyperplanes

variable {ι V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {A : ι → Submodule ℝ V}

/-- A family of hyperplanes is the family of the kernels of linear forms. -/
theorem exists_forms_of_isCoatom (hA : ∀ i, IsCoatom (A i)) :
    ∃ f : ι → V →ₗ[ℝ] ℝ, A = fun i => LinearMap.ker (f i) := by
  choose f hf using fun i => exists_ker_eq_of_isCoatom (hA i)
  exact ⟨f, funext fun i => (hf i).symm⟩

variable [Finite ι] [FiniteDimensional ℝ V] (hA : ∀ i, IsCoatom (A i))

include hA

/-- **The pieces of a real hyperplane arrangement**: the components of the complement are convex and
open, so they are contractible. -/
theorem connectedComponent_arrangementComplement (x : arrangementComplement A) :
    Convex ℝ (Subtype.val '' connectedComponent x) ∧
      IsOpen (Subtype.val '' connectedComponent x : Set V) ∧
        ContractibleSpace (connectedComponent x) := by
  obtain ⟨f, rfl⟩ := exists_forms_of_isCoatom hA
  have h := image_connectedComponent_eq_arrangementRegion x
  have hc : ContractibleSpace (arrangementRegion f x) :=
    (convex_arrangementRegion f x.1).contractibleSpace ⟨x.1, self_mem_arrangementRegion f x.1⟩
  refine ⟨h ▸ convex_arrangementRegion f x.1, h ▸ isOpen_arrangementRegion x.2, ?_⟩
  rw [← h] at hc
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).contractibleSpace

/-- **The complement of a real hyperplane arrangement has finitely many components.** -/
theorem finite_connectedComponents_arrangementComplement :
    Finite (ConnectedComponents (arrangementComplement A)) := by
  obtain ⟨f, rfl⟩ := exists_forms_of_isCoatom hA
  obtain ⟨e⟩ := nonempty_connectedComponents_equiv (f := f)
  exact Finite.of_equiv _ e.symm

/-- The Betti numbers of the complement of a real hyperplane arrangement: the number in degree `0`
is the number of the components, and the numbers in positive degrees vanish. -/
theorem bettiNumber_hyperplaneComplement (R : Type) [Ring R] [StrongRankCondition R] (i : ℕ) :
    bettiNumber R (arrangementComplement A) i =
      if i = 0 then Nat.card (ConnectedComponents (arrangementComplement A)) else 0 := by
  obtain ⟨f, rfl⟩ := exists_forms_of_isCoatom hA
  obtain ⟨e⟩ := nonempty_connectedComponents_equiv (f := f)
  obtain ⟨h⟩ := nonempty_homotopyEquiv_range_arrangementSigns (f := f)
  rw [h.bettiNumber_eq R i, Nat.card_congr e]
  split_ifs with hi
  · subst hi
    rw [bettiNumber_zero]
    refine Nat.card_congr
      (connectedComponentsEquivZerothHomotopy.symm.trans (Equiv.ofBijective ConnectedComponents.mk
        ⟨fun a b hab => ?_, ConnectedComponents.surjective_coe⟩).symm)
    have h := ConnectedComponents.coe_eq_coe'.1 hab
    rwa [connectedComponent_eq_singleton] at h
  · have h₀ := AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} R) i (ModuleCat.of R R) (TopCat.of (range (arrangementSigns f))) hi
    rw [bettiNumber_def]
    have := ModuleCat.subsingleton_of_isZero h₀
    exact finrank_zero_of_subsingleton

/-- **The number of the pieces** of a real hyperplane arrangement is the sum of the Betti numbers of
its complement. -/
theorem finsum_bettiNumber_hyperplaneComplement (R : Type) [Ring R] [StrongRankCondition R] :
    ∑ᶠ i, bettiNumber R (arrangementComplement A) i =
      Nat.card (ConnectedComponents (arrangementComplement A)) := by
  rw [finsum_eq_single _ 0 fun i hi => by
    rw [bettiNumber_hyperplaneComplement hA, ite_eq_right hi],
    bettiNumber_hyperplaneComplement hA, ite_eq_left rfl]

end Hyperplanes

section Complexify

variable {ι κ : Type} [Finite ι] [Fintype κ] {A : ι → Submodule ℝ (κ → ℝ)}

/-- **The sum of the Betti numbers of the complement of the complexification** of a real hyperplane
arrangement, over a field, is the number of the components of the complement of the real
arrangement. -/
theorem finsum_bettiNumber_complexify_eq_natCard (hA : ∀ i, IsCoatom (A i)) (F : Type) [Field F] :
    ∑ᶠ i, bettiNumber F (arrangementComplement fun j => complexify (A j)) i =
      Nat.card (ConnectedComponents (arrangementComplement A)) :=
  (finsum_bettiNumber_complexify A F).symm.trans (finsum_bettiNumber_hyperplaneComplement hA F)

/-- The integral form of `TopComb.finsum_bettiNumber_complexify_eq_natCard`. -/
theorem finsum_bettiNumber_int_complexify_eq_natCard (hA : ∀ i, IsCoatom (A i)) :
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement fun j => complexify (A j)) i =
      Nat.card (ConnectedComponents (arrangementComplement A)) :=
  (finsum_bettiNumber_int_complexify A).symm.trans (finsum_bettiNumber_hyperplaneComplement hA ℤ)

end Complexify

/-! ### The braid arrangement -/

section Braid

/-- The members of the braid arrangement are hyperplanes. -/
theorem isCoatom_braidArrangement (k κ : Type*) [Field k] [LinearOrder κ]
    (p : {p : κ × κ // p.1 < p.2}) : IsCoatom (braidArrangement k κ p) := by
  let f : (κ → k) →ₗ[k] k :=
    LinearMap.proj (R := k) (φ := fun _ : κ => k) p.1.1 - LinearMap.proj p.1.2
  have hf : Function.Surjective f := fun c => ⟨Pi.single p.1.1 c, by
    change (Pi.single p.1.1 c : κ → k) p.1.1 - (Pi.single p.1.1 c : κ → k) p.1.2 = c
    rw [Pi.single_eq_same, Pi.single_eq_of_ne p.2.ne', sub_zero]⟩
  have h : braidArrangement k κ p = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.symm
  rw [h]
  exact LinearMap.isCoatom_ker_of_surjective hf

/-- The complexification of the real braid arrangement is the complex braid arrangement. -/
theorem complexify_braidArrangement_eq (κ : Type*) [LinearOrder κ] :
    (fun p => complexify (braidArrangement ℝ κ p)) = braidArrangement ℂ κ :=
  funext complexify_braidArrangement

/-- **The sum of the Betti numbers of the complement of the complex braid arrangement** in `ℂ^d` is
`d!`, over every field. -/
theorem finsum_bettiNumber_braidArrangement (d : ℕ) (F : Type) [Field F] :
    ∑ᶠ i, bettiNumber F (arrangementComplement (braidArrangement ℂ (Fin d))) i = d.factorial := by
  have h := finsum_bettiNumber_complexify_eq_natCard (isCoatom_braidArrangement ℝ (Fin d)) F
  rwa [complexify_braidArrangement_eq, natCard_connectedComponents_braidComplement] at h

/-- The sum of the ranks of the integral homology groups of the complement of the complex braid
arrangement in `ℂ^d` is `d!`. -/
theorem finsum_bettiNumber_int_braidArrangement (d : ℕ) :
    ∑ᶠ i, bettiNumber ℤ (arrangementComplement (braidArrangement ℂ (Fin d))) i =
      d.factorial := by
  have h := finsum_bettiNumber_int_complexify_eq_natCard (isCoatom_braidArrangement ℝ (Fin d))
  rwa [complexify_braidArrangement_eq, natCard_connectedComponents_braidComplement] at h

end Braid

end TopComb
