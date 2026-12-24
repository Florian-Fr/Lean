module

public import TopComb.AdditiveInvariant.RetractsOver.Stratum

@[expose] public section

/-!
# The Euler characteristics `χ(Z(f, α)/Aut(α))` as sums over the types

Let `f : Z → X` be a `G`-map from a compact `G`-ENR, for a compact Lie group `G`, and `α : G/K → X`
an object of the component category `π₀(G, X)`. Then

`χ(Z(f, α)/Aut(α)) = ∑_β χ_c(Z(β)/G) |G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)|`
(`IsGENR.eulerChar_fiberOrbit`),

the sum over the finitely many types `β : G/H → X` of the points of `Z` (T. tom Dieck,
*Transformation Groups*, IV, p. 234). The proof removes the types one at a time, a minimal one
first.
-/

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}
  {Z : GSpaceCat.{u} G}

/-- A point of the path component `X^H_β` of a representative `β : G/H → X` of the class `c`. -/
def ComponentClass.basePoint (c : ComponentClass G X) : X := c.out.component_nonempty.choose

omit [IsTopologicalGroup G] in
/-- The point `c.basePoint` lies in the path component of the representative. -/
theorem ComponentClass.basePoint_mem (c : ComponentClass G X) : c.basePoint ∈ c.out.component :=
  c.out.component_nonempty.choose_spec

/-- **The number `|G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)|`** for an object `α : G/K → X` and a class of
objects `β : G/H → X`. -/
def cosetFiberNumber (α : OrbitComponent G X) (c : ComponentClass G X) : ℕ :=
  Nat.card (cosetFiber α c.basePoint_mem)

variable [T2Space Z] {α : OrbitComponent G X} {f : Z ⟶ X}

/-- The orbits in `Z(f, α)/Aut(α)` of the points whose type belongs to a set `S`. -/
def fiberOrbitTypeIn (α : OrbitComponent G X) (f : Z ⟶ X) (S : Set (ComponentClass G X)) :
    Set (FiberOrbit α f) :=
  {q | ∃ y : α.fiber f, FiberOrbit.mk y = q ∧ pointComponentClass f (y : Z) ∈ S}

/-- The orbit of `y` belongs to `fiberOrbitTypeIn α f S` if and only if the type of `y` belongs to
`S`. -/
theorem mk_mem_fiberOrbitTypeIn {S : Set (ComponentClass G X)} {y : α.fiber f} :
    FiberOrbit.mk y ∈ fiberOrbitTypeIn α f S ↔ pointComponentClass f (y : Z) ∈ S := by
  constructor
  · rintro ⟨y', h, hy'⟩
    obtain ⟨n, -, hn⟩ := FiberOrbit.mk_eq_mk_iff.1 h
    rwa [← hn, pointComponentClass_smul] at hy'
  · exact fun h => ⟨y, rfl, h⟩

variable [CompactSpace G] [CompactSpace Z]

/-- **The contribution of one type**: let `S` be a set of types which contains all types
`≥ c` of points of `Z`, and suppose that the orbits in `Z(f, α)/Aut(α)` with types in `S`
different from `c` form a closed set. Then the orbits with types in `S` form a closed set, and the
Euler characteristic of this pair is `χ_c(Z(β)/G) |G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)|`, where `β` is of
type `c` (cf. tom Dieck, the display on p. 234). -/
theorem IsGENR.eulerChar_fiberOrbitTypeIn_pair (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) {S : Set (ComponentClass G X)}
    {c : ComponentClass G X}
    (hS : ∀ z : Z, c ≤ pointComponentClass f z → pointComponentClass f z ∈ S)
    (hT'c : IsClosed (fiberOrbitTypeIn α f (S \ {c}))) :
    IsClosed (fiberOrbitTypeIn α f S) ∧
      CohomologyFG ↥(fiberOrbitTypeIn α f S)
        (Subtype.val ⁻¹' fiberOrbitTypeIn α f (S \ {c})) intCoeff.{u} ∧
      Cech.eulerChar ↥(fiberOrbitTypeIn α f S) (Subtype.val ⁻¹' fiberOrbitTypeIn α f (S \ {c})) =
        componentEulerChar c.out f * cosetFiberNumber α c := by
  obtain ⟨hTE, _⟩ := hZ.isENR_fiberOrbit hG f α
  have := hTE.metrizableSpace
  set T := fiberOrbitTypeIn α f S with hT
  set T' := fiberOrbitTypeIn α f (S \ {c}) with hT'
  set β := c.out with hβ
  have hc : ComponentClass.mk β = c := ComponentClass.mk_out c
  let _ := cosetFiberAction c.basePoint_mem α
  obtain ⟨hEf, hEt, hEc⟩ := finite_t2Space_cosetFiber c.basePoint_mem hG α
  let Q := orbitRel.Quotient β.stabilizer (β.fiber f × cosetFiber α c.basePoint_mem)
  have : CompactSpace (β.fiber f) := compactSpace_fiber hZ f β
  have : CompactSpace Q := inferInstance
  have : T2Space Q := by
    rcases isEmpty_or_nonempty (β.fiber f) with hV | hne
    · have : IsEmpty Q := ⟨fun q => hV.false (Quotient.exists_rep q).choose.1⟩
      infer_instance
    · have : CompactSpace β.stabilizer := isCompact_iff_compactSpace.1
        (isClosed_stabilizer_of_nonempty_fiber hZ f hne).isCompact
      exact t2Space_orbitRel_quotient
  let φ : Q → FiberOrbit α f := Quotient.lift (cosetFiberMap c.basePoint_mem α f) (by
    rintro _ p ⟨m, rfl⟩
    exact cosetFiberMap_smul c.basePoint_mem f m p)
  have hφ : Continuous φ := (continuous_cosetFiberMap c.basePoint_mem f).quotient_lift _
  -- the types of the points in the image
  have htype : ∀ p : β.fiber f × cosetFiber α c.basePoint_mem, ∀ R : Set (ComponentClass G X),
      φ (Quotient.mk _ p) ∈ fiberOrbitTypeIn α f R ↔ pointComponentClass f (p.1 : Z) ∈ R := by
    rintro ⟨z, e⟩ R
    induction e using Quotient.inductionOn with | h q => ?_
    obtain ⟨q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine mk_mem_fiberOrbitTypeIn.trans ?_
    change pointComponentClass f (g • (z : Z)) ∈ R ↔ _
    rw [pointComponentClass_smul]
  have hmem : ∀ p : β.fiber f × cosetFiber α c.basePoint_mem, φ (Quotient.mk _ p) ∈ T :=
    fun p => (htype p _).2 (hS p.1 (hc.symm.le.trans (mk_le_pointComponentClass p.1.2)))
  have hTT' : T' ⊆ T := by
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨y, rfl, hy.1⟩
  have hcov : ∀ q ∈ T, q ∈ range φ ∨ q ∈ T' := by
    rintro _ ⟨y, rfl, hy⟩
    by_cases hyc : pointComponentClass f (y : Z) = c
    · obtain ⟨p, hp⟩ := exists_cosetFiberMap_eq c.basePoint_mem f y (hyc.trans hc.symm)
      exact Or.inl ⟨Quotient.mk _ p, hp⟩
    · exact Or.inr ⟨y, rfl, ⟨hy, hyc⟩⟩
  have hTeq : T = range φ ∪ T' := by
    refine Subset.antisymm hcov (union_subset ?_ hTT')
    rintro _ ⟨q, rfl⟩
    induction q using Quotient.inductionOn with | h p => exact hmem p
  have hTc : IsClosed T := hTeq ▸ (isCompact_range hφ).isClosed.union hT'c
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc.isCompact
  -- the relative homeomorphism
  let ψ : Q → T := fun q => ⟨φ q, hTeq ▸ Or.inl (mem_range_self q)⟩
  have hψ : Continuous ψ := hφ.subtype_mk _
  have hAc : IsClosed (Subtype.val ⁻¹' T' : Set T) := hT'c.preimage continuous_subtype_val
  have hinv : ∀ m : β.stabilizer, m • (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f)) :
      Set (β.fiber f × cosetFiber α c.basePoint_mem)) ⊆ Prod.fst ⁻¹' (strictFiber β f : Set _) := by
    rintro m _ ⟨v, hv, rfl⟩
    exact (strictFiber β f).smul_mem m hv
  have hpre : ψ ⁻¹' (Subtype.val ⁻¹' T') =
      Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f))) := by
    ext q
    induction q using Quotient.inductionOn with | h p => ?_
    refine (htype p _).trans (Iff.trans ?_ (mk_mem_image_mk_iff hinv).symm)
    have h₁ := (htype p _).1 (hmem p)
    refine (and_iff_right h₁).trans (not_congr ?_)
    rw [mem_singleton_iff]
    rw [← pointComponentClass_eq_mk_iff p.1.2, hc]
  have hψcov : range ψ ∪ Subtype.val ⁻¹' T' = univ := by
    refine eq_univ_of_forall fun q => (hcov q q.2).imp ?_ id
    rintro ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
  have hψinj : InjOn ψ (ψ ⁻¹' (Subtype.val ⁻¹' T'))ᶜ := by
    rw [hpre]
    intro a _ b hb hab
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h p' => ?_
    exact Quotient.sound (cosetFiberMap_injective c.basePoint_mem f (congrArg Subtype.val hab)
      fun h => hb ⟨p', h, rfl⟩)
  obtain ⟨h₁, h₂⟩ := hZ.eulerChar_stratum c.basePoint_mem hG α f
  have h₃ := eulerChar_eq_of_relHomeomorph hψ hAc hψcov hψinj
  have h₄ := cohomologyFG_iff_of_relHomeomorph hψ hAc hψcov hψinj
  rw [hpre] at h₃ h₄
  exact ⟨hTc, h₄.1 h₁, by rw [← h₃, h₂, mul_comm]; rfl⟩

/-- The Euler characteristic of the part of `Z(f, α)/Aut(α)` with types in a finite upward closed
set `F` of types of `Z`, as a sum over `F`. -/
theorem IsGENR.eulerChar_fiberOrbitTypeIn (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) (n : ℕ)
    (F : Finset (ComponentClass G X)) (hcard : F.card = n)
    (hF : ∀ z z' : Z, pointComponentClass f z ∈ F →
      pointComponentClass f z ≤ pointComponentClass f z' → pointComponentClass f z' ∈ F)
    (hFr : (F : Set (ComponentClass G X)) ⊆ range (pointComponentClass f)) :
    IsClosed (fiberOrbitTypeIn α f F) ∧
      CohomologyFG ↥(fiberOrbitTypeIn α f F) ∅ intCoeff.{u} ∧
      Cech.eulerChar ↥(fiberOrbitTypeIn α f F) ∅ =
        ∑ c ∈ F, componentEulerChar c.out f * cosetFiberNumber α c := by
  classical
  obtain ⟨hTE, _⟩ := hZ.isENR_fiberOrbit hG f α
  have := hTE.metrizableSpace
  induction n generalizing F with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hcard
    have h₀ : fiberOrbitTypeIn α f ((∅ : Finset (ComponentClass G X)) : Set _) = ∅ :=
      eq_empty_of_forall_notMem fun q ⟨_, _, h⟩ => Finset.notMem_empty _ h
    have : IsEmpty ↥(fiberOrbitTypeIn α f ((∅ : Finset (ComponentClass G X)) : Set _)) := by
      rw [h₀]
      infer_instance
    exact ⟨by rw [h₀]; exact isClosed_empty, cohomologyFG_of_isEmpty _ _, by
      rw [eulerChar_of_isEmpty, Finset.sum_empty]⟩
  | succ n ih =>
    obtain ⟨c, hcF, hmin⟩ := F.exists_minimal (Finset.card_pos.1 (by omega))
    have hF' : ∀ z z' : Z, pointComponentClass f z ∈ F.erase c →
        pointComponentClass f z ≤ pointComponentClass f z' →
          pointComponentClass f z' ∈ F.erase c := by
      intro z z' hz hzz'
      obtain ⟨hne, hzF⟩ := Finset.mem_erase.1 hz
      refine Finset.mem_erase.2 ⟨fun h => hne ?_, hF z z' hzF hzz'⟩
      have h₁ : pointComponentClass f z ≤ c := h ▸ hzz'
      exact ComponentClass.le_antisymm' h₁ (hmin hzF h₁)
    obtain ⟨ihc, ihf, ihχ⟩ := ih (F.erase c) (by rw [Finset.card_erase_of_mem hcF]; omega) hF'
      fun a ha => hFr (Finset.mem_of_mem_erase ha)
    set T := fiberOrbitTypeIn α f (F : Set (ComponentClass G X)) with hT
    set T' := fiberOrbitTypeIn α f ((F.erase c : Finset (ComponentClass G X)) : Set _) with hT'
    have hcoe : ((F.erase c : Finset (ComponentClass G X)) : Set _) = (F : Set _) \ {c} :=
      Finset.coe_erase c F
    obtain ⟨z₀, hz₀⟩ := hFr hcF
    obtain ⟨hTc, h₁, h₂⟩ := hZ.eulerChar_fiberOrbitTypeIn_pair hG f α (S := F) (c := c)
      (fun z hz => hF z₀ z (hz₀ ▸ hcF) (hz₀ ▸ hz)) (hcoe ▸ ihc)
    rw [← hcoe] at h₁ h₂
    have hTT' : T' ⊆ T := by
      rintro _ ⟨y, rfl, hy⟩
      exact ⟨y, rfl, Finset.mem_of_mem_erase hy⟩
    have hAc : IsClosed (Subtype.val ⁻¹' T' : Set T) := ihc.preimage continuous_subtype_val
    -- additivity
    let e : ↥(Subtype.val ⁻¹' T' : Set T) ≃ₜ T' :=
      { toFun := fun q => ⟨q.1.1, q.2⟩
        invFun := fun q => ⟨⟨q.1, hTT' q.2⟩, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    have h₅ : CohomologyFG ↥(Subtype.val ⁻¹' T' : Set T) (Subtype.val ⁻¹' ∅) intCoeff.{u} :=
      cohomologyFG_of_homeomorph e rfl ihf
    have h₆ : Cech.eulerChar ↥(Subtype.val ⁻¹' T' : Set T) (Subtype.val ⁻¹' ∅) =
      Cech.eulerChar T' ∅ := eulerChar_eq_of_homeomorph e rfl
    refine ⟨hTc, cohomologyFG_triple_middle hAc (empty_subset _) h₁ h₅, ?_⟩
    rw [eulerChar_triple hAc (empty_subset _) h₁ h₅, h₂, h₆,
      ihχ, ← Finset.add_sum_erase _ _ hcF]

/-- **The Euler characteristics `χ(Z(f, α)/Aut(α))` as sums over the types** (cf. tom Dieck, IV,
p. 234): for a compact `G`-ENR `Z` over `X` and an object `α : G/K → X`,
`χ(Z(f, α)/Aut(α)) = ∑_β χ_c(Z(β)/G) |G/H_β^K ∩ β⁻¹(X^K_α)/Aut(α)|`. -/
theorem IsGENR.eulerChar_fiberOrbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (f : Z ⟶ X) (α : OrbitComponent G X) :
    Cech.eulerChar (FiberOrbit α f) ∅ = ∑ c ∈ (hZ.finite_range_pointComponentClass hG f).toFinset,
      componentEulerChar c.out f * cosetFiberNumber α c := by
  have hT : ∀ z : Z, pointComponentClass f z ∈
      (hZ.finite_range_pointComponentClass hG f).toFinset := fun z =>
    (Set.Finite.mem_toFinset _).2 (mem_range_self z)
  rw [← (hZ.eulerChar_fiberOrbitTypeIn hG f α _ _ rfl (fun _ z' _ _ => hT z') (by simp)).2.2]
  refine eulerChar_eq_of_homeomorph ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
    (eq_univ_of_forall fun q => ?_).symm)) rfl
  obtain ⟨y, rfl⟩ := FiberOrbit.mk_surjective q
  exact ⟨y, rfl, hT y⟩

end TopComb
