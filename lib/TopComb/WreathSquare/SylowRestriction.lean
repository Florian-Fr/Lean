module

public import TopComb.Cohomology.ModTwo.ProductDegrees
public import TopComb.Cohomology.PeriodicExtensions.FreeQuotientComparison
public import TopComb.Cohomology.PeriodicExtensions.TransferInvariants
public import TauCeti.Topology.Covering.Quotient
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Restriction in the mod-2 cohomology of groups, and Sylow subgroups

For a group `G` let `BG = classifyingSpace G` be Milnor's classifying space, the orbit space of the
contractible free `G`-space `EG = universalGSpace G`. A homomorphism `φ : K → G` induces the
restriction `groupRes φ n : Hⁿ(BG; 𝔽₂) → Hⁿ(BK; 𝔽₂)`.

* `freeModelEquiv hq n : Hⁿ(BG; 𝔽₂) ≅ Hⁿ(X/G; 𝔽₂)`: every contractible space `X` with a covering
  space action of `G` computes the cohomology of `G`. These isomorphisms are natural in `G` and `X`
  (`pull_freeModelEquiv`), so the map `X'/K → X/G` induced by a map that is equivariant along `φ` is
  the restriction along `φ` in cohomology.
* `groupRes_conj`: conjugation by an element of `G` induces the identity of `Hⁿ(BG; 𝔽₂)`.
* `pull_injective_of_isCoveringMap`: a covering with an odd number of sheets induces an injective
  map in mod-2 cohomology, by the transfer.
* `groupRes_injective_of_odd_index`: **the restriction to a subgroup of odd index is injective**,
  for example to a Sylow 2-subgroup of a finite group (`groupRes_sylow_injective`). The version for
  contractible free spaces is `pull_injective_of_odd_index`.

Compare K. S. Brown, *Cohomology of groups* (1982), Section III.9, and Section 4 and Lemma 7.22 of
P. V. M. Blagojević, F. R. Cohen, M. C. Crabb, W. Lück, G. M. Ziegler, *Equivariant cohomology of
configuration spaces mod 2* (2021), arXiv:2004.12350.
-/

noncomputable section

open CategoryTheory TauCeti AlgebraicTopology MulAction

namespace TopComb

open Height
open TopComb.Postnikov (pull pull_comp pull_id)

namespace GroupCohomologyTwo

variable {G K L : Type} [Group G] [Group K] [Group L]

/-- **The restriction** `Hⁿ(BG; 𝔽₂) → Hⁿ(BK; 𝔽₂)` along a homomorphism `φ : K → G`. -/
def groupRes (φ : K →* G) (n : ℕ) : H (classifyingSpace G) n →ₗ[F] H (classifyingSpace K) n :=
  (pull φ.classifyingSpaceMap R n).hom

theorem groupRes_comp (φ : K →* G) (ψ : L →* K) (n : ℕ) (x : H (classifyingSpace G) n) :
    groupRes (φ.comp ψ) n x = groupRes ψ n (groupRes φ n x) := by
  change pull (φ.comp ψ).classifyingSpaceMap R n x = _
  rw [MonoidHom.classifyingSpaceMap_comp]
  exact pull_comp _ _ R n x

@[simp] theorem groupRes_id (n : ℕ) (x : H (classifyingSpace G) n) :
    groupRes (.id G) n x = x := by
  change pull (MonoidHom.id G).classifyingSpaceMap R n x = x
  rw [MonoidHom.classifyingSpaceMap_id]
  exact pull_id x

/-- The restriction along an isomorphism is injective. -/
theorem groupRes_injective_of_mulEquiv (e : K ≃* G) (n : ℕ) :
    Function.Injective (groupRes (e : K →* G) n) :=
  Function.LeftInverse.injective (g := groupRes (e.symm : G →* K) n) fun x ↦ by
    rw [← groupRes_comp, show (e : K →* G).comp (e.symm : G →* K) = .id G from
      MonoidHom.ext e.apply_symm_apply, groupRes_id]

/-! ### Contractible free spaces -/

section Model

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] {q : X → B}

/-- If `X` is contractible, the projection `EG ×_G X → BG` induces isomorphisms in cohomology. -/
theorem bijective_pull_borelBaseProj [ContinuousConstSMul G X] [ContractibleSpace X] (n : ℕ) :
    Function.Bijective (pull (borelBaseProj G X) R n) := by
  let f : EquivariantMap G X PUnit := ⟨.const X PUnit.unit, fun _ _ ↦ rfl⟩
  have h := PeriodicExtensions.isWeakHomotopyEquivalence_borelMap f
    (ContinuousMap.isWeakHomotopyEquivalence_of_contractibleSpace _)
  have h' := (borelUniqueHomeomorph G PUnit).toHomotopyEquiv.isWeakHomotopyEquivalence.comp h
  have he : borelBaseProj G X = ((borelUniqueHomeomorph G PUnit).toHomotopyEquiv.toFun).comp
      (borelMap f) := ContinuousMap.ext fun z ↦ by
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    change borelBaseProj G X (borelMk G e x) =
      borelUniqueHomeomorph G PUnit (borelMap f (borelMk G e x))
    rw [borelMap_mk, borelUniqueHomeomorph_mk, borelBaseProj_mk]
  rw [he]
  exact bijective_singularCohomologyMap_of_isWeakHomotopyEquivalence F h' n

/-- **Contractible free spaces compute the cohomology of a group.** If `q : X → B` is the quotient
covering map of an action of `G` on a contractible space, then `Hⁿ(BG; 𝔽₂) ≅ Hⁿ(B; 𝔽₂)`. -/
def freeModelEquiv [ContractibleSpace X] (hq : IsQuotientCoveringMap q G) (n : ℕ) :
    H (classifyingSpace G) n ≃ₗ[F] H B n :=
  have := hq.toContinuousConstSMul
  (LinearEquiv.ofBijective (pull (borelBaseProj G X) R n).hom
      (bijective_pull_borelBaseProj n)).trans
    (LinearEquiv.ofBijective (pull (borelQuotientProj hq) R n).hom
      (bijective_borelCohomology_of_quotientCovering hq F n)).symm

/-- The defining property of `freeModelEquiv`: the two pullbacks to `EG ×_G X` agree. -/
theorem pull_borelQuotientProj_freeModelEquiv [ContractibleSpace X]
    (hq : IsQuotientCoveringMap q G) (n : ℕ) (x : H (classifyingSpace G) n) :
    pull (borelQuotientProj hq) R n (freeModelEquiv hq n x) = pull (borelBaseProj G X) R n x :=
  LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (pull (borelQuotientProj hq) R n).hom
    (bijective_borelCohomology_of_quotientCovering hq F n)) _

/-- **Naturality.** Let `f : X' → X` be a map of contractible free spaces that is equivariant along
`φ : K → G`, and let `g : X'/K → X/G` be the induced map. Then `g^*` corresponds to the restriction
along `φ`. -/
theorem pull_freeModelEquiv {X' B' : Type} [TopologicalSpace X'] [TopologicalSpace B']
    [MulAction K X'] {q' : X' → B'} [ContractibleSpace X] [ContractibleSpace X']
    (hq : IsQuotientCoveringMap q G) (hq' : IsQuotientCoveringMap q' K) (φ : K →* G)
    (f : C(X', X)) (hf : ∀ (k : K) (x : X'), f (k • x) = φ k • f x) (g : C(B', B))
    (hg : ∀ x, g (q' x) = q (f x)) (n : ℕ) (x : H (classifyingSpace G) n) :
    pull g R n (freeModelEquiv hq n x) = freeModelEquiv hq' n (groupRes φ n x) := by
  refine (bijective_borelCohomology_of_quotientCovering hq' F n).injective ?_
  change pull (borelQuotientProj hq') R n _ = pull (borelQuotientProj hq') R n _
  have h1 : g.comp (borelQuotientProj hq') =
      (borelQuotientProj hq).comp (borelChangeOfGroup φ f hf) := ContinuousMap.ext fun z ↦ by
    obtain ⟨⟨e, x⟩, rfl⟩ := borelMk_surjective z
    exact hg x
  rw [pull_borelQuotientProj_freeModelEquiv, ← pull_comp, h1, pull_comp,
    pull_borelQuotientProj_freeModelEquiv, ← pull_comp, borelBaseProj_comp_borelChangeOfGroup,
    pull_comp]
  rfl

end Model

/-- **Conjugation is trivial in cohomology**: Lemma 7.22 (ii) of arXiv:2004.12350. -/
theorem groupRes_conj (a : G) (n : ℕ) (x : H (classifyingSpace G) n) :
    groupRes (MulAut.conj a : G →* G) n x = x := by
  have hq := isQuotientCoveringMap_classifyingSpaceProj G
  have h := pull_freeModelEquiv hq hq (MulAut.conj a : G →* G)
    ⟨(a • ·), hq.continuous_const_smul a⟩ (fun k x ↦ by
      change a • k • x = (a * k * a⁻¹) • a • x
      rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]) (.id _)
    (fun x ↦ (classifyingSpaceProj_smul a x).symm) n x
  exact ((freeModelEquiv hq n).injective ((pull_id _).symm.trans h)).symm

/-- Homomorphisms that differ by a conjugation of the target induce the same restriction. -/
theorem groupRes_eq_of_conj {φ ψ : K →* G} (a : G) (h : ∀ k, ψ k = a * φ k * a⁻¹) (n : ℕ) :
    groupRes ψ n = groupRes φ n := by
  ext x
  rw [show ψ = (MulAut.conj a : G →* G).comp φ from MonoidHom.ext h, groupRes_comp, groupRes_conj]

/-! ### Coverings with an odd number of sheets -/

/-- **A covering with an odd number of sheets is injective in mod-2 cohomology.** -/
theorem pull_injective_of_isCoveringMap {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E, B)) (hp : IsCoveringMap p) (hfin : ∀ b, Finite (p ⁻¹' {b})) {d : ℕ} (hd : Odd d)
    (hcard : ∀ b, Nat.card (p ⁻¹' {b}) = d) (n : ℕ) : Function.Injective (pull p R n) := by
  let c : TopCat.of E ⟶ TopCat.of B := TopCat.ofHom p
  have hc : IsCoveringMap c := hp
  let t : (TopCat.of E).singularCohomology R F R n ⟶ (TopCat.of B).singularCohomology R F R n :=
    (PeriodicExtensions.dualCohomology R n).map (hc.singularTransfer hfin R).op
  have h : pull p R n ≫ t = d • 𝟙 _ := by
    have h1 : hc.singularTransfer hfin R ≫ PeriodicExtensions.chains R c = d • 𝟙 _ :=
      hc.singularTransfer_comp_chainComplexMap hfin R hcard
    have h2 : (PeriodicExtensions.dualCohomology R n).map
        (hc.singularTransfer hfin R ≫ PeriodicExtensions.chains R c).op = d • 𝟙 _ := by
      rw [h1, show (d • 𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex R)).op =
          d • (𝟙 ((TopCat.toSSet.obj (TopCat.of B)).chainComplex R)).op from
            map_nsmul (opHom _ _) _ _, Functor.map_nsmul, op_id, CategoryTheory.Functor.map_id]
    exact ((PeriodicExtensions.dualCohomology R n).map_comp (PeriodicExtensions.chains R c).op
      (hc.singularTransfer hfin R).op).symm.trans h2
  refine Function.LeftInverse.injective (g := t) fun x ↦ ?_
  refine (ConcreteCategory.congr_hom h x).trans ?_
  change d • x = x
  rw [← Nat.cast_smul_eq_nsmul F, (ZMod.natCast_eq_one_iff_odd (n := d)).mpr hd, one_smul]

section Subgroup

variable {X B C : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C]
  [MulAction G X] {q : X → B}

/-- The sheets of `X/S → X/G` over a point correspond to the cosets of the subgroup `S`. -/
theorem card_fibre_eq_index (hq : IsQuotientCoveringMap q G) (S : Subgroup G) {q' : X → C}
    (hq' : IsQuotientCoveringMap q' S) (r : C → B) (hr : ∀ x, r (q' x) = q x) (b : B) :
    Nat.card (r ⁻¹' {b}) = S.index := by
  obtain ⟨x, rfl⟩ := hq.surjective b
  have := hq.isCancelSMul
  have h1 (g g' : G) : q' (g • x) = q' (g' • x) ↔ QuotientGroup.rightRel S g g' := by
    rw [hq'.apply_eq_iff_mem_orbit, QuotientGroup.rightRel_apply]
    constructor
    · rintro ⟨s, hs⟩
      have : (s : G) * g' = g := IsCancelSMul.right_cancel _ _ x ((mul_smul _ _ _).trans hs)
      rw [← this, mul_inv_rev, mul_inv_cancel_left]
      exact inv_mem s.2
    · intro h
      refine ⟨⟨g * g'⁻¹, by simpa using inv_mem h⟩, ?_⟩
      change (g * g'⁻¹) • g' • x = g • x
      rw [← mul_smul, inv_mul_cancel_right]
  let e : Quotient (QuotientGroup.rightRel S) → r ⁻¹' {q x} :=
    Quotient.lift (fun g : G ↦ (⟨q' (g • x), (hr _).trans (hq.map_smul g)⟩ : r ⁻¹' {q x}))
      fun g g' h ↦ Subtype.ext ((h1 g g').mpr h)
  have he : Function.Bijective e := by
    constructor
    · refine fun a b ↦ Quotient.inductionOn₂ a b fun g g' h ↦ Quotient.sound ?_
      exact (h1 g g').mp (congrArg Subtype.val h)
    · rintro ⟨c, hc⟩
      obtain ⟨y, rfl⟩ := hq'.surjective c
      obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.mp ((hr y).symm.trans hc)
      exact ⟨Quotient.mk _ g, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he), Subgroup.index,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)]

/-- **Quotients by a subgroup of odd index.** Let `G` act on `X` by a covering space action with
orbit space `B`, and let `S` be a subgroup of odd index with orbit space `C`. Then
`Hⁿ(B; 𝔽₂) → Hⁿ(C; 𝔽₂)` is injective. -/
theorem pull_injective_of_odd_index (hq : IsQuotientCoveringMap q G) (S : Subgroup G)
    (hS : Odd S.index) {q' : X → C} (hq' : IsQuotientCoveringMap q' S) (r : C(C, B))
    (hr : ∀ x, r (q' x) = q x) (n : ℕ) : Function.Injective (pull r R n) := by
  have hcard := card_fibre_eq_index hq S hq' r hr
  exact pull_injective_of_isCoveringMap r (hq.isCoveringMap_of_comp hq' (funext hr))
    (fun b ↦ (Nat.card_pos_iff.mp ((hcard b).trans_gt hS.pos)).2) hS hcard n

end Subgroup

/-- **Restriction to a subgroup of odd index is injective** in mod-2 cohomology. -/
theorem groupRes_injective_of_odd_index (S : Subgroup G) (hS : Odd S.index) (n : ℕ) :
    Function.Injective (groupRes S.subtype n) := by
  have hq := isQuotientCoveringMap_classifyingSpaceProj G
  have hq' := isQuotientCoveringMap_subgroup_universalGSpace S
  let r : C(orbitRel.Quotient S (universalGSpace G), classifyingSpace G) :=
    ⟨Quotient.lift (classifyingSpaceProj G) fun x y ⟨s, hs⟩ ↦ hs ▸ classifyingSpaceProj_smul _ _,
      (continuous_classifyingSpaceProj G).quotient_lift _⟩
  have h := pull_injective_of_odd_index hq S hS hq' r (fun _ ↦ rfl) n
  intro x y hxy
  refine (freeModelEquiv hq n).injective (h ?_)
  rw [pull_freeModelEquiv hq hq' S.subtype (.id _) (fun _ _ ↦ rfl) r (fun _ ↦ rfl), hxy,
    pull_freeModelEquiv hq hq' S.subtype (.id _) (fun _ _ ↦ rfl) r (fun _ ↦ rfl)]

/-- The restriction along an injective homomorphism whose image has odd index is injective. -/
theorem groupRes_injective_of_odd_index_range (φ : K →* G) (hφ : Function.Injective φ)
    (h : Odd φ.range.index) (n : ℕ) : Function.Injective (groupRes φ n) := by
  have h1 : φ = φ.range.subtype.comp (φ.ofInjective hφ : K →* φ.range) := MonoidHom.ext fun _ ↦ rfl
  intro x y hxy
  rw [h1, groupRes_comp, groupRes_comp] at hxy
  exact groupRes_injective_of_odd_index _ h n (groupRes_injective_of_mulEquiv _ n hxy)

/-- **Restriction to a Sylow 2-subgroup is injective** in mod-2 cohomology. -/
theorem groupRes_sylow_injective [Finite G] (P : Sylow 2 G) (n : ℕ) :
    Function.Injective (groupRes P.toSubgroup.subtype n) :=
  groupRes_injective_of_odd_index _ (Nat.not_even_iff_odd.mp fun h ↦
    P.not_dvd_index h.two_dvd) n

end GroupCohomologyTwo

end TopComb
