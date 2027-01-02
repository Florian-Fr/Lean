import SphericalRips.RipsS2HomNine

/-!
# The boundary homomorphism of the stack attachment and the class of `∂P_s`

Manuscript, Section `sec:s2hom`, Proposition `prop:stacksphere`. The space
`Y^{(9)} = Y^{(9)}_0 ∪_{f_s} D_s` is obtained by attaching the rank-three stack bundle
`D_s = SO(3) ×_{C₃} P_s`, with `f_s = f ∘ law`, where `law : S_s → 𝓑 = B^{(9)}_{10}(r₉)` is the
law map of the boundary laws and `𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0` (module `RipsMarkedNine`). The boundary
homomorphism of the pair `(Y^{(9)}, Y^{(9)}_0)`,

  `∂₃ : H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)`  (`SphericalRips.S2Hom.δMap 2`),

sends the fibre class, which generates the relative group, to the image of the boundary sphere
`∂P_s` of a fibre. This module reduces the statement `S2Hom.StackSphereBoundary` (`∂₃` bijective)
to the first sentence of Proposition `prop:stacksphere`, read in `𝓑`:

* `δ_bijective_of`: for any attachment of an associated disk bundle, the connecting map in the
  degree of the fibre is bijective as soon as the image of the boundary of the fibre generator
  generates the homology of the subspace and has infinite order;
* `stackSphereClass`: the class `[∂P_s] ∈ H₂(𝓑)` of the boundary sphere of the fibre of `D_s`
  over the base point, pushed forward by the law map (`sphLaw`);
* **`stackSphereBoundary_of`**: if `[∂P_s]` generates `H₂(𝓑)`, then `∂₃` is bijective.
-/

noncomputable section

open CategoryTheory Topology TauCeti Module
open SphericalRips.Attach SphericalRips.AttHom SphericalRips.Law SphericalRips.Conn
open SphericalRips.Marked SphericalRips.S2Hom

namespace SphericalRips.StackTrans

/-! ### The connecting map of an attachment in the degree of the fibre -/

section Generic

variable {G : Type} [Group G] (H : Subgroup G) {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {μ : F → ℝ} (ρ : H →* (F ≃L[ℝ] F)) (hρ : ∀ h v, μ (ρ h v) = μ v)
  [TopologicalSpace G] (hμ : IsDiskGauge μ) [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [Finite H] [FiniteDimensional ℝ F] [PathConnectedSpace G]
  {Y : _root_.TopCat.{0}} {Q : Set Y} {Φ : _root_.TopCat.of (AttDisk H ρ hρ) ⟶ Y}
  (hA : IsAttachment (attSphere H ρ hρ) Q Φ)

/-- The image in `Hₘ(Q)` of the boundary of the fibre generator (`m + 1` the rank). -/
abbrev bdryClass (m : ℕ) (hm : m + 1 = finrank ℝ F) : Mono.Hs (_root_.TopCat.of Q) m :=
  SSet.homologyMap (_root_.TopCat.toSSet.map (TopPair.Hom.snd (attachFibreIncl H ρ hρ hA))) Rz m
    ((fibrePair μ).singularHomologyδ Rz (finrank ℝ F) m hm (fibreGen hμ))

include hμ in
/-- **The connecting map in the degree of the fibre is bijective** when the boundary class of
the fibre generates `Hₘ(Q)` and has infinite order. -/
theorem δ_bijective_of (m : ℕ) (hm : m + 1 = finrank ℝ F)
    (hgen : ∀ y, ∃ k : ℤ, y = k • bdryClass H ρ hρ hμ hA m hm)
    (hfree : ∀ k : ℤ, k • bdryClass H ρ hρ hμ hA m hm = 0 → k = 0) :
    Function.Bijective ((TopPair.ofSubset Q).singularHomologyδ Rz (finrank ℝ F) m hm).hom := by
  have hδ := singularHomologyδ_attachFibreClass H ρ hρ hA m hm (hμ := hμ)
  rw [← attachFibreClass_eq] at hδ
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨k, rfl⟩ := attach_eq_zsmul H ρ hρ hμ hA x
    rw [map_zsmul] at hx
    change k • ((TopPair.ofSubset Q).singularHomologyδ Rz (finrank ℝ F) m hm)
      (attachFibreClass H ρ hρ hμ hA) = 0 at hx
    rw [hδ] at hx
    rw [hfree k hx, zero_smul]
  · intro y
    obtain ⟨k, rfl⟩ := hgen y
    refine ⟨k • attachFibreClass H ρ hρ hμ hA, ?_⟩
    rw [map_zsmul]
    change k • ((TopPair.ofSubset Q).singularHomologyδ Rz (finrank ℝ F) m hm)
      (attachFibreClass H ρ hρ hμ hA) = _
    rw [hδ]
    rfl

end Generic

/-- Bijectivity of a connecting map does not depend on how its degree is written. -/
theorem bijective_δ_congr (P : TopPair.{0}) {n n' m : ℕ} (h : n = n') (hm : m + 1 = n)
    (hm' : m + 1 = n') (hb : Function.Bijective (P.singularHomologyδ Rz n m hm).hom) :
    Function.Bijective (P.singularHomologyδ Rz n' m hm').hom := by
  subst h; exact hb

/-! ### The stack bundle -/

instance finite_attGrp_stack : Finite (attGrp stack) :=
  finite_attGrp_of bandParam_nine attData_stack

theorem two_add_one_stack : 2 + 1 = finrank ℝ (plane stack) := finrank_plane_stack.symm

/-- The disk gauge of the stack polytope `P_s`. -/
abbrev μs : plane stack → ℝ := pGauge attData_stack.inj

theorem hμs : IsDiskGauge μs := isDiskGauge_pGauge attData_stack.inj attData_stack.intPt

/-- The space `𝓑 = B^{(9)}_{10}(r₉)`. -/
abbrev BB : Type := BLaw 3 10 α9 condNine

/-- **The law map of the boundary sphere `∂P_s` of the fibre over the base point**, with values
in `𝓑`. -/
def sphLaw : C(sphereIn μs, BB) :=
  (lawCStackIn 10).comp ((unsplitS attData_stack (hN_stack (by norm_num))).comp
    (TopPair.Hom.snd (attFibreIncl (attGrp stack) (pRep attData_stack.inj)
      (pGauge_pRep attData_stack.inj))).hom)

/-- The boundary `∂[P_s, ∂P_s] ∈ H₂(∂P_s)` of the fibre generator. -/
def bdryGenS : Mono.Hs (_root_.TopCat.of (sphereIn μs)) 2 :=
  (fibrePair μs).singularHomologyδ Rz (finrank ℝ (plane stack)) 2 two_add_one_stack
    (fibreGen hμs)

/-- **The class `[∂P_s] ∈ H₂(𝓑)`** of the boundary sphere of a fibre of `D_s`. -/
def stackSphereClass : Hz BB 2 := ContinuousMap.singularHomologyMap ℤ 2 sphLaw bdryGenS

/-- The composite `𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0 ≅ A ⊆ Y^{(9)}` on integral homology. -/
def toSub : C(BB, stackSub) :=
  ((attInHomeo attData_stack fStackZero : Y9zero ≃ₜ stackSub) : C(Y9zero, stackSub)).comp
    ((attIn (SStar attData_nonagon.inj) fNine).comp eqvNine.toFun)

theorem toSub_bijective : Function.Bijective (ContinuousMap.singularHomologyMap ℤ 2 toSub) := by
  have h1 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 2 eqvNine
  have h2 : Function.Bijective (ContinuousMap.singularHomologyMap ℤ 2
      (attIn (SStar attData_nonagon.inj) fNine)) := by
    have := (Y9zeroLowEquiv 2 (by norm_num)).bijective
    convert this using 1
    funext x
    rw [Y9zeroLowEquiv, lowEquiv_apply]
    change _ = ContinuousMap.singularHomologyMap ℤ 2 ⟨Subtype.val, continuous_subtype_val⟩
      (ContinuousMap.singularHomologyMap ℤ 2 ⟨attInHomeo attData_nonagon fNine,
        (attInHomeo attData_nonagon fNine).continuous⟩ x)
    rw [← ContinuousMap.singularHomologyMap_comp]
    rfl
  have h3 := (subEquiv 2).bijective
  have : ⇑(ContinuousMap.singularHomologyMap ℤ 2 toSub) =
      (subEquiv 2) ∘ (ContinuousMap.singularHomologyMap ℤ 2
        (attIn (SStar attData_nonagon.inj) fNine)) ∘
          (ContinuousMap.singularHomologyMap ℤ 2 eqvNine.toFun) := by
    funext x
    simp only [Function.comp_apply, toSub]
    rw [ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp]
    rfl
  rw [this]
  exact h3.comp (h2.comp h1)

/-- The boundary sphere of the fibre, through `𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0`, is the restriction of
the attaching map of `D_s`. -/
theorem snd_attachFibreIncl_eq :
    (TopPair.Hom.snd (attachFibreIncl (attGrp stack) (pRep attData_stack.inj)
      (pGauge_pRep attData_stack.inj) (isAttachment_attSp' attData_stack fStackZero))).hom =
      toSub.comp sphLaw := by
  ext v
  refine Subtype.ext ?_
  exact attDk_of_mem (SStar attData_stack.inj) fStackZero _

/-- The boundary class of the fibre of `D_s` in `H₂(Y^{(9)}_0)`, read in the image `A`. -/
abbrev bdryClassS : subH 2 :=
  bdryClass (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj)
    hμs (isAttachment_attSp' attData_stack fStackZero) 2 two_add_one_stack

theorem bdryClassS_eq :
    ContinuousMap.singularHomologyMap ℤ 2 toSub stackSphereClass = bdryClassS := by
  change ContinuousMap.singularHomologyMap ℤ 2 toSub
    (ContinuousMap.singularHomologyMap ℤ 2 sphLaw bdryGenS) = _
  rw [← ContinuousMap.singularHomologyMap_comp, ← snd_attachFibreIncl_eq]
  rfl

theorem δ_bijective_stack (hgen : ∀ y, ∃ k : ℤ, y = k • bdryClassS)
    (hfree : ∀ k : ℤ, k • bdryClassS = 0 → k = 0) :
    Function.Bijective (stackPair.singularHomologyδ Rz (finrank ℝ (plane stack)) 2
      two_add_one_stack).hom := by
  have := δ_bijective_of (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj)
    hμs (isAttachment_attSp' attData_stack fStackZero) 2 two_add_one_stack hgen hfree
  convert this using 3

/-- **Reduction of `prop:stacksphere` to `𝓑`**: if `[∂P_s]` generates `H₂(𝓑)`, the boundary
homomorphism `∂₃ : H₃(Y^{(9)}, Y^{(9)}_0) → H₂(Y^{(9)}_0)` is bijective. -/
theorem stackSphereBoundary_of (h : ∀ x : Hz BB 2, ∃ k : ℤ, x = k • stackSphereClass) :
    StackSphereBoundary := by
  have hfreeB : ∀ k : ℤ, k • stackSphereClass = 0 → k = 0 := by
    intro k hk
    obtain ⟨e⟩ := Y7_two_equiv
    let f : Hz BB 2 ≃+ ℤ := (AddEquiv.ofBijective _
      (ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 2 eqvNine)).trans e
    have ha : f stackSphereClass ≠ 0 := by
      intro h0
      obtain ⟨l, hl⟩ := h (f.symm 1)
      have := congrArg f hl
      rw [AddEquiv.apply_symm_apply, map_zsmul, h0, smul_zero] at this
      exact one_ne_zero this
    have := congrArg f hk
    rw [map_zsmul, map_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right ha
  have hgen : ∀ y, ∃ k : ℤ, y = k • bdryClassS := by
    intro y
    obtain ⟨x, rfl⟩ := toSub_bijective.2 y
    obtain ⟨k, rfl⟩ := h x
    exact ⟨k, by rw [← bdryClassS_eq, map_zsmul]⟩
  have hfree : ∀ k : ℤ, k • bdryClassS = 0 → k = 0 := by
    intro k hk
    rw [← bdryClassS_eq, ← map_zsmul] at hk
    exact hfreeB k (toSub_bijective.1 (hk.trans (map_zero _).symm))
  have hb := bijective_δ_congr stackPair finrank_plane_stack two_add_one_stack rfl
    (δ_bijective_stack hgen hfree)
  exact hb

end SphericalRips.StackTrans
