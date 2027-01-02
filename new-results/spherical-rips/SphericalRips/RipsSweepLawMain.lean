import SphericalRips.RipsSweepLawTrans
import SphericalRips.RipsStackRelMain

/-!
# The image of `∂₄` has order two (`prop:sweep`)

Manuscript, Section "The rotation sweep", Proposition `prop:sweep`, as used in the proof of
`prop:Y9hom`: the connecting homomorphism

`∂₄ : H₄(Y^{(9)}, Y^{(9)}_0) ≅ ℤ/6 → H₃(Y^{(9)}_0) ≅ ℤ/4`

(`S2Hom.δMap 3`) has image of order two (`S2Hom.RotationSweepOrderTwo`). The swept-fibre step
follows the manuscript's proof of `prop:Y9hom`. The non-vanishing of the sweep is proved by an
elementary route (the cover `SO(3) → Q₃`, the relative class on `(Q₃, C_Q)`, the pole subspace
`K_B` and `thm:marked`), not by the Borel construction and the Serre spectral sequence of the
manuscript's proof of `prop:sweep`. The manuscript identifies three times a generator of
`H₄(Y^{(9)}, Y^{(9)}_0)` with the swept fibre; here the class `ζ` is chosen by exactness and the
last step is the divisibility argument `gcd(6, 4) = 2`.

* **The swept fibre.** Let `K` (the rotations about the pole) act on the stack bundle
  `D_s = SO(3) ×_{C₃} P_s` by left multiplication, and let `Θ : P_s × K → Y^{(9)}`,
  `(w, k) ↦ [k, w]`, be the fibre over the base point swept around `K`
  (`SphericalRips.SweepLaw.swY`). It is a map of pairs `(P_s, ∂P_s) × K → (Y^{(9)}, Y^{(9)}_0)`.
  Since `P_s × K ≃ K` has `H₃ = 0`, there is `ζ ∈ H₄((P_s, ∂P_s) × K)` with
  `∂ζ = [∂P_s] × [K]`.
* **Its boundary is the sweep of the stack sphere.** The boundary law map of `D_s` is equivariant
  (`SweepLaw.lawCStack_rot`), so by naturality of `∂` and of the cross product,
  `∂₄(Θ_* ζ) = ι_* S(s)`, where `s = [∂P_s] ∈ H₂(𝓑)`, `S` is the rotation sweep of
  `𝓑 = B⁽⁹⁾₁₀(r₉)` and `ι : 𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0` is injective on `H₃`
  (`SphericalRips.SweepLaw.δMap_three_swept`).
* `S(s) ≠ 0` (module `RipsSweepLawTrans`), hence `∂₄ ≠ 0`; the order of the image divides
  `gcd(6, 4) = 2` and is not one: **`SphericalRips.SweepLaw.rotationSweepOrderTwo`**.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Topology Set

namespace SphericalRips.SweepLaw

open SphericalRips.ModelHom SphericalRips.Law SphericalRips.Attach SphericalRips.AttHom
open SphericalRips.Marked SphericalRips.MarkLift SphericalRips.MarkLadder SphericalRips.Sweep
open SphericalRips.StackTrans SphericalRips.S2Hom SphericalRips.Conn SphericalRips.CircLaw

/-! ### Naturality of the cross product with `[K]` -/

/-- **Naturality of the cross product** `x ↦ x × κ` in the first factor. -/
theorem crossK_naturality {X X' T : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace T] (κ : HAbs T 1) (f : C(X, X')) (p : ℕ) (x : HAbs X p) :
    (absMap (prodId (T := T) f) (p + 1)).hom (crossK κ p x) = crossK κ p ((absMap f p).hom x) := by
  have hnat := TopCat.singularHomologyCross_naturality (C := ModuleCat.{0} ℤ)
    (TopCat.ofHom f) (𝟙 (TopCat.of T)) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl
  rw [CategoryTheory.Functor.map_id] at hnat
  have h := congrArg (fun φ ↦ (coefAbs (TopCat.of (X' × T)) (p + 1)).hom
    (φ.hom (x ⊗ₜ[ℤ] κ))) hnat
  have hc := congrArg (fun φ ↦ φ.hom ((TopCat.singularHomologyCross (TopCat.of X)
    (TopCat.of T) (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) p 1 (p + 1) rfl).hom (x ⊗ₜ[ℤ] κ)))
    (coefAbs_naturality (TopCat.ofHom (prodId (T := T) f)) (p + 1))
  exact hc.symm.trans h.symm

/-! ### The swept fibre -/

/-- The pair `(P_s, ∂P_s) × K`: the points over the boundary sphere. -/
abbrev SK : Set (Disk μs × K) := Prod.fst ⁻¹' sphereIn μs

/-- `(w, k) ↦ [k, w] ∈ D_s`. -/
def swMk : C(Disk μs × K, DStar attData_stack.inj) :=
  ⟨fun p => attMk (attGrp stack) (pRep attData_stack.inj) (pGauge_pRep attData_stack.inj)
    ((soCast (p.2 : SO3), p.1) : SOg 3 × Disk μs),
    continuous_quotient_mk'.comp
      ((continuous_soCast.comp (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_fst)⟩

/-- **The fibre of `D_s` over the base point, swept around `K`**: `(w, k) ↦ [k, w] ∈ Y^{(9)}`. -/
def swY : C(Disk μs × K, Y9) := (attDk (SStar attData_stack.inj) fStackZero).comp swMk

theorem swMk_mem (p : Disk μs × K) (hp : p ∈ SK) : swMk p ∈ SStar attData_stack.inj := hp

theorem swY_of_mem (p : Disk μs × K) (hp : p ∈ SK) :
    swY p = attIn (SStar attData_stack.inj) fStackZero (fStackZero ⟨swMk p, swMk_mem p hp⟩) :=
  attDk_of_mem (SStar attData_stack.inj) fStackZero (swMk_mem p hp)

theorem mapsTo_swY : MapsTo swY SK stackSub := fun p hp => by
  rw [swY_of_mem p hp]
  exact mem_range_self _

/-- `∂P_s × K → (P_s × K ⊇ ∂P_s × K)`. -/
def eSph : C(sphereIn μs × K, SK) :=
  ⟨fun p => ⟨(p.1.1, p.2), p.1.2⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩

/-- The map of pairs `Θ : (P_s, ∂P_s) × K → (Y^{(9)}, Y^{(9)}_0)`. -/
abbrev swPair : TopPair.ofSubset (X := TopCat.of (Disk μs × K)) SK ⟶ stackPair :=
  TopPair.ofSubsetMap (TopCat.ofHom swY) mapsTo_swY

/-- The restriction `∂P_s × K → Y^{(9)}_0` of the swept fibre. -/
def swSnd : C(SK, stackSub) :=
  ⟨fun x => ⟨swY x.1, mapsTo_swY x.2⟩, (swY.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **On `∂P_s × K` the swept fibre is the rotated boundary law map**:
`Θ(w, k) = ι(k λ(w))` with `ι : 𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0`. -/
theorem swSnd_eSph : swSnd.comp eSph = toSub.comp (actBB.comp (prodId sphLaw)) := by
  ext ⟨v, k⟩
  have h1 : swMk (v.1, k) = (sPt (kS k * 1) v : DStar attData_stack.inj) := by
    rw [mul_one]; rfl
  change swY (v.1, k) = (toSub (rotB (kS k) (sphLaw v)) : Y9)
  rw [swY_of_mem (v.1, k) v.2]
  have h2 : (⟨swMk (v.1, k), swMk_mem _ v.2⟩ : SStar attData_stack.inj) = sPt (kS k * 1) v :=
    Subtype.ext h1
  rw [h2]
  change attIn (SStar attData_stack.inj) fStackZero ((attIn (SStar attData_nonagon.inj) fNine)
    (eqvNine (lawCStackIn 10 (unsplitS attData_stack (hN_stack (by norm_num))
      (sPt (kS k * 1) v))))) = _
  rw [lawCStack_rot]
  rfl

/-- The boundary `∂[P_s, ∂P_s] ∈ H₂(∂P_s)` of the fibre generator. -/
def bGen : HAbs (sphereIn μs) 2 := bdryGenS

/-- `H₃(P_s × K) = 0`: the disk `P_s` is contractible and `H₃(K) = 0`. -/
theorem isZero_diskK : IsZero (HS (TopCat.of (Disk μs × K)) 3) := by
  have : ContractibleSpace (Disk μs) := contractibleSpace_disk hμs
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic (Disk μs)
  let sec : C(K, Disk μs × K) := ⟨fun k => (c, k), continuous_const.prodMk continuous_id⟩
  have hh : (ContinuousMap.id (Disk μs × K)).Homotopic (sec.comp ContinuousMap.snd) :=
    ⟨{ toFun := fun p => (H (p.1, p.2.1), p.2.2)
       continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
         (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
       map_zero_left := fun p => by simp
       map_one_left := fun p => by simp [sec] }⟩
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun x y => ?_⟩
  have hid : ∀ z : HS (TopCat.of (Disk μs × K)) 3, z = (hs (TopCat.ofHom sec) 3).hom
      ((hs (TopCat.ofHom (ContinuousMap.snd : C(Disk μs × K, K))) 3).hom z) := by
    intro z
    rw [hs_apply_comp, ← hs_eq_of_homotopic hh]
    have : hs (TopCat.ofHom (ContinuousMap.id (Disk μs × K))) 3 = 𝟙 _ := by
      change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of (Disk μs × K)))) AttHom.Rz 3 = _
      rw [CategoryTheory.Functor.map_id]
      exact SSet.homologyMap_id _ _ _
    rw [this]
    rfl
  rw [hid x, hid y, Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero
    (isZero_K (j := 3) (by norm_num)))
    ((hs (TopCat.ofHom (ContinuousMap.snd : C(Disk μs × K, K))) 3).hom x)]

/-- `𝓑 ≃ Y^{(7)} ⊆ Y^{(9)}_0` is injective on `H₃`. -/
theorem toSub_injective_three :
    Function.Injective (ContinuousMap.singularHomologyMap ℤ 3 toSub) := by
  have h1 := ContinuousMap.HomotopyEquiv.bijective_singularHomologyMap ℤ 3 eqvNine
  have h2 : Function.Bijective (ContinuousMap.singularHomologyMap ℤ 3
      (attIn (SStar attData_nonagon.inj) fNine)) := by
    have := (Y9zeroLowEquiv 3 (by norm_num)).bijective
    convert this using 1
    funext x
    rw [Y9zeroLowEquiv, lowEquiv_apply]
    change _ = ContinuousMap.singularHomologyMap ℤ 3 ⟨Subtype.val, continuous_subtype_val⟩
      (ContinuousMap.singularHomologyMap ℤ 3 ⟨attInHomeo attData_nonagon fNine,
        (attInHomeo attData_nonagon fNine).continuous⟩ x)
    rw [← ContinuousMap.singularHomologyMap_comp]
    rfl
  have h3 := (subEquiv 3).bijective
  have : ⇑(ContinuousMap.singularHomologyMap ℤ 3 toSub) =
      (subEquiv 3) ∘ (ContinuousMap.singularHomologyMap ℤ 3
        (attIn (SStar attData_nonagon.inj) fNine)) ∘
          (ContinuousMap.singularHomologyMap ℤ 3 eqvNine.toFun) := by
    funext x
    simp only [Function.comp_apply, toSub]
    rw [ContinuousMap.singularHomologyMap_comp, ContinuousMap.singularHomologyMap_comp]
    rfl
  rw [this]
  exact (h3.comp (h2.comp h1)).1

/-- **The boundary of the swept fibre is the sweep of the stack sphere**: there is a relative
class `z ∈ H₄(Y^{(9)}, Y^{(9)}_0)` (the image of `ζ` with `∂ζ = [∂P_s] × [K]`) with
`∂₄ z = ι_* S(s)`. -/
theorem δMap_three_swept : ∃ z : stackRel 4,
    δMap 3 z = (hs (TopCat.ofHom toSub) 3).hom (sweep kClass actBB 2 sClass) := by
  let P := TopPair.ofSubset (X := TopCat.of (Disk μs × K)) SK
  let c₀ : HAbs (sphereIn μs × K) 3 := crossK kClass 2 bGen
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (P.singularHomologyδ AttHom.Rz 4 3 rfl).hom ζ =
      (hs (TopCat.ofHom eSph) 3).hom c₀ := by
    have hex := P.singularHomology_exact_subspace AttHom.Rz 4 3 rfl
    rw [ShortComplex.moduleCat_exact_iff_ker_sub_range] at hex
    exact hex (Subsingleton.elim (h := ModuleCat.subsingleton_of_isZero isZero_diskK) _ _)
  refine ⟨(relMap swY mapsTo_swY 4).hom ζ, ?_⟩
  have hnat := congrArg (fun φ ↦ φ.hom ζ)
    (TopPair.singularHomologyδ_naturality AttHom.Rz swPair 4 3 rfl)
  change (stackPair.singularHomologyδ AttHom.Rz 4 3 rfl).hom
    ((TopPair.singularHomologyMap swPair AttHom.Rz 4).hom ζ) = _
  refine hnat.symm.trans ?_
  change (hs (TopCat.ofHom swSnd) 3).hom
    ((P.singularHomologyδ AttHom.Rz 4 3 rfl).hom ζ) = _
  rw [hζ, hs_apply_comp, swSnd_eSph, ← hs_apply_comp, ← hs_apply_comp]
  change (hs (TopCat.ofHom toSub) 3).hom ((absMap actBB 3).hom
    ((absMap (prodId (T := K) sphLaw) (2 + 1)).hom (crossK kClass 2 bGen))) = _
  rw [crossK_naturality]
  rfl

/-- **`∂₄ ≠ 0`.** -/
theorem exists_δMap_three_ne_zero : ∃ z : stackRel 4, δMap 3 z ≠ 0 := by
  obtain ⟨z, hz⟩ := δMap_three_swept
  refine ⟨z, fun h0 => sweep_stackSphereClass_ne_zero (toSub_injective_three ?_)⟩
  exact (hz.symm.trans h0).trans (map_zero _).symm

/-- **Proposition `prop:sweep`, as used in the proof of `prop:Y9hom`**: the boundary homomorphism
`∂₄ : H₄(Y^{(9)}, Y^{(9)}_0) ≅ ℤ/6 → H₃(Y^{(9)}_0) ≅ ℤ/4` has image of order two. The proof is
elementary, not the manuscript's: `∂₄ ≠ 0` by the swept fibre (`exists_δMap_three_ne_zero`), and
the order of the image divides `gcd(6, 4) = 2`. -/
theorem rotationSweepOrderTwo : RotationSweepOrderTwo := by
  obtain ⟨e6⟩ := StackRel.stackRelFour
  obtain ⟨-, -, ⟨e3⟩, -⟩ := Y9zero_homology MarkLadder.s2WIdent
  have e4 : subH 3 ≃+ ZMod 4 := (subEquiv 3).symm.trans e3
  obtain ⟨z, hz⟩ := exists_δMap_three_ne_zero
  have h6 : Nat.card (δMap 3).range ∣ 6 := by
    have := (δMap 3).ker.card_eq_card_quotient_mul_card_addSubgroup
    rw [Nat.card_congr e6.toEquiv, Nat.card_zmod,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (δMap 3)).toEquiv] at this
    exact Dvd.intro _ this.symm
  have h4 : Nat.card (δMap 3).range ∣ 4 := by
    have := (δMap 3).range.card_addSubgroup_dvd_card
    rwa [Nat.card_congr e4.toEquiv, Nat.card_zmod] at this
  have h2 : Nat.card (δMap 3).range ∣ 2 := by
    have := Nat.dvd_gcd h6 h4
    norm_num at this
    exact this
  have hne : Nat.card (δMap 3).range ≠ 1 := by
    intro h1
    have hbot := AddSubgroup.eq_bot_of_card_eq _ h1
    have hm : δMap 3 z ∈ (δMap 3).range := ⟨z, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hm
    exact hz hm
  rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
  · exact absurd h hne
  · exact h

end SphericalRips.SweepLaw
