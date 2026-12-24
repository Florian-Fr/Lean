module

public import TopComb.AdditiveInvariant.RetractsOver.RetractGroup
public import TopComb.EulerCharacteristicBundles.BundleFormula
public import TopComb.BurnsideRingLie.InducedRetracts

/-!
# Euler characteristics of twisted fibres

Let `G` be a compact Lie group, `f : Z → X` a compact `G`-ENR over a `G`-space `X` and `α : G/K → X`
an object of the component category `π₀(G, X)`, with the group `N_α K` acting on
`Z(f, α) = Z^K ∩ f⁻¹(X^K_α)`. Let `θ : L → N_α K` be a continuous homomorphism from a compact Lie
group and `E` a compact `L`-ENR. The main result is the formula

`χ((E × Z(f, α))/L) = ∑_β χ_c(Z(β)/G) χ((E × (G/H_β)(β, α))/L)`

(`IsGENR.eulerChar_twistedOrbit`), the sum over the types `β : G/H_β → X` of the points of `Z`. In
particular the left hand side depends only on the class of `f` in the group `U(G; X)`
(`RetractClassGroupOver.eulerChar_twistedOrbit_congr`). For `L = N_α K` and a point `E` this is a
formula in the proof of T. tom Dieck, *Transformation Groups*, IV(1.16); the general case shows that
restriction and products are defined on the classes of arbitrary compact `G`-ENRs over `X`
(IV(1.34), Exercise 4).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped Pointwise

universe u

namespace TopComb

open Cech

/-! ### Bundles whose structure group acts through a quotient -/

section Kernel

variable {N V F : Type u} [Group N] [TopologicalSpace N] [CompactSpace N] [TopologicalSpace V]
  [CompactSpace V] [MulAction N V] [TopologicalSpace F] [CompactSpace F] [MulAction N F]

/-- The action of `N/H` on a space on which `H` acts trivially. -/
@[implicit_reducible]
def quotientActionOfTrivial (H : Subgroup N) [H.Normal] (V : Type*) [MulAction N V]
    (h : ∀ n ∈ H, ∀ v : V, n • v = v) : MulAction (N ⧸ H) V :=
  MulAction.compHom V (QuotientGroup.lift H (MulAction.toPermHom N V) fun n hn =>
    Equiv.ext (h n hn))

/-- **The Euler characteristic of an associated bundle**: let `H` be a closed normal subgroup of the
compact Lie group `N` which acts trivially on the compact `N`-ENRs `V` and `F`, and let `V₀ ⊆ V` be
a closed `N`-subspace which is an `N`-ENR and off which all isotropy groups are contained in `H`.
Then `χ((V × F)/N, (V₀ × F)/N) = χ(F) χ(V/N, V₀/N)`. -/
theorem IsGENR.eulerChar_orbit_prod_of_kernel (hN : TopologicalGroup.IsFiniteDimRealLieGroup N)
    {H : Subgroup N} [H.Normal] (hH : IsClosed (H : Set N)) (hV : IsGENR N V) (hF : IsGENR N F)
    (V₀ : SubMulAction N V) (hV₀ : IsClosed (V₀ : Set V)) (hV₀E : IsGENR N V₀)
    (hHV : ∀ n ∈ H, ∀ v : V, n • v = v) (hHF : ∀ n ∈ H, ∀ x : F, n • x = x)
    (hst : ∀ v ∉ V₀, ∀ n : N, n • v = v → n ∈ H) :
    eulerChar (orbitRel.Quotient N (V × F)) (Quotient.mk _ '' (Prod.fst ⁻¹' (V₀ : Set V))) =
      eulerChar F ∅ * eulerChar (orbitRel.Quotient N V) (Quotient.mk _ '' (V₀ : Set V)) := by
  have := hN.isTopologicalGroup
  have := hV.continuousSMul
  have := hF.continuousSMul
  have := hV.isENR.metrizableSpace
  have := hF.isENR.metrizableSpace
  have : T2Space (orbitRel.Quotient N V) := t2Space_orbitRel_quotient
  have : T2Space (orbitRel.Quotient N (V × F)) := t2Space_orbitRel_quotient
  have hW := isFiniteDimRealLieGroup_quotient hN hH
  let _ : MulAction (N ⧸ H) V := quotientActionOfTrivial H V hHV
  let _ : MulAction (N ⧸ H) F := quotientActionOfTrivial H F hHF
  have hinv : ∀ n : N, n • (V₀ : Set V) ⊆ V₀ := by
    rintro n _ ⟨v, hv, rfl⟩
    exact V₀.smul_mem n hv
  let V₁ : SubMulAction (N ⧸ H) V :=
    { carrier := V₀
      smul_mem' := fun w v hv => by
        induction w using QuotientGroup.induction_on with | H n => exact V₀.smul_mem n hv }
  have hq : Function.Surjective (QuotientGroup.mk' H) := QuotientGroup.mk'_surjective H
  have hV' : IsGENR (N ⧸ H) V := hV.of_quotientMap (φ := QuotientGroup.mk' H) (q := id) hN hW
    QuotientGroup.continuous_mk hq .id (fun _ _ => rfl) fun x y h => ⟨1, map_one _, by
      rw [one_smul]; exact h⟩
  have hF' : IsGENR (N ⧸ H) F := hF.of_quotientMap (φ := QuotientGroup.mk' H) (q := id) hN hW
    QuotientGroup.continuous_mk hq .id (fun _ _ => rfl) fun x y h => ⟨1, map_one _, by
      rw [one_smul]; exact h⟩
  have : CompactSpace V₀ := isCompact_iff_compactSpace.1 hV₀.isCompact
  have hV₁ : IsGENR (N ⧸ H) V₁ := IsGENR.of_quotientMap (Z := V₁) (φ := QuotientGroup.mk' H)
    (q := fun v : V₀ => (⟨v.1, v.2⟩ : V₁)) hN hW hV₀E QuotientGroup.continuous_mk hq .id
      (fun _ _ => rfl) fun x y h => ⟨1, map_one _, by
        rw [one_smul]; exact Subtype.ext (congrArg Subtype.val h)⟩
  let f : C(orbitRel.Quotient N (V × F), orbitRel.Quotient N V) :=
    ⟨Quotient.map Prod.fst (by
      rintro _ y ⟨n, rfl⟩
      exact ⟨n, rfl⟩), (continuous_quotient_mk'.comp continuous_fst).quotient_lift _⟩
  have hB : IsClosed (Quotient.mk (orbitRel N V) '' (V₀ : Set V)) := isClosed_image_mk hV₀ hinv
  have h := hV'.eulerChar_of_associatedBundle hW hF' V₁ hV₀ hV₁ (fun v hv w hw => by
      induction w using QuotientGroup.induction_on with | H n =>
      exact (QuotientGroup.eq_one_iff n).2 (hst v hv n hw)) f hB
    ⟨Quotient.mk _, continuous_quotient_mk'⟩ ⟨Quotient.mk _, continuous_quotient_mk'⟩
    (fun _ => rfl) (by
      ext v
      exact mk_mem_image_mk_iff hinv) (fun w v => by
      induction w using QuotientGroup.induction_on with | H n =>
      exact Quotient.sound ⟨n, rfl⟩) (fun w v => by
      induction w using QuotientGroup.induction_on with | H n =>
      exact Quotient.sound ⟨n, rfl⟩) (fun y _ => Quotient.exists_rep y)
    (fun x _ => Quotient.exists_rep x) (fun v _ v' h => by
      obtain ⟨n, hn⟩ : ∃ n : N, n • v = v' := Quotient.exact h
      exact ⟨((n⁻¹ : N) : N ⧸ H), by rw [← hn]; exact inv_smul_smul n v⟩) fun x _ x' h => by
      obtain ⟨n, hn⟩ : ∃ n : N, n • x = x' := Quotient.exact h
      exact ⟨((n⁻¹ : N) : N ⧸ H), by rw [← hn]; exact inv_smul_smul n x⟩
  rw [← h]
  congr 1
  ext q
  induction q using Quotient.inductionOn with | h x => ?_
  have hinv' : ∀ n : N, n • (Prod.fst ⁻¹' (V₀ : Set V) : Set (V × F)) ⊆ Prod.fst ⁻¹' V₀ := by
    rintro n _ ⟨x, hx, rfl⟩
    exact V₀.smul_mem n hx
  exact (mk_mem_image_mk_iff hinv').trans (mk_mem_image_mk_iff hinv).symm

end Kernel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}
  {Z : GSpaceCat.{u} G} {L : Type u} [Group L] [TopologicalSpace L]

/-! ### The spaces -/

/-- The space `Z(f, α)` with the action of `L` along a homomorphism `θ : L → N_α K`. -/
@[nolint unusedArguments]
def PulledFiber {α : OrbitComponent G X} (_θ : L →* α.stabilizer) (f : Z ⟶ X) : Type u :=
  α.fiber f

section Pulled

variable {α : OrbitComponent G X} (θ : L →* α.stabilizer) (f : Z ⟶ X)

instance : TopologicalSpace (PulledFiber θ f) := inferInstanceAs (TopologicalSpace (α.fiber f))

instance : MulAction L (PulledFiber θ f) := MulAction.compHom (α.fiber f) θ

/-- **The twisted fibre `(E × Z(f, α))/L`**. -/
abbrev TwistedOrbit (E : Type u) [MulAction L E] (f : Z ⟶ X) : Type u :=
  orbitRel.Quotient L (E × PulledFiber θ f)

variable {θ f} in
omit [TopologicalSpace L] in
/-- The underlying point of `Z` of a point of the twisted fibre. -/
theorem coe_pulledFiber_smul (l : L) (y : PulledFiber θ f) :
    ((show α.fiber f from l • y : α.fiber f) : Z) = (θ l : G) • ((show α.fiber f from y) : Z) :=
  rfl

variable [CompactSpace G] {E : Type u} [TopologicalSpace E] [MulAction L E]

/-- `Z(f, α)` is an `L`-ENR for a `G`-ENR `Z`. -/
theorem IsGENR.isGENR_pulledFiber (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hZ : IsGENR G Z) (hθ : Continuous θ) : IsGENR L (PulledFiber θ f) :=
  let _ : MulAction L (α.fiber f) := MulAction.compHom _ θ
  have h : IsGENR L (α.fiber f) :=
    (hZ.isGENR_fiber hG f α).of_monoidHom θ hθ fun _ _ => rfl
  h

variable [CompactSpace Z] [CompactSpace L] [CompactSpace E]

omit [CompactSpace G] [TopologicalSpace L] [CompactSpace L] in
/-- `Z(f, α)` is compact. -/
theorem compactSpace_pulledFiber (hZ : IsGENR G Z) : CompactSpace (PulledFiber θ f) :=
  compactSpace_fiber hZ f α

/-- `(E × Z(f, α))/L` is a compact ENR. -/
theorem IsGENR.isENR_twistedOrbit (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (hZ : IsGENR G Z) (hθ : Continuous θ)
    (hE : IsGENR L E) :
    IsENR (TwistedOrbit θ E f) ∧ CompactSpace (TwistedOrbit θ E f) := by
  have := compactSpace_pulledFiber θ f hZ
  exact ⟨(hE.prod hL (hZ.isGENR_pulledFiber θ f hG hθ)).isENR_orbitSpace hL, inferInstance⟩

end Pulled

/-! ### The fibre of the bundle over a stratum -/

section Coset

variable {α β : OrbitComponent G X} {x : X} (hx : x ∈ β.component) (θ : L →* α.stabilizer)

/-- The space `(G/H)(β, α) = G/H^K ∩ β⁻¹(X^K_α)` for `β : G/H → X`, `gH ↦ g x`, with the action of
`L` along `θ`. -/
abbrev PulledCoset : Type u := PulledFiber θ (cosetHom (β.component_subset hx))

/-- The right translation by an element of `N_β H` on `(G/H)(β, α)`. -/
def pulledTranslate (n : β.stabilizer) : PulledCoset hx θ → PulledCoset hx θ :=
  cosetFiberTranslate hx α n

/-- `L × N_β H` acts on `E × (G/H)(β, α)` by `(l, n) (e, gH) = (l e, θ(l) g n⁻¹ H)`. -/
@[implicit_reducible]
def biAction (E : Type u) [MulAction L E] :
    MulAction (L × β.stabilizer) (E × PulledCoset hx θ) where
  smul p q := (p.1 • q.1, p.1 • pulledTranslate hx θ p.2 q.2)
  one_smul q := Prod.ext (one_smul L q.1) (Subtype.ext (by
    change (θ 1 : G) • (stabilizerToQuotient β 1 • (q.2.1 : G ⧸ β.sub)) = q.2.1
    rw [map_one, map_one, one_smul]
    exact one_smul G _))
  mul_smul p p' q := Prod.ext (mul_smul p.1 p'.1 q.1) (Subtype.ext (by
    change (θ (p.1 * p'.1) : G) • (stabilizerToQuotient β (p.2 * p'.2) • (q.2.1 : G ⧸ β.sub)) =
      (θ p.1 : G) • (stabilizerToQuotient β p.2 • ((θ p'.1 : G) •
        (stabilizerToQuotient β p'.2 • (q.2.1 : G ⧸ β.sub))))
    rw [map_mul, map_mul, mul_smul, ← smul_comm (θ p'.1 : G), Subgroup.coe_mul, mul_smul]))

variable [CompactSpace G] [CompactSpace L] {E : Type u} [TopologicalSpace E] [CompactSpace E]
  [MulAction L E]

omit [CompactSpace E] in
/-- `E × (G/H)(β, α)` is a compact `(L × N_β H)`-ENR. -/
theorem isGENR_biAction (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (hθ : Continuous θ) (hE : IsGENR L E)
    [CompactSpace β.stabilizer] (hN : TopologicalGroup.IsFiniteDimRealLieGroup β.stabilizer) :
    letI := biAction hx θ E
    IsGENR (L × β.stabilizer) (E × PulledCoset hx θ) := by
  have := hG.t2Space
  have : IsClosed (β.sub : Set G) := β.isClosed_sub
  have hGN := isFiniteDimRealLieGroup_prod hG hN
  have hLN := isFiniteDimRealLieGroup_prod hL hN
  -- `G/H` with the action of `G × N_β H`
  let _ : MulAction (G × β.stabilizer) (G ⧸ β.sub) :=
    { smul := fun p q => p.1 • (stabilizerToQuotient β p.2 • q)
      one_smul := fun q => by
        change (1 : G) • (stabilizerToQuotient β 1 • q) = q
        rw [map_one, one_smul, one_smul]
      mul_smul := fun p p' q => by
        change (p.1 * p'.1) • (stabilizerToQuotient β (p.2 * p'.2) • q) =
          p.1 • (stabilizerToQuotient β p.2 • (p'.1 • (stabilizerToQuotient β p'.2 • q)))
        rw [map_mul, mul_smul, mul_smul, smul_comm p'.1 (stabilizerToQuotient β p.2)] }
  have hsm : ∀ (p : G × β.stabilizer) (q : G ⧸ β.sub),
    p • q = p.1 • (stabilizerToQuotient β p.2 • q) := fun _ _ => rfl
  have : ContinuousSMul (G × β.stabilizer) (G ⧸ β.sub) := ⟨by
    have h₁ : Continuous fun p : (G × β.stabilizer) × (G ⧸ β.sub) =>
        stabilizerToQuotient β p.1.2 • p.2 :=
      ((continuous_stabilizerToQuotient β).comp (continuous_snd.comp continuous_fst)).smul
        continuous_snd
    exact (continuous_fst.comp continuous_fst).smul h₁⟩
  have : IsPretransitive (G × β.stabilizer) (G ⧸ β.sub) := ⟨fun a b => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G a b
    exact ⟨(g, 1), by rw [hsm, map_one, one_smul]; exact hg⟩⟩
  have h₁ : IsGENR (G × β.stabilizer) (G ⧸ β.sub) := isGENR_of_isPretransitive hGN
  let M : Subgroup (G × β.stabilizer) := α.sub.prod ⊥
  let j : L × β.stabilizer →* Subgroup.normalizer (M : Set (G × β.stabilizer)) :=
    ((α.stabilizer.subtype.comp θ).prodMap (MonoidHom.id β.stabilizer)).codRestrict _ fun p => by
      rw [Subgroup.mem_normalizer_iff]
      intro m
      have h := (Subgroup.mem_normalizer_iff.1 (θ p.1).2.1 m.1)
      refine and_congr h ?_
      change m.2 = 1 ↔ p.2 * m.2 * p.2⁻¹ = 1
      rw [conj_eq_one_iff]
  have hj : Continuous j := Continuous.subtype_mk
    ((continuous_subtype_val.comp (hθ.comp continuous_fst)).prodMk continuous_snd) _
  let _ : MulAction (L × β.stabilizer) (fixedSubMulAction M (G ⧸ β.sub)) :=
    MulAction.compHom _ j
  have h₂ : IsGENR (L × β.stabilizer) (fixedSubMulAction M (G ⧸ β.sub)) :=
    (h₁.fixedPoints M).of_monoidHom j hj fun _ _ => rfl
  have hfix : ∀ q : G ⧸ β.sub, (∀ m ∈ M, m • q = q) ↔ q ∈ fixedSet α.sub (G ⧸ β.sub) := by
    intro q
    constructor
    · intro h k hk
      have := h (k, 1) ⟨hk, rfl⟩
      rwa [hsm, map_one, one_smul] at this
    · rintro h ⟨k, n⟩ ⟨hk, hn⟩
      obtain rfl : n = 1 := hn
      rw [hsm, map_one, one_smul]
      exact h k hk
  -- the open and closed part
  have hcl := isClopen_fiber (Z := cosetSpace β.sub)
    (CompactGENR.orbit hG β.sub β.isClosed_sub).isGENR (cosetHom (β.component_subset hx)) α
  let i : fixedSubMulAction M (G ⧸ β.sub) → fixedSubMulAction α.sub (G ⧸ β.sub) := fun q =>
    ⟨q, (hfix q).1 q.2⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  let S : SubMulAction (L × β.stabilizer) (fixedSubMulAction M (G ⧸ β.sub)) :=
    { carrier := {q | (q : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hx))}
      smul_mem' := fun p q hq => (θ p.1 • cosetFiberTranslate hx α p.2 ⟨q, hq⟩).2 }
  have h₃ : IsGENR (L × β.stabilizer) S := h₂.of_isOpen hLN S (hcl.isOpen.preimage hi)
  let _ : MulAction (L × β.stabilizer) E := MulAction.compHom E (MonoidHom.fst L β.stabilizer)
  have h₄ : IsGENR (L × β.stabilizer) E :=
    hE.of_monoidHom (MonoidHom.fst L β.stabilizer) continuous_fst fun _ _ => rfl
  have h₅ := h₄.prod hLN h₃
  let e : E × S ≃ₜ E × PulledCoset hx θ := (Homeomorph.refl E).prodCongr
    { toFun := fun q => (⟨q.1.1, q.2⟩ : α.fiber (cosetHom (β.component_subset hx)))
      invFun := fun q => ⟨⟨q.1, (hfix _).2 q.2.1⟩, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let _ := biAction hx θ E
  exact h₅.of_homeomorph e fun _ _ => rfl

/-- **The action of `N_β H` on `(E × (G/H)(β, α))/L`** by right translations. -/
@[implicit_reducible]
def twistedCosetAction (E : Type u) [MulAction L E] :
    MulAction β.stabilizer (TwistedOrbit θ E (cosetHom (β.component_subset hx))) where
  smul n := Quotient.map (fun q => (q.1, pulledTranslate hx θ n q.2)) (by
    rintro _ q ⟨l, rfl⟩
    exact ⟨l, Prod.ext rfl (Subtype.ext
      (smul_comm (θ l : G) (stabilizerToQuotient β n) (q.2.1 : G ⧸ β.sub)))⟩)
  one_smul e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext (by
      change stabilizerToQuotient β 1 • (q.2.1 : G ⧸ β.sub) = q.2.1
      rw [map_one, one_smul])))
  mul_smul n m e := by
    induction e using Quotient.inductionOn with | h q => ?_
    exact congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext (by
      change stabilizerToQuotient β (n * m) • (q.2.1 : G ⧸ β.sub) =
        stabilizerToQuotient β n • stabilizerToQuotient β m • (q.2.1 : G ⧸ β.sub)
      rw [map_mul, mul_smul])))

omit [CompactSpace E] in
/-- `(E × (G/H)(β, α))/L` is a compact `N_β H`-ENR. -/
theorem isGENR_twistedCoset (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (hθ : Continuous θ) (hE : IsGENR L E)
    [CompactSpace β.stabilizer] (hN : TopologicalGroup.IsFiniteDimRealLieGroup β.stabilizer) :
    letI := twistedCosetAction hx θ E
    IsGENR β.stabilizer (TwistedOrbit θ E (cosetHom (β.component_subset hx))) := by
  let _ := biAction hx θ E
  let _ := twistedCosetAction hx θ E
  have h := isGENR_biAction hx θ hG hL hθ hE hN
  have : CompactSpace (PulledCoset hx θ) := compactSpace_pulledFiber θ _
    (CompactGENR.orbit hG β.sub β.isClosed_sub).isGENR
  refine h.of_quotientMap (φ := MonoidHom.snd L β.stabilizer)
    (q := Quotient.mk (orbitRel L (E × PulledCoset hx θ))) (isFiniteDimRealLieGroup_prod hL hN) hN
    continuous_snd Prod.snd_surjective isQuotientMap_quotient_mk' (fun p q => ?_) fun q q' hq => ?_
  · refine Quotient.sound ⟨p.1, rfl⟩
  · obtain ⟨l, hl⟩ : ∃ l : L, l • q' = q := Quotient.exact hq
    refine ⟨(l⁻¹, 1), rfl, ?_⟩
    rw [← hl]
    refine Prod.ext (inv_smul_smul l q'.1) (Subtype.ext ?_)
    change (θ l⁻¹ : G) • (stabilizerToQuotient β 1 • ((θ l : G) • (q'.2.1 : G ⧸ β.sub))) = q'.2.1
    rw [map_one, one_smul, map_inv]
    exact inv_smul_smul (θ l : G) _

/-! ### The bundle over a stratum -/

variable {f : Z ⟶ X}

/-- The map `Z(f, β) × (E × (G/H)(β, α)) → E × Z(f, α)`, `(z, (e, gH)) ↦ (e, g z)`. -/
def twistedCosetPoint (f : Z ⟶ X) (z : β.fiber f) (q : E × PulledCoset hx θ) :
    E × PulledFiber θ f :=
  (q.1, ⟨cosetSMul (q.2.1 : G ⧸ β.sub) (⟨z, z.2.1⟩ : fixedSubMulAction β.sub Z), by
    obtain ⟨e, q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨h₁, h₂⟩ := smul_mem_component_of_mem_fiber hx hq z.2.2
    refine ⟨smul_mem_fixedSet h₁ z.2.1, ?_⟩
    change f.toFun (g • (z : Z)) ∈ _
    rw [f.map_smul]
    exact h₂⟩)

/-- **The map `Z(f, β) × (E × (G/H)(β, α))/L → (E × Z(f, α))/L`**, `(z, [e, gH]) ↦ [e, g z]`. -/
def fibreCosetMap (f : Z ⟶ X)
    (p : β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx))) : TwistedOrbit θ E f :=
  Quotient.map (twistedCosetPoint hx θ f p.1) (by
    rintro _ q ⟨l, rfl⟩
    exact ⟨l, Prod.ext rfl (Subtype.ext (cosetSMul_smul (θ l : G) (q.2.1 : G ⧸ β.sub) _).symm)⟩) p.2

omit [CompactSpace G] [CompactSpace L] [TopologicalSpace L] [TopologicalSpace E]
  [CompactSpace E] in
/-- The map is constant on the orbits of `N_β H`. -/
theorem fibreCosetMap_smul (f : Z ⟶ X) (n : β.stabilizer)
    (p : β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx))) :
    letI := twistedCosetAction hx θ E
    fibreCosetMap hx θ f (n • p) = fibreCosetMap hx θ f p := by
  obtain ⟨z, q⟩ := p
  induction q using Quotient.inductionOn with | h q => ?_
  exact congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext (cosetSMul_smul_smul
    (stabilizerToQuotient β n) (q.2.1 : G ⧸ β.sub) (⟨z, z.2.1⟩ : fixedSubMulAction β.sub Z))))

omit [CompactSpace G] [CompactSpace L] [CompactSpace E] in
/-- The map is continuous. -/
theorem continuous_fibreCosetMap (hθ : Continuous θ) (hE : ContinuousSMul L E) (f : Z ⟶ X) :
    Continuous (fibreCosetMap hx θ f : β.fiber f × TwistedOrbit θ E _ → _) := by
  have : ContinuousSMul L (E × PulledCoset hx θ) := by
    have : ContinuousSMul L (PulledCoset hx θ) := ⟨by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_subtype_val.comp (hθ.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd) :
          Continuous fun p : L × PulledCoset hx θ => (θ p.1 : G) • (p.2.1 : G ⧸ β.sub))⟩
    infer_instance
  have hq : IsOpenQuotientMap (Prod.map (id : β.fiber f → β.fiber f)
      (Quotient.mk (orbitRel L (E × PulledCoset hx θ)))) :=
    IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk
  refine hq.isQuotientMap.continuous_iff.2 (continuous_quotient_mk'.comp ?_)
  refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
  have h₁ : Continuous fun p : β.fiber f × (E × PulledCoset hx θ) => (p.2.2.1 : G ⧸ β.sub) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have h₂ : Continuous fun p : β.fiber f × (E × PulledCoset hx θ) =>
      (⟨p.1, p.1.2.1⟩ : fixedSubMulAction β.sub Z) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  exact continuous_cosetSMul.comp (h₁.prodMk h₂)

variable [T2Space Z]

omit [CompactSpace G] [CompactSpace L] [TopologicalSpace L] [TopologicalSpace E]
  [CompactSpace E] in
/-- Every point `[e, y]` with `y` of type `β` belongs to the image. -/
theorem exists_fibreCosetMap_eq (f : Z ⟶ X) (e : E) (y : α.fiber f)
    (hy : pointComponentClass f (y : Z) = .mk β) :
    ∃ p, fibreCosetMap hx θ f p = Quotient.mk _ (e, (y : PulledFiber θ f)) := by
  obtain ⟨g, hg, hst⟩ := exists_smul_mem_fiber hy
  have h₁ : ∀ k ∈ α.sub, g⁻¹⁻¹ * k * g⁻¹ ∈ β.sub := fun k hk => by
    rw [← hst, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, inv_smul_smul, y.2.1 k hk]
  have hq : ((g⁻¹ : G) : G ⧸ β.sub) ∈ α.fiber (cosetHom (β.component_subset hx)) := by
    refine ⟨fun k hk => ?_, ?_⟩
    · change ((k * g⁻¹ : G) : G ⧸ β.sub) = ((g⁻¹ : G) : G ⧸ β.sub)
      refine (QuotientGroup.eq.2 ?_).symm
      simpa [mul_assoc] using h₁ k hk
    · change g⁻¹ • x ∈ α.component
      have h₂ : g⁻¹ • f.toFun (g • (y : Z)) ∈ α.component := by
        rw [f.map_smul, inv_smul_smul]
        exact y.2.2
      exact (OrbitComponent.mem_component_iff_joinedIn h₂).2
        (((OrbitComponent.mem_component_iff_joinedIn hg.2).1 hx).smul_fixedSet h₁)
  exact ⟨(⟨_, hg⟩, Quotient.mk _ (e, ⟨_, hq⟩)),
    congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext (inv_smul_smul g (y : Z))))⟩

omit [CompactSpace L] [TopologicalSpace L] [TopologicalSpace E] [CompactSpace E] [T2Space Z] in
/-- Over the points of type `β` the fibres of the map are the orbits of `N_β H`. -/
theorem fibreCosetMap_injective (f : Z ⟶ X)
    {p p' : β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx))}
    (h : fibreCosetMap hx θ f p = fibreCosetMap hx θ f p') (hp' : p'.1 ∉ strictFiber β f) :
    letI := twistedCosetAction hx θ E
    ∃ n : β.stabilizer, n • p' = p := by
  obtain ⟨z, q⟩ := p
  obtain ⟨z', q'⟩ := p'
  induction q using Quotient.inductionOn with | h q => ?_
  induction q' using Quotient.inductionOn with | h q' => ?_
  obtain ⟨e, q, hq⟩ := q
  obtain ⟨e', q', hq'⟩ := q'
  induction q using QuotientGroup.induction_on with | H g => ?_
  induction q' using QuotientGroup.induction_on with | H g' => ?_
  have hst : stabilizer G (z' : Z) = β.sub := not_not.1 hp'
  obtain ⟨l, hl⟩ : ∃ l : L, l • twistedCosetPoint hx θ f z' (e', ⟨_, hq'⟩) =
    twistedCosetPoint hx θ f z (e, ⟨_, hq⟩) := Quotient.exact h
  have hle : l • e' = e := congrArg Prod.fst hl
  have hmz : (θ l : G) • g' • (z' : Z) = g • (z : Z) :=
    congrArg (fun p : E × PulledFiber θ f => (p.2.1 : Z)) hl
  have hgz : (g⁻¹ * (θ l : G) * g') • (z' : Z) = z := by
    rw [mul_smul, mul_smul, hmz, inv_smul_smul]
  have hN : g⁻¹ * (θ l : G) * g' ∈ Subgroup.normalizer (β.sub : Set G) := by
    refine inv_mem_iff.1 ((mem_normalizer_iff_forall_conj_mem β.isClosed_sub).2 fun k hk => ?_)
    rw [← hst, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul, hgz, z.2.1 k hk, inv_smul_eq_iff,
      hgz]
  have hS : g⁻¹ * (θ l : G) * g' ∈ β.stabilizer :=
    OrbitComponent.mem_stabilizer_of_mem hN z'.2.2 (by
      rw [← f.map_smul, hgz]
      exact z.2.2)
  refine ⟨⟨_, hS⟩, Prod.ext (Subtype.ext hgz) (Quotient.sound ⟨l⁻¹, Prod.ext ?_
    (Subtype.ext ?_)⟩)⟩
  · change l⁻¹ • e = e'
    rw [← hle, inv_smul_smul]
  · change (θ l⁻¹ : G) • ((g : G) : G ⧸ β.sub) =
      ((g' * (g⁻¹ * (θ l : G) * g')⁻¹ : G) : G ⧸ β.sub)
    rw [map_inv]
    change (((θ l : G)⁻¹ * g : G) : G ⧸ β.sub) = _
    congr 1
    group

/-- **The Euler characteristic of the bundle over a stratum**: the pair consisting of
`(Z(f, β) × F)/N_β H` for `F = (E × (G/H)(β, α))/L` and the part over the points of larger type is
of finite type, and its Euler characteristic is `χ(F) χ_c(Z(β)/G)`. -/
theorem IsGENR.eulerChar_twisted_stratum [CompactSpace Z]
    (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) (hθ : Continuous θ) (hZ : IsGENR G Z)
    (hE : IsGENR L E) (f : Z ⟶ X) :
    letI := twistedCosetAction hx θ E
    CohomologyFG (orbitRel.Quotient β.stabilizer
        (β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx))))
      (Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f)))) intCoeff.{u} ∧
    Cech.eulerChar (orbitRel.Quotient β.stabilizer
        (β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx))))
        (Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f)))) =
      Cech.eulerChar (TwistedOrbit θ E (cosetHom (β.component_subset hx))) ∅ *
        componentEulerChar β f := by
  let _ := twistedCosetAction hx θ E
  rcases isEmpty_or_nonempty (β.fiber f) with hV | hne
  · have h₁ : IsEmpty (orbitRel.Quotient β.stabilizer
        (β.fiber f × TwistedOrbit θ E (cosetHom (β.component_subset hx)))) :=
      ⟨fun q => hV.false (Quotient.exists_rep q).choose.1⟩
    have h₂ : IsEmpty (FiberOrbit β f) :=
      ⟨fun q => hV.false (FiberOrbit.mk_surjective q).choose⟩
    exact ⟨cohomologyFG_of_isEmpty _ _, by
      rw [componentEulerChar, eulerChar_of_isEmpty (X := FiberOrbit β f), mul_zero]
      exact eulerChar_of_isEmpty _ _⟩
  have hNc := isClosed_stabilizer_of_nonempty_fiber hZ f hne
  have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
  have : CompactSpace β.stabilizer := isCompact_iff_compactSpace.1 hNc.isCompact
  have : CompactSpace (β.fiber f) := compactSpace_fiber hZ f β
  have hV := hZ.isGENR_fiber hG f β
  obtain ⟨hV₀c, hV₀⟩ := hZ.isClosed_and_isGENR_strictFiber hG β f
  have hO := (CompactGENR.orbit hG β.sub β.isClosed_sub).isGENR
  have : CompactSpace (PulledCoset hx θ) := compactSpace_pulledFiber θ _ hO
  have hF := isGENR_twistedCoset hx θ hG hL hθ hE hN
  have hnorm : (β.sub.subgroupOf β.stabilizer).Normal := ⟨fun k hk n =>
    ((Subgroup.mem_normalizer_iff.1 n.2.1) k).1 hk⟩
  refine ⟨(hV.prod hN hF).cohomologyFG_orbit_pair hN (prodSubMulAction (strictFiber β f) _)
    (hV₀c.preimage continuous_fst) (hV₀.isGENR_prodSubMulAction hN hF), ?_⟩
  refine IsGENR.eulerChar_orbit_prod_of_kernel hN (H := β.sub.subgroupOf β.stabilizer)
    (β.isClosed_sub.preimage continuous_subtype_val) hV hF (strictFiber β f) hV₀c hV₀
    (fun n hn v => Subtype.ext (v.2.1 n hn)) (fun n hn q => ?_) fun v hv n hn => ?_
  · induction q using Quotient.inductionOn with | h q => ?_
    refine congrArg (Quotient.mk _) (Prod.ext rfl (Subtype.ext ?_))
    change stabilizerToQuotient β n • (q.2.1 : G ⧸ β.sub) = q.2.1
    rw [stabilizerToQuotient_eq_one hn, one_smul]
  · exact (not_not.1 hv : stabilizer G (v : Z) = β.sub).le
      (mem_stabilizer_iff.2 (congrArg Subtype.val hn))

end Coset

/-! ### The sum over the types -/

section Sum

variable {α : OrbitComponent G X} (θ : L →* α.stabilizer) (E : Type u) [MulAction L E]

/-- The part of `(E × Z(f, α))/L` of the points `[e, z]` such that the type of `z` belongs to `S`.
-/
def twistedTypeIn (f : Z ⟶ X) [T2Space Z] (S : Set (ComponentClass G X)) :
    Set (TwistedOrbit θ E f) :=
  {q | ∃ (e : E) (y : α.fiber f), Quotient.mk _ (e, (y : PulledFiber θ f)) = q ∧
    pointComponentClass f (y : Z) ∈ S}

variable {θ E} in
omit [TopologicalSpace L] in
/-- `[e, y]` belongs to `twistedTypeIn θ E f S` if and only if the type of `y` belongs to `S`. -/
theorem mk_mem_twistedTypeIn [T2Space Z] {f : Z ⟶ X} {S : Set (ComponentClass G X)} {e : E}
    {y : α.fiber f} : (Quotient.mk _ (e, (y : PulledFiber θ f)) : TwistedOrbit θ E f) ∈
      twistedTypeIn θ E f S ↔ pointComponentClass f (y : Z) ∈ S := by
  constructor
  · rintro ⟨e', y', h, hy'⟩
    obtain ⟨l, hl⟩ : ∃ l : L, l • ((e, y) : E × PulledFiber θ f) = (e', y') :=
      Quotient.exact h
    have hly : (θ l : G) • (y : Z) = y' := congrArg (fun p : E × PulledFiber θ f => (p.2.1 : Z)) hl
    rwa [← hly, pointComponentClass_smul] at hy'
  · exact fun h => ⟨e, y, rfl, h⟩

variable [TopologicalSpace E]

/-- **The Euler characteristic `χ((E × (G/H)(β, α))/L)`** for a class `c` of objects
`β : G/H → X`. -/
def twistedNumber (c : ComponentClass G X) : ℤ :=
  Cech.eulerChar (TwistedOrbit θ E (cosetHom (c.out.component_subset c.basePoint_mem))) ∅

variable [CompactSpace G] [CompactSpace L] [CompactSpace E] [CompactSpace Z] [T2Space Z]
  (hG : TopologicalGroup.IsFiniteDimRealLieGroup G)
  (hL : TopologicalGroup.IsFiniteDimRealLieGroup L)
include hG hL

/-- **The contribution of one type.** Let `S` be a set of types which contains all types `≥ c` of
points of `Z`, and suppose that the part of `(E × Z(f, α))/L` with types in `S` different from `c`
is closed. Then the part with types in `S` is closed, and the Euler characteristic of this pair is
`χ_c(Z(β)/G) χ((E × (G/H)(β, α))/L)`, where `β : G/H → X` is of class `c`. -/
theorem IsGENR.eulerChar_twistedTypeIn_pair (hθ : Continuous θ) (hZ : IsGENR G Z)
    (hE : IsGENR L E) (f : Z ⟶ X) {S : Set (ComponentClass G X)} {c : ComponentClass G X}
    (hS : ∀ z : Z, c ≤ pointComponentClass f z → pointComponentClass f z ∈ S)
    (hT'c : IsClosed (twistedTypeIn θ E f (S \ {c}))) :
    IsClosed (twistedTypeIn θ E f S) ∧
      CohomologyFG ↥(twistedTypeIn θ E f S)
        (Subtype.val ⁻¹' twistedTypeIn θ E f (S \ {c})) intCoeff.{u} ∧
      Cech.eulerChar ↥(twistedTypeIn θ E f S) (Subtype.val ⁻¹' twistedTypeIn θ E f (S \ {c})) =
        componentEulerChar c.out f * twistedNumber θ E c := by
  obtain ⟨hTE, _⟩ := hZ.isENR_twistedOrbit θ f hG hL hθ hE
  have := hTE.metrizableSpace
  have := hE.continuousSMul
  set T := twistedTypeIn θ E f S with hT
  set T' := twistedTypeIn θ E f (S \ {c}) with hT'
  set β := c.out with hβ
  have hc : ComponentClass.mk β = c := ComponentClass.mk_out c
  let _ := twistedCosetAction c.basePoint_mem θ E
  let F := TwistedOrbit θ E (cosetHom (β.component_subset c.basePoint_mem))
  have hO := (CompactGENR.orbit hG β.sub β.isClosed_sub).isGENR
  have : CompactSpace (PulledCoset c.basePoint_mem θ) := compactSpace_pulledFiber θ _ hO
  have : CompactSpace F := inferInstance
  let Q := orbitRel.Quotient β.stabilizer (β.fiber f × F)
  have : CompactSpace (β.fiber f) := compactSpace_fiber hZ f β
  have : CompactSpace Q := inferInstance
  have : T2Space Q := by
    rcases isEmpty_or_nonempty (β.fiber f) with hV | hne
    · have : IsEmpty Q := ⟨fun q => hV.false (Quotient.exists_rep q).choose.1⟩
      infer_instance
    · have hNc := isClosed_stabilizer_of_nonempty_fiber hZ f hne
      have hN := isFiniteDimRealLieGroup_subgroup_of_isClosed hG _ hNc
      have : CompactSpace β.stabilizer := isCompact_iff_compactSpace.1 hNc.isCompact
      have h := (hZ.isGENR_fiber hG f β).prod hN
        (isGENR_twistedCoset c.basePoint_mem θ hG hL hθ hE hN)
      have := (h.isENR_orbitSpace hN).metrizableSpace
      infer_instance
  let φ : Q → TwistedOrbit θ E f := Quotient.lift (fibreCosetMap c.basePoint_mem θ f) (by
    rintro _ p ⟨m, rfl⟩
    exact fibreCosetMap_smul c.basePoint_mem θ f m p)
  have hφ : Continuous φ :=
    (continuous_fibreCosetMap c.basePoint_mem θ hθ inferInstance f).quotient_lift _
  -- the types of the points in the image
  have htype : ∀ p : β.fiber f × F, ∀ R : Set (ComponentClass G X),
      φ (Quotient.mk _ p) ∈ twistedTypeIn θ E f R ↔ pointComponentClass f (p.1 : Z) ∈ R := by
    rintro ⟨z, q⟩ R
    induction q using Quotient.inductionOn with | h q => ?_
    obtain ⟨e, q, hq⟩ := q
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine mk_mem_twistedTypeIn.trans ?_
    change pointComponentClass f (g • (z : Z)) ∈ R ↔ _
    rw [pointComponentClass_smul]
  have hmem : ∀ p : β.fiber f × F, φ (Quotient.mk _ p) ∈ T :=
    fun p => (htype p _).2 (hS p.1 (hc.symm.le.trans (mk_le_pointComponentClass p.1.2)))
  have hTT' : T' ⊆ T := by
    rintro _ ⟨e, y, rfl, hy⟩
    exact ⟨e, y, rfl, hy.1⟩
  have hcov : ∀ q ∈ T, q ∈ range φ ∨ q ∈ T' := by
    rintro _ ⟨e, y, rfl, hy⟩
    by_cases hyc : pointComponentClass f (y : Z) = c
    · obtain ⟨p, hp⟩ := exists_fibreCosetMap_eq c.basePoint_mem θ f e y (hyc.trans hc.symm)
      exact Or.inl ⟨Quotient.mk _ p, hp⟩
    · exact Or.inr ⟨e, y, rfl, ⟨hy, hyc⟩⟩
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
      Set (β.fiber f × F)) ⊆ Prod.fst ⁻¹' (strictFiber β f : Set _) := by
    rintro m _ ⟨v, hv, rfl⟩
    exact (strictFiber β f).smul_mem m hv
  have hpre : ψ ⁻¹' (Subtype.val ⁻¹' T') =
      Quotient.mk _ '' (Prod.fst ⁻¹' (strictFiber β f : Set (β.fiber f))) := by
    ext q
    induction q using Quotient.inductionOn with | h p => ?_
    refine (htype p _).trans (Iff.trans ?_ (mk_mem_image_mk_iff hinv).symm)
    have h₁ := (htype p _).1 (hmem p)
    refine (and_iff_right h₁).trans (not_congr ?_)
    rw [mem_singleton_iff, ← pointComponentClass_eq_mk_iff p.1.2, hc]
  have hψcov : range ψ ∪ Subtype.val ⁻¹' T' = univ := by
    refine eq_univ_of_forall fun q => (hcov q q.2).imp ?_ id
    rintro ⟨p, hp⟩
    exact ⟨p, Subtype.ext hp⟩
  have hψinj : InjOn ψ (ψ ⁻¹' (Subtype.val ⁻¹' T'))ᶜ := by
    rw [hpre]
    intro a _ b hb hab
    induction a using Quotient.inductionOn with | h p => ?_
    induction b using Quotient.inductionOn with | h p' => ?_
    exact Quotient.sound (fibreCosetMap_injective c.basePoint_mem θ f (congrArg Subtype.val hab)
      fun h => hb ⟨p', h, rfl⟩)
  obtain ⟨h₁, h₂⟩ := hZ.eulerChar_twisted_stratum c.basePoint_mem θ hG hL hθ hE f
  have h₃ := eulerChar_eq_of_relHomeomorph hψ hAc hψcov hψinj
  have h₄ := cohomologyFG_iff_of_relHomeomorph hψ hAc hψcov hψinj
  rw [hpre] at h₃ h₄
  exact ⟨hTc, h₄.1 h₁, by rw [← h₃, h₂, mul_comm]; rfl⟩

/-- The Euler characteristic of the part of `(E × Z(f, α))/L` with types in a finite upward closed
set `R` of types of `Z`, as a sum over `R`. -/
theorem IsGENR.eulerChar_twistedTypeIn (hθ : Continuous θ) (hZ : IsGENR G Z)
    (hE : IsGENR L E) (f : Z ⟶ X) (n : ℕ) (R : Finset (ComponentClass G X)) (hcard : R.card = n)
    (hR : ∀ z z' : Z, pointComponentClass f z ∈ R →
      pointComponentClass f z ≤ pointComponentClass f z' → pointComponentClass f z' ∈ R)
    (hRr : (R : Set (ComponentClass G X)) ⊆ range (pointComponentClass f)) :
    IsClosed (twistedTypeIn θ E f R) ∧ CohomologyFG ↥(twistedTypeIn θ E f R) ∅ intCoeff.{u} ∧
      Cech.eulerChar ↥(twistedTypeIn θ E f R) ∅ =
        ∑ c ∈ R, componentEulerChar c.out f * twistedNumber θ E c := by
  classical
  obtain ⟨hTE, _⟩ := hZ.isENR_twistedOrbit θ f hG hL hθ hE
  have := hTE.metrizableSpace
  induction n generalizing R with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hcard
    have h₀ : twistedTypeIn θ E f ((∅ : Finset (ComponentClass G X)) : Set _) = ∅ :=
      eq_empty_of_forall_notMem fun q ⟨_, _, _, h⟩ => Finset.notMem_empty _ h
    have : IsEmpty ↥(twistedTypeIn θ E f ((∅ : Finset (ComponentClass G X)) : Set _)) := by
      rw [h₀]
      infer_instance
    exact ⟨by rw [h₀]; exact isClosed_empty, cohomologyFG_of_isEmpty _ _, by
      rw [eulerChar_of_isEmpty, Finset.sum_empty]⟩
  | succ n ih =>
    obtain ⟨c, hcR, hmin⟩ := R.exists_minimal (Finset.card_pos.1 (by omega))
    have hR' : ∀ z z' : Z, pointComponentClass f z ∈ R.erase c →
        pointComponentClass f z ≤ pointComponentClass f z' →
          pointComponentClass f z' ∈ R.erase c := by
      intro z z' hz hzz'
      obtain ⟨hne, hzR⟩ := Finset.mem_erase.1 hz
      refine Finset.mem_erase.2 ⟨fun h => hne ?_, hR z z' hzR hzz'⟩
      have h₁ : pointComponentClass f z ≤ c := h ▸ hzz'
      exact ComponentClass.le_antisymm' h₁ (hmin hzR h₁)
    obtain ⟨ihc, ihf, ihχ⟩ := ih (R.erase c) (by rw [Finset.card_erase_of_mem hcR]; omega) hR'
      fun a ha => hRr (Finset.mem_of_mem_erase ha)
    set T := twistedTypeIn θ E f (R : Set (ComponentClass G X)) with hT
    set T' := twistedTypeIn θ E f ((R.erase c : Finset (ComponentClass G X)) : Set _) with hT'
    have hcoe : ((R.erase c : Finset (ComponentClass G X)) : Set _) = (R : Set _) \ {c} :=
      Finset.coe_erase c R
    obtain ⟨z₀, hz₀⟩ := hRr hcR
    obtain ⟨hTc, h₁, h₂⟩ := hZ.eulerChar_twistedTypeIn_pair θ E hG hL hθ hE f (S := R) (c := c)
      (fun z hz => hR z₀ z (hz₀ ▸ hcR) (hz₀ ▸ hz)) (hcoe ▸ ihc)
    rw [← hcoe] at h₁ h₂
    have hTT' : T' ⊆ T := by
      rintro _ ⟨e, y, rfl, hy⟩
      exact ⟨e, y, rfl, Finset.mem_of_mem_erase hy⟩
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
      ihχ, ← Finset.add_sum_erase _ _ hcR]

/-- **The Euler characteristic of a twisted fibre as a sum over the types**: for a compact `G`-ENR
`Z` over `X`, an object `α : G/K → X`, a continuous homomorphism `θ : L → N_α K` and a compact
`L`-ENR `E`, `χ((E × Z(f, α))/L) = ∑_β χ_c(Z(β)/G) χ((E × (G/H_β)(β, α))/L)`. -/
theorem IsGENR.eulerChar_twistedOrbit (hθ : Continuous θ) (hZ : IsGENR G Z) (hE : IsGENR L E)
    (f : Z ⟶ X) :
    Cech.eulerChar (TwistedOrbit θ E f) ∅ =
      ∑ c ∈ (hZ.finite_range_pointComponentClass hG f).toFinset,
        componentEulerChar c.out f * twistedNumber θ E c := by
  have hT : ∀ z : Z, pointComponentClass f z ∈
      (hZ.finite_range_pointComponentClass hG f).toFinset := fun z =>
    (Set.Finite.mem_toFinset _).2 (mem_range_self z)
  rw [← (hZ.eulerChar_twistedTypeIn θ E hG hL hθ hE f _ _ rfl (fun _ z' _ _ => hT z')
    (by simp)).2.2]
  refine eulerChar_eq_of_homeomorph ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr
    (eq_univ_of_forall fun q => ?_).symm)) rfl
  obtain ⟨⟨e, y⟩, rfl⟩ := Quotient.exists_rep q
  exact ⟨e, y, rfl, hT _⟩

end Sum

/-! ### The dependence on the class -/

namespace RetractClassGroupOver

variable [CompactSpace G] [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)] [T2Space G]
  [FiniteFixedOrbits G]

/-- The numbers `χ_c(Z(β)/G)` are the coordinates of the class `[f]` with respect to the basis of
the classes `[β]`. -/
theorem basis_repr_of (Z : CompactGENROver X) (c : ComponentClass G X) :
    (basis X).repr (of Z) c = componentEulerChar c.out Z.map := by
  obtain ⟨h₁, h₂⟩ := of_eq_finsum Z
  rw [h₂, finsum_eq_sum_of_support_subset (s := h₁.toFinset) _ fun c hc => h₁.mem_toFinset.2
    fun h => hc (by
      change componentEulerChar c.out Z.map • orbitClass X c = 0
      rw [show componentEulerChar c.out Z.map = 0 from h, zero_smul])]
  rw [map_sum, Finsupp.finsetSum_apply]
  simp_rw [← basis_apply, map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
    mul_one]
  rw [Finset.sum_eq_single c (fun d _ hd => Finsupp.single_eq_of_ne' hd) fun hc => ?_,
    Finsupp.single_eq_same]
  rw [Finsupp.single_eq_same]
  by_contra h
  exact hc (h₁.mem_toFinset.2 h)

/-- **The Euler characteristic of a twisted fibre depends only on the class of `f`** in the group
`U(G; X)` of compact `G`-ENRs over `X`. -/
theorem eulerChar_twistedOrbit_congr [CompactSpace L]
    (hL : TopologicalGroup.IsFiniteDimRealLieGroup L) {α : OrbitComponent G X}
    {θ : L →* α.stabilizer} (hθ : Continuous θ) {E : Type u} [TopologicalSpace E] [CompactSpace E]
    [MulAction L E] (hE : IsGENR L E) {Z W : CompactGENROver X} (h : of Z = of W) :
    Cech.eulerChar (TwistedOrbit θ E Z.map) ∅ = Cech.eulerChar (TwistedOrbit θ E W.map) ∅ := by
  classical
  have key : ∀ Z : CompactGENROver X, Cech.eulerChar (TwistedOrbit θ E Z.map) ∅ =
      ∑ᶠ c : ComponentClass G X, (basis X).repr (of Z) c * twistedNumber θ E c := by
    intro Z
    have := Z.isGENR.isENR.metrizableSpace
    rw [Z.isGENR.eulerChar_twistedOrbit θ E hG.out hL hθ hE Z.map]
    refine (finsum_eq_sum_of_support_subset _ fun c hc => ?_).symm.trans
      (finsum_congr fun c => by rw [basis_repr_of])
    by_contra h'
    exact hc (by
      change componentEulerChar c.out Z.map * _ = 0
      rw [componentEulerChar_eq_zero Z.map fun h => h' ((Set.Finite.mem_toFinset _).2 h), zero_mul])
  rw [key, key, h]

end RetractClassGroupOver

end TopComb
