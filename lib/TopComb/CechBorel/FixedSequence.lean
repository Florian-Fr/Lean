module

public import TopComb.CechBorel.Localization

@[expose] public section

/-!
# The basic exact sequence of an action of a group of prime order

Let `G` be a group of prime order that acts on a paracompact Hausdorff space `X` with fixed set
`F`, let `A` be a closed invariant set, `B = A ∪ F`, and let `X* ⊇ B*` be the orbit spaces. For
arbitrary coefficients `M` the sequence
`⋯ → Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, A; M) → Ȟⁿ_G(F, A ∩ F; M) → Ȟⁿ⁺¹(X*, B*; M) → ⋯`
is exact, and its maps are linear over `H^*(BG)`, up to sign for the connecting map (Bredon,
*Introduction to Compact Transformation Groups*, (1.2) and (1.3) of Chapter VII, p. 371). It is the
sequence of the triple `(X, B, A)`, in which `Ȟ_G^*(X, B)` is replaced by `Ȟ^*(X*, B*)`
(Proposition VII.1.1) and `Ȟ_G^*(B, A)` by `Ȟ_G^*(F, A ∩ F)` (excision).

* `CechBorel.orbitProjection`, `CechBorel.fixedRestriction`, `CechBorel.fixedConnecting`: the maps;
* `CechBorel.orbitAct`: the action of `H^*(BG)` on `Ȟ^*(X*, B*; M)`.
-/

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech TopComb.Cech.GCovering
open scoped Pointwise

namespace TopComb.CechBorel

universe u v

variable {G : Type} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {R : Type v}
  [CommRing R]

/-- **In degree zero the restriction to a larger relative subspace is injective**:
`Ȟ⁰_G(C, B; ρ) → Ȟ⁰_G(C, A; ρ)` for `A ⊆ B`. -/
theorem injective_restrict_zero {M : ModuleCat.{max u v} R} (ρ : Representation R G M)
    {A B C : Set X} (hAB : A ⊆ B) :
    Function.Injective (cohomologyInRestrict ρ 0 (subset_refl C) hAB).hom := by
  have key : ∀ (𝒰 : GCovering G X) (y : nerveCohomology 𝒰 C B ρ 0),
      (restrictCohomology ρ (borelNerve_mono 𝒰 (subset_refl C)) (borelNerve_mono 𝒰 hAB) 0).hom y =
        0 → y = 0 := fun 𝒰 y hy => by
    obtain ⟨c, rfl⟩ := exists_cocycleClass y
    have e := (tupleCohomologyMap_cocycleClass _ _ _ _ _ _ _ _ c).symm.trans hy
    have e' := cocycleClass_zero_injective (e.trans (map_zero (cocycleClass _ _ ρ 0)).symm)
    have hc : c = 0 := Subtype.ext (Subtype.ext (congrArg (fun c => c.1.1) e'))
    rw [hc, map_zero]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomologyIn_eq x
  have hx' := (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (toCohomologyIn_restrict (subset_refl C) hAB 𝒰)) y).symm.trans hx
  obtain ⟨𝒱, h, hy⟩ := exists_refines_nerveMap_eq_zero _ hx'
  have hq := isBorelProjection_projection h
  refine (toCohomologyIn_nerveMap h hq 0 y).symm.trans ?_
  refine (congrArg _ (key 𝒱 _ (Eq.trans ?_ hy))).trans (map_zero _)
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (nerveMap_restrict (ρ₁ := ρ) (ρ₂ := ρ) hq
    (subset_refl C) (subset_refl B) (subset_refl C) (subset_refl A) (CoeffHom.id ρ)
    (subset_refl C) hAB (subset_refl C) hAB 0)) y).symm

/-- **Exactness is preserved by isomorphisms**: if `f, g` are exact and `f' = f ∘ e`, `g' = e' ∘ g`
with `e` onto and `e'` injective, `f', g'` are exact. -/
theorem exact_of_factor {A A' B C C' : Type*} [Zero C] [Zero C'] {f : A → B} {g : B → C}
    (h : Function.Exact f g) {e : A' → A} (he : Function.Surjective e) {e' : C → C'}
    (he' : Function.Injective e') (h0 : e' 0 = 0) {f' : A' → B} {g' : B → C'}
    (hf : ∀ x, f' x = f (e x)) (hg : ∀ x, g' x = e' (g x)) : Function.Exact f' g' := fun y => by
  rw [hg, ← h0, he'.eq_iff, h y]
  exact ⟨fun ⟨x, hx⟩ => (he x).imp fun z hz => (hf z).trans ((congrArg f hz).trans hx),
    fun ⟨z, hz⟩ => ⟨e z, (hf z).symm.trans hz⟩⟩

section Fixed

variable [ContinuousConstSMul G X]

variable (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ)

/-- **The restriction to the space `F`** of the fixed points, from `Ȟⁿ_G(C, D; M)` with `F ⊆ C` and
`A ∩ F ⊆ D`. -/
def toFixedSpace {C D : Set X} (hC : MulAction.fixedPoints G X ⊆ C)
    (hD : A ∩ MulAction.fixedPoints G X ⊆ D) :
    cohomologyIn (G := G) C D (trivialCoeff G M) n ⟶
      cohomology (G := G) (Subtype.val ⁻¹' A : Set (fixedSub G X)) (trivialCoeff G M) n :=
  cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
    continuous_subtype_val (fun _ _ => rfl) (A := Set.univ) (A' := C) (fun a _ => hC a.2)
    (B := Subtype.val ⁻¹' A) (B' := D) (fun a ha => hD ⟨ha, a.2⟩) (CoeffHom.id _) n

/-- **The restriction `j^* : Ȟⁿ_G(X, A; M) → Ȟⁿ_G(F, A ∩ F; M)`** to the space `F` of the fixed
points. -/
abbrev fixedRestriction : cohomology (G := G) A (trivialCoeff G M) n ⟶
    cohomology (G := G) (Subtype.val ⁻¹' A : Set (fixedSub G X)) (trivialCoeff G M) n :=
  toFixedSpace A M n (Set.subset_univ _) Set.inter_subset_left

variable {A} in
omit [ContinuousConstSMul G X] in
/-- Restrictions compose with the restriction to `F`. -/
theorem toFixedSpace_restrict {C D C' D' : Set X} (hC : MulAction.fixedPoints G X ⊆ C')
    (hD : A ∩ MulAction.fixedPoints G X ⊆ D') (hC' : C' ⊆ C) (hD' : D' ⊆ D)
    (x : cohomologyIn (G := G) C D (trivialCoeff G M) n) :
    (toFixedSpace A M n hC hD).hom ((cohomologyInRestrict _ n hC' hD').hom x) =
      (toFixedSpace A M n (hC.trans hC') (hD.trans hD')).hom x := by
  rw [← cohomologyInMap_eq_restrict]
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyInMap_comp
    (α := MonoidHom.id G) (β := MonoidHom.id G) (f := (Subtype.val : fixedSub G X → X))
    (f' := (id : X → X)) (A := Set.univ) (B := Subtype.val ⁻¹' A) continuous_subtype_val
    (fun _ _ => rfl) continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl)
    (fun a _ => hC a.2) (fun a ha => hD ⟨ha, a.2⟩) hC' hD' (fun a _ => hC' (hC a.2))
    (fun a ha => hD' (hD ⟨ha, a.2⟩)) (CoeffHom.id _) (CoeffHom.id _) n)) x).symm

omit [ContinuousConstSMul G X] in
/-- **Linearity of the restriction to `F`** over `H^*(BG; R)`. -/
theorem toFixedSpace_act {C D : Set X} (hC : MulAction.fixedPoints G X ⊆ C)
    (hD : A ∩ MulAction.fixedPoints G X ⊆ D) {q r n : ℕ} (h : q + r = n)
    (a : classifyingCohomology.{u} G R q) (x : cohomologyIn (G := G) C D (trivialCoeff G M) r) :
    (toFixedSpace A M n hC hD).hom (act C D _ h a x) =
      act _ _ _ h a ((toFixedSpace A M r hC hD).hom x) :=
  cohomologyInMap_act (X := fixedSub G X) (Y := X) continuous_subtype_val (fun _ _ => rfl)
    (A := Set.univ) (A' := C) (fun a _ => hC a.2) (fun a ha => hD ⟨ha, a.2⟩) (CoeffHom.id _) h a x

variable [Finite G] [T2Space X]

/-- The groups of `(F, A ∩ F)` formed in `X` are those of the space `F`. -/
theorem bijective_toFixedSpace : Function.Bijective
    (toFixedSpace (G := G) A M n subset_rfl subset_rfl).hom := by
  have key : ∀ S : Set (fixedSub G X), ∀ hS : S = Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X),
      Function.Bijective (cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G)
        (f := Subtype.val) continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
        (A' := MulAction.fixedPoints G X) (fun a _ => a.2) (B := S) hS.le
        (CoeffHom.id (trivialCoeff G M)) n).hom := by
    rintro _ rfl
    exact (ConcreteCategory.isIso_iff_bijective _).1 (isIso_restrictSubspace (fixedSub G X)
      TauCeti.isClosed_fixedPoints_of_continuousConstSMul _ Set.inter_subset_right _ n)
  exact key _ (Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩)

variable [ParacompactSpace X] {A} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)

include hA hA' in
/-- **Excision**: `Ȟⁿ_G(A ∪ F, A; M) → Ȟⁿ_G(F, A ∩ F; M)` is an isomorphism. -/
theorem bijective_toFixedSpace_union : Function.Bijective (toFixedSpace (G := G) A M n
    (C := A ∪ MulAction.fixedPoints G X) Set.subset_union_right Set.inter_subset_left).hom :=
  (congrArg Function.Bijective (funext fun x => toFixedSpace_restrict M n subset_rfl subset_rfl
    Set.subset_union_right Set.inter_subset_left x)).mp ((bijective_toFixedSpace A M n).comp
      (bijective_restrict_excision hA hA' TauCeti.isClosed_fixedPoints_of_continuousConstSMul
        (fun g => by
          simpa using smul_union_fixedPoints_subset (A := (∅ : Set X)) (fun g => by simp) g) _ n))

end Fixed

section Prime

variable {p : ℕ} [Fact p.Prime] (hG : Nat.card G = p) [ContinuousConstSMul G X] [T2Space X]
  [ParacompactSpace X] {A B : Set X} (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
  (hB : A ∪ MulAction.fixedPoints G X = B) (M : ModuleCat.{max u v} R) (n : ℕ)

include hG hA' hB in
/-- **Proposition VII.1.1** (Bredon, *Introduction to Compact Transformation Groups*, p. 371) for
`B = A ∪ F`. -/
theorem bijective_fromOrbits : Function.Bijective (fromOrbits (G := G) B M n).hom :=
  hB ▸ (ConcreteCategory.isIso_iff_bijective _).1 (isIso_fromOrbits_fixedPoints hG A hA' M n)

/-- **The isomorphism `Ȟⁿ(X*, B*; M) ≅ Ȟⁿ_G(X, B; M)`**, `B = A ∪ F`. -/
def orbitsEquiv : Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' B) M n ≃ₗ[R]
    cohomology (G := G) B (trivialCoeff G M) n :=
  LinearEquiv.ofBijective _ (bijective_fromOrbits hG hA' hB M n)

/-- **The isomorphism `Ȟⁿ_G(B, A; M) ≅ Ȟⁿ_G(F, A ∩ F; M)`**, `B = A ∪ F`. -/
def excisionEquiv : cohomologyIn (G := G) B A (trivialCoeff G M) n ≃ₗ[R]
    cohomology (G := G) (Subtype.val ⁻¹' A : Set (fixedSub G X)) (trivialCoeff G M) n :=
  LinearEquiv.ofBijective (toFixedSpace (G := G) A M n (hB ▸ Set.subset_union_right)
    Set.inter_subset_left).hom <| by
      have := finite_of_card hG
      subst hB
      exact bijective_toFixedSpace_union M n hA hA'

variable (G) in
omit [ContinuousConstSMul G X] [T2Space X] [ParacompactSpace X] in
/-- **The map `i^* : Ȟⁿ(X*, B*; M) → Ȟⁿ_G(X, A; M)`**, `A ⊆ B`, induced by the projection
`X_G → X*`. -/
def orbitProjection (hAB : A ⊆ B) :
    Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' B) M n ⟶
      cohomology (G := G) A (trivialCoeff G M) n :=
  fromOrbits B M n ≫ cohomologyInRestrict _ n (subset_refl _) hAB

/-- **The connecting map `δ^* : Ȟⁿ_G(F, A ∩ F; M) → Ȟⁿ⁺¹(X*, B*; M)`**, `B = A ∪ F`: that of the
triple `(X, B, A)`, up to excision and Proposition VII.1.1. -/
def fixedConnecting :
    cohomology (G := G) (Subtype.val ⁻¹' A : Set (fixedSub G X)) (trivialCoeff G M) n →ₗ[R]
      Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
        (Quotient.mk (MulAction.orbitRel G X) '' B) M (n + 1) :=
  (orbitsEquiv hG hA' hB M (n + 1)).symm.toLinearMap ∘ₗ
    (cohomologyInConnecting (trivialCoeff G M) (Set.subset_univ B) (hB ▸ Set.subset_union_left)
      (hB ▸ smul_union_fixedPoints_subset hA') n).hom ∘ₗ
    (excisionEquiv hG hA hA' hB M n).symm.toLinearMap

/-- **The action of `H^*(BG; R)` on `Ȟ^*(X*, B*; M)`**, `B = A ∪ F`, given by the isomorphism with
`Ȟ_G^*(X, B; M)`. -/
def orbitAct {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology.{u} G R q)
    (x : Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' B) M r) :
    Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' B) M n :=
  (orbitsEquiv hG hA' hB M n).symm (act _ _ _ h a (orbitsEquiv hG hA' hB M r x))

/-- **The orbit map is linear over `H^*(BG; R)`.** -/
theorem orbitsEquiv_orbitAct {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology.{u} G R q)
    (x : Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' B) M r) :
    orbitsEquiv hG hA' hB M n (orbitAct hG hA' hB M h a x) =
      act _ _ _ h a (orbitsEquiv hG hA' hB M r x) :=
  LinearEquiv.apply_symm_apply _ _

/-- **`Ȟ^*(X*, B*; M)` is a module over `H^*(BG; R)`**: the unit acts as the identity, and
`a · (b · x) = (a ∪ b) · x`. -/
theorem orbitAct_module {q r s m n : ℕ} (hs : r + s = m) (hn : q + m = n) {k : ℕ} (hk : q + r = k)
    (hn' : k + s = n) (a : classifyingCohomology.{u} G R q) (b : classifyingCohomology.{u} G R r)
    (x : Cech.cohomology PUnit.{1} (MulAction.orbitRel.Quotient G X)
      (Quotient.mk (MulAction.orbitRel G X) '' B) M s) :
    orbitAct hG hA' hB M (zero_add s) (classifyingOne G R) x = x ∧
      orbitAct hG hA' hB M hn a (orbitAct hG hA' hB M hs b x) =
        orbitAct hG hA' hB M hn' (classifyingCup G R hk a b) x := by
  constructor
  · rw [orbitAct, one_act, LinearEquiv.symm_apply_apply]
  · rw [orbitAct, orbitsEquiv_orbitAct, act_act hs hn hk hn', orbitAct]

/-- **The exact sequence of `(X, A)`, `F` and `X*`** (Bredon, *Introduction to Compact
Transformation Groups*, (1.3) of Chapter VII, p. 371). -/
theorem exact_fixedSequence :
    Function.Injective (orbitProjection G M 0 (hB ▸ Set.subset_union_left : A ⊆ B)).hom ∧
    Function.Exact (orbitProjection G M n (hB ▸ Set.subset_union_left : A ⊆ B)).hom
      (fixedRestriction (G := G) A M n).hom ∧
    Function.Exact (fixedRestriction (G := G) A M n).hom (fixedConnecting hG hA hA' hB M n) ∧
    Function.Exact (fixedConnecting hG hA hA' hB M n)
      (orbitProjection G M (n + 1) (hB ▸ Set.subset_union_left : A ⊆ B)).hom := by
  have hAB : A ⊆ B := hB ▸ Set.subset_union_left
  have hB' : ∀ g : G, g • B ⊆ B := hB ▸ smul_union_fixedPoints_subset hA'
  have hj : ∀ x, (fixedRestriction (G := G) A M n).hom x = excisionEquiv hG hA hA' hB M n
      ((cohomologyInRestrict _ n (Set.subset_univ B) (subset_refl A)).hom x) := fun x =>
    (toFixedSpace_restrict M n _ _ _ _ x).symm
  have hφ := fun n => bijective_fromOrbits hG hA' hB M n
  refine ⟨(injective_restrict_zero _ hAB).comp (hφ 0).1, ?_, ?_, ?_⟩
  · exact exact_of_factor (exact_restrict_restrict _ (Set.subset_univ B) hAB hB' n) (hφ n).2
      (excisionEquiv hG hA hA' hB M n).injective (map_zero _) (fun _ => rfl) hj
  · intro y
    refine Iff.trans ?_ (exact_restrict_connecting _ (Set.subset_univ B) hAB hB' n
      ((excisionEquiv hG hA hA' hB M n).symm y) |>.trans ?_)
    · exact (orbitsEquiv hG hA' hB M (n + 1)).symm.map_eq_zero_iff
    · exact exists_congr fun x => by rw [LinearEquiv.eq_symm_apply, ← hj]
  · intro y
    refine (exact_connecting_restrict _ (Set.subset_univ B) hAB hB' n
      (orbitsEquiv hG hA' hB M (n + 1) y)).trans ?_
    refine ((excisionEquiv hG hA hA' hB M n).symm.surjective.exists).trans ?_
    exact exists_congr fun x => (LinearEquiv.symm_apply_eq _).symm

/-- **The maps of the exact sequence are linear over `H^*(BG; R)`**, up to the sign `(−1)^q` for the
connecting map and classes of degree `q` (Bredon, *Introduction to Compact Transformation Groups*,
p. 371). -/
theorem fixedSequence_act {q r n : ℕ} (h : q + r = n) (a : classifyingCohomology.{u} G R q) :
    (∀ x, (orbitProjection G M n (hB ▸ Set.subset_union_left : A ⊆ B)).hom
        (orbitAct hG hA' hB M h a x) =
      act _ _ _ h a ((orbitProjection G M r (hB ▸ Set.subset_union_left : A ⊆ B)).hom x)) ∧
    (∀ x, (fixedRestriction (G := G) A M n).hom (act _ _ _ h a x) =
      act _ _ _ h a ((fixedRestriction (G := G) A M r).hom x)) ∧
    ∀ y, fixedConnecting hG hA hA' hB M n (act _ _ _ h a y) =
      (-1 : R) ^ q • orbitAct hG hA' hB M (by omega) a (fixedConnecting hG hA hA' hB M r y) := by
  refine ⟨fun x => ?_, toFixedSpace_act A M _ _ h a, fun y => ?_⟩
  · exact (congrArg (cohomologyInRestrict _ n _ _).hom
      (orbitsEquiv_orbitAct hG hA' hB M h a x)).trans (cohomologyInRestrict_act _ _ h a _)
  · obtain ⟨y, rfl⟩ := (excisionEquiv hG hA hA' hB M r).surjective y
    have e : act _ _ _ h a (excisionEquiv hG hA hA' hB M r y) =
        excisionEquiv hG hA hA' hB M n (act _ _ _ h a y) := (toFixedSpace_act A M _ _ h a y).symm
    apply (orbitsEquiv hG hA' hB M (n + 1)).injective
    rw [e, map_smul, orbitsEquiv_orbitAct]
    simp only [fixedConnecting, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
    exact connecting_act _ _ _ h a y

end Prime

section Localization

variable (p : ℕ) [Fact p.Prime] (hG : Nat.card G = p) [ContinuousConstSMul G X] [T2Space X]
  [ParacompactSpace X] (A : Set X) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
  (hX : Finitistic X)

include hG hA hA' hX in
/-- **Theorem VII.1.5 for the space `F`** (Bredon, *Introduction to Compact Transformation Groups*,
p. 374): `j^* : Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, A ∩ F; ℤ_p)` is an isomorphism for `n > m` if
`Ȟⁱ(X, A; ℤ_p) = 0` for `i > m`, and injective for all `n` if `(X, A)` is totally nonhomologous to
zero. -/
theorem fixedRestriction_localization :
    (∀ m, (∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) → ∀ n > m,
      Function.Bijective (fixedRestriction (G := G) A (Fp.{u} p) n).hom) ∧
    (TotallyNonhomologous (G := G) p A → ∀ n,
      Function.Injective (fixedRestriction (G := G) A (Fp.{u} p) n).hom) := by
  have := finite_of_card hG
  have e := fun n => funext fun x => toFixedSpace_restrict (A := A) (Fp.{u} p) n subset_rfl
    subset_rfl (Set.subset_univ (MulAction.fixedPoints G X)) Set.inter_subset_left x
  have hb := bijective_toFixedSpace (G := G) A (Fp.{u} p)
  exact ⟨fun m hm n hn => (congrArg Function.Bijective (e n)).mp
      ((hb n).comp (bijective_toFixed p hG A hA hA' m hm hX n hn)),
    fun hT n => (congrArg Function.Injective (e n)).mp
      ((hb n).1.comp (injective_toFixed p hG A hX hA hA' hT n))⟩

end Localization

end TopComb.CechBorel
