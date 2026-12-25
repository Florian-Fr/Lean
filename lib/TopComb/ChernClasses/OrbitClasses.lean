module

public import TopComb.ChernClasses.Generator
public import TopComb.ClassifyingSpaces.Circle.TorusModel

/-!
# The class of a free circle space

Let `p : P → B` be the orbit map of an action of the circle on `P`, up to a homeomorphism of the
base (`TopComb.IsOrbitSpaceMap`), and let `l : P → ES¹` be an equivariant map. The class
`TopComb.circleOrbitClass ∈ H²(B; K)` is the pullback of the generator `c ∈ H²(BS¹; K)` along the
map `B → BS¹` induced by `l`.

* `TopComb.cohomologyMap_orbitClass`: naturality for equivariant maps; in particular the class does
  not depend on `l`;
* `TopComb.cohomologyMap_orbitClass_inv`, `TopComb.cohomologyMap_orbitClass_pow`: a map `F` with
  `F(g x) = g⁻¹ F(x)`, or `F(g x) = gᵐ F(x)`, pulls the class back to its negative, or to the
  `m`-fold multiple;
* `TopComb.cohomologyMap_orbitClass_mul`: for an orbit map of the torus `S¹ × S¹` and maps `F₁`,
  `F₂`, `F₃` that are equivariant along the two projections and along the product, the class
  pulled back along `F₃` is the sum of the other two.

The last statement gives the sum formula for the first Chern class of a tensor product.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology MulAction TauCeti

namespace TopComb

/-- The map `p : P → B` is the orbit map of the action of `G` on `P`, up to a homeomorphism of the
base: it is an open quotient map whose fibres are the orbits. -/
structure IsOrbitSpaceMap (G : Type*) {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [Group G] [MulAction G P] (p : C(P, B)) : Prop where
  /-- The map is an open quotient map. -/
  isOpenQuotientMap : IsOpenQuotientMap p
  /-- The fibres are the orbits. -/
  eq_iff : ∀ x y, p x = p y ↔ ∃ g : G, g • y = x

namespace IsOrbitSpaceMap

variable {G P B : Type*} [TopologicalSpace P] [TopologicalSpace B] [Group G] [MulAction G P]
  {p : C(P, B)} (hp : IsOrbitSpaceMap G p)

include hp

theorem isQuotientMap : IsQuotientMap p := hp.isOpenQuotientMap.isQuotientMap

theorem surjective : Function.Surjective p := hp.isOpenQuotientMap.surjective

theorem map_smul (g : G) (x : P) : p (g • x) = p x := (hp.eq_iff _ _).2 ⟨g, rfl⟩

/-- Maps on the base that are induced by equivariantly homotopic maps are homotopic. -/
theorem homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (q : C(Y, Z))
    {S : C(P, Y) → Prop} {F₀ F₁ : C(P, Y)} {f₀ f₁ : C(B, Z)} (h₀ : ∀ x, f₀ (p x) = q (F₀ x))
    (h₁ : ∀ x, f₁ (p x) = q (F₁ x)) (H : F₀.HomotopicWith F₁ S)
    (hS : ∀ s, S s → ∀ (g : G) x, q (s (g • x)) = q (s x)) : f₀.Homotopic f₁ := by
  obtain ⟨H⟩ := H
  have hQ : IsQuotientMap (Prod.map id p : unitInterval × P → unitInterval × B) :=
    (IsOpenQuotientMap.id.prodMap hp.isOpenQuotientMap).isQuotientMap
  have hf : Function.FactorsThrough (fun z ↦ q (H z)) (Prod.map id p) := by
    rintro ⟨t, x⟩ ⟨t', y⟩ h
    obtain rfl : t = t' := congrArg Prod.fst h
    obtain ⟨g, rfl⟩ := (hp.eq_iff x y).1 (congrArg Prod.snd h)
    exact hS _ (H.prop' t) g y
  let K : C(unitInterval × B, Z) :=
    IsQuotientMap.lift (f := ⟨Prod.map id p, hQ.continuous⟩) hQ
      ⟨fun z ↦ q (H z), q.continuous.comp H.continuous⟩ hf
  have hK (t : unitInterval) (x : P) : K (t, p x) = q (H (t, x)) :=
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := ⟨Prod.map id p, hQ.continuous⟩) hQ
      ⟨fun z ↦ q (H z), q.continuous.comp H.continuous⟩ hf) (t, x)
  refine ⟨⟨K, fun b ↦ ?_, fun b ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hp.surjective b
    exact (hK 0 x).trans ((congrArg q (H.apply_zero x)).trans (h₀ x).symm)
  · obtain ⟨x, rfl⟩ := hp.surjective b
    exact (hK 1 x).trans ((congrArg q (H.apply_one x)).trans (h₁ x).symm)

theorem factorsThrough {Z : Type*} (F : P → Z) (h : ∀ (g : G) x, F (g • x) = F x) :
    Function.FactorsThrough F p := fun x y hxy ↦ by
  obtain ⟨g, rfl⟩ := (hp.eq_iff x y).1 hxy
  exact h g y

/-- The map on the base induced by an invariant map. -/
def lift {Z : Type*} [TopologicalSpace Z] (F : C(P, Z)) (h : ∀ (g : G) x, F (g • x) = F x) :
    C(B, Z) :=
  hp.isQuotientMap.lift F (hp.factorsThrough F h)

@[simp] theorem lift_apply {Z : Type*} [TopologicalSpace Z] (F : C(P, Z))
    (h : ∀ (g : G) x, F (g • x) = F x) (x : P) : hp.lift F h (p x) = F x :=
  DFunLike.congr_fun (hp.isQuotientMap.lift_comp F (hp.factorsThrough F h)) x

end IsOrbitSpaceMap

/-- The orbit map to the orbit space. -/
theorem isOrbitMap_quotient (G P : Type*) [TopologicalSpace P] [Group G] [MulAction G P]
    [ContinuousConstSMul G P] : IsOrbitSpaceMap G
      (⟨Quotient.mk (orbitRel G P), continuous_quotient_mk'⟩ : C(P, orbitRel.Quotient G P)) where
  isOpenQuotientMap := isOpenQuotientMap_quotientMk
  eq_iff _ _ := Quotient.eq''

section Classify

variable {G P B : Type} [TopologicalSpace P] [TopologicalSpace B] [Group G] [TopologicalSpace G]
  [MulAction G P] {p : C(P, B)}

/-- The map `B → BG` induced by an equivariant map `P → EG`. -/
def IsOrbitSpaceMap.classify (hp : IsOrbitSpaceMap G p) (l : C(P, MilnorJoin G))
    (hl : ∀ (g : G) x, l (g • x) = g • l x) : C(B, MilnorJoin.Base G) :=
  hp.lift ((⟨Quotient.mk _, continuous_quotient_mk'⟩ : C(MilnorJoin G, MilnorJoin.Base G)).comp l)
    fun g x ↦ Quotient.sound ⟨g, (hl g x).symm⟩

theorem IsOrbitSpaceMap.classify_apply (hp : IsOrbitSpaceMap G p) (l : C(P, MilnorJoin G))
    (hl : ∀ (g : G) x, l (g • x) = g • l x) (x : P) :
    hp.classify l hl (p x) = Quotient.mk _ (l x) :=
  hp.lift_apply _ _ x

end Classify

variable (K : Type) [CommRing K] {P B : Type} [TopologicalSpace P] [TopologicalSpace B]

section Class

variable [MulAction Circle P] {p : C(P, B)}

/-- **The class of a free circle space** `P` with orbit map `p : P → B` and an equivariant map
`l : P → ES¹`: the pullback of the generator of `H²(BS¹; K)` along the induced map `B → BS¹`. -/
def circleOrbitClass (hp : IsOrbitSpaceMap Circle p) (l : C(P, MilnorJoin Circle))
    (hl : ∀ (g : Circle) x, l (g • x) = g • l x) : CohomologyGroup K (TopCat.of B) 2 :=
  cohomologyMap (TopCat.ofHom (hp.classify l hl)) 2 (chernGenerator K)

end Class

section Characters

variable {G : Type} [Group G] [TopologicalSpace G] [MulAction G P] {p : C(P, B)}
  {P' B' : Type} [TopologicalSpace P'] [TopologicalSpace B'] [MulAction Circle P'] {p' : C(P', B')}

/-- **Naturality along a character.** Let `p : P → B` be an orbit map of the group `G`, classified
by `θ : P → EG`, and `F : P → P'` a map with `F(g x) = φ(g) F(x)` to a circle space with orbit map
`p' : P' → B'`. The induced map `B → B'` pulls the class of `P'` back to the class of `φ`. -/
theorem cohomologyMap_orbitClass_character (hp : IsOrbitSpaceMap G p) (θ : C(P, MilnorJoin G))
    (hθ : ∀ (g : G) x, θ (g • x) = g • θ x) (hp' : IsOrbitSpaceMap Circle p')
    (l : C(P', MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
    (φ : G →ₜ* Circle) (F : C(P, P')) (hF : ∀ g x, F (g • x) = φ g • F x) (f : C(B, B'))
    (hf : ∀ x, f (p x) = p' (F x)) :
    cohomologyMap (TopCat.ofHom f) 2 (circleOrbitClass K hp' l hl) =
      cohomologyMap (TopCat.ofHom (hp.classify θ hθ)) 2 (characterClass K φ) := by
  let : MulAction G Circle := MulAction.compHom Circle φ.toMonoidHom
  have H := MilnorJoin.equivariant_homotopy (K := G) (L := Circle) (f := l.comp F)
    (g := (MilnorJoin.mapHom φ).comp θ)
    (fun g x ↦ (congrArg l (hF g x)).trans (hl (φ g) (F x)))
    fun g x ↦ (congrArg _ (hθ g x)).trans (MilnorJoin.mapHom_smul φ g (θ x))
  have H' := hp.homotopic (q := ⟨Quotient.mk (orbitRel Circle (MilnorJoin Circle)),
    continuous_quotient_mk'⟩) (f₀ := (hp'.classify l hl).comp f)
    (f₁ := (classifyingMap φ).comp (hp.classify θ hθ))
    (F₀ := l.comp F) (F₁ := (MilnorJoin.mapHom φ).comp θ)
    (fun x ↦ (congrArg _ (hf x)).trans (hp'.classify_apply l hl (F x)))
    (fun x ↦ congrArg (classifyingMap φ) (hp.classify_apply θ hθ x)) H
    fun s hs g x ↦ Quotient.sound ⟨φ g, (hs g x).symm⟩
  rw [circleOrbitClass, characterClass, ← cohomologyMap_comp, ← cohomologyMap_comp]
  obtain ⟨H'⟩ := H'
  exact ConcreteCategory.congr_hom (TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom ((hp'.classify l hl).comp f))
    (g := TopCat.ofHom ((classifyingMap φ).comp (hp.classify θ hθ))) H'
    (ModuleCat.of K K) K (ModuleCat.of K K) 2) _

end Characters

section Maps

variable [MulAction Circle P] {p : C(P, B)} (hp : IsOrbitSpaceMap Circle p)
  (l : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
  {P' B' : Type} [TopologicalSpace P'] [TopologicalSpace B'] [MulAction Circle P'] {p' : C(P', B')}
  (hp' : IsOrbitSpaceMap Circle p') (l' : C(P', MilnorJoin Circle))
  (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) (F : C(P, P')) (f : C(B, B'))
  (hf : ∀ x, f (p x) = p' (F x))

theorem cohomologyMap_classify_characterClass_id :
    cohomologyMap (TopCat.ofHom (hp.classify l hl)) 2
      (characterClass K (ContinuousMonoidHom.id Circle)) = circleOrbitClass K hp l hl := by
  rw [characterClass_id, circleOrbitClass]

include hf

/-- **Naturality.** The map of the bases of an equivariant map pulls the class back to the class. -/
theorem cohomologyMap_orbitClass (hF : ∀ (g : Circle) x, F (g • x) = g • F x) :
    cohomologyMap (TopCat.ofHom f) 2 (circleOrbitClass K hp' l' hl') = circleOrbitClass K hp l hl :=
  (cohomologyMap_orbitClass_character K hp l hl hp' l' hl' (ContinuousMonoidHom.id Circle) F hF
    f hf).trans (cohomologyMap_classify_characterClass_id K hp l hl)

/-- A map with `F(g x) = g⁻¹ F(x)` pulls the class back to the negative of the class. -/
theorem cohomologyMap_orbitClass_inv (hF : ∀ (g : Circle) x, F (g • x) = g⁻¹ • F x) :
    cohomologyMap (TopCat.ofHom f) 2 (circleOrbitClass K hp' l' hl') =
      -circleOrbitClass K hp l hl := by
  refine (cohomologyMap_orbitClass_character K hp l hl hp' l' hl'
    (ContinuousMonoidHom.id Circle)⁻¹ F hF f hf).trans ?_
  rw [characterClass_inv, map_neg, cohomologyMap_classify_characterClass_id]

/-- A map with `F(g x) = gᵐ F(x)` pulls the class back to the `m`-fold multiple of the class. -/
theorem cohomologyMap_orbitClass_pow (m : ℕ) (hF : ∀ (g : Circle) x, F (g • x) = g ^ m • F x) :
    cohomologyMap (TopCat.ofHom f) 2 (circleOrbitClass K hp' l' hl') =
      m • circleOrbitClass K hp l hl := by
  refine (cohomologyMap_orbitClass_character K hp l hl hp' l' hl'
    ((ContinuousMonoidHom.id Circle) ^ m) F (fun g x ↦ by
      rw [ContinuousMonoidHom.pow_apply]
      exact hF g x) f hf).trans ?_
  rw [characterClass_pow, map_nsmul, cohomologyMap_classify_characterClass_id]

end Maps

/-- The class does not depend on the equivariant map to `ES¹`. -/
theorem orbitClass_eq [MulAction Circle P] {p : C(P, B)} (hp : IsOrbitSpaceMap Circle p)
    (l l' : C(P, MilnorJoin Circle)) (hl : ∀ (g : Circle) x, l (g • x) = g • l x)
    (hl' : ∀ (g : Circle) x, l' (g • x) = g • l' x) :
    circleOrbitClass K hp l hl = circleOrbitClass K hp l' hl' :=
  (cohomologyMap_id 2 _).symm.trans
    (cohomologyMap_orbitClass K hp l' hl' hp l hl (.id P) (.id B) (fun _ ↦ rfl) fun _ _ ↦ rfl)

section Product

variable [MulAction (Fin 2 → Circle) P] {p : C(P, B)} (hp : IsOrbitSpaceMap (Fin 2 → Circle) p)
  {P₁ B₁ : Type} [TopologicalSpace P₁] [TopologicalSpace B₁] [MulAction Circle P₁] {p₁ : C(P₁, B₁)}
  (hp₁ : IsOrbitSpaceMap Circle p₁) (l₁ : C(P₁, MilnorJoin Circle))
  (hl₁ : ∀ (g : Circle) x, l₁ (g • x) = g • l₁ x)
  {P₂ B₂ : Type} [TopologicalSpace P₂] [TopologicalSpace B₂] [MulAction Circle P₂] {p₂ : C(P₂, B₂)}
  (hp₂ : IsOrbitSpaceMap Circle p₂) (l₂ : C(P₂, MilnorJoin Circle))
  (hl₂ : ∀ (g : Circle) x, l₂ (g • x) = g • l₂ x)
  {P₃ B₃ : Type} [TopologicalSpace P₃] [TopologicalSpace B₃] [MulAction Circle P₃] {p₃ : C(P₃, B₃)}
  (hp₃ : IsOrbitSpaceMap Circle p₃) (l₃ : C(P₃, MilnorJoin Circle))
  (hl₃ : ∀ (g : Circle) x, l₃ (g • x) = g • l₃ x)

include hp in
/-- **Additivity.** Let `p : P → B` be an orbit map of the torus `S¹ × S¹` and let `F₁`, `F₂`, `F₃`
be maps of `P` to circle spaces with `F₁((a, b) x) = a F₁(x)`, `F₂((a, b) x) = b F₂(x)` and
`F₃((a, b) x) = a b F₃(x)`. Then the pullbacks to `B` of the three classes satisfy
`c₃ = c₁ + c₂`. -/
theorem cohomologyMap_orbitClass_mul (F₁ : C(P, P₁))
    (hF₁ : ∀ (g : Fin 2 → Circle) x, F₁ (g • x) = g 0 • F₁ x)
    (F₂ : C(P, P₂)) (hF₂ : ∀ (g : Fin 2 → Circle) x, F₂ (g • x) = g 1 • F₂ x)
    (F₃ : C(P, P₃))
    (hF₃ : ∀ (g : Fin 2 → Circle) x, F₃ (g • x) = (g 0 * g 1) • F₃ x)
    (f₁ : C(B, B₁)) (hf₁ : ∀ x, f₁ (p x) = p₁ (F₁ x))
    (f₂ : C(B, B₂)) (hf₂ : ∀ x, f₂ (p x) = p₂ (F₂ x))
    (f₃ : C(B, B₃)) (hf₃ : ∀ x, f₃ (p x) = p₃ (F₃ x)) :
    cohomologyMap (TopCat.ofHom f₃) 2 (circleOrbitClass K hp₃ l₃ hl₃) =
      cohomologyMap (TopCat.ofHom f₁) 2 (circleOrbitClass K hp₁ l₁ hl₁) +
        cohomologyMap (TopCat.ofHom f₂) 2 (circleOrbitClass K hp₂ l₂ hl₂) := by
  let ℓ : C(P, TorusTotal 2) :=
    ⟨fun x ↦ ![l₁ (F₁ x), l₂ (F₂ x)], continuous_pi fun i ↦ by
      fin_cases i
      · exact l₁.continuous.comp F₁.continuous
      · exact l₂.continuous.comp F₂.continuous⟩
  have hℓ (g : Fin 2 → Circle) (x : P) : ℓ (g • x) = g • ℓ x := funext fun i ↦ by
    fin_cases i
    · exact (congrArg l₁ (hF₁ g x)).trans (hl₁ _ _)
    · exact (congrArg l₂ (hF₂ g x)).trans (hl₂ _ _)
  let θ : C(P, MilnorJoin (Fin 2 → Circle)) := (torusBackward 2).comp ℓ
  have hθ (g : Fin 2 → Circle) (x : P) : θ (g • x) = g • θ x :=
    (congrArg _ (hℓ g x)).trans (torusBackward_smul 2 g _)
  rw [cohomologyMap_orbitClass_character K hp θ hθ hp₁ l₁ hl₁ (torusProj 0) F₁ hF₁ f₁ hf₁,
    cohomologyMap_orbitClass_character K hp θ hθ hp₂ l₂ hl₂ (torusProj 1) F₂ hF₂ f₂ hf₂,
    cohomologyMap_orbitClass_character K hp θ hθ hp₃ l₃ hl₃ (torusProj 0 * torusProj 1) F₃ hF₃ f₃
      hf₃, characterClass_mul, map_add]

end Product

end TopComb
