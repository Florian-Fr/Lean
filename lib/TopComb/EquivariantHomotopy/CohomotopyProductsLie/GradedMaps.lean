module

public import TopComb.EquivariantHomotopy.AdmissibleStable.Composition
public import TopComb.EquivariantHomotopy.CohomotopyModules.IdentityElement
public import TopComb.EquivariantHomotopy.StableTheoryLie.HomotopyTheory

/-!
# Stable maps of arbitrary degrees over a class of representations

Let `𝒜` be a class of complex representations of a group `G`, for example the class of the
continuous representations of a compact Lie group, and let `R` be its Grothendieck group
`TopComb.AdmissibleReps.RepGroup 𝒜`. For pointed `G`-spaces `X` and `Y` the group
`⨁ ω_aᴳ(X; Y)`, `a ∈ R × ℤ`, consists of the stable maps `S^U ∧ X → S^V ∧ Y` with `a = U - V`.
  Stable
maps `S^B ∧ Y → S^D ∧ Z` and `S^A ∧ X → S^B ∧ Y` have a composite `S^A ∧ X → S^D ∧ Z`, and this
defines a biadditive composition of the groups `⨁ ω_aᴳ`. The degrees add under composition
(T. tom Dieck, *Transformation Groups*, de Gruyter, 1987, (6.8), p. 144 and III §3, p. 193–194).

* `ClassSumOver 𝒜 X Y`: the sum of the groups; `ClassSumOver.degreeClass`: the element of a stable
  map of a pair of representations.
* `DegreePairOver.degreeClass_comp_transition`: the element of a composite depends only on the
  elements of the two maps. The cancellation law for representations is not used.
* `ClassSumOver.comp`, `ClassSumOver.comp_degreeClass`: the composition.
* `ClassSumOver.comp_assoc`, `ClassSumOver.id_comp`, `ClassSumOver.comp_id`: the axioms of a
  category.
* `ClassSumOver.push`, `ClassSumOver.pull`: induced maps.
* `ClassSumOver.sign`: the involution `(-1)ⁿ` on the elements of degree `(b, n)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Set OnePoint

open scoped DirectSum

universe u v

namespace TopComb

open PointedGSpace DegreePairOver StableClassesOver StableOver AdmissibleReps

variable {G : Type v} [Group G] {𝒜 : AdmissibleReps G}

/-! ### Induced maps and composition -/

namespace StableClassesOver

variable {X X' Y Y' : Type*} [TopologicalSpace X] [MulAction G X] {x₀ : X}
  [TopologicalSpace X'] [MulAction G X'] {x₀' : X'} [TopologicalSpace Y] [MulAction G Y] {y₀ : Y}
  [TopologicalSpace Y'] [MulAction G Y'] {y₀' : Y'}
  {hx₀ : ∀ g : G, g • x₀ = x₀} {hx₀' : ∀ g : G, g • x₀' = x₀'}
  {hy₀ : ∀ g : G, g • y₀ = y₀} {hy₀' : ∀ g : G, g • y₀' = y₀'}

/-- The homomorphism of a pointed `G`-map `β : Y → Y'` is the composition with its class. -/
theorem mapHom_left_eq_comp (β : PointedEquivariantMap G Y Y' y₀ y₀')
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom (.id G x₀) β z : StableClassesOver 𝒜 hx₀ hy₀') = ofMap 𝒜 hy₀ hy₀' β ⊚ₛ z :=
  (mapHom_eq_comp _ _ _).trans (congrArg (fun y ↦ _ ⊚ₛ y) (comp_one z))

/-- The homomorphism of a pointed `G`-map `α : X' → X` is the composition with its class. -/
theorem mapHom_right_eq_comp (α : PointedEquivariantMap G X' X x₀' x₀)
    (z : StableClassesOver 𝒜 hx₀ hy₀) :
    (mapHom α (.id G y₀) z : StableClassesOver 𝒜 hx₀' hy₀) = z ⊚ₛ ofMap 𝒜 hx₀' hx₀ α :=
  (mapHom_eq_comp _ _ _).trans (one_comp _)

end StableClassesOver

/-! ### Representations and their degrees -/

namespace GradedRepOver

variable (𝒜) in
/-- The pair `(0, 0)`. -/
abbrev zero : GradedRepOver 𝒜 := ⟨.zero G, zero_mem⟩

/-- The degree of a sum of representations. -/
theorem degree_sum (A B : GradedRepOver 𝒜) : (sum A B).degree = A.degree + B.degree :=
  (degree_add (toSum A B)).symm

/-- If `A + B = C + D` in `R(G) × ℤ`, then `E ⊕ A ⊕ B ≅ E ⊕ C ⊕ D` for some representation `E` of
  the
class; this is expressed by the isomorphism classes. -/
theorem exists_mk_add_eq {A B C D : GradedRepOver 𝒜}
    (h : A.degree + B.degree = C.degree + D.degree) :
    A.n + B.n = C.n + D.n ∧ ∃ E : GradedRepOver 𝒜, E.n = 0 ∧
      ComplexRepClass.mk E.rep + (ComplexRepClass.mk A.rep + ComplexRepClass.mk B.rep) =
        ComplexRepClass.mk E.rep + (ComplexRepClass.mk C.rep + ComplexRepClass.mk D.rep) := by
  refine ⟨Int.ofNat_injective ((Nat.cast_add _ _).trans ((congrArg Prod.snd h).trans
    (Nat.cast_add _ _).symm)), ?_⟩
  have h2 : classOf A.mem + classOf B.mem = classOf C.mem + classOf D.mem := congrArg Prod.fst h
  rw [← classOf_prod _ _ (prod_mem A.mem B.mem), ← classOf_prod _ _ (prod_mem C.mem D.mem)] at h2
  obtain ⟨W, hW, h3⟩ := (classOf_eq_iff _ _).1 h2
  have h4 := ComplexRepClass.mk_eq_mk_iff.2 h3
  simp only [ComplexRepClass.mk_prod] at h4
  exact ⟨⟨⟨W, 0⟩, hW⟩, rfl, h4⟩

/-- An admissible isomorphism exists if the isomorphism classes and the numbers agree. -/
theorem nonempty_sumIso {A B C : GradedRepOver 𝒜} (h : ComplexRepClass.mk A.rep +
    ComplexRepClass.mk B.rep = ComplexRepClass.mk C.rep) (hn : A.n + B.n = C.n) :
    Nonempty (SumIsoOver A B C) :=
  SumIso.nonempty_iff.2 ⟨ComplexRepClass.mk_eq_mk_iff.1 h, hn⟩

end GradedRepOver

namespace DegreePairOver

theorem degree_mk (A B : GradedRepOver 𝒜) : degree (A, B) = A.degree - B.degree := rfl

theorem degree_pairOf_eq {a b : 𝒜.RepGroup × ℤ} (h : a = b) :
    (StableOver.pairOf a).degree = (StableOver.pairOf b).degree := congrArg _ (congrArg _ h)

theorem shift_eq_transition {P Q : DegreePairOver 𝒜} {K X : PointedGSpace.{u} G}
    (D : DegreeHomOver P Q) (z : P.Classes K X) :
    D.shift K X z = transition K X D.degree_eq z := by
  obtain ⟨N, ⟨E⟩, ⟨E'⟩⟩ := exists_common D.degree_eq
  obtain ⟨F, -, hF⟩ := D.exists_comp E'
  exact eq_transition _ E E' ((hF K X z).symm.trans (by rw [F.shift_eq E]))

/-- Three pairs can be replaced by composable pairs of the same degrees. -/
theorem exists_composable₃ (P Q R : DegreePairOver 𝒜) : ∃ A B D E : GradedRepOver 𝒜,
    P.degree = degree (D, E) ∧ Q.degree = degree (B, D) ∧ R.degree = degree (A, B) := by
  obtain ⟨P₁, P₂⟩ := P
  obtain ⟨Q₁, Q₂⟩ := Q
  obtain ⟨R₁, R₂⟩ := R
  let s := GradedRepOver.sum (𝒜 := 𝒜)
  refine ⟨s (s P₁ Q₁) R₁, s (s P₁ Q₁) R₂, s (s P₁ Q₂) R₂, s (s P₂ Q₂) R₂, ?_, ?_, ?_⟩ <;>
  · simp only [degree_mk, s, GradedRepOver.degree_sum]
    abel

/-- Two pairs can be replaced by composable pairs of the same degrees. -/
theorem exists_composable (P Q : DegreePairOver 𝒜) : ∃ A B D : GradedRepOver 𝒜,
    P.degree = degree (B, D) ∧ Q.degree = degree (A, B) := by
  obtain ⟨A, B, D, -, -, h, h'⟩ := exists_composable₃ P P Q
  exact ⟨A, B, D, h, h'⟩

end DegreePairOver

/-! ### The sum of the groups of all degrees -/

variable (𝒜) in
/-- **The sum** `⨁ ω_aᴳ(K; X)` of the groups of all degrees `a ∈ R(G) × ℤ`, for the class `𝒜`. -/
abbrev ClassSumOver (K X : PointedGSpace.{u} G) : Type _ :=
  ⨁ a : 𝒜.RepGroup × ℤ, Classes K X (StableOver.pairOf a)

namespace ClassSumOver

variable {K : PointedGSpace.{u} G} {P Q : DegreePairOver 𝒜}

open scoped Classical in
variable (K) in
/-- The inclusion of the group of degree `a`. -/
def ofDegree (X : PointedGSpace.{u} G) (a : 𝒜.RepGroup × ℤ) :
    Classes K X (StableOver.pairOf a) →+ ClassSumOver 𝒜 K X :=
  DirectSum.of (fun a ↦ Classes K X (StableOver.pairOf a)) a

theorem ofDegree_transition {X : PointedGSpace.{u} G} {a b : 𝒜.RepGroup × ℤ} (h : a = b)
    (z : (StableOver.pairOf a).Classes K X) (h' : (StableOver.pairOf a).degree =
      (StableOver.pairOf b).degree) :
    ofDegree K X b (transition K X h' z) = ofDegree K X a z := by
  subst h
  exact congrArg (ofDegree K X a) (transition_refl h' z)

/-- **The element of `⨁ ω_aᴳ(K; X)`** of degree `U - V` which is given by an element of
`ω₀ᴳ(S^U ∧ K; S^V ∧ X)`. -/
def degreeClass (P : DegreePairOver 𝒜) {X : PointedGSpace.{u} G} :
    P.Classes K X →+ ClassSumOver 𝒜 K X :=
  (ofDegree K X P.degree).comp
    (transition K X (StableOver.degree_pairOf P.degree).symm).toAddMonoidHom

theorem degreeClass_apply {X : PointedGSpace.{u} G} (z : P.Classes K X) : degreeClass P z =
    ofDegree K X P.degree (transition K X (StableOver.degree_pairOf P.degree).symm z) := rfl

theorem degreeClass_pairOf {X : PointedGSpace.{u} G} (a : 𝒜.RepGroup × ℤ)
    (z : (StableOver.pairOf a).Classes K X) : degreeClass (StableOver.pairOf a) z = ofDegree K X a
      z :=
  ofDegree_transition (StableOver.degree_pairOf a).symm z _

/-- **The element depends only on the class in the group of the degree** `U - V`. -/
theorem degreeClass_transition {X : PointedGSpace.{u} G} (h : P.degree = Q.degree)
    (z : P.Classes K X) : degreeClass Q (transition K X h z) = degreeClass P z := by
  refine Eq.trans (congrArg (ofDegree K X Q.degree) ?_)
    (ofDegree_transition h _ (DegreePairOver.degree_pairOf_eq h))
  exact (transition_trans _ _ _).trans (transition_trans _ _ _).symm

theorem degreeClass_shift {X : PointedGSpace.{u} G} (D : DegreeHomOver P Q) (z : P.Classes K X) :
    degreeClass Q (D.shift K X z) = degreeClass P z := by
  rw [DegreePairOver.shift_eq_transition, degreeClass_transition]

end ClassSumOver

namespace DegreePairOver

open ClassSumOver

variable {X Y Z : PointedGSpace.{u} G}

/-- **The shift maps are compatible with composition.** -/
theorem shift_comp {A B D A' B' D' E : GradedRepOver 𝒜}
    (φ : SumIsoOver E A A') (χ : SumIsoOver E B B') (ψ : SumIsoOver E D D')
    (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)) :
    (⟨E, φ, ψ⟩ : DegreeHomOver (A, D) (A', D')).shift X Z (w ⊚ₛ z) =
      (⟨E, χ, ψ⟩ : DegreeHomOver (B, D) (B', D')).shift Y Z w ⊚ₛ
        (⟨E, φ, χ⟩ : DegreeHomOver (A, B) (A', B')).shift X Y z := by
  obtain ⟨M, hM, d, c, rfl, rfl⟩ := StableClassesOver.exists_common_rep w z
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', rfl⟩ := Quotient.exists_rep d
  refine (congrArg _ (comp_stableClassOver hM _ _)).trans
    ((shift_stableClassOver hM _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun y z ↦ y ⊚ₛ z) (shift_stableClassOver hM f')
    (shift_stableClassOver hM f)).symm
  refine Eq.trans ?_ (comp_stableClassOver hM _ _).symm
  refine congrArg (fun k ↦ stableClassOver hM (.mk k)) (eq_repShiftMap _ fun a w ↦ ?_).symm
  exact (congrArg _ (repShiftMap_insShift f a w)).trans (repShiftMap_insShift f' a _)

/-- If `A - B = A' - B'` and `B - D = B' - D'` in `R(G) × ℤ`, then two sums `E ⊕ -` and `E' ⊕ -`
identify the triples `(A, B, D)` and `(A', B', D')`: the representations agree after a further sum
with a representation `W`, and one can take `E = W ⊕ B'` and `E' = W ⊕ B`. -/
theorem exists_common_triple {A B D A' B' D' : GradedRepOver 𝒜}
    (h : degree (B, D) = degree (B', D')) (h' : degree (A, B) = degree (A', B')) :
    ∃ E E' A₁ B₁ D₁ : GradedRepOver 𝒜, Nonempty (SumIsoOver E A A₁) ∧
      Nonempty (SumIsoOver E B B₁) ∧ Nonempty (SumIsoOver E D D₁) ∧
      Nonempty (SumIsoOver E' A' A₁) ∧ Nonempty (SumIsoOver E' B' B₁) ∧
        Nonempty (SumIsoOver E' D' D₁) := by
  obtain ⟨hn, W₁, hW₁, h₁⟩ := GradedRepOver.exists_mk_add_eq (A := B) (B := D') (C := B') (D := D)
    (sub_eq_sub_iff_add_eq_add.1 h)
  obtain ⟨hn', W₂, hW₂, h₂⟩ := GradedRepOver.exists_mk_add_eq (A := A) (B := B') (C := A') (D := B)
    (sub_eq_sub_iff_add_eq_add.1 h')
  let W := GradedRepOver.sum W₁ W₂
  let E := GradedRepOver.sum W B'
  let E' := GradedRepOver.sum W B
  have hE : ComplexRepClass.mk E.rep = ComplexRepClass.mk W₁.rep + ComplexRepClass.mk W₂.rep +
      ComplexRepClass.mk B'.rep := rfl
  have hE' : ComplexRepClass.mk E'.rep = ComplexRepClass.mk W₁.rep + ComplexRepClass.mk W₂.rep +
      ComplexRepClass.mk B.rep := rfl
  have hEn : E.n = B'.n := by
    change W₁.n + W₂.n + B'.n = _
    omega
  have hEn' : E'.n = B.n := by
    change W₁.n + W₂.n + B.n = _
    omega
  have hs : ∀ F : GradedRepOver 𝒜, ComplexRepClass.mk (GradedRepOver.sum E F).rep =
      ComplexRepClass.mk E.rep + ComplexRepClass.mk F.rep := fun F ↦ rfl
  have hsn : ∀ F : GradedRepOver 𝒜, (GradedRepOver.sum E F).n = E.n + F.n := fun F ↦ rfl
  have φ : Nonempty (SumIsoOver E' A' (GradedRepOver.sum E A)) := by
    refine GradedRepOver.nonempty_sumIso ?_ (by rw [hsn]; omega)
    rw [hs, hE, hE']
    calc _ = ComplexRepClass.mk W₁.rep + (ComplexRepClass.mk W₂.rep +
          (ComplexRepClass.mk A'.rep + ComplexRepClass.mk B.rep)) := by abel
      _ = _ := by rw [← h₂]; abel
  have χ : Nonempty (SumIsoOver E' B' (GradedRepOver.sum E B)) := by
    refine GradedRepOver.nonempty_sumIso ?_ (by rw [hsn]; omega)
    rw [hs, hE, hE']
    abel
  have ψ : Nonempty (SumIsoOver E' D' (GradedRepOver.sum E D)) := by
    refine GradedRepOver.nonempty_sumIso ?_ (by rw [hsn]; omega)
    rw [hs, hE, hE']
    calc _ = ComplexRepClass.mk W₂.rep + (ComplexRepClass.mk W₁.rep +
          (ComplexRepClass.mk B.rep + ComplexRepClass.mk D'.rep)) := by abel
      _ = _ := by rw [h₁]; abel
  exact ⟨E, E', _, _, _, ⟨GradedRepOver.toSum E A⟩, ⟨GradedRepOver.toSum E B⟩,
    ⟨GradedRepOver.toSum E D⟩, φ, χ, ψ⟩

/-- **The element of a composite** depends only on the elements of the two stable maps. -/
theorem degreeClass_comp_transition {A B D A' B' D' : GradedRepOver 𝒜}
    (h : degree (B, D) = degree (B', D')) (h' : degree (A, B) = degree (A', B'))
    (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)) :
    ClassSumOver.degreeClass (A', D') (transition Y Z h w ⊚ₛ transition X Y h' z) =
      ClassSumOver.degreeClass (A, D) (w ⊚ₛ z) := by
  obtain ⟨E, E', A₁, B₁, D₁, ⟨φ₀⟩, ⟨χ₀⟩, ⟨ψ₀⟩, ⟨φ⟩, ⟨χ⟩, ⟨ψ⟩⟩ := exists_common_triple h h'
  rw [← ClassSumOver.degreeClass_shift (⟨E', φ, ψ⟩ : DegreeHomOver (A', D') (A₁, D₁)),
    ← ClassSumOver.degreeClass_shift (⟨E, φ₀, ψ₀⟩ : DegreeHomOver (A, D) (A₁, D₁)),
    shift_comp φ χ ψ, shift_comp φ₀ χ₀ ψ₀]
  have h1 := transition_spec (K := Y) (X := Z) h (⟨E, χ₀, ψ₀⟩ : DegreeHomOver (B, D) (B₁, D₁))
    (⟨E', χ, ψ⟩ : DegreeHomOver (B', D') (B₁, D₁)) w
  have h2 := transition_spec (K := X) (X := Y) h' (⟨E, φ₀, χ₀⟩ : DegreeHomOver (A, B) (A₁, B₁))
    (⟨E', φ, χ⟩ : DegreeHomOver (A', B') (A₁, B₁)) z
  rw [h1, h2]

variable (X) in
/-- The class of the identity of `S^A ∧ X`. -/
def idClass (A : GradedRepOver 𝒜) : Classes X X (A, A) := one 𝒜 _

/-- The element of the class of the identity does not depend on `A`. -/
theorem degreeClass_idClass (A : GradedRepOver 𝒜) : ClassSumOver.degreeClass (A, A) (idClass X A) =
    ClassSumOver.degreeClass (GradedRepOver.zero 𝒜, GradedRepOver.zero 𝒜)
      (idClass X (GradedRepOver.zero 𝒜)) := by
  let φ : SumIsoOver A (GradedRepOver.zero 𝒜) A := ⟨LinearEquiv.prodUnique (M₂ := PUnit), fun _ _ ↦
    rfl, rfl⟩
  let D : DegreeHomOver (GradedRepOver.zero 𝒜, GradedRepOver.zero 𝒜) (A, A) := ⟨A, φ, φ⟩
  rw [← ClassSumOver.degreeClass_shift D]
  refine congrArg (ClassSumOver.degreeClass (A, A)) ((shift_stableClassOver line_mem _).trans
    ?_).symm
  refine congrArg (fun k ↦ stableClassOver line_mem (.mk k)) (eq_repShiftMap _ fun a w ↦ ?_).symm
  rw [repSmashMap_id, repSmashMap_id]
  rfl

end DegreePairOver

namespace ClassSumOver

variable {X Y Z T : PointedGSpace.{u} G}

@[elab_as_elim]
theorem induction_on {p : ClassSumOver 𝒜 X Y → Prop} (x : ClassSumOver 𝒜 X Y)
    (of : ∀ (P : DegreePairOver 𝒜) (z : P.Classes X Y), p (degreeClass P z))
    (add : ∀ x y, p x → p y → p (x + y)) : p x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact (map_zero (degreeClass (K := X) (X := Y)
    (GradedRepOver.zero 𝒜, GradedRepOver.zero 𝒜))) ▸ of _ 0
  | of a z => exact (degreeClass_pairOf a z) ▸ of _ z
  | add x y hx hy => exact add x y hx hy

open scoped Classical in
/-- A family of homomorphisms on the groups `ω_aᴳ(X; Y)` as a homomorphism on the sum. -/
def lift {B : Type*} [AddCommGroup B] (f : ∀ a, Classes X Y (StableOver.pairOf (𝒜 := 𝒜) a) →+ B) :
    ClassSumOver 𝒜 X Y →+ B := DirectSum.toAddMonoid f

theorem lift_ofDegree {B : Type*} [AddCommGroup B]
    (f : ∀ a, Classes X Y (StableOver.pairOf (𝒜 := 𝒜) a) →+ B) (a z) : lift f (ofDegree X Y a z) =
      f a z := by
  classical
  exact DirectSum.toAddMonoid_of f a z

/-- If a family of homomorphisms on the groups of all pairs is compatible with the canonical
isomorphisms, then the homomorphism on the sum has the given values on all pairs. -/
theorem lift_degreeClass {B : Type*} [AddCommGroup B] (f : ∀ P : DegreePairOver 𝒜, P.Classes X Y →+
    B)
    (hf : ∀ {P Q : DegreePairOver 𝒜} (h : P.degree = Q.degree) z, f Q (transition X Y h z) = f P z)
    (P : DegreePairOver 𝒜) (z : P.Classes X Y) :
    lift (fun a ↦ f (StableOver.pairOf a)) (degreeClass P z) = f P z := by
  rw [degreeClass_apply, lift_ofDegree]
  exact hf _ z

/-! ### Composition -/

/-- The first representation of the chosen composable pairs of the degrees `a` and `b`. -/
def compSource (P Q : DegreePairOver 𝒜) : GradedRepOver 𝒜 :=
    (DegreePairOver.exists_composable P Q).choose

/-- The second representation of the chosen composable pairs. -/
def compMiddle (P Q : DegreePairOver 𝒜) : GradedRepOver 𝒜 :=
    (DegreePairOver.exists_composable P Q).choose_spec.choose

/-- The third representation of the chosen composable pairs. -/
def compTarget (P Q : DegreePairOver 𝒜) : GradedRepOver 𝒜 :=
  (DegreePairOver.exists_composable P Q).choose_spec.choose_spec.choose

theorem compSpec (P Q : DegreePairOver 𝒜) :
    P.degree = degree (compMiddle P Q, compTarget P Q) ∧
      Q.degree = degree (compSource P Q, compMiddle P Q) :=
  (DegreePairOver.exists_composable P Q).choose_spec.choose_spec.choose_spec

/-- The composition of the stable maps of two pairs, with values in the sum of the groups. -/
def pairComp (P Q : DegreePairOver 𝒜) : P.Classes Y Z →+ Q.Classes X Y →+ ClassSumOver 𝒜 X Z :=
  ((AddMonoidHom.compHom (degreeClass (compSource P Q, compTarget P Q))).comp
    ((compHom.comp
      (transition Y Z (Q := (compMiddle P Q, compTarget P Q)) (compSpec P Q).1).toAddMonoidHom)
        )).compl₂ (transition X Y (Q := (compSource P Q, compMiddle P Q))
          (compSpec P Q).2).toAddMonoidHom

theorem pairComp_eq {A B D : GradedRepOver 𝒜} {P Q : DegreePairOver 𝒜}
    (h : P.degree = degree (B, D))
    (h' : Q.degree = degree (A, B)) (w : P.Classes Y Z) (z : Q.Classes X Y) :
    pairComp P Q w z = degreeClass (A, D)
      (transition Y Z h w ⊚ₛ transition X Y h' z) := by
  have h1 := degreeClass_comp_transition (h.symm.trans (compSpec P Q).1)
    (h'.symm.trans (compSpec P Q).2) (transition Y Z h w) (transition X Y h' z)
  rw [transition_trans, transition_trans] at h1
  exact h1

/-- **The composition** `⨁ ω_aᴳ(Y; Z) × ⨁ ω_bᴳ(X; Y) → ⨁ ω_cᴳ(X; Z)`. -/
def comp : ClassSumOver 𝒜 Y Z →+ ClassSumOver 𝒜 X Y →+ ClassSumOver 𝒜 X Z :=
  lift fun a ↦ AddMonoidHom.flip (lift fun b ↦ AddMonoidHom.flip (pairComp (StableOver.pairOf a)
    (StableOver.pairOf b)))

theorem comp_degreeClass_eq (P Q : DegreePairOver 𝒜) (w : P.Classes Y Z) (z : Q.Classes X Y) :
    comp (degreeClass P w) (degreeClass Q z) = pairComp P Q w z := by
  obtain ⟨A, B, D, h, h'⟩ := DegreePairOver.exists_composable P Q
  rw [degreeClass_apply, degreeClass_apply, comp, lift_ofDegree, AddMonoidHom.flip_apply,
    lift_ofDegree, AddMonoidHom.flip_apply, pairComp_eq h h',
    pairComp_eq ((StableOver.degree_pairOf _).trans h) ((StableOver.degree_pairOf _).trans h'),
      transition_trans,
    transition_trans]

/-- **The composite of composable stable maps** `z : S^A ∧ X → S^B ∧ Y` and
`w : S^B ∧ Y → S^D ∧ Z`. -/
theorem comp_degreeClass {A B D : GradedRepOver 𝒜} (w : Classes Y Z (B, D)) (z : Classes X Y (A, B))
    :
    comp (degreeClass (B, D) w) (degreeClass (A, B) z) =
      degreeClass (A, D) (w ⊚ₛ z) := by
  rw [comp_degreeClass_eq, pairComp_eq rfl rfl, transition_refl, transition_refl]

/-- Statements about two composable elements can be checked on composable stable maps. -/
theorem induction₂ {p : ClassSumOver 𝒜 Y Z → ClassSumOver 𝒜 X Y → Prop} (x : ClassSumOver 𝒜 Y Z)
    (y : ClassSumOver 𝒜 X Y)
    (of : ∀ (A B D : GradedRepOver 𝒜) (w : Classes Y Z (B, D)) (z : Classes X Y (A, B)),
      p (degreeClass (B, D) w) (degreeClass (A, B) z))
    (add_left : ∀ x x' y, p x y → p x' y → p (x + x') y)
    (add_right : ∀ x y y', p x y → p x y' → p x (y + y')) : p x y := by
  induction x using induction_on with
  | of P w =>
    induction y using induction_on with
    | of Q z =>
      obtain ⟨A, B, D, h, h'⟩ := DegreePairOver.exists_composable P Q
      rw [← degreeClass_transition h, ← degreeClass_transition h']
      exact of _ _ _ _ _
    | add y y' h h' => exact add_right _ _ _ h h'
  | add x x' h h' => exact add_left _ _ _ h h'

/-- **The composition is associative.** -/
theorem comp_assoc (x : ClassSumOver 𝒜 Z T) (y : ClassSumOver 𝒜 Y Z) (z : ClassSumOver 𝒜 X Y) :
    comp (comp x y) z = comp x (comp y z) := by
  induction x using induction_on with
  | of P x =>
    induction y using induction_on with
    | of Q y =>
      induction z using induction_on with
      | of R z =>
        obtain ⟨A, B, D, E, h, h', h''⟩ := DegreePairOver.exists_composable₃ P Q R
        rw [← degreeClass_transition h, ← degreeClass_transition h', ← degreeClass_transition h'',
          comp_degreeClass, comp_degreeClass, comp_degreeClass, comp_degreeClass,
          StableClassesOver.comp_assoc]
      | add z z' h h' => rw [map_add, map_add, map_add, h, h']
    | add y y' h h' =>
      simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add x x' h h' =>
    simp only [map_add, AddMonoidHom.add_apply, h, h']

variable (X) in
/-- The class of the identity. -/
def id : ClassSumOver 𝒜 X X := degreeClass (.zero 𝒜, .zero 𝒜) (DegreePairOver.idClass X (.zero 𝒜))

theorem id_eq (A : GradedRepOver 𝒜) : id X = degreeClass (A, A) (DegreePairOver.idClass X A) :=
  (DegreePairOver.degreeClass_idClass A).symm

theorem id_comp (x : ClassSumOver 𝒜 X Y) : comp (id Y) x = x := by
  induction x using induction_on with
  | of P x =>
    obtain ⟨A, B⟩ := P
    rw [id_eq B, comp_degreeClass]
    exact congrArg _ (one_comp x)
  | add x y h h' => rw [map_add, h, h']

theorem comp_id (x : ClassSumOver 𝒜 X Y) : comp x (id X) = x := by
  induction x using induction_on with
  | of P x =>
    obtain ⟨A, B⟩ := P
    rw [id_eq A, comp_degreeClass]
    exact congrArg _ (comp_one x)
  | add x y h h' => rw [map_add, AddMonoidHom.add_apply, h, h']

/-! ### Induced maps -/

section Maps

variable {X' Y' Z' : PointedGSpace.{u} G}

/-- The map of the classes of one pair which is induced by `f : X' → X`. -/
def pairPull (f : X' ⟶ X) (P : DegreePairOver 𝒜) : P.Classes X Y →+ P.Classes X' Y :=
  StableClassesOver.mapHom (repSmashMap X'.smul_pt X.smul_pt P.1.Space (map f))
    (PointedEquivariantMap.id G Smash.base)

theorem repSmashMap_id_hom (X : PointedGSpace.{u} G) (W : GradedRepOver 𝒜) :
    repSmashMap X.smul_pt X.smul_pt W.Space (map (𝟙 X)) = .id G Smash.base := repSmashMap_id

/-- **The map** `⨁ ω_aᴳ(X; Y) → ⨁ ω_aᴳ(X; Y')` of a pointed `G`-map `g : Y → Y'`. -/
def push (g : Y ⟶ Y') : ClassSumOver 𝒜 X Y →+ ClassSumOver 𝒜 X Y' :=
  lift fun a ↦ (degreeClass (StableOver.pairOf a)).comp (StableOver.classesMap (StableOver.pairOf a)
    g)

/-- **The map** `⨁ ω_aᴳ(X; Y) → ⨁ ω_aᴳ(X'; Y)` of a pointed `G`-map `f : X' → X`. -/
def pull (f : X' ⟶ X) : ClassSumOver 𝒜 X Y →+ ClassSumOver 𝒜 X' Y :=
  lift fun a ↦ (degreeClass (StableOver.pairOf a)).comp (pairPull f (StableOver.pairOf a))

theorem push_degreeClass (g : Y ⟶ Y') (P : DegreePairOver 𝒜) (z : P.Classes X Y) :
    push g (degreeClass P z) = degreeClass P (StableOver.classesMap P g z) :=
  lift_degreeClass (fun P ↦ (degreeClass P).comp (StableOver.classesMap P g)) (fun {P Q} h z ↦ by
    have h1 := transition_map h (𝟙 X) g z
    rw [repSmashMap_id_hom, repSmashMap_id_hom] at h1
    exact (congrArg (degreeClass Q) h1.symm).trans (degreeClass_transition h _)) P z

theorem pull_degreeClass (f : X' ⟶ X) (P : DegreePairOver 𝒜) (z : P.Classes X Y) :
    pull f (degreeClass P z) = degreeClass P (pairPull f P z) :=
  lift_degreeClass (fun P ↦ (degreeClass P).comp (pairPull f P)) (fun {P Q} h z ↦ by
    have h1 := transition_map h f (𝟙 Y) z
    rw [repSmashMap_id_hom, repSmashMap_id_hom] at h1
    exact (congrArg (degreeClass Q) h1.symm).trans (degreeClass_transition h (pairPull f P z)))
      P z

/-- Two homomorphisms agree if they agree on the elements of stable maps. -/
theorem addHom_ext {B : Type*} [AddCommGroup B] {f g : ClassSumOver 𝒜 X Y →+ B}
    (h : ∀ (P : DegreePairOver 𝒜) (z : P.Classes X Y), f (degreeClass P z) = g (degreeClass P z)) :
    f = g :=
  AddMonoidHom.ext fun x ↦ induction_on x h fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]

theorem push_comp (g : Z ⟶ Z') (x : ClassSumOver 𝒜 Y Z) (y : ClassSumOver 𝒜 X Y) :
    push g (comp x y) = comp (push g x) y := by
  induction x, y using induction₂ with
  | of A B D w z =>
    rw [comp_degreeClass, push_degreeClass, push_degreeClass, comp_degreeClass]
    refine congrArg _ ((mapHom_left_eq_comp _ _).trans ?_)
    exact (StableClassesOver.comp_assoc _ _ _).symm.trans
      (congrArg (fun y ↦ y ⊚ₛ z) (mapHom_left_eq_comp _ w).symm)
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem pull_comp (f : X' ⟶ X) (x : ClassSumOver 𝒜 Y Z) (y : ClassSumOver 𝒜 X Y) :
    pull f (comp x y) = comp x (pull f y) := by
  induction x, y using induction₂ with
  | of A B D w z =>
    rw [comp_degreeClass, pull_degreeClass, pull_degreeClass, comp_degreeClass]
    refine congrArg _ ((mapHom_right_eq_comp _ _).trans ?_)
    exact (StableClassesOver.comp_assoc _ _ _).trans
      (congrArg (fun y ↦ w ⊚ₛ y) (mapHom_right_eq_comp _ z).symm)
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem comp_push (f : Y ⟶ Y') (x : ClassSumOver 𝒜 Y' Z) (y : ClassSumOver 𝒜 X Y) :
    comp x (push f y) = comp (pull f x) y := by
  induction x using induction_on with
  | of P w =>
    induction y using induction_on with
    | of Q z =>
      obtain ⟨A, B, D, h, h'⟩ := DegreePairOver.exists_composable P Q
      rw [← degreeClass_transition h, ← degreeClass_transition h', push_degreeClass,
        pull_degreeClass, comp_degreeClass, comp_degreeClass]
      refine congrArg _ (Eq.trans (congrArg (fun y ↦ _ ⊚ₛ y) (mapHom_left_eq_comp _ _)) ?_)
      exact (StableClassesOver.comp_assoc _ _ _).symm.trans
        (congrArg (fun y ↦ y ⊚ₛ _) (mapHom_right_eq_comp _ _).symm)
    | add y y' h h' => simp only [map_add, h, h']
  | add x x' h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']

theorem pull_pull {X'' : PointedGSpace.{u} G} (f : X' ⟶ X) (f' : X'' ⟶ X') (x : ClassSumOver 𝒜 X Y)
    :
    pull f' (pull f x) = pull (f' ≫ f) x := by
  induction x using induction_on with
  | of P z =>
    rw [pull_degreeClass, pull_degreeClass, pull_degreeClass]
    refine congrArg _ ((StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_)
    exact congrArg (fun k ↦ StableClassesOver.mapHom k _ z) (Smash.map_ext fun _ _ ↦ rfl)
  | add x y h h' => simp only [map_add, h, h']

theorem pull_id (x : ClassSumOver 𝒜 X Y) : pull (𝟙 X) x = x := by
  induction x using induction_on with
  | of P z =>
    rw [pull_degreeClass]
    refine congrArg _ (Eq.trans ?_ (DFunLike.congr_fun StableClassesOver.mapHom_id z))
    exact congrArg (fun k ↦ StableClassesOver.mapHom k _ z) (repSmashMap_id_hom X P.1)
  | add x y h h' => simp only [map_add, h, h']

theorem push_pull (f : X' ⟶ X) (g : Y ⟶ Y') (x : ClassSumOver 𝒜 X Y) :
    push g (pull f x) = pull f (push g x) := by
  induction x using induction_on with
  | of P z =>
    rw [push_degreeClass, pull_degreeClass, pull_degreeClass, push_degreeClass]
    refine congrArg _ ((StableClassesOver.mapHom_mapHom _ _ _ _ _).trans ?_)
    exact (StableClassesOver.mapHom_mapHom (PointedEquivariantMap.id G Smash.base)
      (repSmashMap _ Y'.smul_pt P.2.Space (map g))
      (repSmashMap X'.smul_pt _ P.1.Space (map f)) (PointedEquivariantMap.id G Smash.base) z).symm
  | add x y h h' => simp only [map_add, h, h']

end Maps

end ClassSumOver

/-! ### The sign -/

/-- The sign `(-1)ⁿ` of the degree `(a, n) ∈ R(G) × ℤ` of a pair. -/
def DegreePairOver.sign (P : DegreePairOver 𝒜) : ℤ := (Int.negOnePow P.degree.2 : ℤˣ)

theorem DegreePairOver.sign_eq (P : DegreePairOver 𝒜) : P.sign = (-1) ^ (P.1.n + P.2.n) := by
  have h1 : P.degree.2 = ((P.1.n + P.2.n : ℕ) : ℤ) - 2 * (P.2.n : ℤ) := by
    change (P.1.n : ℤ) - (P.2.n : ℤ) = _
    push_cast
    ring
  rw [DegreePairOver.sign, h1, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one,
    Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val]
  rfl

theorem DegreePairOver.sign_mul_self (P : DegreePairOver 𝒜) : P.sign * P.sign = 1 := by
  rw [DegreePairOver.sign, ← Units.val_mul, Int.units_mul_self, Units.val_one]

/-! ### The involution -/

namespace ClassSumOver

variable {X X' Y Y' Z K : PointedGSpace.{u} G}

/-- **The involution** of `⨁ ω_a(X; Y)` with the value `(-1)ⁿ x` on the elements `x` of the degree
`(a, n) ∈ R(G) × ℤ`. -/
def sign : ClassSumOver 𝒜 X Y →+ ClassSumOver 𝒜 X Y :=
  lift fun a ↦ (StableOver.pairOf (𝒜 := 𝒜) a).sign • degreeClass (StableOver.pairOf a)

theorem sign_degreeClass (P : DegreePairOver 𝒜) (z : P.Classes X Y) :
    sign (degreeClass P z) = P.sign • degreeClass P z :=
  lift_degreeClass (fun P : DegreePairOver 𝒜 ↦ P.sign • degreeClass (K := X) (X := Y) P)
    (fun h z ↦ congrArg₂ (· • ·)
      (congrArg (fun d : 𝒜.RepGroup × ℤ ↦ ((Int.negOnePow d.2 : ℤˣ) : ℤ)) h.symm)
      (degreeClass_transition h z)) P z

theorem sign_sign (x : ClassSumOver 𝒜 X Y) : sign (sign x) = x := by
  induction x using induction_on with
  | of P z => rw [sign_degreeClass, map_zsmul, sign_degreeClass, smul_smul, P.sign_mul_self,
      one_smul]
  | add x y h h' => simp only [map_add, h, h']

/-- **The involution is multiplicative.** -/
theorem sign_comp (x : ClassSumOver 𝒜 Y Z) (y : ClassSumOver 𝒜 X Y) :
    sign (comp x y) = comp (sign x) (sign y) := by
  induction x, y using induction₂ with
  | of A B D w z =>
    have h1 : DegreePairOver.sign (A, D) = DegreePairOver.sign (B, D) * DegreePairOver.sign
      (A, B) := by
      have h2 : DegreePairOver.degree (A, D) = DegreePairOver.degree (B, D) + DegreePairOver.degree
        (A, B) :=
        ((add_comm _ _).trans (sub_add_sub_cancel A.degree B.degree D.degree)).symm
      rw [DegreePairOver.sign, h2, Prod.snd_add, Int.negOnePow_add, Units.val_mul]
      rfl
    rw [comp_degreeClass, sign_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul,
      map_zsmul, AddMonoidHom.smul_apply, comp_degreeClass, smul_smul, h1, mul_comm]
  | add_left x x' y h h' => simp only [map_add, AddMonoidHom.add_apply, h, h']
  | add_right x y y' h h' => simp only [map_add, h, h']

theorem sign_pull (f : X' ⟶ X) (x : ClassSumOver 𝒜 X Y) : sign (pull f x) = pull f (sign x) := by
  induction x using induction_on with
  | of P z => rw [pull_degreeClass, sign_degreeClass, sign_degreeClass, map_zsmul, pull_degreeClass]
  | add x y h h' => simp only [map_add, h, h']

theorem sign_id : sign (ClassSumOver.id X : ClassSumOver 𝒜 X X) = ClassSumOver.id X := by
  refine (sign_degreeClass _ _).trans ?_
  have h1 : DegreePairOver.sign ((.zero 𝒜, .zero 𝒜) : DegreePairOver 𝒜) = 1 := by
    rw [DegreePairOver.sign_eq]
    rfl
  rw [h1, one_smul]
  rfl

end ClassSumOver

end TopComb
