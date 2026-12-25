module

public import TopComb.ChernClasses.FrameSpaces
public import TopComb.SerrePages.LerayHirschBasis

/-!
# The Leray–Hirsch theorem in cohomology rings

Let `(P, P')` be a pair, `g : P → Y` a map and `c i ∈ H^{d i}(P, P'; K)`, `i ∈ I`, finitely many
classes with coefficients in a commutative ring `K`. If the Leray–Hirsch maps of the classes are
bijective in every degree, every element of `H*(P, P'; K)` is uniquely of the form
`∑ g^*(a i) ⌣ c i` with `a i ∈ H*(Y; K)` (`TopComb.bijective_pairClassSum`).

* `TopComb.FrameSpace.PairOver.bijective_pairClassSum`: this holds for a pair with frames over an
  arbitrary space `Y` if the classes restrict to a basis of the cohomology of the fibre;
* `TopComb.FrameSpace.PairOver.bijective_classSum`: the absolute case.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Module Set

namespace TopComb

variable {K : Type} [CommRing K]

/-- The indices of the classes of degree `p`. -/
def DegreeIndex {I : Type} (d : I → ℕ) (p : ℕ) : Type := {i // d i = p}

instance {I : Type} [Fintype I] (d : I → ℕ) (p : ℕ) : Fintype (DegreeIndex d p) :=
  inferInstanceAs (Fintype {i // d i = p})

/-- The members of degree `p` of a family of elements of different degrees. -/
def degreeFamily {I : Type} {d : I → ℕ} {H : ℕ → Type} (c : ∀ i, H (d i)) (p : ℕ)
    (i : DegreeIndex d p) : H p := i.2 ▸ c i.1

theorem map_degreeFamily {I : Type} {d : I → ℕ} {H H' : ℕ → Type} (f : ∀ p, H p → H' p)
    (c : ∀ i, H (d i)) (p : ℕ) (i : DegreeIndex d p) :
    f p (degreeFamily c p i) = degreeFamily (fun i ↦ f (d i) (c i)) p i := by
  obtain ⟨i, rfl⟩ := i
  rfl

section Pairs

open PairCohomology

variable {P : TopPair.{0}} {Y : TopCat.{0}} (g : P.fst ⟶ Y) {I : Type} [Fintype I] {d : I → ℕ}
  (c : ∀ i, PairCohomology.Group K P (d i))

/-- The map `(a i) ↦ ∑ g^*(a i) ⌣ c i` for relative classes `c i`. -/
def pairClassSum : (I → CohomologyRing K Y) →+ Total K P :=
  AddMonoidHom.mk' (fun a ↦ ∑ i, cohomologyRingMap g (a i) • of (d i) (c i)) fun a b ↦ by
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem pairClassSum_apply (a : I → CohomologyRing K Y) :
    pairClassSum g c a = ∑ i, cohomologyRingMap g (a i) • of (d i) (c i) := rfl

/-- If the Leray–Hirsch maps in the single degrees are bijective, every element of `H*(P, P'; K)` is
uniquely of the form `∑ g^*(a i) ⌣ c i`. -/
theorem bijective_pairClassSum (h : ∀ m, Function.Bijective (pairLerayHirsch (ModuleCat.of K K) P g
      (degreeFamily (H := PairCohomology.Group K P) c) m)) :
    Function.Bijective (pairClassSum g c) := by
  classical
  let e : I ≃ Σ p, DegreeIndex d p :=
    { toFun i := ⟨d i, ⟨i, rfl⟩⟩
      invFun s := s.2.1
      left_inv _ := rfl
      right_inv := by
        rintro ⟨_, ⟨i, rfl⟩⟩
        rfl }
  let φ (a : I → CohomologyRing K Y) : (Σ p, DegreeIndex d p) →₀ CohomologyRing K Y :=
    ∑ i, Finsupp.single (e i) (a i)
  have hφ (a) (i : I) : φ a (e i) = a i := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · exact Finsupp.single_eq_same
    · exact fun j _ hj ↦ Finsupp.single_eq_of_ne' fun h ↦ hj (e.injective h)
    · exact fun h ↦ (h (Finset.mem_univ i)).elim
  have hφ' : Function.Bijective φ := by
    refine ⟨fun a b hab ↦ funext fun i ↦ by rw [← hφ a, hab, hφ], fun f ↦ ⟨fun i ↦ f (e i), ?_⟩⟩
    refine Finsupp.ext fun s ↦ ?_
    obtain ⟨i, rfl⟩ := e.surjective s
    exact hφ _ i
  have key : ⇑(pairClassSum g c) = SerrePages.familyPairLerayHirsch g
      (degreeFamily (H := PairCohomology.Group K P) c) ∘ φ := funext fun a ↦ by
    rw [Function.comp_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (SerrePages.familyPairLerayHirsch_single g
        (degreeFamily (H := PairCohomology.Group K P) c) (e i) (a i)).symm
  rw [key]
  exact (SerrePages.bijective_familyPairLerayHirsch g _ h).comp hφ'

end Pairs

/-! ### Pairs with empty subspace -/

/-- The pair `(E, ∅)`. -/
abbrev emptyPair (E : TopCat.{0}) : TopPair.{0} := TopPair.ofSubset (X := E) ∅

instance (E : TopCat.{0}) : IsEmpty (emptyPair E).snd := ⟨fun x ↦ x.2⟩

/-- The map `Hⁿ(E, ∅; K) → Hⁿ(E; K)` is an isomorphism. -/
def emptyPairEquiv (K : Type) [CommRing K] (E : TopCat.{0}) (n : ℕ) :
    PairCohomology.Group K (emptyPair E) n ≃ₗ[K] CohomologyGroup K E n :=
  (asIso ((emptyPair E).singularCohomologyπ (ModuleCat.of K K) K
    (ModuleCat.of K K) n)).toLinearEquiv

theorem emptyPairEquiv_map {E F : TopCat.{0}} (f : emptyPair E ⟶ emptyPair F) (n : ℕ)
    (x : PairCohomology.Group K (emptyPair F) n) :
    emptyPairEquiv K E n (TopPair.singularCohomologyMap f n x) =
      cohomologyMap (TopPair.Hom.fst f) n (emptyPairEquiv K F n x) :=
  (ConcreteCategory.congr_hom (TopPair.singularCohomologyπ_naturality (R := ModuleCat.of K K)
    (k := K) (M := ModuleCat.of K K) f n) x).symm

theorem forget_of_emptyPair (E : TopCat.{0}) (n : ℕ)
    (x : PairCohomology.Group K (emptyPair E) n) :
    PairCohomology.forget K (emptyPair E) (PairCohomology.of n x) =
      cohomologyOf n (emptyPairEquiv K E n x) :=
  PairCohomology.forget_of n x

theorem bijective_forget_emptyPair (E : TopCat.{0}) :
    Function.Bijective (PairCohomology.forget K (emptyPair E)) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun n ↦ ?_
    refine (emptyPairEquiv K E n).injective ((PairCohomology.forget_apply x n).symm.trans ?_)
    exact (congrArg (fun y : CohomologyRing K E ↦ y n) hx).trans (map_zero _).symm
  · intro y
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add y z hy hz =>
      obtain ⟨a, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := hz
      exact ⟨a + b, map_add _ _ _⟩
    | of m b =>
      exact ⟨PairCohomology.of m ((emptyPairEquiv K E m).symm b), (forget_of_emptyPair E m _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ b))⟩

section Absolute

variable {E Y : TopCat.{0}} (g : E ⟶ Y) {I : Type} [Fintype I] {d : I → ℕ}
  (c : ∀ i, CohomologyGroup K E (d i))

/-- The map `(a i) ↦ ∑ g^*(a i) · c i`. -/
def classSum : (I → CohomologyRing K Y) →+ CohomologyRing K E :=
  AddMonoidHom.mk' (fun a ↦ ∑ i, cohomologyRingMap g (a i) * cohomologyOf (d i) (c i)) fun a b ↦ by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem classSum_apply (a : I → CohomologyRing K Y) :
    classSum g c a = ∑ i, cohomologyRingMap g (a i) * cohomologyOf (d i) (c i) := rfl

/-- The absolute sum is the image of the sum for the pair `(E, ∅)`. -/
theorem forget_pairClassSum (a : I → CohomologyRing K Y) : PairCohomology.forget K (emptyPair E)
      (pairClassSum (P := emptyPair E) g (fun i ↦ (emptyPairEquiv K E (d i)).symm (c i)) a) =
        classSum g c a := by
  refine (map_sum (PairCohomology.forget K (emptyPair E)) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine (PairCohomology.forget_smul _ _).trans ?_
  exact congrArg (cohomologyRingMap g (a i) * ·) ((forget_of_emptyPair E (d i) _).trans
    (congrArg _ (LinearEquiv.apply_symm_apply _ (c i))))

end Absolute

/-! ### Pairs with frames -/

namespace FrameSpace.PairOver

variable {G S X : Type} [TopologicalSpace G] [TopologicalSpace S] [TopologicalSpace X]
  {Φ : FrameSpace G S X} [PathConnectedSpace G] {I : Type} [Fintype I] {d : I → ℕ}

/-- **The Leray–Hirsch theorem for pairs with frames**, in the cohomology ring. If over some point
of every path component of `X` the classes restrict to a basis of the cohomology of the fibre, every
element of `H*(T, T'; K)` is uniquely of the form `∑ q^*(a i) ⌣ c i` with `a i ∈ H*(X; K)`. -/
theorem bijective_pairClassSum {R T : TopPair.{0}} {q : T.fst ⟶ TopCat.of X}
    (Ψ : Φ.PairOver R T q) (c : ∀ i, PairCohomology.Group K T (d i))
    (hc : ∀ x, ∃ s, Joined (Φ.proj s) x ∧ ∀ p, LinearIndependent K
        (degreeFamily (H := PairCohomology.Group K R)
          (fun i ↦ TopPair.singularCohomologyMap (Ψ.fibre s) (d i) (c i)) p) ∧
      ⊤ ≤ Submodule.span K (Set.range (degreeFamily (H := PairCohomology.Group K R)
          (fun i ↦ TopPair.singularCohomologyMap (Ψ.fibre s) (d i) (c i)) p))) :
    Function.Bijective (pairClassSum q c) := by
  refine TopComb.bijective_pairClassSum q c fun m ↦ Ψ.bijective_pairLerayHirsch _ (fun x ↦ ?_) m
  obtain ⟨s, hs, h⟩ := hc x
  refine ⟨s, hs, fun p ↦ ?_⟩
  have h₁ : (fun i ↦ TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K)
      (M := ModuleCat.of K K) (Ψ.fibre s) p (degreeFamily (H := PairCohomology.Group K T) c p i)) =
      degreeFamily (H := PairCohomology.Group K R)
        (fun i ↦ TopPair.singularCohomologyMap (Ψ.fibre s) (d i) (c i)) p :=
    funext fun i ↦ map_degreeFamily (H := PairCohomology.Group K T)
      (H' := PairCohomology.Group K R)
      (fun p ↦ TopPair.singularCohomologyMap (Ψ.fibre s) p) c p i
  rw [h₁]
  exact h p

/-- **The Leray–Hirsch theorem for spaces with frames**, in the cohomology ring. If over some point
of every path component of `X` the classes restrict to a basis of the cohomology of the fibre, every
element of `H*(T; K)` is uniquely of the form `∑ q^*(a i) · c i` with `a i ∈ H*(X; K)`. -/
theorem bijective_classSum {R T : TopCat.{0}} {q : T ⟶ TopCat.of X}
    (Ψ : Φ.PairOver (emptyPair R) (emptyPair T) q) (c : ∀ i, CohomologyGroup K T (d i))
    (hc : ∀ x, ∃ s, Joined (Φ.proj s) x ∧ ∀ p, LinearIndependent K
        (degreeFamily (H := CohomologyGroup K R)
          (fun i ↦ cohomologyMap (TopPair.Hom.fst (Ψ.fibre s)) (d i) (c i)) p) ∧
      ⊤ ≤ Submodule.span K (Set.range (degreeFamily (H := CohomologyGroup K R)
          (fun i ↦ cohomologyMap (TopPair.Hom.fst (Ψ.fibre s)) (d i) (c i)) p))) :
    Function.Bijective (classSum q c) := by
  have h₀ : ⇑(classSum q c) = PairCohomology.forget K (emptyPair T) ∘
      pairClassSum (P := emptyPair T) q (fun i ↦ (emptyPairEquiv K T (d i)).symm (c i)) :=
    funext fun a ↦ (forget_pairClassSum q c a).symm
  rw [h₀]
  refine (bijective_forget_emptyPair T).comp (Ψ.bijective_pairClassSum _ fun x ↦ ?_)
  obtain ⟨s, hs, h⟩ := hc x
  refine ⟨s, hs, fun p ↦ ?_⟩
  let f := degreeFamily (H := PairCohomology.Group K (emptyPair R)) (fun i ↦
    TopPair.singularCohomologyMap (Ψ.fibre s) (d i) ((emptyPairEquiv K T (d i)).symm (c i))) p
  have h₁ : emptyPairEquiv K R p ∘ f = degreeFamily (H := CohomologyGroup K R)
      (fun i ↦ cohomologyMap (TopPair.Hom.fst (Ψ.fibre s)) (d i) (c i)) p := by
    refine funext fun i ↦ (map_degreeFamily (H := PairCohomology.Group K (emptyPair R))
      (H' := CohomologyGroup K R) (fun p ↦ emptyPairEquiv K R p) _ p i).trans ?_
    refine congrArg (fun c' : ∀ i, CohomologyGroup K R (d i) ↦ degreeFamily c' p i)
      (funext fun i ↦ ?_)
    exact (emptyPairEquiv_map (Ψ.fibre s) (d i) _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ (c i)))
  have h₂ := h p
  rw [← h₁] at h₂
  change LinearIndependent K f ∧ ⊤ ≤ Submodule.span K (Set.range f)
  refine ⟨(LinearMap.linearIndependent_iff (emptyPairEquiv K R p).toLinearMap
    (LinearEquiv.ker _)).1 h₂.1, fun x _ ↦ ?_⟩
  have h₃ := h₂.2 (Submodule.mem_top (x := emptyPairEquiv K R p x))
  rw [Set.range_comp] at h₃
  obtain ⟨y, hy, hxy⟩ := (Submodule.span_image (emptyPairEquiv K R p).toLinearMap).le h₃
  exact (emptyPairEquiv K R p).injective hxy ▸ hy

end FrameSpace.PairOver

end TopComb
