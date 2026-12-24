module

public import TopComb.Homology.ExcisiveCouple
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import Mathlib.CategoryTheory.Abelian.Refinements

@[expose] public section

/-!
# The reduced Mayer–Vietoris sequence of an excisive couple

For an excisive couple `A`, `B` of subsets of a space `X` (`TopComb.IsExcisiveCouple`) the sequence
`⋯ ⟶ H̃ₖ₊₁(X) ⟶ H̃ₖ(A ∩ B) ⟶ H̃ₖ(A) ⊞ H̃ₖ(B) ⟶ H̃ₖ(X) ⟶ ⋯`
of reduced singular homology groups is exact, with first map `(i_A, -i_B)` and second map
`j_A + j_B`. If `A ∩ B` is nonempty, it ends with an epimorphism onto `H̃₀(X)`.

* `TopComb.IsExcisiveCouple.reducedδ`: the connecting morphism `H̃ₖ₊₁(X) ⟶ H̃ₖ(A ∩ B)`, the lift of
  the connecting morphism of the unreduced sequence (`TopComb.IsExcisiveCouple.reducedδ_ι`).
* `TopComb.IsExcisiveCouple.reduced_exact₁`, `reduced_exact₂`, `reduced_exact₃`: exactness at
  `H̃ₖ(A ∩ B)`, at `H̃ₖ(A) ⊞ H̃ₖ(B)` and at `H̃ₖ₊₁(X)`.
* `TopComb.IsExcisiveCouple.epi_reducedFromBiprod_zero`: the end of the sequence.
* `TopComb.IsExcisiveCouple.reducedδ_naturality`: naturality.
* `TopComb.IsExcisiveCouple.isIso_reducedδ`: the connecting morphism is an isomorphism if `A` and
  `B` have vanishing reduced homology in degrees `k` and `k + 1`.

Reference: A. Hatcher, *Algebraic Topology*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits TopCat AlgebraicTopology TauCeti

universe w v u

namespace TopComb

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- The inclusion `H̃ₖ(X) ⟶ Hₖ(X)` of reduced into ordinary homology, with target written as the
homology of the singular simplicial set. -/
private def redι (k : ℕ) (X : TopCat.{w}) :
    (reducedSingularHomologyFunctor R k).obj X ⟶ (toSSet.obj X).homology R k :=
  (reducedSingularHomologyι R k).app X

private instance (k : ℕ) (X : TopCat.{w}) : Mono (redι R k X) :=
  inferInstanceAs (Mono ((reducedSingularHomologyι R k).app X))

private instance (k : ℕ) (X : TopCat.{w}) : IsIso (redι R (k + 1) X) := by
  have : IsIso ((reducedSingularHomologySuccIso R k).hom.app X) := inferInstance
  rw [reducedSingularHomologySuccIso_hom] at this
  exact this

@[reassoc]
private theorem map_redι (k : ℕ) {X Y : TopCat.{w}} (f : X ⟶ Y) :
    (reducedSingularHomologyFunctor R k).map f ≫ redι R k Y =
      redι R k X ≫ SSet.homologyMap (toSSet.map f) R k :=
  (reducedSingularHomologyι R k).naturality f

/-- The augmentation `H₀(X) ⟶ R`. -/
private def aug (X : TopCat.{w}) : (toSSet.obj X).homology R 0 ⟶ R := X.singularHomology₀ε R

@[reassoc]
private theorem map_aug {X Y : TopCat.{w}} (f : X ⟶ Y) :
    SSet.homologyMap (toSSet.map f) R 0 ≫ aug R Y = aug R X :=
  singularHomologyMap_singularHomology₀ε R f

private theorem zero_obj (X : TopCat.{w}) :
    (reducedSingularHomologyFunctor R 0).obj X = kernel (aug R X) :=
  reducedSingularHomologyFunctor_zero_obj R X

private theorem redι_eq (X : TopCat.{w}) :
    redι R 0 X = eqToHom (zero_obj R X) ≫ kernel.ι (aug R X) :=
  reducedSingularHomologyι_zero_app R X

private theorem redι_aug (X : TopCat.{w}) : redι R 0 X ≫ aug R X = 0 := by
  rw [redι_eq, Category.assoc, kernel.condition, comp_zero]

private theorem exists_lift_zero {X : TopCat.{w}} {P : C} (x : P ⟶ (toSSet.obj X).homology R 0)
    (hx : x ≫ aug R X = 0) : ∃ x' : P ⟶ (reducedSingularHomologyFunctor R 0).obj X,
      x = x' ≫ redι R 0 X := by
  refine ⟨kernel.lift (aug R X) x hx ≫
    eqToHom (zero_obj R X).symm, ?_⟩
  rw [redι_eq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    kernel.lift_ι]

/-- A class with reduced image under some map is reduced. -/
private theorem exists_lift {k : ℕ} {X Y : TopCat.{w}} (f : X ⟶ Y) {P : C}
    (x : P ⟶ (toSSet.obj X).homology R k) (y : P ⟶ (reducedSingularHomologyFunctor R k).obj Y)
    (h : x ≫ SSet.homologyMap (toSSet.map f) R k = y ≫ redι R k Y) :
    ∃ x' : P ⟶ (reducedSingularHomologyFunctor R k).obj X, x = x' ≫ redι R k X := by
  cases k with
  | zero =>
    refine exists_lift_zero R x ?_
    rw [← map_aug R f, reassoc_of% h, redι_aug, comp_zero]
  | succ k => exact ⟨x ≫ inv (redι R (k + 1) X), by simp⟩

namespace IsExcisiveCouple

variable {X : TopCat.{w}} (A B : Set X)

/-- The first map `x ↦ (i_A x, -i_B x)` of the reduced Mayer–Vietoris sequence. -/
def reducedToBiprod (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (of ↥(A ∩ B)) ⟶
      (reducedSingularHomologyFunctor R k).obj (of A) ⊞
        (reducedSingularHomologyFunctor R k).obj (of B) :=
  biprod.lift
    ((reducedSingularHomologyFunctor R k).map
      (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))))
    (-(reducedSingularHomologyFunctor R k).map
      (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A)))))

/-- The second map `(x, y) ↦ j_A x + j_B y` of the reduced Mayer–Vietoris sequence. -/
def reducedFromBiprod (k : ℕ) :
    (reducedSingularHomologyFunctor R k).obj (of A) ⊞
        (reducedSingularHomologyFunctor R k).obj (of B) ⟶
      (reducedSingularHomologyFunctor R k).obj X :=
  biprod.desc ((reducedSingularHomologyFunctor R k).map (ofHom (ContinuousMap.subtypeVal A)))
    ((reducedSingularHomologyFunctor R k).map (ofHom (ContinuousMap.subtypeVal B)))

@[reassoc]
private theorem reducedToBiprod_map (k : ℕ) :
    reducedToBiprod R A B k ≫ biprod.map (redι R k (of A)) (redι R k (of B)) =
      redι R k (of ↥(A ∩ B)) ≫ toBiprod R A B k := by
  ext <;> simp [reducedToBiprod, map_redι]

@[reassoc]
private theorem reducedFromBiprod_redι (k : ℕ) :
    reducedFromBiprod R A B k ≫ redι R k X =
      biprod.map (redι R k (of A)) (redι R k (of B)) ≫ fromBiprod R A B k := by
  ext <;> simp [reducedFromBiprod, map_redι]

@[reassoc (attr := simp)]
theorem reducedToBiprod_fromBiprod (k : ℕ) :
    reducedToBiprod R A B k ≫ reducedFromBiprod R A B k = 0 := by
  rw [← cancel_mono (redι R k X), Category.assoc, reducedFromBiprod_redι,
    reducedToBiprod_map_assoc, toBiprod_fromBiprod, comp_zero, zero_comp]

variable {R A B} (h : IsExcisiveCouple R A B)

include h in
/-- The Mayer–Vietoris connecting morphism of an excisive couple restricts to reduced homology. -/
theorem exists_reducedδ (k : ℕ) :
    ∃ d : (reducedSingularHomologyFunctor R (k + 1)).obj X ⟶
        (reducedSingularHomologyFunctor R k).obj (of ↥(A ∩ B)),
      (reducedSingularHomologyι R (k + 1)).app X ≫ h.δ (k + 1) k =
        d ≫ (reducedSingularHomologyι R k).app (of ↥(A ∩ B)) := by
  change ∃ d, redι R (k + 1) X ≫ h.δ (k + 1) k = d ≫ redι R k (of ↥(A ∩ B))
  refine exists_lift R (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))) _ 0 ?_
  have := h.δ_toBiprod (k + 1) k =≫ biprod.fst
  rw [Category.assoc, SSet.mayerVietorisToBiprod_fst, zero_comp] at this
  rw [Category.assoc, this, comp_zero, zero_comp]

/-- The **reduced Mayer–Vietoris connecting morphism** `H̃ₖ₊₁(X) ⟶ H̃ₖ(A ∩ B)` of an excisive
couple. It lifts the connecting morphism of the unreduced sequence
(`TopComb.IsExcisiveCouple.reducedδ_ι`). -/
def reducedδ (k : ℕ) :
    (reducedSingularHomologyFunctor R (k + 1)).obj X ⟶
      (reducedSingularHomologyFunctor R k).obj (of ↥(A ∩ B)) :=
  (h.exists_reducedδ k).choose

@[reassoc]
private theorem reducedδ_redι (k : ℕ) :
    h.reducedδ k ≫ redι R k (of ↥(A ∩ B)) = redι R (k + 1) X ≫ h.δ (k + 1) k :=
  (h.exists_reducedδ k).choose_spec.symm

/-- The reduced connecting morphism is the restriction of the connecting morphism of the unreduced
Mayer–Vietoris sequence. -/
theorem reducedδ_ι (k : ℕ) :
    h.reducedδ k ≫ (reducedSingularHomologyι R k).app (of ↥(A ∩ B)) =
      (reducedSingularHomologyι R (k + 1)).app X ≫ h.δ (k + 1) k :=
  h.reducedδ_redι k

@[reassoc (attr := simp)]
theorem reducedδ_toBiprod (k : ℕ) : h.reducedδ k ≫ reducedToBiprod R A B k = 0 := by
  rw [← cancel_mono (biprod.map (redι R k (of A)) (redι R k (of B))), Category.assoc,
    reducedToBiprod_map, reducedδ_redι_assoc, h.δ_toBiprod (k + 1) k, comp_zero, zero_comp]

@[reassoc (attr := simp)]
theorem reducedFromBiprod_δ (k : ℕ) :
    reducedFromBiprod R A B (k + 1) ≫ h.reducedδ k = 0 := by
  rw [← cancel_mono (redι R k (of ↥(A ∩ B))), Category.assoc, reducedδ_redι,
    reducedFromBiprod_redι_assoc, h.fromBiprod_δ (k + 1) k, comp_zero, zero_comp]

/-- **Exactness of the reduced Mayer–Vietoris sequence at `H̃ₖ(A ∩ B)`.** -/
theorem reduced_exact₁ (k : ℕ) : (ShortComplex.mk _ _ (h.reducedδ_toBiprod k)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro P x hx
  dsimp only at x hx ⊢
  obtain ⟨P', π, hπ, x₁, hx₁⟩ := (h.exact₁ (k + 1) k).exact_up_to_refinements
    (x ≫ redι R k (of ↥(A ∩ B))) (by
      dsimp only
      rw [Category.assoc, ← reducedToBiprod_map, reassoc_of% hx, zero_comp])
  refine ⟨P', π, hπ, x₁ ≫ inv (redι R (k + 1) X), ?_⟩
  dsimp only at hx₁
  rw [← cancel_mono (redι R k (of ↥(A ∩ B)))]
  simp only [Category.assoc, reducedδ_redι, IsIso.inv_hom_id_assoc]
  exact hx₁

include h in
/-- **Exactness of the reduced Mayer–Vietoris sequence at `H̃ₖ(A) ⊞ H̃ₖ(B)`.** -/
theorem reduced_exact₂ (k : ℕ) :
    (ShortComplex.mk _ _ (reducedToBiprod_fromBiprod R A B k)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro P x hx
  dsimp only at x hx ⊢
  obtain ⟨P', π, hπ, x₁, hx₁⟩ := (h.exact₂ k).exact_up_to_refinements
    (x ≫ biprod.map (redι R k (of A)) (redι R k (of B))) (by
      dsimp only
      rw [Category.assoc, ← reducedFromBiprod_redι, reassoc_of% hx, zero_comp])
  dsimp only at x₁ hx₁
  obtain ⟨x', rfl⟩ := exists_lift R
    (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (t := B)))) x₁ (π ≫ x ≫ biprod.fst) (by
      have := hx₁ =≫ biprod.fst
      simp only [Category.assoc, biprod.map_fst, SSet.mayerVietorisToBiprod_fst] at this
      simpa only [Category.assoc] using this.symm)
  refine ⟨P', π, hπ, x', ?_⟩
  rw [← cancel_mono (biprod.map (redι R k (of A)) (redι R k (of B)))]
  simp only [Category.assoc, reducedToBiprod_map]
  simpa only [Category.assoc] using hx₁

/-- **Exactness of the reduced Mayer–Vietoris sequence at `H̃ₖ₊₁(X)`.** -/
theorem reduced_exact₃ (k : ℕ) : (ShortComplex.mk _ _ (h.reducedFromBiprod_δ k)).Exact := by
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro P x hx
  dsimp only at x hx ⊢
  obtain ⟨P', π, hπ, x₁, hx₁⟩ := (h.exact₃ (k + 1) k).exact_up_to_refinements
    (x ≫ redι R (k + 1) X) (by
      dsimp only
      rw [Category.assoc, ← reducedδ_redι, reassoc_of% hx, zero_comp])
  dsimp only at x₁ hx₁
  refine ⟨P', π, hπ, x₁ ≫ biprod.map (inv (redι R (k + 1) (of A)))
    (inv (redι R (k + 1) (of B))), ?_⟩
  rw [← cancel_mono (redι R (k + 1) X)]
  have hi : biprod.map (inv (redι R (k + 1) (of A))) (inv (redι R (k + 1) (of B))) ≫
      biprod.map (redι R (k + 1) (of A)) (redι R (k + 1) (of B)) = 𝟙 _ := by
    ext <;> simp
  simp only [Category.assoc, reducedFromBiprod_redι, reassoc_of% hi]
  exact hx₁

include h in
/-- The reduced Mayer–Vietoris sequence of an excisive couple with nonempty intersection ends with
an epimorphism `H̃₀(A) ⊞ H̃₀(B) ⟶ H̃₀(X)`. -/
theorem epi_reducedFromBiprod_zero (hne : (A ∩ B).Nonempty) :
    Epi (reducedFromBiprod R A B 0) := by
  obtain ⟨p, hp⟩ := hne
  let s : R ⟶ (toSSet.obj (of ↥(A ∩ B))).homology R 0 :=
    singularHomology₀Section R (X := of ↥(A ∩ B)) ⟨p, hp⟩
  have hs : s ≫ aug R (of ↥(A ∩ B)) = 𝟙 R :=
    singularHomology₀Section_singularHomology₀ε R _
  rw [epi_iff_surjective_up_to_refinements]
  intro P x
  have := h.epi_fromBiprod_zero
  obtain ⟨P', π, hπ, x₁, hx₁⟩ := surjective_up_to_refinements_of_epi (fromBiprod R A B 0)
    (x ≫ redι R 0 X)
  let iA := SSet.homologyMap (toSSet.map
    (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s := A) (t := B))))) R 0
  let iB := SSet.homologyMap (toSSet.map
    (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s := A) (t := B))))) R 0
  let jA := SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.subtypeVal A))) R 0
  let jB := SSet.homologyMap (toSSet.map (ofHom (ContinuousMap.subtypeVal B))) R 0
  have hij : iA ≫ jA = iB ≫ jB := by
    simp only [iA, jA, iB, jB, ← SSet.homologyMap_comp, ← Functor.map_comp]
    rfl
  let a := x₁ ≫ biprod.fst
  let b := x₁ ≫ biprod.snd
  have hab : π ≫ x ≫ redι R 0 X = a ≫ jA + b ≫ jB := by
    have hx : x₁ = a ≫ biprod.inl + b ≫ biprod.inr := by
      ext <;> simp [a, b]
    rw [hx₁, hx]
    simp only [Preadditive.add_comp, jA, jB, Category.assoc, SSet.inl_mayerVietorisFromBiprod,
      SSet.inr_mayerVietorisFromBiprod]
  have hε : a ≫ aug R (of A) + b ≫ aug R (of B) = 0 := by
    have := hab =≫ aug R X
    simp only [Category.assoc, redι_aug, comp_zero, Preadditive.add_comp, jA, jB, map_aug] at this
    exact this.symm
  let c := a ≫ aug R (of A) ≫ s
  obtain ⟨a', ha'⟩ := exists_lift_zero R (a - c ≫ iA) (by
    simp only [Preadditive.sub_comp, Category.assoc, iA, map_aug, c, hs, Category.comp_id,
      sub_self])
  obtain ⟨b', hb'⟩ := exists_lift_zero R (b + c ≫ iB) (by
    simp only [Preadditive.add_comp, Category.assoc, iB, map_aug, c, hs, Category.comp_id]
    rw [add_comm]; exact hε)
  refine ⟨P', π, hπ, biprod.lift a' b', ?_⟩
  have hl : biprod.lift a' b' ≫ biprod.map (redι R 0 (of A)) (redι R 0 (of B)) =
      (a - c ≫ iA) ≫ biprod.inl + (b + c ≫ iB) ≫ biprod.inr := by
    rw [ha', hb']; ext <;> simp
  have hsum : a ≫ jA + b ≫ jB = (a - c ≫ iA) ≫ jA + (b + c ≫ iB) ≫ jB := by
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Category.assoc, hij]
    abel
  rw [← cancel_mono (redι R 0 X), Category.assoc, Category.assoc, reducedFromBiprod_redι, hab,
    reassoc_of% hl, hsum, Preadditive.add_comp _ _ _ ((a - c ≫ iA) ≫ biprod.inl),
    Category.assoc (a - c ≫ iA), Category.assoc (b + c ≫ iB),
    SSet.inl_mayerVietorisFromBiprod, SSet.inr_mayerVietorisFromBiprod]

/-- The reduced connecting morphism is an isomorphism `H̃ₖ₊₁(X) ≅ H̃ₖ(A ∩ B)` if the reduced
homology of `A` and of `B` vanishes in degrees `k` and `k + 1`. -/
theorem isIso_reducedδ {k : ℕ}
    (hA₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (of A)))
    (hB₁ : IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (of B)))
    (hA₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of A)))
    (hB₀ : IsZero ((reducedSingularHomologyFunctor R k).obj (of B))) :
    IsIso (h.reducedδ k) := by
  have := (h.reduced_exact₃ k).mono_g (((biprod_isZero_iff _ _).2 ⟨hA₁, hB₁⟩).eq_of_src _ _)
  have := (h.reduced_exact₁ k).epi_f (((biprod_isZero_iff _ _).2 ⟨hA₀, hB₀⟩).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

variable {Y : TopCat.{w}} {A' B' : Set Y} (h' : IsExcisiveCouple R A' B') (f : X ⟶ Y)
  (hfA : Set.MapsTo f A A') (hfB : Set.MapsTo f B B')

/-- **Naturality of the reduced Mayer–Vietoris connecting morphism.** -/
@[reassoc]
theorem reducedδ_naturality (k : ℕ) :
    h.reducedδ k ≫ (reducedSingularHomologyFunctor R k).map (ofHom
        ⟨(hfA.inter_inter hfB).restrict, f.hom.continuous.restrict (hfA.inter_inter hfB)⟩) =
      (reducedSingularHomologyFunctor R (k + 1)).map f ≫ h'.reducedδ k := by
  rw [← cancel_mono (redι R k (of ↥(A' ∩ B'))), Category.assoc, Category.assoc, map_redι,
    reducedδ_redι, reducedδ_redι_assoc, map_redι_assoc,
    h.δ_naturality h' f hfA hfB (k + 1) k]

end IsExcisiveCouple

end TopComb
