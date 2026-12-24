module

public import TopComb.BorelCech.GysinModule

/-!
# The Borel construction of trivial actions

Let `G` act trivially on `X`. The projection `E ×_G X → X` splits the restriction to the fibre.

* `BorelCech.traceSub`: the invariant subspace `A ∩ K` of an invariant subspace `K`.
* `BorelCech.fromFibre`: the map `Ȟⁿ(X, A; M) → Ȟⁿ_G(X, A; M)` for a trivial action, a
  multiplicative section of the restriction to the fibre.
* `BorelCech.totallyNonhomologous_of_trivial`: pairs with trivial action are totally nonhomologous
  to zero (Bredon, *Introduction to Compact Transformation Groups*, p. 373).
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TopComb.Cech TopComb.JoinStages Pointwise

universe v

namespace TopComb.BorelCech

variable {G : Type} [Group G] [TopologicalSpace G] {X : Type} [TopologicalSpace X] [MulAction G X]

/-- The invariant subspace `A ∩ K` of an invariant subspace `K`. -/
def traceSub (A K : SubMulAction G X) : SubMulAction G K :=
  ⟨Subtype.val ⁻¹' (A : Set X), fun g _ hx => A.smul_mem g hx⟩

section Projection

variable {E : Type} [TopologicalSpace E] [MulAction G E] (hG : ∀ (g : G) (x : X), g • x = x)

/-- **The projection** `E ×_G X → X` for a trivial action of `G` on `X`. -/
def trivialProj (E : Type) [TopologicalSpace E] [MulAction G E]
    (hG : ∀ (g : G) (x : X), g • x = x) : C(AssocSpace G E X, X) where
  toFun := Quotient.lift Prod.snd (by
    rintro x y ⟨g, rfl⟩
    exact hG g y.2)
  continuous_toFun := continuous_quot_lift _ continuous_snd

omit [TopologicalSpace G] in
theorem orbitSet_subset_preimage_trivialProj (A : Set X) :
    orbitSet G E A ⊆ trivialProj E hG ⁻¹' A := by
  rintro _ ⟨p, hp, rfl⟩
  exact hp

variable {R : Type v} [CommRing R] (A : Set X) (M : ModuleCat.{v} R)

/-- **The map** `Ȟⁿ(X, A; M) → Ȟⁿ(E ×_G X, E ×_G A; M)` of the projection `E ×_G X → X`, for a
trivial action of `G` on `X`. -/
def fromFibre (E : Type) [TopologicalSpace E] [MulAction G E] (hG : ∀ (g : G) (x : X), g • x = x)
    (A : Set X) (M : ModuleCat.{v} R) (n : ℕ) :
    Cech.cohomology PUnit.{1} X A M n ⟶ cohomologyOver G E X A M n :=
  Cech.cohomologyMap .rel M n (trivialProj E hG).continuous (punit_equivariant _)
    (orbitSet_subset_preimage_trivialProj hG A)

omit [TopologicalSpace G] in
/-- The projection splits the restriction to the fibre. -/
theorem fibreMapOver_fromFibre (e : E) (n : ℕ) (y : Cech.cohomology PUnit.{1} X A M n) :
    (fibreMapOver (G := G) e A M n).hom ((fromFibre E hG A M n).hom y) = y := by
  refine (cohomologyMap_cohomologyMap_apply M n (fibreIncl G X e).continuous
    (trivialProj E hG).continuous continuous_id (fun _ => rfl) (subset_preimage_fibreIncl _ A)
    (orbitSet_subset_preimage_trivialProj hG A) (preimage_id (s := A)).ge y).trans ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (Cech.cohomologyMap_id _ _ _)) y

omit [TopologicalSpace G] in
/-- The map of the projection is multiplicative. -/
theorem fromFibre_cup {M₁ M₂ M₃ : ModuleCat.{v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {A B C : Set X}
    (hC : C ⊆ A ∪ B) {p q n : ℕ} (h : p + q = n) (x : Cech.cohomology PUnit.{1} X A M₁ p)
    (y : Cech.cohomology PUnit.{1} X B M₂ q) :
    (fromFibre E hG C M₃ n).hom (Cech.cup μ hC h x y) =
      cup μ hC h ((fromFibre E hG A M₁ p).hom x) ((fromFibre E hG B M₂ q).hom y) :=
  Cech.cohomologyMap_cup (trivialProj E hG).continuous (fun _ _ => rfl) μ _ _ _ _ _ h x y

end Projection

/-- **Trivial actions are totally nonhomologous to zero**: the projection `EG ×_G X → X` splits the
restriction to the fibre (Bredon, *Introduction to Compact Transformation Groups*, p. 373, where
`F_G = F × BG`). -/
theorem totallyNonhomologous_of_trivial (hG : ∀ (g : G) (x : X), g • x = x) {R : Type v}
    [CommRing R] (A : Set X) (M : ModuleCat.{v} R) : TotallyNonhomologous G A M := fun n y =>
  ⟨(fromFibre (MilnorJoin G) hG A M n).hom y, fibreMapOver_fromFibre hG A M _ n y⟩

end TopComb.BorelCech
