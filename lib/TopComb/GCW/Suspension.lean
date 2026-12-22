module

public import TopComb.GCW.CellularChains
public import TopComb.GCW.Cylinder
public import TopComb.Homology.RelativeSuspension

/-!
# The suspension of equivariant cellular chains

T. tom Dieck, *Transformation Groups*, II(3.8), (3.9), for a discrete group `G`. For a relative
`G`-complex `(X, A)` let `(X*, A*) = (I, ∂I) × (X, A)` be its cylinder
(`TopComb.RelGCWComplex.cylinder`, the relative complex `(I × X, ∂I × X ∪ I × A)` with skeleta
`X*ₙ₊₁ = ∂I × X ∪ I × A ∪ I × Xₙ`). The suspension of pairs `σ_z` of
`TopComb.RelativeSuspension` followed by the inclusion `(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁) ⊆ (X*ₙ₊₁, X*ₙ)`
is a map `Cₙ(X, A) → Cₙ₊₁(X*, A*)` of cellular chain groups
(`TopComb.RelGCWComplex.cellularSuspension`) which anticommutes with the cellular differentials
(`TopComb.RelGCWComplex.cellularSuspension_d`, the diagram (3.8)).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology unitInterval

universe u

namespace TopComb

instance GCyl.instT2Space {X : Type*} [TopologicalSpace X] [T2Space X] : T2Space (GCyl X) :=
  inferInstanceAs (T2Space (I × X))

namespace RelGCWComplex

variable {G X : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace X]
  [T2Space X] [MulAction G X] [ContinuousSMul G X] {C D : Set X}
  (K : RelGCWComplex.{u, u} G C D) (R : Type u) [CommRing R]

theorem mem_skeletonLT_toRelCWComplex {n : ℕ} {x : X} :
    letI := K.toRelCWComplex
    x ∈ (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X) ↔ x ∈ K.skeletonLT n := by
  rw [K.coe_skeletonLT_toRelCWComplex]

/-- The `(n - 1)`-skeleton as a subset of the `n`-skeleton (of the classical structure). -/
def skelQ (n : ℕ) :
    letI := K.toRelCWComplex
    Set (TauCeti.skeletonPair C n).fst :=
  letI := K.toRelCWComplex
  Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)

/-- The skeletal pair `(Xₙ, Xₙ₋₁)` as a pair of a subset of `Xₙ`. -/
def skelIso (n : ℕ) :
    letI := K.toRelCWComplex
    TopPair.ofSubset (K.skelQ n) ≅ TauCeti.skeletonPair C n :=
  letI := K.toRelCWComplex
  TopPair.ofSubsetPreimageValIso (TauCeti.skeletonLT_subset_skeletonLT_succ C n)

/-- The inclusion `(I × Xₙ, ∂I × Xₙ ∪ I × Xₙ₋₁) ⊆ (X*ₙ₊₁, X*ₙ)` of pairs. -/
def suspPairMap (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    RelativeSuspension.pair (K.skelQ n) ⟶ TauCeti.skeletonPair {p : GCyl X | p.2 ∈ C} (n + 1) :=
  letI := K.toRelCWComplex
  letI := K.cylinder.toRelCWComplex
  TopPair.ofHom
    (TopCat.ofHom ⟨fun p ↦ ⟨(GCyl.homeomorphProd.symm (p.1, p.2.1) : GCyl X),
      (K.cylinder.mem_skeletonLT_toRelCWComplex (n := n + 1 + 1)).2
        (Or.inr ((K.mem_skeletonLT_toRelCWComplex).1 p.2.2))⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(GCyl.homeomorphProd.symm (p.1.1, p.1.2.1) : GCyl X),
      (K.cylinder.mem_skeletonLT_toRelCWComplex (n := n + 1)).2 (by
        rcases p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨Or.inl h, K.skeletonLT_subset _
            ((K.mem_skeletonLT_toRelCWComplex).1 p.1.2.2)⟩)
        · exact Or.inl (Or.inl ⟨Or.inr h, K.skeletonLT_subset _
            ((K.mem_skeletonLT_toRelCWComplex).1 p.1.2.2)⟩)
        · exact Or.inr ((K.mem_skeletonLT_toRelCWComplex).1 h))⟩, by fun_prop⟩) rfl

/-- **The suspension of cellular chains** `Cₙ(X, A) → Cₙ₊₁(X*, A*)`: the suspension of pairs
`σ_z : Hₙ(Xₙ, Xₙ₋₁) → Hₙ₊₁((I, ∂I) × (Xₙ, Xₙ₋₁))` followed by the inclusion into `(X*ₙ₊₁, X*ₙ)`
(T. tom Dieck, *Transformation Groups*, (3.8)). -/
def cellularSuspension (n : ℕ) :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    TauCeti.cellularChainGroup C (ModuleCat.of R R) n ⟶
      TauCeti.cellularChainGroup {p : GCyl X | p.2 ∈ C} (ModuleCat.of R R) (n + 1) :=
  letI := K.toRelCWComplex
  letI := K.cylinder.toRelCWComplex
  TopPair.singularHomologyMap (K.skelIso n).inv (ModuleCat.of R R) n ≫
    RelativeSuspension.suspension (K.skelQ n) (ModuleCat.of R R) n ≫
      TopPair.singularHomologyMap (K.suspPairMap n) (ModuleCat.of R R) (n + 1)


theorem aux_chain_eq {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    {P₁ P₂ P₃ P₄ P₅ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ : 𝒞}
    (a : P₁ ⟶ P₂) (s : P₂ ⟶ P₃) (k : P₃ ⟶ P₄) (dS : P₄ ⟶ P₅) (dT : P₁ ⟶ P₆) (b : P₆ ⟶ P₇)
    (s' : P₇ ⟶ P₈) (k' : P₈ ⟶ P₅) (oδ : P₃ ⟶ P₉) (χ₁ : P₉ ⟶ P₅) (iδ : P₂ ⟶ P₁₀)
    (ii : P₁₀ ⟶ P₁₁) (ss : P₁₁ ⟶ P₁₂) (ic : P₁₂ ⟶ P₉) (ψ₁ : P₁₀ ⟶ P₆) (sg : P₁₁ ⟶ P₇)
    (pg : P₁₂ ⟶ P₈) (H₁ : k ≫ dS = oδ ≫ χ₁) (H₂ : s ≫ oδ = -(iδ ≫ ii ≫ ss ≫ ic))
    (H₃ : dT = a ≫ iδ ≫ ψ₁) (H₄ : ψ₁ ≫ b = ii ≫ sg) (H₅ : sg ≫ s' = ss ≫ pg)
    (H₆ : pg ≫ k' = ic ≫ χ₁) :
    (a ≫ s ≫ k) ≫ dS = -(dT ≫ b ≫ s' ≫ k') := by
  rw [Category.assoc, Category.assoc, H₁, ← Category.assoc s, H₂, H₃]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc]
  rw [reassoc_of% H₄, reassoc_of% H₅, H₆]

section ChainMap

variable (n : ℕ)

/-- The `(n - 1)`-skeleton as a subset of the `(n + 1)`-skeleton. -/
def skelS :
    letI := K.toRelCWComplex
    Set (TauCeti.skeletonPair C (n + 1)).fst :=
  letI := K.toRelCWComplex
  Subtype.val ⁻¹' (Topology.RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)

theorem skelS_subset : K.skelS n ⊆ K.skelQ (n + 1) := by
  let := K.toRelCWComplex
  exact fun x hx ↦ TauCeti.skeletonLT_subset_skeletonLT_succ C n hx

/-- The skeleton map `Xₙ ⊆ Xₙ₊₁ ↦ Xₙ` on the subset `Xₙ` of `Xₙ₊₁`. -/
def skelRestrict :
    letI := K.toRelCWComplex
    TopCat.of (K.skelQ (n + 1)) ⟶ (TauCeti.skeletonPair C n).fst :=
  letI := K.toRelCWComplex
  TopCat.ofHom ⟨fun q ↦ ⟨q.1.1, q.2⟩, by fun_prop⟩

theorem mapsTo_skelRestrict :
    letI := K.toRelCWComplex
    Set.MapsTo (K.skelRestrict n) (RelativeSuspension.subQ (K.skelQ (n + 1)) (K.skelS n))
      (K.skelQ n) := fun _ h ↦ h

/-- The identification of the triple `(Xₙ₊₁, Xₙ, Xₙ₋₁)` of subsets of `Xₙ₊₁` with the skeletal
triple. -/
def triplePsi :
    letI := K.toRelCWComplex
    RelativeSuspension.innerTriple (K.skelS_subset n) ⟶ TauCeti.skeletonTriple C n :=
  letI := K.toRelCWComplex
  TauCeti.TopTriple.homMk (TopCat.ofHom ⟨fun s ↦ ⟨s.1.1, s.2⟩, by fun_prop⟩) (K.skelRestrict n)
    (𝟙 _) rfl rfl

/-- The inclusion of the triple `(I × Xₙ₊₁, ∂I × Xₙ₊₁ ∪ I × Xₙ, ∂I × Xₙ₊₁ ∪ I × Xₙ₋₁)` into the
skeletal triple `(X*ₙ₊₂, X*ₙ₊₁, X*ₙ)` of the cylinder. -/
def tripleChi :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    RelativeSuspension.outerTriple (K.skelS_subset n) ⟶
      TauCeti.skeletonTriple {p : GCyl X | p.2 ∈ C} (n + 1) :=
  letI := K.toRelCWComplex
  letI := K.cylinder.toRelCWComplex
  TauCeti.TopTriple.homMk
    (TopCat.ofHom ⟨fun p ↦ ⟨(GCyl.homeomorphProd.symm (p.1.1, p.1.2.1) : GCyl X),
      (K.cylinder.mem_skeletonLT_toRelCWComplex (n := n + 1)).2 (by
        rcases p.2 with h | h | h
        · exact Or.inl (Or.inl ⟨Or.inl h, K.skeletonLT_subset _
            ((K.mem_skeletonLT_toRelCWComplex).1 p.1.2.2)⟩)
        · exact Or.inl (Or.inl ⟨Or.inr h, K.skeletonLT_subset _
            ((K.mem_skeletonLT_toRelCWComplex).1 p.1.2.2)⟩)
        · exact Or.inr ((K.mem_skeletonLT_toRelCWComplex).1 h))⟩, by fun_prop⟩)
    (TopPair.Hom.snd (K.suspPairMap (n + 1))) (TopPair.Hom.fst (K.suspPairMap (n + 1))) rfl rfl

theorem outerPair_map_triplePsi :
    letI := K.toRelCWComplex
    TauCeti.TopTriple.outerPair.map (K.triplePsi n) = (K.skelIso (n + 1)).hom := by
  let := K.toRelCWComplex
  exact TopPair.hom_ext_of_fst _ TopPair.ofSubsetPreimageValIso_hom_fst.symm

theorem innerPair_map_triplePsi :
    letI := K.toRelCWComplex
    TauCeti.TopTriple.innerPair.map (K.triplePsi n) ≫ (K.skelIso n).inv =
      RelativeSuspension.innerIso (K.skelS_subset n) ≫
        RelativeSuspension.subsetMap (K.skelRestrict n) (K.mapsTo_skelRestrict n) := by
  let := K.toRelCWComplex
  refine TopPair.hom_ext_of_fst _ ?_
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, skelIso, TopPair.ofSubsetPreimageValIso_inv_fst]
  rfl

theorem outerPair_map_tripleChi :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    TauCeti.TopTriple.outerPair.map (K.tripleChi n) = K.suspPairMap (n + 1) :=
  TopPair.hom_ext_of_fst _ rfl

theorem innerPair_map_tripleChi :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    RelativeSuspension.innerIncl (K.skelS_subset n) ≫
        TauCeti.TopTriple.innerPair.map (K.tripleChi n) =
      RelativeSuspension.pairMap (K.skelRestrict n) (K.mapsTo_skelRestrict n) ≫
        K.suspPairMap n :=
  TopPair.hom_ext_of_fst _ rfl

/-- **tom Dieck II(3.8).** The suspension of cellular chains anticommutes with the cellular
differentials: `∂* σ = -σ ∂`, so that `(-1)ⁿ σ` is a chain map `C_*(X, A) → C_{*+1}(X*, A*)`. -/
theorem cellularSuspension_d :
    letI := K.toRelCWComplex
    letI := K.cylinder.toRelCWComplex
    K.cellularSuspension R (n + 1) ≫
        TauCeti.cellularDifferential {p : GCyl X | p.2 ∈ C} (ModuleCat.of R R) (n + 1) =
      -(TauCeti.cellularDifferential C (ModuleCat.of R R) n ≫ K.cellularSuspension R n) := by
  let := K.toRelCWComplex
  let := K.cylinder.toRelCWComplex
  rw [TauCeti.cellularDifferential_eq_singularHomologyδ,
    TauCeti.cellularDifferential_eq_singularHomologyδ, cellularSuspension, cellularSuspension]
  refine aux_chain_eq _ _ _ _ _ _ _ _
    ((RelativeSuspension.outerTriple (K.skelS_subset n)).singularHomologyδ _ (n + 2) (n + 1) rfl)
    (TopPair.singularHomologyMap (TauCeti.TopTriple.innerPair.map (K.tripleChi n)) _ (n + 1))
    ((RelativeSuspension.innerTriple (K.skelS_subset n)).singularHomologyδ _ (n + 1) n rfl)
    (TopPair.singularHomologyMap (RelativeSuspension.innerIso (K.skelS_subset n)) _ n)
    (RelativeSuspension.suspension (RelativeSuspension.subQ (K.skelQ (n + 1)) (K.skelS n)) _ n)
    (TopPair.singularHomologyMap (RelativeSuspension.innerIncl (K.skelS_subset n)) _ (n + 1))
    (TopPair.singularHomologyMap (TauCeti.TopTriple.innerPair.map (K.triplePsi n)) _ n)
    (TopPair.singularHomologyMap
      (RelativeSuspension.subsetMap (K.skelRestrict n) (K.mapsTo_skelRestrict n)) _ n)
    (TopPair.singularHomologyMap
      (RelativeSuspension.pairMap (K.skelRestrict n) (K.mapsTo_skelRestrict n)) _ (n + 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · have h := TauCeti.TopTriple.singularHomologyδ_naturality (K.tripleChi n) (ModuleCat.of R R)
      (n + 2) (n + 1) rfl
    rw [outerPair_map_tripleChi] at h
    exact h.symm
  · exact RelativeSuspension.suspension_comp_outerTriple_δ _ (K.skelS_subset n) n
  · have h := TauCeti.TopTriple.singularHomologyδ_naturality (K.triplePsi n) (ModuleCat.of R R)
      (n + 1) n rfl
    rw [outerPair_map_triplePsi] at h
    erw [h, ← Category.assoc, ← TopPair.singularHomologyMap_comp, Iso.inv_hom_id,
      TopPair.singularHomologyMap_id, Category.id_comp]
  · erw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
      innerPair_map_triplePsi]
  · exact RelativeSuspension.suspension_naturality _ (K.skelRestrict n) (K.mapsTo_skelRestrict n) n
  · exact ((TopPair.singularHomologyMap_comp ..).symm.trans
      (congrArg (fun f ↦ TopPair.singularHomologyMap f (ModuleCat.of R R) (n + 1))
        (K.innerPair_map_tripleChi n)).symm).trans (TopPair.singularHomologyMap_comp ..)

end ChainMap

end RelGCWComplex

end TopComb
