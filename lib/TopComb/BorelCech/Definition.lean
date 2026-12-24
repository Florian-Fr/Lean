module

public import TopComb.Cech.EmbeddingConnecting
public import TopComb.AlexanderSpanier.BorelTautness
public import TopComb.ClassifyingSpaces.Circle.TorusModel

/-!
# Equivariant Čech cohomology through the Borel construction

For a topological group `G`, a `G`-space `X` and an invariant subset `A`, the equivariant Čech
cohomology `Ȟⁿ_G(X, A; M)` is the Čech cohomology of the pair `(EG ×_G X, EG ×_G A)`, where `EG` is
Milnor's countable join of copies of `G`. The coefficients `M` are constant.

This differs from `TopComb.CechBorel.cohomologyIn`, which is intended for finite groups and is
defined by invariant coverings of `X`, for coefficients in representations of `G`. For a finite
group `G`, a paracompact Hausdorff space `X`, a closed invariant subset `A` and constant
coefficients the two groups are isomorphic: `TopComb.BorelCech.comparison` in
`TopComb.BorelCech.FiniteGroups`.

All constructions are made for an arbitrary `G`-space `E` in place of `EG`. For the join `E_N` of
`N + 1` copies of `G` they give the groups of the stages `E_N ×_G X`; see
`TopComb.BorelCech.Stages`.

* `BorelCech.AssocSpace G E X`: the space `E ×_G X`, the orbit space of `E × X`;
* `BorelCech.orbitSet G E A`: the subset `E ×_G A`;
* `BorelCech.cohomologyOver G E X A M n`: the groups `Ȟⁿ(E ×_G X, E ×_G A; M)`;
* `BorelCech.mapOver`: the map of a homomorphism `φ : G → H` and `φ`-equivariant maps `E → E'`,
  `X → Y`, and its functoriality;
* `BorelCech.cohomology G X A M n`: the groups `Ȟⁿ_G(X, A; M)`;
* `BorelCech.map`: the map of a continuous homomorphism `φ : G → H` and a `φ`-equivariant map;
* `BorelCech.map_eq_of_homotopy`: equivariant homotopy invariance for closed pairs;
* `BorelCech.restrict`, `BorelCech.connecting`, `BorelCech.exact_pair₁`, `exact_pair₂`,
  `exact_pair₃`: the exact sequence of a pair `(X, A)` with a closed invariant subset `A`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology MulAction
open scoped Pointwise

namespace TopComb.BorelCech

universe u v

/-! ### Associated spaces -/

section Assoc

variable (G : Type*) [Group G] (E : Type*) [MulAction G E]

/-- **The space `E ×_G X`**: the orbit space of the diagonal action on `E × X`. -/
abbrev AssocSpace (X : Type*) [MulAction G X] : Type _ :=
  orbitRel.Quotient G (E × X)

variable {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- **The subset `E ×_G A` of `E ×_G X`**: the classes of the points `(e, a)` with `a ∈ A`. -/
def orbitSet (A : Set X) : Set (AssocSpace G E X) :=
  Quotient.mk (orbitRel G (E × X)) '' (Prod.snd ⁻¹' A)

variable {G E}

theorem mk_mem_orbitSet_of_mem {A : Set X} {p : E × X} (h : p.2 ∈ A) :
    Quotient.mk (orbitRel G (E × X)) p ∈ orbitSet G E A :=
  ⟨p, h, rfl⟩

theorem mk_mem_orbitSet {A : Set X} (hA : ∀ g : G, g • A ⊆ A) {p : E × X} :
    Quotient.mk (orbitRel G (E × X)) p ∈ orbitSet G E A ↔ p.2 ∈ A := by
  refine ⟨?_, mk_mem_orbitSet_of_mem⟩
  rintro ⟨q, hq, h⟩
  obtain ⟨g, rfl⟩ := Quotient.exact h
  have h' := hA g⁻¹ (smul_mem_smul_set (a := g⁻¹) hq)
  rwa [Prod.smul_snd, inv_smul_smul] at h'

theorem orbitSet_mono {A B : Set X} (h : A ⊆ B) : orbitSet G E A ⊆ orbitSet G E B :=
  image_mono (preimage_mono h)

@[simp] theorem orbitSet_empty : orbitSet G E (∅ : Set X) = ∅ := by
  rw [orbitSet, preimage_empty, image_empty]

theorem orbitSet_subset_union {A B C : Set X} (h : C ⊆ A ∪ B) :
    orbitSet G E C ⊆ orbitSet G E A ∪ orbitSet G E B := by
  rintro _ ⟨p, hp, rfl⟩
  exact (h hp).imp mk_mem_orbitSet_of_mem mk_mem_orbitSet_of_mem

/-- **`E ×_G A` is closed** for a closed invariant subset `A`. -/
theorem isClosed_orbitSet [TopologicalSpace E] [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A) : IsClosed (orbitSet G E A) := by
  rw [← (isQuotientMap_quotient_mk' (s := orbitRel G (E × X))).isClosed_preimage]
  have h : Quotient.mk (orbitRel G (E × X)) ⁻¹' orbitSet G E A = Prod.snd ⁻¹' A :=
    Set.ext fun p => mk_mem_orbitSet hG
  exact h ▸ hA.preimage continuous_snd

end Assoc

section AssocMap

variable {G H K : Type*} [Group G] [Group H] [Group K] {E E' E'' X Y Z : Type*}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace E''] [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace Z] [MulAction G E] [MulAction H E'] [MulAction K E'']
  [MulAction G X] [MulAction H Y] [MulAction K Z]

/-- **The map `E ×_G X → E' ×_H Y`** of a homomorphism `φ : G → H` and `φ`-equivariant maps
`i : E → E'` and `f : X → Y`. -/
def assocMap (φ : G →* H) (i : C(E, E')) (f : C(X, Y)) (hi : ∀ g x, i (g • x) = φ g • i x)
    (hf : ∀ g x, f (g • x) = φ g • f x) : C(AssocSpace G E X, AssocSpace H E' Y) where
  toFun := Quotient.map (i.prodMap f) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨φ g, Prod.ext (hi g y.1).symm (hf g y.2).symm⟩)
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (continuous_quotient_mk'.comp (i.prodMap f).continuous)

@[simp] theorem assocMap_mk (φ : G →* H) (i : C(E, E')) (f : C(X, Y))
    (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x) (p : E × X) :
    assocMap φ i f hi hf (Quotient.mk _ p) = Quotient.mk _ (i p.1, f p.2) :=
  rfl

theorem assocMap_comp (φ : G →* H) (ψ : H →* K) (i : C(E, E')) (j : C(E', E'')) (f : C(X, Y))
    (g : C(Y, Z)) (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (hj : ∀ g x, j (g • x) = ψ g • j x) (hg : ∀ c x, g (c • x) = ψ c • g x)
    (hji : ∀ g x, (j.comp i) (g • x) = (ψ.comp φ) g • (j.comp i) x)
    (hgf : ∀ c x, (g.comp f) (c • x) = (ψ.comp φ) c • (g.comp f) x) :
    (assocMap ψ j g hj hg).comp (assocMap φ i f hi hf) =
      assocMap (ψ.comp φ) (j.comp i) (g.comp f) hji hgf :=
  ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl

theorem orbitSet_subset_preimage {A : Set X} {B : Set Y} (φ : G →* H) (i : C(E, E')) (f : C(X, Y))
    (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x) (h : A ⊆ f ⁻¹' B) :
    orbitSet G E A ⊆ assocMap φ i f hi hf ⁻¹' orbitSet H E' B := by
  rintro _ ⟨p, hp, rfl⟩
  exact mk_mem_orbitSet_of_mem (h hp)

end AssocMap

/-! ### Cohomology of associated spaces -/

section Over

variable (G : Type*) [Group G] (E X : Type u) [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]

/-- **The Čech cohomology `Ȟⁿ(E ×_G X, E ×_G A; M)`** of a pair of associated spaces. -/
abbrev cohomologyOver (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  Cech.cohomology PUnit.{1} (AssocSpace G E X) (orbitSet G E A) M n

variable {G E X} {H K : Type*} [Group H] [Group K] {E' E'' Y Z : Type u} [TopologicalSpace E']
  [TopologicalSpace E''] [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H E']
  [MulAction K E''] [MulAction H Y] [MulAction K Z] {A : Set X} {B : Set Y} {C : Set Z}

/-- **The map of associated pairs in cohomology** given by a homomorphism `φ : G → H` and
`φ`-equivariant maps `i : E → E'` and `f : (X, A) → (Y, B)`. -/
def mapOver (φ : G →* H) (i : C(E, E')) (f : C(X, Y)) (hi : ∀ g x, i (g • x) = φ g • i x)
    (hf : ∀ g x, f (g • x) = φ g • f x) (hAB : A ⊆ f ⁻¹' B) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver H E' Y B M n ⟶ cohomologyOver G E X A M n :=
  Cech.cohomologyMap .rel M n (assocMap φ i f hi hf).continuous (fun _ _ => rfl)
    (orbitSet_subset_preimage φ i f hi hf hAB)

variable {M : ModuleCat.{max u v} R} {n : ℕ}

/-- Two maps of associated spaces that agree as functions induce the same map. -/
theorem cohomologyMap_congr {S T : Type u} [TopologicalSpace S] [TopologicalSpace T]
    {f g : C(S, T)} (h : f = g) {A : Set S} {B : Set T} (hf : A ⊆ f ⁻¹' B) (hg : A ⊆ g ⁻¹' B) :
    Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous (fun _ _ => rfl) hf =
      Cech.cohomologyMap .rel M n g.continuous (fun _ _ => rfl) hg := by
  subst h
  rfl

/-- **Functoriality: composites.** -/
theorem mapOver_comp {φ : G →* H} {ψ : H →* K} {i : C(E, E')} {j : C(E', E'')} {f : C(X, Y)}
    {g : C(Y, Z)} (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (hj : ∀ g x, j (g • x) = ψ g • j x) (hg : ∀ c x, g (c • x) = ψ c • g x)
    (hji : ∀ g x, (j.comp i) (g • x) = (ψ.comp φ) g • (j.comp i) x)
    (hgf : ∀ c x, (g.comp f) (c • x) = (ψ.comp φ) c • (g.comp f) x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g ⁻¹' C) (hAC : A ⊆ (g.comp f) ⁻¹' C) :
    mapOver (ψ.comp φ) (j.comp i) (g.comp f) hji hgf hAC M n =
      mapOver ψ j g hj hg hBC M n ≫ mapOver φ i f hi hf hAB M n :=
  (cohomologyMap_congr (assocMap_comp φ ψ i j f g hi hf hj hg hji hgf).symm _
    ((orbitSet_subset_preimage φ i f hi hf hAB).trans (preimage_mono
      (orbitSet_subset_preimage ψ j g hj hg hBC)))).trans
    (Cech.cohomologyMap_comp (assocMap φ i f hi hf).continuous (fun _ _ => rfl)
      (assocMap ψ j g hj hg).continuous (fun _ _ => rfl)
      ((assocMap ψ j g hj hg).comp (assocMap φ i f hi hf)).continuous (fun _ _ => rfl) _ _ _)

/-- **Composites on elements**, for maps that agree with the composites. -/
theorem mapOver_mapOver {φ : G →* H} {ψ : H →* K} {i : C(E, E')} {j : C(E', E'')} {f : C(X, Y)}
    {g : C(Y, Z)} (hi : ∀ g x, i (g • x) = φ g • i x) (hf : ∀ g x, f (g • x) = φ g • f x)
    (hj : ∀ g x, j (g • x) = ψ g • j x) (hg : ∀ c x, g (c • x) = ψ c • g x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g ⁻¹' C) {χ : G →* K} {k : C(E, E'')} {l : C(X, Z)} (hχ : ψ.comp φ = χ)
    (hk' : j.comp i = k) (hl' : g.comp f = l) (hk : ∀ g x, k (g • x) = χ g • k x)
    (hl : ∀ c x, l (c • x) = χ c • l x) (hAC : A ⊆ l ⁻¹' C) (x : cohomologyOver K E'' Z C M n) :
    (mapOver φ i f hi hf hAB M n).hom ((mapOver ψ j g hj hg hBC M n).hom x) =
      (mapOver χ k l hk hl hAC M n).hom x := by
  subst hχ hk' hl'
  rw [mapOver_comp hi hf hj hg hk hl hAB hBC hAC]
  rfl

/-- **Functoriality: identities.** -/
theorem mapOver_id (hi : ∀ (g : G) (x : E), ContinuousMap.id E (g • x) = MonoidHom.id G g • x)
    (hf : ∀ (g : G) (x : X), ContinuousMap.id X (g • x) = MonoidHom.id G g • x) :
    mapOver (MonoidHom.id G) (.id E) (.id X) hi hf (subset_refl A) M n = 𝟙 _ :=
  (cohomologyMap_congr (g := .id _) (ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl)
    _ (subset_refl _)).trans (Cech.cohomologyMap_id _ _ _)

section Homotopy

open scoped unitInterval

variable [ContinuousConstSMul G E] [ContinuousConstSMul G X]

/-- Equivariant homotopies induce a homotopy of the maps of associated spaces. -/
def assocHomotopy {φ : G →* H} {i₀ i₁ : C(E, E')} {f₀ f₁ : C(X, Y)}
    (hi₀ : ∀ g x, i₀ (g • x) = φ g • i₀ x) (hf₀ : ∀ g x, f₀ (g • x) = φ g • f₀ x)
    (hi₁ : ∀ g x, i₁ (g • x) = φ g • i₁ x) (hf₁ : ∀ g x, f₁ (g • x) = φ g • f₁ x)
    (J : ContinuousMap.Homotopy i₀ i₁) (hJ : ∀ t g x, J (t, g • x) = φ g • J (t, x))
    (F : ContinuousMap.Homotopy f₀ f₁) (hF : ∀ t g x, F (t, g • x) = φ g • F (t, x)) :
    ContinuousMap.Homotopy (assocMap φ i₀ f₀ hi₀ hf₀) (assocMap φ i₁ f₁ hi₁ hf₁) where
  toFun p := Quotient.map (fun q : E × X => (J (p.1, q.1), F (p.1, q.2))) (by
    rintro x y ⟨g, rfl⟩
    exact ⟨φ g, Prod.ext (hJ p.1 g y.1).symm (hF p.1 g y.2).symm⟩) p.2
  continuous_toFun := by
    have hq : IsOpenQuotientMap (Quotient.mk (orbitRel G (E × X))) :=
      isOpenQuotientMap_quotientMk
    rw [(IsOpenQuotientMap.id (X := I)).prodMap hq |>.isQuotientMap.continuous_iff]
    refine continuous_quotient_mk'.comp (f := fun p : I × (E × X) =>
      (J (p.1, p.2.1), F (p.1, p.2.2))) ?_
    fun_prop
  map_zero_left z := Quotient.inductionOn z fun p =>
    congrArg (Quotient.mk _) (Prod.ext (J.apply_zero p.1) (F.apply_zero p.2))
  map_one_left z := Quotient.inductionOn z fun p =>
    congrArg (Quotient.mk _) (Prod.ext (J.apply_one p.1) (F.apply_one p.2))

/-- **Equivariant homotopy invariance** for a closed invariant subset `A`. -/
theorem mapOver_eq_of_homotopy (hA : IsClosed A) (hG : ∀ g : G, g • A ⊆ A) {φ : G →* H}
    {i₀ i₁ : C(E, E')} {f₀ f₁ : C(X, Y)}
    (hi₀ : ∀ g x, i₀ (g • x) = φ g • i₀ x) (hf₀ : ∀ g x, f₀ (g • x) = φ g • f₀ x)
    (hi₁ : ∀ g x, i₁ (g • x) = φ g • i₁ x) (hf₁ : ∀ g x, f₁ (g • x) = φ g • f₁ x)
    (J : ContinuousMap.Homotopy i₀ i₁) (hJ : ∀ t g x, J (t, g • x) = φ g • J (t, x))
    (F : ContinuousMap.Homotopy f₀ f₁) (hF : ∀ t g x, F (t, g • x) = φ g • F (t, x))
    (hAB : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (h₀ : A ⊆ f₀ ⁻¹' B) (h₁ : A ⊆ f₁ ⁻¹' B) :
    mapOver φ i₀ f₀ hi₀ hf₀ h₀ M n = mapOver φ i₁ f₁ hi₁ hf₁ h₁ M n := by
  refine Cech.cohomologyMap_eq_of_homotopy_pair (isClosed_orbitSet hA hG)
    (assocHomotopy hi₀ hf₀ hi₁ hf₁ J hJ F hF) ?_ _ _
  rintro t _ ⟨p, hp, rfl⟩
  exact mk_mem_orbitSet_of_mem (p := (J (t, p.1), F (t, p.2))) (hAB t _ hp)

end Homotopy

end Over

/-! ### The exact sequence of a pair -/

section Sequence

variable {G : Type*} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R]

/-- **The map `E ×_G A → E ×_G X`** of an invariant subspace `A`. -/
def assocIncl (E : Type u) [TopologicalSpace E] [MulAction G E] (A : SubMulAction G X) :
    C(AssocSpace G E A, AssocSpace G E X) :=
  assocMap (MonoidHom.id G) (.id E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl)
    fun _ _ => rfl

theorem range_assocIncl (A : SubMulAction G X) :
    range (assocIncl E A) = orbitSet G E (A : Set X) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    induction z using Quotient.inductionOn with | _ p
    exact mk_mem_orbitSet_of_mem p.2.2
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Quotient.mk _ (p.1, ⟨p.2, hp⟩), rfl⟩

omit [TopologicalSpace X] in
theorem smul_coe_subset (A : SubMulAction G X) (g : G) : g • (A : Set X) ⊆ A := by
  rintro _ ⟨x, hx, rfl⟩
  exact A.smul_mem g hx

/-- **`E ×_G A` is a closed subspace of `E ×_G X`** for a closed invariant subset `A`. -/
theorem isClosedEmbedding_assocIncl [ContinuousConstSMul G E] [ContinuousConstSMul G X]
    {A : SubMulAction G X} (hA : IsClosed (A : Set X)) : IsClosedEmbedding (assocIncl E A) := by
  refine ⟨?_, range_assocIncl (E := E) A ▸ isClosed_orbitSet hA (smul_coe_subset A)⟩
  exact JoinStages.isEmbedding_onOrbits (G := G)
    ((ContinuousMap.id E).prodMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)))
    (fun _ _ => rfl) (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)

/-- **The restriction** `Ȟⁿ(E ×_G X; M) → Ȟⁿ(E ×_G A; M)` to an invariant subspace. -/
abbrev restrictOver (E : Type u) [TopologicalSpace E] [MulAction G E] (A : SubMulAction G X)
    (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E X ∅ M n ⟶ cohomologyOver G E A ∅ M n :=
  mapOver (MonoidHom.id G) (.id E) ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl)
    (fun _ _ => rfl) (empty_subset _) M n

/-- **The map** `Ȟⁿ(E ×_G X, E ×_G A; M) → Ȟⁿ(E ×_G X, E ×_G B; M)` for `B ⊆ A`. -/
abbrev mapOfSubsetOver (E : Type u) [TopologicalSpace E] [MulAction G E] {A B : Set X}
    (h : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E X A M n ⟶ cohomologyOver G E X B M n :=
  mapOver (MonoidHom.id G) (.id E) (.id X) (fun _ _ => rfl) (fun _ _ => rfl) h M n

theorem mapOfSubsetOver_eq {A B : Set X} (h : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    mapOfSubsetOver E h M n = Cech.cohomologyMap .rel M n continuous_id (fun _ _ => rfl)
      (orbitSet_mono (G := G) (E := E) h) :=
  cohomologyMap_congr (g := .id _)
    (ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl) _ _

variable [ContinuousConstSMul G E] [ContinuousConstSMul G X] {A : SubMulAction G X}

/-- **The connecting map** `δ : Ȟⁿ(E ×_G A; M) → Ȟⁿ⁺¹(E ×_G X, E ×_G A; M)` of a closed invariant
subspace `A`. -/
def connectingOver (E : Type u) [TopologicalSpace E] [MulAction G E] [ContinuousConstSMul G E]
    (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomologyOver G E A ∅ M n ⟶ cohomologyOver G E X (A : Set X) M (n + 1) :=
  ModuleCat.ofHom (Cech.pairConnectingMap (orbitSet G E ∅) M n (isClosedEmbedding_assocIncl hA)
    (range_assocIncl A))

section Exact

variable (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ)

include hA in
/-- **The exact sequence of a pair of associated spaces, exactness at `Ȟⁿ(E ×_G X)`.** -/
theorem exact_over₁ : Exact (mapOfSubsetOver E (empty_subset (A : Set X)) M n).hom
    (restrictOver E A M n).hom := by
  rw [mapOfSubsetOver_eq]
  exact Cech.exact_pairMap₁ (isClosedEmbedding_assocIncl hA) (range_assocIncl A) orbitSet_empty
    orbitSet_empty _ _

/-- **The exact sequence of a pair of associated spaces, exactness at `Ȟⁿ(E ×_G A)`.** -/
theorem exact_over₂ : Exact (restrictOver E A M n).hom (connectingOver E hA M n).hom :=
  Cech.exact_pairMap₂ (isClosedEmbedding_assocIncl hA) (range_assocIncl A) orbitSet_empty
    orbitSet_empty _

/-- **The exact sequence of a pair of associated spaces, exactness at
`Ȟⁿ⁺¹(E ×_G X, E ×_G A)`.** -/
theorem exact_over₃ : Exact (connectingOver E hA M n).hom
    (mapOfSubsetOver E (empty_subset (A : Set X)) M (n + 1)).hom := by
  rw [mapOfSubsetOver_eq]
  exact Cech.exact_pairMap₃ (isClosedEmbedding_assocIncl hA) (range_assocIncl A) orbitSet_empty
    orbitSet_empty (orbitSet_mono (empty_subset _))

end Exact

variable {H : Type*} [Group H] {E' Y : Type u} [TopologicalSpace E'] [TopologicalSpace Y]
  [MulAction H E'] [MulAction H Y] [ContinuousConstSMul H E'] [ContinuousConstSMul H Y]
  {B : SubMulAction H Y}

/-- The restriction of a map of pairs to the subspaces. -/
def restrictMap (f : C(X, Y)) (h : (A : Set X) ⊆ f ⁻¹' B) : C(A, B) :=
  ⟨fun a => ⟨f a, h a.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [ContinuousConstSMul G X] [ContinuousConstSMul H Y] in
theorem restrictMap_smul {φ : G →* H} {f : C(X, Y)} (hf : ∀ g x, f (g • x) = φ g • f x)
    (h : (A : Set X) ⊆ f ⁻¹' B) (g : G) (a : A) :
    restrictMap f h (g • a) = φ g • restrictMap f h a :=
  Subtype.ext (hf g a)

/-- **Naturality of the connecting map** for a homomorphism `φ : G → H` and `φ`-equivariant maps
`i : E → E'` and `f : (X, A) → (Y, B)`. -/
theorem connectingOver_naturality (hA : IsClosed (A : Set X)) (hB : IsClosed (B : Set Y))
    {φ : G →* H} {i : C(E, E')} {f : C(X, Y)} (hi : ∀ g x, i (g • x) = φ g • i x)
    (hf : ∀ g x, f (g • x) = φ g • f x) (hAB : (A : Set X) ⊆ f ⁻¹' B) {M : ModuleCat.{max u v} R}
    {n : ℕ} (y : cohomologyOver H E' B ∅ M n) :
    (connectingOver E hA M n).hom ((mapOver φ i (restrictMap f hAB) hi (restrictMap_smul hf hAB)
        (empty_subset _) M n).hom y) =
      (mapOver φ i f hi hf hAB M (n + 1)).hom ((connectingOver E' hB M n).hom y) :=
  Cech.pairConnectingMap_naturality (isClosedEmbedding_assocIncl hA) (range_assocIncl A)
    (isClosedEmbedding_assocIncl hB) (range_assocIncl B)
    (ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl) _ orbitSet_empty
    orbitSet_empty _ y

/-- **The five lemma for associated pairs**: if the maps `E ×_G X → E' ×_H Y` and
`E ×_G A → E' ×_H B` induce bijections in Alexander–Spanier cohomology in the degrees `≤ n`, the
map of the pairs induces a bijection in degree `n`. -/
theorem bijective_mapOver (hA : IsClosed (A : Set X)) (hB : IsClosed (B : Set Y))
    {φ : G →* H} {i : C(E, E')} {f : C(X, Y)} (hi : ∀ g x, i (g • x) = φ g • i x)
    (hf : ∀ g x, f (g • x) = φ g • f x) (hAB : (A : Set X) ⊆ f ⁻¹' B) {M : ModuleCat.{max u v} R}
    {n : ℕ} (h : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R
      (assocMap φ i f hi hf)))
    (h' : ∀ k ≤ n, Bijective (AlexanderSpanier.map (M := M) (n := k) R
      (assocMap φ i (restrictMap f hAB) hi (restrictMap_smul hf hAB)))) :
    Bijective (mapOver φ i f hi hf hAB M n).hom :=
  Cech.bijective_cohomologyMap_of_embeddings (isClosedEmbedding_assocIncl hA) (range_assocIncl A)
    (isClosedEmbedding_assocIncl hB) (range_assocIncl B)
    (ContinuousMap.ext fun z => Quotient.inductionOn z fun _ => rfl) h h'

end Sequence

/-! ### Equivariant Čech cohomology -/

section Borel

variable (G : Type u) [Group G] [TopologicalSpace G] (X : Type u) [TopologicalSpace X]
  [MulAction G X] {R : Type v} [CommRing R]

/-- **Equivariant Čech cohomology** `Ȟⁿ_G(X, A; M) = Ȟⁿ(EG ×_G X, EG ×_G A; M)` with Milnor's
join `EG` (Bredon, *Introduction to Compact Transformation Groups*, p. 370). The agreement with the
limit over the stages `E_N` of `EG` is `BorelCech.bijective_toLimit`. -/
abbrev cohomology (A : Set X) (M : ModuleCat.{max u v} R) (n : ℕ) : ModuleCat.{max u v} R :=
  cohomologyOver G (MilnorJoin G) X A M n

variable {G X} {H K : Type u} [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
  {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction H Y] [MulAction K Z]
  {A : Set X} {B : Set Y} {C : Set Z} {M : ModuleCat.{max u v} R} {n : ℕ}

/-- **The map** `Ȟⁿ_H(Y, B; M) → Ȟⁿ_G(X, A; M)` of a continuous homomorphism `φ : G → H` and a
`φ`-equivariant map `f : (X, A) → (Y, B)`. -/
def map (φ : G →ₜ* H) (f : C(X, Y)) (hf : ∀ g x, f (g • x) = φ g • f x) (hAB : A ⊆ f ⁻¹' B)
    (M : ModuleCat.{max u v} R) (n : ℕ) : cohomology H Y B M n ⟶ cohomology G X A M n :=
  mapOver φ.toMonoidHom (MilnorJoin.mapHom φ) f (MilnorJoin.mapHom_smul φ) hf hAB M n

/-- **Functoriality: composites.** -/
theorem map_comp {φ : G →ₜ* H} {ψ : H →ₜ* K} {f : C(X, Y)} {g : C(Y, Z)}
    (hf : ∀ g x, f (g • x) = φ g • f x) (hg : ∀ c x, g (c • x) = ψ c • g x)
    (hgf : ∀ c x, (g.comp f) (c • x) = (ψ.comp φ) c • (g.comp f) x) (hAB : A ⊆ f ⁻¹' B)
    (hBC : B ⊆ g ⁻¹' C) (hAC : A ⊆ (g.comp f) ⁻¹' C) :
    map (ψ.comp φ) (g.comp f) hgf hAC M n = map ψ g hg hBC M n ≫ map φ f hf hAB M n :=
  mapOver_comp (MilnorJoin.mapHom_smul φ) hf (MilnorJoin.mapHom_smul ψ) hg
    (MilnorJoin.mapHom_smul (ψ.comp φ)) hgf hAB hBC hAC

/-- **Functoriality: identities.** -/
theorem map_id (hf : ∀ (g : G) (x : X), ContinuousMap.id X (g • x) =
    ContinuousMonoidHom.id G g • x) :
    map (.id G) (.id X) hf (subset_refl A) M n = 𝟙 _ :=
  mapOver_id (E := MilnorJoin G) (fun _ _ => rfl) fun _ _ => rfl

/-- **Equivariant homotopy invariance**: `φ`-equivariantly homotopic maps `(X, A) → (Y, B)` induce
the same map, for a closed invariant subset `A`. -/
theorem map_eq_of_homotopy [IsTopologicalGroup G] [ContinuousConstSMul G X] (hA : IsClosed A)
    (hG : ∀ g : G, g • A ⊆ A) {φ : G →ₜ* H} {f₀ f₁ : C(X, Y)}
    (hf₀ : ∀ g x, f₀ (g • x) = φ g • f₀ x) (hf₁ : ∀ g x, f₁ (g • x) = φ g • f₁ x)
    (F : ContinuousMap.Homotopy f₀ f₁) (hF : ∀ t g x, F (t, g • x) = φ g • F (t, x))
    (hAB : ∀ t, ∀ x ∈ A, F (t, x) ∈ B) (h₀ : A ⊆ f₀ ⁻¹' B) (h₁ : A ⊆ f₁ ⁻¹' B) :
    map φ f₀ hf₀ h₀ M n = map φ f₁ hf₁ h₁ M n :=
  mapOver_eq_of_homotopy hA hG _ hf₀ _ hf₁ (.refl _) (fun _ => MilnorJoin.mapHom_smul φ) F hF
    hAB h₀ h₁

/-- For equivariant maps of `G`-spaces the join `EG` is mapped by the identity. -/
theorem map_eq_mapOver {X' : Type u} [TopologicalSpace X'] [MulAction G X'] {A' : Set X'}
    (f : C(X, X')) (hf : ∀ (g : G) x, f (g • x) = g • f x) (hAB : A ⊆ f ⁻¹' A') :
    map (.id G) f hf hAB M n =
      mapOver (MonoidHom.id G) (.id (MilnorJoin G)) f (fun _ _ => rfl) hf hAB M n :=
  rfl

section Pair

variable [IsTopologicalGroup G] [ContinuousConstSMul G X] {A : SubMulAction G X}

/-- **The restriction** `Ȟⁿ_G(X; M) → Ȟⁿ_G(A; M)` to an invariant subspace. -/
abbrev restrict (A : SubMulAction G X) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X ∅ M n ⟶ cohomology G A ∅ M n :=
  restrictOver (MilnorJoin G) A M n

/-- **The map** `Ȟⁿ_G(X, A; M) → Ȟⁿ_G(X, B; M)` for `B ⊆ A`. -/
abbrev mapOfSubset {A B : Set X} (h : B ⊆ A) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G X A M n ⟶ cohomology G X B M n :=
  mapOfSubsetOver (MilnorJoin G) h M n

/-- **The connecting map** `δ : Ȟⁿ_G(A; M) → Ȟⁿ⁺¹_G(X, A; M)` of a closed invariant subspace. -/
abbrev connecting (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ) :
    cohomology G A ∅ M n ⟶ cohomology G X (A : Set X) M (n + 1) :=
  connectingOver (MilnorJoin G) hA M n

variable (hA : IsClosed (A : Set X)) (M : ModuleCat.{max u v} R) (n : ℕ)

include hA in
/-- **The exact sequence of a pair, exactness at `Ȟⁿ_G(X)`.** -/
theorem exact_pair₁ :
    Exact (mapOfSubset (empty_subset (A : Set X)) M n).hom (restrict A M n).hom :=
  exact_over₁ hA M n

/-- **The exact sequence of a pair, exactness at `Ȟⁿ_G(A)`.** -/
theorem exact_pair₂ : Exact (restrict A M n).hom (connecting hA M n).hom :=
  exact_over₂ hA M n

/-- **The exact sequence of a pair, exactness at `Ȟⁿ⁺¹_G(X, A)`.** -/
theorem exact_pair₃ :
    Exact (connecting hA M n).hom (mapOfSubset (empty_subset (A : Set X)) M (n + 1)).hom :=
  exact_over₃ hA M n

variable {M n} [IsTopologicalGroup H] [ContinuousConstSMul H Y] {B : SubMulAction H Y}

/-- **Naturality of the connecting map** for a continuous homomorphism `φ : G → H` and a
`φ`-equivariant map `(X, A) → (Y, B)`. -/
theorem connecting_naturality (hB : IsClosed (B : Set Y)) {φ : G →ₜ* H} {f : C(X, Y)}
    (hf : ∀ g x, f (g • x) = φ g • f x) (hAB : (A : Set X) ⊆ f ⁻¹' B)
    (y : cohomology H B ∅ M n) :
    (connecting hA M n).hom ((map φ (restrictMap f hAB)
        (restrictMap_smul (φ := φ.toMonoidHom) hf hAB) (empty_subset _) M n).hom y) =
      (map φ f hf hAB M (n + 1)).hom ((connecting hB M n).hom y) :=
  connectingOver_naturality hA hB (MilnorJoin.mapHom_smul φ) hf hAB y

end Pair

end Borel

end TopComb.BorelCech
