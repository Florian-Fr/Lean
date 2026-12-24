module

public import TopComb.BorelCech.GysinThom

/-!
# The Gysin sequence of an associated space

Let `G` be a compact path connected group with a Thom class of even degree `d`, `E` a `G`-space with
a finite slice covering and `(X, A)` a closed invariant pair of a `G`-space, with `E × X`
paracompact and Hausdorff. Then `E × X` has a finite slice covering too, and its orbit space is
`E ×_G X`. The Euler class of `E × X` is the image of a class of `E/G`
(`BorelCech.FreeGysin.act_overEuler`), so that the Gysin sequence is

`⋯ → Ȟⁱ(E ×_G X, E ×_G A; M) --e ·--> Ȟᵈ⁺ⁱ(E ×_G X, E ×_G A; M) --π^*--> Ȟᵈ⁺ⁱ(E × X, E × A; M) →
  Ȟⁱ⁺¹(E ×_G X, E ×_G A; M) → ⋯`.

* `BorelCech.overEuler`: the class `e ∈ Hᵈ(E/G; R)`.
* `BorelCech.totalPull`: the map `Ȟⁿ(X, A; M) → Ȟⁿ(E × X, E × A; M)` of the projection.
* `BorelCech.overBoundary`: the boundary map `Ȟⁿ(X, A; M) → Ȟⁱ(E ×_G X, E ×_G A; M)`,
  `d + i = n + 1`.
* `BorelCech.totalPull_fibreMapOver`: if the projection `E × X → X` induces a bijection, `π^*` is
  the restriction to the fibre.
* `BorelCech.exact_act_fibreMapOver`, `BorelCech.exact_fibreMapOver_overBoundary`,
  `BorelCech.exact_overBoundary_act`: the exact sequence in the degrees in which the projection
  `E × X → X` induces bijections, with `Ȟⁿ(X, A; M)` in the place of `Ȟⁿ(E × X, E × A; M)`.
* `BorelCech.overBoundary_naturality`, `BorelCech.overBoundary_cup`: naturality and products.
-/

@[expose] public section

noncomputable section

open Set CategoryTheory Topology MulAction TauCeti TauCeti.MappingCylinder TopComb.Cech
  TopComb.Cech.EvenThom

universe u v

namespace TopComb.BorelCech

section Total

variable {G : Type} [Group G] {E X : Type u} [TopologicalSpace E] [TopologicalSpace X]
  [MulAction G E] [MulAction G X] {R : Type v} [CommRing R] (A : SubMulAction G X)
  (M : ModuleCat.{max u v} R) (n : ℕ)

omit [TopologicalSpace X] [TopologicalSpace E] in
theorem preimage_orbitSet_subset :
    Quotient.mk (orbitRel G (E × X)) ⁻¹' orbitSet G E (A : Set X) ⊆ Prod.snd ⁻¹' (A : Set X) :=
  fun _ hp => (mk_mem_orbitSet (smul_coe_subset A)).1 hp

variable (E) in
/-- **The map** `Ȟⁿ(X, A; M) → Ȟⁿ(E × X, E × A; M)` of the projection. -/
def totalPull : Cech.cohomology PUnit.{1} X (A : Set X) M n ⟶
    Cech.cohomology PUnit.{1} (E × X)
      (orbitMk G (E × X) ⁻¹' orbitSet G E (A : Set X)) M n :=
  cohomologyMap .rel M n continuous_snd (punit_equivariant _) (preimage_orbitSet_subset A)

variable {A M n}

variable (X) in
/-- The inclusion `x ↦ (e, x)` of `X` in `E × X`. -/
def sliceIncl (e : E) : C(X, E × X) :=
  ⟨fun x => (e, x), by fun_prop⟩

variable (A) in
theorem subset_preimage_sliceIncl (e : E) : (A : Set X) ⊆
    sliceIncl X e ⁻¹' (orbitMk G (E × X) ⁻¹' orbitSet G E (A : Set X)) :=
  subset_preimage_fibreIncl e _

/-- The inclusion of a fibre `x ↦ (e, x)` splits the projection. -/
theorem cohomologyMap_totalPull (e : E) (y : Cech.cohomology PUnit.{1} X (A : Set X) M n) :
    (cohomologyMap .rel M n (sliceIncl X e).continuous (punit_equivariant _)
      (subset_preimage_sliceIncl A e)).hom ((totalPull E A M n).hom y) = y := by
  refine (cohomologyMap_cohomologyMap_apply M n (sliceIncl X e).continuous continuous_snd
    continuous_id (fun _ => rfl) (subset_preimage_sliceIncl A e) (preimage_orbitSet_subset A)
    subset_rfl y).trans ?_
  rw [cohomologyMap_id]
  rfl

/-- **The pull-back to `E × X` is the restriction to the fibre**, if the projection `E × X → X`
induces a bijection. -/
theorem totalPull_fibreMapOver (hs : Function.Bijective (totalPull E A M n).hom) (e : E)
    (x : cohomologyOver G E X (A : Set X) M n) :
    (totalPull E A M n).hom ((fibreMapOver e (A : Set X) M n).hom x) =
      (FreeGysin.orbitPullback M (orbitSet G E (A : Set X)) n).hom x := by
  obtain ⟨y, hy⟩ := hs.2 ((FreeGysin.orbitPullback M (orbitSet G E (A : Set X)) n).hom x)
  have h₁ := cohomologyMap_totalPull e y
  rw [hy] at h₁
  have h₂ := cohomologyMap_cohomologyMap_apply M n (sliceIncl X e).continuous
    (orbitMk G (E × X)).continuous (fibreIncl G X e).continuous (fun _ => rfl)
    (subset_preimage_sliceIncl A e) subset_rfl (subset_preimage_fibreIncl e _) x
  rw [← hy]
  exact congrArg _ (h₂.symm.trans h₁)

end Total

/-- The product with the restriction of a class along `D = ∅`. -/
theorem cup_restrict_empty {T : Type u} [TopologicalSpace T] {R : Type v} [CommRing R]
    {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {D S : Set T} (hD : D = ∅)
    (h : D ⊆ id ⁻¹' ∅) (hS : S ⊆ D ∪ S) (hS' : S ⊆ ∅ ∪ S) {p q n : ℕ} (hn : p + q = n)
    (a : Cech.cohomology PUnit.{1} T ∅ M₁ p) (y : Cech.cohomology PUnit.{1} T S M₂ q) :
    Cech.cup μ hS hn ((Cech.cohomologyMap (G := PUnit.{1}) .rel M₁ p continuous_id
      (fun _ _ => rfl) h).hom a) y = Cech.cup μ hS' hn a y := by
  subst hD
  rw [Cech.cohomologyMap_id]
  rfl

/-- The product with the restriction of a class along `D = ∅`, in the second factor. -/
theorem cup_restrict_empty' {T : Type u} [TopologicalSpace T] {R : Type v} [CommRing R]
    {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃) {D S : Set T} (hD : D = ∅)
    (h : D ⊆ id ⁻¹' ∅) (hS : S ⊆ S ∪ D) (hS' : S ⊆ S ∪ ∅) {p q n : ℕ} (hn : p + q = n)
    (y : Cech.cohomology PUnit.{1} T S M₁ p) (a : Cech.cohomology PUnit.{1} T ∅ M₂ q) :
    Cech.cup μ hS hn y ((Cech.cohomologyMap (G := PUnit.{1}) .rel M₂ q continuous_id
      (fun _ _ => rfl) h).hom a) = Cech.cup μ hS' hn y a := by
  subst hD
  rw [Cech.cohomologyMap_id]
  rfl

/-- The identity map of pairs with equal subspaces. -/
theorem bijective_cohomologyMap_id_of_eq {T : Type u} [TopologicalSpace T] {R : Type v}
    [CommRing R] {M : ModuleCat.{max u v} R} {n : ℕ} {D S : Set T} (hD : D = S)
    (h : D ⊆ id ⁻¹' S) : Function.Bijective (Cech.cohomologyMap (G := PUnit.{1}) .rel M n
      continuous_id (fun _ _ => rfl) h).hom := by
  subst hD
  rw [Cech.cohomologyMap_id]
  exact Function.bijective_id

section Over

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [PathConnectedSpace G] {R : Type v} [CommRing R] {d : ℕ}
  {V : Cech.cohomology PUnit.{1} (PUnit.{u + 1} × OrbitCyl G G)
    (Prod.snd ⁻¹' orbitCylBottom G G) (Smith.fieldCoeff.{v, u} R) d} (hT : IsThomGroup G V)
  {E : Type u} [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] [T2Space E]
  [ParacompactSpace E] (hE : HasSliceCover G E)

/-- The products `E × X` have finite slice coverings. -/
theorem HasSliceCover.prod {G : Type*} [Group G] [TopologicalSpace G] {E : Type*}
    [TopologicalSpace E] [MulAction G E] (hE : HasSliceCover G E) (X : Type*) [TopologicalSpace X]
    [MulAction G X] : HasSliceCover G (E × X) :=
  hE.comap continuous_fst fun _ _ => rfl

/-- **The Euler class** `e ∈ Hᵈ(E/G; R)` of a `G`-space `E` with a finite slice covering, in the
cohomology of `E/G = E ×_G pt`. -/
def overEuler : pointCohomology G E R d :=
  (Cech.cohomologyMap (G := PUnit.{1}) .rel _ d continuous_id (fun _ _ => rfl)
    (orbitSet_empty (G := G) (E := E) (X := PUnit.{u + 1})).subset).hom
      (sliceEuler hT (hE.prod PUnit.{u + 1}))

variable {E' : Type u} [TopologicalSpace E'] [MulAction G E'] [ContinuousSMul G E'] [T2Space E']
  [ParacompactSpace E'] (hE' : HasSliceCover G E')

/-- **Naturality of the Euler class** `e ∈ Hᵈ(E/G; R)` for equivariant maps `E' → E`. -/
theorem mapOver_overEuler (i : C(E', E)) (hi : ∀ (g : G) x, i (g • x) = MonoidHom.id G g • i x) :
    (mapOver (MonoidHom.id G) i (.id PUnit.{u + 1}) hi (fun _ _ => rfl) (empty_subset _) _ d).hom
      (overEuler hT hE) = overEuler hT hE' := by
  have hf : Continuous (Prod.map i id : E' × PUnit.{u + 1} → E × PUnit.{u + 1}) :=
    i.continuous.prodMap continuous_id
  have hfe : ∀ (g : G) (x : E' × PUnit.{u + 1}), (Prod.map i id (g • x) : E × PUnit.{u + 1}) =
      g • (Prod.map i id x : E × PUnit.{u + 1}) := fun g x =>
    Prod.ext (by
      rw [Prod.map_fst, Prod.smul_fst, Prod.smul_fst, Prod.map_fst]
      exact hi g x.1) rfl
  have h := cohomologyMap_sliceEuler hT (hE.prod PUnit.{u + 1}) hf hfe (hE'.prod PUnit.{u + 1})
  rw [overEuler, overEuler, ← h]
  have hc := (EvenThom.orbitQuotientMap hf hfe).continuous
  have hfun : ∀ x, EvenThom.orbitQuotientMap hf hfe x = assocMap (MonoidHom.id G) i
      (.id PUnit.{u + 1}) hi (fun _ _ => rfl) x := fun x => Quotient.inductionOn x fun _ => rfl
  exact (cohomologyMap_cohomologyMap_apply _ d (assocMap (MonoidHom.id G) i (.id PUnit.{u + 1}) hi
      fun _ _ => rfl).continuous continuous_id hc hfun _ _
      (orbitSet_empty.subset.trans (empty_subset _)) _).trans
    (cohomologyMap_cohomologyMap_apply _ d continuous_id hc hc (fun _ => rfl) orbitSet_empty.subset
      (empty_subset _) (orbitSet_empty.subset.trans (empty_subset _)) _).symm

variable {X : Type u} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [ParacompactSpace (E × X)]

/-- **The Euler class of `E × X` is the image of the Euler class of `E`.** -/
theorem fromPoint_overEuler : (fromPoint G E R X d).hom (overEuler hT hE) =
    (Cech.cohomologyMap (G := PUnit.{1}) .rel _ d continuous_id (fun _ _ => rfl)
      (orbitSet_empty (G := G) (E := E) (X := X)).subset).hom (sliceEuler hT (hE.prod X)) := by
  have hf : Continuous (Prod.map id (fun _ => PUnit.unit) : E × X → E × PUnit.{u + 1}) :=
    continuous_id.prodMap continuous_const
  have hfe : ∀ (g : G) (x : E × X), (Prod.map id (fun _ => PUnit.unit) (g • x) :
      E × PUnit.{u + 1}) =
      g • Prod.map id (fun _ => PUnit.unit) x := fun g x => rfl
  have h := cohomologyMap_sliceEuler hT (hE.prod PUnit.{u + 1}) hf hfe (hE.prod X)
  rw [overEuler, fromPoint, ← h]
  have hc := (EvenThom.orbitQuotientMap hf hfe).continuous
  have hfun : ∀ x, EvenThom.orbitQuotientMap hf hfe x = assocMap (MonoidHom.id G) (.id E)
      (.const X PUnit.unit) (fun _ _ => rfl) (fun _ _ => rfl) x := fun x =>
    Quotient.inductionOn x fun _ => rfl
  exact (cohomologyMap_cohomologyMap_apply _ d (assocMap (MonoidHom.id G) (.id E)
      (.const X PUnit.unit) (fun _ _ => rfl) fun _ _ => rfl).continuous continuous_id hc hfun _ _
      (orbitSet_empty.subset.trans (empty_subset _)) _).trans
    (cohomologyMap_cohomologyMap_apply _ d continuous_id hc hc (fun _ => rfl) orbitSet_empty.subset
      (empty_subset _) (orbitSet_empty.subset.trans (empty_subset _)) _).symm

variable {M : ModuleCat.{max u v} R}

/-- **The product with the Euler class of `E × X` is the action of the Euler class of `E`.** -/
theorem act_overEuler {A : Set X} {i n : ℕ} (h : d + i = n) (x : cohomologyOver G E X A M i) :
    act h (overEuler hT hE) x =
      FreeGysin.eulerCup M (sliceEuler hT (hE.prod X)) (orbitSet G E A) h x := by
  rw [act_apply, fromPoint_overEuler]
  exact cup_restrict_empty _ orbitSet_empty _ _ _ h _ x

variable {A : SubMulAction G X} (hA : IsClosed (A : Set X))

/-- **The boundary map** `∂ : Ȟⁿ(X, A; M) → Ȟⁱ(E ×_G X, E ×_G A; M)`, `d + i = n + 1`: the map of
the projection `E × X → X` followed by the boundary map of the Gysin sequence. -/
def overBoundary {i n : ℕ} (h : d + i = n + 1) :
    Cech.cohomology PUnit.{1} X (A : Set X) M n →ₗ[R] cohomologyOver G E X (A : Set X) M i :=
  haveI : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  haveI : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  FreeGysin.boundary M hK (isThom_sliceThomClass hT (hE.prod X) hK) h ∘ₗ (totalPull E A M n).hom

omit [ParacompactSpace E] in
theorem overBoundary_apply [T2Space (orbitRel.Quotient G (E × X))]
    [ParacompactSpace (orbitRel.Quotient G (E × X))] {i n : ℕ} (h : d + i = n + 1)
    (hK : IsClosed (orbitSet G E (A : Set X)))
    (y : Cech.cohomology PUnit.{1} X (A : Set X) M n) :
    overBoundary hT hE hA h y = FreeGysin.boundary M hK (isThom_sliceThomClass hT (hE.prod X) hK) h
      ((totalPull E A M n).hom y) :=
  rfl

include hA in
/-- **The Gysin sequence of an associated space, exactness at `Ȟⁿ(E ×_G X, E ×_G A; M)`**,
`d + i = n`. -/
theorem exact_act_fibreMapOver {i n : ℕ} (h : d + i = n)
    (hs : Function.Bijective (totalPull E A M n).hom) (e : E) :
    Function.Exact (act (X := X) (A := A) (M := M) h (overEuler hT hE))
      (fibreMapOver (G := G) e (A : Set X) M n).hom := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  exact exact_of_ladder (α := id) (β := id) (FreeGysin.exact_eulerCup_pullback M hK
      (isThom_sliceThomClass hT (hE.prod X) hK) h) Function.surjective_id Function.injective_id
    hs.1 (map_zero _) (fun x => act_overEuler hT hE h x) fun x => totalPull_fibreMapOver hs e x

omit [ParacompactSpace E] in
/-- **The Gysin sequence of an associated space, exactness at `Ȟⁿ(X, A; M)`**, `d + i = n + 1`. -/
theorem exact_fibreMapOver_overBoundary {i n : ℕ} (h : d + i = n + 1)
    (hs : Function.Bijective (totalPull E A M n).hom) (e : E) :
    Function.Exact (fibreMapOver (G := G) e (A : Set X) M n).hom
      (overBoundary (M := M) hT hE hA h) := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  exact exact_of_ladder (α := id) (γ := id) (FreeGysin.exact_pullback_boundary M hK
      (isThom_sliceThomClass hT (hE.prod X) hK) h) Function.surjective_id hs.1
    Function.injective_id rfl (fun x => totalPull_fibreMapOver hs e x) fun _ => rfl

/-- **The Gysin sequence of an associated space, exactness at `Ȟⁱ(E ×_G X, E ×_G A; M)`**,
`d + i = n + 1`. -/
theorem exact_overBoundary_act {i n : ℕ} (h : d + i = n + 1)
    (hs : Function.Bijective (totalPull E A M n).hom) :
    Function.Exact (overBoundary (M := M) hT hE hA h)
      (act (X := X) (A := A) (M := M) h (overEuler hT hE)) := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  exact exact_of_ladder (β := id) (γ := id) (FreeGysin.exact_boundary_eulerCup M hK
      (isThom_sliceThomClass hT (hE.prod X) hK) h) hs.2 Function.injective_id
    Function.injective_id rfl (fun _ => rfl) fun x => act_overEuler hT hE h x

include hT hE hA in
omit [ParacompactSpace E] in
/-- **The Gysin sequence of an associated space in the degrees `≤ d − 1`**: the restriction to the
fibre is injective. -/
theorem injective_fibreMapOver {n : ℕ} (hn : n < d)
    (hs : Function.Bijective (totalPull E A M n).hom) (e : E) :
    Function.Injective (fibreMapOver (G := G) e (A : Set X) M n).hom := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  refine Function.Injective.of_comp (f := (totalPull E A M n).hom) ?_
  exact (congrArg Function.Injective (funext fun x => totalPull_fibreMapOver hs e x)).mpr
    (FreeGysin.injective_orbitPullback M hK (isThom_sliceThomClass hT (hE.prod X) hK) hn)

include hT hE hA in
omit [ParacompactSpace E] in
/-- **The Gysin sequence of an associated space in the degrees `< d − 1`**: the restriction to the
fibre is bijective. -/
theorem bijective_fibreMapOver {n : ℕ} (hn : n + 1 < d)
    (hs : Function.Bijective (totalPull E A M n).hom) (e : E) :
    Function.Bijective (fibreMapOver (G := G) e (A : Set X) M n).hom := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  refine (Function.Bijective.of_comp_iff' hs _).1 ?_
  exact (congrArg Function.Bijective (funext fun x => totalPull_fibreMapOver hs e x)).mpr
    (FreeGysin.bijective_orbitPullback M hK (isThom_sliceThomClass hT (hE.prod X) hK) hn)

section Naturality

variable {X' : Type u} [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X'] [T2Space X']
  [ParacompactSpace (E' × X')] {A' : SubMulAction G X'} (hA' : IsClosed (A' : Set X'))

omit [ParacompactSpace E] [ParacompactSpace E'] in
/-- **Naturality of the boundary map** for equivariant maps `E' → E` and `(X', A') → (X, A)`. -/
theorem overBoundary_naturality (j : C(E', E)) (f : C(X', X))
    (hj : ∀ (g : G) x, j (g • x) = MonoidHom.id G g • j x)
    (hf : ∀ (g : G) x, f (g • x) = MonoidHom.id G g • f x) (hAA : (A' : Set X') ⊆ f ⁻¹' A)
    {i n : ℕ} (h : d + i = n + 1) (y : Cech.cohomology PUnit.{1} X (A : Set X) M n) :
    (mapOver (MonoidHom.id G) j f hj hf hAA M i).hom (overBoundary hT hE hA h y) =
      overBoundary hT hE' hA' h ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous
        (fun _ _ => rfl) hAA).hom y) := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have : T2Space (orbitRel.Quotient G (E' × X')) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E' × X')) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  have hK' := isClosed_orbitSet (E := E') hA' (smul_coe_subset A')
  have hF : Continuous (Prod.map j f : E' × X' → E × X) := j.continuous.prodMap f.continuous
  have hFe : ∀ (g : G) (x : E' × X'), (Prod.map j f (g • x) : E × X) =
      g • (Prod.map j f x : E × X) := fun g x => Prod.ext (hj g x.1) (hf g x.2)
  have hKK : orbitSet G E' (A' : Set X') ⊆ EvenThom.orbitQuotientMap hF hFe ⁻¹'
      orbitSet G E (A : Set X) := by
    rintro _ ⟨p, hp, rfl⟩
    exact mk_mem_orbitSet_of_mem (p := (j p.1, f p.2)) (hAA hp)
  have key := FreeGysin.boundary_naturality M hK hK' hF hFe
    (cohomologyMap_sliceThomClass hT (hE.prod X) hF hFe (hE'.prod X')) hKK
    (isThom_sliceThomClass hT (hE.prod X) hK) (isThom_sliceThomClass hT (hE'.prod X') hK') h
    ((totalPull E A M n).hom y)
  rw [overBoundary_apply hT hE hA h hK, overBoundary_apply hT hE' hA' h hK']
  have hc : Continuous fun x : E' × X' => f x.2 := f.continuous.comp continuous_snd
  have hAc : orbitMk G (E' × X') ⁻¹' orbitSet G E' (A' : Set X') ⊆
      (fun x : E' × X' => f x.2) ⁻¹' A := fun x hx => hAA (preimage_orbitSet_subset A' hx)
  have hpull : (cohomologyMap .rel M n hF (punit_equivariant _)
      (FreeGysin.orbitMk_preimage_subset hF hFe hKK)).hom ((totalPull E A M n).hom y) =
      (totalPull E' A' M n).hom ((Cech.cohomologyMap (G := PUnit.{1}) .rel M n f.continuous
        (fun _ _ => rfl) hAA).hom y) :=
    (cohomologyMap_cohomologyMap_apply.{u, v} M n hF continuous_snd hc (fun _ => rfl) _
      (preimage_orbitSet_subset A) hAc y).trans
    (cohomologyMap_cohomologyMap_apply.{u, v} M n continuous_snd f.continuous hc (fun _ => rfl)
      (preimage_orbitSet_subset A') hAA hAc y).symm
  rw [← hpull, key]
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cohomologyMap_congr
    (f := assocMap (MonoidHom.id G) j f hj hf) (g := EvenThom.orbitQuotientMap hF hFe)
    (ContinuousMap.ext fun x => Quotient.inductionOn x fun _ => rfl) _ hKK)) _

end Naturality

section Products

variable {M₁ M₂ M₃ : ModuleCat.{max u v} R} (μ : M₁ →ₗ[R] M₂ →ₗ[R] M₃)

omit [ParacompactSpace E] in
/-- **The boundary map and the products**: `∂(x ∪ i^*b) = ∂x ∪ b` for `x ∈ Ȟⁿ(X, A; M₁)` and
`b ∈ Ȟ^q(E ×_G X; M₂)` with restriction `i^*b` to the fibre. -/
theorem overBoundary_cup {n q r i j : ℕ} (h : n + q = r) (hi : d + i = n + 1) (hj : d + j = r + 1)
    (hij : i + q = j) (hs : Function.Bijective (totalPull E (⊥ : SubMulAction G X) M₂ q).hom)
    (e : E) (x : Cech.cohomology PUnit.{1} X (A : Set X) M₁ n) (b : cohomologyOver G E X ∅ M₂ q) :
    overBoundary hT hE hA hj (Cech.cup μ (subset_union_left (t := ∅)) h x
        ((fibreMapOver e ∅ M₂ q).hom b)) =
      cup μ (subset_union_left (t := ∅)) hij (overBoundary hT hE hA hi x) b := by
  have : T2Space (orbitRel.Quotient G (E × X)) := t2Space_orbitRel_quotient
  have : ParacompactSpace (orbitRel.Quotient G (E × X)) := paracompactSpace_orbitRel_quotient
  have hK := isClosed_orbitSet (E := E) hA (smul_coe_subset A)
  have hD : (orbitSet G E ((⊥ : SubMulAction G X) : Set X)) = ∅ := orbitSet_empty
  obtain ⟨b', rfl⟩ := (bijective_cohomologyMap_id_of_eq.{u, v} (M := M₂) (n := q) hD hD.subset).2 b
  have hD' : orbitMk G (E × X) ⁻¹' orbitSet G E ((⊥ : SubMulAction G X) : Set X) = ∅ := by
    rw [hD, preimage_empty]
  have key : (cohomologyMap .rel M₂ q (continuous_snd : Continuous (Prod.snd : E × X → X))
      (punit_equivariant _) (empty_subset _)).hom ((fibreMapOver (G := G) e ∅ M₂ q).hom
        ((Cech.cohomologyMap (G := PUnit.{1}) .rel M₂ q continuous_id (fun _ _ => rfl)
          hD.subset).hom b')) = (FreeGysin.orbitPullback M₂ ∅ q).hom b' := by
    apply (bijective_cohomologyMap_id_of_eq.{u, v} (M := M₂) (n := q) hD' hD'.subset).1
    have h₁ := totalPull_fibreMapOver hs e ((Cech.cohomologyMap (G := PUnit.{1}) .rel M₂ q
      continuous_id (fun _ _ => rfl) hD.subset).hom b')
    refine (cohomologyMap_cohomologyMap_apply.{u, v} M₂ q continuous_id continuous_snd
        continuous_snd
      (fun _ => rfl) hD'.subset (empty_subset _) (preimage_orbitSet_subset ⊥) _).trans
      (h₁.trans ?_)
    exact (cohomologyMap_cohomologyMap_apply.{u, v} M₂ q (orbitMk G (E × X)).continuous
        continuous_id
      (orbitMk G (E × X)).continuous (fun _ => rfl) subset_rfl hD.subset hD'.subset b').trans
      (cohomologyMap_cohomologyMap_apply.{u, v} M₂ q continuous_id (orbitMk G (E × X)).continuous
        (orbitMk G (E × X)).continuous (fun _ => rfl) hD'.subset (empty_subset _) hD'.subset
        b').symm
  rw [overBoundary_apply hT hE hA hj hK, overBoundary_apply hT hE hA hi hK]
  have hcup := (Cech.cohomologyMap_cup.{u, v} (continuous_snd : Continuous (Prod.snd : E × X → X))
    (punit_equivariant _) μ (subset_union_left (t := ∅)) (subset_union_left (t := ∅))
    (preimage_orbitSet_subset A) (empty_subset _) (preimage_orbitSet_subset A) h x _).trans
    (congrArg _ key)
  refine (congrArg _ hcup).trans ((FreeGysin.boundary_cup hK (isThom_sliceThomClass hT (hE.prod X)
    hK) μ h hi hj hij ((totalPull E A M₁ n).hom x) b').trans ?_)
  exact (cup_restrict_empty' μ hD hD.subset _ _ hij _ b').symm

end Products

end Over

end TopComb.BorelCech
