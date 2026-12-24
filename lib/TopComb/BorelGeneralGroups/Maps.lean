module

public import TopComb.ClassifyingSpaces.Circle.TorusModel
public import TopComb.Cohomology.BorelDimension.JoinThom
public import TopComb.TransformationGroups.BorelComparisonFiber

/-!
# Maps of Borel pairs for topological groups

For a topological group `G`, a `G`-space `X` and an invariant subset `A`, let `(X_G, A_G)` be the
pair of Borel constructions formed with Milnor's countable join `EG`
(`TopComb.JoinBorel.pair A`). Let `φ : K → G` be a continuous homomorphism, and let `f : X → Y` be a
continuous map from a `K`-space to a `G`-space with `f (k x) = φ(k) f(x)`. The maps
`Eφ : EK → EG` and `f` induce `X_K → Y_G`, `[e, x] ↦ [Eφ(e), f(x)]`, over `Bφ : BK → BG`. For the
identity of `G` this is the map induced by a `G`-map, and for the inclusion of a subgroup and the
identity of `X` it induces the restriction `H*_G(X, A) → H*_K(X, A)`.

This is the functoriality in T. tom Dieck, *Transformation Groups*, de Gruyter 1987, III.(1.1),
(1.3), (1.6) and (1.8).

* `MilnorJoin.mapHom_id`, `MilnorJoin.mapHom_comp`: Milnor's join is a functor (for the classifying
  spaces see `TopComb.classifyingMap_id` and `TopComb.classifyingMap_comp`);
* `JoinBorel.change`, `JoinBorel.changePair`: the induced maps of Borel constructions and pairs;
  `JoinBorel.changePair_comp`: composition; `JoinBorel.changePair_projHom`: compatibility with the
  projections to the classifying spaces;
* `JoinBorel.inducedPair`: the map of pairs of a `G`-map;
* `JoinBorel.singularCohomologyMap_changePair_eq`: homotopy invariance;
* `JoinBorel.exists_fiberHomotopyEquiv`: an equivariant map which is a homotopy equivalence induces
  a fibre homotopy equivalence over `BG`;
* `JoinBorel.isIso_inducedPair`: it induces isomorphisms of Borel cohomology of pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology MulAction TauCeti TopCat

namespace TopComb

/-! ### Milnor's construction as a functor -/

section Functor

variable {G H L : Type*} [Group G] [Group H] [Group L] [TopologicalSpace G] [TopologicalSpace H]
  [TopologicalSpace L]

/-- The map `E id` is the identity. -/
theorem MilnorJoin.mapHom_id (x : MilnorJoin G) :
    MilnorJoin.mapHom (ContinuousMonoidHom.id G) x = x := rfl

/-- The map `E(ψ φ)` is the composite of `Eφ` and `Eψ`. -/
theorem MilnorJoin.mapHom_comp (ψ : H →ₜ* L) (φ : G →ₜ* H) (x : MilnorJoin G) :
    MilnorJoin.mapHom (ψ.comp φ) x = MilnorJoin.mapHom ψ (MilnorJoin.mapHom φ x) := rfl

end Functor

namespace JoinBorel

/-! ### Maps along a homomorphism -/

section Change

variable {K G L : Type} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G] [Group L]
  [TopologicalSpace L] {X Y Z : Type} [TopologicalSpace X] [MulAction K X] [TopologicalSpace Y]
  [MulAction G Y] [TopologicalSpace Z] [MulAction L Z]

/-- The map `X_K → Y_G`, `[e, x] ↦ [Eφ(e), f(x)]`, of a homomorphism `φ : K → G` and a map
`f : X → Y` with `f (k x) = φ(k) f(x)`. -/
def change (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x) :
    C(Space K X, Space G Y) where
  toFun := Quotient.map (Prod.map (MilnorJoin.mapHom φ) f) fun _ y ⟨k, hk⟩ ↦
    ⟨φ k, by rw [← hk]; exact Prod.ext (MilnorJoin.mapHom_smul φ k y.1).symm (hf k y.2).symm⟩
  continuous_toFun := (continuous_quotient_mk'.comp
    ((MilnorJoin.mapHom φ).continuous.prodMap f.continuous)).quotient_lift _

/-- The induced map on the class of a point. -/
@[simp] theorem change_mk (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (z : MilnorJoin K × X) :
    change φ f hf (Quotient.mk _ z) = Quotient.mk _ (MilnorJoin.mapHom φ z.1, f z.2) := rfl

/-- The map `X_K → Y_G` lies over `Bφ : BK → BG`. -/
theorem proj_comp_change (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x) :
    (proj G Y).comp (change φ f hf) = (classifyingMap φ).comp (proj K X) :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

/-- The map along the identity of the group is the map induced by an equivariant map. -/
theorem change_id {W : Type} [TopologicalSpace W] [MulAction G W] (f : EquivariantMap G W Y) :
    change (ContinuousMonoidHom.id G) f.toContinuousMap f.map_smul' = induced f :=
  ContinuousMap.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl

variable [IsTopologicalGroup K] [IsTopologicalGroup G] [IsTopologicalGroup L] [ContinuousSMul K X]
  [ContinuousSMul G Y] [ContinuousSMul L Z] (A : SubMulAction K X) (B : SubMulAction G Y)
  (D : SubMulAction L Z)

/-- The map of pairs `(X_K, A_K) → (Y_G, B_G)`, `[e, x] ↦ [Eφ(e), f(x)]`, of a homomorphism
`φ : K → G` and a map `f : (X, A) → (Y, B)` with `f (k x) = φ(k) f(x)`. -/
def changePair (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (hA : ∀ x ∈ A, f x ∈ B) : pair A ⟶ pair B :=
  TopPair.ofHom (X := pair A) (Y := pair B) (ofHom (change φ f hf))
    (ofHom (change φ (⟨fun x ↦ ⟨f x, hA x x.2⟩, by fun_prop⟩ : C(A, B))
      fun k x ↦ Subtype.ext (hf k x)))
    (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The ambient map of the map of pairs. -/
theorem changePair_fst (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (hA : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.fst (changePair A B φ f hf hA) = ofHom (change φ f hf) := rfl

/-- The map of the subspaces of the map of pairs. -/
theorem changePair_snd (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (hA : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.snd (changePair A B φ f hf hA) =
      ofHom (change φ (⟨fun x ↦ ⟨f x, hA x x.2⟩, by fun_prop⟩ : C(A, B))
        fun k x ↦ Subtype.ext (hf k x)) := rfl

/-- The map of pairs lies over `Bφ : BK → BG`. -/
theorem changePair_projHom (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (hA : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.fst (changePair A B φ f hf hA) ≫ projHom G Y =
      projHom K X ≫ ofHom (classifyingMap φ) :=
  congrArg ofHom (proj_comp_change φ f hf)

/-- The maps of pairs are compatible with the composition of homomorphisms and maps. -/
theorem changePair_comp (φ : K →ₜ* G) (f : C(X, Y)) (hf : ∀ (k : K) x, f (k • x) = φ k • f x)
    (hA : ∀ x ∈ A, f x ∈ B) (ψ : G →ₜ* L) (g : C(Y, Z))
    (hg : ∀ (a : G) y, g (a • y) = ψ a • g y) (hB : ∀ y ∈ B, g y ∈ D) :
    changePair A B φ f hf hA ≫ changePair B D ψ g hg hB =
      changePair A D (ψ.comp φ) (g.comp f)
        (fun k x ↦ (congrArg g (hf k x)).trans (hg (φ k) (f x))) fun x hx ↦ hB _ (hA x hx) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- The map of pairs of the identities is the identity. -/
theorem changePair_id :
    changePair A A (ContinuousMonoidHom.id K) (ContinuousMap.id X) (fun _ _ ↦ rfl)
      (fun _ h ↦ h) = 𝟙 (pair A) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

variable {A B}

/-- Maps of pairs along the same homomorphism with equal underlying maps are equal. -/
theorem changePair_congr {φ ψ : K →ₜ* G} {f g : C(X, Y)}
    {hf : ∀ (k : K) x, f (k • x) = φ k • f x} {hg : ∀ (k : K) x, g (k • x) = ψ k • g x}
    {hA : ∀ x ∈ A, f x ∈ B} {hA' : ∀ x ∈ A, g x ∈ B} (hφ : φ = ψ) (h : f = g) :
    changePair A B φ f hf hA = changePair A B ψ g hg hA' := by
  subst hφ h
  rfl

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (M : C)

omit [IsTopologicalGroup G] [ContinuousSMul G Y] in
/-- A homotopy of maps `X_K → Y_G` over `Bφ` from a homotopy through maps `h_t : X → Y` with
`h_t (k x) = φ(k) h_t(x)`. -/
theorem exists_homotopy_change (φ : K →ₜ* G) {f g : C(X, Y)}
    (hf : ∀ (k : K) x, f (k • x) = φ k • f x) (hg : ∀ (k : K) x, g (k • x) = φ k • g x)
    (H : f.Homotopy g) (hH : ∀ t (k : K) x, H (t, k • x) = φ k • H (t, x)) :
    ∃ F : (change φ f hf).Homotopy (change φ g hg),
      (∀ t z, F (t, Quotient.mk _ z) =
        (Quotient.mk _ (MilnorJoin.mapHom φ z.1, H (t, z.2)) : Space G Y)) ∧
      ∀ t z, proj G Y (F (t, z)) = classifyingMap φ (proj K X z) := by
  let q : MilnorJoin K × X → Space K X := Quotient.mk _
  have hq : IsOpenQuotientMap q := isOpenQuotientMap_quotientMk
  have hQ : IsQuotientMap (Prod.map id q : unitInterval × (MilnorJoin K × X) → _) :=
    (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  let F : unitInterval × Space K X → Space G Y := fun p ↦
    Quotient.lift (fun z : MilnorJoin K × X ↦
      (Quotient.mk _ (MilnorJoin.mapHom φ z.1, H (p.1, z.2)) : Space G Y)) (by
        rintro _ z ⟨k, rfl⟩
        exact Quotient.sound ⟨φ k, Prod.ext (MilnorJoin.mapHom_smul φ k z.1).symm
          (hH p.1 k z.2).symm⟩) p.2
  have hF : Continuous F := hQ.continuous_iff.2 (continuous_quotient_mk'.comp
    (((MilnorJoin.mapHom φ).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
      (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
  refine ⟨⟨⟨F, hF⟩, fun z ↦ ?_, fun z ↦ ?_⟩, fun _ _ ↦ rfl, fun t z ↦ ?_⟩
  · induction z using Quotient.inductionOn with | _ z
    exact congrArg (fun y ↦ (Quotient.mk _ (MilnorJoin.mapHom φ z.1, y) : Space G Y))
      (H.map_zero_left z.2)
  · induction z using Quotient.inductionOn with | _ z
    exact congrArg (fun y ↦ (Quotient.mk _ (MilnorJoin.mapHom φ z.1, y) : Space G Y))
      (H.map_one_left z.2)
  · induction z using Quotient.inductionOn with | _ z
    rfl

/-- **Homotopy invariance** (T. tom Dieck, *Transformation Groups*, III.(1.3)): if `f` and `g` are
homotopic through maps of pairs `h_t : (X, A) → (Y, B)` with `h_t (k x) = φ(k) h_t(x)`, then they
induce the same homomorphism `H*_G(Y, B) → H*_K(X, A)`. -/
theorem singularCohomologyMap_changePair_eq (φ : K →ₜ* G) {f g : C(X, Y)}
    (hf : ∀ (k : K) x, f (k • x) = φ k • f x) (hg : ∀ (k : K) x, g (k • x) = φ k • g x)
    (hfA : ∀ x ∈ A, f x ∈ B) (hgA : ∀ x ∈ A, g x ∈ B) (H : f.Homotopy g)
    (hH : ∀ t (k : K) x, H (t, k • x) = φ k • H (t, x)) (hHA : ∀ t, ∀ x ∈ A, H (t, x) ∈ B)
    (n : ℕ) :
    TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (changePair A B φ f hf hfA) n =
      TopPair.singularCohomologyMap (changePair A B φ g hg hgA) n := by
  obtain ⟨F, hF, -⟩ := exists_homotopy_change φ hf hg H hH
  let H' : (⟨fun x : A ↦ (⟨f x, hfA x x.2⟩ : B), by fun_prop⟩ : C(A, B)).Homotopy
      ⟨fun x : A ↦ (⟨g x, hgA x x.2⟩ : B), by fun_prop⟩ :=
    { toFun := fun p ↦ ⟨H (p.1, p.2), hHA p.1 _ p.2.2⟩
      map_zero_left := fun x ↦ Subtype.ext (H.map_zero_left x.1)
      map_one_left := fun x ↦ Subtype.ext (H.map_one_left x.1) }
  obtain ⟨F', hF', -⟩ := exists_homotopy_change (X := A) (Y := B) φ
    (fun k x ↦ Subtype.ext (hf k x)) (fun k x ↦ Subtype.ext (hg k x)) H'
    fun t k x ↦ Subtype.ext (hH t k x)
  refine TopPair.Homotopy.congr_singularCohomologyMap (f := changePair A B φ f hf hfA)
    (g := changePair A B φ g hg hgA) ⟨F, F', TopCat.ext fun p ↦ ?_⟩ R k M n
  obtain ⟨z, t⟩ := p
  induction z using Quotient.inductionOn with | _ z
  exact (hF t.down (z.1, z.2.1)).trans (congrArg (incl B) (hF' t.down z)).symm

end Change

/-! ### Equivariant maps -/

section Equivariant

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X Y : Type}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] (A : SubMulAction G X) (B : SubMulAction G Y)

/-- The map of pairs `(X_G, A_G) → (Y_G, B_G)` of an equivariant map `(X, A) → (Y, B)`. -/
def inducedPair (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) : pair A ⟶ pair B :=
  changePair A B (ContinuousMonoidHom.id G) f.toContinuousMap f.map_smul' hf

/-- The ambient map of the map of pairs of an equivariant map. -/
theorem inducedPair_fst (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.fst (inducedPair A B f hf) = ofHom (induced f) :=
  (changePair_fst A B _ _ _ _).trans (congrArg ofHom (change_id f))

/-- The map of pairs of an equivariant map lies over `BG`. -/
theorem inducedPair_projHom (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B) :
    TopPair.Hom.fst (inducedPair A B f hf) ≫ projHom G Y = projHom G X := by
  rw [inducedPair_fst]
  exact congrArg ofHom (proj_comp_induced f)

/-- The map of pairs of the identity. -/
theorem inducedPair_id : inducedPair A A (EquivariantMap.id G X) (fun _ h ↦ h) = 𝟙 (pair A) :=
  changePair_id A

variable {Z : Type} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  (D : SubMulAction G Z)

/-- The map of pairs of a composite. -/
theorem inducedPair_comp (f : EquivariantMap G X Y) (hf : ∀ x ∈ A, f x ∈ B)
    (g : EquivariantMap G Y Z) (hg : ∀ y ∈ B, g y ∈ D) :
    inducedPair A B f hf ≫ inducedPair B D g hg =
      inducedPair A D (g.comp f) fun x hx ↦ hg _ (hf x hx) :=
  TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl)

/-- **Homotopy equivalences** (T. tom Dieck, *Transformation Groups*, III.1, p. 177, with I.(8.18)):
an equivariant map which is a homotopy equivalence of spaces induces a fibre homotopy equivalence
`X_G → Y_G` over `BG`. -/
theorem exists_fiberHomotopyEquiv (f : EquivariantMap G X Y)
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.toContinuousMap) :
    ∃ v : FiberHomotopyEquiv (proj G X) (proj G Y), v.toFun = induced f := by
  obtain ⟨e, he⟩ := hf
  have h : ∀ (g : G) x, e (g • x) = g • e x := fun g x ↦ by
    rw [he]
    exact f.map_smul' g x
  have hp := MilnorJoin.prod_equiv e h
  rw [he] at hp
  exact BorelComparison.fiber_equiv (⟨(ContinuousMap.id (MilnorJoin G)).prodMap f.toContinuousMap,
    fun g z ↦ Prod.ext rfl (f.map_smul' g z.2)⟩ : EquivariantMap G _ _) (fun _ ↦ rfl) hp

/-- An equivariant map which is a homotopy equivalence of spaces induces a homotopy equivalence of
Borel constructions. -/
theorem exists_homotopyEquiv_induced (f : EquivariantMap G X Y)
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.toContinuousMap) :
    ∃ v : ContinuousMap.HomotopyEquiv (Space G X) (Space G Y), v.toFun = induced f := by
  obtain ⟨v, hv⟩ := exists_fiberHomotopyEquiv f hf
  exact ⟨⟨v.toFun, v.invFun, v.left_inv.map fun H ↦ H.toHomotopy,
    v.right_inv.map fun H ↦ H.toHomotopy⟩, hv⟩

variable {C : Type*} [Category C] [HasCoproducts.{0} C] [Abelian C] (R : C) (k : Type*) [Ring k]
  [Linear k C] (M : C)

/-- An equivariant map of pairs `(X, A) → (Y, B)` which is a homotopy equivalence `X → Y` and
restricts to a homotopy equivalence `A → B` (the equivariance of the inverse maps and homotopies is
not needed) induces isomorphisms `H*_G(Y, B) ≅ H*_G(X, A)`. -/
theorem isIso_inducedPair (f : EquivariantMap G X Y) (hA : ∀ x ∈ A, f x ∈ B)
    (hf : ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f.toContinuousMap)
    (hfA : ∃ e : ContinuousMap.HomotopyEquiv A B, ∀ x : A, (e x : Y) = f x) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := M) (inducedPair A B f hA) n) := by
  obtain ⟨v, hv⟩ := exists_homotopyEquiv_induced f hf
  let fA : EquivariantMap G A B :=
    ⟨⟨fun x ↦ ⟨f x, hA x x.2⟩, by fun_prop⟩, fun g x ↦ Subtype.ext (f.map_smul' g x)⟩
  obtain ⟨w, hw⟩ := exists_homotopyEquiv_induced fA (by
    obtain ⟨e, he⟩ := hfA
    exact ⟨e, ContinuousMap.ext fun x ↦ Subtype.ext (he x)⟩)
  refine TopPair.isIso_singularCohomologyMap_of_forall_isIso _ (fun m ↦ ?_) (fun m ↦ ?_) n
  · rw [inducedPair_fst, ← hv]
    exact v.isIso_singularCohomologyMap R k M m
  · rw [show TopPair.Hom.snd (inducedPair A B f hA) = ofHom (induced fA) from
      TopCat.ext fun z ↦ Quotient.inductionOn z fun _ ↦ rfl, ← hw]
    exact w.isIso_singularCohomologyMap R k M m

end Equivariant

end JoinBorel

end TopComb
