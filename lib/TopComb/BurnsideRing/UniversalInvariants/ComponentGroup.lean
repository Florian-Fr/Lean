module

public import TopComb.BurnsideRing.UniversalInvariants.ComponentHomotopy

/-!
# The universal additive group of finite `π(X)`-complexes

Let `G` be a compact Lie group, `X` a `G`-space and `π(X)` its component category. The group
`U(G; π(X))` of T. tom Dieck, *Transformation Groups*, IV(1.27), has the finite pointed
`π(X)`-complexes as generators, with the relations `[Z] = [Z']` for homotopy equivalent complexes
and `[A] - [Z] + [C] = 0` for cofibration sequences `A → Z → C`.

* `ComponentAdditiveInvariant X M`: the invariants of finite pointed `π(X)`-complexes with values in
  an abelian group `M` which respect these relations; `ComponentAdditiveInvariant.eq_cellSum`: they
  count cells.
* `FiniteGComplex.plusOver f`: for a `G`-map `f : Z → X` of a finite `G`-complex, `Z⁺` with the
  subspaces `(Z⁺)_α = Z(f, α)⁺`; for `f = α : G/H → X` this is `(G/H⁺, α)`, with
  `(G/H⁺, α)_β = Hom(β, α)⁺`.
* `ComponentAdditiveGroup X`: the group `U(G; π(X))`, with its universal property
  `ComponentAdditiveGroup.existsUnique_lift`.
* `ComponentAdditiveGroup.equivOver X`: the isomorphism `U(G; π(X)) ≅ U(G; X)`. It maps the class of
  `(G/H⁺, α)` to the basis element `[α]` and, for every `f : Z → X`, the class of `Z⁺` to `[f]`.
* `PointedComponentComplex.exists_characteristicMap`: the characteristic map of a cell of type `α`
  is a `π(X)`-map `((G/H, α) × Dⁿ)⁺ → Z`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction

universe u v w

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {X : GSpaceCat.{u} G}

open ComponentSpace hiding map_sub
open PointedComponentComplex

/-! ### Complexes over `X` with a disjoint base point -/

section Plus

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- For a `G`-map `f : Z → X` of a finite `G`-complex, the path component of `f(z)` in `X^H` is a
locally constant function of `z ∈ Z^H`. -/
theorem FiniteGComplex.isLocallyConstant_fixedPointComponent {Z : FiniteGComplex G}
    (f : Z.space ⟶ X) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    IsLocallyConstant (fixedPointComponent f hH) :=
  TopComb.isLocallyConstant_fixedPointComponent (Z.isGENR hG.out) f hH

/-- `Z⁺`, with the subspaces `Z(f, α)⁺`, as a `π(X)`-space. -/
def FiniteGComplex.plusSpace {Z : FiniteGComplex G} (f : Z.space ⟶ X) : ComponentSpace X :=
  have := Z.t2Space
  have := Z.compactSpace
  have : T2Space (ofMap f (isLocallyConstant_fixedPointComponent f)).space :=
    inferInstanceAs (T2Space (Z.space ⊕ PUnit.{u + 1}))
  have : CompactSpace (ofMap f (isLocallyConstant_fixedPointComponent f)).space :=
    inferInstanceAs (CompactSpace (Z.space ⊕ PUnit.{u + 1}))
  (ofMap f (isLocallyConstant_fixedPointComponent f)).collapseSpace (W := Z.space)
    Z.complex.isSubcomplex_base.toSubMulAction Z.complex.isSubcomplex_base.isClosed
    ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩ (fun _ _ => Sum.inl_ne_inr)
    fun _ _ _ h => Sum.inl_injective h

/-- **`Z⁺` as a `π(X)`-complex**, for a `G`-map `f : Z → X` of a finite `G`-complex: the subspaces
are `(Z⁺)_α = Z(f, α)⁺`, where `Z(f, α) = Z^H ∩ f⁻¹(X^H_α)` for `α : G/H → X`. -/
def FiniteGComplex.plusOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) : PointedComponentComplex X :=
  { FiniteGComplex.plusSpace f with
    complex := Z.plus.complex
    finite := Z.plus.finite }

/-- The points of `(Z⁺)_α`. -/
theorem FiniteGComplex.mk_mem_plusOver_sub_iff {Z : FiniteGComplex G} (f : Z.space ⟶ X)
    {α : OrbitComponent G X} {z : Z.space} :
    Collapse.mk Z.complex.isSubcomplex_base.toSubMulAction z ∈ (plusOver f).sub α ↔
      z ∈ α.fiber f := by
  have := Z.t2Space
  have := Z.compactSpace
  have : T2Space (ofMap f (isLocallyConstant_fixedPointComponent f)).space :=
    inferInstanceAs (T2Space (Z.space ⊕ PUnit.{u + 1}))
  have : CompactSpace (ofMap f (isLocallyConstant_fixedPointComponent f)).space :=
    inferInstanceAs (CompactSpace (Z.space ⊕ PUnit.{u + 1}))
  refine ((ofMap f (isLocallyConstant_fixedPointComponent f)).mk_mem_collapseSpace_iff
    (W := Z.space) Z.complex.isSubcomplex_base.toSubMulAction Z.complex.isSubcomplex_base.isClosed
    ⟨⟨Sum.inl, continuous_inl⟩, fun _ _ => rfl⟩ (fun _ _ => Sum.inl_ne_inr)
    (fun _ _ _ h => Sum.inl_injective h) (w := z) (fun h => h)).trans ?_
  constructor
  · rintro (⟨w, hw, hwz⟩ | h)
    · exact Sum.inl_injective hwz ▸ hw
    · exact absurd h Sum.inl_ne_inr
  · exact fun h => Or.inl ⟨z, h, rfl⟩

/-- The type of a point `z` of `Z⁺` is the class of the map `G z → X`. -/
theorem FiniteGComplex.hasType_plusOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) (z : Z.space) :
    (plusOver f).HasType (Collapse.mk Z.complex.isSubcomplex_base.toSubMulAction z)
      (pointClass f z) := by
  refine ⟨_, rfl, ?_, (mk_mem_plusOver_sub_iff f).2 ⟨fun _ h => h,
    OrbitComponent.mem_component_ofPoint _ (map_mem_fixedSet f fun _ h => h)⟩⟩
  ext g
  change g • z = z ↔ Collapse.mk _ (g • z) = Collapse.mk _ z
  exact ⟨fun h => congrArg _ h, fun h => (Collapse.mk_eq_mk_iff (fun h => h)).1 h⟩

/-- The cell sums of `Z⁺` are the cell sums of `Z` over `X`. -/
theorem FiniteGComplex.cellSum_plusOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) {M : Type v}
    [AddCommGroup M] (w : ComponentClass G X → M) :
    (plusOver f).cellSum w = cellSumOver f w := by
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient Z.complex.isSubcomplex_base
  let e' : (plusOver f).complex.Cells ≃ Z.complex.Cells :=
    e.trans (Equiv.subtypeUnivEquiv fun p _ _ h => h)
  refine finsum_eq_of_bijective e' e'.bijective fun p => ?_
  obtain ⟨z, hz⟩ := (e p).1.openCell_nonempty
  have h1 : cellClass f (e p).1 = (plusOver f).cellClass p := by
    rw [← pointClass_eq_cellClass f hz]
    exact (plusOver f).eq_cellClass ((he p).2.2.subset ⟨z, hz, rfl⟩) (hasType_plusOver f z)
  change _ = (-1 : ℤ) ^ (e p).1.dim • w (cellClass f (e p).1)
  rw [(he p).1, h1]

/-- **The `π(X)`-complex `(G/H⁺, α)`** for the `G`-map `α : G/H → X`, `g H ↦ g x`, has one cell, of
dimension `0` and type `[α]`. -/
theorem hasSingleCell_plusOver_orbit {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    (FiniteGComplex.plusOver (orbitHom hH hx)).HasSingleCell 0 (.ofPoint H hH hx) := by
  refine ⟨PointedFiniteGComplex.hasSingleCell_plus_orbit H hH, fun q hq => ?_⟩
  obtain ⟨z, rfl⟩ := (Collapse.mk_or_pt q).resolve_right hq
  have h := FiniteGComplex.hasType_plusOver (orbitHom hH hx) z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  convert h using 1
  refine (ComponentClass.ofPoint_eq_of_smul g (fun h => ?_) rfl).symm
  change h • ((g : G) : G ⧸ H) = (g : G ⧸ H) ↔ _
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, eq_comm, QuotientGroup.eq]
  simp [mul_assoc]

/-- For every type `c` there are complexes with one cell of type `c` in each dimension. -/
theorem PointedComponentComplex.exists_hasSingleCell (c : ComponentClass G X) (n : ℕ) :
    ∃ Z : PointedComponentComplex X, Z.HasSingleCell n c := by
  induction n with
  | zero =>
    obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
    exact ⟨_, hasSingleCell_plusOver_orbit hH hx⟩
  | succ n ih =>
    obtain ⟨Z, hZ⟩ := ih
    obtain ⟨A, hA, -, h⟩ := hZ.exists_cone
    exact ⟨_, h⟩

/-- **The characteristic maps are `π(X)`-maps**: for a cell `p` of a `π(X)`-complex `Z`, with
characteristic map `Φ : Dⁿ → Z`, and its object `α : G/H → X`, `g H ↦ g x`, the map
`((G/H, α) × Dⁿ)⁺ → Z`, `(g H, y) ↦ g Φ(y)`, is a `π(X)`-map. So a `π(X)`-complex arises from its
base point by attaching the `π(X)`-cells of tom Dieck IV(1.26). -/
theorem PointedComponentComplex.exists_characteristicMap (Z : PointedComponentComplex X)
    (p : Z.complex.Cells) : ∃ (x : X) (hx : x ∈ fixedSet (Z.cellObject p).sub X)
      (Φ : (cell hG.out (Z.cellObject p).isClosed_sub hx (ULift.{u} (CubeDisk p.1))).space ⟶
        Z.space), IsMap Φ ∧
        Z.cellObject p = .ofPoint (Z.cellObject p).sub (Z.cellObject p).isClosed_sub hx ∧
        ∀ (g : G) (y : CubeDisk p.1),
          Φ.toFun (Sum.inl (((g : G) : G ⧸ (Z.cellObject p).sub), ⟨y⟩)) =
          g • Z.complex.charMap p.1 p.2 y := by
  set α := Z.cellObject p with hα
  obtain ⟨x, hx⟩ := α.component_nonempty
  have hx' := α.component_subset hx
  let φ : (G ⧸ α.sub) × ULift.{u} (CubeDisk p.1) → Z.space := fun q =>
    cosetSMul q.1 (⟨Z.complex.charMap p.1 p.2 q.2.down, Z.sub_subset α (Z.charMap_mem_sub p _)⟩ :
      fixedSubMulAction α.sub Z.space)
  have hφ : Continuous φ := continuous_cosetSMul.comp (continuous_fst.prodMk
    (((Z.complex.charMap p.1 p.2).continuous.comp
      (continuous_uliftDown.comp continuous_snd)).subtype_mk _))
  let Φ : (cell hG.out α.isClosed_sub hx' (ULift.{u} (CubeDisk p.1))).space ⟶ Z.space :=
    { toFun := ⟨Sum.elim φ fun _ => Z.pt, hφ.sumElim continuous_const⟩
      map_smul := by
        rintro g (q | q)
        · exact cosetSMul_smul g q.1 _
        · exact (Z.smul_pt g).symm }
  refine ⟨x, hx', Φ, ⟨rfl, fun β => ?_⟩, OrbitComponent.eq_ofPoint hx, fun g y => rfl⟩
  rintro _ (⟨q, hq, rfl⟩ | rfl)
  · -- the point `q = (a H, y)` defines a morphism `β → α`
    obtain ⟨e, he⟩ := ComponentSpace.bijective_hom_apply_one β α.isClosed_sub hx'
    have hq1 : (show (G ⧸ α.sub) × ULift.{u} (CubeDisk p.1) from q).1 ∈ β.fiber (cosetHom hx') :=
      ⟨fun k hk => congrArg Prod.fst (hq.1 k hk), hq.2⟩
    let σ := e.symm ⟨_, hq1⟩
    have hσ : σ.1 ((1 : G) : G ⧸ β.sub) =
        (show (G ⧸ α.sub) × ULift.{u} (CubeDisk p.1) from q).1 := by
      rw [← he σ, e.apply_symm_apply]
    have hmem := Z.charMap_mem_sub p (show (G ⧸ α.sub) × ULift.{u} (CubeDisk p.1) from q).2.down
    have key : ∀ γ : OrbitComponent G X, ∀ (h : γ = .ofPoint α.sub α.isClosed_sub hx')
        (z : Z.space), z ∈ Z.sub γ → z ∈ Z.sub (.ofPoint α.sub α.isClosed_sub hx') := by
      rintro _ rfl z hz
      exact hz
    have h1 := Z.map_sub σ _ (key α (OrbitComponent.eq_ofPoint hx) _ hmem)
    rw [hσ] at h1
    exact h1
  · exact Z.pt_mem β

end Plus

/-! ### Additive invariants -/

variable (X) in
/-- An **additive invariant of finite pointed `π(X)`-complexes** with values in the abelian group
`M` (the relations of tom Dieck IV(1.27)). -/
structure ComponentAdditiveInvariant (M : Type v) [AddCommGroup M] where
  /-- The value on a complex. -/
  toFun : PointedComponentComplex X → M
  /-- (i) Homotopy equivalent `π(X)`-complexes have the same value. -/
  congr' : ∀ {Z W : PointedComponentComplex X},
    HomotopyEquivalent Z.toComponentSpace W.toComponentSpace → toFun Z = toFun W
  /-- (ii) `b(A) - b(Z) + b(Z/A) = 0` for a pointed subcomplex `A` of `Z`. -/
  additive' : ∀ {Z : PointedComponentComplex X} {A : Set Z.space}
    (hA : Z.complex.IsSubcomplex A {Z.pt}), toFun (subcomplex hA) - toFun Z + toFun (quot hA) = 0

namespace ComponentAdditiveInvariant

variable {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]

instance : CoeFun (ComponentAdditiveInvariant X M) fun _ => PointedComponentComplex X → M :=
  ⟨toFun⟩

/-- Invariants with the same values are equal. -/
@[ext]
theorem ext {b c : ComponentAdditiveInvariant X M} (h : ∀ Z, b Z = c Z) : b = c := by
  cases b
  cases c
  congr
  exact funext h

variable (b : ComponentAdditiveInvariant X M)

/-- The value on a complex is the sum of the values on a subcomplex and on the quotient. -/
theorem eq_add {Z : PointedComponentComplex X} {A : Set Z.space}
    (hA : Z.complex.IsSubcomplex A {Z.pt}) : b Z = b (subcomplex hA) + b (quot hA) := by
  have := b.additive' hA
  rw [sub_add_eq_add_sub, sub_eq_zero] at this
  exact this.symm

/-- The composition of an additive invariant with a homomorphism. -/
@[simps]
def map (φ : M →+ N) : ComponentAdditiveInvariant X N where
  toFun Z := φ (b Z)
  congr' h := congrArg φ (b.congr' h)
  additive' hA := by rw [← map_sub, ← map_add, b.additive' hA, map_zero]

/-- An additive invariant vanishes on a point. -/
theorem eq_zero_of_point {P : PointedComponentComplex X} (hP : ∀ z : P.space, z = P.pt) :
    b P = 0 := by
  have hA : P.complex.IsSubcomplex univ {P.pt} := P.toPointed.isSubcomplex_univ
  have key : ∀ Q : PointedComponentComplex X, (∀ z : Q.space, z = Q.pt) → b Q = b P := fun Q hQ =>
    b.congr' (.of_contraction hP ⟨Prod.snd, continuous_snd⟩ (fun _ => rfl) (fun x => hQ x)
      (fun _ _ _ => rfl) (fun _ => rfl) fun _ _ _ h => h)
  have h1 := key (subcomplex hA) fun z => Subtype.ext (hP z.1)
  have h2 := key (quot hA) P.toPointed.quot_univ_eq_pt
  have := b.eq_add hA
  rwa [h1, h2, left_eq_add] at this

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The value of an additive invariant on `(G/H⁺, α)`, for the class `c` of `α : G/H → X`. -/
def orbitValue (c : ComponentClass G X) : M := b (exists_hasSingleCell c 0).choose

/-- The value on a complex with one cell of dimension `n` and type `[α]` is
`(-1)ⁿ b(G/H⁺, α)`. -/
theorem eq_of_hasSingleCell {n : ℕ} {c : ComponentClass G X} {Z : PointedComponentComplex X}
    (hZ : Z.HasSingleCell n c) : b Z = (-1 : ℤ) ^ n • b.orbitValue c := by
  induction n generalizing Z with
  | zero =>
    rw [pow_zero, one_smul, orbitValue]
    exact b.congr' (hZ.homotopyEquivalent (exists_hasSingleCell c 0).choose_spec)
  | succ n ih =>
    obtain ⟨Y, hY⟩ := exists_hasSingleCell c n
    obtain ⟨A, hA, h1, h2⟩ := hY.exists_cone
    have h3 := b.eq_add hA
    have hU : Y.complex.IsSubcomplex univ {Y.pt} := Y.toPointed.isSubcomplex_univ
    have h4 : b Y.cone = 0 := by
      rw [b.congr' (Y.cone_homotopyEquivalent_point (P := (quot hU).toComponentSpace)
        Y.toPointed.quot_univ_eq_pt)]
      exact b.eq_zero_of_point Y.toPointed.quot_univ_eq_pt
    rw [h4, ih h1, b.congr' (h2.homotopyEquivalent hZ)] at h3
    rw [← neg_eq_of_add_eq_zero_right h3.symm, pow_succ, mul_neg_one, neg_smul]

/-- **Additive invariants count cells**: `b(Z) = ∑ (-1)ⁿ b(G/H⁺, α)`, the sum over the cells of `Z`,
an `n`-cell `G/H × Dⁿ` of type `[α]`, `α : G/H → X`, contributing `(-1)ⁿ b(G/H⁺, α)`. -/
theorem eq_cellSum (Z : PointedComponentComplex X) : b Z = Z.cellSum b.orbitValue := by
  induction hn : Nat.card Z.complex.Cells using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    rcases isEmpty_or_nonempty Z.complex.Cells with hZ | hZ
    · have : IsEmpty Z.toPointed.complex.Cells := hZ
      rw [b.eq_zero_of_point fun z => PointedFiniteGComplex.eq_pt_of_isEmpty (X := Z.toPointed) z,
        cellSum, finsum_of_isEmpty]
    · obtain ⟨A, hA, n, c, h, hlt⟩ := Z.exists_removeCell
      rw [b.eq_add hA, cellSum_eq_sub_add_quot hA, h.cellSum_eq, b.eq_of_hasSingleCell h,
        ih _ (hn ▸ hlt) (subcomplex hA) rfl]

/-- The value on `(G/H⁺, α)` for `α : G/H → X`, `g H ↦ g x`. -/
theorem orbitValue_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    b.orbitValue (.ofPoint H hH hx) = b (FiniteGComplex.plusOver (orbitHom hH hx)) := by
  rw [b.eq_of_hasSingleCell (hasSingleCell_plusOver_orbit hH hx), pow_zero, one_smul]

/-- Two additive invariants which agree on the complexes `(G/H⁺, α)` are equal. -/
theorem ext_orbit {b c : ComponentAdditiveInvariant X M}
    (h : ∀ (H : Subgroup G) (hH : IsClosed (H : Set G)) (x : X) (hx : x ∈ fixedSet H X),
      b (FiniteGComplex.plusOver (orbitHom hH hx)) =
        c (FiniteGComplex.plusOver (orbitHom hH hx))) : b = c := by
  ext Z
  have : b.orbitValue = c.orbitValue := by
    funext d
    obtain ⟨H, hH, x, hx, rfl⟩ := d.exists_eq_ofPoint
    rw [b.orbitValue_ofPoint, c.orbitValue_ofPoint, h]
  rw [b.eq_cellSum, c.eq_cellSum, this]

end ComponentAdditiveInvariant

/-- **Sums over cells are additive invariants** of finite pointed `π(X)`-complexes. -/
@[simps]
def cellSumInvariant [T2Space G] [FiniteFixedOrbits G] {M : Type v} [AddCommGroup M]
    (w : ComponentClass G X → M) : ComponentAdditiveInvariant X M where
  toFun Z := Z.cellSum w
  congr' h := cellSum_congr_of_homotopyEquivalent h w
  additive' hA := by rw [cellSum_eq_sub_add_quot hA]; abel

/-! ### The group `U(G; π(X))` -/

variable (X) in
omit [CompactSpace G] in
/-- Finite pointed `π(X)`-complexes up to homotopy equivalence. -/
def PointedComponentComplex.homotopySetoid : Setoid (PointedComponentComplex X) where
  r Z W := HomotopyEquivalent Z.toComponentSpace W.toComponentSpace
  iseqv := ⟨fun _ => homotopyEquivalent_equivalence.refl _,
    fun h => homotopyEquivalent_equivalence.symm h,
    fun h h' => homotopyEquivalent_equivalence.trans h h'⟩

variable (X) in
/-- The subgroup generated by the elements `[A] - [Z] + [Z/A]`, for the pointed subcomplexes `A` of
finite pointed `π(X)`-complexes `Z`. -/
def componentAdditivityRelations :
    AddSubgroup (FreeAbelianGroup (Quotient (PointedComponentComplex.homotopySetoid X))) :=
  AddSubgroup.closure {z | ∃ (Z : PointedComponentComplex X) (A : Set Z.space)
    (hA : Z.complex.IsSubcomplex A {Z.pt}),
      z = .of (Quotient.mk _ (subcomplex hA)) - .of (Quotient.mk _ Z) +
        .of (Quotient.mk _ (quot hA))}

variable (X) in
/-- **The group `U(G; π(X))`** of tom Dieck IV(1.27): the free abelian group generated by the
homotopy types of finite pointed `π(X)`-complexes, modulo the elements `[A] - [Z] + [Z/A]`. -/
def ComponentAdditiveGroup : Type (u + 1) :=
  FreeAbelianGroup (Quotient (PointedComponentComplex.homotopySetoid X)) ⧸
    componentAdditivityRelations X

namespace ComponentAdditiveGroup

instance : AddCommGroup (ComponentAdditiveGroup X) :=
  inferInstanceAs (AddCommGroup (_ ⧸ componentAdditivityRelations X))

variable (X) in
/-- The projection of the free abelian group onto `U(G; π(X))`. -/
def mkHom : FreeAbelianGroup (Quotient (PointedComponentComplex.homotopySetoid X)) →+
    ComponentAdditiveGroup X :=
  QuotientAddGroup.mk' (componentAdditivityRelations X)

variable (X) in
/-- The class `[Z]` of a complex, as an additive invariant with values in `U(G; π(X))`. -/
def of : ComponentAdditiveInvariant X (ComponentAdditiveGroup X) where
  toFun Z := mkHom X (.of (Quotient.mk _ Z))
  congr' h := by rw [Quotient.sound (s := PointedComponentComplex.homotopySetoid X) h]
  additive' {Z A} hA := by
    rw [← map_sub, ← map_add]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨Z, A, hA, rfl⟩)

variable {M : Type v} [AddCommGroup M]

/-- The homomorphism `U(G; π(X)) → M` defined by an additive invariant. -/
def lift (b : ComponentAdditiveInvariant X M) : ComponentAdditiveGroup X →+ M :=
  QuotientAddGroup.lift (componentAdditivityRelations X)
    (FreeAbelianGroup.lift (Quotient.lift b fun _ _ h => b.congr' h)) (by
      rw [componentAdditivityRelations, AddSubgroup.closure_le]
      rintro _ ⟨Z, A, hA, rfl⟩
      change FreeAbelianGroup.lift _ _ = 0
      rw [map_add, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of]
      exact b.additive' hA)

/-- The homomorphism defined by an invariant `b` maps `[Z]` to `b(Z)`. -/
@[simp]
theorem lift_of (b : ComponentAdditiveInvariant X M) (Z : PointedComponentComplex X) :
    lift b (of X Z) = b Z :=
  FreeAbelianGroup.lift_apply_of _ _

/-- Homomorphisms on `U(G; π(X))` are determined by their values on the classes of complexes. -/
@[ext]
theorem hom_ext {φ ψ : ComponentAdditiveGroup X →+ M} (h : ∀ Z, φ (of X Z) = ψ (of X Z)) :
    φ = ψ := by
  have h' : φ.comp (mkHom X) = ψ.comp (mkHom X) := by
    ext x
    induction x using Quotient.inductionOn with
    | _ Z => exact h Z
  ext z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (componentAdditivityRelations X) z
  exact DFunLike.congr_fun h' y

/-- **Universality of `U(G; π(X))`**: an additive invariant `b` of finite pointed `π(X)`-complexes
is `Z ↦ φ([Z])` for exactly one homomorphism `φ : U(G; π(X)) → M`. -/
theorem existsUnique_lift (b : ComponentAdditiveInvariant X M) :
    ∃! φ : ComponentAdditiveGroup X →+ M, ∀ Z, b Z = φ (of X Z) :=
  ⟨lift b, fun Z => (lift_of b Z).symm, fun φ h => hom_ext fun Z => by rw [← h, lift_of]⟩

variable [hG : Fact (TopologicalGroup.IsFiniteDimRealLieGroup G)]

/-- The class of `(G/H⁺, α)` in `U(G; π(X))`, for the class `c` of `α : G/H → X`. -/
def orbitClass (c : ComponentClass G X) : ComponentAdditiveGroup X := (of X).orbitValue c

/-- The class of `(G/H⁺, α)` for `α : G/H → X`, `g H ↦ g x`. -/
theorem orbitClass_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    orbitClass (.ofPoint H hH hx) = of X (FiniteGComplex.plusOver (orbitHom hH hx)) :=
  (of X).orbitValue_ofPoint hH hx

/-- `[Z] = ∑ (-1)ⁿ [(G/H⁺, α)]`, the sum over the cells of `Z`. -/
theorem of_eq_cellSum (Z : PointedComponentComplex X) : of X Z = Z.cellSum orbitClass :=
  (of X).eq_cellSum Z

variable [T2Space G] [FiniteFixedOrbits G]

variable (X) in
/-- The homomorphism `U(G; π(X)) → U(G; X)` which maps `[Z]` to the sum of `(-1)ⁿ [α]` over the
cells of `Z` of type `[α]`. -/
def toOver : ComponentAdditiveGroup X →+ UniversalAdditiveGroupOver X :=
  lift (cellSumInvariant UniversalAdditiveGroupOver.orbitClass)

variable (X) in
/-- The homomorphism `U(G; X) → U(G; π(X))` with `[α] ↦ [(G/H⁺, α)]` for `α : G/H → X`. -/
def ofOver : UniversalAdditiveGroupOver X →+ ComponentAdditiveGroup X :=
  ((UniversalAdditiveGroupOver.basis X).constr ℤ orbitClass).toAddMonoidHom

/-- `[α]` is mapped to the class of `(G/H⁺, α)`. -/
theorem ofOver_orbitClass (c : ComponentClass G X) :
    ofOver X (UniversalAdditiveGroupOver.orbitClass c) = orbitClass c := by
  rw [← UniversalAdditiveGroupOver.basis_apply]
  exact (UniversalAdditiveGroupOver.basis X).constr_basis ℤ _ c

omit hG in
/-- The class of `Z` is mapped to the sum of `(-1)ⁿ [α]` over its cells. -/
theorem toOver_of (Z : PointedComponentComplex X) :
    toOver X (of X Z) = Z.cellSum UniversalAdditiveGroupOver.orbitClass := lift_of _ Z

/-- The class of `(G/H⁺, α)` is mapped to `[α]`. -/
theorem toOver_orbitClass (c : ComponentClass G X) :
    toOver X (orbitClass c) = UniversalAdditiveGroupOver.orbitClass c := by
  obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
  rw [orbitClass_ofPoint, toOver_of, (hasSingleCell_plusOver_orbit hH hx).cellSum_eq, pow_zero,
    one_smul]

variable (X) in
/-- **`U(G; π(X)) ≅ U(G; X)`** (tom Dieck, p. 236–237 and Exercise IV(1.34) 5): the isomorphism maps
the class of `(G/H⁺, α)` to the basis element `[α]`, for `α : G/H → X`. -/
def equivOver : ComponentAdditiveGroup X ≃+ UniversalAdditiveGroupOver X :=
  { toOver X with
    invFun := ofOver X
    left_inv := fun x => by
      have h : (ofOver X).comp (toOver X) = AddMonoidHom.id _ := hom_ext fun Z => by
        have : Fintype Z.complex.Cells := Fintype.ofFinite _
        change ofOver X (toOver X (of X Z)) = of X Z
        rw [toOver_of, of_eq_cellSum, cellSum_eq_sum, cellSum_eq_sum, map_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [map_zsmul, ofOver_orbitClass]
      exact DFunLike.congr_fun h x
    right_inv := fun x => by
      have h : (toOver X).comp (ofOver X) = AddMonoidHom.id _ :=
        UniversalAdditiveGroupOver.hom_ext_orbitClass fun c => by
          change toOver X (ofOver X _) = _
          rw [ofOver_orbitClass, toOver_orbitClass]
          rfl
      exact DFunLike.congr_fun h x }

/-- The isomorphism `U(G; π(X)) ≅ U(G; X)` maps `[(G/H⁺, α)]` to `[α]`. -/
theorem equivOver_orbitClass (c : ComponentClass G X) :
    equivOver X (orbitClass c) = UniversalAdditiveGroupOver.orbitClass c := toOver_orbitClass c

/-- The isomorphism `U(G; π(X)) ≅ U(G; X)` counts cells. -/
theorem equivOver_of (Z : PointedComponentComplex X) :
    equivOver X (of X Z) = Z.cellSum UniversalAdditiveGroupOver.orbitClass := toOver_of Z

/-- **Complexes over `X` as `π(X)`-complexes**: for a `G`-map `f : Z → X` from a finite `G`-complex,
the isomorphism `U(G; π(X)) ≅ U(G; X)` maps the class of `Z⁺`, with the subspaces `Z(f, α)⁺`, to
the class of `f`. -/
theorem equivOver_plusOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    equivOver X (of X (FiniteGComplex.plusOver f)) = UniversalAdditiveGroupOver.mk f := by
  rw [equivOver_of, FiniteGComplex.cellSum_plusOver, UniversalAdditiveGroupOver.mk_eq_cellSumOver]

variable (X) in
/-- **`U(G; π(X))` is free abelian** with the classes of the complexes `(G/H⁺, α)` as a basis, one
for each isomorphism class of objects `α : G/H → X` of the component category. -/
def basis : Module.Basis (ComponentClass G X) ℤ (ComponentAdditiveGroup X) :=
  (UniversalAdditiveGroupOver.basis X).map (equivOver X).symm.toIntLinearEquiv

/-- The elements of the basis of `U(G; π(X))`. -/
@[simp]
theorem basis_apply (c : ComponentClass G X) : basis X c = orbitClass c := by
  rw [basis, Module.Basis.map_apply, UniversalAdditiveGroupOver.basis_apply]
  exact (equivOver X).symm_apply_eq.2 (equivOver_orbitClass c).symm

end ComponentAdditiveGroup

end TopComb
