module

public import TopComb.AdditiveInvariant.Over.CellTypes

/-!
# Homomorphisms on `U(G; X)`: functoriality in `X`, and the case of a point

* `TopComb.FiniteCellData.apply_toComplex`: the value of an additive invariant over `X` on a complex
  given by cell data `D` is the sum over the cells of `D`.
* `TopComb.UniversalAdditiveGroupOver.ofClasses t : U(G; X) → A`: the homomorphism with
  `[α] ↦ t(α)`; it maps `[f]` to the sum of `(-1)ⁿ t(α)` over the cells. The homomorphisms of
  T. tom Dieck, *Transformation Groups*, IV(1.21)–(1.24), are constructed in this way.
* `UniversalAdditiveGroupOver.map φ : U(G; X) → U(G; Y)`, `[f] ↦ [φ f]`, for a `G`-map `φ : X → Y`.
* `UniversalAdditiveGroupOver.pointEquiv : U(G; X) ≃ U(G)` for a point `X`, `[Z → X] ↦ u(Z⁺)`
  (tom Dieck, p. 232).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

/-! ### Complexes given by cell data -/

omit [IsTopologicalGroup G] in
/-- The open `n`-cells of a complex are those of any presentation of its `n`-skeleton. -/
theorem RelGCWComplex.exists_cell_equiv_openCell {Z : Type u} [TopologicalSpace Z] [MulAction G Z]
    {C D : Set Z} (K : RelGCWComplex G C D) {n : ℕ}
    (c : GCellAttachment.{u, u, u} G (K.skeletonLT n) (K.skeletonLT (n + 1)) n) :
    ∃ e : K.cell n ≃ c.ι, ∀ j, K.openCell n j = c.openCell (e j) := by
  have hsub : ∀ i, c.openCell i ⊆ K.skeletonLT (n + 1) \ K.skeletonLT n := fun i x hx ↦
    ⟨c.openCell_subset i hx, disjoint_left.1 (c.openCell_disjoint_base i) hx⟩
  obtain ⟨e, he⟩ := c.exists_equiv (K.cells n) (K.isClosed_skeletonLT n) (K.isClosed_skeletonLT n)
    (f := id) (r := id) continuousOn_id continuousOn_id (fun _ _ _ ↦ rfl) (image_id _)
    (fun _ _ ↦ rfl) Subset.rfl (fun j _ ↦ hsub j)
  exact ⟨e.trans (Equiv.subtypeUnivEquiv hsub), fun j ↦ (image_id _).symm.trans (he j).1⟩

namespace FiniteCellData

variable {Z : GSpaceCat.{u} G} (D : FiniteCellData Z)

/-- The type of a cell `G/K × Dⁿ`: the class of the map `G/K → X` defined by the centre. -/
def cellClass (f : Z ⟶ X) (p : Σ n, D.ι n) : ComponentClass G X :=
  .ofPoint (D.isotropy p.2) (D.isClosed_isotropy p.2)
    (x := f.toFun (D.charMap p.2 (CubeDisk.center p.1))) fun k hk ↦ by
      rw [← f.map_smul, D.smul_charMap p.2 k hk]

variable [CompactSpace G]

/-- **The value of an additive invariant** on the complex defined by `D` is the sum over the cells
of `D`. -/
theorem apply_toComplex [T2Space Z] {M : Type v} [AddCommGroup M]
    (a : FiniteAdditiveInvariantOver X M) (f : Z ⟶ X) : a D.toComplex f =
      ∑ᶠ p : Σ n, D.ι n, (-1 : ℤ) ^ p.1 • a.orbitValue (D.cellClass f p) := by
  refine (a.eq_cellSumOver (Z := D.toComplex) f).trans ?_
  choose e he using fun n ↦ RelGCWComplex.exists_cell_equiv_openCell D.toGCWComplex (D.attachment n)
  refine finsum_eq_of_bijective (Equiv.sigmaCongrRight e) (Equiv.bijective _) fun p ↦ ?_
  change _ = (-1 : ℤ) ^ p.1 • a.orbitValue (D.cellClass f ⟨p.1, e p.1 p.2⟩)
  congr 2
  have h1 : D.charMap (e p.1 p.2) (CubeDisk.center p.1) ∈
      RelGCWComplex.Cells.openCell (K := D.toComplex.complex) p := by
    have h2 : (D.attachment p.1).openCell (e p.1 p.2) =
      RelGCWComplex.Cells.openCell (K := D.toComplex.complex) p := (he p.1 p.2).symm
    rw [← h2]
    exact ⟨1, CubeDisk.center p.1, by simp, one_smul _ _⟩
  rw [← FiniteGComplex.pointClass_eq_cellClass (Z := D.toComplex) f h1]
  refine ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) (one_smul G _).symm
  have h3 := (D.attachment p.1).smul_eq_self_iff (e p.1 p.2) (g := 1) (a := h)
    (x := CubeDisk.center p.1) (by simp)
  rw [one_smul] at h3
  exact h3

end FiniteCellData

/-! ### Homomorphisms on `U(G; X)` -/

namespace FiniteAdditiveInvariantOver

omit [IsTopologicalGroup G] in
/-- The additive invariant `f ↦ a[φ f]` for a `G`-map `φ : X → Y`. -/
def comap {Y : GSpaceCat.{u} G} {M : Type v} [AddCommGroup M] (φ : X ⟶ Y)
    (a : FiniteAdditiveInvariantOver Y M) : FiniteAdditiveInvariantOver X M where
  toFun Z f := a Z (f ≫ φ)
  congr' σ hσ h := a.congr' σ hσ (h.comp_right φ)
  pushout' hk hP f := a.pushout' hk hP (f ≫ φ)
  empty' Z f h := a.empty' Z (f ≫ φ) h

end FiniteAdditiveInvariantOver

namespace UniversalAdditiveGroupOver

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G] {A : Type v} [AddCommGroup A]

/-- The homomorphism `U(G; X) → A` with `[α] ↦ t(α)`. -/
def ofClasses (t : ComponentClass G X → A) : UniversalAdditiveGroupOver X →+ A :=
  ((basis X).constr ℤ t).toAddMonoidHom

@[simp]
theorem ofClasses_orbitClass (t : ComponentClass G X → A) (c : ComponentClass G X) :
    ofClasses t (orbitClass c) = t c := by
  rw [← basis_apply]
  exact (basis X).constr_basis ℤ _ c

theorem ofClasses_mk (t : ComponentClass G X → A) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    ofClasses t (mk f) = FiniteGComplex.cellSumOver f t := by
  rw [mk_eq_cellSumOver, FiniteGComplex.map_cellSumOver]
  exact congrArg _ (funext fun c ↦ ofClasses_orbitClass t c)

variable {Y W : GSpaceCat.{u} G}

/-- The homomorphism `U(G; X) → U(G; Y)`, `[f] ↦ [φ f]`, of a `G`-map `φ : X → Y`. -/
def map (φ : X ⟶ Y) : UniversalAdditiveGroupOver X →+ UniversalAdditiveGroupOver Y :=
  lift ((of Y).comap φ)

@[simp]
theorem map_mk (φ : X ⟶ Y) {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    map φ (mk f) = mk (f ≫ φ) := lift_mk _ f

theorem map_id (x : UniversalAdditiveGroupOver X) : map (𝟙 X) x = x := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  exact map_mk _ f

theorem map_comp (φ : X ⟶ Y) (ψ : Y ⟶ W) (x : UniversalAdditiveGroupOver X) :
    map (φ ≫ ψ) x = map ψ (map φ x) := by
  obtain ⟨Z, f, rfl⟩ := mk_surjective x
  rw [map_mk, map_mk, map_mk, Category.assoc]

end UniversalAdditiveGroupOver

/-! ### The case of a point -/

section Point

variable [Unique X]

omit [IsTopologicalGroup G] in
theorem fixedSet_of_unique (H : Subgroup G) (x : X) : x ∈ fixedSet H X := fun _ _ ↦
  Subsingleton.elim _ _

/-- For a point `X`, the isomorphism classes of objects of `π₀(G, X)` are the conjugacy classes of
closed subgroups. -/
def pointClassEquiv : ComponentClass G X ≃ ClosedOrbitType G where
  toFun c := ⟨c.orbitType, by
    obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
    exact isClosed_of_orbitType_eq (Quotient.out_eq _).symm hH⟩
  invFun o := .ofPoint o.1.out o.2 (fixedSet_of_unique _ (default : X))
  left_inv c := by
    obtain ⟨H, hH, x, hx, rfl⟩ := c.exists_eq_ofPoint
    refine ComponentClass.ofPoint_eq_ofPoint_iff.2 ?_
    obtain ⟨g, hg⟩ := OrbitType.mk_eq_mk_iff.1 (Quotient.out_eq (OrbitType.mk H))
    refine ⟨g⁻¹, fun h ↦ ?_, ?_⟩
    · have h1 := SetLike.ext_iff.1 hg (g⁻¹⁻¹ * h * g⁻¹)
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply] at h1
      refine Iff.trans (iff_of_eq (congrArg (· ∈ Quotient.out (OrbitType.mk H)) ?_)) h1
      group
    · rw [Subsingleton.elim (g⁻¹ • x) default]
      exact JoinedIn.refl (fixedSet_of_unique _ _)
  right_inv o := Subtype.ext (Quotient.out_eq _)

theorem pointClassEquiv_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) : pointClassEquiv (.ofPoint H hH hx) = .mk H hH := rfl

variable [CompactSpace G] [T2Space G] [FiniteFixedOrbits G]

namespace UniversalAdditiveGroupOver

variable (X) in
/-- **`U(G; pt) ≅ U(G)`** (tom Dieck, p. 232), with `[Z → pt] ↦ u(Z⁺)`. -/
def pointEquiv : UniversalAdditiveGroupOver X ≃+ UniversalAdditiveGroup G :=
  ((basis X).equiv (UniversalAdditiveGroup.basis G) pointClassEquiv).toAddEquiv

theorem pointEquiv_orbitClass (c : ComponentClass G X) : pointEquiv X (orbitClass c) =
    UniversalAdditiveGroup.orbitClass (pointClassEquiv c) := by
  rw [← basis_apply, ← UniversalAdditiveGroup.basis_apply]
  exact (basis X).equiv_apply _ _ _

theorem pointEquiv_mk {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    pointEquiv X (mk f) = UniversalAdditiveGroup.of G Z.plus := by
  rw [mk_eq_cellSumOver]
  refine (FiniteGComplex.map_cellSumOver f (pointEquiv X).toAddMonoidHom orbitClass).trans ?_
  rw [(UniversalAdditiveGroup.of G).eq_cellSum, FiniteGComplex.cellSum_plus]
  refine finsum_congr fun p ↦ congrArg _ ?_
  have hK := (Z.complex.cells p.1).isClosed_isotropy p.2
  refine (pointEquiv_orbitClass _).trans ?_
  change _ = (UniversalAdditiveGroup.of G).orbitValue (OrbitType.mk (Z.complex.isotropy p.1 p.2))
  rw [(UniversalAdditiveGroup.of G).orbitValue_mk _ hK, UniversalAdditiveGroup.of_orbit hK]
  rfl

end UniversalAdditiveGroupOver

end Point

end TopComb
