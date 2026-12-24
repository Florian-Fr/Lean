module

public import TopComb.AdditiveInvariant.Over.Invariant
public import TopComb.AdditiveInvariant.Over.Component
public import TopComb.AdditiveInvariant.GComplex.Cone
public import TopComb.Homotopy.Cube

/-!
# Additive invariants over `X` count cells by their type

Let `G` be a compact group, `X` a `G`-space and `f : Z → X` a `G`-map from a finite `G`-complex. A
cell `G/K × Dⁿ` of `Z` defines, by restriction of `f` to the orbit of the centre of the cell, an
isomorphism class of objects `G/K → X` of the component category `π₀(G, X)`, the type of the cell
(T. tom Dieck, *Transformation Groups*, p. 234).

* `TopComb.FiniteGComplex.pointClass f z`: the class of `G z → X` for a point `z`;
  `FiniteGComplex.cellClass f p`: the type of the cell `p`, the class of each of its points
  (`pointClass_eq_cellClass`).
* `TopComb.FiniteGComplex.cellSumOver f w = ∑ (-1)ⁿ w(type)`, the sum over the cells of `Z`.
* `TopComb.FiniteAdditiveInvariantOver.eq_cellSumOver`: for every additive invariant `a` over `X`,
  `a[f] = ∑ (-1)ⁿ a[type]`, the sum over the cells. For the proof remove a cell of maximal
  dimension: `Z` is the pushout of `G/K × S^{n-1} → G/K × Dⁿ` and the attaching map.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory Metric MulAction

namespace TopComb

universe u v

local notation "I" => unitInterval

attribute [-instance] PUnit.instMulAction PUnit.instSMul_mathlib

variable {G : Type u} [Group G] [TopologicalSpace G]

/-! ### Maps out of `G/K` and `G/K × W` -/

section OrbitHom

variable [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

/-- The `G`-map `G/H → X`, `g H ↦ g x`, for `x ∈ X^H`. -/
def orbitHom {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X) :
    (FiniteGComplex.orbit H hH).space ⟶ X where
  toFun := (OrbitComponent.pointMap H hx).toContinuousMap
  map_smul g q := (OrbitComponent.pointMap H hx).map_smul g q

theorem orbitHom_mk {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X} (hx : x ∈ fixedSet H X)
    (g : G) : (orbitHom hH hx).toFun (g : G ⧸ H) = g • x := rfl

/-- The `G`-map `G/K × W → T`, `(g K, w) ↦ g ψ(w)`, for `ψ : W → T^K`. -/
theorem exists_orbitProd_hom {K : Subgroup G} {W T : Type*} [TopologicalSpace W]
    [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T] (ψ : C(W, T))
    (hψ : ∀ k ∈ K, ∀ w, k • ψ w = ψ w) : ∃ Φ : C((G ⧸ K) × W, T),
      (∀ (g : G) w, Φ ((g : G ⧸ K), w) = g • ψ w) ∧ ∀ (g : G) q w, Φ (g • q, w) = g • Φ (q, w) :=
  ⟨((orbitProdEquiv K W).symm ⟨ψ, hψ⟩).1, fun _ _ ↦ rfl, ((orbitProdEquiv K W).symm ⟨ψ, hψ⟩).2⟩

/-- Points in one path component of `X^H` define homotopic maps `G/H → X`. -/
theorem gHomotopic_orbitHom {H : Subgroup G} (hH : IsClosed (H : Set G)) {x y : X}
    (hx : x ∈ fixedSet H X) (hy : y ∈ fixedSet H X) (h : JoinedIn (fixedSet H X) x y) :
    GSpaceCat.GHomotopic (orbitHom hH hx) (orbitHom hH hy) := by
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_orbitProd_hom (K := H) h.somePath.toContinuousMap
    fun k hk t ↦ h.somePath_mem t k hk
  refine ⟨⟨Φ.comp ContinuousMap.prodSwap, fun q ↦ ?_, fun q ↦ ?_⟩, fun t g q ↦ hΦG g q t⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hΦ g 0).trans (congrArg (g • ·) h.somePath.source)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (hΦ g 1).trans (congrArg (g • ·) h.somePath.target)

end OrbitHom

/-- Isomorphic objects `G/H → X`, `G/K → X` of `π₀(G, X)` are `G`-homotopy equivalent over `X`. -/
theorem exists_orbit_equiv [IsTopologicalGroup G] {X : GSpaceCat.{u} G} {H K : Subgroup G}
    {hH : IsClosed (H : Set G)} {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X}
    {hy : y ∈ fixedSet K X} (h : ComponentClass.ofPoint H hH hx = ComponentClass.ofPoint K hK hy) :
    ∃ σ : (FiniteGComplex.orbit H hH).space ⟶ (FiniteGComplex.orbit K hK).space,
      GSpaceCat.IsGHomotopyEquiv σ ∧
        GSpaceCat.GHomotopic (σ ≫ orbitHom hK hy) (orbitHom hH hx) := by
  obtain ⟨g, hg, hj⟩ := ComponentClass.ofPoint_eq_ofPoint_iff.1 h
  have h1 : ∀ h ∈ H, h • (g : G ⧸ K) = (g : G ⧸ K) := fun h hh ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    refine (QuotientGroup.eq.2 ?_).symm
    simpa [mul_assoc] using (hg h).1 hh
  have h2 : ∀ k ∈ K, k • ((g⁻¹ : G) : G ⧸ H) = ((g⁻¹ : G) : G ⧸ H) := fun k hk ↦ by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]
    refine (QuotientGroup.eq.2 ?_).symm
    refine (hg _).2 ?_
    simpa [mul_assoc] using hk
  let σ : (FiniteGComplex.orbit H hH).space ⟶ (FiniteGComplex.orbit K hK).space :=
    orbitHom hH (X := (FiniteGComplex.orbit K hK).space) (x := (g : G ⧸ K)) h1
  let τ : (FiniteGComplex.orbit K hK).space ⟶ (FiniteGComplex.orbit H hH).space :=
    orbitHom hK (X := (FiniteGComplex.orbit H hH).space) (x := ((g⁻¹ : G) : G ⧸ H)) h2
  have hσ : ∀ c : G, σ.toFun (c : G ⧸ H) = ((c * g : G) : G ⧸ K) := fun _ ↦ rfl
  have hτ : ∀ c : G, τ.toFun (c : G ⧸ K) = ((c * g⁻¹ : G) : G ⧸ H) := fun _ ↦ rfl
  let e : (FiniteGComplex.orbit H hH).space ≃ₜ (FiniteGComplex.orbit K hK).space :=
    ⟨⟨σ.toFun, τ.toFun, fun q ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
      exact (congrArg τ.toFun (hσ c)).trans ((hτ _).trans (by rw [mul_inv_cancel_right])),
      fun q ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
      exact (congrArg σ.toFun (hτ c)).trans ((hσ _).trans (by rw [inv_mul_cancel_right]))⟩,
      σ.toFun.continuous, τ.toFun.continuous⟩
  refine ⟨σ, (GSpaceCat.isGHomotopyEquiv_of_homeomorph σ e fun _ ↦ rfl), ?_⟩
  have h3 : σ ≫ orbitHom hK hy = orbitHom hH (x := g • y) (hj.target_mem) :=
    GSpaceCat.hom_ext_apply fun q ↦ by
      obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
      change (orbitHom hK hy).toFun (σ.toFun (c : G ⧸ H)) = c • g • y
      rw [hσ, smul_smul]
      rfl
  rw [h3]
  exact (gHomotopic_orbitHom hH hx hj.target_mem hj).symm

namespace FiniteAdditiveInvariantOver

variable [IsTopologicalGroup G] {X : GSpaceCat.{u} G} {M : Type v} [AddCommGroup M]
  (a : FiniteAdditiveInvariantOver X M)

/-- Isomorphic objects of `π₀(G, X)` have the same value. -/
theorem apply_orbitHom_eq {H K : Subgroup G} {hH : IsClosed (H : Set G)}
    {hK : IsClosed (K : Set G)} {x y : X} {hx : x ∈ fixedSet H X} {hy : y ∈ fixedSet K X}
    (h : ComponentClass.ofPoint H hH hx = ComponentClass.ofPoint K hK hy) :
    a (.orbit H hH) (orbitHom hH hx) = a (.orbit K hK) (orbitHom hK hy) := by
  obtain ⟨σ, hσ, h'⟩ := exists_orbit_equiv h
  exact a.congr' σ hσ h'

/-- The value `a[α]` on a class `α` of objects `G/H → X` of `π₀(G, X)`. -/
def orbitValue (c : ComponentClass G X) : M :=
  a (.orbit c.exists_eq_ofPoint.choose c.exists_eq_ofPoint.choose_spec.choose)
    (orbitHom _ c.exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose)

theorem orbitValue_ofPoint {H : Subgroup G} (hH : IsClosed (H : Set G)) {x : X}
    (hx : x ∈ fixedSet H X) :
    a.orbitValue (.ofPoint H hH hx) = a (.orbit H hH) (orbitHom hH hx) :=
  a.apply_orbitHom_eq
    (ComponentClass.ofPoint H hH
      hx).exists_eq_ofPoint.choose_spec.choose_spec.choose_spec.choose_spec.symm

variable [CompactSpace G]

/-- `a[Z × P → Z → X] = a[Z → X]` for a point `P`. -/
theorem alongProd_point {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    a.alongProd f (.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ) = a Z f := by
  let P := FiniteGComplex.orbit (⊤ : Subgroup PUnit.{u + 1}) isClosed_univ
  have hP : ∀ p : P.space, p = ((1 : PUnit.{u + 1}) : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit)) :=
    fun p ↦ (QuotientGroup.subsingleton_quotient_top (G := PUnit.{u + 1})).elim _ _
  let e : (Z.prodTrivial P).space ≃ₜ Z.space :=
    ⟨⟨(Z.prodTrivialFst P).toFun, fun z ↦ (Z.prodTrivialHomeomorph P).symm
        (z, ((1 : PUnit.{u + 1}) : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit))),
      fun y ↦ (Z.prodTrivialHomeomorph P).injective (Prod.ext rfl (hP _).symm), fun z ↦ rfl⟩,
      (Z.prodTrivialFst P).toFun.continuous, by fun_prop⟩
  exact a.congr' (Z.prodTrivialFst P)
    (GSpaceCat.isGHomotopyEquiv_of_homeomorph _ e fun _ ↦ rfl) (GSpaceCat.gHomotopic_refl _)

end FiniteAdditiveInvariantOver

/-! ### The type of a cell -/

namespace FiniteGComplex

variable [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

theorem isClosed_stabilizer (Z : FiniteGComplex G) (z : Z.space) :
    IsClosed (stabilizer G z : Set G) :=
  have := Z.t2Space
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

variable {Z : FiniteGComplex G} (f : Z.space ⟶ X)

omit [IsTopologicalGroup G] in
theorem map_mem_fixedSet {H : Subgroup G} {z : Z.space} (hz : ∀ h ∈ H, h • z = z) :
    f.toFun z ∈ fixedSet H X := fun h hh ↦ by rw [← f.map_smul, hz h hh]

/-- The class of the `G`-map `G z → X` in `π₀(G, X)`, for a point `z` of `Z`. -/
def pointClass (z : Z.space) : ComponentClass G X :=
  .ofPoint (stabilizer G z) (Z.isClosed_stabilizer z) (map_mem_fixedSet f fun _ h ↦ h)

/-- The **type of a cell** `G/K × Dⁿ` of `Z`: the class of the map `G/K → X` defined by the centre
of the cell (tom Dieck, p. 234). -/
def cellClass (p : Z.complex.Cells) : ComponentClass G X :=
  .ofPoint (Z.complex.isotropy p.1 p.2) ((Z.complex.cells p.1).isClosed_isotropy p.2)
    (map_mem_fixedSet f fun k hk ↦
      (Z.complex.cells p.1).smul_charMap p.2 k hk (CubeDisk.center p.1))

/-- All points of an open cell have the type of the cell. -/
theorem pointClass_eq_cellClass {p : Z.complex.Cells} {z : Z.space} (hz : z ∈ p.openCell) :
    pointClass f z = cellClass f p := by
  obtain ⟨n, j⟩ := p
  obtain ⟨g, x, hx, rfl⟩ := hz
  let c := Z.complex.cells n
  refine ComponentClass.ofPoint_eq_ofPoint_iff.2 ⟨g, fun h ↦ c.smul_eq_self_iff j hx, ?_⟩
  have h1 : PathConnectedSpace (CubeDisk n) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : Fin n → ℝ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨γ⟩ := h1.joined x (CubeDisk.center n)
  have h2 : JoinedIn (fixedSet (c.isotropy j) X) (f.toFun (c.charMap j x))
      (f.toFun (c.charMap j (CubeDisk.center n))) :=
    ⟨(γ.map (c.charMap j).continuous).map f.toFun.continuous, fun t k hk ↦ by
      change k • f.toFun (c.charMap j (γ t)) = f.toFun (c.charMap j (γ t))
      rw [← f.map_smul, c.smul_charMap j k hk]⟩
  change JoinedIn _ (f.toFun (g • c.charMap j x)) _
  rw [f.map_smul]
  exact h2.smul_fixedSet fun k hk ↦ (c.smul_eq_self_iff j hx).1 hk

/-- The sum `∑ (-1)ⁿ w(type)` over the cells of a finite `G`-complex over `X`. -/
def cellSumOver {M : Type*} [AddCommGroup M] (w : ComponentClass G X → M) : M :=
  ∑ᶠ p : Z.complex.Cells, (-1 : ℤ) ^ p.dim • w (cellClass f p)

omit [IsTopologicalGroup G] in
theorem cellSumOver_eq_sum [Fintype Z.complex.Cells] {M : Type*} [AddCommGroup M]
    (w : ComponentClass G X → M) : cellSumOver f w =
      ∑ p : Z.complex.Cells, (-1 : ℤ) ^ p.dim • w (cellClass f p) := by
  rw [cellSumOver, finsum_eq_sum_of_fintype]

omit [IsTopologicalGroup G] in
/-- Cell sums are natural in the coefficients. -/
theorem map_cellSumOver {M N : Type*} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N)
    (w : ComponentClass G X → M) : φ (cellSumOver f w) = cellSumOver f (φ ∘ w) := by
  classical
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  rw [cellSumOver_eq_sum, cellSumOver_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ map_zsmul φ _ _

/-- The inclusion of a subcomplex. -/
def incl {A : Set Z.space} (hA : Z.complex.IsSubcomplex A ∅) : (sub hA).space ⟶ Z.space :=
  GSpaceCat.subIncl hA.toSubMulAction

/-- The cell sum of a subcomplex which contains all cells but one. -/
theorem cellSumOver_eq_add {A : Set Z.space} (hA : Z.complex.IsSubcomplex A ∅)
    (p : Z.complex.Cells) (hp : ∀ q : Z.complex.Cells, q.openCell ⊆ A ↔ q ≠ p) {M : Type*}
    [AddCommGroup M] (w : ComponentClass G X → M) :
    cellSumOver f w = cellSumOver (incl hA ≫ f) w +
      (-1 : ℤ) ^ p.dim • w (cellClass f p) := by
  classical
  obtain ⟨e₁, he₁⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, he₂⟩ := hA.exists_cellsEquiv
  let e : (sub hA).complex.Cells ≃ {q : Z.complex.Cells // q ≠ p} :=
    (e₁.trans e₂).trans (Equiv.subtypeEquivRight hp)
  have he : ∀ q, (e q).1 = (e₂ (e₁ q)).1 := fun _ ↦ rfl
  have hdim : ∀ q, (e q).1.dim = q.dim := fun q ↦ (he₂ _).1.trans (he₁ q).1
  have hcell : ∀ q, Subtype.val '' q.openCell = (e q).1.openCell := fun q ↦
    ((he₁ q).2.2).trans (he₂ (e₁ q)).2.2
  have hclass : ∀ q, cellClass f (e q).1 =
      cellClass (incl hA ≫ f) q := by
    intro q
    obtain ⟨z, hz⟩ := q.openCell_nonempty
    rw [← pointClass_eq_cellClass f ((hcell q).subset ⟨z, hz, rfl⟩), ← pointClass_eq_cellClass _ hz]
    refine ComponentClass.ofPoint_eq_of_smul 1 (fun h ↦ ?_) (one_smul G _).symm
    rw [inv_one, one_mul, mul_one]
    exact ⟨fun h' ↦ Subtype.ext h', fun h' ↦ congrArg Subtype.val h'⟩
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  have : Fintype (sub hA).complex.Cells := Fintype.ofFinite _
  rw [cellSumOver_eq_sum, cellSumOver_eq_sum,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ p)]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase p) (p := fun q ↦ q ≠ p) (by simp)
    (fun q ↦ (-1 : ℤ) ^ q.dim • w (cellClass f q)), ← e.sum_comp]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hdim, hclass]

omit [IsTopologicalGroup G] in
/-- Removing a cell of maximal dimension: a finite `G`-complex with at least one cell has a
subcomplex which contains all cells but one. -/
theorem exists_removeCell (Z : FiniteGComplex G) [Nonempty Z.complex.Cells] :
    ∃ p : Z.complex.Cells, ∃ hA : Z.complex.IsSubcomplex (p.openCell)ᶜ ∅,
      (∀ q : Z.complex.Cells, q.openCell ⊆ (p.openCell)ᶜ ↔ q ≠ p) ∧
        Nat.card (sub hA).complex.Cells < Nat.card Z.complex.Cells := by
  obtain ⟨⟨n, j⟩, hp⟩ := Finite.exists_max (fun p : Z.complex.Cells ↦ p.dim)
  have htop : Z.complex.skeletonLT (n + 1) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨k, i, hi⟩ := (Z.complex.mem_iff.1 (mem_univ x)).resolve_left id
    exact (Z.complex.mem_skeletonLT_of_mem_openCell hi).2 (Nat.lt_succ_of_le (hp ⟨k, i⟩))
  have hclosed : IsClosed (Z.complex.openCell n j)ᶜ := by
    have h1 := (Z.complex.cells n).isClosed_diff_iUnion_openCell
      (Z.complex.isClosed_skeletonLT n) {j}
    rw [biUnion_singleton] at h1
    have h2 : (Z.complex.openCell n j)ᶜ =
        Z.complex.skeletonLT (n + 1) \ (Z.complex.cells n).openCell j := by
      ext x
      exact ⟨fun h ↦ ⟨htop.symm.subset (mem_univ x), h⟩, fun h ↦ h.2⟩
    rwa [h2]
  have hiff : ∀ q : Z.complex.Cells,
      q.openCell ⊆ (RelGCWComplex.Cells.openCell (⟨n, j⟩ : Z.complex.Cells))ᶜ ↔ q ≠ ⟨n, j⟩ := by
    intro q
    refine ⟨?_, fun h ↦ (RelGCWComplex.Cells.disjoint_openCell h).subset_compl_right⟩
    intro h h'
    rw [h'] at h
    obtain ⟨x, hx⟩ := RelGCWComplex.Cells.openCell_nonempty (⟨n, j⟩ : Z.complex.Cells)
    exact h hx hx
  have hA : Z.complex.IsSubcomplex
      (RelGCWComplex.Cells.openCell (⟨n, j⟩ : Z.complex.Cells))ᶜ ∅ := by
    refine .of_openCell (subset_univ _) hclosed (inter_empty _) (fun g x hx h ↦ ?_) ?_
    · exact hx ((Z.complex.cells n).smul_mem_openCell_iff.1 h)
    · rintro q ⟨x, hx, hxp⟩
      exact (hiff q).2 fun h ↦ hxp (by rwa [h] at hx)
  refine ⟨⟨n, j⟩, hA, hiff, ?_⟩
  obtain ⟨e₁, -⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, -⟩ := hA.exists_cellsEquiv
  rw [show Nat.card (sub hA).complex.Cells = _ from Nat.card_congr (e₁.trans e₂)]
  exact Finite.card_subtype_lt (x := ⟨n, j⟩) fun h ↦ (hiff _).1 h rfl

end FiniteGComplex

/-! ### Attaching a cell -/

/-- The ball in Euclidean space is homeomorphic to the cube, with corresponding boundaries. -/
theorem exists_homeomorph_ball_cubeDisk (n : ℕ) :
    ∃ θ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ CubeDisk n,
      ∀ v, ‖(θ v : Fin n → ℝ)‖ = 1 ↔ ‖(v : EuclideanSpace ℝ (Fin n))‖ = 1 := by
  let L := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let B := closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
  have hB : interior B = ball 0 1 := interior_closedBall _ one_ne_zero
  obtain ⟨h, hh⟩ := exists_homeomorph_closedBall_of_convex (P := L '' B)
    ((convex_closedBall _ _).is_linear_image (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap.isLinear)
    ((isCompact_closedBall _ _).image L.continuous) (by
      rw [← L.image_interior, hB]
      exact ⟨L 0, 0, mem_ball_self one_pos, rfl⟩)
  refine ⟨(L.image B).trans h, fun v ↦ ?_⟩
  have h1 := hh (L.image B v)
  rw [← L.image_frontier, frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at h1
  refine h1.symm.trans ⟨?_, fun hv ↦ ⟨v.1, mem_sphere_zero_iff_norm.2 hv, rfl⟩⟩
  rintro ⟨v', hv', h2⟩
  rw [← L.injective h2]
  exact mem_sphere_zero_iff_norm.1 hv'

/-- The contraction of the cube onto its centre. -/
def cubeContract (n : ℕ) : C(I × CubeDisk n, CubeDisk n) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2 : Fin n → ℝ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2])]
    nlinarith [p.1.2.1, p.1.2.2, p.2.norm_le_one, norm_nonneg (p.2 : Fin n → ℝ)])⟩
  continuous_toFun := by fun_prop

theorem cubeContract_zero {n : ℕ} (x : CubeDisk n) : cubeContract n (0, x) = x :=
  Subtype.ext (by simp [cubeContract])

theorem cubeContract_one {n : ℕ} (x : CubeDisk n) : cubeContract n (1, x) = CubeDisk.center n :=
  Subtype.ext (by simp [cubeContract, CubeDisk.center])

namespace FiniteAdditiveInvariantOver

variable [IsTopologicalGroup G] [CompactSpace G] {X : GSpaceCat.{u} G} {M : Type v}
  [AddCommGroup M] (a : FiniteAdditiveInvariantOver X M)

/-- The value on `G/K × V → X`, `(g K, v) ↦ g φ(κ v)`, for maps `κ : V → Dⁿ` and `φ : Dⁿ → X^K`: it
agrees with the value on `G/K × V → G/K → X`. -/
theorem apply_orbit_prodTrivial {K : Subgroup G} (hK : IsClosed (K : Set G)) {n : ℕ}
    (φ : C(CubeDisk n, X)) (hφ : ∀ x, φ x ∈ fixedSet K X) {V : FiniteGComplex PUnit.{u + 1}}
    (κ : C(V.space, CubeDisk n)) (f : ((FiniteGComplex.orbit K hK).prodTrivial V).space ⟶ X)
    (hf : ∀ (g : G) v, f.toFun (((FiniteGComplex.orbit K hK).prodTrivialHomeomorph V).symm
      ((g : G ⧸ K), v)) = g • φ (κ v)) :
    a _ f = a.alongProd (orbitHom hK (hφ (CubeDisk.center n))) V := by
  refine a.congr' (𝟙 _) (GSpaceCat.isGHomotopyEquiv_id _) (GSpaceCat.GHomotopic.symm ?_)
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_orbitProd_hom (K := K) (W := I × V.space)
    (φ.comp ((cubeContract n).comp ⟨fun p ↦ (p.1, κ p.2), by fun_prop⟩)) fun k hk w ↦ hφ _ k hk
  let e := (FiniteGComplex.orbit K hK).prodTrivialHomeomorph V
  have key : ∀ y, ∃ (g : G) (v : V.space), y = e.symm ((g : G ⧸ K), v) := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (e y).1
    exact ⟨g, (e y).2, e.eq_symm_apply.2 (Prod.ext hg.symm rfl)⟩
  refine ⟨⟨⟨fun p ↦ Φ ((e p.2).1, (p.1, (e p.2).2)), ?_⟩, fun y ↦ ?_, fun y ↦ ?_⟩, fun t g y ↦ ?_⟩
  · exact Φ.continuous.comp ((e.continuous.comp continuous_snd).fst.prodMk
      (continuous_fst.prodMk (e.continuous.comp continuous_snd).snd))
  · obtain ⟨g, v, rfl⟩ := key y
    refine (hΦ g (0, v)).trans (Eq.trans ?_ (hf g v).symm)
    exact congrArg (fun x ↦ g • φ x) (cubeContract_zero (κ v))
  · obtain ⟨g, v, rfl⟩ := key y
    refine (hΦ g (1, v)).trans ?_
    exact congrArg (fun x ↦ g • φ x) (cubeContract_one (κ v))
  · change Φ ((e (g • y)).1, (t, (e (g • y)).2)) = g • Φ ((e y).1, (t, (e y).2))
    rw [FiniteGComplex.prodTrivialHomeomorph_smul]
    exact hΦG g _ _

/-- **Attaching a cell**: if the subcomplex `A` contains all cells of `Z` except the `n`-cell `p`,
then `a[f] = a[f | A] + (-1)ⁿ a[type of p]`. -/
theorem apply_attach {Z : FiniteGComplex G} (f : Z.space ⟶ X) (p : Z.complex.Cells)
    (hA : Z.complex.IsSubcomplex (p.openCell)ᶜ ∅) : a Z f =
      a (.sub hA) (FiniteGComplex.incl hA ≫ f) +
        (-1 : ℤ) ^ p.dim • a.orbitValue (FiniteGComplex.cellClass f p) := by
  have := Z.t2Space
  obtain ⟨n, j⟩ := p
  let c := Z.complex.cells n
  let K := c.isotropy j
  have hK : IsClosed (K : Set G) := c.isClosed_isotropy j
  let φ : C(CubeDisk n, Z.space) := c.charMap j
  have hφ : ∀ k ∈ K, ∀ x, k • φ x = φ x := c.smul_charMap j
  have hmem : ∀ (g : G) (x : CubeDisk n), g • φ x ∈ c.openCell j ↔ ‖(x : Fin n → ℝ)‖ < 1 := by
    refine fun g x ↦ ⟨fun h ↦ ?_, fun h ↦ c.smul_charMap_mem_openCell j g h⟩
    refine (CubeDisk.norm_lt_one_or_eq_one x).resolve_right fun hx ↦ ?_
    exact disjoint_left.1 (c.openCell_disjoint_base j) h ((c.smul_charMap_mem_base_iff j g x).2 hx)
  -- the disk and the sphere
  obtain ⟨θ, hθ⟩ := exists_homeomorph_ball_cubeDisk n
  have htop : IsClosed ((⊤ : Subgroup PUnit.{u + 1}) : Set PUnit.{u + 1}) := isClosed_univ
  obtain ⟨D, d, hd⟩ := exists_orbitProd_disk.{u} (G := PUnit.{u + 1}) htop n
  obtain ⟨S, s, hs⟩ := exists_orbitProd_sphere.{u} (G := PUnit.{u + 1}) htop n
  let o : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit.{u + 1}) := ((1 : PUnit.{u + 1}) : _ ⧸ _)
  have ho : ∀ q : PUnit.{u + 1} ⧸ (⊤ : Subgroup PUnit.{u + 1}), q = o := fun q ↦
    (QuotientGroup.subsingleton_quotient_top (G := PUnit.{u + 1})).elim _ _
  let κ : C(D.space, CubeDisk n) := ⟨fun v ↦ θ (d v).2, by fun_prop⟩
  let i : C(S.space, D.space) :=
    ⟨fun v ↦ d.symm (o, ⟨(s v).2.1, sphere_subset_closedBall (s v).2.2⟩), by fun_prop⟩
  have hdi : ∀ v, (d (i v)).2.1 = (s v).2.1 := fun v ↦ by
    change (d (d.symm _)).2.1 = _
    rw [d.apply_symm_apply]
  have hκi : ∀ v, ‖(κ (i v) : Fin n → ℝ)‖ = 1 := fun v ↦ (hθ _).2 (by
    rw [hdi]
    exact mem_sphere_zero_iff_norm.1 (s v).2.2)
  have hκ : ∀ v, ‖(κ v : Fin n → ℝ)‖ = 1 → ∃ w, i w = v := fun v hv ↦ by
    refine ⟨s.symm (o, ⟨(d v).2.1, mem_sphere_zero_iff_norm.2 ((hθ _).1 hv)⟩), ?_⟩
    refine d.injective (Prod.ext ((ho _).trans (ho _).symm) (Subtype.ext ?_))
    rw [hdi, s.apply_symm_apply]
  have hκinj : Function.Injective κ := fun v w h ↦
    d.injective (Prod.ext ((ho _).trans (ho _).symm) (θ.injective h))
  let O := FiniteGComplex.orbit K hK
  let eD := O.prodTrivialHomeomorph D
  have key : ∀ y, ∃ (g : G) (v : D.space), y = eD.symm ((g : G ⧸ K), v) := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eD y).1
    exact ⟨g, (eD y).2, eD.eq_symm_apply.2 (Prod.ext hg.symm rfl)⟩
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_orbitProd_hom (φ.comp κ) fun k hk v ↦ hφ k hk _
  let j₁ : (O.prodTrivial D).space ⟶ Z.space := ⟨Φ.comp ⟨eD, eD.continuous⟩, fun g y ↦ by
    change Φ (eD (g • y)) = g • Φ (eD y)
    rw [FiniteGComplex.prodTrivialHomeomorph_smul]
    exact hΦG g _ _⟩
  have hj₁ : ∀ (g : G) v, j₁.toFun (eD.symm ((g : G ⧸ K), v)) = g • φ (κ v) := fun g v ↦ hΦ g v
  let k : (O.prodTrivial S).space ⟶ (O.prodTrivial D).space := O.prodTrivialMap i
  let eS := O.prodTrivialHomeomorph S
  have keyS : ∀ y, ∃ (g : G) (v : S.space), y = eS.symm ((g : G ⧸ K), v) := fun y ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (eS y).1
    exact ⟨g, (eS y).2, eS.eq_symm_apply.2 (Prod.ext hg.symm rfl)⟩
  have hk : ∀ (g : G) v, k.toFun (eS.symm ((g : G ⧸ K), v)) = eD.symm ((g : G ⧸ K), i v) :=
    fun g v ↦ rfl
  have hkA : ∀ y, (k ≫ j₁).toFun y ∈ hA.toSubMulAction := fun y ↦ by
    obtain ⟨g, v, rfl⟩ := keyS y
    change j₁.toFun (k.toFun _) ∉ c.openCell j
    rw [hk, hj₁, hmem]
    exact (hκi v).not_lt
  let l : (O.prodTrivial S).space ⟶ (FiniteGComplex.sub hA).space :=
    GSpaceCat.codRestrict (k ≫ j₁) hA.toSubMulAction hkA
  have hcof : GSpaceCat.IsGCofibration k := by
    have := O.compactSpace
    have := O.t2Space
    refine GSpaceCat.isGCofibration_prod (Z := O.space) (i := i) (fun Y _ F h h0 ↦ ?_) eS
      (O.prodTrivialHomeomorph_symm_smul S) eD (O.prodTrivialHomeomorph_smul D) k fun y ↦ rfl
    have h1 := TauCeti.hasHomotopyExtensionProperty_sphere_closedBall
      (E := EuclideanSpace ℝ (Fin n))
    obtain ⟨H, hH0, hH⟩ := h1.exists_extension_of_isClosed
      (isClosed_sphere.preimage continuous_subtype_val)
      (F.comp ⟨fun x ↦ d.symm (o, x), by fun_prop⟩)
      (h.comp ⟨fun q ↦ (q.1, s.symm (o, ⟨q.2.1.1, q.2.2⟩)), by fun_prop⟩) fun x ↦ by
        refine (h0 _).trans (congrArg F (congrArg d.symm (Prod.ext rfl (Subtype.ext ?_))))
        change (s (s.symm _)).2.1 = _
        rw [s.apply_symm_apply]
    refine ⟨H.comp ⟨fun q ↦ (q.1, (d q.2).2), by fun_prop⟩, fun x ↦ ?_, fun t v ↦ ?_⟩
    · refine (hH0 _).trans (congrArg F (d.injective ?_))
      exact (d.apply_symm_apply _).trans (Prod.ext (ho _).symm rfl)
    · have h2 := hH t ⟨(d (i v)).2, by
        change (d (i v)).2.1 ∈ sphere _ _
        rw [hdi]
        exact (s v).2.2⟩
      refine h2.trans (congrArg (fun w ↦ h (t, w)) (s.injective ?_))
      exact (s.apply_symm_apply _).trans (Prod.ext (ho _).symm (Subtype.ext (hdi v)))
  have hP : IsPushout k l j₁ (FiniteGComplex.incl hA) := by
    have := (O.prodTrivial D).compactSpace
    refine GSpaceCat.isPushout_of_isClosedMap rfl j₁.toFun.continuous.isClosedMap
      hA.isClosed.isClosedMap_subtype_val (fun z ↦ ?_) Subtype.val_injective (fun x y h ↦ ?_)
      fun x y h ↦ ?_
    · by_cases hz : z ∈ c.openCell j
      · obtain ⟨g, x, hx, rfl⟩ := hz
        refine .inl ⟨eD.symm ((g : G ⧸ K), d.symm (o, θ.symm x)), ?_⟩
        rw [hj₁]
        change g • φ (θ (d (d.symm (o, θ.symm x))).2) = _
        rw [d.apply_symm_apply, θ.apply_symm_apply]
      · exact .inr ⟨⟨z, hz⟩, rfl⟩
    · obtain ⟨g, v, rfl⟩ := key x
      have h1 : g • φ (κ v) ∉ c.openCell j := by
        rw [← hj₁, h]
        exact y.2
      rw [hmem] at h1
      obtain ⟨w, rfl⟩ := hκ v ((CubeDisk.norm_lt_one_or_eq_one _).resolve_left h1)
      exact ⟨eS.symm ((g : G ⧸ K), w), hk g w, Subtype.ext h⟩
    · obtain ⟨g, v, rfl⟩ := key x
      obtain ⟨g', v', rfl⟩ := key y
      rw [hj₁, hj₁] at h
      rcases CubeDisk.norm_lt_one_or_eq_one (κ v) with hv | hv
      · have hv' : ‖(κ v' : Fin n → ℝ)‖ < 1 := by
          rw [← hmem g', ← h, hmem]
          exact hv
        obtain ⟨-, h1, h2⟩ := c.injective hv hv' h
        rw [hκinj h1, QuotientGroup.eq.2 h2]
        exact .inl rfl
      · have hv' : ‖(κ v' : Fin n → ℝ)‖ = 1 := by
          refine (CubeDisk.norm_lt_one_or_eq_one _).resolve_left fun h' ↦ ?_
          rw [← hmem g', ← h, hmem] at h'
          exact h'.ne hv
        obtain ⟨w, rfl⟩ := hκ v hv
        obtain ⟨w', rfl⟩ := hκ v' hv'
        exact .inr ⟨_, _, hk g w, hk g' w'⟩
  -- the values
  have h1 := a.pushout' (Z₀ := O.prodTrivial S) (Z₁ := O.prodTrivial D) (Z₂ := .sub hA) hcof hP f
  have hfφ : ∀ x, (f.toFun.comp φ) x ∈ fixedSet K X := fun x ↦
    FiniteGComplex.map_mem_fixedSet f fun k hk ↦ hφ k hk x
  have hD := a.apply_orbit_prodTrivial hK (f.toFun.comp φ) hfφ κ (j₁ ≫ f) fun g v ↦ by
    change f.toFun (j₁.toFun _) = g • f.toFun (φ (κ v))
    rw [hj₁, f.map_smul]
  have hS := a.apply_orbit_prodTrivial hK (f.toFun.comp φ) hfφ (κ.comp i) (k ≫ j₁ ≫ f) fun g v ↦ by
    change f.toFun (j₁.toFun (k.toFun _)) = g • f.toFun (φ (κ (i v)))
    rw [hk, hj₁, f.map_smul]
  have hv : a.orbitValue (FiniteGComplex.cellClass f ⟨n, j⟩) =
      a O (orbitHom hK (hfφ (CubeDisk.center n))) := a.orbitValue_ofPoint hK _
  rw [hD, hS, (a.alongProd _).apply_orbitProd_disk htop d hd,
    (a.alongProd _).apply_orbitProd_sphere htop s hs, a.alongProd_point, ← hv] at h1
  rw [← add_left_inj, h1, sub_smul, one_smul]
  abel

/-- **Additive invariants over `X` count cells by their type**: `a[f] = ∑ (-1)ⁿ a[type]`, the sum
over the cells `G/K × Dⁿ` of `Z` (tom Dieck IV(1.18) and p. 234). -/
theorem eq_cellSumOver {Z : FiniteGComplex G} (f : Z.space ⟶ X) :
    a Z f = FiniteGComplex.cellSumOver f a.orbitValue := by
  induction hn : Nat.card Z.complex.Cells using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    rcases isEmpty_or_nonempty Z.complex.Cells with hZ | hZ
    · rw [FiniteGComplex.cellSumOver, finsum_of_isEmpty]
      refine a.empty' Z f ⟨fun z ↦ ?_⟩
      obtain ⟨n, j, -⟩ := (Z.complex.mem_iff.1 (mem_univ z)).resolve_left id
      exact hZ.false ⟨n, j⟩
    · obtain ⟨p, hA, hp, hlt⟩ := Z.exists_removeCell
      rw [a.apply_attach f p hA, FiniteGComplex.cellSumOver_eq_add f hA p hp,
        ih _ (hn ▸ hlt) (FiniteGComplex.incl hA ≫ f) rfl]

end FiniteAdditiveInvariantOver

end TopComb
