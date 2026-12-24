module

public import TopComb.AdditiveInvariant.GComplex.Cells
public import TopComb.AdditiveInvariant.GSpaces

/-!
# Finite `G`-complexes and pointed finite `G`-complexes

The objects of T. tom Dieck, *Transformation Groups*, Section IV.1. Let `G` be a topological group.

* `TopComb.FiniteGComplex G`: a `G`-space with the structure of a `G`-CW complex with finitely many
  cells. `X.sub hE` is a subcomplex `E` of `X` as an object.
* `TopComb.PointedFiniteGComplex G`: a pointed finite `G`-complex, given as a `G`-space `X` with the
  structure of a relative `G`-complex `(X, pt)` with finitely many cells. The base point is then a
  fixed point, and taking it as a `0`-cell of type `G/G` turns `X` into a `G`-complex
  (`PointedFiniteGComplex.forget`); conversely, a `G`-complex with a `0`-cell `pt` of type `G/G` is
  a relative `G`-complex over `pt` (`RelGCWComplex.IsSubcomplex.rel`). In this form the quotient
  `X/A` by a pointed subcomplex `A` is again such an object (`X.quot hA`), for a locally compact
  group `G`.
* `FiniteGComplex.collapse hE = X/E` for a subcomplex `E` of a finite `G`-complex `X`, pointed by
  `E/E`; for `E = ∅` this is `X⁺ = X.plus`, the complex with a separate base point.
* `cellSum` for these objects, and its behaviour under `sub`, `quot`, `collapse` and `forget`.

All complexes live in the universe of `G`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace TopComb

universe u v w

/-! ### Complexes in invariant subspaces -/

section Subtype

variable {G : Type v} {X : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] (S : SubMulAction G X)

/-- A cell attachment in a closed invariant subset `S` of `X` is a cell attachment in the
`G`-space `S`. -/
def GCellAttachment.toSubtype {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, v, w} G A B n)
    (hB : B ⊆ S) (hS : IsClosed (S : Set X)) :
    GCellAttachment.{u, v, w} G ((↑) ⁻¹' A : Set S) ((↑) ⁻¹' B) n where
  ι := c.ι
  isotropy := c.isotropy
  isClosed_isotropy := c.isClosed_isotropy
  charMap j := ⟨fun x ↦ ⟨c.charMap j x, hB (c.charMap_mem j x)⟩, by fun_prop⟩
  smul_charMap j h hh x := Subtype.ext (c.smul_charMap j h hh x)
  subset := preimage_mono c.subset
  smul_mem_base g a ha := c.smul_mem_base g a ha
  smul_charMap_mem j g x := c.smul_charMap_mem j g x
  charMap_mem_base j x hx := c.charMap_mem_base j x hx
  charMap_notMem_base j x hx := c.charMap_notMem_base j x hx
  injective hx hx' h := c.injective hx hx' (congrArg Subtype.val h)
  exists_eq y hy hyA := by
    obtain ⟨j, g, x, hx, h⟩ := c.exists_eq (y : X) hy hyA
    exact ⟨j, g, x, hx, Subtype.ext h⟩
  isClosed_of T hT hTA hT' := by
    have hT1 : IsClosed ((↑) '' T : Set X) := by
      refine c.isClosed_of _ (by rintro _ ⟨y, hy, rfl⟩; exact hT hy) ?_ fun j ↦ ?_
      · have : ((↑) '' T : Set X) ∩ A = (↑) '' (T ∩ (↑) ⁻¹' A) := by
          rw [image_inter_preimage]
        rw [this]
        exact hS.isClosedMap_subtype_val _ hTA
      · convert hT' j using 1
        ext ⟨g, x⟩
        simp only [mem_ofPred_eq, mem_image]
        constructor
        · rintro ⟨y, hy, hyx⟩
          convert hy
          exact Subtype.ext hyx.symm
        · exact fun h ↦ ⟨_, h, rfl⟩
    have : T = (↑) ⁻¹' ((↑) '' T : Set X) := (Subtype.val_injective.preimage_image T).symm
    rw [this]
    exact hT1.preimage continuous_subtype_val

namespace RelGCWComplex

variable {S} {D : Set X} (K : RelGCWComplex G (S : Set X) D)

/-- A relative `G`-complex `(S, D)` in the ambient space `X` as a relative `G`-complex in the
`G`-space `S`. -/
@[simps]
def toSubtype : RelGCWComplex G (univ : Set S) ((↑) ⁻¹' D) where
  skeletonLT n := (↑) ⁻¹' K.skeletonLT n
  skeletonLT_zero := by rw [K.skeletonLT_zero]
  isGCellAttachment n :=
    ((K.cells n).toSubtype S (K.skeletonLT_subset (n + 1)) K.isClosed).isGCellAttachment
  isClosed_base := K.isClosed_base.preimage continuous_subtype_val
  iUnion_skeletonLT := by
    rw [← preimage_iUnion, K.iUnion_skeletonLT]
    exact eq_univ_of_forall fun x ↦ x.2
  isClosed_of_inter T _ h := by
    have hT : IsClosed ((↑) '' T : Set X) := by
      refine K.isClosed_of_inter _ (by rintro _ ⟨y, -, rfl⟩; exact y.2) fun m ↦ ?_
      have : ((↑) '' T : Set X) ∩ K.skeletonLT m = (↑) '' (T ∩ (↑) ⁻¹' K.skeletonLT m) := by
        rw [image_inter_preimage]
      rw [this]
      exact K.isClosed.isClosedMap_subtype_val _ (h m)
    have : T = (↑) ⁻¹' ((↑) '' T : Set X) := (Subtype.val_injective.preimage_image T).symm
    rw [this]
    exact hT.preimage continuous_subtype_val

/-- `(S, D)` has the same cells in `X` and in `S`. -/
theorem exists_cellsEquiv_toSubtype :
    ∃ e : K.toSubtype.Cells ≃ K.Cells, ∀ p, (e p).dim = p.dim ∧ (e p).type = p.type ∧
      (↑) '' p.openCell = (e p).openCell := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have h1 : ∀ p : K.Cells, False := fun p ↦ by
      obtain ⟨x, hx⟩ := p.openCell_nonempty
      exact hS.false ⟨x, K.openCell_subset _ _ hx⟩
    have h2 : ∀ p : K.toSubtype.Cells, False := fun p ↦ by
      obtain ⟨x, -⟩ := p.openCell_nonempty
      exact hS.false x
    exact ⟨⟨fun p ↦ (h2 p).elim, fun p ↦ (h1 p).elim, fun p ↦ (h2 p).elim,
      fun p ↦ (h1 p).elim⟩, fun p ↦ (h2 p).elim⟩
  let r : X → S := fun x ↦ if h : x ∈ S then ⟨x, h⟩ else x₀
  have hr : ContinuousOn r S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (S : Set X).domRestrict r = id := by
      funext x
      exact dite_eq_left x.2
    rw [this]
    exact continuous_id
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv (K := K) K.toSubtype (↑) r univ
    (fun _ ↦ continuous_subtype_val.continuousOn)
    (fun n ↦ hr.mono fun x hx ↦ K.skeletonLT_subset _ hx.1.1) (fun _ _ _ ↦ rfl)
    (fun n ↦ by
      rw [inter_univ]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · exact fun hx ↦ ⟨⟨x, K.skeletonLT_subset _ hx.1⟩, hx, rfl⟩)
    (fun x _ ↦ by simp [r]) (fun _ _ ↦ subset_univ _)
  refine ⟨e.trans (Equiv.subtypeUnivEquiv fun _ ↦ subset_univ _), fun p ↦ ?_⟩
  exact he p

/-- A relative complex over a fixed point `x₀` has, as a complex, the additional cell `x₀` of
dimension `0` and type `G/G`. -/
theorem exists_cellsEquiv_ofPoint {C : Set X} {x₀ : X} (K : RelGCWComplex G C {x₀})
    (hfix : ∀ g : G, g • x₀ = x₀) :
    ∃ p₀ : (K.ofPoint hfix).Cells, p₀.openCell = {x₀} ∧ p₀.dim = 0 ∧ p₀.type = OrbitType.mk ⊤ ∧
      ∃ e : K.Cells ≃ {p : (K.ofPoint hfix).Cells // p ≠ p₀}, ∀ q, (e q).1.dim = q.dim ∧
        (e q).1.type = q.type ∧ q.openCell = (e q).1.openCell := by
  set K' := K.ofPoint hfix
  have hsk : ∀ n, K'.skeletonLT (n + 1) = K.skeletonLT (n + 1) := fun n ↦ by simp [K']
  have hx₀ : ∀ n, x₀ ∈ K.skeletonLT n := fun n ↦ K.base_subset_skeletonLT n rfl
  have hdiff : ∀ n, K.skeletonLT (n + 1) \ K.skeletonLT n =
      (K'.skeletonLT (n + 1) \ K'.skeletonLT n) ∩ {x₀}ᶜ := by
    intro n
    rw [hsk]
    cases n with
    | zero =>
      rw [K'.skeletonLT_zero, sdiff_empty, K.skeletonLT_zero]
      rfl
    | succ n =>
      rw [hsk, inter_eq_left.2]
      rintro x hx rfl
      exact hx.2 (hx₀ _)
  -- the cell of the base point
  obtain ⟨n₀, j₀, hj₀⟩ : ∃ n, ∃ j : K'.cell n, x₀ ∈ K'.openCell n j :=
    (K'.mem_iff.1 (K.base_subset rfl)).resolve_left (notMem_empty _)
  obtain rfl : n₀ = 0 := by
    have h1 : x₀ ∈ K'.skeletonLT (0 + 1) := by
      rw [hsk]
      exact hx₀ _
    exact Nat.lt_one_iff.1 ((K'.mem_skeletonLT_of_mem_openCell hj₀).1 h1)
  let p₀ : K'.Cells := ⟨0, j₀⟩
  have hp₀ : x₀ ∈ p₀.openCell := hj₀
  obtain ⟨g₀, y₀, hy₀, hgy⟩ := hj₀
  have htype : p₀.type = OrbitType.mk ⊤ := by
    refine congrArg _ ((Subgroup.eq_top_iff' _).2 fun a ↦ ?_)
    have := ((K'.cells 0).smul_eq_self_iff j₀ (g := g₀) (a := g₀ * a * g₀⁻¹) hy₀).1
      (by rw [hgy, hfix])
    simpa [mul_assoc] using this
  have hcell : p₀.openCell ⊆ {x₀} := by
    rintro _ ⟨g, y, -, rfl⟩
    rw [Subsingleton.elim y y₀, mem_singleton_iff, ← hfix (g * g₀⁻¹), mul_smul, ← hgy,
      inv_smul_smul]
  have hP : ∀ p : K'.Cells, p.openCell ⊆ {x₀}ᶜ ↔ p ≠ p₀ := by
    intro p
    refine ⟨?_, fun hp x hx hxx ↦ hp (Cells.eq_of_mem hx (mem_singleton_iff.1 hxx ▸ hp₀))⟩
    rintro h rfl
    exact h hp₀ rfl
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv (K := K') K id id {x₀}ᶜ
    (fun _ ↦ continuousOn_id) (fun _ ↦ continuousOn_id) (fun _ _ _ ↦ rfl)
    (fun n ↦ by rw [image_id, hdiff]) (fun _ _ ↦ rfl)
    (fun p ⟨x, hx, hxx⟩ ↦ (hP p).2 fun h ↦ hxx (hcell (h ▸ hx)))
  refine ⟨p₀, Subset.antisymm hcell (singleton_subset_iff.2 hp₀), rfl, htype,
    e.trans (Equiv.subtypeEquivRight hP), fun q ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := he q
  exact ⟨h1, h2, by simpa using h3⟩

theorem cellSum_ofPoint {C : Set X} {x₀ : X} (K : RelGCWComplex G C {x₀}) [Finite K.Cells]
    (hfix : ∀ g : G, g • x₀ = x₀) :
    Finite (K.ofPoint hfix).Cells ∧ ∀ {M : Type w} [AddCommGroup M] (w : OrbitType G → M),
      (K.ofPoint hfix).cellSum w = w (OrbitType.mk ⊤) + K.cellSum w := by
  let K' := K.ofPoint hfix
  change Finite K'.Cells ∧ ∀ {M : Type w} [AddCommGroup M] (w : OrbitType G → M),
    K'.cellSum w = w (OrbitType.mk ⊤) + K.cellSum w
  obtain ⟨p₀, -, h0, htype, e, he⟩ :
      ∃ p₀ : K'.Cells, p₀.openCell = {x₀} ∧ p₀.dim = 0 ∧ p₀.type = OrbitType.mk ⊤ ∧
        ∃ e : K.Cells ≃ {p : K'.Cells // p ≠ p₀}, ∀ q, (e q).1.dim = q.dim ∧
          (e q).1.type = q.type ∧ q.openCell = (e q).1.openCell := K.exists_cellsEquiv_ofPoint hfix
  have h2 : (univ : Set K'.Cells) = {p₀} ∪ {p | p ≠ p₀} := by
    ext p
    simp [em]
  have hfin : Finite K'.Cells := by
    have h1 : {p : K'.Cells | p ≠ p₀}.Finite := Finite.of_equiv _ e
    exact Set.finite_univ_iff.1 (h2 ▸ (finite_singleton p₀).union h1)
  refine ⟨hfin, fun {M} _ w ↦ ?_⟩
  have h1 : K.cellSum w = ∑ᶠ p : {p : K'.Cells // p ≠ p₀}, (-1 : ℤ) ^ p.1.dim • w p.1.type :=
    finsum_eq_of_bijective e e.bijective fun p ↦ by rw [(he p).1, (he p).2.1]
  have h3 : Disjoint {p₀} {p : K'.Cells | p ≠ p₀} := disjoint_singleton_left.2 fun h ↦ h rfl
  rw [h1, cellSum, ← finsum_mem_univ, h2, finsum_mem_union h3 (toFinite _) (toFinite _),
    finsum_mem_singleton, htype, h0, pow_zero, one_smul]
  exact congrArg _ (finsum_subtype_eq_finsum_cond (fun p : K'.Cells ↦ p ≠ p₀)
    (f := fun p ↦ (-1 : ℤ) ^ p.dim • w p.type)).symm

/-- The open cells of the complex in which the base point is a `0`-cell. -/
theorem openCell_ofPoint {C : Set X} {x₀ : X} (K : RelGCWComplex G C {x₀})
    (hfix : ∀ g : G, g • x₀ = x₀) (p : (K.ofPoint hfix).Cells) :
    p.openCell = {x₀} ∨ ∃ q : K.Cells, q.openCell = p.openCell ∧ q.dim = p.dim := by
  obtain ⟨p₀, h, -, -, e, he⟩ := K.exists_cellsEquiv_ofPoint hfix
  by_cases hp : p = p₀
  · exact .inl (hp ▸ h)
  · refine .inr ⟨e.symm ⟨p, hp⟩, ?_, ?_⟩
    · rw [(he _).2.2, e.apply_symm_apply]
    · rw [← (he _).1, e.apply_symm_apply]

end RelGCWComplex

end Subtype

/-! ### Finite `G`-complexes -/

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- A **finite `G`-complex** (tom Dieck, p. 227): a `G`-space with the structure of a `G`-CW complex
with finitely many cells. -/
structure FiniteGComplex where
  /-- The underlying `G`-space. -/
  space : GSpaceCat G
  /-- The filtration by skeleta. -/
  complex : GCWComplex G (univ : Set space)
  finite : Finite complex.Cells

/-- A **pointed finite `G`-complex** (tom Dieck, p. 228): a `G`-space `X` with a point `pt` and the
structure of a relative `G`-complex `(X, pt)` with finitely many cells. The base point is fixed by
`G` (`PointedFiniteGComplex.smul_pt`); see `PointedFiniteGComplex.forget` for the absolute
`G`-complex in which `pt` is a `0`-cell. -/
structure PointedFiniteGComplex where
  /-- The underlying `G`-space. -/
  space : GSpaceCat G
  /-- The base point. -/
  pt : space
  /-- The filtration by skeleta. -/
  complex : RelGCWComplex G (univ : Set space) {pt}
  finite : Finite complex.Cells

attribute [instance] FiniteGComplex.finite PointedFiniteGComplex.finite

variable {G}

/-- An invariant subset of a `G`-space as a `G`-space. -/
abbrev GSpaceCat.ofSub {X : GSpaceCat G} (S : SubMulAction G X) : GSpaceCat G where
  carrier := S

namespace FiniteGComplex

variable (X : FiniteGComplex G)

/-- The sum `∑ (-1)ⁿ w(H)` over the cells `G/H × Dⁿ` of `X`. -/
def cellSum {M : Type*} [AddCommGroup M] (w : OrbitType G → M) : M := X.complex.cellSum w

variable {X} {E : Set X.space}

/-- The subcomplex `E` of `X`, as a finite `G`-complex. -/
def sub (hE : X.complex.IsSubcomplex E ∅) : FiniteGComplex G where
  space := .ofSub hE.toSubMulAction
  complex := (RelGCWComplex.toSubtype (S := hE.toSubMulAction) hE.toRelGCWComplex).copy rfl
    preimage_empty.symm
  finite := by
    obtain ⟨e, -⟩ := (RelGCWComplex.exists_cellsEquiv_toSubtype (S := hE.toSubMulAction)
      hE.toRelGCWComplex)
    obtain ⟨e', -⟩ := hE.exists_cellsEquiv
    exact Finite.of_equiv _ (e.trans e').symm

theorem cellSum_sub (hE : X.complex.IsSubcomplex E ∅) {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) : (sub hE).cellSum w = hE.toRelGCWComplex.cellSum w := by
  obtain ⟨e, he⟩ := (RelGCWComplex.exists_cellsEquiv_toSubtype (S := hE.toSubMulAction)
    hE.toRelGCWComplex)
  exact RelGCWComplex.cellSum_congr (K := (sub hE).complex) e (fun p ↦ (he p).1)
    (fun p ↦ (he p).2.1) w

variable [LocallyCompactSpace G]

/-- The quotient `X/E` of a finite `G`-complex by a subcomplex, pointed by `E/E`. -/
def collapse (hE : X.complex.IsSubcomplex E ∅) : PointedFiniteGComplex G where
  space := ⟨Collapse hE.toSubMulAction⟩
  pt := Collapse.pt _
  complex := RelGCWComplex.quotient hE
  finite := by
    obtain ⟨e, -⟩ := RelGCWComplex.exists_cellsEquiv_quotient hE
    exact Finite.of_equiv _ e.symm

theorem cellSum_eq_add_collapse (hE : X.complex.IsSubcomplex E ∅) {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) :
    X.cellSum w = (sub hE).cellSum w + (collapse hE).complex.cellSum w := by
  rw [cellSum_sub]
  exact RelGCWComplex.cellSum_eq_add_quotient hE w

variable (X)

/-- `X⁺`, the complex `X` with a separate base point added (tom Dieck, p. 229). -/
def plus : PointedFiniteGComplex G := collapse X.complex.isSubcomplex_base

end FiniteGComplex

namespace PointedFiniteGComplex

variable (X : PointedFiniteGComplex G)

theorem smul_pt (g : G) : g • X.pt = X.pt := X.complex.smul_mem_base g rfl

/-- The sum `∑ (-1)ⁿ w(H)` over the cells `G/H × Dⁿ` of `X` outside the base point. -/
def cellSum {M : Type*} [AddCommGroup M] (w : OrbitType G → M) : M := X.complex.cellSum w

/-- The `G`-complex `X`, with the base point as a `0`-cell of type `G/G`. -/
def forget : FiniteGComplex G where
  space := X.space
  complex := X.complex.ofPoint X.smul_pt
  finite := (RelGCWComplex.cellSum_ofPoint.{u, u, 0} X.complex X.smul_pt).1

theorem cellSum_forget {M : Type*} [AddCommGroup M] (w : OrbitType G → M) :
    X.forget.cellSum w = w (OrbitType.mk ⊤) + X.cellSum w :=
  (X.complex.cellSum_ofPoint X.smul_pt).2 w

variable {X} {A : Set X.space}

/-- The pointed subcomplex `A` of `X`, as a pointed finite `G`-complex. -/
def sub (hA : X.complex.IsSubcomplex A {X.pt}) : PointedFiniteGComplex G where
  space := .ofSub hA.toSubMulAction
  pt := ⟨X.pt, hA.base_subset rfl⟩
  complex := (RelGCWComplex.toSubtype (S := hA.toSubMulAction) hA.toRelGCWComplex).copy rfl (by
    ext x
    exact Subtype.ext_iff)
  finite := by
    obtain ⟨e, -⟩ := (RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
      hA.toRelGCWComplex)
    obtain ⟨e', -⟩ := hA.exists_cellsEquiv
    exact Finite.of_equiv _ (e.trans e').symm

theorem cellSum_sub (hA : X.complex.IsSubcomplex A {X.pt}) {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) : (sub hA).cellSum w = hA.toRelGCWComplex.cellSum w := by
  obtain ⟨e, he⟩ := (RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex)
  exact RelGCWComplex.cellSum_congr (K := (sub hA).complex) e (fun p ↦ (he p).1)
    (fun p ↦ (he p).2.1) w

variable [LocallyCompactSpace G]

/-- The quotient `X/A` of a pointed finite `G`-complex by a pointed subcomplex. -/
def quot (hA : X.complex.IsSubcomplex A {X.pt}) : PointedFiniteGComplex G where
  space := ⟨Collapse hA.toSubMulAction⟩
  pt := Collapse.pt _
  complex := RelGCWComplex.quotient hA
  finite := by
    obtain ⟨e, -⟩ := RelGCWComplex.exists_cellsEquiv_quotient hA
    exact Finite.of_equiv _ e.symm

/-- Cell sums are additive for `A → X → X/A`. -/
theorem cellSum_eq_sub_add_quot (hA : X.complex.IsSubcomplex A {X.pt}) {M : Type*}
    [AddCommGroup M] (w : OrbitType G → M) :
    X.cellSum w = (sub hA).cellSum w + (quot hA).cellSum w := by
  rw [cellSum_sub]
  exact RelGCWComplex.cellSum_eq_add_quotient hA w

end PointedFiniteGComplex

end TopComb
