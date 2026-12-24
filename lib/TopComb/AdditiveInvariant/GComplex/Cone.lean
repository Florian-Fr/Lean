module

public import TopComb.AdditiveInvariant.GComplex.OneCell
public import TopComb.AdditiveInvariant.GComplex.Cylinder

/-!
# Cylinders, reduced cones and the removal of a cell

* `TopComb.FiniteGComplex.cyl X`: the cylinder `I × X` of a finite `G`-complex.
* `TopComb.PointedFiniteGComplex.cone X`: the reduced cone `(I × X) / ({1} × X ∪ I × {pt})` of a
  pointed finite `G`-complex; it is pointed `G`-contractible (`cone_homotopyEquivalent_point`).
* `TopComb.PointedFiniteGComplex.HasSingleCell.exists_cone`: if `X` has one cell, of dimension `n`
  and type `o`, then the cone of `X` has a pointed subcomplex with one cell of dimension `n` and
  type `o` (a copy of `X`), and the quotient by it has one cell, of dimension `n + 1` and type `o`.
* `TopComb.PointedFiniteGComplex.exists_removeCell`: a complex with at least one cell has a pointed
  subcomplex containing all cells but one of maximal dimension.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped unitInterval

namespace TopComb

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

omit [TopologicalSpace G] in
/-- A homotopy on `X` which is constant with value `z₀` on `E` descends to `X/E`. -/
theorem Collapse.exists_descend {X Z : Type*} [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace Z] {E : SubMulAction G X} (h : C(I × X, Z)) (z₀ : Z)
    (hE : ∀ t, ∀ x ∈ E, h (t, x) = z₀) :
    ∃ H : C(I × Collapse E, Z), (∀ t x, H (t, mk E x) = h (t, x)) ∧ ∀ t, H (t, pt E) = z₀ :=
  ⟨⟨fun p ↦ AdjunctionSpace.desc (h.curry p.1) (ContinuousMap.const _ z₀)
      (fun a ↦ hE p.1 a a.2) p.2,
    AdjunctionSpace.continuous_prod_iff.2 ⟨h.continuous, continuous_const⟩⟩,
    fun _ _ ↦ rfl, fun _ ↦ rfl⟩

/-- The cylinder `I × X` of a finite `G`-complex, with the cells `{0} × e`, `{1} × e` and
`(0, 1) × e`. -/
def FiniteGComplex.cyl (X : FiniteGComplex G) : FiniteGComplex G where
  space := ⟨GCyl X.space⟩
  complex := X.complex.absCylinder.copy rfl rfl
  finite := inferInstanceAs (Finite X.complex.absCylinder.Cells)

namespace PointedFiniteGComplex

/-! ### One-cell subcomplexes and quotients -/

/-- A subcomplex containing exactly one cell. -/
theorem hasSingleCell_sub {X : PointedFiniteGComplex G} {A : Set X.space}
    (hA : X.complex.IsSubcomplex A {X.pt}) (p : X.complex.Cells)
    (hp : ∀ q : X.complex.Cells, q.openCell ⊆ A ↔ q = p) :
    (sub hA).HasSingleCell p.dim p.type := by
  obtain ⟨e₁, he₁⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, he₂⟩ := hA.exists_cellsEquiv
  let e := e₁.trans e₂
  let p' := e.symm ⟨p, (hp p).2 rfl⟩
  have h : ∀ q, (e q).1 = p := fun q ↦ (hp _).1 (e q).2
  refine ⟨p', fun q ↦ e.injective (Subtype.ext ((h q).trans (h p').symm)), ?_, ?_⟩
  · rw [← h p']
    exact (he₁ p').1.symm.trans (he₂ _).1.symm
  · rw [← h p']
    exact (he₁ p').2.1.symm.trans (he₂ _).2.1.symm

/-- A quotient by a subcomplex containing all cells but one. -/
theorem hasSingleCell_quot [LocallyCompactSpace G] {X : PointedFiniteGComplex G} {A : Set X.space}
    (hA : X.complex.IsSubcomplex A {X.pt}) (p : X.complex.Cells)
    (hp : ∀ q : X.complex.Cells, q.openCell ⊆ Aᶜ ↔ q = p) :
    (quot hA).HasSingleCell p.dim p.type := by
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient hA
  let p' := e.symm ⟨p, (hp p).2 rfl⟩
  have h : ∀ q, (e q).1 = p := fun q ↦ (hp _).1 (e q).2
  refine ⟨p', fun q ↦ e.injective (Subtype.ext ((h q).trans (h p').symm)), ?_, ?_⟩
  · rw [← h p']
    exact (he p').1.symm
  · rw [← h p']
    exact (he p').2.1.symm

/-- The complement of a cell of maximal dimension is a pointed subcomplex. -/
theorem isSubcomplex_compl_openCell {X : PointedFiniteGComplex G} (p : X.complex.Cells)
    (hp : ∀ q : X.complex.Cells, q.dim ≤ p.dim) :
    X.complex.IsSubcomplex (p.openCell)ᶜ {X.pt} := by
  obtain ⟨n, j⟩ := p
  have htop : X.complex.skeletonLT (n + 1) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases X.complex.mem_iff.1 (mem_univ x) with hx | ⟨k, i, hi⟩
    · exact X.complex.base_subset_skeletonLT _ hx
    · exact (X.complex.mem_skeletonLT_of_mem_openCell hi).2 (Nat.lt_succ_of_le (hp ⟨k, i⟩))
  have hclosed : IsClosed (X.complex.openCell n j)ᶜ := by
    have h1 := (X.complex.cells n).isClosed_diff_iUnion_openCell
      (X.complex.isClosed_skeletonLT n) {j}
    rw [biUnion_singleton] at h1
    have h2 : (X.complex.openCell n j)ᶜ =
        X.complex.skeletonLT (n + 1) \ (X.complex.cells n).openCell j := by
      ext x
      exact ⟨fun h ↦ ⟨htop.symm.subset (mem_univ x), h⟩, fun h ↦ h.2⟩
    rwa [h2]
  have hpt : X.pt ∉ X.complex.openCell n j := fun h ↦
    disjoint_left.1 (X.complex.disjoint_openCell_base n j) h rfl
  refine .of_openCell (subset_univ _) hclosed ?_ (fun g x hx h ↦ ?_) ?_
  · exact inter_eq_right.2 (singleton_subset_iff.2 hpt)
  · exact hx ((X.complex.cells n).smul_mem_openCell_iff.1 h)
  · rintro q ⟨x, hx, hxp⟩
    exact (RelGCWComplex.Cells.disjoint_openCell (q := ⟨n, j⟩)
      fun h ↦ hxp (by rwa [h] at hx)).subset_compl_right

theorem openCell_subset_compl_iff {X : PointedFiniteGComplex G} {p q : X.complex.Cells} :
    q.openCell ⊆ (p.openCell)ᶜ ↔ q ≠ p := by
  refine ⟨?_, fun h ↦ (RelGCWComplex.Cells.disjoint_openCell h).subset_compl_right⟩
  rintro h rfl
  obtain ⟨x, hx⟩ := q.openCell_nonempty
  exact h hx hx

theorem openCell_subset_compl_compl_iff {X : PointedFiniteGComplex G} {p q : X.complex.Cells} :
    q.openCell ⊆ (p.openCell)ᶜᶜ ↔ q = p := by
  rw [compl_compl]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Subset.rfl⟩
  obtain ⟨x, hx⟩ := q.openCell_nonempty
  exact RelGCWComplex.Cells.eq_of_mem hx (h hx)

/-- Removing a cell of maximal dimension: a pointed complex with at least one cell has a pointed
subcomplex which contains all cells but one. -/
theorem exists_removeCell (X : PointedFiniteGComplex G) [Nonempty X.complex.Cells] :
    ∃ (A : Set X.space) (hA : X.complex.IsSubcomplex A {X.pt}) (p : X.complex.Cells),
      (∀ q : X.complex.Cells, q.openCell ⊆ Aᶜ ↔ q = p) ∧
        Nat.card (sub hA).complex.Cells < Nat.card X.complex.Cells := by
  obtain ⟨p, hp⟩ := Finite.exists_max (fun p : X.complex.Cells ↦ p.dim)
  have hA := isSubcomplex_compl_openCell p hp
  refine ⟨_, hA, p, fun q ↦ openCell_subset_compl_compl_iff, ?_⟩
  obtain ⟨e₁, -⟩ := RelGCWComplex.exists_cellsEquiv_toSubtype (S := hA.toSubMulAction)
    hA.toRelGCWComplex
  obtain ⟨e₂, -⟩ := hA.exists_cellsEquiv
  rw [show Nat.card (sub hA).complex.Cells = _ from Nat.card_congr (e₁.trans e₂)]
  exact Finite.card_subtype_lt (x := p) fun h ↦ openCell_subset_compl_iff.1 h rfl

/-! ### The reduced cone -/

/-- The subset `{1} × X ∪ I × {pt}` of the cylinder. -/
def coneBase (X : PointedFiniteGComplex G) : Set X.forget.cyl.space :=
  {z : GCyl X.space | z.1 = 1 ∨ z.2 = X.pt}

theorem isSubcomplex_coneBase (X : PointedFiniteGComplex G) :
    X.forget.cyl.complex.IsSubcomplex X.coneBase ∅ := by
  refine .of_openCell (subset_univ _) ?_ (inter_empty _) ?_ fun p ⟨z, hz, hzF⟩ ↦ ?_
  · exact (isClosed_singleton.preimage (continuous_fst (X := I) (Y := X.space))).union
      (X.complex.isClosed_base.preimage (continuous_snd (X := I) (Y := X.space)))
  · rintro g ⟨t, x⟩ (h | h)
    · exact .inl h
    · refine .inr ?_
      change g • x = X.pt
      exact (congrArg (g • ·) (show x = X.pt from h)).trans (X.smul_pt g)
  · obtain ⟨q, h⟩ := X.forget.complex.absCylinder_openCell p
    have key : z.2 ∈ q.openCell → z.2 = X.pt → q.openCell ⊆ {X.pt} := by
      intro h1 h2
      rcases X.complex.openCell_ofPoint X.smul_pt q with h' | ⟨q', h', -⟩
      · exact h'.subset
      · refine absurd h2 ?_
        exact disjoint_left.1 (X.complex.disjoint_openCell_base _ _) (h'.symm.subset h1)
    rcases h with ⟨ε, -, -, h⟩ | ⟨-, h⟩
    · have hz' : z ∈ {z : GCyl X.space | z.1 = ε ∧ z.2 ∈ q.openCell} := h.subset hz
      refine h.subset.trans fun w hw ↦ ?_
      rcases hzF with h1 | h1
      · exact .inl (hw.1.trans (hz'.1.symm.trans h1))
      · exact .inr (key hz'.2 h1 hw.2)
    · have hz' : z ∈ {z : GCyl X.space | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell} := h.subset hz
      refine h.subset.trans fun w hw ↦ ?_
      exact .inr (key hz'.2.2 (hzF.resolve_left hz'.2.1) hw.2.2)

variable [LocallyCompactSpace G]

/-- The reduced cone `(I × X) / ({1} × X ∪ I × {pt})`. -/
def cone (X : PointedFiniteGComplex G) : PointedFiniteGComplex G :=
  FiniteGComplex.collapse X.isSubcomplex_coneBase

/-- The reduced cone is pointed `G`-contractible. -/
theorem cone_homotopyEquivalent_point (X : PointedFiniteGComplex G) {P : PointedFiniteGComplex G}
    (hP : ∀ z : P.space, z = P.pt) : HomotopyEquivalent X.cone P := by
  let S : SubMulAction G (GCyl X.space) := X.isSubcomplex_coneBase.toSubMulAction
  -- the homotopy `(s, (t, x)) ↦ (max s t, x)`
  let h : C(I × GCyl X.space, Collapse S) :=
    ⟨fun p ↦ Collapse.mk S (((max p.1 p.2.1, p.2.2) : I × X.space) : GCyl X.space),
      Collapse.continuous_mk.comp ((continuous_fst.max (continuous_snd.fst)).prodMk
        (continuous_snd.snd) : Continuous fun p : I × I × X.space ↦ (max p.1 p.2.1, p.2.2))⟩
  have hmem : ∀ s t x, ((t, x) : GCyl X.space) ∈ S → ((max s t, x) : GCyl X.space) ∈ S := by
    rintro s t x (h | h)
    · refine .inl ?_
      change max s t = 1
      rw [show t = 1 from h]
      exact max_eq_right s.2.2
    · exact .inr h
  obtain ⟨H, hH, hH'⟩ := Collapse.exists_descend h (Collapse.pt S) fun s z hz ↦
    Collapse.mk_of_mem (hmem s z.1 z.2 hz)
  refine .of_contraction (X := X.cone) hP H (fun z ↦ ?_) (fun z ↦ ?_) (fun s g z ↦ ?_) hH'
  · rcases Collapse.mk_or_pt z with ⟨⟨t, x⟩, rfl⟩ | rfl
    · refine (hH _ _).trans (congrArg (Collapse.mk S) (Prod.ext ?_ rfl))
      exact max_eq_right t.2.1
    · exact hH' _
  · rcases Collapse.mk_or_pt z with ⟨⟨t, x⟩, rfl⟩ | rfl
    · refine (hH _ _).trans (Collapse.mk_of_mem (.inl ?_))
      exact max_eq_left t.2.2
    · exact hH' _
  · rcases Collapse.mk_or_pt z with ⟨z, rfl⟩ | rfl
    · refine (hH s (g • z)).trans ?_
      exact (congrArg (g • ·) (hH s z)).symm
    · refine (hH' s).trans ?_
      exact (congrArg (g • ·) (hH' s)).symm

/-- If `X` has one cell, of dimension `n` and type `o`, then its cone has two: a cell of dimension
`n` which with the base point is a subcomplex (a copy of `X`), and a cell of dimension `n + 1`, both
of type `o`. -/
theorem HasSingleCell.exists_cone {X : PointedFiniteGComplex G} {n : ℕ} {o : OrbitType G}
    (hX : X.HasSingleCell n o) :
    ∃ (A : Set X.cone.space) (hA : X.cone.complex.IsSubcomplex A {X.cone.pt}),
      (sub hA).HasSingleCell n o ∧ (quot hA).HasSingleCell (n + 1) o := by
  obtain ⟨p, hp, rfl, rfl⟩ := hX
  let S : SubMulAction G (GCyl X.space) := X.isSubcomplex_coneBase.toSubMulAction
  obtain ⟨p₀, -, -, -, e, he⟩ := X.complex.exists_cellsEquiv_ofPoint X.smul_pt
  set K := X.complex.ofPoint X.smul_pt
  let q : K.Cells := (e p).1
  obtain ⟨hq1, hq2, hq3⟩ := he p
  have hcell : ∀ x : X.space, x ≠ X.pt → x ∈ p.openCell := by
    intro x hx
    obtain ⟨k, i, hi⟩ := (X.complex.mem_iff.1 (mem_univ x)).resolve_left hx
    rwa [← hp ⟨k, i⟩]
  have hpt : X.pt ∉ p.openCell := fun h ↦
    disjoint_left.1 (X.complex.disjoint_openCell_base _ _) h rfl
  -- the two cells of the cylinder outside `{1} × X ∪ I × {pt}`
  obtain ⟨c₀, h0, h0'⟩ := K.exists_absCylinder_level q (.inl rfl : (0 : I) = 0 ∨ (0 : I) = 1)
  obtain ⟨c₁, h1, h1'⟩ := K.exists_absCylinder_prod q
  have hmem₀ : ∀ z : GCyl X.space, z ∈ c₀.openCell ↔ z.1 = 0 ∧ z.2 ≠ X.pt := fun z ↦ by
    rw [h0', mem_ofPred_eq, ← hq3]
    exact and_congr_right fun _ ↦
      ⟨fun h h' ↦ hpt (by rwa [h'] at h), hcell _⟩
  have hmem₁ : ∀ z : GCyl X.space, z ∈ c₁.openCell ↔ z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ≠ X.pt := fun z ↦ by
    rw [h1', mem_ofPred_eq, ← hq3]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun h h' ↦ hpt (by rwa [h'] at h), hcell _⟩
  have htype : ∀ c : K.absCylinder.Cells, (∃ z ∈ c.openCell, z.2 ≠ X.pt) → c.type = p.type := by
    rintro c ⟨z, hz, hz'⟩
    rw [RelGCWComplex.Cells.type_eq_of_mem hz, GCyl.stabilizer_eq,
      RelGCWComplex.Cells.type_eq_of_mem (hcell _ hz')]
    rfl
  obtain ⟨e', he'⟩ := RelGCWComplex.exists_cellsEquiv_quotient X.isSubcomplex_coneBase
  have hF₀ : c₀.openCell ⊆ X.coneBaseᶜ := fun z hz hz' ↦ by
    obtain ⟨h, h'⟩ := (hmem₀ z).1 hz
    exact hz'.elim (fun h'' ↦ zero_ne_one (h.symm.trans h'')) h'
  have hF₁ : c₁.openCell ⊆ X.coneBaseᶜ := fun z hz hz' ↦ by
    obtain ⟨-, h, h'⟩ := (hmem₁ z).1 hz
    exact hz'.elim h h'
  let d₀ : X.cone.complex.Cells := e'.symm ⟨c₀, hF₀⟩
  let d₁ : X.cone.complex.Cells := e'.symm ⟨c₁, hF₁⟩
  have hd₀ : (e' d₀).1 = c₀ := congrArg Subtype.val (e'.apply_symm_apply _)
  have hd₁ : (e' d₁).1 = c₁ := congrArg Subtype.val (e'.apply_symm_apply _)
  have hne : c₀ ≠ c₁ := by
    intro h
    obtain ⟨z, hz⟩ := c₀.openCell_nonempty
    exact ((hmem₁ z).1 (h ▸ hz)).1 ((hmem₀ z).1 hz).1
  have hall : ∀ d : X.cone.complex.Cells, d = d₀ ∨ d = d₁ := by
    intro d
    obtain ⟨z, hz⟩ := (e' d).1.openCell_nonempty
    have hzF := not_or.1 ((e' d).2 hz)
    by_cases hz0 : z.1 = 0
    · refine .inl (e'.injective (Subtype.ext (Eq.trans ?_ hd₀.symm)))
      exact RelGCWComplex.Cells.eq_of_mem hz ((hmem₀ z).2 ⟨hz0, hzF.2⟩)
    · refine .inr (e'.injective (Subtype.ext (Eq.trans ?_ hd₁.symm)))
      exact RelGCWComplex.Cells.eq_of_mem hz ((hmem₁ z).2 ⟨hz0, hzF.1, hzF.2⟩)
  have hdim₀ : d₀.dim = p.dim := (he' d₀).1.symm.trans ((congrArg _ hd₀).trans (h0.trans hq1))
  have hdim₁ : d₁.dim = p.dim + 1 :=
    (he' d₁).1.symm.trans ((congrArg _ hd₁).trans (h1.trans (congrArg (· + 1) hq1)))
  have htype₀ : d₀.type = p.type := by
    refine (he' d₀).2.1.symm.trans ((congrArg _ hd₀).trans (htype _ ?_))
    obtain ⟨z, hz⟩ := c₀.openCell_nonempty
    exact ⟨z, hz, ((hmem₀ z).1 hz).2⟩
  have htype₁ : d₁.type = p.type := by
    refine (he' d₁).2.1.symm.trans ((congrArg _ hd₁).trans (htype _ ?_))
    obtain ⟨z, hz⟩ := c₁.openCell_nonempty
    exact ⟨z, hz, ((hmem₁ z).1 hz).2.2⟩
  have hd : d₀ ≠ d₁ := fun h ↦ hne (hd₀.symm.trans ((congrArg (fun d ↦ (e' d).1) h).trans hd₁))
  have hA := isSubcomplex_compl_openCell d₁ fun d ↦ by
    rcases hall d with rfl | rfl
    · rw [hdim₀, hdim₁]
      exact Nat.le_succ _
    · exact le_rfl
  refine ⟨_, hA, ?_, ?_⟩
  · have := hasSingleCell_sub hA d₀ fun d ↦ openCell_subset_compl_iff.trans
      ⟨fun h ↦ (hall d).resolve_right h, fun h ↦ h ▸ hd⟩
    rwa [hdim₀, htype₀] at this
  · have := hasSingleCell_quot hA d₁ fun d ↦ openCell_subset_compl_compl_iff
    rwa [hdim₁, htype₁] at this

end PointedFiniteGComplex

end TopComb
