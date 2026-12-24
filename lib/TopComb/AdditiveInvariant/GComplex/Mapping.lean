module

public import TopComb.AdditiveInvariant.GComplex.Invariant
public import TopComb.AdditiveInvariant.GSpaces
public import TopComb.GCW.BorelCofibration
public import TopComb.GCW.RelSubcomplex

/-!
# Additive invariants of finite `G`-complexes

Let `G` be a locally compact topological group.

* `TopComb.FiniteAdditiveInvariant G M`: an additive invariant of finite `G`-complexes with values
  in an abelian group `M` (T. tom Dieck, *Transformation Groups*, IV(1.1)): `b(X) = b(Y)` for
  `G`-homotopy equivalent complexes, `b(X) + b(Y) = b(X ∩ Y) + b(X ∪ Y)` for subcomplexes `X`, `Y`
  of a complex `Z`, and `b(∅) = 0`.
* `TopComb.FiniteAdditiveInvariant.apply_collapse`: `b(X/A) = b(X) - b(A) + b(P)` for a subcomplex
  `A` of `X` and a point `P`. The proof replaces `X/A` by the union `X ∪ CA` of `X` and the cone
  on `A`, a subcomplex of the cone `CX`, with the homotopy extension property of `(X, A)`.
* `TopComb.FiniteAdditiveInvariant.pointed`: for an additive invariant `b` of finite `G`-complexes,
  `X ↦ b(X) - b(P)` is an additive invariant of pointed finite `G`-complexes.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped unitInterval

namespace TopComb

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]

variable (G) in
/-- An **additive invariant** of finite `G`-complexes with values in the abelian group `M` (tom
Dieck IV(1.1)). -/
structure FiniteAdditiveInvariant (M : Type v) [AddCommGroup M] where
  /-- The value on a complex. -/
  toFun : FiniteGComplex G → M
  /-- (i) `G`-homotopy equivalent complexes have the same value. -/
  congr' : ∀ {X Y : FiniteGComplex G} (f : X.space ⟶ Y.space), GSpaceCat.IsGHomotopyEquiv f →
    toFun X = toFun Y
  /-- (ii) `b(X) + b(Y) = b(X ∩ Y) + b(X ∪ Y)` for subcomplexes `X`, `Y` of `Z`. -/
  union' : ∀ {Z : FiniteGComplex G} {X Y : Set Z.space} (hX : Z.complex.IsSubcomplex X ∅)
    (hY : Z.complex.IsSubcomplex Y ∅), toFun (.sub hX) + toFun (.sub hY) =
      toFun (.sub (hX.inter hY)) + toFun (.sub (hX.union hY))
  /-- (iii) `b(∅) = 0`. -/
  empty' : ∀ X : FiniteGComplex G, IsEmpty X.space → toFun X = 0

/-! ### Constructing `G`-homotopy equivalences -/

/-- An equivariant homeomorphism is a `G`-homotopy equivalence. -/
theorem GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph {X Y : GSpaceCat G} (e : X ≃ₜ Y)
    (he : ∀ (g : G) x, e (g • x) = g • e x) : ∃ f : X ⟶ Y, GSpaceCat.IsGHomotopyEquiv f := by
  let f : X ⟶ Y := ⟨⟨e, e.continuous⟩, he⟩
  let k : Y ⟶ X := ⟨⟨e.symm, e.symm.continuous⟩, fun g y ↦ by
    change e.symm (g • y) = g • e.symm y
    rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply]⟩
  have h₁ : f ≫ k = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun x ↦ e.symm_apply_apply x)
  have h₂ : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun x ↦ e.apply_symm_apply x)
  exact ⟨f, k, by rw [h₁]; exact GSpaceCat.gHomotopic_refl _,
    by rw [h₂]; exact GSpaceCat.gHomotopic_refl _⟩

/-- Maps on two closed pieces which agree on the intersection define a continuous map. -/
theorem exists_glue {P Q W Z : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace W] [TopologicalSpace Z] {a : P → W} {c : Q → W} (ha : IsClosedEmbedding a)
    (hc : IsClosedEmbedding c) (hac : ∀ w, w ∈ range a ∨ w ∈ range c) (g₁ : C(P, Z)) (g₂ : C(Q, Z))
    (h : ∀ p q, a p = c q → g₁ p = g₂ q) :
    ∃ g : C(W, Z), (∀ p, g (a p) = g₁ p) ∧ ∀ q, g (c q) = g₂ q := by
  let π : C(P ⊕ Q, W) := ⟨Sum.elim a c, ha.continuous.sumElim hc.continuous⟩
  have hsurj : Function.Surjective π := fun w ↦
    (hac w).elim (fun ⟨p, hp⟩ ↦ ⟨.inl p, hp⟩) fun ⟨q, hq⟩ ↦ ⟨.inr q, hq⟩
  have hπ : IsQuotientMap π :=
    (ha.isClosedMap.sumElim hc.isClosedMap).isQuotientMap (ha.continuous.sumElim hc.continuous)
      hsurj
  let g₀ : C(P ⊕ Q, Z) := ⟨Sum.elim g₁ g₂, g₁.continuous.sumElim g₂.continuous⟩
  have hf : ∀ x y, π x = π y → g₀ x = g₀ y := by
    rintro (p | q) (p' | q') hxy
    · exact congrArg g₁ (ha.injective hxy)
    · exact h _ _ hxy
    · exact (h _ _ hxy.symm).symm
    · exact congrArg g₂ (hc.injective hxy)
  refine ⟨hπ.lift g₀ (fun x y ↦ hf x y), fun p ↦ ?_, fun q ↦ ?_⟩
  · exact DFunLike.congr_fun (hπ.lift_comp g₀ fun x y ↦ hf x y) (.inl p)
  · exact DFunLike.congr_fun (hπ.lift_comp g₀ fun x y ↦ hf x y) (.inr q)

/-! ### Subcomplexes of the cylinder and of a quotient -/

namespace FiniteGComplex

variable {X : FiniteGComplex G}

/-- `{0} × A` and `{1} × A` are subcomplexes of the cylinder. -/
theorem isSubcomplex_level {ε : I} (hε : ε = 0 ∨ ε = 1) {A : Set X.space}
    (hA : X.complex.IsSubcomplex A ∅) :
    X.cyl.complex.IsSubcomplex {z : GCyl X.space | z.1 = ε ∧ z.2 ∈ A} ∅ := by
  refine .of_openCell (subset_univ _) ?_ (inter_empty _) (fun g z hz ↦ ⟨hz.1, hA.smul_mem g _ hz.2⟩)
    fun p ⟨z, hz, hzA⟩ ↦ ?_
  · exact (isClosed_singleton.preimage (continuous_fst (X := I) (Y := X.space))).inter
      (hA.isClosed.preimage (continuous_snd (X := I) (Y := X.space)))
  · obtain ⟨q, ⟨δ, -, -, h⟩ | ⟨-, h⟩⟩ := X.complex.absCylinder_openCell p
    · have hz' : z ∈ {z : GCyl X.space | z.1 = δ ∧ z.2 ∈ q.openCell} := h.subset hz
      refine h.subset.trans fun w hw ↦ ⟨hw.1.trans (hz'.1.symm.trans hzA.1), ?_⟩
      exact hA.openCell_subset ⟨_, hz'.2, hzA.2⟩ hw.2
    · have hz' : z ∈ {z : GCyl X.space | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell} := h.subset hz
      rcases hε with rfl | rfl
      exacts [absurd hzA.1 hz'.1, absurd hzA.1 hz'.2.1]

/-- `I × A` is a subcomplex of the cylinder. -/
theorem isSubcomplex_prod {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅) :
    X.cyl.complex.IsSubcomplex {z : GCyl X.space | z.2 ∈ A} ∅ := by
  refine .of_openCell (subset_univ _) ?_ (inter_empty _) (fun g z hz ↦ hA.smul_mem g _ hz)
    fun p ⟨z, hz, hzA⟩ ↦ ?_
  · exact hA.isClosed.preimage (continuous_snd (X := I) (Y := X.space))
  · obtain ⟨q, ⟨δ, -, -, h⟩ | ⟨-, h⟩⟩ := X.complex.absCylinder_openCell p
    · have hz' : z ∈ {z : GCyl X.space | z.1 = δ ∧ z.2 ∈ q.openCell} := h.subset hz
      exact h.subset.trans fun w hw ↦ hA.openCell_subset ⟨_, hz'.2, hzA⟩ hw.2
    · have hz' : z ∈ {z : GCyl X.space | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ∈ q.openCell} := h.subset hz
      exact h.subset.trans fun w hw ↦ hA.openCell_subset ⟨_, hz'.2.2, hzA⟩ hw.2.2

/-- The whole complex is a subcomplex. -/
theorem isSubcomplex_univ (X : FiniteGComplex G) : X.complex.IsSubcomplex univ ∅ :=
  ⟨Subset.rfl, inter_empty _, isClosed_empty, fun _ _ _ ↦ trivial, fun _ _ _ ↦ subset_univ _⟩

variable [LocallyCompactSpace G]

/-- A set in the quotient `X/F` whose preimage is a subcomplex of `X` is a subcomplex of `X/F`, with
the base point as a cell. -/
theorem isSubcomplex_forget_collapse {F : Set X.space} (hF : X.complex.IsSubcomplex F ∅)
    {U : Set (Collapse hF.toSubMulAction)}
    (hU : X.complex.IsSubcomplex (Collapse.mk _ ⁻¹' U) ∅) :
    (collapse hF).forget.complex.IsSubcomplex U ∅ := by
  refine .of_openCell (subset_univ _) (Collapse.isClosed_iff.2 hU.isClosed) (inter_empty _)
    (fun g z hz ↦ ?_) fun p ⟨z, hz, hzU⟩ ↦ ?_
  · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · exact hU.smul_mem g x hz
    · exact hz
  · rcases (collapse hF).complex.openCell_ofPoint (collapse hF).smul_pt p with h | ⟨q, h, -⟩
    · have h1 : z = (collapse hF).pt := h.subset hz
      exact h.subset.trans (singleton_subset_iff.2 (h1 ▸ hzU))
    · obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient hF
      have h2 : Collapse.mk _ '' (e q).1.openCell = p.openCell := (he q).2.2.trans h
      obtain ⟨x, hx, hxz⟩ := h2.symm.subset hz
      refine h2.symm.subset.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hU.openCell_subset ⟨x, hx, by rw [mem_preimage, hxz]; exact hzU⟩ hy

/-! ### The cone -/

omit [LocallyCompactSpace G] in
/-- The set `{1} × X` is a subcomplex of the cylinder. -/
theorem isSubcomplex_top (X : FiniteGComplex G) :
    X.cyl.complex.IsSubcomplex {z : GCyl X.space | z.1 = 1 ∧ z.2 ∈ (univ : Set X.space)} ∅ :=
  isSubcomplex_level (.inr rfl) X.isSubcomplex_univ

/-- The cone `CX = (I × X)/({1} × X)`, pointed by the vertex. -/
def cone (X : FiniteGComplex G) : PointedFiniteGComplex G := collapse X.isSubcomplex_top

/-- The projection `I × X → CX`. -/
def coneMk (X : FiniteGComplex G) (t : I) (x : X.space) : X.cone.space :=
  Collapse.mk (X := GCyl X.space) X.isSubcomplex_top.toSubMulAction (t, x)

theorem continuous_coneMk (X : FiniteGComplex G) :
    Continuous fun p : I × X.space ↦ X.coneMk p.1 p.2 :=
  Collapse.continuous_mk (X := GCyl X.space) (E := X.isSubcomplex_top.toSubMulAction)

theorem coneMk_one (x : X.space) : X.coneMk 1 x = X.cone.pt :=
  Collapse.mk_of_mem ⟨rfl, trivial⟩

theorem coneMk_ne_pt {t : I} (ht : t ≠ 1) (x : X.space) : X.coneMk t x ≠ X.cone.pt :=
  fun h ↦ ht (Collapse.mk_eq_pt_iff.1 h).1

theorem coneMk_eq_iff {t t' : I} {x x' : X.space} (ht : t ≠ 1) :
    X.coneMk t x = X.coneMk t' x' ↔ t = t' ∧ x = x' := by
  have h := @Collapse.mk_eq_mk_iff G (GCyl X.space) _ _ X.isSubcomplex_top.toSubMulAction
    (t, x) (t', x') fun h ↦ ht h.1
  exact h.trans Prod.mk_inj

theorem smul_coneMk (g : G) (t : I) (x : X.space) : g • X.coneMk t x = X.coneMk t (g • x) := rfl

theorem coneMk_or_pt (z : X.cone.space) : (∃ t x, X.coneMk t x = z) ∨ z = X.cone.pt := by
  rcases Collapse.mk_or_pt z with ⟨⟨t, x⟩, h⟩ | h
  exacts [.inl ⟨t, x, h⟩, .inr h]

/-- The contraction `(s, (t, x)) ↦ (max s t, x)` of the cone. -/
theorem exists_coneContraction (X : FiniteGComplex G) :
    ∃ H : C(I × X.cone.space, X.cone.space),
      (∀ s t x, H (s, X.coneMk t x) = X.coneMk (max s t) x) ∧ (∀ s, H (s, X.cone.pt) = X.cone.pt) ∧
        ∀ s (g : G) z, H (s, g • z) = g • H (s, z) := by
  let h : C(I × GCyl X.space, X.cone.space) :=
    ⟨fun p ↦ X.coneMk (max p.1 p.2.1) p.2.2,
      X.continuous_coneMk.comp ((continuous_fst.max (continuous_snd.fst)).prodMk
        (continuous_snd.snd) : Continuous fun p : I × I × X.space ↦ (max p.1 p.2.1, p.2.2))⟩
  obtain ⟨H, h1, h2⟩ : ∃ H : C(I × X.cone.space, X.cone.space),
      (∀ s t x, H (s, X.coneMk t x) = X.coneMk (max s t) x) ∧
        ∀ s, H (s, X.cone.pt) = X.cone.pt := by
    obtain ⟨H, hH, hH'⟩ := Collapse.exists_descend (E := X.isSubcomplex_top.toSubMulAction) h
      X.cone.pt (by
        rintro s ⟨t, x⟩ ⟨ht, -⟩
        obtain rfl : t = 1 := ht
        exact (congrArg (fun t ↦ X.coneMk t x) (max_eq_right s.2.2)).trans (coneMk_one x))
    exact ⟨H, fun s t x ↦ hH s _, hH'⟩
  refine ⟨H, h1, h2, fun s g z ↦ ?_⟩
  rcases X.coneMk_or_pt z with ⟨t, x, rfl⟩ | rfl
  · rw [smul_coneMk, h1, h1, smul_coneMk]
  · rw [X.cone.smul_pt, h2, X.cone.smul_pt]

/-- The base `{0} × A` of the cone on `A`. -/
def baseSet (X : FiniteGComplex G) (A : Set X.space) : Set X.cone.space := X.coneMk 0 '' A

/-- The cone on `A` in the cone on `X`. -/
def coneSet (X : FiniteGComplex G) (A : Set X.space) : Set X.cone.space :=
  {z | z = X.cone.pt ∨ ∃ t, ∃ x ∈ A, X.coneMk t x = z}

theorem isSubcomplex_baseSet {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅) :
    X.cone.forget.complex.IsSubcomplex (X.baseSet A) ∅ := by
  refine isSubcomplex_forget_collapse X.isSubcomplex_top ?_
  convert isSubcomplex_level (.inl rfl) hA using 1
  ext ⟨t, x⟩
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨h1, h2⟩ := (coneMk_eq_iff zero_ne_one).1 h
    exact ⟨h1.symm, h2 ▸ hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x, h2, congrArg (fun t ↦ X.coneMk t x) (show t = 0 from h1).symm⟩

theorem isSubcomplex_coneSet {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅) :
    X.cone.forget.complex.IsSubcomplex (X.coneSet A) ∅ := by
  refine isSubcomplex_forget_collapse X.isSubcomplex_top ?_
  convert (isSubcomplex_prod hA).union X.isSubcomplex_top using 1
  ext ⟨t, x⟩
  constructor
  · rintro (h | ⟨t', y, hy, h⟩)
    · exact .inr (Collapse.mk_eq_pt_iff.1 h)
    · by_cases ht : t' = 1
      · subst ht
        refine .inr (Collapse.mk_eq_pt_iff.1 (h.symm.trans (coneMk_one y)))
      · exact .inl (((coneMk_eq_iff ht).1 h).2 ▸ hy)
  · rintro (h | h)
    · exact .inr ⟨t, x, h, rfl⟩
    · exact .inl (Collapse.mk_eq_pt_iff.2 h)

theorem baseSet_inter_coneSet (A : Set X.space) :
    X.baseSet univ ∩ X.coneSet A = X.baseSet A := by
  ext z
  constructor
  · rintro ⟨⟨x, -, rfl⟩, h | ⟨t, y, hy, h⟩⟩
    · exact absurd h (coneMk_ne_pt zero_ne_one x)
    · obtain ⟨-, rfl⟩ := (coneMk_eq_iff zero_ne_one).1 h.symm
      exact ⟨x, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, trivial, rfl⟩, .inr ⟨0, x, hx, rfl⟩⟩

/-- The embedding of `X` as the base of the cone. -/
theorem isClosedEmbedding_coneMk_zero (X : FiniteGComplex G) :
    IsClosedEmbedding (X.coneMk 0) := by
  refine .of_continuous_injective_isClosedMap
    (X.continuous_coneMk.comp (continuous_const.prodMk continuous_id))
    (fun x y h ↦ ((coneMk_eq_iff zero_ne_one).1 h).2) fun B hB ↦ ?_
  refine Collapse.isClosed_iff.2 ?_
  have : Collapse.mk X.isSubcomplex_top.toSubMulAction ⁻¹' (X.coneMk 0 '' B) =
      {z : GCyl X.space | z.1 = 0 ∧ z.2 ∈ B} := by
    ext ⟨t, x⟩
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨h1, h2⟩ := (coneMk_eq_iff zero_ne_one).1 h
      exact ⟨h1.symm, h2 ▸ hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨x, h2, congrArg (fun t ↦ X.coneMk t x) (show t = 0 from h1).symm⟩
  exact (congrArg IsClosed this).mpr
    ((isClosed_singleton.preimage (continuous_fst (X := I) (Y := X.space))).inter
      (hB.preimage (continuous_snd (X := I) (Y := X.space))))

/-- The base of the cone on `A` is `G`-homeomorphic to `A`. -/
theorem exists_sub_baseSet {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅) :
    ∃ f : (sub hA).space ⟶ (sub (isSubcomplex_baseSet hA)).space, GSpaceCat.IsGHomotopyEquiv f := by
  let f : A → X.baseSet A := fun x ↦ ⟨X.coneMk 0 x, x, x.2, rfl⟩
  have hf : IsClosedEmbedding f := by
    have h := X.isClosedEmbedding_coneMk_zero.comp hA.isClosed.isClosedEmbedding_subtypeVal
    exact .of_comp IsEmbedding.subtypeVal h
  have hs : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph
    (X := (sub hA).space) (Y := (sub (isSubcomplex_baseSet hA)).space)
    (hf.isEmbedding.toHomeomorphOfSurjective hs) fun _ _ ↦ rfl

omit [LocallyCompactSpace G] in
/-- A complex is `G`-homeomorphic to itself as a subcomplex. -/
theorem exists_sub_univ (X : FiniteGComplex G) :
    ∃ f : (sub X.isSubcomplex_univ).space ⟶ X.space, GSpaceCat.IsGHomotopyEquiv f :=
  GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph (X := (sub X.isSubcomplex_univ).space)
    (Homeomorph.Set.univ X.space) fun _ _ ↦ rfl

/-- The cone on `A` is `G`-contractible. -/
theorem exists_coneSet_point {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅)
    {P : FiniteGComplex G} {p : P.space} (hP : ∀ z, z = p) :
    ∃ f : (sub (isSubcomplex_coneSet hA)).space ⟶ P.space, GSpaceCat.IsGHomotopyEquiv f := by
  obtain ⟨H, h1, h2, h3⟩ := X.exists_coneContraction
  let V : GSpaceCat G := (sub (isSubcomplex_coneSet hA)).space
  let v : V := ⟨X.cone.pt, .inl rfl⟩
  have hmem : ∀ s (z : V), H (s, z.1) ∈ X.coneSet A := by
    rintro s ⟨z, rfl | ⟨t, x, hx, rfl⟩⟩
    · exact .inl (h2 s)
    · exact .inr ⟨max s t, x, hx, (h1 s t x).symm⟩
  let f : V ⟶ P.space := ⟨ContinuousMap.const _ p, fun g _ ↦ (hP _).symm⟩
  let k : P.space ⟶ V := ⟨ContinuousMap.const _ v, fun g _ ↦ (Subtype.ext (X.cone.smul_pt g)).symm⟩
  have hkf : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun z ↦ (hP z).symm)
  let K₀ : C(I × X.coneSet A, X.coneSet A) :=
    ⟨fun q ↦ ⟨H (q.1, q.2.1), hmem q.1 q.2⟩, (H.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let K : ContinuousMap.Homotopy (𝟙 V : V ⟶ V).toFun (f ≫ k).toFun :=
    ⟨K₀,
      fun ⟨z, hz⟩ ↦ Subtype.ext (by
        rcases hz with rfl | ⟨t, x, hx, rfl⟩
        · exact h2 0
        · exact (h1 0 t x).trans (congrArg (fun t ↦ X.coneMk t x) (max_eq_right t.2.1))),
      fun ⟨z, hz⟩ ↦ Subtype.ext (by
        rcases hz with rfl | ⟨t, x, hx, rfl⟩
        · exact h2 1
        · exact (h1 1 t x).trans ((congrArg (fun t ↦ X.coneMk t x) (max_eq_left t.2.2)).trans
            (coneMk_one x)))⟩
  refine ⟨f, k, ⟨K.symm, fun t g z ↦ ?_⟩, by rw [hkf]; exact GSpaceCat.gHomotopic_refl _⟩
  rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
  exact Subtype.ext (h3 _ g z.1)

/-! ### The quotient `X/A` and the union `X ∪ CA` -/

/-- **`X ∪ CA → X/A` is a `G`-homotopy equivalence**, for a subcomplex `A` of `X`: the union
`X ∪ CA` is a subcomplex of the cone `CX`, and `(X, A)` has the `G`-homotopy extension property. -/
theorem exists_union_collapse [IsTopologicalGroup G] {A : Set X.space}
    (hA : X.complex.IsSubcomplex A ∅) :
    ∃ f : (sub ((isSubcomplex_baseSet X.isSubcomplex_univ).union
      (isSubcomplex_coneSet hA))).space ⟶ (collapse hA).space, GSpaceCat.IsGHomotopyEquiv f := by
  obtain ⟨C, hC1, hC2, hC3⟩ := X.exists_coneContraction
  let W := (sub ((isSubcomplex_baseSet X.isSubcomplex_univ).union (isSubcomplex_coneSet hA))).space
  let S := hA.toSubMulAction
  -- the two pieces
  let a : X.space → W := fun x ↦ ⟨X.coneMk 0 x, .inl ⟨x, trivial, rfl⟩⟩
  let c : X.coneSet A → W := fun z ↦ ⟨z.1, .inr z.2⟩
  have ha : IsClosedEmbedding a :=
    .of_comp IsEmbedding.subtypeVal X.isClosedEmbedding_coneMk_zero
  have hc : IsClosedEmbedding c :=
    .of_comp IsEmbedding.subtypeVal (isSubcomplex_coneSet hA).isClosed.isClosedEmbedding_subtypeVal
  have hac : ∀ w, w ∈ range a ∨ w ∈ range c := by
    rintro ⟨_, ⟨x, -, rfl⟩ | hz⟩
    exacts [.inl ⟨x, rfl⟩, .inr ⟨⟨_, hz⟩, rfl⟩]
  have hsmula : ∀ (g : G) x, g • a x = a (g • x) := fun _ _ ↦ rfl
  let v : X.coneSet A := ⟨X.cone.pt, .inl rfl⟩
  have hinter : ∀ x z, a x = c z → x ∈ A := by
    rintro x ⟨z, hz⟩ h
    have h' : X.coneMk 0 x ∈ X.baseSet univ ∩ X.coneSet A :=
      ⟨⟨x, trivial, rfl⟩, by rw [show X.coneMk 0 x = z from congrArg Subtype.val h]; exact hz⟩
    rw [baseSet_inter_coneSet] at h'
    obtain ⟨y, hy, hyx⟩ := h'
    exact ((coneMk_eq_iff zero_ne_one).1 hyx).2 ▸ hy
  -- the collapse of the cone
  obtain ⟨f, hfa, hfc⟩ := exists_glue ha hc hac
    (⟨Collapse.mk S, Collapse.continuous_mk⟩ : C(X.space, Collapse S))
    (ContinuousMap.const _ (Collapse.pt S)) fun x z h ↦ Collapse.mk_of_mem (hinter x z h)
  -- the extension of the homotopy `(t, a) ↦ (t, a)`
  obtain ⟨-, -, hext⟩ := hA.rel.isGCofibration
  classical
  let φ : I × X.space → W := fun p ↦
    if h : p.2 ∈ A then c ⟨X.coneMk p.1 p.2, .inr ⟨p.1, p.2, h, rfl⟩⟩ else c v
  have hφ : ∀ t x (h : x ∈ A), φ (t, x) = c ⟨X.coneMk t x, .inr ⟨t, x, h, rfl⟩⟩ := fun t x h ↦
    dite_eq_left h
  obtain ⟨H, hHG, hH0, hHA⟩ := hext W ⟨a, ha.continuous⟩ φ (fun _ _ ↦ rfl) (by
      refine IsEmbedding.subtypeVal.isInducing.continuousOn_iff.2 ?_
      refine X.continuous_coneMk.continuousOn.congr ?_
      rintro ⟨t, x⟩ ⟨-, hx⟩
      exact congrArg Subtype.val (hφ t x hx))
    (fun g t x hx ↦ by
      rw [hφ t x hx, hφ t _ (hA.smul_mem g x hx)]
      rfl)
    (fun x hx ↦ (hφ 0 x hx).trans (Subtype.ext rfl))
  have hHA' : ∀ t x (h : x ∈ A), H (t, x) = c ⟨X.coneMk t x, .inr ⟨t, x, h, rfl⟩⟩ := fun t x h ↦
    (hHA t x h).trans (hφ t x h)
  have hv : ∀ g : G, g • c v = c v := fun g ↦ Subtype.ext (X.cone.smul_pt g)
  -- the inverse map
  obtain ⟨k', hk', hk'pt⟩ := Collapse.exists_descend (E := S)
    (H.comp ((ContinuousMap.const _ 1).prodMk ContinuousMap.snd)) (c v) fun t x hx ↦
      (hHA' 1 x hx).trans (congrArg c (Subtype.ext (coneMk_one x)))
  have hk1 : ∀ x, k' (0, Collapse.mk S x) = H (1, x) := fun x ↦ hk' 0 x
  have hfG : ∀ (g : G) w, f (g • w) = g • f w := by
    intro g w
    rcases hac w with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · rw [hsmula, hfa, hfa]
      rfl
    · have h1 : g • c z = c ⟨g • z.1, (isSubcomplex_coneSet hA).smul_mem g _ z.2⟩ := rfl
      rw [h1, hfc, hfc]
      rfl
  have hkG : ∀ (g : G) z, k' (0, g • z) = g • k' (0, z) := by
    intro g z
    rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
    · rw [Collapse.smul_mk, hk1, hk1, hHG]
    · rw [Collapse.smul_pt, hk'pt, hv]
  let F : W ⟶ (collapse hA).space := ⟨f, hfG⟩
  let k : (collapse hA).space ⟶ W :=
    ⟨k'.comp ((ContinuousMap.const _ 0).prodMk (.id _)), hkG⟩
  -- the homotopy on `X ∪ CA`
  have hcC : ∀ t (z : X.coneSet A), C (t, z.1) ∈ X.coneSet A := by
    rintro s ⟨z, rfl | ⟨t, x, hx, rfl⟩⟩
    · exact .inl (hC2 s)
    · exact .inr ⟨max s t, x, hx, (hC1 s t x).symm⟩
  obtain ⟨K, hKa, hKc⟩ := exists_glue (IsClosedEmbedding.id (X := I) |>.prodMap ha)
    (IsClosedEmbedding.id (X := I) |>.prodMap hc)
    (fun ⟨t, w⟩ ↦ (hac w).imp (fun ⟨x, hx⟩ ↦ ⟨(t, x), Prod.ext rfl hx⟩)
      fun ⟨z, hz⟩ ↦ ⟨(t, z), Prod.ext rfl hz⟩) H
    (⟨fun q ↦ c ⟨C (q.1, q.2.1), hcC q.1 q.2⟩, hc.continuous.comp ((C.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩ :
        C(I × X.coneSet A, W))
    (by
      rintro ⟨t, x⟩ ⟨s, z⟩ h
      obtain rfl : t = s := congrArg Prod.fst h
      have h' : a x = c z := congrArg Prod.snd h
      have hz : z.1 = X.coneMk 0 x := (congrArg Subtype.val h').symm
      refine (hHA' t x (hinter x z h')).trans (congrArg c (Subtype.ext ?_))
      change X.coneMk t x = C (t, z.1)
      rw [hz, hC1, max_eq_left (show (0 : I) ≤ t from t.2.1)])
  have hKa' : ∀ t x, K (t, a x) = H (t, x) := fun t x ↦ hKa (t, x)
  have hKc' : ∀ t z, K (t, c z) = c ⟨C (t, z.1), hcC t z⟩ := fun t z ↦ hKc (t, z)
  refine ⟨F, k, ⟨ContinuousMap.Homotopy.symm ⟨K, fun w ↦ ?_, fun w ↦ ?_⟩, fun t g w ↦ ?_⟩, ?_⟩
  · rcases hac w with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · exact (hKa' 0 x).trans (hH0 x)
    · refine (hKc' 0 z).trans (congrArg c (Subtype.ext ?_))
      rcases X.coneMk_or_pt z.1 with ⟨t, x, h⟩ | h
      · change C (0, z.1) = z.1
        rw [← h, hC1, max_eq_right (show (0 : I) ≤ t from t.2.1)]
      · change C (0, z.1) = z.1
        rw [h, hC2]
  · rcases hac w with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · refine (hKa' 1 x).trans ?_
      change H (1, x) = k' (0, f (a x))
      rw [hfa]
      exact (hk1 x).symm
    · refine (hKc' 1 z).trans ?_
      change _ = k' (0, f (c z))
      rw [hfc]
      refine Eq.trans (congrArg c (Subtype.ext ?_)) (hk'pt 0).symm
      change C (1, z.1) = X.cone.pt
      rcases X.coneMk_or_pt z.1 with ⟨t, x, h⟩ | h
      · rw [← h, hC1, max_eq_left (show t ≤ (1 : I) from t.2.2), coneMk_one]
      · rw [h, hC2]
  · rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
    change K (_, g • w) = g • K (_, w)
    rcases hac w with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · rw [hsmula, hKa', hKa', hHG]
    · have h1 : g • c z = c ⟨g • z.1, (isSubcomplex_coneSet hA).smul_mem g _ z.2⟩ := rfl
      rw [h1, hKc', hKc']
      exact Subtype.ext (hC3 _ g z.1)
  · -- the homotopy on `X/A`
    obtain ⟨L, hL, hLpt⟩ := Collapse.exists_descend (E := S) (f.comp H) (Collapse.pt S)
      fun t x hx ↦ (congrArg f (hHA' t x hx)).trans (hfc _)
    refine ⟨ContinuousMap.Homotopy.symm ⟨L, fun z ↦ ?_, fun z ↦ ?_⟩, fun t g z ↦ ?_⟩
    · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      · exact (hL 0 x).trans ((congrArg f (hH0 x)).trans (hfa x))
      · exact hLpt 0
    · rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      · exact (hL 1 x).trans (congrArg f (hk1 x).symm)
      · exact (hLpt 1).trans ((congrArg f (hk'pt 0)).trans (hfc v)).symm
    · rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
      change L (_, g • z) = g • L (_, z)
      rcases Collapse.mk_or_pt z with ⟨x, rfl⟩ | rfl
      · refine (hL _ (g • x)).trans (Eq.trans ?_ (congrArg (g • ·) (hL _ x)).symm)
        change f (H (_, g • x)) = g • f (H (_, x))
        rw [hHG, hfG]
      · exact (hLpt _).trans (congrArg (g • ·) (hLpt _)).symm

end FiniteGComplex

/-! ### From complexes to pointed complexes -/

/-- A pointed subcomplex is a subcomplex of the `G`-complex in which the base point is a
`0`-cell. -/
theorem PointedFiniteGComplex.isSubcomplex_forget {X : PointedFiniteGComplex G} {A : Set X.space}
    (hA : X.complex.IsSubcomplex A {X.pt}) : X.forget.complex.IsSubcomplex A ∅ := by
  refine .of_openCell (subset_univ _) hA.isClosed (inter_empty _) hA.smul_mem
    fun p ⟨x, hx, hxA⟩ ↦ ?_
  rcases X.complex.openCell_ofPoint X.smul_pt p with h | ⟨q, h, -⟩
  · exact h.subset.trans (singleton_subset_iff.2 (hA.base_subset rfl))
  · exact h.symm.subset.trans (hA.openCell_subset ⟨x, h.symm.subset hx, hxA⟩)

namespace FiniteAdditiveInvariant

variable {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)

instance : CoeFun (FiniteAdditiveInvariant G M) fun _ ↦ FiniteGComplex G → M := ⟨toFun⟩

theorem congr {X Y : FiniteGComplex G}
    (h : ∃ f : X.space ⟶ Y.space, GSpaceCat.IsGHomotopyEquiv f) : b X = b Y :=
  h.elim fun f hf ↦ b.congr' f hf

theorem sub_congr {X : FiniteGComplex G} {A B : Set X.space} (hA : X.complex.IsSubcomplex A ∅)
    (hB : X.complex.IsSubcomplex B ∅) (h : A = B) : b (.sub hA) = b (.sub hB) := by
  subst h
  rfl

/-- The value on a point. -/
def pointValue [IsTopologicalGroup G] : M := b (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ)

theorem eq_pointValue [IsTopologicalGroup G] {P : FiniteGComplex G} {p : P.space}
    (hP : ∀ z, z = p) : b P = b.pointValue := by
  have h1 : ∀ z : G ⧸ (⊤ : Subgroup G), z = ((1 : G) : G ⧸ (⊤ : Subgroup G)) := fun z ↦
    (QuotientGroup.subsingleton_quotient_top (G := G)).elim _ _
  let e : P.space ≃ₜ (G ⧸ (⊤ : Subgroup G)) :=
    ⟨⟨fun _ ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)), fun _ ↦ p, fun z ↦ (hP z).symm,
      fun z ↦ (h1 z).symm⟩, continuous_const, continuous_const⟩
  exact b.congr (GSpaceCat.exists_isGHomotopyEquiv_of_homeomorph
    (Y := (FiniteGComplex.orbit (⊤ : Subgroup G) isClosed_univ).space) e fun g x ↦
      (h1 (g • ((1 : G) : G ⧸ (⊤ : Subgroup G)))).symm)

variable [LocallyCompactSpace G] [IsTopologicalGroup G]

/-- **The value on a quotient**: `b(X/A) = b(X) - b(A) + b(P)` for a point `P`. The quotient `X/A`
is `G`-homotopy equivalent to `X ∪ CA`, where `X ∩ CA = A` and `CA` is contractible. -/
theorem apply_collapse {X : FiniteGComplex G} {A : Set X.space} (hA : X.complex.IsSubcomplex A ∅) :
    b (FiniteGComplex.collapse hA).forget = b X - b (.sub hA) + b.pointValue := by
  have h0 := FiniteGComplex.isSubcomplex_baseSet X.isSubcomplex_univ
  have h1 := FiniteGComplex.isSubcomplex_coneSet hA
  have h2 := b.union' h0 h1
  rw [b.sub_congr (h0.inter h1) (FiniteGComplex.isSubcomplex_baseSet hA)
      (FiniteGComplex.baseSet_inter_coneSet A), ← b.congr (FiniteGComplex.exists_sub_baseSet hA),
    ← b.congr (FiniteGComplex.exists_sub_baseSet X.isSubcomplex_univ),
    b.congr X.exists_sub_univ, b.congr (Y := (FiniteGComplex.collapse hA).forget)
      (FiniteGComplex.exists_union_collapse hA), b.congr (Y := FiniteGComplex.orbit ⊤ isClosed_univ)
      (FiniteGComplex.exists_coneSet_point hA (p := ((1 : G) : G ⧸ (⊤ : Subgroup G))) fun z ↦
        (QuotientGroup.subsingleton_quotient_top (G := G)).elim _ _)] at h2
  change b X + b.pointValue = _ at h2
  rw [sub_add_eq_add_sub, h2, add_sub_cancel_left]

/-- An additive invariant `b` of finite `G`-complexes defines the additive invariant `X ↦ b(X) -
b(P)` of pointed finite `G`-complexes. -/
@[simps]
def pointed : PointedAdditiveInvariant G M where
  toFun X := b X.forget - b.pointValue
  congr' {X Y} := by
    rintro ⟨f, k, -, -, ⟨h₁, hh₁, -⟩, ⟨h₂, hh₂, -⟩⟩
    rw [b.congr' (X := X.forget) (Y := Y.forget) f ⟨k, ⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩]
  additive' {X A} hA := by
    have h1 := b.apply_collapse (PointedFiniteGComplex.isSubcomplex_forget hA)
    have h2 : b (PointedFiniteGComplex.sub hA).forget =
        b (.sub (PointedFiniteGComplex.isSubcomplex_forget hA)) :=
      b.congr ⟨𝟙 _, GSpaceCat.isGHomotopyEquiv_id _⟩
    have h3 : b (PointedFiniteGComplex.quot hA).forget =
        b (FiniteGComplex.collapse (PointedFiniteGComplex.isSubcomplex_forget hA)).forget :=
      b.congr ⟨𝟙 _, GSpaceCat.isGHomotopyEquiv_id _⟩
    rw [h3, h1, h2]
    abel

/-- `b(X)` is the value of the pointed invariant on `X⁺`. -/
theorem pointed_plus (X : FiniteGComplex G) : b.pointed X.plus = b X := by
  have h1 : IsEmpty X.complex.isSubcomplex_base.toSubMulAction := ⟨fun x ↦ x.2⟩
  change b (FiniteGComplex.collapse X.complex.isSubcomplex_base).forget - _ = _
  rw [b.apply_collapse, b.empty' (.sub X.complex.isSubcomplex_base) h1]
  abel

end FiniteAdditiveInvariant

/-! ### Counting cells -/

namespace FiniteGComplex

/-- The number of `i`-cells of type `(H)` of a finite `G`-complex, `n(X, H, i)` in tom Dieck
IV(1.2). -/
def cellCount (X : FiniteGComplex G) (o : OrbitType G) (i : ℕ) : ℕ :=
  Nat.card {p : X.complex.Cells // p.dim = i ∧ p.type = o}

/-- The alternating sum `n(X, H) = ∑ (-1)ⁱ n(X, H, i)`. -/
def cellNumber (X : FiniteGComplex G) (o : OrbitType G) : ℤ := ∑ᶠ i, (-1 : ℤ) ^ i * X.cellCount o i

theorem cellNumber_eq (X : FiniteGComplex G) (o : OrbitType G) :
    X.cellNumber o = ∑ᶠ (p : X.complex.Cells) (_ : p.type = o), (-1 : ℤ) ^ p.dim := by
  classical
  have : Fintype X.complex.Cells := Fintype.ofFinite _
  let s : Finset X.complex.Cells := Finset.univ.filter fun p ↦ p.type = o
  have h1 : ∑ᶠ (p : X.complex.Cells) (_ : p.type = o), (-1 : ℤ) ^ p.dim =
      ∑ p ∈ s, (-1 : ℤ) ^ p.dim :=
    finsum_mem_eq_sum_of_inter_support_eq (fun p : X.complex.Cells ↦ (-1 : ℤ) ^ p.dim)
      (s := {p | p.type = o}) (t := s) (by ext p; simp [s])
  have h2 : ∀ i, X.cellCount o i = (s.filter fun p ↦ p.dim = i).card := fun i ↦ by
    rw [cellCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext p
    simp [and_comm]
  rw [h1, cellNumber, finsum_eq_sum_of_support_subset (s := s.image fun p ↦ p.dim),
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : X.complex.Cells ↦ p.dim)
      fun p hp ↦ Finset.mem_image_of_mem _ hp]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ) ^ i) fun p hp ↦ by
      rw [(Finset.mem_filter.1 hp).2], Finset.sum_const, h2, nsmul_eq_mul, mul_comm]
  · intro i hi
    by_contra h
    refine hi ?_
    change (-1 : ℤ) ^ i * (X.cellCount o i : ℤ) = 0
    rw [h2, Finset.card_eq_zero.2, Nat.cast_zero, mul_zero]
    refine Finset.filter_eq_empty_iff.2 fun p hp hpi ↦ h ?_
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, hpi⟩)

variable [IsTopologicalGroup G]

/-- Cell sums in terms of the numbers `n(X, H)`. -/
theorem cellSum_eq_finsum (X : FiniteGComplex G) {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) :
    X.cellSum w = ∑ᶠ o : ClosedOrbitType G, X.cellNumber o.1 • w o.1 := by
  classical
  have : Fintype X.complex.Cells := Fintype.ofFinite _
  let t : X.complex.Cells → ClosedOrbitType G := fun p ↦
    .mk (X.complex.isotropy p.1 p.2) ((X.complex.cells p.1).isClosed_isotropy p.2)
  have ht : ∀ p, (t p).1 = p.type := fun _ ↦ rfl
  have h2 : ∀ o : ClosedOrbitType G, X.cellNumber o.1 =
      ∑ p ∈ Finset.univ.filter fun p ↦ t p = o, (-1 : ℤ) ^ p.dim := fun o ↦ by
    rw [cellNumber_eq]
    refine finsum_mem_eq_sum_of_inter_support_eq (fun p : X.complex.Cells ↦ (-1 : ℤ) ^ p.dim)
      (s := {p | p.type = o.1}) (t := Finset.univ.filter fun p ↦ t p = o) ?_
    ext p
    simp only [mem_inter_iff, Finset.coe_filter, Finset.mem_univ, true_and]
    exact and_congr_left fun _ ↦ ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [cellSum, RelGCWComplex.cellSum, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_support_subset (s := Finset.univ.image t),
    ← Finset.sum_fiberwise_of_maps_to (g := t) fun p hp ↦ Finset.mem_image_of_mem _ hp]
  · refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [h2, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [← (Finset.mem_filter.1 hp).2, ht]
  · intro o ho
    by_contra h
    refine ho ?_
    change X.cellNumber o.1 • w o.1 = 0
    rw [h2, Finset.filter_eq_empty_iff.2, Finset.sum_empty, zero_smul]
    exact fun p hp hpo ↦ h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, hp, hpo⟩))

omit [IsTopologicalGroup G] in
theorem cellSum_plus [LocallyCompactSpace G] (X : FiniteGComplex G) {M : Type*} [AddCommGroup M]
    (w : OrbitType G → M) : X.plus.cellSum w = X.cellSum w := by
  have h := cellSum_eq_add_collapse X.complex.isSubcomplex_base w
  have h1 : IsEmpty (sub X.complex.isSubcomplex_base).complex.Cells := ⟨fun p ↦ by
    obtain ⟨x, -⟩ := p.openCell_nonempty
    exact x.2⟩
  rw [h, show (sub X.complex.isSubcomplex_base).cellSum w = 0 from finsum_of_isEmpty _, zero_add]
  rfl

end FiniteGComplex

namespace FiniteAdditiveInvariant

variable {M : Type v} [AddCommGroup M] (b : FiniteAdditiveInvariant G M)
  [LocallyCompactSpace G] [IsTopologicalGroup G]

/-- `b(G/H)` for a type `(H)` of closed subgroups, as the value of the pointed invariant. -/
theorem pointed_orbitValue (o : ClosedOrbitType G) :
    b.pointed.orbitValue o.1 = b (FiniteGComplex.orbit o.1.out o.2) := by
  rw [PointedAdditiveInvariant.orbitValue, dite_eq_left o.2, pointed_plus]

/-- `b(G/H)` depends only on the conjugacy class of `H`. -/
theorem pointed_orbitValue_mk {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    b.pointed.orbitValue (OrbitType.mk H) = b (FiniteGComplex.orbit H hH) := by
  rw [PointedAdditiveInvariant.orbitValue_mk, pointed_plus]

theorem eq_cellSum (X : FiniteGComplex G) : b X = X.cellSum b.pointed.orbitValue := by
  rw [← X.cellSum_plus, ← b.pointed.eq_cellSum, pointed_plus]

/-- **Additive invariants count cells** (tom Dieck IV(1.2)): `b(X) = ∑ n(X, H) b(G/H)`, the sum over
the conjugacy classes of closed subgroups. -/
theorem eq_finsum_cellNumber (X : FiniteGComplex G) : b X =
    ∑ᶠ o : ClosedOrbitType G, X.cellNumber o.1 • b (FiniteGComplex.orbit o.1.out o.2) := by
  rw [b.eq_cellSum, X.cellSum_eq_finsum]
  exact finsum_congr fun o ↦ by rw [pointed_orbitValue]

end FiniteAdditiveInvariant

end TopComb
