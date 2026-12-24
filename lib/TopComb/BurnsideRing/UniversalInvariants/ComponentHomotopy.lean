module

public import TopComb.BurnsideRing.UniversalInvariants.ComponentComplexes
public import TopComb.AdditiveInvariant.GComplex.Free

/-!
# Homotopies of `π(X)`-maps

A homotopy of `π(X)`-maps is a pointed `G`-homotopy which maps the subspaces `Z_α` into the
corresponding subspaces (T. tom Dieck, *Transformation Groups*, p. 236).

* `ComponentSpace.Homotopic`, `ComponentSpace.HomotopyEquivalent`: homotopies of `π(X)`-maps and
  homotopy equivalence of `π(X)`-spaces, an equivalence relation.
* `PointedComponentComplex.cellSum_congr_of_homotopyEquivalent`: the sum of `(-1)ⁿ w(type)` over the
  cells of a finite `π(X)`-complex depends only on its homotopy type. Indeed for an upward closed
  set `S` of types the subcomplex `Z_S` of the points with types in `S` is functorial, and the
  number of the cells of type `c`, counted with signs, is determined by the classes of `Z_{≥ c}` and
  `Z_{> c}` in the universal group `U(G)`.
* `PointedComponentComplex.HasSingleCell Z n c`: apart from the base point, `Z` has one cell, of
  dimension `n`, and it has type `c`. Such complexes are determined by `n` and `c`
  (`HasSingleCell.homotopyEquivalent`).
* `PointedComponentComplex.cone`: the reduced cone, which is contractible in the category of
  `π(X)`-spaces.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory MulAction
open scoped unitInterval

universe u v

namespace TopComb

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : GSpaceCat.{u} G}

namespace ComponentSpace

/-- **Homotopy of `π(X)`-maps** (tom Dieck, p. 236): a pointed `G`-homotopy which maps `Z_α` into
`W_α` at every time, for all objects `α`. -/
def Homotopic {Z W : ComponentSpace X} (f g : Z.space ⟶ W.space) : Prop :=
  ∃ H : ContinuousMap.Homotopy f.toFun g.toFun,
    (∀ (t : I) (a : G) (x : Z.space), H (t, a • x) = a • H (t, x)) ∧ (∀ t, H (t, Z.pt) = W.pt) ∧
      ∀ t α, ∀ z ∈ Z.sub α, H (t, z) ∈ W.sub α

/-- Two `π(X)`-spaces are **homotopy equivalent** if there are `π(X)`-maps in both directions whose
compositions are homotopic to the identities by homotopies of `π(X)`-maps. -/
def HomotopyEquivalent (Z W : ComponentSpace X) : Prop :=
  ∃ (f : Z.space ⟶ W.space) (k : W.space ⟶ Z.space), IsMap f ∧ IsMap k ∧
    Homotopic (Z := Z) (W := Z) (f ≫ k) (𝟙 _) ∧ Homotopic (Z := W) (W := W) (k ≫ f) (𝟙 _)

omit [IsTopologicalGroup G] in
/-- The identity is a `π(X)`-map. -/
theorem IsMap.id (Z : ComponentSpace X) : IsMap (Z := Z) (W := Z) (𝟙 Z.space) :=
  ⟨rfl, fun _ _ h => h⟩

omit [IsTopologicalGroup G] in
/-- Compositions of `π(X)`-maps are `π(X)`-maps. -/
theorem IsMap.comp {Z W V : ComponentSpace X} {f : Z.space ⟶ W.space} {g : W.space ⟶ V.space}
    (hf : IsMap f) (hg : IsMap g) : IsMap (Z := Z) (W := V) (f ≫ g) :=
  ⟨(congrArg g.toFun hf.map_pt).trans hg.map_pt, fun α _ h => hg.mapsTo α (hf.mapsTo α h)⟩

omit [IsTopologicalGroup G] in
/-- A `π(X)`-map is homotopic to itself. -/
theorem Homotopic.refl {Z W : ComponentSpace X} {f : Z.space ⟶ W.space} (hf : IsMap f) :
    Homotopic f f :=
  ⟨.refl _, fun _ a x => f.map_smul a x, fun _ => hf.map_pt, fun _ α _ h => hf.mapsTo α h⟩

omit [IsTopologicalGroup G] in
/-- Homotopy of `π(X)`-maps is transitive. -/
theorem Homotopic.trans {Z W : ComponentSpace X} {f g h : Z.space ⟶ W.space}
    (h₁ : Homotopic f g) (h₂ : Homotopic g h) : Homotopic f h := by
  obtain ⟨H, hH, hH', hH''⟩ := h₁
  obtain ⟨K, hK, hK', hK''⟩ := h₂
  refine ⟨H.trans K, fun t a x => ?_, fun t => ?_, fun t α z hz => ?_⟩
  · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hH _ _ _, hK _ _ _]
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hH' _, hK' _]
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hH'' _ α z hz, hK'' _ α z hz]

omit [IsTopologicalGroup G] in
/-- Composition of a homotopy with `π(X)`-maps on both sides. -/
theorem Homotopic.comp {V Z W U : ComponentSpace X} {f g : Z.space ⟶ W.space}
    (h : Homotopic f g) {k : V.space ⟶ Z.space} {l : W.space ⟶ U.space} (hk : IsMap k)
    (hl : IsMap l) : Homotopic (Z := V) (W := U) (k ≫ f ≫ l) (k ≫ g ≫ l) := by
  obtain ⟨H, hH, hH', hH''⟩ := h
  refine ⟨⟨⟨fun p => l.toFun (H (p.1, k.toFun p.2)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
    fun t a x => ?_, fun t => ?_, fun t α z hz => ?_⟩
  · simp
  · simp
  · change l.toFun (H (t, k.toFun (a • x))) = a • l.toFun (H (t, k.toFun x))
    rw [k.map_smul, hH, l.map_smul]
  · change l.toFun (H (t, k.toFun V.pt)) = _
    rw [hk.map_pt, hH', hl.map_pt]
  · exact hl.mapsTo α (hH'' t α _ (hk.mapsTo α hz))

omit [IsTopologicalGroup G] in
/-- **Homotopy equivalence of `π(X)`-spaces is an equivalence relation.** -/
theorem homotopyEquivalent_equivalence : Equivalence (HomotopyEquivalent (X := X)) where
  refl Z := ⟨𝟙 _, 𝟙 _, .id Z, .id Z, .refl (.id Z), .refl (.id Z)⟩
  symm := fun ⟨f, k, h₁, h₂, h₃, h₄⟩ => ⟨k, f, h₂, h₁, h₄, h₃⟩
  trans := by
    rintro Z W V ⟨f, k, hf, hk, h₁, h₂⟩ ⟨f', k', hf', hk', h₁', h₂'⟩
    refine ⟨f ≫ f', k' ≫ k, hf.comp hf', hk'.comp hk, ?_, ?_⟩
    · have := (h₁'.comp hf hk).trans (by simpa using h₁)
      simpa using this
    · have := (h₂.comp hk' hf').trans (by simpa using h₂')
      simpa using this

omit [IsTopologicalGroup G] in
/-- Isomorphic `π(X)`-spaces are homotopy equivalent. -/
theorem HomotopyEquivalent.of_inverse {Z W : ComponentSpace X} {f : Z.space ⟶ W.space}
    {k : W.space ⟶ Z.space} (hf : IsMap f) (hk : IsMap k) (h₁ : ∀ z, k.toFun (f.toFun z) = z)
    (h₂ : ∀ w, f.toFun (k.toFun w) = w) : HomotopyEquivalent Z W := by
  have h₃ : f ≫ k = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext h₁)
  have h₄ : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext h₂)
  refine ⟨f, k, hf, hk, ?_, ?_⟩
  · rw [h₃]
    exact .refl (.id Z)
  · rw [h₄]
    exact .refl (.id W)

omit [IsTopologicalGroup G] in
/-- A `π(X)`-space with a contracting homotopy of `π(X)`-maps is homotopy equivalent to every
`π(X)`-space which is a point. -/
theorem HomotopyEquivalent.of_contraction {Z P : ComponentSpace X} (hP : ∀ z : P.space, z = P.pt)
    (H : C(I × Z.space, Z.space)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = Z.pt)
    (hG : ∀ t (g : G) x, H (t, g • x) = g • H (t, x)) (hpt : ∀ t, H (t, Z.pt) = Z.pt)
    (hα : ∀ t α, ∀ z ∈ Z.sub α, H (t, z) ∈ Z.sub α) : HomotopyEquivalent Z P := by
  let f : Z.space ⟶ P.space := ⟨ContinuousMap.const _ P.pt, fun g _ => (P.smul_pt g).symm⟩
  let k : P.space ⟶ Z.space := ⟨ContinuousMap.const _ Z.pt, fun g _ => (Z.smul_pt g).symm⟩
  refine ⟨f, k, ⟨rfl, fun α _ _ => P.pt_mem α⟩, ⟨rfl, fun α _ _ => Z.pt_mem α⟩, ?_, ?_⟩
  · let H' : ContinuousMap.Homotopy (𝟙 Z.space : Z.space ⟶ Z.space).toFun (f ≫ k).toFun :=
      ⟨H, h0, h1⟩
    refine ⟨H'.symm, fun t a x => ?_, fun t => ?_, fun t α z hz => ?_⟩
    · rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
      exact hG _ _ _
    · rw [ContinuousMap.Homotopy.symm_apply]
      exact hpt _
    · rw [ContinuousMap.Homotopy.symm_apply]
      exact hα _ α z hz
  · have : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun z => (hP z).symm)
    rw [this]
    exact .refl (.id P)

/-- Let `z ≠ pt` lie in `Z_α` with `α : G/G_z → X`, and let `w ∈ W_α`. If `g z` lies in `Z_γ`, then
`g w` lies in `W_γ`. -/
theorem smul_mem_sub_of_mem {Z W : ComponentSpace X} {z : Z.space} (hz : z ≠ Z.pt)
    {α : OrbitComponent G X} (hα : α.sub = stabilizer G z) (hzα : z ∈ Z.sub α) {w : W.space}
    (hw : w ∈ W.sub α) {g : G} {γ : OrbitComponent G X} (h : g • z ∈ Z.sub γ) :
    g • w ∈ W.sub γ := by
  obtain ⟨x, hx⟩ := α.component_nonempty
  have hle : ∀ k ∈ γ.sub, g⁻¹ * k * g ∈ α.sub := fun k hk => by
    rw [hα, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]
    exact Z.sub_subset γ h k hk
  have hx' := smul_mem_fixedSet hle (α.component_subset hx)
  have h1 := Z.smul_mem_sub hzα γ.isClosed_sub hle hx rfl hx'
  have h2 := W.smul_mem_sub hw γ.isClosed_sub hle hx rfl hx'
  have h3 : γ = .ofPoint γ.sub γ.isClosed_sub hx' := by
    by_contra hne
    have h4 := Z.eq_pt γ (.ofPoint γ.sub γ.isClosed_sub hx') rfl hne _ h h1
    exact hz (by rw [← inv_smul_smul g z, h4, Z.smul_pt])
  rwa [← h3] at h2

end ComponentSpace

open ComponentSpace

namespace PointedComponentComplex

/-! ### Invariance of the numbers of cells -/

variable [CompactSpace G] {Z W : PointedComponentComplex X}

omit [CompactSpace G] in
/-- A map which respects the subspaces maps the points with types in an upward closed set `S`, and
the base point, into the corresponding set. -/
theorem mapsTo_ofUpper {S : Set (ComponentClass G X)} (hS : IsUpperSet S) {f : Z.space → W.space}
    (h0 : f Z.pt = W.pt) (hf : ∀ α, ∀ z ∈ Z.sub α, f z ∈ W.sub α) {z : Z.space}
    (hz : z = Z.pt ∨ ∃ c ∈ S, Z.HasType z c) : f z = W.pt ∨ ∃ c ∈ S, W.HasType (f z) c := by
  rcases hz with rfl | ⟨_, hc, α, rfl, -, hzα⟩
  · exact Or.inl h0
  · by_cases h : f z = W.pt
    · exact Or.inl h
    · obtain ⟨d, hd⟩ := exists_hasType h
      exact Or.inr ⟨d, hS (hd.mk_le h (hf α z hzα)) hc, hd⟩

/-- **The subcomplexes `Z_S` are functorial**: homotopy equivalent `π(X)`-complexes have pointed
`G`-homotopy equivalent subcomplexes of the points with types in an upward closed set `S`. -/
theorem sub_ofUpper_homotopyEquivalent (h : HomotopyEquivalent Z.toComponentSpace
    W.toComponentSpace) {S : Set (ComponentClass G X)} (hS : IsUpperSet S) :
    PointedFiniteGComplex.HomotopyEquivalent
      (PointedFiniteGComplex.sub (X := Z.toPointed) (Z.isSubcomplex_ofUpper hS))
      (PointedFiniteGComplex.sub (X := W.toPointed) (W.isSubcomplex_ofUpper hS)) := by
  obtain ⟨f, k, hf, hk, hH, hK⟩ := h
  let S' : PointedComponentComplex X → GSpaceCat G := fun Z =>
    .ofSub (Z.isSubcomplex_ofUpper hS).toSubMulAction
  let r : ∀ (Z W : PointedComponentComplex X) (f : Z.space ⟶ W.space), IsMap f → (S' Z ⟶ S' W) :=
    fun Z W f hf => ⟨⟨fun z => ⟨f.toFun z.1, mapsTo_ofUpper hS hf.map_pt
      (fun α _ h => hf.mapsTo α h) z.2⟩, (f.toFun.continuous.comp continuous_subtype_val).subtype_mk
        _⟩, fun g z => Subtype.ext (f.map_smul g z.1)⟩
  have hr : ∀ (Z : PointedComponentComplex X) (f : Z.space ⟶ Z.space) (hf : IsMap f),
      Homotopic (Z := Z.toComponentSpace) (W := Z.toComponentSpace) f (𝟙 _) →
        PointedFiniteGComplex.Homotopic
          (X := PointedFiniteGComplex.sub (X := Z.toPointed) (Z.isSubcomplex_ofUpper hS))
          (Y := PointedFiniteGComplex.sub (X := Z.toPointed) (Z.isSubcomplex_ofUpper hS))
          (r Z Z f hf) (𝟙 (S' Z)) := by
    rintro Z f hf ⟨H, hH, hH', hH''⟩
    let F : ContinuousMap.Homotopy (r Z Z f hf).toFun (𝟙 (S' Z) : S' Z ⟶ S' Z).toFun :=
      ⟨⟨fun p : I × S' Z => ⟨H (p.1, p.2.1), mapsTo_ofUpper hS (hH' p.1) (hH'' p.1) p.2.2⟩,
        (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩,
        fun z => Subtype.ext (H.apply_zero z.1), fun z => Subtype.ext (H.apply_one z.1)⟩
    exact ⟨F, fun t a z => Subtype.ext (hH t a z.1), fun t => Subtype.ext (hH' t)⟩
  exact ⟨r Z W f hf, r W Z k hk, Subtype.ext hf.map_pt, Subtype.ext hk.map_pt,
    hr Z _ (hf.comp hk) hH, hr W _ (hk.comp hf) hK⟩

omit [CompactSpace G] in
variable (Z) in
open scoped Classical in
/-- The number `n(c)` of the cells of type `c`, an `n`-cell being counted with the sign `(-1)ⁿ`. -/
def cellNumber (c : ComponentClass G X) : ℤ := Z.cellSum fun d => if d = c then 1 else 0

omit [CompactSpace G] in
/-- A cell sum is the sum of `n(c) w(c)` over all types `c`. -/
theorem cellSum_eq_finsum {M : Type v} [AddCommGroup M] (w : ComponentClass G X → M) :
    Z.cellSum w = ∑ᶠ c, Z.cellNumber c • w c := by
  classical
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  have h1 : ∀ c, Z.cellNumber c • w c = ∑ p : Z.complex.Cells,
      if Z.cellClass p = c then (-1 : ℤ) ^ p.dim • w c else 0 := fun c => by
    rw [cellNumber, cellSum_eq_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  rw [cellSum_eq_sum, finsum_congr h1, finsum_sum_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [finsum_eq_single _ (Z.cellClass p) fun c hc => ite_eq_right hc.symm, ite_eq_left rfl]
  · exact fun p _ => (finite_singleton (Z.cellClass p)).subset fun c hc => by
      by_contra h
      exact hc (ite_eq_right fun h' => h h'.symm)

omit [CompactSpace G] in
/-- The orbit type of a type consists of closed subgroups. -/
theorem _root_.TopComb.ComponentClass.isClosed_out_orbitType (c : ComponentClass G X) :
    IsClosed (c.orbitType.out : Set G) := by
  obtain ⟨α, rfl⟩ := c.exists_mk_eq
  exact isClosed_of_orbitType_eq (H := α.sub) (Quotient.out_eq _).symm α.isClosed_sub

/-- The types `> c` form an upward closed set. -/
theorem _root_.TopComb.ComponentClass.isUpperSet_gt (c : ComponentClass G X) :
    IsUpperSet {d | c ≤ d ∧ d ≠ c} := fun _ _ hde hd =>
  ⟨hd.1.trans hde, fun h => hd.2 (ComponentClass.le_antisymm' (h ▸ hde) hd.1)⟩

/-- **The numbers `n(c)` in `U(G)`**: `n(c) u(G/H⁺) = u(Z_{≥ c}) - u(Z_{> c})` for a type `c` with
orbit type `(H)`. -/
theorem cellNumber_smul_eq (b : PointedAdditiveInvariant G (UniversalAdditiveGroup G))
    (c : ComponentClass G X) :
    Z.cellNumber c • b.orbitValue c.orbitType =
      b (PointedFiniteGComplex.sub (X := Z.toPointed) (Z.isSubcomplex_ofUpper (.Ici c))) -
        b (PointedFiniteGComplex.sub (X := Z.toPointed)
          (Z.isSubcomplex_ofUpper c.isUpperSet_gt)) := by
  classical
  rw [b.eq_cellSum, b.eq_cellSum, cellSum_sub_ofUpper (.Ici c), cellSum_sub_ofUpper c.isUpperSet_gt]
  have : Fintype Z.complex.Cells := Fintype.ofFinite _
  rw [cellNumber, cellSum_eq_sum, cellSum_eq_sum, cellSum_eq_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : Z.cellClass p = c
  · rw [ite_eq_left h, indicator_of_mem (show Z.cellClass p ∈ Ici c from h.ge),

      indicator_of_notMem (show Z.cellClass p ∉ {d | c ≤ d ∧ d ≠ c} from fun h' => h'.2 h),
      smul_zero, sub_zero, h, smul_eq_mul, mul_one]
  · rw [ite_eq_right h, smul_zero, zero_smul]
    by_cases h' : c ≤ Z.cellClass p
    · rw [indicator_of_mem (show Z.cellClass p ∈ Ici c from h'),
        indicator_of_mem (show Z.cellClass p ∈ {d | c ≤ d ∧ d ≠ c} from ⟨h', h⟩), sub_self]
    · rw [indicator_of_notMem (show Z.cellClass p ∉ Ici c from h'),
        indicator_of_notMem (show Z.cellClass p ∉ {d | c ≤ d ∧ d ≠ c} from fun h'' => h' h''.1),
        sub_self]

variable [T2Space G] [FiniteFixedOrbits G]

/-- **The numbers `n(c)` are homotopy invariants** of finite `π(X)`-complexes. -/
theorem cellNumber_congr (h : HomotopyEquivalent Z.toComponentSpace W.toComponentSpace)
    (c : ComponentClass G X) : Z.cellNumber c = W.cellNumber c := by
  have h1 := cellNumber_smul_eq (Z := Z) (UniversalAdditiveGroup.of G) c
  rw [(UniversalAdditiveGroup.of G).congr (sub_ofUpper_homotopyEquivalent h (.Ici c)),
    (UniversalAdditiveGroup.of G).congr (sub_ofUpper_homotopyEquivalent h c.isUpperSet_gt),
    ← cellNumber_smul_eq] at h1
  obtain ⟨o, ho⟩ : ∃ o : ClosedOrbitType G, o.1 = c.orbitType :=
    ⟨⟨c.orbitType, c.isClosed_out_orbitType⟩, rfl⟩
  have h2 : (UniversalAdditiveGroup.of G).orbitValue c.orbitType =
      UniversalAdditiveGroup.basis G o := by
    rw [UniversalAdditiveGroup.basis_apply, ← ho]
    exact dite_eq_left o.2
  rw [h2] at h1
  have h3 := congrArg (fun x => (UniversalAdditiveGroup.basis G).repr x o) h1
  simpa only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] using h3

/-- **Cell sums are homotopy invariants** of finite `π(X)`-complexes. -/
theorem cellSum_congr_of_homotopyEquivalent
    (h : HomotopyEquivalent Z.toComponentSpace W.toComponentSpace) {M : Type v} [AddCommGroup M]
    (w : ComponentClass G X → M) : Z.cellSum w = W.cellSum w := by
  rw [cellSum_eq_finsum, cellSum_eq_finsum]
  exact finsum_congr fun c => by rw [cellNumber_congr h]

end PointedComponentComplex

/-! ### Complexes with one cell -/

namespace PointedComponentComplex

omit [IsTopologicalGroup G] in
/-- Apart from the base point, the `π(X)`-complex `Z` has exactly one cell, of dimension `n` and
type `c`. -/
def HasSingleCell (Z : PointedComponentComplex X) (n : ℕ) (c : ComponentClass G X) : Prop :=
  Z.toPointed.HasSingleCell n c.orbitType ∧ ∀ z, z ≠ Z.pt → Z.HasType z c

/-- The object of the unique cell. -/
theorem HasSingleCell.exists_attachment {Z : PointedComponentComplex X} {n : ℕ}
    {c : ComponentClass G X} (h : Z.HasSingleCell n c) :
    ∃ (d : GCellAttachment.{u, u, u} G {Z.pt} (univ : Set Z.space) n) (i : d.ι)
      (α : OrbitComponent G X), (∀ i', i' = i) ∧ ComponentClass.mk α = c ∧
        α.sub = d.isotropy i ∧ ∀ x, d.charMap i x ∈ Z.sub α := by
  obtain ⟨d, i, hi, -⟩ := h.1.exists_attachment
  obtain ⟨α, hα, hx⟩ := ComponentSpace.exists_attachmentObject d rfl i
  refine ⟨d, i, α, hi, ?_, hα, hx⟩
  have h0 : ‖(CubeDisk.center n : Fin n → ℝ)‖ < 1 := by simp
  have h1 : d.charMap i (CubeDisk.center n) ≠ Z.pt := d.charMap_notMem_base i _ h0
  refine HasType.unique h1 ⟨α, rfl, hα.trans ?_, hx _⟩ (h.2 _ h1)
  ext a
  have := d.smul_eq_self_iff i (g := 1) (a := a) h0
  rw [one_smul, inv_one, one_mul, mul_one] at this
  exact this.symm

/-- Let `Φ : Dⁿ → Z` and `Ψ : Dⁿ → W` be the characteristic maps of the only cells of `Z` and `W`,
of types `α` and `β`, and let `g` define an isomorphism `α ≅ β`. A map `f` with
`f(g' Φ(x)) = g' g Ψ(x)` respects the subspaces. -/
theorem mapsTo_of_attachment {Z W : PointedComponentComplex X} {n : ℕ}
    {d : GCellAttachment.{u, u, u} G {Z.pt} (univ : Set Z.space) n} {i : d.ι}
    (hi : ∀ i', i' = i) {α : OrbitComponent G X} (hα : α.sub = d.isotropy i)
    (hx : ∀ x, d.charMap i x ∈ Z.sub α)
    {e : GCellAttachment.{u, u, u} G {W.pt} (univ : Set W.space) n} {j : e.ι}
    {β : OrbitComponent G X} (hy : ∀ x, e.charMap j x ∈ W.sub β) {g : G}
    (hg : ∀ h ∈ α.sub, g⁻¹ * h * g ∈ β.sub) {y : X} (hyβ : y ∈ β.component)
    (hyα : g • y ∈ α.component) {f : Z.space → W.space} (h0 : f Z.pt = W.pt)
    (hf : ∀ (a : G) x, f (a • d.charMap i x) = (a * g) • e.charMap j x) (γ : OrbitComponent G X) :
    MapsTo f (Z.sub γ) (W.sub γ) := by
  intro z hz
  by_cases hz0 : z = Z.pt
  · rw [hz0, h0]
    exact W.pt_mem γ
  obtain ⟨i', a, x, hx1, rfl⟩ := d.exists_eq z trivial hz0
  obtain rfl := hi i'
  rw [hf, mul_smul]
  refine smul_mem_sub_of_mem (z := d.charMap i' x) (d.charMap_notMem_base i' x hx1) ?_ (hx x) ?_ hz
  · rw [hα]
    ext a
    have := d.smul_eq_self_iff i' (g := 1) (a := a) hx1
    simpa using this.symm
  · have h1 := W.smul_mem_sub (hy x) α.isClosed_sub hg hyβ rfl (α.component_subset hyα)
    rwa [← OrbitComponent.eq_ofPoint hyα] at h1

/-- **A `π(X)`-complex with one cell is determined by the dimension and the type of the cell.** -/
theorem HasSingleCell.homotopyEquivalent {Z W : PointedComponentComplex X} {n : ℕ}
    {c : ComponentClass G X} (hZ : Z.HasSingleCell n c) (hW : W.HasSingleCell n c) :
    HomotopyEquivalent Z.toComponentSpace W.toComponentSpace := by
  obtain ⟨d, i, α, hi, hαc, hα, hx⟩ := hZ.exists_attachment
  obtain ⟨e, j, β, hj, hβc, hβ, hy⟩ := hW.exists_attachment
  obtain ⟨g, hg, y, hyβ, hyα⟩ := OrbitComponent.nonempty_iso_iff.1
    (ComponentClass.mk_eq_mk_iff.1 (hαc.trans hβc.symm))
  obtain ⟨f, hf0, hf⟩ := d.exists_map_of_unique e Z.complex.isClosed_base hi j g⁻¹ (by
    simpa only [← hα, ← hβ, inv_inv] using fun h hh => (hg h).1 hh)
  obtain ⟨k, hk0, hk⟩ := e.exists_map_of_unique d W.complex.isClosed_base hj i g (by
    rw [← hα, ← hβ]
    exact fun h hh => (hg _).2 (by simpa [mul_assoc] using hh))
  rw [inv_inv] at hf
  have hZ : ∀ x, x = Z.pt ∨ ∃ (g : G) (z : _), g • d.charMap i z = x := fun x => by
    by_cases hx : x = Z.pt
    · exact .inl hx
    · obtain ⟨i', g, z, -, hz⟩ := d.exists_eq x trivial hx
      obtain rfl := hi i'
      exact .inr ⟨g, z, hz⟩
  have hW : ∀ x, x = W.pt ∨ ∃ (g : G) (z : _), g • e.charMap j z = x := fun x => by
    by_cases hx : x = W.pt
    · exact .inl hx
    · obtain ⟨j', g, z, -, hz⟩ := e.exists_eq x trivial hx
      obtain rfl := hj j'
      exact .inr ⟨g, z, hz⟩
  let f' : Z.space ⟶ W.space := ⟨f, fun a x => by
    rcases hZ x with rfl | ⟨b, z, rfl⟩
    · rw [Z.smul_pt, hf0, W.smul_pt]
    · rw [smul_smul, hf, hf, smul_smul, mul_assoc]⟩
  let k' : W.space ⟶ Z.space := ⟨k, fun a x => by
    rcases hW x with rfl | ⟨b, z, rfl⟩
    · rw [W.smul_pt, hk0, Z.smul_pt]
    · rw [smul_smul, hk, hk, smul_smul, mul_assoc]⟩
  refine .of_inverse (f := f') (k := k') ⟨hf0, mapsTo_of_attachment hi hα hx hy
    (fun h hh => (hg h).1 hh) hyβ hyα hf0 hf⟩ ⟨hk0, mapsTo_of_attachment hj hβ hy hx (g := g⁻¹)
      (fun h hh => (hg _).2 (by simpa [mul_assoc] using hh)) hyα (by rwa [inv_smul_smul]) hk0 hk⟩
    (fun x => ?_) fun x => ?_
  · change k (f x) = x
    rcases hZ x with rfl | ⟨b, z, rfl⟩
    · rw [hf0, hk0]
    · rw [hf, hk]
      simp
  · change f (k x) = x
    rcases hW x with rfl | ⟨b, z, rfl⟩
    · rw [hk0, hf0]
    · rw [hk, hf]
      simp

/-- The cell sum of a complex with one cell. -/
theorem HasSingleCell.cellSum_eq {Z : PointedComponentComplex X} {n : ℕ} {c : ComponentClass G X}
    (h : Z.HasSingleCell n c) {M : Type v} [AddCommGroup M] (w : ComponentClass G X → M) :
    Z.cellSum w = (-1 : ℤ) ^ n • w c := by
  obtain ⟨⟨p, hp, rfl, -⟩, h⟩ := h
  have hp' : ∀ q : Z.complex.Cells, q = p := hp
  have : Unique Z.complex.Cells := ⟨⟨p⟩, hp'⟩
  obtain ⟨z, hz⟩ := RelGCWComplex.Cells.openCell_nonempty (K := Z.complex) p
  rw [cellSum, finsum_unique, hp' default,
    ← Z.eq_cellClass hz (h z (Z.ne_pt_of_mem_openCell hz))]

variable [CompactSpace G]

/-- A pointed subcomplex with exactly one cell. -/
theorem hasSingleCell_subcomplex {Z : PointedComponentComplex X} {A : Set Z.space}
    (hA : Z.complex.IsSubcomplex A {Z.pt}) {n : ℕ} {c : ComponentClass G X}
    (h : (PointedFiniteGComplex.sub (X := Z.toPointed) hA).HasSingleCell n c.orbitType)
    (hc : ∀ z ∈ A, z ≠ Z.pt → Z.HasType z c) : (subcomplex hA).HasSingleCell n c :=
  ⟨h, fun z hz => (hasType_sub_iff hA hz).2 (hc _ z.2 fun h => hz (Subtype.ext h))⟩

/-- A quotient with exactly one cell. -/
theorem hasSingleCell_quot {Z : PointedComponentComplex X} {A : Set Z.space}
    (hA : Z.complex.IsSubcomplex A {Z.pt}) {n : ℕ} {c : ComponentClass G X}
    (h : (PointedFiniteGComplex.quot (X := Z.toPointed) hA).HasSingleCell n c.orbitType)
    (hc : ∀ z ∉ A, Z.HasType z c) : (quot hA).HasSingleCell n c := by
  refine ⟨h, fun q hq => ?_⟩
  obtain ⟨z, rfl⟩ := (Collapse.mk_or_pt q).resolve_right hq
  have hz : z ∉ A := fun h => hq (Collapse.mk_of_mem h)
  exact (hasType_quot_iff hA hz).2 (hc z hz)

/-! ### The reduced cone -/

/-- The reduced cone `(I × Z) / ({1} × Z ∪ I × {pt})` as a `π(X)`-space: the points `(t, z)` with
`z ∈ Z_α` form the subspace of `α`. -/
def coneSpace (Z : PointedComponentComplex X) : ComponentSpace X :=
  Z.toComponentSpace.collapseSpace (W := Z.toPointed.forget.cyl.space)
    Z.toPointed.isSubcomplex_coneBase.toSubMulAction Z.toPointed.isSubcomplex_coneBase.isClosed
    ⟨⟨fun z : GCyl Z.space => z.2, continuous_snd (X := I) (Y := Z.space)⟩, fun _ _ => rfl⟩
    (fun _ hw h => hw (Or.inr h)) (fun _ _ _ h => Prod.ext rfl h)

/-- **The reduced cone** of a `π(X)`-complex as a `π(X)`-complex. -/
def cone (Z : PointedComponentComplex X) : PointedComponentComplex X :=
  { Z.coneSpace with
    complex := Z.toPointed.cone.complex
    finite := Z.toPointed.cone.finite }

/-- The type of a point `(t, z)` of the cone is the type of `z`. -/
theorem hasType_cone_iff (Z : PointedComponentComplex X) {t : I} {z : Z.space}
    (h : ((t, z) : GCyl Z.space) ∉ Z.toPointed.coneBase) {c : ComponentClass G X} :
    Z.cone.HasType (Collapse.mk Z.toPointed.isSubcomplex_coneBase.toSubMulAction
      ((t, z) : GCyl Z.space)) c ↔ Z.HasType z c :=
  Z.toComponentSpace.hasType_collapseSpace_iff (W := Z.toPointed.forget.cyl.space)
    Z.toPointed.isSubcomplex_coneBase.toSubMulAction Z.toPointed.isSubcomplex_coneBase.isClosed
    ⟨⟨fun z : GCyl Z.space => z.2, continuous_snd (X := I) (Y := Z.space)⟩, fun _ _ => rfl⟩
    (fun _ hw h => hw (Or.inr h)) (fun _ _ _ h => Prod.ext rfl h) h

/-- The points of the subspaces of the cone. -/
theorem mk_mem_cone_sub_iff (Z : PointedComponentComplex X) {t : I} {z : Z.space}
    (h : ((t, z) : GCyl Z.space) ∉ Z.toPointed.coneBase) {α : OrbitComponent G X} :
    Collapse.mk Z.toPointed.isSubcomplex_coneBase.toSubMulAction ((t, z) : GCyl Z.space) ∈
      Z.cone.sub α ↔ z ∈ Z.sub α :=
  Z.toComponentSpace.mk_mem_collapseSpace_iff (W := Z.toPointed.forget.cyl.space)
    Z.toPointed.isSubcomplex_coneBase.toSubMulAction Z.toPointed.isSubcomplex_coneBase.isClosed
    ⟨⟨fun z : GCyl Z.space => z.2, continuous_snd (X := I) (Y := Z.space)⟩, fun _ _ => rfl⟩
    (fun _ hw h => hw (Or.inr h)) (fun _ _ _ h => Prod.ext rfl h) h

/-- **The reduced cone is contractible** as a `π(X)`-space. -/
theorem cone_homotopyEquivalent_point (Z : PointedComponentComplex X) {P : ComponentSpace X}
    (hP : ∀ z : P.space, z = P.pt) : HomotopyEquivalent Z.cone.toComponentSpace P := by
  let S : SubMulAction G (GCyl Z.space) := Z.toPointed.isSubcomplex_coneBase.toSubMulAction
  -- the homotopy `(s, (t, x)) ↦ (max s t, x)`
  let h : C(I × GCyl Z.space, Collapse S) :=
    ⟨fun p => Collapse.mk S (((max p.1 p.2.1, p.2.2) : I × Z.space) : GCyl Z.space),
      Collapse.continuous_mk.comp ((continuous_fst.max (continuous_snd.fst)).prodMk
        (continuous_snd.snd) : Continuous fun p : I × I × Z.space => (max p.1 p.2.1, p.2.2))⟩
  have hmem : ∀ s t x, ((t, x) : GCyl Z.space) ∈ S → ((max s t, x) : GCyl Z.space) ∈ S := by
    rintro s t x (h | h)
    · refine .inl ?_
      change max s t = 1
      rw [show t = 1 from h]
      exact max_eq_right s.2.2
    · exact .inr h
  obtain ⟨H, hH, hH'⟩ := Collapse.exists_descend h (Collapse.pt S) fun s z hz =>
    Collapse.mk_of_mem (hmem s z.1 z.2 hz)
  refine .of_contraction (Z := Z.cone.toComponentSpace) hP H (fun z => ?_) (fun z => ?_)
    (fun s g z => ?_) hH' fun s α z hz => ?_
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
  · rcases Collapse.mk_or_pt z with ⟨⟨t, x⟩, rfl⟩ | rfl
    · refine Set.mem_of_eq_of_mem (hH s _) ?_
      by_cases h1 : ((max s t, x) : GCyl Z.space) ∈ S
      · exact Set.mem_of_eq_of_mem (Collapse.mk_of_mem h1) (Z.cone.pt_mem α)
      · have h2 : ((t, x) : GCyl Z.space) ∉ S := fun h => h1 (hmem s t x h)
        exact (Z.mk_mem_cone_sub_iff h1).2 ((Z.mk_mem_cone_sub_iff h2).1 hz)
    · exact Set.mem_of_eq_of_mem (hH' s) (Z.cone.pt_mem α)

/-- If `Z` has one cell, of dimension `n` and type `c`, then its cone has a pointed subcomplex with
one cell of dimension `n` and type `c`, and the quotient by it has one cell, of dimension `n + 1`
and type `c`. -/
theorem HasSingleCell.exists_cone {Z : PointedComponentComplex X} {n : ℕ} {c : ComponentClass G X}
    (hZ : Z.HasSingleCell n c) :
    ∃ (A : Set Z.cone.space) (hA : Z.cone.complex.IsSubcomplex A {Z.cone.pt}),
      (subcomplex hA).HasSingleCell n c ∧ (quot hA).HasSingleCell (n + 1) c := by
  obtain ⟨A, hA, h1, h2⟩ := hZ.1.exists_cone
  have hc : ∀ z : Z.cone.space, z ≠ Z.cone.pt → Z.cone.HasType z c := fun q hq => by
    obtain ⟨⟨t, z⟩, rfl⟩ := (Collapse.mk_or_pt q).resolve_right hq
    have h : ((t, z) : GCyl Z.space) ∉ Z.toPointed.coneBase := fun h => hq (Collapse.mk_of_mem h)
    exact (Z.hasType_cone_iff h).2 (hZ.2 z fun h' => h (Or.inr h'))
  exact ⟨A, hA, hasSingleCell_subcomplex (Z := Z.cone) hA h1 fun z _ hz => hc z hz,
    hasSingleCell_quot (Z := Z.cone) hA h2 fun z hz => hc z fun h => hz (h ▸ hA.base_subset rfl)⟩

/-- **Removing a cell of maximal dimension**: a complex with at least one cell has a pointed
subcomplex with fewer cells such that the quotient by it has one cell. -/
theorem exists_removeCell (Z : PointedComponentComplex X) [Nonempty Z.complex.Cells] :
    ∃ (A : Set Z.space) (hA : Z.complex.IsSubcomplex A {Z.pt}) (n : ℕ) (c : ComponentClass G X),
      (quot hA).HasSingleCell n c ∧
        Nat.card (subcomplex hA).complex.Cells < Nat.card Z.complex.Cells := by
  have : Nonempty Z.toPointed.complex.Cells := inferInstanceAs (Nonempty Z.complex.Cells)
  obtain ⟨A, hA, p, hp, hlt⟩ := Z.toPointed.exists_removeCell
  have h1 := PointedFiniteGComplex.hasSingleCell_quot (X := Z.toPointed) hA p hp
  have hpt : Z.pt ∈ A := hA.base_subset rfl
  have h3 : RelGCWComplex.Cells.type (K := Z.complex) p = (Z.cellClass p).orbitType :=
    (Z.orbitType_cellClass p).symm
  refine ⟨A, hA, RelGCWComplex.Cells.dim (K := Z.complex) p, Z.cellClass p, ?_, hlt⟩
  refine hasSingleCell_quot hA (h3 ▸ h1) fun z hz => ?_
  obtain ⟨q, hq⟩ := Z.exists_mem_openCell fun h => hz (Set.mem_of_eq_of_mem h hpt)
  have h2 : q = p := (hp q).1 fun w hw hwA => hz (hA.openCell_subset ⟨w, hw, hwA⟩ hq)
  exact h2 ▸ Z.hasType_of_mem_openCell hq

end PointedComponentComplex

end TopComb
