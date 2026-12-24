module

public import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
public import TauCeti.Topology.Homotopy.Extension.CWComplex

@[expose] public section

/-!
# Attaching cells up to homotopy equivalence

If a cell is attached to a space that is homotopy equivalent to a CW complex, the result is homotopy
equivalent to a CW complex with one more cell.

* `TopComb.isPushout_of_isClosedMap`: a criterion for a square of spaces to be a pushout, in which
  the map of the attached space need not be injective.
* `TopComb.HasCWModel Z J`: the space `Z` is homotopy equivalent to a CW complex whose `m`-cells
  are in bijection with `J m`.
* `TopComb.HasCWModel.attach_disk`, `TopComb.HasCWModel.union_openCell`: the effect of attaching a
  cell.
* `TopComb.exists_homotopyEquiv_of_isPushout`: attaching along homotopic maps over a homotopy
  equivalence, in general.

The cells are attached in any order of dimensions. An attaching map is moved into the skeleton of
lower dimension by cellular approximation; this is part of
`ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction`.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Theorem 11.11, p. 187.
-/

open Set Metric Topology TauCeti CategoryTheory CategoryTheory.Limits
open scoped ContinuousMap

namespace TopComb

universe u v w

/-- **A criterion for pushouts of spaces.** Let `i : A ⟶ B` and `f : A ⟶ Y` be maps, `k : Y ⟶ Z` a
closed embedding and `Φ : B ⟶ Z` a closed map with `i ≫ Φ = f ≫ k`. If `Z` is the union of the two
images, `Φ` is injective outside of the image of `i`, and it maps no point outside of the image of
`i` to a point of `Y` or to the image of a point of `A`, then the square is a pushout. -/
theorem isPushout_of_isClosedMap {A B Y Z : TopCat.{u}} {i : A ⟶ B} {f : A ⟶ Y} {Φ : B ⟶ Z}
    {k : Y ⟶ Z} (comm : i ≫ Φ = f ≫ k) (hk : IsClosedEmbedding k) (hΦ : IsClosedMap Φ)
    (hcover : range k ∪ range Φ = univ) (hΦk : ∀ b y, Φ b = k y → b ∈ range i)
    (hΦΦ : ∀ b b', Φ b = Φ b' → b = b' ∨ b ∈ range i ∧ b' ∈ range i) : IsPushout i f Φ k := by
  have hw : ∀ a, Φ (i a) = k (f a) := fun a => ConcreteCategory.congr_hom comm a
  let q : C(Y ⊕ B, Z) := ⟨Sum.elim k Φ, by fun_prop⟩
  have hq : IsQuotientMap q := by
    refine IsClosedMap.isQuotientMap ?_ q.continuous fun z => ?_
    · exact isClosedMap_sum.mpr ⟨hk.isClosedMap, hΦ⟩
    · obtain ⟨y, rfl⟩ | ⟨b, rfl⟩ := (hcover.symm ▸ mem_univ z : z ∈ range k ∪ range Φ)
      · exact ⟨Sum.inl y, rfl⟩
      · exact ⟨Sum.inr b, rfl⟩
  have hdesc : ∀ s : PushoutCocone i f, ∃ l : Z ⟶ s.pt, Φ ≫ l = s.inl ∧ k ≫ l = s.inr := by
    intro s
    have hs : ∀ a, s.inl (i a) = s.inr (f a) := fun a => ConcreteCategory.congr_hom s.condition a
    have h₁ : ∀ b y, Φ b = k y → s.inl b = s.inr y := by
      intro b y h
      obtain ⟨a, rfl⟩ := hΦk b y h
      rw [hs, hk.injective ((hw a).symm.trans h)]
    have h₂ : ∀ b b', Φ b = Φ b' → s.inl b = s.inl b' := by
      intro b b' h
      obtain rfl | ⟨⟨a, rfl⟩, ⟨a', rfl⟩⟩ := hΦΦ b b' h
      · rfl
      · rw [hs, hs, hk.injective ((hw a).symm.trans (h.trans (hw a')))]
    let F : C(Y ⊕ B, s.pt) := ⟨Sum.elim s.inr s.inl, by fun_prop⟩
    have hF : Function.FactorsThrough F q := by
      rintro (y | b) (y' | b') h
      · exact congrArg s.inr (hk.injective h)
      · exact (h₁ b' y h.symm).symm
      · exact h₁ b y' h
      · exact h₂ b b' h
    let l : C(Z, s.pt) := hq.lift F hF
    have hl : ∀ x, l (q x) = F x := fun x => ContinuousMap.congr_fun (hq.lift_comp F hF) x
    exact ⟨TopCat.ofHom l, by ext b; exact hl (Sum.inr b), by ext y; exact hl (Sum.inl y)⟩
  choose l hl₁ hl₂ using hdesc
  refine ⟨⟨comm⟩, ⟨PushoutCocone.IsColimit.mk comm l hl₁ hl₂ fun s m h₁ h₂ => ?_⟩⟩
  ext z
  obtain ⟨y, rfl⟩ | ⟨b, rfl⟩ := (hcover.symm ▸ mem_univ z : z ∈ range k ∪ range Φ)
  · exact (ConcreteCategory.congr_hom h₂ y).trans (ConcreteCategory.congr_hom (hl₂ s) y).symm
  · exact (ConcreteCategory.congr_hom h₁ b).trans (ConcreteCategory.congr_hom (hl₁ s) b).symm

/-- `HasCWModel Z J`: the space `Z` is homotopy equivalent to a Hausdorff CW complex whose
`m`-cells are in bijection with `J m`, for each `m`. -/
def HasCWModel (Z : Type u) [TopologicalSpace Z] (J : ℕ → Type v) : Prop :=
  ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
    Nonempty (Z ≃ₕ W) ∧ ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃ J m)

namespace HasCWModel

variable {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z'] {J : ℕ → Type v}

/-- A CW complex is its own model. -/
theorem of_cwComplex [T2Space Z] [CWComplex (univ : Set Z)] :
    HasCWModel Z (RelCWComplex.cell (univ : Set Z)) :=
  ⟨Z, _, ‹_›, ‹_›, ⟨.refl Z⟩, fun _ => ⟨.refl _⟩⟩

/-- The empty space is a CW complex without cells. -/
theorem of_isEmpty [IsEmpty Z] : HasCWModel Z fun _ => PEmpty.{v + 1} :=
  have : T2Space Z := ⟨fun x => isEmptyElim x⟩
  ⟨Z, _, ‹_›, .mkFinite _ (fun _ => PEmpty) (fun _ e => e.elim) (.of_forall fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ e => e.elim) (fun _ e => e.elim) (fun _ e => e.elim)
    (fun x => x.2.elim) (fun _ e => e.elim) (by ext x; exact isEmptyElim x), ⟨.refl Z⟩,
    fun _ => ⟨⟨fun e => PEmpty.elim e, PEmpty.elim, fun e => PEmpty.elim e, fun e => e.elim⟩⟩⟩

/-- The property of having a CW model with cells `J` is invariant under homotopy equivalences and
bijections of the cells. -/
theorem congr {J' : ℕ → Type w} (h : HasCWModel Z J) (e : Z' ≃ₕ Z) (eJ : ∀ m, J m ≃ J' m) :
    HasCWModel Z' J' := by
  obtain ⟨W, _, _, _, ⟨f⟩, hJ⟩ := h
  exact ⟨W, _, ‹_›, ‹_›, ⟨e.trans f⟩, fun m => (hJ m).map (·.trans (eJ m))⟩

/-- If there are only finitely many cells, the model is a finite CW complex. -/
theorem exists_finite (h : HasCWModel Z J) [Finite (Σ m, J m)] :
    ∃ (W : Type u) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CWComplex (univ : Set W)),
      RelCWComplex.Finite (univ : Set W) ∧ Nonempty (Z ≃ₕ W) ∧
        ∀ m, Nonempty (RelCWComplex.cell (univ : Set W) m ≃ J m) := by
  obtain ⟨W, _, _, _, hZ, hJ⟩ := h
  exact ⟨W, _, ‹_›, ‹_›, RelCWComplex.finite_of_finite_cells
    (.of_equiv _ (Equiv.sigmaCongrRight fun m => (hJ m).some.symm)), hZ, hJ⟩

/-- **Attaching a cell to a model.** Let `Z` be the union of a closed subset `Y` and the image of an
`n`-dimensional disk, which is mapped such that its boundary goes to `Y` and its interior is
mapped injectively into the complement of `Y`. If `Y` is homotopy equivalent to a CW complex with
cells `J`, then `Z` is homotopy equivalent to a CW complex with cells `J` and one more cell of
dimension `n`. -/
theorem attach_disk [T2Space Z] {Y : Set Z} (hY : IsClosed Y) (h : HasCWModel Y J) {n : ℕ}
    (φ : C(TopCat.disk.{u} n, Z)) (hφY : ∀ x, φ x ∈ Y ↔ x ∈ range (TopCat.diskBoundaryInclusion n))
    (hφ : ∀ x y, φ x = φ y → φ x ∉ Y → x = y) (hcover : Y ∪ range φ = univ) :
    HasCWModel Z fun m => J m ⊕ PLift (n = m) := by
  obtain ⟨W, _, _, _, ⟨e⟩, hJ⟩ := h
  let ι : Type u := PUnit
  let d : ι → ℕ := fun _ => n
  let a : ∀ i : ι, C(TopCat.diskBoundary.{u} (d i), Y) := fun _ =>
    ⟨fun x => ⟨φ (TopCat.diskBoundaryInclusion n x), (hφY _).mpr (mem_range_self x)⟩, by fun_prop⟩
  let _ := sigmaDiskRelCWComplex.{u} d
  let S : Set (Σ i, TopCat.disk.{u} (d i)) := univ.sigma fun i => (univ : Set (TopCat.disk (d i)))
  let Φ : C(S, Z) := ⟨fun x => φ x.1.2, by
    have h : Continuous fun x : (Σ i, TopCat.disk.{u} (d i)) => φ x.2 :=
      continuous_sigma fun _ => φ.continuous
    exact h.comp continuous_subtype_val⟩
  have hcpt : ∀ i, CompactSpace (TopCat.disk.{u} (d i)) := fun i =>
    (diskHomeomorphClosedBall (d i)).symm.compactSpace
  have : CompactSpace S := isCompact_iff_compactSpace.mp (by
    change IsCompact (univ.sigma fun i => (univ : Set (TopCat.disk (d i))))
    rw [sigma_univ, preimage_univ]
    exact isCompact_univ)
  have hrange : ∀ x : S, x ∈ range (relCWBaseInclusion S) ↔
      x.1.2 ∈ range (TopCat.diskBoundaryInclusion.{u} n) := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2.2
    · intro hx
      exact ⟨⟨x.1, trivial, hx⟩, rfl⟩
  have hpo : IsPushout (relCWBaseInclusion S) (TopCat.ofHom (sigmaDiskAttachingMap a))
      (TopCat.ofHom Φ) (TopCat.ofHom ⟨((↑) : Y → Z), continuous_subtype_val⟩) := by
    refine isPushout_of_isClosedMap ?_ hY.isClosedEmbedding_subtypeVal Φ.continuous.isClosedMap ?_
      ?_ ?_
    · ext x
      obtain ⟨⟨i, s⟩, rfl⟩ := (sigmaDiskBoundaryHomeomorph d).symm.surjective x
      change φ ((sigmaDiskBoundaryHomeomorph d).symm ⟨i, s⟩ : Σ i, TopCat.disk.{u} (d i)).2 =
        (sigmaDiskAttachingMap a ((sigmaDiskBoundaryHomeomorph d).symm ⟨i, s⟩) : Z)
      rw [sigmaDiskAttachingMap_apply, coe_sigmaDiskBoundaryHomeomorph_symm_apply]
      rfl
    · refine eq_univ_of_forall fun z => ?_
      obtain hz | ⟨x, rfl⟩ := (hcover.symm ▸ mem_univ z : z ∈ Y ∪ range φ)
      · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
      · exact Or.inr ⟨⟨⟨PUnit.unit, x⟩, trivial, trivial⟩, rfl⟩
    · intro b y hb
      exact (hrange b).mpr ((hφY _).mp (by rw [show φ b.1.2 = y from hb]; exact y.2))
    · intro b b' hb
      have hb' : φ b.1.2 = φ b'.1.2 := hb
      by_cases hbY : φ b.1.2 ∈ Y
      · exact Or.inr ⟨(hrange b).mpr ((hφY _).mp hbY),
          (hrange b').mpr ((hφY _).mp (hb' ▸ hbY))⟩
      · exact Or.inl (Subtype.ext (Sigma.ext rfl (heq_of_eq (hφ _ _ hb' hbY))))
  obtain ⟨b, hb, -, E, -⟩ := e.symm.exists_homotopyEquiv_sigmaDiskAdjunction a
  let _ := sigmaDiskAdjunctionCWComplex d b hb
  let iso := (IsPushout.of_hasPushout (relCWBaseInclusion S)
    (TopCat.ofHom (sigmaDiskAttachingMap a))).isoIsPushout _ _ hpo
  refine ⟨_, _, inferInstance, sigmaDiskAdjunctionCWComplex d b hb,
    ⟨(E.trans (TopCat.homeoOfIso iso).toHomotopyEquiv).symm⟩, fun m => ?_⟩
  exact ⟨(sigmaDiskAdjunctionCWComplexCellEquiv d b hb m).trans (Equiv.sumCongr (hJ m).some
    ⟨fun i => ⟨i.2⟩, fun h => ⟨PUnit.unit, h.down⟩, fun _ => rfl, fun _ => rfl⟩)⟩

open RelCWComplex in
/-- **Attaching a cell of a complex to a model.** Let `Y` be a closed subset that contains the
boundary of a cell `e` of a CW complex and is disjoint from the open cell. If `Y` is homotopy
equivalent to a CW complex with cells `J`, then the union of `Y` and the open cell is homotopy
equivalent to a CW complex with cells `J` and one more cell of the dimension of `e`. -/
theorem union_openCell {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X}
    [RelCWComplex C D] {Y : Set X} (hY : IsClosed Y) (h : HasCWModel Y J) {n : ℕ} (e : cell C n)
    (hfY : cellFrontier n e ⊆ Y) (hd : Disjoint Y (openCell n e)) :
    HasCWModel ↥(Y ∪ openCell n e) fun m => J m ⊕ PLift (n = m) := by
  let Z : Set X := Y ∪ openCell n e
  have hYe : ∀ x : closedBall (0 : Fin n → ℝ) 1, map n e x ∈ Z := fun x => by
    have hx : map n e x ∈ closedCell n e := mem_image_of_mem _ x.2
    rw [← cellFrontier_union_openCell_eq_closedCell] at hx
    exact hx.imp (@hfY _) id
  let φ : C(TopCat.disk.{u} n, Z) := ⟨fun x => ⟨map n e (diskHomeomorphClosedBall n x), hYe _⟩,
    ((continuousOn n e).domRestrict.comp (diskHomeomorphClosedBall n).continuous).subtype_mk _⟩
  have hball : ∀ x : TopCat.disk.{u} n, (φ x : X) ∉ Y →
      (diskHomeomorphClosedBall n x : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := fun x hx => by
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne
      (mem_closedBall_zero_iff.mp (diskHomeomorphClosedBall n x).2) fun h => hx ?_)
    exact hfY (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h))
  let Y' : Set Z := Subtype.val ⁻¹' Y
  let eY : Y' ≃ₜ Y :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨⟨y, Or.inl y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine attach_disk (Y := Y') (hY.preimage continuous_subtype_val)
    (h.congr eY.toHomotopyEquiv fun _ => .refl _) φ (fun x => ?_) (fun x y hxy hx => ?_)
    (eq_univ_of_forall fun z => ?_)
  · rw [← norm_diskHomeomorphClosedBall_eq_one_iff]
    constructor
    · intro hx
      by_contra h
      refine hd.le_bot ⟨hx, mem_image_of_mem _ (mem_ball_zero_iff.mpr (lt_of_le_of_ne ?_ h))⟩
      exact mem_closedBall_zero_iff.mp (diskHomeomorphClosedBall n x).2
    · exact fun h => hfY (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h))
  · refine (diskHomeomorphClosedBall n).injective (Subtype.ext ?_)
    refine (map n e).injOn (by rw [source_eq]; exact hball x hx) ?_ (congrArg Subtype.val hxy)
    rw [source_eq]
    exact hball y (hxy ▸ hx)
  · obtain ⟨z, hz | ⟨x, hx, rfl⟩⟩ := z
    · exact Or.inl hz
    · refine Or.inr ⟨(diskHomeomorphClosedBall n).symm ⟨x, ball_subset_closedBall hx⟩, ?_⟩
      exact Subtype.ext (congrArg (fun z : closedBall (0 : Fin n → ℝ) 1 => map n e z)
        ((diskHomeomorphClosedBall n).apply_symm_apply _))

end HasCWModel

/-! ### Attaching along homotopic maps -/

/-- **Attaching over a homotopy equivalence.** Let `i : A ⟶ B` be an embedding whose image has the
homotopy extension property, let `e : X₁ ≃ₕ X₂`, and let `f₁ : A ⟶ X₁` and `f₂ : A ⟶ X₂` be maps
such that `e ∘ f₁` is homotopic to `f₂`. Then there is a homotopy equivalence of the spaces
`X₁ ∪ B` and `X₂ ∪ B` obtained by attaching `B` along `f₁` and `f₂`, which is equal to `e` on `X₁`.
-/
theorem exists_homotopyEquiv_of_isPushout {A B X₁ X₂ P₁ P₂ : TopCat.{u}} {i : A ⟶ B}
    {f₁ : A ⟶ X₁} {f₂ : A ⟶ X₂} {j₁ : B ⟶ P₁} {k₁ : X₁ ⟶ P₁} {j₂ : B ⟶ P₂} {k₂ : X₂ ⟶ P₂}
    (h₁ : IsPushout i f₁ j₁ k₁) (h₂ : IsPushout i f₂ j₂ k₂) (hi : IsEmbedding i)
    (hA : HasHomotopyExtensionProperty (range i)) (e : X₁ ≃ₕ X₂)
    (hf : (e.toFun.comp f₁.hom).Homotopic f₂.hom) :
    ∃ E : P₁ ≃ₕ P₂, ∀ x, E (k₁ x) = k₂ (e x) := by
  let f : X₁ ⟶ X₂ := TopCat.ofHom e.toFun
  have h₃ := IsPushout.of_hasPushout i (f₁ ≫ f)
  let F : P₁ ⟶ pushout i (f₁ ≫ f) := h₁.desc (pushout.inl _ _) (f ≫ pushout.inr _ _) (by
    simpa [Category.assoc] using h₃.w)
  obtain ⟨G, -, hFG, hGF⟩ := h₁.exists_homotopic_id_of_homotopic_id h₃ hi hA rfl
    (g := TopCat.ofHom e.invFun) (by simpa [f] using e.left_inv) (by simpa [f] using e.right_inv)
    (F := F) (h₁.inl_desc _ _ _) (h₁.inr_desc _ _ _)
  obtain ⟨φ, ψ, hφ, -, hφψ, hψφ⟩ := h₃.exists_homotopicRel_id_of_homotopy h₂ hi hA
    (show (f₁ ≫ f).hom.Homotopy f₂.hom from hf.some)
  refine ⟨ContinuousMap.HomotopyEquiv.trans ⟨F.hom, G.hom, hFG, hGF⟩
    ⟨φ.hom, ψ.hom, hφψ.homotopic, hψφ.homotopic⟩, fun x => ?_⟩
  have hF : F (k₁ x) = (pushout.inr i (f₁ ≫ f)) (e x) :=
    ConcreteCategory.congr_hom (h₁.inr_desc _ _ _) x
  exact (congrArg φ hF).trans (ConcreteCategory.congr_hom hφ (e x))

/-- **Attaching over a homotopy equivalence, the strict case.** In the situation of
`exists_homotopyEquiv_of_isPushout` suppose that `e ∘ f₁ = f₂`. Then the map from `X₁ ∪ B` to
`X₂ ∪ B` that is `e` on `X₁` and the identity on `B` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_of_isPushout_of_eq {A B X₁ X₂ P₁ P₂ : TopCat.{u}} {i : A ⟶ B}
    {f₁ : A ⟶ X₁} {f₂ : A ⟶ X₂} {j₁ : B ⟶ P₁} {k₁ : X₁ ⟶ P₁} {j₂ : B ⟶ P₂} {k₂ : X₂ ⟶ P₂}
    (h₁ : IsPushout i f₁ j₁ k₁) (h₂ : IsPushout i f₂ j₂ k₂) (hi : IsEmbedding i)
    (hA : HasHomotopyExtensionProperty (range i)) (e : X₁ ≃ₕ X₂) (hf : ∀ a, e (f₁ a) = f₂ a) :
    ∃ E : P₁ ≃ₕ P₂, (∀ x, E (k₁ x) = k₂ (e x)) ∧ ∀ b, E (j₁ b) = j₂ b := by
  let f : X₁ ⟶ X₂ := TopCat.ofHom e.toFun
  obtain rfl : f₁ ≫ f = f₂ := by
    ext a
    exact hf a
  let F : P₁ ⟶ P₂ := h₁.desc j₂ (f ≫ k₂) (by simpa [Category.assoc] using h₂.w)
  obtain ⟨G, -, hFG, hGF⟩ := h₁.exists_homotopic_id_of_homotopic_id h₂ hi hA rfl
    (g := TopCat.ofHom e.invFun) (by simpa [f] using e.left_inv) (by simpa [f] using e.right_inv)
    (F := F) (h₁.inl_desc _ _ _) (h₁.inr_desc _ _ _)
  exact ⟨⟨F.hom, G.hom, hFG, hGF⟩, fun x => ConcreteCategory.congr_hom (h₁.inr_desc _ _ _) x,
    fun b => ConcreteCategory.congr_hom (h₁.inl_desc _ _ _) b⟩

/-- The boundary sphere of a disk has the homotopy extension property. -/
theorem hasHomotopyExtensionProperty_range_diskBoundaryInclusion (n : ℕ) :
    HasHomotopyExtensionProperty (range (TopCat.diskBoundaryInclusion.{u} n)) := by
  let _ := diskRelCWComplex.{u} n
  have h := (hasHomotopyExtensionProperty_base
    (C := (univ : Set (TopCat.disk.{u} n)))).image (Homeomorph.Set.univ _)
  convert h using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, trivial⟩, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => hyx ▸ hy⟩

end TopComb
