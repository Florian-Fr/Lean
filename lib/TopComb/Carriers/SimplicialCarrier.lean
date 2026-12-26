module

public import TopComb.Carriers.CellCarrier
public import TopComb.Connectivity.Bridge
public import TopComb.Connectivity.Polyhedron
public import TopComb.Homotopy.RelativeExtension
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton

/-!
# The carrier lemma for simplicial complexes

Let `K` be a simplicial complex and `T` a space. A *carrier* from `K` to `T` assigns to every face
`σ` a subset `Φ σ` of `T` such that `Φ σ ⊆ Φ τ` for `σ ⊆ τ`; it is an order-preserving map
`Φ : Face K →o Set T`. A map `f : |K| → T` is *carried* by `Φ` if it maps every closed simplex `σ`
into `Φ σ` (`TopComb.Carriers.Carries`, `TopComb.Carriers.carries_iff_faceInclusion`).

**The carrier lemma** (Lemma 10.1 of A. Björner, *Topological methods*) says for a carrier with
sufficiently connected values that carried maps exist and are homotopic through carried maps. The
complex `K` can be infinite, not locally finite, and of infinite dimension; `|K|` has the weak
topology.

* `TopComb.Carriers.homotopic_skeleton_of_carries`,
  `TopComb.Carriers.exists_carries_skeleton`: if `Φ σ` is `min (k, dim σ)`-connected for all `σ`,
  then two carried maps on the `k`-skeleton are homotopic, and there is a carried map on the
  `(k + 1)`-skeleton.
* `TopComb.Carriers.homotopic_of_carries`, `TopComb.Carriers.exists_carries`: if `Φ σ` is
  `dim σ`-connected for all `σ`, then two carried maps on `|K|` are homotopic, and there is a
  carried map on `|K|`. This applies to carriers with contractible values
  (`TopComb.Carriers.homotopic_of_carries_of_contractibleSpace`,
  `TopComb.Carriers.exists_carries_of_contractibleSpace`).
* `TopComb.Carriers.exists_extension_carries`, `TopComb.Carriers.exists_homotopy_carries`: the
  relative forms, for maps and homotopies that are given on the polyhedron of a subcomplex. Only the
  faces outside the subcomplex need a condition, and the conditions are the weakest ones that the
  proof needs: `Φ σ` is `(dim σ - 1)`-connected for the existence, and `dim σ`-connected for the
  homotopy.

Homotopies are always through carried maps. The proof is the carrier lemma for relative CW complexes
(`TopComb.Carriers.CellCarrier`), applied to the CW structure `realizationCWComplex` whose open
cells are the open simplices.

## Related statements

* `TopComb.GIndex.exists_equivariant_carrier` is the existence statement for equivariant maps on a
  finite complex on which a group acts without fixed faces.
* `TopComb.HomotopyExtension.exists_extension_of_isConnBelow` is the relative existence statement
  for the constant carrier.
* `TopComb.Nerve.homotopic_of_forall_support_subset` is the uniqueness for maps into a simplicial
  complex and the carrier with values in the closed simplices; there the homotopy is linear.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, 1819–1872,
  Lemma 10.1.
* A. T. Lundell, S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold, 1969.
* J. W. Walker, *Homotopy type and Euler characteristic of partially ordered sets*, European J.
  Combin. 2 (1981), 373–384.
-/

@[expose] public section

noncomputable section

open Metric Set Topology AbstractSimplicialComplex TauCeti.SetLike TopologicalSpace
open scoped ContinuousMap

namespace TopComb.Carriers

variable {ι : Type*} {K L : AbstractSimplicialComplex ι} {T : Type*} [TopologicalSpace T]

/-! ### Carried maps -/

/-- A map `f : |K| → T` is carried by `Φ` if `f x ∈ Φ σ` for the points `x` of the open simplex `σ`.
As `Φ` is monotone, `f` then maps the closed simplex `σ` into `Φ σ`; see
`TopComb.Carriers.carries_iff_faceInclusion`. -/
def Carries (Φ : Face K →o Set T) (f : K.Realization → T) : Prop :=
  ∀ x, f x ∈ Φ (carrier K x)

omit [TopologicalSpace T] in
/-- A carried map maps the points with support in `σ` into `Φ σ`. -/
theorem Carries.mem {Φ : Face K →o Set T} {f : K.Realization → T} (hf : Carries Φ f) {σ : Face K}
    {x : K.Realization} (hx : x.1.support ⊆ σ.1) : f x ∈ Φ σ :=
  Φ.monotone (show (carrier K x).1 ⊆ σ.1 by rwa [carrier_val]) (hf x)

omit [TopologicalSpace T] in
/-- A map is carried by `Φ` if and only if it maps every closed simplex `σ` into `Φ σ`. -/
theorem carries_iff_faceInclusion {Φ : Face K →o Set T} {f : K.Realization → T} :
    Carries Φ f ↔ ∀ (σ : Face K) (x : StandardSimplex σ.1), f (faceInclusion K σ x) ∈ Φ σ := by
  refine ⟨fun hf σ x => hf.mem ?_, fun hf x => ?_⟩
  · rw [faceInclusion_val]
    exact StandardSimplex.support_subset x
  · have hx : faceInclusion K (carrier K x) ⟨x.1, mem_convexHull_carrier K x⟩ = x :=
      Subtype.ext (faceInclusion_val _ _ _)
    have h := hf (carrier K x) ⟨x.1, mem_convexHull_carrier K x⟩
    rwa [hx] at h

/-- The restriction of a carrier to a subcomplex. -/
def restrict (h : L ≤ K) (Φ : Face K →o Set T) : Face L →o Set T where
  toFun σ := Φ ⟨σ.1, h σ.2⟩
  monotone' _ _ hστ := Φ.monotone hστ

omit [TopologicalSpace T] in
@[simp]
theorem restrict_apply (h : L ≤ K) (Φ : Face K →o Set T) (σ : Face L) :
    restrict h Φ σ = Φ ⟨σ.1, h σ.2⟩ :=
  rfl

/-! ### Null-homotopic maps of spheres -/

/-- Every map from the unit sphere of `Fin m → ℝ`, a sphere of dimension `m - 1`, to an
`(n - 1)`-connected space is null-homotopic if `m ≤ n`. -/
theorem nullhomotopic_of_isConnBelow {Y : Type*} [TopologicalSpace Y] {m n : ℕ}
    (hY : IsConnBelow n Y) (hm : m ≤ n) (g : C(sphere (0 : Fin m → ℝ) 1, Y)) :
    g.Nullhomotopic := by
  obtain ⟨ψ, hψ⟩ := CellAction.exists_extension_of_isConnBelow hY hm g
  exact (ContinuousMap.nullhomotopic_iff_exists_extension_closedBall g).2
    ⟨ψ.comp ⟨Subtype.val, continuous_subtype_val⟩, fun y => hψ y.1 y.2⟩

/-! ### The relative carrier lemma -/

section Relative

attribute [local instance] realizationCWComplex

/-- The face of `K` that corresponds to a cell of `|K|` relative to the polyhedron of `P`. -/
private def cellFace [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) (n : ℕ)
    (j : @RelCWComplex.cell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n) : Face K :=
  (realizationCellEquiv K n
    ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv n j).1).1

variable [LinearOrder ι] {P : PreAbstractSimplicialComplex ι}

private theorem cellFace_spec {n : ℕ} (j : @RelCWComplex.cell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n) :
    (cellFace K P n j).1 ∉ P ∧ (cellFace K P n j).1.card = n + 1 :=
  ⟨((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv n j).2,
    (realizationCellEquiv K n
      ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv n j).1).2⟩

private theorem exists_cellFace_eq (σ : Face K) (hσ : σ.1 ∉ P) :
    ∃ n, ∃ j, cellFace K P n j = σ := by
  have hcard : σ.1.card = σ.1.card - 1 + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem σ.2))).symm
  let c : RealizationCell K (σ.1.card - 1) := ⟨σ, hcard⟩
  have hc : realizationCellEquiv K _ ((realizationCellEquiv K _).symm c) = c :=
    Equiv.apply_symm_apply _ _
  refine ⟨_, ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv _).symm
    ⟨(realizationCellEquiv K _).symm c, ?_⟩, ?_⟩
  · change (realizationCellEquiv K _ ((realizationCellEquiv K _).symm c)).1.1 ∉ P
    rw [hc]
    exact hσ
  · rw [cellFace, Equiv.apply_symm_apply, hc]

private theorem mem_openCell_iff {n : ℕ} (j : @RelCWComplex.cell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n) {x : K.Realization} :
    x ∈ @RelCWComplex.openCell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n j ↔
      x.1.support = (cellFace K P n j).1 := by
  rw [RelCWComplex.Subcomplex.openCell_relCWComplex]
  have h := openCell_realizationCellEquiv_symm K (realizationCellEquiv K n
    ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv n j).1)
  rw [Equiv.symm_apply_apply] at h
  exact Set.ext_iff.1 h x

private theorem mem_cellFrontier_iff {n : ℕ}
    (j : @RelCWComplex.cell _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n) {x : K.Realization} :
    x ∈ @RelCWComplex.cellFrontier _ _ (univ : Set K.Realization) _
      (HomotopyExtension.supportSubcomplex K P).relCWComplex n j ↔
      x.1.support ⊂ (cellFace K P n j).1 := by
  rw [RelCWComplex.Subcomplex.cellFrontier_relCWComplex]
  have h := cellFrontier_realizationCellEquiv_symm K (realizationCellEquiv K n
    ((HomotopyExtension.supportSubcomplex K P).relCWComplexCellEquiv n j).1)
  rw [Equiv.symm_apply_apply] at h
  exact Set.ext_iff.1 h x

omit [TopologicalSpace T] in
private theorem cellFace_mono (Φ : Face K →o Set T) :
    letI := (HomotopyExtension.supportSubcomplex K P).relCWComplex
    ∀ m n (i : RelCWComplex.cell (univ : Set K.Realization) m)
      (j : RelCWComplex.cell (univ : Set K.Realization) n),
      (RelCWComplex.openCell m i ∩ RelCWComplex.cellFrontier n j).Nonempty →
        Φ (cellFace K P m i) ⊆ Φ (cellFace K P n j) := by
  rintro m n i j ⟨x, hx, hx'⟩
  rw [mem_openCell_iff] at hx
  rw [mem_cellFrontier_iff] at hx'
  exact Φ.monotone (show (_ : Finset ι) ⊆ _ from hx ▸ hx'.1)

end Relative

variable (P : PreAbstractSimplicialComplex ι) (Φ : Face K →o Set T)

/-- **The relative carrier lemma, existence.** Let `P` be a subcomplex of `K`, given as a
precomplex, and let `Φ` be a carrier from `K` to `T` such that `Φ σ` is `(dim σ - 1)`-connected for
every face `σ` that is no face of `P`. Then every carried map on the polyhedron of `P` in `|K|`
extends to a carried map on `|K|`. -/
theorem exists_extension_carries
    (hΦ : ∀ σ : Face K, σ.1 ∉ P → IsConnBelow (σ.1.card - 1) (Φ σ))
    (f : C(poly K P, T)) (hf : ∀ x, f x ∈ Φ (carrier K x.1)) :
    ∃ F : C(K.Realization, T), (∀ x : poly K P, F x = f x) ∧ Carries Φ F := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex K
  let E : Set K.Realization := (HomotopyExtension.supportSubcomplex K P :
    Topology.CWComplex.Subcomplex (univ : Set K.Realization))
  let _ : RelCWComplex (univ : Set K.Realization) E :=
    (HomotopyExtension.supportSubcomplex K P).relCWComplex
  obtain ⟨F, hF, hFΦ⟩ := exists_extension_of_cellCarrier (C := (univ : Set K.Realization))
    (D := E) (Φ := fun n j => Φ (cellFace K P n j))
    (cellFace_mono Φ)
    (fun n j g => by
      obtain ⟨h1, h2⟩ := cellFace_spec j
      exact nullhomotopic_of_isConnBelow (hΦ _ h1) (by omega) g)
    f (fun n j x hx => by
      rw [mem_cellFrontier_iff] at hx
      exact Φ.monotone (show (carrier K x.1).1 ⊆ _ by rw [carrier_val]; exact hx.1) (hf x))
  refine ⟨F.comp ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩, fun x => hF x, fun x => ?_⟩
  by_cases hx : x.1.support ∈ P
  · exact (hF ⟨x, hx⟩).symm ▸ hf ⟨x, hx⟩
  · obtain ⟨n, j, hj⟩ := exists_cellFace_eq (P := P) (carrier K x) (by rwa [carrier_val])
    have h := hFΦ n j ⟨x, mem_univ x⟩ (by rw [mem_openCell_iff, hj, carrier_val])
    beta_reduce at h
    rwa [hj] at h

/-- **The relative carrier lemma, homotopies.** Let `P` be a subcomplex of `K`, given as a
precomplex, and let `Φ` be a carrier from `K` to `T` such that `Φ σ` is `dim σ`-connected for every
face `σ` that is no face of `P`. Let `f₀` and `f₁` be carried maps on `|K|`. Then every homotopy
through carried maps between their restrictions to the polyhedron of `P` extends to a homotopy from
`f₀` to `f₁` through carried maps. -/
theorem exists_homotopy_carries
    (hΦ : ∀ σ : Face K, σ.1 ∉ P → IsConnBelow σ.1.card (Φ σ))
    {f₀ f₁ : C(K.Realization, T)} (hf₀ : Carries Φ f₀) (hf₁ : Carries Φ f₁)
    (h : C(unitInterval × poly K P, T)) (h₀ : ∀ x, h (0, x) = f₀ x) (h₁ : ∀ x, h (1, x) = f₁ x)
    (hh : ∀ t x, h (t, x) ∈ Φ (carrier K x.1)) :
    ∃ H : f₀.Homotopy f₁, (∀ t (x : poly K P), H (t, x) = h (t, x)) ∧
      ∀ t, Carries Φ fun x => H (t, x) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let _ := realizationCWComplex K
  let E : Set K.Realization := (HomotopyExtension.supportSubcomplex K P :
    Topology.CWComplex.Subcomplex (univ : Set K.Realization))
  let _ : RelCWComplex (univ : Set K.Realization) E :=
    (HomotopyExtension.supportSubcomplex K P).relCWComplex
  let v : C((univ : Set K.Realization), K.Realization) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcell : ∀ f : K.Realization → T, Carries Φ f →
      CellCarries (C := (univ : Set K.Realization)) (D := E)
        (fun n j => Φ (cellFace K P n j)) fun x : (univ : Set K.Realization) => f x := by
    intro f hf n j x hx
    rw [mem_openCell_iff] at hx
    exact hf.mem hx.le
  obtain ⟨H, hH, hHΦ⟩ := exists_homotopy_of_cellCarrier (C := (univ : Set K.Realization))
    (D := E) (Φ := fun n j => Φ (cellFace K P n j))
    (cellFace_mono Φ)
    (fun n j g => by
      obtain ⟨h1, h2⟩ := cellFace_spec j
      exact nullhomotopic_of_isConnBelow (hΦ _ h1) (by omega) g)
    (f₀ := f₀.comp v) (f₁ := f₁.comp v) (hcell f₀ hf₀) (hcell f₁ hf₁) h h₀ h₁
    (fun t n j x hx => by
      rw [mem_cellFrontier_iff] at hx
      exact Φ.monotone (show (carrier K x.1).1 ⊆ _ by rw [carrier_val]; exact hx.1) (hh t x))
  refine ⟨{ toFun := fun p => H (p.1, ⟨p.2, mem_univ _⟩)
            continuous_toFun := H.continuous.comp (by fun_prop)
            map_zero_left := fun x => H.map_zero_left _
            map_one_left := fun x => H.map_one_left _ }, fun t x => hH t x, fun t x => ?_⟩
  by_cases hx : x.1.support ∈ P
  · have h' := hh t ⟨x, hx⟩
    have h'' : H (t, ⟨x, mem_univ x⟩) = h (t, ⟨x, hx⟩) := hH t ⟨x, hx⟩
    exact mem_of_eq_of_mem h'' h'
  · obtain ⟨n, j, hj⟩ := exists_cellFace_eq (P := P) (carrier K x) (by rwa [carrier_val])
    have h := hHΦ t n j ⟨x, mem_univ x⟩ (by rw [mem_openCell_iff, hj, carrier_val])
    beta_reduce at h
    rwa [hj] at h

/-- **Homotopies relative to a subcomplex.** Let `Φ` be a carrier from `K` to `T` such that `Φ σ` is
`dim σ`-connected for every face `σ` that is no face of `P`. Two carried maps that agree on the
polyhedron of `P` are homotopic through carried maps, relative to this polyhedron. -/
theorem exists_homotopyRel_carries
    (hΦ : ∀ σ : Face K, σ.1 ∉ P → IsConnBelow σ.1.card (Φ σ))
    {f₀ f₁ : C(K.Realization, T)} (hf₀ : Carries Φ f₀) (hf₁ : Carries Φ f₁)
    (hP : EqOn f₀ f₁ (poly K P)) :
    ∃ H : f₀.HomotopyRel f₁ (poly K P), ∀ t, Carries Φ fun x => H (t, x) := by
  obtain ⟨H, hH, hHΦ⟩ := exists_homotopy_carries P Φ hΦ hf₀ hf₁
    ⟨fun p => f₀ p.2, by fun_prop⟩ (fun _ => rfl) (fun x => hP x.2) fun _ x => hf₀ x
  exact ⟨⟨H, fun t x hx => hH t ⟨x, hx⟩⟩, hHΦ⟩

variable {Φ}

/-! ### The absolute carrier lemma -/

/-- **The carrier lemma, existence.** Let `Φ` be a carrier from `K` to `T` such that `Φ σ` is
`(dim σ - 1)`-connected for every face `σ`. Then there is a carried map `|K| → T`. -/
theorem exists_carries (hΦ : ∀ σ : Face K, IsConnBelow (σ.1.card - 1) (Φ σ)) :
    ∃ F : C(K.Realization, T), Carries Φ F := by
  have hE : IsEmpty (poly K ⊥) := ⟨fun x => x.2⟩
  obtain ⟨F, -, hF⟩ := exists_extension_carries ⊥ Φ (fun σ _ => hΦ σ)
    ⟨fun x => hE.elim x, continuous_of_const fun x => hE.elim x⟩ fun x => hE.elim x
  exact ⟨F, hF⟩

/-- **The carrier lemma, homotopies.** Let `Φ` be a carrier from `K` to `T` such that `Φ σ` is
`dim σ`-connected for every face `σ`. Then any two carried maps `|K| → T` are homotopic through
carried maps. -/
theorem exists_homotopy_of_carries (hΦ : ∀ σ : Face K, IsConnBelow σ.1.card (Φ σ))
    {f₀ f₁ : C(K.Realization, T)} (hf₀ : Carries Φ f₀) (hf₁ : Carries Φ f₁) :
    ∃ H : f₀.Homotopy f₁, ∀ t, Carries Φ fun x => H (t, x) := by
  obtain ⟨H, hH⟩ := exists_homotopyRel_carries ⊥ Φ (fun σ _ => hΦ σ) hf₀ hf₁
    fun x hx => (show False from hx).elim
  exact ⟨H.toHomotopy, hH⟩

/-- Two maps that are carried by a carrier `Φ` such that `Φ σ` is `dim σ`-connected for every face
`σ` are homotopic. -/
theorem homotopic_of_carries (hΦ : ∀ σ : Face K, IsConnBelow σ.1.card (Φ σ))
    {f₀ f₁ : C(K.Realization, T)} (hf₀ : Carries Φ f₀) (hf₁ : Carries Φ f₁) : f₀.Homotopic f₁ :=
  ⟨(exists_homotopy_of_carries hΦ hf₀ hf₁).choose⟩

/-- **The carrier lemma for contractible values, existence** (Lemma 10.1 of A. Björner, *Topological
methods*, for `k = ∞`). For a carrier with contractible values there is a carried map `|K| → T`. -/
theorem exists_carries_of_contractibleSpace (hΦ : ∀ σ : Face K, ContractibleSpace (Φ σ)) :
    ∃ F : C(K.Realization, T), Carries Φ F :=
  exists_carries fun σ => have := hΦ σ; IsConnBelow.of_contractibleSpace _

/-- **The carrier lemma for contractible values, homotopies** (Lemma 10.1 of A. Björner,
*Topological methods*, for `k = ∞`). Two maps `|K| → T` that are carried by the same carrier with
contractible values are homotopic. -/
theorem homotopic_of_carries_of_contractibleSpace (hΦ : ∀ σ : Face K, ContractibleSpace (Φ σ))
    {f₀ f₁ : C(K.Realization, T)} (hf₀ : Carries Φ f₀) (hf₁ : Carries Φ f₁) : f₀.Homotopic f₁ :=
  homotopic_of_carries (fun σ => have := hΦ σ; IsConnBelow.of_contractibleSpace _) hf₀ hf₁

/-! ### The truncated carrier lemma -/

/-- **The carrier lemma, homotopies on the `k`-skeleton** (Lemma 10.1 (i) of A. Björner,
*Topological methods*). Let `Φ` be a carrier from `K` to `T` such that `Φ σ` is
`min (k, dim σ)`-connected for every face `σ`. Two carried maps on the `k`-skeleton of `K` are
homotopic through carried maps. -/
theorem homotopic_skeleton_of_carries {k : ℕ}
    (hΦ : ∀ σ : Face K, IsNConnected (min k (σ.1.card - 1)) (Φ σ))
    {f₀ f₁ : C((K.skeleton k).Realization, T)}
    (hf₀ : Carries (restrict (K.skeleton_le k) Φ) f₀)
    (hf₁ : Carries (restrict (K.skeleton_le k) Φ) f₁) :
    ∃ H : f₀.Homotopy f₁, ∀ t, Carries (restrict (K.skeleton_le k) Φ) fun x => H (t, x) := by
  refine exists_homotopy_of_carries (fun σ => ?_) hf₀ hf₁
  have h1 := (mem_skeleton.1 σ.2).2
  have h2 := Finset.card_pos.2 (K.isRelLowerSet_faces.prop_of_mem (mem_skeleton.1 σ.2).1)
  exact (isConnBelow_succ_iff_isNConnected'.2 (hΦ ⟨σ.1, K.skeleton_le k σ.2⟩)).mono
    (show σ.1.card ≤ min k (σ.1.card - 1) + 1 by omega)

/-- **The carrier lemma, existence on the `(k + 1)`-skeleton** (Lemma 10.1 (ii) of A. Björner,
*Topological methods*). Let `Φ` be a carrier from `K` to `T` such that `Φ σ` is
`min (k, dim σ)`-connected for every face `σ`. Then there is a carried map on the `(k + 1)`-skeleton
of `K`. -/
theorem exists_carries_skeleton {k : ℕ}
    (hΦ : ∀ σ : Face K, IsNConnected (min k (σ.1.card - 1)) (Φ σ)) :
    ∃ F : C((K.skeleton (k + 1)).Realization, T),
      Carries (restrict (K.skeleton_le (k + 1)) Φ) F := by
  refine exists_carries fun σ => ?_
  have h1 := (mem_skeleton.1 σ.2).2
  exact (isConnBelow_succ_iff_isNConnected'.2 (hΦ ⟨σ.1, K.skeleton_le (k + 1) σ.2⟩)).mono
    (show σ.1.card - 1 ≤ min k (σ.1.card - 1) + 1 by omega)

end TopComb.Carriers
