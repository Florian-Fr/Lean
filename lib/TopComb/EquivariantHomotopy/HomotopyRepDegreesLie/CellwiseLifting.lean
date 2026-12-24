module

public import TopComb.EquivariantHomotopy.SuspensionLie.StrataLifts
public import TopComb.GCW.Colimit

/-!
# Homotopy extension and lifting over the cells of a complex of a larger group

Let `Γ` be a compact group, `X` a `Γ`-complex and `φ : L → Γ` a homomorphism, by which the group `L`
acts on `X`. For infinite `Γ` the cells `Γ/Λ × Dⁿ` need not be cells for the group `L`, but they are
compact `L`-spaces, and `L`-homotopies and lifts can be constructed one cell after the other.

* `TopComb.OrbitCell φ Λ n`: the space `Γ/Λ × Dⁿ` with the action of `L`;
* `TopComb.HasExtensionLifting.trans`: the homotopy extension and lifting property (T. tom Dieck,
  *Transformation Groups*, II (2.5)) for successive pairs;
* `TopComb.GCellAttachment.hasExtensionLifting`: the property for the attachment of `Γ`-cells,
  relative to a closed subspace;
* `TopComb.RelGCWComplex.hasExtensionLifting_of_cells`: the property for closed `L`-invariant
  subspaces `D ⊆ C` of a finite dimensional `Γ`-complex, if it holds for the preimages of `C` and
  `D` in all cells.
-/

@[expose] public section

noncomputable section

open Set Topology MulAction

local notation "I" => unitInterval

namespace TopComb

universe u v

/-! ### Successive pairs -/

section Trans

variable {G X Y Z : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
  [TopologicalSpace Z] [MulAction G Y] [MulAction G Z] {f : C(Y, Z)}

/-- The homotopy extension and lifting property holds for the pair `(C, C)`, for each map with
equivariant homotopies. -/
theorem HasExtensionLifting.refl (C : Set X) : HasExtensionLifting G C C f := by
  intro h hh hhG κ hκ hκG hfκ
  have he : ({0} ×ˢ C ∪ univ ×ˢ C : Set (I × X)) = univ ×ˢ C := by
    rw [← union_prod, union_univ]
  exact ⟨h, κ, he ▸ hh, fun g t x hx => hhG g t x (.inr ⟨mem_univ _, hx⟩), fun _ _ => rfl, hκ,
    hκG, fun _ _ => rfl, hfκ⟩

/-- **Successive pairs** `A ⊆ B ⊆ C`. -/
theorem HasExtensionLifting.trans {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (hB : IsClosed B)
    (hC : IsClosed C) (hBG : ∀ (g : G), ∀ x ∈ B, g • x ∈ B)
    (h₁ : HasExtensionLifting G B A f) (h₂ : HasExtensionLifting G C B f) :
    HasExtensionLifting G C A f := by
  classical
  intro h hh hhG κ hκ hκG hfκ
  have hsub : ({0} ×ˢ B ∪ univ ×ˢ A : Set (I × X)) ⊆ {0} ×ˢ C ∪ univ ×ˢ A :=
    union_subset_union_left _ (prod_mono_right hBC)
  obtain ⟨H, L, a1, a2, a3, a4, a5, a6, a7⟩ := h₁ h (hh.mono hsub)
    (fun g t x hx => hhG g t x (hsub hx)) κ hκ hκG hfκ
  let h' : I × X → Z := fun p => if p.2 ∈ B then H p else h p
  have hB' (t : I) (x : X) (hx : x ∈ B) : h' (t, x) = H (t, x) := ite_eq_left hx
  have hC' (x : X) (hx : x ∈ C) : h' (0, x) = h (0, x) := by
    by_cases hxB : x ∈ B
    · exact (hB' _ _ hxB).trans (a3 (0, x) (.inl ⟨rfl, hxB⟩))
    · exact ite_eq_right hxB
  obtain ⟨H', L', b1, b2, b3, b4, b5, b6, b7⟩ := h₂ h' (by
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_singleton.prod hC)
        (isClosed_univ.prod hB)
      · refine (hh.mono subset_union_left).congr ?_
        rintro ⟨t, x⟩ ⟨rfl, hx⟩
        exact hC' x hx
      · exact a1.congr fun p hp => hB' p.1 p.2 hp.2) (by
      rintro g t x (⟨rfl, hx⟩ | ⟨-, hx⟩)
      · by_cases hxB : x ∈ B
        · rw [hB' _ _ hxB, hB' _ _ (hBG g x hxB), a2 g 0 x hxB]
        · have hgx : g • x ∉ B := fun h => hxB (by simpa using hBG g⁻¹ _ h)
          exact (ite_eq_right hgx).trans ((hhG g 0 x (.inl ⟨rfl, hx⟩)).trans
            (congrArg (g • ·) (ite_eq_right hxB).symm))
      · rw [hB' _ _ hx, hB' _ _ (hBG g x hx), a2 g t x hx]) L a4 a5
    fun x hx => (a7 x hx).trans (hB' _ _ hx).symm
  refine ⟨H', L', b1, b2, ?_, b4, b5, fun a ha => (b6 a (hAB ha)).trans (a6 a ha), b7⟩
  rintro ⟨t, x⟩ (⟨rfl, hx⟩ | ⟨-, hx⟩)
  · exact (b3 (0, x) (.inl ⟨rfl, hx⟩)).trans (hC' x hx)
  · exact (b3 _ (.inr ⟨mem_univ _, hAB hx⟩)).trans
      ((hB' _ _ (hAB hx)).trans (a3 _ (.inr ⟨mem_univ _, hx⟩)))

end Trans

/-- A family of paths which is jointly continuous is continuous in the space of paths. -/
theorem continuousOn_curry {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {S : Set P}
    {F : I × P → Z} {Φ : P → C(I, Z)} (hΦ : ∀ p ∈ S, ∀ t, Φ p t = F (t, p))
    (hF : ContinuousOn F (univ ×ˢ S)) : ContinuousOn Φ S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (hF.comp_continuous (f := fun q : S × I => (q.2, (q.1 : P))) (by fun_prop)
    fun q => ⟨mem_univ _, q.1.2⟩).congr fun q => (hΦ _ q.1.2 _).symm

/-! ### The cells with the action of another group -/

section OrbitCell

variable {L Γ : Type*} [Group L] [Group Γ]

/-- **The orbit `Γ/Λ`** as a space with an action of `L` by a homomorphism `φ : L → Γ`. -/
def OrbitRes (_ : L →* Γ) (Λ : Subgroup Γ) : Type _ := Γ ⧸ Λ

/-- The disk `Dⁿ` with the trivial action of the group `L`. -/
def FixedDisk (_ : Type*) (n : ℕ) : Type := CubeDisk n

instance (n : ℕ) : TopologicalSpace (FixedDisk L n) :=
  inferInstanceAs (TopologicalSpace (CubeDisk n))

instance (n : ℕ) : CompactSpace (FixedDisk L n) := inferInstanceAs (CompactSpace (CubeDisk n))

instance (n : ℕ) : MulAction L (FixedDisk L n) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The norm of a point of the disk. -/
def FixedDisk.radius {n : ℕ} (x : FixedDisk L n) : ℝ := ‖(Subtype.val (show CubeDisk n from x))‖

omit [Group L] in
/-- The norm on the disk is continuous. -/
theorem FixedDisk.continuous_radius {n : ℕ} : Continuous (radius (L := L) (n := n)) :=
  (continuous_subtype_val (p := fun x : Fin n → ℝ => x ∈ Metric.closedBall 0 1)).norm

omit [Group L] in
/-- The points of the disk have norm less than one or equal to one. -/
theorem FixedDisk.radius_lt_one_or {n : ℕ} (x : FixedDisk L n) : x.radius < 1 ∨ x.radius = 1 :=
  CubeDisk.norm_lt_one_or_eq_one (show CubeDisk n from x)

/-- The action on the disk is trivial. -/
theorem FixedDisk.smul_def {n : ℕ} (l : L) (x : FixedDisk L n) : l • x = x := rfl

variable (φ : L →* Γ) (Λ : Subgroup Γ) (n : ℕ)

instance : MulAction L (OrbitRes φ Λ) := MulAction.compHom (Γ ⧸ Λ) φ

variable {φ Λ} in
/-- The action of `L` on the cosets. -/
theorem OrbitRes.smul_mk (l : L) (g : Γ) :
    l • (show OrbitRes φ Λ from (g : Γ ⧸ Λ)) = ((φ l * g : Γ) : Γ ⧸ Λ) := rfl

instance [TopologicalSpace Γ] : TopologicalSpace (OrbitRes φ Λ) :=
  inferInstanceAs (TopologicalSpace (Γ ⧸ Λ))

instance [TopologicalSpace Γ] [CompactSpace Γ] : CompactSpace (OrbitRes φ Λ) :=
  inferInstanceAs (CompactSpace (Γ ⧸ Λ))

/-- **The cell `Γ/Λ × Dⁿ`** as a space with an action of `L` by a homomorphism `φ : L → Γ`. -/
abbrev OrbitCell : Type _ := OrbitRes φ Λ × FixedDisk L n

/-- The boundary `Γ/Λ × S^{n-1}` of a cell. -/
def OrbitCell.boundary : Set (OrbitCell φ Λ n) := {p | p.2.radius = 1}

variable {φ Λ n} in
/-- The boundary of a cell is closed. -/
theorem OrbitCell.isClosed_boundary [TopologicalSpace Γ] : IsClosed (boundary φ Λ n) :=
  isClosed_eq (FixedDisk.continuous_radius.comp continuous_snd) continuous_const

end OrbitCell

namespace GCellAttachment

variable {L Γ X : Type*} [Group L] [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X]
  [MulAction Γ X] [MulAction L X] {A B : Set X} {n : ℕ} (c : GCellAttachment Γ A B n)

/-- The characteristic map `Γ/Λ × Dⁿ → X`. -/
def orbitMap (φ : L →* Γ) (j : c.ι) (p : OrbitCell φ (c.isotropy j) n) : X :=
  Quotient.liftOn' p.1 (fun g => g • c.charMap j p.2) fun a b h => by
    have h1 := c.smul_charMap j _ (QuotientGroup.leftRel_apply.mp h) p.2
    change a • _ = b • _
    conv_lhs => rw [← h1, smul_smul, mul_inv_cancel_left]

variable (φ : L →* Γ) (j : c.ι)

omit [MulAction L X] in
/-- The characteristic map on a coset. -/
theorem orbitMap_mk (g : Γ) (x : CubeDisk n) :
    c.orbitMap φ j ((g : Γ ⧸ c.isotropy j), x) = g • c.charMap j x := rfl

/-- The characteristic map is an `L`-map if `L` acts through `φ`. -/
theorem orbitMap_smul (hφ : ∀ (l : L) (x : X), l • x = φ l • x) (l : L)
    (p : OrbitCell φ (c.isotropy j) n) : c.orbitMap φ j (l • p) = l • c.orbitMap φ j p := by
  obtain ⟨q, x⟩ := p
  induction q using Quotient.inductionOn' with | h g =>
  rw [hφ]
  exact mul_smul _ _ _

omit [MulAction L X] in
/-- The characteristic map has values in `B`. -/
theorem orbitMap_mem (p : OrbitCell φ (c.isotropy j) n) : c.orbitMap φ j p ∈ B := by
  obtain ⟨q, x⟩ := p
  induction q using Quotient.inductionOn' with | h g => exact c.smul_charMap_mem j g x

omit [MulAction L X] in
/-- Exactly the boundary of the cell is mapped into `A`. -/
theorem orbitMap_mem_base_iff (p : OrbitCell φ (c.isotropy j) n) :
    c.orbitMap φ j p ∈ A ↔ p ∈ OrbitCell.boundary φ (c.isotropy j) n := by
  obtain ⟨q, x⟩ := p
  induction q using Quotient.inductionOn' with | h g =>
    exact c.smul_charMap_mem_base_iff j g (show CubeDisk n from x)

omit [MulAction L X] in
/-- The characteristic maps are injective outside the boundaries, with disjoint images. -/
theorem orbitMap_inj {j j' : c.ι} {p : OrbitCell φ (c.isotropy j) n}
    {p' : OrbitCell φ (c.isotropy j') n} (hp : p ∉ OrbitCell.boundary φ (c.isotropy j) n)
    (h : c.orbitMap φ j p = c.orbitMap φ j' p') : (⟨j, p⟩ : Σ j, OrbitCell φ (c.isotropy j) n) =
      ⟨j', p'⟩ := by
  have hp' : p' ∉ OrbitCell.boundary φ (c.isotropy j') n := by
    rwa [← orbitMap_mem_base_iff, ← h, orbitMap_mem_base_iff]
  obtain ⟨q, x⟩ := p
  obtain ⟨q', x'⟩ := p'
  induction q using Quotient.inductionOn' with | h g =>
  induction q' using Quotient.inductionOn' with | h g' =>
  obtain ⟨rfl, rfl, h3⟩ := c.injective (x.radius_lt_one_or.resolve_right hp)
    (x'.radius_lt_one_or.resolve_right hp') h
  exact congrArg _ (Prod.ext (QuotientGroup.eq.mpr h3) rfl)

omit [MulAction L X] in
/-- The points of `B` outside `A` lie in the images of the cells. -/
theorem exists_orbitMap_eq {x : X} (hx : x ∈ B) (hxA : x ∉ A) :
    ∃ j, ∃ p : OrbitCell φ (c.isotropy j) n, c.orbitMap φ j p = x := by
  obtain ⟨j, g, x, -, rfl⟩ := c.exists_eq x hx hxA
  exact ⟨j, ((g : Γ ⧸ _), x), rfl⟩

variable [ContinuousSMul Γ X]

omit [MulAction L X] in
/-- The characteristic map is continuous. -/
theorem continuous_orbitMap [IsTopologicalGroup Γ] : Continuous (c.orbitMap φ j) := by
  refine ((QuotientGroup.isOpenQuotientMap_mk (N := c.isotropy j)).prodMap
    (IsOpenQuotientMap.id (X := CubeDisk n))).isQuotientMap.continuous_iff.mpr ?_
  exact continuous_fst.smul ((c.charMap j).continuous.comp continuous_snd)

/-! ### Continuity on closed subspaces -/

/-- A function on a closed subset `C ∩ B` of the space `B`, which arises from the closed subset `A`
by attaching cells, is continuous if it is so on `C ∩ A` and on the preimages of `C` in the
cells. -/
theorem continuousOn_inter_of (hA : IsClosed A) {C : Set X} (hC : IsClosed C) {Z : Type*}
    [TopologicalSpace Z] {F : X → Z} (hFA : ContinuousOn F (C ∩ A))
    (hF : ∀ j, ContinuousOn (F ∘ c.cellMap j) (c.cellMap j ⁻¹' C)) : ContinuousOn F (C ∩ B) := by
  rw [continuousOn_iff_isClosed]
  intro S hS
  refine ⟨F ⁻¹' S ∩ (C ∩ B), ?_, by rw [inter_assoc, inter_self]⟩
  refine c.isClosed_of _ (fun x hx => hx.2.2) ?_ fun j => ?_
  · convert hFA.preimage_isClosed_of_isClosed (hC.inter hA) hS using 1
    ext x
    exact ⟨fun h => ⟨⟨h.1.2.1, h.2⟩, h.1.1⟩, fun h => ⟨⟨h.2, h.1.1, c.subset h.1.2⟩, h.1.2⟩⟩
  · convert (hF j).preimage_isClosed_of_isClosed (hC.preimage (c.continuous_cellMap j)) hS using 1
    ext p
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, c.smul_charMap_mem j _ _⟩⟩

/-- The version of `continuousOn_inter_of` for homotopies. -/
theorem continuousOn_prod_inter_of (hA : IsClosed A) {C : Set X} (hC : IsClosed C) {Z : Type*}
    [TopologicalSpace Z] {F : I × X → Z} (hFA : ContinuousOn F (univ ×ˢ (C ∩ A)))
    (hF : ∀ j, ContinuousOn (fun q : I × (Γ × CubeDisk n) => F (q.1, c.cellMap j q.2))
      (univ ×ˢ (c.cellMap j ⁻¹' C))) : ContinuousOn F (univ ×ˢ (C ∩ B)) := by
  classical
  have hs (x : X) (hx : x ∈ C ∩ B) : Continuous fun t => F (t, x) := by
    by_cases hxA : x ∈ A
    · exact hFA.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hx.1, hxA⟩
    · obtain ⟨j, g, y, -, rfl⟩ := c.exists_eq x hx.2 hxA
      exact (hF j).comp_continuous (f := fun t => (t, (g, y))) (by fun_prop)
        fun t => ⟨mem_univ _, hx.1⟩
  rcases (C ∩ B).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · rw [h0, prod_empty]
    exact continuousOn_empty _
  let Φ : X → C(I, Z) := fun x => if hx : x ∈ C ∩ B then ⟨fun t => F (t, x), hs x hx⟩ else
    ⟨fun t => F (t, x₀), hs x₀ hx₀⟩
  have hΦ (x : X) (hx : x ∈ C ∩ B) (t : I) : Φ x t = F (t, x) :=
    congrArg (fun f : C(I, Z) => f t) (dite_eq_left hx)
  have hc : ContinuousOn Φ (C ∩ B) := c.continuousOn_inter_of hA hC
    (continuousOn_curry (fun x hx => hΦ x ⟨hx.1, c.subset hx.2⟩) hFA)
    fun j => continuousOn_curry (F := fun q => F (q.1, c.cellMap j q.2))
      (fun p hp => hΦ _ ⟨hp, c.smul_charMap_mem j _ _⟩) (hF j)
  have h1 : Continuous fun q : I × ↥(C ∩ B) => Φ q.2 q.1 :=
    (hc.domRestrict.comp continuous_snd).eval continuous_fst
  exact continuousOn_univ_prod_iff.mpr (h1.congr fun q => hΦ _ q.2.2 _)

/-! ### Attaching cells -/

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [MulAction L Y] [MulAction L Z]

/-- **Homotopy extension and lifting over cells.** Let `B` arise from the closed subset `A` by
attaching `Γ`-cells, let `L` act through `φ : L → Γ`, and let `D ⊆ C` be closed `L`-invariant
subsets. If for each cell `P = Γ/Λ × Dⁿ` with characteristic map `χ : P → X` the pair
`(χ⁻¹ C, χ⁻¹ D ∪ (∂P ∩ χ⁻¹ C))` has the homotopy extension and lifting property for `f`, then so
does the pair `(D ∪ (C ∩ B), D ∪ (C ∩ A))`. -/
theorem hasExtensionLifting [IsTopologicalGroup Γ] (hφ : ∀ (l : L) (x : X), l • x = φ l • x)
    (hA : IsClosed A) (hB : IsClosed B) {C D : Set X} (hC : IsClosed C) (hD : IsClosed D)
    (hDC : D ⊆ C) (hDG : ∀ (l : L), ∀ x ∈ D, l • x ∈ D)
    (hCG : ∀ (l : L), ∀ x ∈ C, l • x ∈ C) {f : C(Y, Z)}
    (hcell : ∀ j, HasExtensionLifting L (c.orbitMap φ j ⁻¹' C) (c.orbitMap φ j ⁻¹' D ∪
      OrbitCell.boundary φ (c.isotropy j) n ∩ c.orbitMap φ j ⁻¹' C) f) :
    HasExtensionLifting L (D ∪ C ∩ B) (D ∪ C ∩ A) f := by
  classical
  intro h hh hhG κ hκ hκG hfκ
  let P (j : c.ι) : Set (OrbitCell φ (c.isotropy j) n) := c.orbitMap φ j ⁻¹' C
  let Q (j : c.ι) : Set (OrbitCell φ (c.isotropy j) n) := c.orbitMap φ j ⁻¹' D ∪
    OrbitCell.boundary φ (c.isotropy j) n ∩ c.orbitMap φ j ⁻¹' C
  have hχ (j) := c.continuous_orbitMap φ j
  have hQ (j) (p) (hp : p ∈ Q j) : c.orbitMap φ j p ∈ D ∪ C ∩ A :=
    hp.imp id fun h => ⟨h.2, (c.orbitMap_mem_base_iff φ j p).mpr h.1⟩
  have hQ' (j) (p) (hp : c.orbitMap φ j p ∈ D ∪ C ∩ A) : p ∈ Q j :=
    hp.imp id fun h => ⟨(c.orbitMap_mem_base_iff φ j p).mp h.2, h.1⟩
  have hP (j) (p) (hp : p ∈ P j) : c.orbitMap φ j p ∈ D ∪ C ∩ B :=
    .inr ⟨hp, c.orbitMap_mem φ j p⟩
  have hmaps (j) : MapsTo (fun q : I × OrbitCell φ (c.isotropy j) n => (q.1, c.orbitMap φ j q.2))
      ({0} ×ˢ P j ∪ univ ×ˢ Q j) ({0} ×ˢ (D ∪ C ∩ B) ∪ univ ×ˢ (D ∪ C ∩ A)) := by
    rintro ⟨t, p⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h1, hP j p h2⟩
    · exact .inr ⟨h1, hQ j p h2⟩
  choose H M a1 a2 a3 a4 a5 a6 a7 using fun j => hcell j (fun q => h (q.1, c.orbitMap φ j q.2))
    (hh.comp (continuous_fst.prodMk ((hχ j).comp continuous_snd)).continuousOn (hmaps j))
    (fun l t p hp => by
      rw [c.orbitMap_smul φ j hφ]
      exact hhG l t _ (hmaps j hp))
    (κ ∘ c.orbitMap φ j) (hκ.comp (hχ j).continuousOn (hQ j))
    (fun l p hp => by
      change κ (c.orbitMap φ j (l • p)) = _
      rw [c.orbitMap_smul φ j hφ]
      exact hκG l _ (hQ j p hp))
    fun p hp => hfκ _ (hQ j p hp)
  -- the values on the union of the cells
  have hex (x : X) (hx : x ∈ D ∪ C ∩ B ∧ x ∉ D ∪ C ∩ A) :
      ∃ q : Σ j, OrbitCell φ (c.isotropy j) n, c.orbitMap φ q.1 q.2 = x := by
    obtain ⟨j, p, hp⟩ := c.exists_orbitMap_eq φ ((hx.1.resolve_left fun h => hx.2 (.inl h)).2)
      fun h => hx.2 (hx.1.imp id fun h' => ⟨h'.1, h⟩)
    exact ⟨⟨j, p⟩, hp⟩
  let F : I × X → Z := fun q => if hq : q.2 ∈ D ∪ C ∩ B ∧ q.2 ∉ D ∪ C ∩ A then
    H (hex q.2 hq).choose.1 (q.1, (hex q.2 hq).choose.2) else h q
  let N : X → Y := fun x => if hx : x ∈ D ∪ C ∩ B ∧ x ∉ D ∪ C ∩ A then
    M (hex x hx).choose.1 (hex x hx).choose.2 else κ x
  have hF0 (t : I) (x : X) (hx : x ∈ D ∪ C ∩ A) : F (t, x) = h (t, x) :=
    dite_eq_right fun h' => h'.2 hx
  have hN0 (x : X) (hx : x ∈ D ∪ C ∩ A) : N x = κ x := dite_eq_right fun h' => h'.2 hx
  have hch (j) (p) (hp : p ∈ P j) (hpQ : p ∉ Q j) (hq) :
      (hex (c.orbitMap φ j p) hq).choose = ⟨j, p⟩ :=
    (c.orbitMap_inj φ (fun hb => hpQ (.inr ⟨hb, hp⟩))
      (hex (c.orbitMap φ j p) hq).choose_spec.symm).symm
  have hF1 (j) (t : I) (p) (hp : p ∈ P j) : F (t, c.orbitMap φ j p) = H j (t, p) := by
    by_cases hpQ : p ∈ Q j
    · exact (hF0 _ _ (hQ j p hpQ)).trans (a3 j (t, p) (.inr ⟨mem_univ _, hpQ⟩)).symm
    · have hq : c.orbitMap φ j p ∈ D ∪ C ∩ B ∧ c.orbitMap φ j p ∉ D ∪ C ∩ A :=
        ⟨hP j p hp, fun h' => hpQ (hQ' j p h')⟩
      exact (dite_eq_left hq).trans (congrArg
        (fun q : Σ j, OrbitCell φ (c.isotropy j) n => H q.1 (t, q.2)) (hch j p hp hpQ hq))
  have hN1 (j) (p) (hp : p ∈ P j) : N (c.orbitMap φ j p) = M j p := by
    by_cases hpQ : p ∈ Q j
    · exact (hN0 _ (hQ j p hpQ)).trans (a6 j _ hpQ).symm
    · have hq : c.orbitMap φ j p ∈ D ∪ C ∩ B ∧ c.orbitMap φ j p ∉ D ∪ C ∩ A :=
        ⟨hP j p hp, fun h' => hpQ (hQ' j p h')⟩
      exact (dite_eq_left hq).trans (congrArg
        (fun q : Σ j, OrbitCell φ (c.isotropy j) n => M q.1 q.2) (hch j p hp hpQ hq))
  have hcase {R : X → Prop} (h1 : ∀ x ∈ D ∪ C ∩ A, R x) (h2 : ∀ j, ∀ p ∈ P j, R (c.orbitMap φ j p))
      (x : X) (hx : x ∈ D ∪ C ∩ B) : R x := by
    by_cases hxA : x ∈ D ∪ C ∩ A
    · exact h1 x hxA
    · obtain ⟨⟨j, p⟩, rfl⟩ := hex x ⟨hx, hxA⟩
      exact h2 j p (hx.elim (fun h => hDC h) fun h => h.1)
  have hAG (l : L) (x : X) (hx : x ∈ A) : l • x ∈ A := hφ l x ▸ c.smul_mem_base _ x hx
  have hsubA : univ ×ˢ (D ∪ C ∩ A) ⊆ ({0} ×ˢ (D ∪ C ∩ B) ∪ univ ×ˢ (D ∪ C ∩ A) : Set (I × X)) :=
    subset_union_right
  have hPl (l : L) (j) (p) (hp : p ∈ P j) : l • p ∈ P j := by
    change c.orbitMap φ j (l • p) ∈ C
    rw [c.orbitMap_smul φ j hφ]
    exact hCG l _ hp
  have hG' (l : L) (x : X) (hx : x ∈ D ∪ C ∩ A) : l • x ∈ D ∪ C ∩ A :=
    hx.imp (hDG l x) fun h => ⟨hCG l x h.1, hAG l x h.2⟩
  have hq (j : c.ι) : Continuous fun q : Γ × CubeDisk n =>
      (((q.1 : Γ ⧸ c.isotropy j), q.2) : OrbitCell φ (c.isotropy j) n) :=
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd
  refine ⟨F, N, ?_, ?_, ?_, ?_, ?_, hN0, ?_⟩
  · rw [prod_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hD)
      (isClosed_univ.prod (hC.inter hB))
    · refine (hh.mono ?_).congr fun q hq => hF0 q.1 q.2 (.inl (mem_prod.mp hq).2)
      exact fun q hq => .inr ⟨mem_univ _, .inl (mem_prod.mp hq).2⟩
    · refine c.continuousOn_prod_inter_of hA hC ((hh.mono ?_).congr
        fun q hq => hF0 q.1 q.2 (.inr (mem_prod.mp hq).2)) fun j => ?_
      · exact fun q hq => .inr ⟨mem_univ _, .inr (mem_prod.mp hq).2⟩
      · refine ((a1 j).comp (continuous_fst.prodMk ((hq j).comp continuous_snd)).continuousOn
          fun q hq => ⟨mem_univ _, (mem_prod.mp hq).2⟩).congr fun q hq => ?_
        exact hF1 j q.1 ((q.2.1 : Γ ⧸ c.isotropy j), q.2.2) (mem_prod.mp hq).2
  · intro l t x hx
    refine hcase (R := fun x => F (t, l • x) = l • F (t, x)) (fun x hx => ?_)
      (fun j p hp => ?_) x hx
    · rw [hF0 t x hx, hF0 t _ (hG' l x hx)]
      exact hhG l t x (hsubA ⟨mem_univ _, hx⟩)
    · rw [← c.orbitMap_smul φ j hφ, hF1 j t _ (hPl l j p hp), hF1 j t p hp, a2 j l t p hp]
  · rintro ⟨t, x⟩ (⟨rfl, hx⟩ | ⟨-, hx⟩)
    · exact hcase (R := fun x => F (0, x) = h (0, x)) (fun x hx => hF0 _ _ hx)
        (fun j p hp => (hF1 j 0 p hp).trans (a3 j (0, p) (.inl ⟨rfl, hp⟩))) x hx
    · exact hF0 _ _ hx
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hD (hC.inter hB)
    · exact (hκ.mono subset_union_left).congr fun x hx => hN0 _ (.inl hx)
    · refine c.continuousOn_inter_of hA hC
        ((hκ.mono subset_union_right).congr fun x hx => hN0 _ (.inr hx)) fun j => ?_
      exact ((a4 j).comp (hq j).continuousOn fun q hq => hq).congr
        fun q hq => hN1 j ((q.1 : Γ ⧸ c.isotropy j), q.2) hq
  · intro l x hx
    refine hcase (R := fun x => N (l • x) = l • N x) (fun x hx => ?_) (fun j p hp => ?_) x hx
    · rw [hN0 x hx, hN0 _ (hG' l x hx)]
      exact hκG l x hx
    · rw [← c.orbitMap_smul φ j hφ, hN1 j _ (hPl l j p hp), hN1 j p hp, a5 j l p hp]
  · exact hcase (R := fun x => f (N x) = F (1, x))
      (fun x hx => by rw [hN0 x hx, hF0 1 x hx]; exact hfκ x hx)
      fun j p hp => by rw [hN1 j p hp, hF1 j 1 p hp]; exact a7 j p hp

end GCellAttachment

/-! ### Finite dimensional complexes -/

/-- **Homotopy extension and lifting over the cells of a complex.** Let `X` be a `Γ`-complex, let
`L` act on `X` through `φ : L → Γ`, and let `D ⊆ C` be closed `L`-invariant subsets, `C` contained
in a skeleton. If for each cell `P = Γ/Λ × Dⁿ` with characteristic map `χ : P → X` the pair
`(χ⁻¹ C, χ⁻¹ D ∪ (∂P ∩ χ⁻¹ C))` has the homotopy extension and lifting property for `f`, then the
pair `(C, D)` has it. -/
theorem RelGCWComplex.hasExtensionLifting_of_cells {L : Type*} {Γ : Type v} {X : Type u} [Group L]
    [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace X] [MulAction Γ X]
    [ContinuousSMul Γ X] [MulAction L X] {φ : L →* Γ} (hφ : ∀ (l : L) (x : X), l • x = φ l • x)
    {E : Set X} (K : RelGCWComplex.{u, v} Γ E ∅) {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [MulAction L Y] [MulAction L Z] {C D : Set X} (hC : IsClosed C)
    (hD : IsClosed D) (hDC : D ⊆ C) (hDG : ∀ (l : L), ∀ x ∈ D, l • x ∈ D)
    (hCG : ∀ (l : L), ∀ x ∈ C, l • x ∈ C) {N : ℕ} (hN : C ⊆ K.skeletonLT N) {f : C(Y, Z)}
    (hcell : ∀ n < N, ∀ j : K.cell n, HasExtensionLifting L ((K.cells n).orbitMap φ j ⁻¹' C)
      ((K.cells n).orbitMap φ j ⁻¹' D ∪
        OrbitCell.boundary φ (K.isotropy n j) n ∩ (K.cells n).orbitMap φ j ⁻¹' C) f) :
    HasExtensionLifting L C D f := by
  have hG (n : ℕ) (l : L) (x : X) (hx : x ∈ D ∪ C ∩ K.skeletonLT n) :
      l • x ∈ D ∪ C ∩ K.skeletonLT n :=
    hx.imp (hDG l x) fun h => ⟨hCG l x h.1, hφ l x ▸ K.smul_mem_skeletonLT _ h.2⟩
  have hcl (n : ℕ) : IsClosed (D ∪ C ∩ K.skeletonLT n) :=
    hD.union (hC.inter (K.isClosed_skeletonLT n))
  suffices key : ∀ n ≤ N, HasExtensionLifting L (D ∪ C ∩ K.skeletonLT n) D f by
    have h := key N le_rfl
    rwa [inter_eq_left.mpr hN, union_eq_right.mpr hDC] at h
  intro n hn
  induction n with
  | zero =>
    rw [K.skeletonLT_zero, inter_empty, union_empty]
    exact .refl D
  | succ n ih =>
    exact (ih (by omega)).trans subset_union_left (union_subset_union_right _
      (inter_subset_inter_right _ (K.skeletonLT_subset_succ n))) (hcl n) (hcl _) (hG n)
      ((K.cells n).hasExtensionLifting φ hφ (K.isClosed_skeletonLT n)
        (K.isClosed_skeletonLT (n + 1)) hC hD hDC hDG hCG (hcell n (by omega)))

end TopComb
