module

public import TopComb.AdditiveInvariant.GComplex.Objects

/-!
# Pointed `G`-homotopy equivalences and pointed complexes with one cell

* `TopComb.PointedFiniteGComplex.HomotopyEquivalent`: pointed `G`-homotopy equivalence, an
  equivalence relation (`homotopyEquivalent_equivalence`); pointed `G`-homeomorphic complexes are
  equivalent (`HomotopyEquivalent.of_homeomorph`), and a pointed complex with a pointed contracting
  `G`-homotopy is equivalent to every point (`HomotopyEquivalent.of_contraction`).
* `TopComb.FiniteGComplex.orbit H`: the homogeneous space `G/H`, for a closed subgroup `H`, as a
  `G`-complex with one `0`-cell.
* `TopComb.PointedFiniteGComplex.HasSingleCell X n o`: apart from the base point, `X` has exactly
  one cell, of dimension `n` and type `o`. Such a complex is the quotient of `G/H × Dⁿ` by
  `G/H × S^{n-1}`, the smash product `Sⁿ ∧ G/H⁺`; two such complexes with the same `n` and `o` are
  pointed `G`-homeomorphic (`HasSingleCell.homotopyEquivalent`). This identifies the subquotients
  of the filtration of a finite `G`-complex by its cells (T. tom Dieck, *Transformation Groups*,
  proof of IV(1.8)).
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped unitInterval

namespace TopComb

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G]

namespace PointedFiniteGComplex

/-- Pointed `G`-homotopy of `G`-maps. -/
def Homotopic {X Y : PointedFiniteGComplex G} (f g : X.space ⟶ Y.space) : Prop :=
  ∃ H : ContinuousMap.Homotopy f.toFun g.toFun, (∀ (t : I) (a : G) (x : X.space),
    H (t, a • x) = a • H (t, x)) ∧ ∀ t, H (t, X.pt) = Y.pt

/-- `X` and `Y` are **pointed `G`-homotopy equivalent**. -/
def HomotopyEquivalent (X Y : PointedFiniteGComplex G) : Prop :=
  ∃ (f : X.space ⟶ Y.space) (k : Y.space ⟶ X.space), f.toFun X.pt = Y.pt ∧ k.toFun Y.pt = X.pt ∧
    Homotopic (X := X) (Y := X) (f ≫ k) (𝟙 _) ∧ Homotopic (X := Y) (Y := Y) (k ≫ f) (𝟙 _)

theorem Homotopic.refl {X Y : PointedFiniteGComplex G} {f : X.space ⟶ Y.space}
    (hf : f.toFun X.pt = Y.pt) : Homotopic f f :=
  ⟨.refl _, fun _ a x ↦ f.map_smul a x, fun _ ↦ hf⟩

theorem Homotopic.trans {X Y : PointedFiniteGComplex G} {f g h : X.space ⟶ Y.space}
    (h₁ : Homotopic f g) (h₂ : Homotopic g h) : Homotopic f h := by
  obtain ⟨H, hH, hH'⟩ := h₁
  obtain ⟨K, hK, hK'⟩ := h₂
  refine ⟨H.trans K, fun t a x ↦ ?_, fun t ↦ ?_⟩
  · rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hH _ _ _, hK _ _ _]
  · rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hH' _, hK' _]

/-- Composition of a homotopy with pointed maps on both sides. -/
theorem Homotopic.comp {W X Y Z : PointedFiniteGComplex G} {f g : X.space ⟶ Y.space}
    (h : Homotopic f g) (k : W.space ⟶ X.space) (l : Y.space ⟶ Z.space)
    (hk : k.toFun W.pt = X.pt) (hl : l.toFun Y.pt = Z.pt) :
    Homotopic (X := W) (Y := Z) (k ≫ f ≫ l) (k ≫ g ≫ l) := by
  obtain ⟨H, hH, hH'⟩ := h
  refine ⟨⟨⟨fun p ↦ l.toFun (H (p.1, k.toFun p.2)), by fun_prop⟩, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun t a x ↦ ?_, fun t ↦ ?_⟩
  · simp
  · simp
  · change l.toFun (H (t, k.toFun (a • x))) = a • l.toFun (H (t, k.toFun x))
    rw [k.map_smul, hH, l.map_smul]
  · change l.toFun (H (t, k.toFun W.pt)) = _
    rw [hk, hH', hl]

/-- Pointed `G`-homotopy equivalence is an equivalence relation. -/
theorem homotopyEquivalent_equivalence :
    Equivalence (HomotopyEquivalent (G := G)) where
  refl X := ⟨𝟙 _, 𝟙 _, rfl, rfl, .refl rfl, .refl rfl⟩
  symm := fun ⟨f, k, h₁, h₂, h₃, h₄⟩ ↦ ⟨k, f, h₂, h₁, h₄, h₃⟩
  trans := by
    rintro X Y Z ⟨f, k, hf, hk, h₁, h₂⟩ ⟨f', k', hf', hk', h₁', h₂'⟩
    refine ⟨f ≫ f', k' ≫ k, ?_, ?_, ?_, ?_⟩
    · change f'.toFun (f.toFun X.pt) = _
      rw [hf, hf']
    · change k.toFun (k'.toFun Z.pt) = _
      rw [hk', hk]
    · have := (h₁'.comp (W := X) (Z := X) f k hf hk).trans (by simpa using h₁)
      simpa using this
    · have := (h₂.comp (W := Z) (Z := Z) k' f' hk' hf').trans (by simpa using h₂')
      simpa using this

/-- Pointed `G`-homeomorphic complexes are pointed `G`-homotopy equivalent. -/
theorem HomotopyEquivalent.of_homeomorph {X Y : PointedFiniteGComplex G}
    (e : X.space ≃ₜ Y.space) (he : ∀ (g : G) x, e (g • x) = g • e x) (hpt : e X.pt = Y.pt) :
    HomotopyEquivalent X Y := by
  let f : X.space ⟶ Y.space := ⟨⟨e, e.continuous⟩, he⟩
  let k : Y.space ⟶ X.space := ⟨⟨e.symm, e.symm.continuous⟩, fun g y ↦ by
    change e.symm (g • y) = g • e.symm y
    rw [Homeomorph.symm_apply_eq, he, e.apply_symm_apply]⟩
  have h₁ : f ≫ k = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun x ↦ e.symm_apply_apply x)
  have h₂ : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun x ↦ e.apply_symm_apply x)
  refine ⟨f, k, hpt, ?_, ?_, ?_⟩
  · change e.symm Y.pt = X.pt
    rw [← hpt, e.symm_apply_apply]
  · rw [h₁]
    exact .refl rfl
  · rw [h₂]
    exact .refl rfl

/-- A pointed complex with a pointed `G`-homotopy from the identity to the constant map is pointed
`G`-homotopy equivalent to every complex which is a point. -/
theorem HomotopyEquivalent.of_contraction {X P : PointedFiniteGComplex G}
    (hP : ∀ z : P.space, z = P.pt) (H : C(I × X.space, X.space)) (h0 : ∀ x, H (0, x) = x)
    (h1 : ∀ x, H (1, x) = X.pt) (hG : ∀ t (g : G) x, H (t, g • x) = g • H (t, x))
    (hpt : ∀ t, H (t, X.pt) = X.pt) : HomotopyEquivalent X P := by
  let f : X.space ⟶ P.space := ⟨ContinuousMap.const _ P.pt, fun g _ ↦ (P.smul_pt g).symm⟩
  let k : P.space ⟶ X.space := ⟨ContinuousMap.const _ X.pt, fun g _ ↦ (X.smul_pt g).symm⟩
  refine ⟨f, k, rfl, rfl, ?_, ?_⟩
  · let H' : ContinuousMap.Homotopy (𝟙 X.space : X.space ⟶ X.space).toFun (f ≫ k).toFun :=
      ⟨H, h0, h1⟩
    refine ⟨H'.symm, fun t a x ↦ ?_, fun t ↦ ?_⟩
    · rw [ContinuousMap.Homotopy.symm_apply, ContinuousMap.Homotopy.symm_apply]
      exact hG _ _ _
    · rw [ContinuousMap.Homotopy.symm_apply]
      exact hpt _
  · have : k ≫ f = 𝟙 _ := GSpaceCat.Hom.ext (ContinuousMap.ext fun z ↦ (hP z).symm)
    rw [this]
    exact .refl rfl

end PointedFiniteGComplex

/-! ### Homogeneous spaces -/

section Orbit

variable [IsTopologicalGroup G]

/-- `G/H` is obtained from `∅` by attaching one `0`-cell of type `G/H`. -/
def GCellAttachment.orbit (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    GCellAttachment.{u, u, w} G (∅ : Set (G ⧸ H)) univ 0 where
  ι := PUnit
  isotropy _ := H
  isClosed_isotropy _ := hH
  charMap _ := ContinuousMap.const _ ((1 : G) : G ⧸ H)
  smul_charMap _ h hh _ := by
    change ((h * 1 : G) : G ⧸ H) = _
    exact QuotientGroup.eq.2 (by simpa using hh)
  subset := empty_subset _
  smul_mem_base _ _ h := h.elim
  smul_charMap_mem _ _ _ := mem_univ _
  charMap_mem_base _ x hx := by simp [CubeDisk.norm_eq_zero x] at hx
  charMap_notMem_base _ _ _ := notMem_empty _
  injective {_ _ g g' _ _} _ _ h := by
    refine ⟨rfl, Subsingleton.elim _ _, ?_⟩
    have h' : ((g * 1 : G) : G ⧸ H) = ((g' * 1 : G) : G ⧸ H) := h
    simpa using QuotientGroup.eq.1 h'
  exists_eq y _ _ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨PUnit.unit, g, CubeDisk.center 0, by simp, ?_⟩
    change ((g * 1 : G) : G ⧸ H) = _
    rw [mul_one]
  isClosed_of S _ _ h := by
    have h' := (h PUnit.unit).preimage (f := fun g : G ↦ (g, CubeDisk.center 0)) (by fun_prop)
    refine ((QuotientGroup.isOpenQuotientMap_mk (N := H)).isQuotientMap.isClosed_preimage).1 ?_
    convert h' using 1
    ext g
    change (g : G ⧸ H) ∈ S ↔ ((g * 1 : G) : G ⧸ H) ∈ S
    rw [mul_one]

/-- The homogeneous space `G/H` as a `G`-complex with one `0`-cell. -/
def orbitComplex (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    GCWComplex G (univ : Set (G ⧸ H)) where
  skeletonLT n := if n = 0 then ∅ else univ
  skeletonLT_zero := by simp
  isGCellAttachment n := by
    cases n with
    | zero => simpa using (GCellAttachment.orbit.{u, 0} H hH).isGCellAttachment
    | succ n =>
      simpa using (GCellAttachment.empty.{u, u, 0} G (univ : Set (G ⧸ H)) (fun _ _ _ ↦ trivial)
        (n + 1)).isGCellAttachment
  isClosed_base := isClosed_empty
  iUnion_skeletonLT := eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨1, by simp⟩
  isClosed_of_inter S _ h := by simpa using h 1

/-- `G/H` has exactly one cell, of dimension `0` and type `(H)`. -/
theorem orbitComplex_cells (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    ∃ p : (orbitComplex H hH).Cells, (∀ q, q = p) ∧ p.dim = 0 ∧ p.type = OrbitType.mk H := by
  set K := orbitComplex H hH
  have h0 : ∀ q : K.Cells, ((1 : G) : G ⧸ H) ∈ q.openCell := by
    intro q
    obtain ⟨y, hy⟩ := q.openCell_nonempty
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have : g⁻¹ • (g : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel]
    rw [← this]
    exact (K.cells q.1).smul_mem_openCell_iff.2 hy
  obtain ⟨n, j, hj⟩ := (K.mem_iff.1 (mem_univ ((1 : G) : G ⧸ H))).resolve_left (notMem_empty _)
  refine ⟨⟨n, j⟩, fun q ↦ RelGCWComplex.Cells.eq_of_mem (h0 q) hj, ?_, ?_⟩
  · refine Nat.lt_one_iff.1 ((K.mem_skeletonLT_of_mem_openCell hj).1 ?_)
    simp [K, orbitComplex]
  · rw [RelGCWComplex.Cells.type_eq_of_mem hj, MulAction.stabilizer_quotient]

/-- The homogeneous space `G/H`, for a closed subgroup `H`, as a finite `G`-complex. -/
def FiniteGComplex.orbit (H : Subgroup G) (hH : IsClosed (H : Set G)) : FiniteGComplex G where
  space := ⟨G ⧸ H⟩
  complex := orbitComplex H hH
  finite := by
    obtain ⟨p, hp, -⟩ := orbitComplex_cells H hH
    have : Subsingleton (orbitComplex H hH).Cells := ⟨fun q q' ↦ (hp q).trans (hp q').symm⟩
    exact Finite.of_subsingleton

end Orbit

/-! ### Complexes with one cell -/

section OneCell

variable [IsTopologicalGroup G] {X Y : Type u}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] {x₀ : X} {y₀ : Y} {n : ℕ}

/-- The map between two spaces with one cell apart from a fixed point, determined by the map
`gH ↦ g a⁻¹ K` of orbits, where `a H a⁻¹ ⊆ K`. -/
theorem GCellAttachment.exists_map_of_unique (c : GCellAttachment.{u, u, v} G {x₀} (univ : Set X) n)
    (d : GCellAttachment.{u, u, w} G {y₀} (univ : Set Y) n) (hx₀ : IsClosed ({x₀} : Set X))
    {i : c.ι} (hi : ∀ i', i' = i) (j : d.ι) (a : G)
    (ha : ∀ h ∈ c.isotropy i, a * h * a⁻¹ ∈ d.isotropy j) :
    ∃ f : C(X, Y), f x₀ = y₀ ∧ ∀ (g : G) z, f (g • c.charMap i z) = (g * a⁻¹) • d.charMap j z := by
  classical
  have hfixY : ∀ g : G, g • y₀ = y₀ := fun g ↦ d.smul_mem_base g y₀ rfl
  let f : X → Y := fun x ↦
    if h : ∃ p : G × CubeDisk n, p.1 • c.charMap i p.2 = x then
      (h.choose.1 * a⁻¹) • d.charMap j h.choose.2 else y₀
  have hf : ∀ (g : G) z, f (g • c.charMap i z) = (g * a⁻¹) • d.charMap j z := by
    intro g z
    have h : ∃ p : G × CubeDisk n, p.1 • c.charMap i p.2 = g • c.charMap i z := ⟨(g, z), rfl⟩
    simp only [f, h, ↓reduceDIte]
    have hp := h.choose_spec
    set p := h.choose
    rcases CubeDisk.norm_lt_one_or_eq_one z with hz | hz
    · have hpz : ‖(p.2 : Fin n → ℝ)‖ < 1 := by
        refine (CubeDisk.norm_lt_one_or_eq_one p.2).resolve_right fun h' ↦ ?_
        have := (c.smul_charMap_mem_base_iff i p.1 p.2).2 h'
        rw [hp] at this
        exact hz.ne ((c.smul_charMap_mem_base_iff i g z).1 this)
      obtain ⟨-, h2, h3⟩ := c.injective hpz hz hp
      rw [h2]
      have h4 := ha _ h3
      conv_lhs => rw [← d.smul_charMap j _ h4 z]
      rw [smul_smul]
      congr 1
      group
    · have hpz : ‖(p.2 : Fin n → ℝ)‖ = 1 := by
        rw [← c.smul_charMap_mem_base_iff i p.1 p.2, hp]
        exact (c.smul_charMap_mem_base_iff i g z).2 hz
      rw [mem_singleton_iff.1 (d.charMap_mem_base j _ hpz),
        mem_singleton_iff.1 (d.charMap_mem_base j _ hz), hfixY, hfixY]
  have hfx₀ : f x₀ = y₀ := by
    by_cases h : ∃ p : G × CubeDisk n, p.1 • c.charMap i p.2 = x₀
    · obtain ⟨⟨g, z⟩, h⟩ := h
      have hz := (c.smul_charMap_mem_base_iff i g z).1 h
      rw [← h, hf, mem_singleton_iff.1 (d.charMap_mem_base j _ hz), hfixY]
    · simp only [f, h, ↓reduceDIte]
  have hfc : Continuous f := by
    rw [← continuousOn_univ]
    refine c.continuousOn_of hx₀ (continuousOn_singleton _ _) fun i' ↦ ?_
    rw [hi i']
    have : f ∘ c.cellMap i = fun p ↦ (p.1 * a⁻¹) • d.charMap j p.2 := funext fun p ↦ hf p.1 p.2
    rw [this]
    exact (continuous_fst.mul continuous_const).smul ((d.charMap j).continuous.comp continuous_snd)
  exact ⟨⟨f, hfc⟩, hfx₀, hf⟩

/-- Two spaces with one cell apart from a fixed point, of the same dimension and type, are
`G`-homeomorphic. -/
theorem GCellAttachment.exists_homeomorph_of_unique
    (c : GCellAttachment.{u, u, v} G {x₀} (univ : Set X) n)
    (d : GCellAttachment.{u, u, w} G {y₀} (univ : Set Y) n) (hx₀ : IsClosed ({x₀} : Set X))
    (hy₀ : IsClosed ({y₀} : Set Y)) {i : c.ι} (hi : ∀ i', i' = i) {j : d.ι} (hj : ∀ j', j' = j)
    (h : OrbitType.mk (c.isotropy i) = OrbitType.mk (d.isotropy j)) :
    ∃ e : X ≃ₜ Y, (∀ (g : G) x, e (g • x) = g • e x) ∧ e x₀ = y₀ := by
  obtain ⟨a, ha⟩ := OrbitType.mk_eq_mk_iff.1 h
  have ha₁ : ∀ h ∈ c.isotropy i, a * h * a⁻¹ ∈ d.isotropy j := fun h hh ↦ by
    rw [← ha, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply]
    simpa [mul_assoc] using hh
  have ha₂ : ∀ h ∈ d.isotropy j, a⁻¹ * h * a⁻¹⁻¹ ∈ c.isotropy i := fun h hh ↦ by
    rwa [← ha, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] at hh
  obtain ⟨f, hf₀, hf⟩ := c.exists_map_of_unique d hx₀ hi j a ha₁
  obtain ⟨k, hk₀, hk⟩ := d.exists_map_of_unique c hy₀ hj i a⁻¹ ha₂
  have hX : ∀ x, x = x₀ ∨ ∃ (g : G) (z : _), g • c.charMap i z = x := fun x ↦ by
    by_cases hx : x = x₀
    · exact .inl hx
    · obtain ⟨i', g, z, -, hz⟩ := c.exists_eq x trivial hx
      obtain rfl := hi i'
      exact .inr ⟨g, z, hz⟩
  have hY : ∀ y, y = y₀ ∨ ∃ (g : G) (z : _), g • d.charMap j z = y := fun y ↦ by
    by_cases hy : y = y₀
    · exact .inl hy
    · obtain ⟨j', g, z, -, hz⟩ := d.exists_eq y trivial hy
      obtain rfl := hj j'
      exact .inr ⟨g, z, hz⟩
  refine ⟨⟨⟨f, k, fun x ↦ ?_, fun y ↦ ?_⟩, f.continuous, k.continuous⟩, fun g x ↦ ?_, hf₀⟩
  · rcases hX x with rfl | ⟨g, z, rfl⟩
    · rw [hf₀, hk₀]
    · rw [hf, hk]
      simp
  · rcases hY y with rfl | ⟨g, z, rfl⟩
    · rw [hk₀, hf₀]
    · rw [hk, hf]
      simp
  · change f (g • x) = g • f x
    rcases hX x with rfl | ⟨g', z, rfl⟩
    · rw [c.smul_mem_base g x rfl, hf₀, d.smul_mem_base g y₀ rfl]
    · rw [smul_smul, hf, hf, smul_smul, mul_assoc]

end OneCell

namespace PointedFiniteGComplex

/-- Apart from the base point, `X` has exactly one cell, of dimension `n` and type `o`: then
`X ≅ Sⁿ ∧ G/H⁺` for `o = (H)`. -/
def HasSingleCell (X : PointedFiniteGComplex G) (n : ℕ) (o : OrbitType G) : Prop :=
  ∃ p : X.complex.Cells, (∀ q, q = p) ∧ p.dim = n ∧ p.type = o

theorem HasSingleCell.exists_attachment {X : PointedFiniteGComplex G} {n : ℕ} {o : OrbitType G}
    (h : X.HasSingleCell n o) :
    ∃ (c : GCellAttachment.{u, u, u} G {X.pt} (univ : Set X.space) n) (i : c.ι), (∀ i', i' = i) ∧
      OrbitType.mk (c.isotropy i) = o := by
  obtain ⟨⟨m, i⟩, hp, rfl, rfl⟩ := h
  have hcell : ∀ k (j : X.complex.cell k), k = m := fun k j ↦ congrArg Sigma.fst (hp ⟨k, j⟩)
  have h1 : X.complex.skeletonLT m = {X.pt} := by
    refine Subset.antisymm (fun x hx ↦ ?_) (X.complex.base_subset_skeletonLT m)
    refine (X.complex.mem_base_or_exists_mem_openCell hx).resolve_right ?_
    rintro ⟨k, hk, j, -⟩
    exact hk.ne (hcell k j)
  have h2 : X.complex.skeletonLT (m + 1) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    rcases X.complex.mem_iff.1 (mem_univ x) with hx | ⟨k, j, hj⟩
    · exact X.complex.base_subset_skeletonLT _ hx
    · obtain rfl := hcell k j
      exact X.complex.openCell_subset_skeletonLT _ j hj
  have key : ∀ {A B : Set X.space} (c : GCellAttachment.{u, u, u} G A B m) (i : c.ι),
      (∀ i', i' = i) → A = {X.pt} → B = univ →
        ∃ (c' : GCellAttachment.{u, u, u} G {X.pt} (univ : Set X.space) m) (i' : c'.ι),
          (∀ i'', i'' = i') ∧ OrbitType.mk (c'.isotropy i') = OrbitType.mk (c.isotropy i) := by
    rintro A B c i hi rfl rfl
    exact ⟨c, i, hi, rfl⟩
  refine key (X.complex.cells m) i (fun i' ↦ ?_) h1 h2
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hp ⟨m, i'⟩)).2

/-- Two pointed complexes with one cell, of the same dimension and type, are pointed
`G`-homeomorphic, hence pointed `G`-homotopy equivalent. -/
theorem HasSingleCell.homotopyEquivalent [IsTopologicalGroup G] {X Y : PointedFiniteGComplex G}
    {n : ℕ} {o : OrbitType G} (hX : X.HasSingleCell n o) (hY : Y.HasSingleCell n o) :
    HomotopyEquivalent X Y := by
  obtain ⟨c, i, hi, hci⟩ := hX.exists_attachment
  obtain ⟨d, j, hj, hdj⟩ := hY.exists_attachment
  obtain ⟨e, he, hpt⟩ := c.exists_homeomorph_of_unique d X.complex.isClosed_base
    Y.complex.isClosed_base hi hj (hci.trans hdj.symm)
  exact .of_homeomorph e he hpt

/-- The cell sum of a complex with one cell. -/
theorem HasSingleCell.cellSum_eq {X : PointedFiniteGComplex G} {n : ℕ} {o : OrbitType G}
    (h : X.HasSingleCell n o) {M : Type*} [AddCommGroup M] (w : OrbitType G → M) :
    X.cellSum w = (-1 : ℤ) ^ n • w o := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  have : Unique X.complex.Cells := ⟨⟨p⟩, hp⟩
  rw [cellSum, RelGCWComplex.cellSum, finsum_unique, hp default]

/-- A pointed complex without cells is a point. -/
theorem eq_pt_of_isEmpty {X : PointedFiniteGComplex G} [IsEmpty X.complex.Cells] (x : X.space) :
    x = X.pt :=
  (X.complex.mem_iff.1 (mem_univ x)).resolve_right fun ⟨n, j, _⟩ ↦
    isEmptyElim (⟨n, j⟩ : X.complex.Cells)

/-- `(G/H)⁺` has one cell, of dimension `0` and type `(H)`. -/
theorem hasSingleCell_plus_orbit [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G)
    (hH : IsClosed (H : Set G)) :
    (FiniteGComplex.orbit H hH).plus.HasSingleCell 0 (OrbitType.mk H) := by
  obtain ⟨p, hp, h1, h2⟩ := orbitComplex_cells H hH
  obtain ⟨e, he⟩ := RelGCWComplex.exists_cellsEquiv_quotient
    (FiniteGComplex.orbit H hH).complex.isSubcomplex_base
  let q := e.symm ⟨p, by rw [compl_empty]; exact subset_univ _⟩
  have hq : (e q).1 = p := by rw [e.apply_symm_apply]
  refine ⟨q, fun q' ↦ e.injective (Subtype.ext ((hp _).trans hq.symm)), ?_, ?_⟩
  · rw [← h1, ← hq]
    exact (he q).1.symm
  · rw [← h2, ← hq]
    exact (he q).2.1.symm

end PointedFiniteGComplex

end TopComb
