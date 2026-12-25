module

public import TopComb.Index.SubmanifoldThom.ChartValue
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TopComb.Index.EquivHopf.BundleChart
public import TauCeti.AlgebraicTopology.Cohomology.Excision

/-!
# The Thom class of an oriented submanifold with a tube

Let `i : N → M` be an embedding of oriented manifolds of codimension `k`. A class of
`H^k(M, M ∖ N)` is the Thom class of `N` if it has value one on the normal fibre of every positive
adapted chart. When `N` is closed in `M` and has a neighbourhood homeomorphic to the total space of
a vector bundle over `N`, with `N` as the zero section, the Thom class exists and is unique. The
Thom class is natural for open subsets.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory TopPair Set Module TauCeti Topology TopComb.EquivHopf
open CartesianMonoidalCategory

namespace TopComb.SubmanifoldThom

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

section Charts

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Reversing the first and the product orientation keeps the ordered product condition. -/
theorem cupOriented_neg {X Y : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    [T2Space Y] {p q n : ℕ} {h : p + q = n} {x : X} {y : Y} {s : LocalOrientation X x p}
    {t : LocalOrientation Y y q} {w : LocalOrientation (X × Y) (x, y) n}
    (hw : CupOriented h s t w) : CupOriented h (-s) t (-w) := by
  intro a b ha hb
  rw [LocalOrientation.coe_neg, map_neg] at ha
  have h₁ := hw (-a) b (by rw [map_neg]; exact ha) hb
  have h₂ : pointCup h (-a) b = -pointCup h a b := by
    unfold pointCup
    rw [map_neg]
    rfl
  rw [h₂, map_neg] at h₁
  rw [LocalOrientation.coe_neg, map_neg]
  exact h₁

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [ChartedSpace E N] [ChartedSpace (F × E) M]
  {i : C(N, M)} {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))}

/-- Every pair of compatible charts carries an orientation of the normal space for which it is
positive. -/
theorem exists_adaptedChart (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F) {x : N}
    {g : C(E, N)} (hg : IsOpenEmbedding g) (hx : g 0 = x) {j : C(F × E, M)} (hj : IsOpenEmbedding j)
    (h0 : ∀ y, j (0, y) = i (g y)) (hoff : ∀ z : F × E, z.1 ≠ 0 → j z ∉ range i) :
    ∃ c : AdaptedChart i o w x, c.g = g ∧ c.j = j := by
  obtain ⟨X, _, _, _, _, _, f, hf, ⟨u⟩⟩ := exists_oriented_compactification F hF
  let s := u.comap hf
  obtain ⟨w', hw'⟩ := exists_cupOriented_model hE hF s (o.comap hg)
  rcases HomologicalOrientation.eq_or_eq_neg rfl w' (w.comap hj) with h | h
  · exact ⟨⟨s, g, hg, hx, j, hj, h0, hoff, h ▸ hw' 0 0⟩, rfl, rfl⟩
  · exact ⟨⟨-s, g, hg, hx, j, hj, h0, hoff, h ▸ cupOriented_neg (hw' 0 0)⟩, rfl, rfl⟩

/-- A positive chart is positive at each point of its zero section, with the same orientation of
the normal space. -/
theorem AdaptedChart.exists_recentre (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F) {x : N}
    (c : AdaptedChart i o w x) (y : E) :
    ∃ c' : AdaptedChart i o w (c.g y), c'.s = c.s ∧ ∀ v, c'.j (v, 0) = c.j (v, y) := by
  let τ : C(E, E) := ⟨fun u => u + y, by fun_prop⟩
  have hτ : IsOpenEmbedding τ := (Homeomorph.addRight y).isOpenEmbedding
  have hid : IsOpenEmbedding (ContinuousMap.id F) := IsOpenEmbedding.id
  have hpos := cupOriented_comap_model hid hτ c.s (o.comap c.isOpenEmbedding_g)
    (w.comap c.isOpenEmbedding_j) 0 0 (cupOriented_model hE hF c.pos _ _)
  have h0 : τ 0 = y := zero_add y
  refine ⟨{
    s := c.s
    g := c.g.comp τ
    isOpenEmbedding_g := c.isOpenEmbedding_g.comp hτ
    center := congrArg c.g h0
    j := c.j.comp ((ContinuousMap.id F).prodMap τ)
    isOpenEmbedding_j := c.isOpenEmbedding_j.comp (hid.prodMap hτ)
    zero := fun u => c.zero (τ u)
    off := fun z hz => c.off _ hz
    pos := ?_ }, rfl, fun v => congrArg c.j (show (v, τ 0) = (v, y) from Prod.ext rfl h0)⟩
  rw [o.comap_comap c.isOpenEmbedding_g hτ, w.comap_comap c.isOpenEmbedding_j,
    show c.s.comap hid = c.s from c.s.comap_id] at hpos
  exact hpos

variable (i o w) in
/-- **The Thom class of an oriented submanifold**: a class of `(M, M ∖ N)` in the degree of the
codimension with value one on the normal fibre of every positive adapted chart. -/
def IsThomClass (t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ
    intCoeff (finrank ℝ F)) : Prop :=
  ∀ x (c : AdaptedChart i o w x), c.value t = 1

/-- **Naturality of the Thom class** for open embeddings of the ambient manifold and of the
submanifold. -/
theorem IsThomClass.comap {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology
    intCoeff ℤ intCoeff (finrank ℝ F)} (ht : IsThomClass i o w t)
    {M' N' : Type} [TopologicalSpace M'] [TopologicalSpace N'] [T2Space M'] [T2Space N']
    [ChartedSpace E N'] [ChartedSpace (F × E) M'] {i' : C(N', M')} {a : C(N', N)} {b : C(M', M)}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hab : ∀ y, i (a y) = b (i' y))
    (hr : MapsTo b (range i')ᶜ (range i)ᶜ) :
    IsThomClass i' (o.comap ha) (w.comap hb)
      (TopPair.singularCohomologyMap (ofSubsetMap (TopCat.ofHom b) hr) (finrank ℝ F) t) := by
  intro x c
  let c' : AdaptedChart i o w (a x) :=
    { s := c.s
      g := a.comp c.g
      isOpenEmbedding_g := ha.comp c.isOpenEmbedding_g
      center := congrArg a c.center
      j := b.comp c.j
      isOpenEmbedding_j := hb.comp c.isOpenEmbedding_j
      zero := fun y => (congrArg b (c.zero y)).trans (hab _).symm
      off := fun z hz => hr (c.off z hz)
      pos := by
        have h := c.pos
        rw [o.comap_comap ha c.isOpenEmbedding_g, w.comap_comap hb c.isOpenEmbedding_j] at h
        exact h }
  have hf : c'.fibre = c.fibre ≫ ofSubsetMap (TopCat.ofHom b) hr :=
    (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by ext v; rfl)).symm
  have h := ht _ c'
  unfold AdaptedChart.value at h ⊢
  rw [hf, TopPair.singularCohomologyMap_comp_apply] at h
  exact h

/-- The part of a submanifold in an open subset of the ambient manifold. -/
def restrictInclusion (i : C(N, M)) (U : TopologicalSpace.Opens M) : C(U.comap i, U) :=
  ⟨fun x => ⟨i x, x.2⟩, by fun_prop⟩

/-- For an open subset `U` of the ambient manifold the Thom class restricts to the Thom class of
the part of the submanifold in `U`. -/
theorem IsThomClass.restrict {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology
    intCoeff ℤ intCoeff (finrank ℝ F)} (ht : IsThomClass i o w t)
    (U : TopologicalSpace.Opens M) :
    IsThomClass (restrictInclusion i U)
      (o.comap (U.comap i).isOpen.isOpenEmbedding_subtypeVal)
      (w.comap U.isOpen.isOpenEmbedding_subtypeVal)
      (TopPair.singularCohomologyMap (ofSubsetMap (X := TopCat.of U)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
        (show MapsTo Subtype.val (range (restrictInclusion i U))ᶜ (range i)ᶜ from
          fun z hz ⟨y, hy⟩ => hz ⟨⟨y, show i y ∈ U from hy ▸ z.2⟩, Subtype.ext hy⟩))
        (finrank ℝ F) t) :=
  ht.comap (i' := restrictInclusion i U) (a := ⟨Subtype.val, continuous_subtype_val⟩)
    (b := ⟨Subtype.val, continuous_subtype_val⟩) (U.comap i).isOpen.isOpenEmbedding_subtypeVal
    U.isOpen.isOpenEmbedding_subtypeVal (fun _ => rfl) _

/-- The normal fibre restriction of a class with value one is the generator. -/
theorem AdaptedChart.fibre_eq_of_value {x : N} (c : AdaptedChart i o w x)
    {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F)} (h : c.value t = 1) :
    TopPair.singularCohomologyMap c.fibre (finrank ℝ F) t =
      (c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0) := by
  rw [c.fibre_eq, h, one_smul]

/-- A class restricting to the generator has value one. -/
theorem AdaptedChart.value_of_fibre_eq {x : N} (c : AdaptedChart i o w x)
    {t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F)}
    (h : TopPair.singularCohomologyMap c.fibre (finrank ℝ F) t =
      (c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) : c.value t = 1 := by
  unfold value
  rw [h]
  exact congrArg ULift.down ((c.s 0).kronecker_cohomologyClass _ _)

end Charts

/-! ### Tubes -/

section Tube

variable {M N F : Type} [TopologicalSpace M] [TopologicalSpace N] {Z : N → Type}
  [TopologicalSpace (TotalSpace F Z)] [∀ b, AddCommMonoid (Z b)]
  {i : C(N, M)} {Φ : C(TotalSpace F Z, M)}

/-- A tube around a submanifold: an open embedding of the total space of a vector bundle, extending
the embedding of the submanifold as the zero section. -/
structure IsTube (i : C(N, M)) (Φ : C(TotalSpace F Z, M)) : Prop where
  isOpenEmbedding : IsOpenEmbedding Φ
  zero : ∀ x, Φ (zeroSection F Z x) = i x

namespace IsTube

/-- Nonzero vectors of the tube lie off the submanifold. -/
theorem mapsTo (h : IsTube i Φ) : MapsTo Φ (zeroSectionCompl F Z) (range i)ᶜ := by
  rintro v hv ⟨x, hx⟩
  rw [zeroSectionCompl_eq_compl_range] at hv
  exact hv ⟨x, h.isOpenEmbedding.injective ((h.zero x).trans hx)⟩

/-- The tube as a map of pairs. -/
def pairMap (h : IsTube i Φ) : thomPair F Z ⟶ ofSubset (X := TopCat.of M) (range i)ᶜ :=
  ofSubsetMap (TopCat.ofHom Φ) h.mapsTo

/-- Excision: the cohomology of `(M, M ∖ N)` is that of the tube relative to its nonzero
vectors. -/
theorem isIso_singularCohomologyMap (h : IsTube i Φ) (hi : IsClosed (range i)) (p : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := intCoeff) (M := intCoeff) (k := ℤ) h.pairMap p) := by
  have hf : TopPair.Hom.fst h.pairMap = TopCat.ofHom Φ := ofSubsetMap_fst _ _
  refine TopPair.isIso_singularCohomologyMap_of_open_cover h.pairMap
    (by rw [hf]; exact h.isOpenEmbedding.isEmbedding) ?_ ![(range i)ᶜ, range Φ] ?_ ?_ ?_ p
  · rintro v ⟨z, hz⟩
    rw [hf] at hz
    have hv : v ∈ zeroSectionCompl F Z := by
      rw [zeroSectionCompl_eq_compl_range]
      rintro ⟨x, rfl⟩
      exact z.property ⟨x, (h.zero x).symm.trans hz.symm⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · intro k
    fin_cases k
    exacts [hi.isOpen_compl, h.isOpenEmbedding.isOpen_range]
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range i
    · obtain ⟨y, rfl⟩ := hx
      exact mem_iUnion.mpr ⟨1, (show i y ∈ range Φ from ⟨_, h.zero y⟩)⟩
    exact mem_iUnion.mpr ⟨0, hx⟩
  · intro k
    fin_cases k
    · exact Or.inl fun x hx => ⟨⟨x, hx⟩, rfl⟩
    rw [hf]
    exact Or.inr Subset.rfl

/-- The submanifold of a tube is embedded injectively. -/
theorem injective (h : IsTube i Φ) : Function.Injective i := fun x y hxy =>
  congrArg TotalSpace.proj (h.isOpenEmbedding.injective
    ((h.zero x).trans (hxy.trans (h.zero y).symm)))

end IsTube

end Tube

section TubeClass

variable {M N E F : Type} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace (F × E) M]
  {Z : N → Type} [TopologicalSpace (TotalSpace F Z)]
  [∀ b, AddCommMonoid (Z b)] [∀ b, Module ℝ (Z b)] [∀ b, TopologicalSpace (Z b)]
  [FiberBundle F Z] [VectorBundle ℝ F Z]
  {i : C(N, M)} {Φ : C(TotalSpace F Z, M)}
  {o : HomologicalOrientation N E (finrank ℝ E)}
  {w : HomologicalOrientation M (F × E) (finrank ℝ (F × E))}

namespace IsTube

omit [VectorBundle ℝ F Z] in
/-- The normal fibre of a chart given by a linear trivialization, as a map of pairs. -/
theorem fibre_eq (h : IsTube i Φ) {x : N} (c : AdaptedChart i o w x) (L : Z x ≃L[ℝ] F)
    (hc : ∀ v, c.j (v, 0) = Φ (TotalSpace.mk x (L.symm v))) :
    c.fibre = L.complZeroPairIso.inv ≫ fiberThomPairMap F Z x ≫ h.pairMap := by
  have h₁ : fiberThomPairMap F Z x ≫ h.pairMap =
      ofSubsetMap
        (TopCat.ofHom (Φ.comp ⟨TotalSpace.mk x, FiberBundle.continuous_totalSpaceMk F Z x⟩))
        (h.mapsTo.comp fun _ hx => mem_zeroSectionCompl.2 hx) := by
    rw [fiberThomPairMap_eq_ofSubsetMap]
    exact ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ rfl
  rw [h₁, ContinuousLinearEquiv.complZeroPairIso_inv]
  refine (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_).symm
  ext v
  exact (hc v).symm

/-- Positive charts of a tube from linear trivializations of the bundle, near each point. -/
theorem exists_chart (h : IsTube i Φ) (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    (e : Trivialization F (π F Z)) [e.IsLinear ℝ] {x : N} (hx : x ∈ e.baseSet) :
    ∃ c : AdaptedChart i o w x, (∀ y, c.g y ∈ e.baseSet) ∧
      ∀ y b (hb : b ∈ e.baseSet), c.g y = b → ∀ v, c.j (v, y) = Φ (TotalSpace.mk b
        ((e.continuousLinearEquivAt ℝ b hb).symm v)) := by
  obtain ⟨f, hf, y, hy⟩ := exists_full_chart E x
  have hn : f ⁻¹' e.baseSet ∈ 𝓝 y :=
    f.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds (hy ▸ hx))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨ρ, hρ, hρ0, hρr⟩ := exists_isOpenEmbedding_ball E hr
  let τ : C(E, E) := ⟨fun u => ρ u + y, by fun_prop⟩
  have hτ : IsOpenEmbedding τ := (Homeomorph.addRight y).isOpenEmbedding.comp hρ
  have hg : IsOpenEmbedding (f.comp τ) := hf.comp hτ
  have hgb : ∀ u, (f.comp τ) u ∈ e.baseSet := fun u => hb (by
    have := hρr u
    simp only [Metric.mem_ball, dist_zero_right] at this
    simpa [τ, Metric.mem_ball, dist_eq_norm] using this)
  have h0 : (f.comp τ) 0 = x := by
    change f (ρ 0 + y) = x
    rw [hρ0, zero_add, hy]
  have hoff : ∀ z : F × E, z.1 ≠ 0 → Φ.comp (bundleChart e hg hgb) z ∉ range i := by
    rintro ⟨v, u⟩ hv
    refine h.mapsTo (mem_zeroSectionCompl.mpr ?_)
    exact ((e.continuousLinearEquivAt ℝ _ (hgb u)).symm.map_ne_zero_iff).mpr hv
  obtain ⟨c, hcg, hcj⟩ := exists_adaptedChart (o := o) (w := w) hE hF hg h0
    (h.isOpenEmbedding.comp (isOpenEmbedding_bundleChart e hg hgb))
    (fun u => (congrArg Φ (bundleChart_zero e hg hgb u)).trans (h.zero _)) hoff
  refine ⟨c, fun u => hcg ▸ hgb u, ?_⟩
  rintro u b hbb hub v
  rw [hcg] at hub
  subst hub
  rw [hcj]
  rfl

omit [FiberBundle F Z] [VectorBundle ℝ F Z] in
/-- The generators of the fibres given by positive charts agree along each such chart. -/
theorem generator_compatible (h : IsTube i Φ) (hE : 0 < finrank ℝ E) (hF : 0 < finrank ℝ F)
    {x : N} (c₀ c : AdaptedChart i o w x) (L₀ L : Z x ≃L[ℝ] F)
    (h₀ : ∀ v, c₀.j (v, 0) = Φ (TotalSpace.mk x (L₀.symm v)))
    (h₁ : ∀ v, c.j (v, 0) = Φ (TotalSpace.mk x (L.symm v))) :
    TopPair.singularCohomologyMap L₀.complZeroPairIso.hom (finrank ℝ F)
        ((c₀.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) =
      TopPair.singularCohomologyMap L.complZeroPairIso.hom (finrank ℝ F)
        ((c.s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0)) := by
  let φ : C(F, F) := ⟨fun v => L₀ (L.symm v), by fun_prop⟩
  have hm : MapsTo φ {0}ᶜ {0}ᶜ := fun v hv =>
    L₀.map_ne_zero_iff.mpr (L.symm.map_ne_zero_iff.mpr hv)
  have hg := AdaptedChart.generator_eq hE hF h.injective c₀ c φ (fun v => by
    rw [h₀, h₁]
    exact congrArg (fun u => Φ (TotalSpace.mk x u)) (L₀.symm_apply_apply _)) hm
  have hp : L₀.complZeroPairIso.hom =
      L.complZeroPairIso.hom ≫ ofSubsetMap (TopCat.ofHom φ) hm := by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom, ContinuousLinearEquiv.complZeroPairIso_hom]
    refine (ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_).symm
    ext v
    exact congrArg L₀ (L.symm_apply_apply v)
  rw [hp, TopPair.singularCohomologyMap_comp_apply, hg]

/-- **Uniqueness of the Thom class** of a closed oriented submanifold with a tube. -/
theorem eq_of_isThomClass (h : IsTube i Φ) (hi : IsClosed (range i)) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F) {t t' : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology
      intCoeff ℤ intCoeff (finrank ℝ F)} (ht : IsThomClass i o w t) (ht' : IsThomClass i o w t') :
    t = t' := by
  have := h.isIso_singularCohomologyMap hi (finrank ℝ F)
  apply (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := intCoeff) (M := intCoeff) (k := ℤ) h.pairMap
      (finrank ℝ F))).1
  apply singularCohomology_thomPair_ext
  intro b
  let e := trivializationAt F Z b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F Z b
  obtain ⟨c, -, hc⟩ := h.exists_chart (o := o) (w := w) hE hF e hb
  let L := e.continuousLinearEquivAt ℝ b hb
  have hf := h.fibre_eq c L (hc 0 b hb c.center)
  have h₁ := (c.fibre_eq_of_value (ht b c)).trans (c.fibre_eq_of_value (ht' b c)).symm
  rw [hf, TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply,
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply] at h₁
  have h₂ := congrArg (TopPair.singularCohomologyMap L.complZeroPairIso.hom (finrank ℝ F)) h₁
  have key (z : (pointPair (0 : Z b)).singularCohomology intCoeff ℤ intCoeff (finrank ℝ F)) :
      TopPair.singularCohomologyMap L.complZeroPairIso.hom (finrank ℝ F)
        (TopPair.singularCohomologyMap L.complZeroPairIso.inv (finrank ℝ F) z) = z := by
    rw [← TopPair.singularCohomologyMap_comp_apply, Iso.hom_inv_id,
      TopPair.singularCohomologyMap_id]
    rfl
  exact (key _).symm.trans (h₂.trans (key _))

/-- **Existence of the Thom class** of a closed oriented submanifold with a tube. -/
theorem exists_isThomClass (h : IsTube i Φ) (hi : IsClosed (range i)) (hE : 0 < finrank ℝ E)
    (hF : 0 < finrank ℝ F) :
    ∃ t : (ofSubset (X := TopCat.of M) (range i)ᶜ).singularCohomology intCoeff ℤ intCoeff
      (finrank ℝ F), IsThomClass i o w t := by
  have hm (b : N) : b ∈ (trivializationAt F Z b).baseSet := mem_baseSet_trivializationAt F Z b
  choose c hcb hc using fun b => h.exists_chart (o := o) (w := w) hE hF
    (trivializationAt F Z b) (hm b)
  let L (b : N) := (trivializationAt F Z b).continuousLinearEquivAt ℝ b (hm b)
  obtain ⟨u, hu⟩ := exists_singularCohomology_thomPair_fiber (F := F) (E := Z)
    (R := intCoeff) (M := intCoeff) (k := ℤ)
    (fun b => TopPair.singularCohomologyMap (L b).complZeroPairIso.hom (finrank ℝ F)
      (((c b).s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0))) (by
    intro x
    obtain ⟨u, hu⟩ := (trivializationAt F Z x).exists_singularCohomology_thomPairOver_fiber ℝ
      (W := range (c x).g) (range_subset_iff.mpr (hcb x)) (R := intCoeff) (M := intCoeff)
      (k := ℤ) (((c x).s 0).cohomologyClass (chartAt F 0) (mem_chart_source F 0))
    refine ⟨range (c x).g, (c x).isOpenEmbedding_g.isOpen_range, ⟨0, (c x).center⟩,
      ⟨trivializationAt F Z x, inferInstance, range_subset_iff.mpr (hcb x)⟩, u, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [hu _ (mem_range_self y)]
    obtain ⟨c', hs, hj⟩ := (c x).exists_recentre hE hF y
    have hg := h.generator_compatible hE hF c' (c ((c x).g y)) _ (L ((c x).g y))
      (fun v => (hj v).trans (hc x y _ (hcb x y) rfl v))
      (hc _ 0 _ (hm _) (c _).center)
    rw [hs] at hg
    exact hg)
  have := h.isIso_singularCohomologyMap hi (finrank ℝ F)
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso
    (TopPair.singularCohomologyMap (R := intCoeff) (M := intCoeff) (k := ℤ) h.pairMap
      (finrank ℝ F))).2 u
  refine ⟨t, fun x c' => ?_⟩
  rw [AdaptedChart.value_eq hE hF h.injective (c x) c']
  apply AdaptedChart.value_of_fibre_eq
  rw [h.fibre_eq (c x) (L x) (hc x 0 x (hm x) (c x).center),
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCohomologyMap_comp_apply, ht, hu,
    ← TopPair.singularCohomologyMap_comp_apply, Iso.inv_hom_id, TopPair.singularCohomologyMap_id]
  rfl

end IsTube

end TubeClass

end TopComb.SubmanifoldThom
