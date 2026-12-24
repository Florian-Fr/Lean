module

public import TopComb.Cech.CupProduct
public import TopComb.Cech.SmithNaturality
public import TopComb.Cech.DoubleCoverTrivial

@[expose] public section

/-!
# Double covers and `Ȟ¹(X; ℤ₂)`

For a paracompact Hausdorff space `X`, `Ȟ¹(X; ℤ₂) = 0` exactly when every double cover of `X` is
trivial (`Cech.subsingleton_cohomology_one_iff`). A `1`-cocycle of the nerve of an open covering
describes a double cover, and a section of it makes the cocycle a coboundary on a refinement
(`Cech.TrivialDoubleCoversOn.subsingleton_cohomology_one`, for every space). Conversely a double
cover of a paracompact Hausdorff space is described by a cocycle of the nerve of a covering by
open sets on whose intersections the transition functions are constant
(`Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one`).
-/

noncomputable section

open Set Filter Topology CategoryTheory Limits AbstractSimplicialComplex TauCeti

namespace TopComb.Smith

universe u

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι}

/-- The `1`-cochain with values `c v w` on the edges `v < w`. -/
def edgeCochain (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (c : ι → ι → ZMod 2) :
    (relChainComplex K L (ZMod 2)).X 1 ⟶ fieldCoeff.{0, u} (ZMod 2) :=
  ModuleCat.ofHom (Finsupp.linearCombination (ZMod 2) fun e : RelCell K L 1 =>
    (ULift.up (c (e.cell.vertexEmbedding 0) (e.cell.vertexEmbedding 1)) : ULift.{u} (ZMod 2)))

/-- The `0`-cochain with values `b v` on the vertices. -/
def vertexCochain (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (b : ι → ZMod 2) :
    (relChainComplex K L (ZMod 2)).X 0 ⟶ fieldCoeff.{0, u} (ZMod 2) :=
  ModuleCat.ofHom (Finsupp.linearCombination (ZMod 2) fun e : RelCell K L 0 =>
    (ULift.up (b (e.cell.vertexEmbedding 0)) : ULift.{u} (ZMod 2)))

theorem cochainHom_edgeCochain (c : ι → ι → ZMod 2) (e : RelCell K L 1) :
    cochainHom (edgeCochain K L c) (Finsupp.single e 1) =
      ULift.up (c (e.cell.vertexEmbedding 0) (e.cell.vertexEmbedding 1)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]

theorem cochainHom_vertexCochain (b : ι → ZMod 2) (e : RelCell K L 0) :
    cochainHom (vertexCochain K L b) (Finsupp.single e 1) =
      ULift.up (b (e.cell.vertexEmbedding 0)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]

/-- The value of `Smith.edgeCochain` on an ordered edge, for symmetric values that vanish on the
diagonal. -/
theorem tupleEval_edgeCochain {c : ι → ι → ZMod 2} (hL : ∀ s, s ∉ L) {g : Fin 2 → ι}
    (hs : c (g 0) (g 1) = c (g 1) (g 0)) (h0 : g 0 = g 1 → c (g 0) (g 1) = 0)
    (hg : Finset.univ.image g ∈ K) :
    tupleEval (edgeCochain K L c) g = ULift.up (c (g 0) (g 1)) := by
  by_cases hinj : Function.Injective g
  · obtain ⟨e, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      map_zsmul, map_zsmul, RelChain.proj_single_of_notMem (hL _), cochainHom_edgeCochain]
    have h1 : ∀ x : ULift.{u} (ZMod 2), ((σ.sign : ℤˣ) : ℤ) • x = x := fun x => by
      rcases Int.units_eq_one_or σ.sign with h | h
      · rw [h, Units.val_one, one_smul]
      · rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul]
        exact congrArg ULift.up (ZMod.neg_eq_self_mod_two _)
    refine (h1 _).trans ?_
    congr 1
    simp only [Function.comp_apply]
    have : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      generalize σ 0 = i at *
      generalize σ 1 = j at *
      fin_cases i <;> fin_cases j <;> simp_all
    rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · simpa [h, h'] using hs.symm
  · rw [tupleEval, OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero,
      map_zero]
    have : g 0 = g 1 := by
      by_contra h
      refine hinj fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> simp_all
    rw [h0 this]
    rfl

/-- The value of `Smith.vertexCochain` on a vertex. -/
theorem tupleEval_vertexCochain {b : ι → ZMod 2} (hL : ∀ s, s ∉ L) {g : Fin 1 → ι}
    (hg : Finset.univ.image g ∈ K) :
    tupleEval (vertexCochain K L b) g = ULift.up (b (g 0)) := by
  obtain ⟨e, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp
    (Function.injective_of_subsingleton g) hg
  have : Subsingleton (Equiv.Perm (Fin (0 + 1))) :=
    inferInstanceAs (Subsingleton (Equiv.Perm (Fin 1)))
  obtain rfl : σ = 1 := Subsingleton.elim _ _
  rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
    map_zsmul, map_zsmul, RelChain.proj_single_of_notMem (hL _), cochainHom_vertexCochain]
  simp

/-- The coboundary of a `1`-cochain on a triple. -/
theorem tupleEval_d_edge {M : ModuleCat.{u} (ZMod 2)}
    (φ : (relChainComplex K L (ZMod 2)).X 1 ⟶ M) {a b c : ι}
    (h : Finset.univ.image ![a, b, c] ∈ K) :
    tupleEval ((relChainComplex K L (ZMod 2)).d 2 1 ≫ φ) ![a, b, c] =
      tupleEval φ ![b, c] - tupleEval φ ![a, c] + tupleEval φ ![a, b] := by
  rw [tupleEval_d φ h, Fin.sum_univ_three]
  have h0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by ext i; fin_cases i <;> rfl
  have h1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by ext i; fin_cases i <;> rfl
  have h2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by ext i; fin_cases i <;> rfl
  rw [h0, h1, h2]
  simp [sub_eq_add_neg, ZModModule.neg_eq_self]

/-- The coboundary of a `0`-cochain on an edge. -/
theorem tupleEval_d_vertex {M : ModuleCat.{u} (ZMod 2)}
    (φ : (relChainComplex K L (ZMod 2)).X 0 ⟶ M) {g : Fin 2 → ι}
    (h : Finset.univ.image g ∈ K) :
    tupleEval ((relChainComplex K L (ZMod 2)).d 1 0 ≫ φ) g =
      tupleEval φ ![g 1] - tupleEval φ ![g 0] := by
  rw [tupleEval_d φ h, Fin.sum_univ_two]
  have h0 : g ∘ (0 : Fin 2).succAbove = ![g 1] := by ext i; fin_cases i; rfl
  have h1 : g ∘ (1 : Fin 2).succAbove = ![g 0] := by ext i; fin_cases i; rfl
  rw [h0, h1]
  simp [sub_eq_add_neg, ZModModule.neg_eq_self]

open TauCeti.ChainComplex in
/-- **Vanishing of a pulled back class** in degree one: the pullback of the class of a cocycle `a`
vanishes exactly when the pulled back cocycle is a coboundary. -/
theorem cohomologyMap_homologyπ_eq_zero_iff {κ : Type u} [LinearOrder κ]
    {K' : AbstractSimplicialComplex κ} {L' : PreAbstractSimplicialComplex κ}
    {M : ModuleCat.{u} (ZMod 2)}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex) (hf : ∀ ⦃s : Finset ι⦄, s ∈ L → s.image f ∈ L')
    (a : (relCochainComplex K' L' (ZMod 2) M).cycles 1) :
    (cohomologyMap (relChainComplexMap (ZMod 2) f hf) M 1).hom
        ((relCochainComplex K' L' (ZMod 2) M).homologyπ 1 a) = 0 ↔
      ∃ β : (relChainComplex K L (ZMod 2)).X 0 ⟶ M,
        (relChainComplexMap (ZMod 2) f hf).f 1 ≫ (relCochainComplex K' L' (ZMod 2) M).iCycles 1 a =
          (relChainComplex K L (ZMod 2)).d 1 0 ≫ β := by
  rw [homologyMap_linearYonedaFunctor_map_homologyπ_apply,
    (relCochainComplex K L (ZMod 2) M).moduleCat_homologyπ_eq_zero_iff
      (CochainComplex.prev_nat_succ 0)]
  refine exists_congr fun β => ?_
  rw [← (HomologicalComplex.moduleCat_iCycles_injective
    (relCochainComplex K L (ZMod 2) M) 1).eq_iff,
    HomologicalComplex.moduleCat_iCycles_toCycles_apply,
    iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  exact eq_comm

end TopComb.Smith

namespace TopComb.Cech

universe u

open GCovering TauCeti.ChainComplex

variable {X : Type u} [TopologicalSpace X]

/-- The nerve of a covering relative to `∅` has no faces in the subcomplex. -/
theorem notMem_subnerve_empty (𝒰 : Covering X) (s : Finset 𝒰.Vertex) : s ∉ 𝒰.subnerve .rel ∅ :=
  fun h => by
    obtain ⟨-, x, -, hx⟩ := h
    exact hx

/-- The cochains of the nerve of a covering with coefficients in `ZMod 2`. -/
abbrev nerveCochains (𝒰 : Covering X) :=
  Smith.relCochainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) (ZMod 2) (Smith.fieldCoeff.{0, u} (ZMod 2))

/-- Points of a common member span faces of the nerve. -/
theorem image_univ_mem_nerve {𝒰 : Covering X} {n : ℕ} {g : Fin (n + 1) → 𝒰.Vertex} {x : X}
    (hx : ∀ i, x ∈ (g i).val) : Finset.univ.image g ∈ 𝒰.nerve := by
  refine mem_nerve.2 ⟨Finset.univ_nonempty.image g, x, mem_iInter₂.2 fun V hV => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hV
  exact hx i

/-- **Trivial double covers give `Ȟ¹(X; ℤ₂) = 0`**: a `1`-cocycle `c` of the nerve of `𝒰` gives
the double cover with sheets `y ↦ c(U_x, U_y)`, `U_x` a chosen member containing `x`; a section
makes `c` a coboundary on the covering by the open sets on which the sheets are constant. -/
theorem TrivialDoubleCoversOn.subsingleton_cohomology_one
    (h : TrivialDoubleCoversOn (univ : Set X)) :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) := by
  classical
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨𝒰, y, rfl⟩ := exists_toCohomology_eq z
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 1 y
  set φ := (nerveCochains 𝒰).iCycles 1 a with hφdef
  have hφ : (Smith.relChainComplex 𝒰.nerve (𝒰.subnerve .rel ∅) (ZMod 2)).d 2 1 ≫ φ = 0 :=
    d_comp_linearYonedaObj_iCycles _ _ a
  let c : 𝒰.Vertex → 𝒰.Vertex → ZMod 2 := fun V W => (Smith.tupleEval φ ![V, W]).down
  have hc : ∀ (V₀ V₁ V₂ : 𝒰.Vertex) (x : X), x ∈ V₀.val → x ∈ V₁.val → x ∈ V₂.val →
      c V₁ V₂ - c V₀ V₂ + c V₀ V₁ = 0 := by
    intro V₀ V₁ V₂ x h0 h1 h2
    have hK : Finset.univ.image ![V₀, V₁, V₂] ∈ 𝒰.nerve :=
      image_univ_mem_nerve (x := x) (by intro i; fin_cases i <;> assumption)
    have h3 := Smith.tupleEval_d_edge φ hK
    rw [hφ, Smith.tupleEval_zero] at h3
    exact (congrArg ULift.down h3).symm
  have hc0 : ∀ V : 𝒰.Vertex, c V V = 0 := fun V => by
    obtain ⟨x, hx⟩ := V.nonempty
    simpa using hc V V V x hx hx hx
  have hi : ∀ x : X, ∃ V : 𝒰.Vertex, x ∈ V.val := fun x => by
    obtain ⟨U, hU, hx⟩ := 𝒰.exists_mem x
    exact ⟨⟨U, hU, x, hx⟩, hx⟩
  choose i hi using hi
  let t : X → X → ZMod 2 := fun x y => c (i x) (i y)
  obtain ⟨m, hm⟩ := h t fun x _ => by
    filter_upwards [(𝒰.isOpen _ (i x).mem).mem_nhds (hi x)] with y hy
    filter_upwards [(𝒰.isOpen _ (i x).mem).mem_nhds hy,
      (𝒰.isOpen _ (i y).mem).mem_nhds (hi y)] with z hz hz'
    have := hc (i x) (i y) (i z) z hz hz' (hi z)
    simp only [t, hc0]
    linear_combination -this
  have hW : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ (i x).val ∧
      ∀ y ∈ W, t x y + m y = t x x + m x := fun x => by
    obtain ⟨W, hWs, hWo, hxW⟩ := mem_nhds_iff.1
      (inter_mem ((𝒰.isOpen _ (i x).mem).mem_nhds (hi x)) (hm x (mem_univ x)))
    exact ⟨W, hWo, hxW, fun y hy => (hWs hy).1, fun y hy => (hWs hy).2⟩
  choose W hWo hxW hWi hWm using hW
  let 𝒱 : Covering X := GCovering.ofSets (range W) (by rintro _ ⟨x, rfl⟩; exact hWo x)
    (eq_univ_of_forall fun x => mem_sUnion.2 ⟨W x, ⟨x, rfl⟩, hxW x⟩)
  have hq : ∀ V : 𝒱.Vertex, ∃ x, W x = V.val := fun V => V.mem
  choose q hq using hq
  have hπ : IsProjection 𝒱 𝒰 fun V => i (q V) := fun V => (hq V).ge.trans (hWi _)
  have hre : 𝒱.Refines 𝒰 := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, (i x).mem, hWi x⟩
  rw [← toCohomology_projection_apply hre hπ]
  -- the pulled back cocycle is the coboundary of `m ∘ q`
  have key : (hπ.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1).hom
      ((nerveCochains 𝒰).homologyπ 1 a) = 0 := by
    refine (Smith.cohomologyMap_homologyπ_eq_zero_iff _ _ a).2
      ⟨Smith.vertexCochain _ _ fun V => m (q V), Smith.cochain_ext fun e => ?_⟩
    rw [← Smith.tupleEval_vertexEmbedding, ← Smith.tupleEval_vertexEmbedding]
    have he : Finset.univ.image e.cell.vertexEmbedding ∈ 𝒱.nerve :=
      e.cell.image_vertexEmbedding ▸ e.cell.1.2
    generalize hg : (e.cell.vertexEmbedding : Fin (1 + 1) → 𝒱.Vertex) = g at he ⊢
    obtain ⟨-, x, hx⟩ := mem_nerve.1 he
    have hx' : ∀ j, x ∈ (g j).val := fun j => mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j))
    have hx1 : ∀ j, {g j} ∈ 𝒱.nerve := fun j => mem_nerve.2
      ⟨Finset.singleton_nonempty _, x, by simpa using hx' j⟩
    refine (Smith.tupleEval_map _ _ _ _ he).trans ?_
    rw [Smith.tupleEval_d_vertex _ he,
      Smith.tupleEval_vertexCochain (notMem_subnerve_empty 𝒱) (by simpa using hx1 1),
      Smith.tupleEval_vertexCochain (notMem_subnerve_empty 𝒱) (by simpa using hx1 0)]
    have h2 : ∀ j, x ∈ W (q (g j)) := fun j => (hq (g j)).symm ▸ hx' j
    have h3 := hWm _ _ (h2 0)
    have h4 := hWm _ _ (h2 1)
    have h5 := hc (i (q (g 0))) (i (q (g 1))) (i x) x (hWi _ (h2 0)) (hWi _ (h2 1)) (hi x)
    have h6 : ⇑hπ.simplicialMap ∘ g = ![i (q (g 0)), i (q (g 1))] := by
      ext j
      fin_cases j <;> rfl
    refine ULift.down_injective ?_
    change (Smith.tupleEval φ (hπ.simplicialMap ∘ g)).down = m (q (g 1)) - m (q (g 0))
    rw [h6]
    simp only [t, hc0] at h3 h4
    change c _ _ = _
    linear_combination h5 - h4 + h3 + (m (q (g 0)) - m (q (g 1))) *
      CharTwo.two_eq_zero (R := ZMod 2)
  exact (congrArg _ key).trans (map_zero _)

/-- **A class of a nerve that vanishes in Čech cohomology vanishes on a refinement.** -/
theorem exists_cohomologyMap_eq_zero {𝒰 : Covering X} {n : ℕ}
    {y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) (ZMod 2)
      (Smith.fieldCoeff.{0, u} (ZMod 2)) n}
    (hy : (toCohomology .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n 𝒰).hom y = 0) :
    ∃ (𝒲 : Covering X) (p : 𝒲.Vertex → 𝒰.Vertex) (hp : IsProjection 𝒲 𝒰 p),
      (hp.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n).hom y = 0 := by
  have : PreservesColimit
      (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n)
      (forget₂ (ModuleCat.{u} (ZMod 2)) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) :=
    inferInstance
  have : PreservesColimit
      (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n)
      (forget (ModuleCat.{u} (ZMod 2))) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{u} (ZMod 2)) (D := AddCommGrpCat.{u})))
  obtain ⟨𝒲, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists
    (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n)
    (i := 𝒰) (j := 𝒰) y 0).1 (hy.trans (map_zero _).symm)
  obtain ⟨p, hp⟩ := Refines.exists_isProjection (leOfHom f)
  refine ⟨𝒲, p, hp, ?_⟩
  have h : (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n).map f =
      hp.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) n :=
    cohomologyDiagram_map (homOfLE (leOfHom f)) hp
  rw [← h]
  exact hfg.trans (map_zero _)

/-- **`Ȟ¹(X; ℤ₂) = 0` makes double covers trivial**, for a paracompact Hausdorff space `X`. Sheets
over a locally finite covering `U` differ by locally constant functions; for a shrinking `V` of
`U` and small open sets `W_x ⊆ V`, they differ by constants on the intersections of the `W_x`,
and these constants form a cocycle of the nerve of the `W_x`. A cochain it bounds on a refinement
corrects the sheets to a section. -/
theorem trivialDoubleCoversOn_of_subsingleton_cohomology_one [ParacompactSpace X] [T2Space X]
    (h : Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1)) :
    TrivialDoubleCoversOn (univ : Set X) := by
  classical
  intro t ht
  -- a locally finite covering by domains of sheets, and a shrinking of it
  have hN : ∀ x : X, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧
      ∀ y ∈ N, ∀ᶠ z in 𝓝 y, t x z - t y z = t x y - t y y := fun x => by
    obtain ⟨N, h1, h2, h3⟩ := eventually_nhds_iff.1 (ht x (mem_univ x))
    exact ⟨N, h2, h3, h1⟩
  choose N hNo hxN hN using hN
  obtain ⟨U, hUo, hUc, hUf, hUN⟩ := precise_refinement N hNo
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxN x⟩)
  obtain ⟨V, hVc, hVo, hVU⟩ := exists_iUnion_eq_closure_subset hUo (fun x => hUf.point_finite x) hUc
  have hVf : LocallyFinite fun j => closure (V j) := hUf.subset hVU
  have hi : ∀ x : X, ∃ j, x ∈ V j := fun x => mem_iUnion.1 (hVc ▸ mem_univ x)
  choose i hi using hi
  -- small open sets on which the differences of sheets are constant
  have hW : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ W ⊆ V (i x) ∧
      ∀ z ∈ W, ∀ j, z ∈ V j → x ∈ U j ∧ t (i x) z - t j z = t (i x) x - t j x := fun x => by
    have h1 : ∀ᶠ z in 𝓝 x, ∀ j, x ∉ closure (V j) → z ∉ closure (V j) := by
      have h2 := (hVf.comp_injective (Subtype.val_injective
        (p := fun j => x ∉ closure (V j)))).isClosed_iUnion fun j => isClosed_closure
      filter_upwards [h2.isOpen_compl.mem_nhds (by
        simp only [mem_compl_iff, mem_iUnion, not_exists]
        exact fun j => j.2)] with z hz j hj hz'
      exact hz (mem_iUnion.2 ⟨⟨j, hj⟩, hz'⟩)
    have h2 : ∀ᶠ z in 𝓝 x, ∀ j ∈ {j | x ∈ closure (V j)},
        t (i x) z - t j z = t (i x) x - t j x := by
      refine (Filter.eventually_all_finite (hVf.point_finite x)).2 fun j hj => ?_
      filter_upwards [hN (i x) x (hUN _ (hVU _ (subset_closure (hi x)))),
        hN j x (hUN _ (hVU _ hj))] with z hz hz'
      linear_combination hz - hz'
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1
      (h1.and (h2.and ((hVo (i x)).mem_nhds (hi x))))
    refine ⟨W, hWo, hxW, fun z hz => (hW z hz).2.2, fun z hz j hj => ?_⟩
    have hj' : x ∈ closure (V j) := by
      by_contra h3
      exact (hW z hz).1 j h3 (subset_closure hj)
    exact ⟨hVU _ hj', (hW z hz).2.1 j hj'⟩
  choose W hWo hxW hWV hWc using hW
  let 𝒱 : Covering X := GCovering.ofSets (range W) (by rintro _ ⟨x, rfl⟩; exact hWo x)
    (eq_univ_of_forall fun x => mem_sUnion.2 ⟨W x, ⟨x, rfl⟩, hxW x⟩)
  have hq : ∀ v : 𝒱.Vertex, ∃ x, W x = v.val := fun v => v.mem
  choose q hq using hq
  -- the cocycle of the constant differences
  let c : 𝒱.Vertex → 𝒱.Vertex → ZMod 2 := fun v w => t (i (q v)) (q v) - t (i (q w)) (q v)
  have hc : ∀ (v w : 𝒱.Vertex) (z : X), z ∈ v.val → z ∈ w.val →
      c v w = t (i (q v)) z - t (i (q w)) z := fun v w z hv hw =>
    ((hWc (q v) z ((hq v).symm ▸ hv) _ (hWV _ ((hq w).symm ▸ hw))).2).symm
  have hc' : ∀ {g : Fin 2 → 𝒱.Vertex}, Finset.univ.image g ∈ 𝒱.nerve →
      Smith.tupleEval (Smith.edgeCochain 𝒱.nerve (𝒱.subnerve .rel ∅) c) g =
        ULift.up (c (g 0) (g 1)) := fun {g} hg => by
    obtain ⟨-, x, hx⟩ := mem_nerve.1 hg
    have hx' : ∀ j, x ∈ (g j).val := fun j => mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j))
    refine Smith.tupleEval_edgeCochain (notMem_subnerve_empty 𝒱) ?_ (fun h => ?_) hg
    · rw [hc _ _ x (hx' 0) (hx' 1), hc _ _ x (hx' 1) (hx' 0), CharTwo.sub_eq_add,
        CharTwo.sub_eq_add, add_comm]
    · rw [← h]
      exact sub_self _
  have hd : (Smith.relChainComplex 𝒱.nerve (𝒱.subnerve .rel ∅) (ZMod 2)).d 2 1 ≫
      Smith.edgeCochain 𝒱.nerve (𝒱.subnerve .rel ∅) c = 0 := by
    refine Smith.cochain_ext fun e => ?_
    rw [← Smith.tupleEval_vertexEmbedding, ← Smith.tupleEval_vertexEmbedding, Smith.tupleEval_zero]
    have he : Finset.univ.image e.cell.vertexEmbedding ∈ 𝒱.nerve :=
      e.cell.image_vertexEmbedding ▸ e.cell.1.2
    generalize (e.cell.vertexEmbedding : Fin (2 + 1) → 𝒱.Vertex) = g at he ⊢
    obtain ⟨-, x, hx⟩ := mem_nerve.1 he
    have hx' : ∀ j, x ∈ (g j).val := fun j => mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j))
    obtain ⟨g₀, g₁, g₂, rfl⟩ : ∃ g₀ g₁ g₂, g = ![g₀, g₁, g₂] :=
      ⟨g 0, g 1, g 2, by ext j; fin_cases j <;> rfl⟩
    have h0 : x ∈ g₀.val := hx' 0
    have h1 : x ∈ g₁.val := hx' 1
    have h2 : x ∈ g₂.val := hx' 2
    have h3 : ∀ a b : 𝒱.Vertex, x ∈ a.val → x ∈ b.val → Finset.univ.image ![a, b] ∈ 𝒱.nerve :=
      fun a b ha hb => image_univ_mem_nerve (x := x) (by intro j; fin_cases j <;> assumption)
    rw [Smith.tupleEval_d_edge _ he, hc' (h3 _ _ h1 h2), hc' (h3 _ _ h0 h2), hc' (h3 _ _ h0 h1)]
    refine congrArg ULift.up ?_
    change c g₁ g₂ - c g₀ g₂ + c g₀ g₁ = 0
    rw [hc _ _ x h1 h2, hc _ _ x h0 h2, hc _ _ x h0 h1]
    ring
  obtain ⟨a, ha⟩ : ∃ a : (nerveCochains 𝒱).cycles 1, (nerveCochains 𝒱).iCycles 1 a =
      Smith.edgeCochain 𝒱.nerve (𝒱.subnerve .rel ∅) c :=
    ⟨(nerveCochains 𝒱).moduleCatCyclesMk _ 2 (by simp) hd,
      HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩
  obtain ⟨𝒲, p, hp, hpa⟩ := exists_cohomologyMap_eq_zero (Subsingleton.elim
    ((toCohomology .rel ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1 𝒱).hom
      ((nerveCochains 𝒱).homologyπ 1 a)) 0)
  obtain ⟨β, hβ⟩ := (Smith.cohomologyMap_homologyπ_eq_zero_iff _ _ a).1 hpa
  rw [ha] at hβ
  -- on the refinement, the cocycle is a coboundary
  let b : 𝒲.Vertex → ZMod 2 := fun v => (Smith.tupleEval β ![v]).down
  have hb : ∀ (v w : 𝒲.Vertex) (z : X), z ∈ v.val → z ∈ w.val →
      t (i (q (p v))) z - t (i (q (p w))) z = b w - b v := by
    intro v w z hv hw
    have hg : Finset.univ.image ![v, w] ∈ 𝒲.nerve :=
      image_univ_mem_nerve (x := z) (by intro j; fin_cases j <;> assumption)
    have hg' : Finset.univ.image ![p v, p w] ∈ 𝒱.nerve :=
      image_univ_mem_nerve (x := z) (by
        intro j; fin_cases j; exacts [hp v hv, hp w hw])
    have h1 := congrArg (Smith.tupleEval · ![v, w]) hβ
    have h2 : ⇑hp.simplicialMap ∘ ![v, w] = ![p v, p w] := by ext j; fin_cases j <;> rfl
    have h3 := (Smith.tupleEval_map _ _ (Smith.edgeCochain 𝒱.nerve (𝒱.subnerve .rel ∅) c)
      ![v, w] hg).symm.trans (h1.trans (Smith.tupleEval_d_vertex β hg))
    have h4 := (congrArg (Smith.tupleEval (Smith.edgeCochain 𝒱.nerve (𝒱.subnerve .rel ∅) c))
      h2).symm.trans h3
    rw [hc' hg'] at h4
    rw [← hc _ _ z (hp v hv) (hp w hw)]
    exact congrArg ULift.down h4
  have hv : ∀ x : X, ∃ v : 𝒲.Vertex, x ∈ v.val := fun x => by
    obtain ⟨w, hw, hx⟩ := 𝒲.exists_mem x
    exact ⟨⟨w, hw, x, hx⟩, hx⟩
  choose v hv using hv
  refine ⟨fun x => t (i (q (p (v x)))) x + b (v x), fun x hx => ?_⟩
  have h1 : x ∈ N (i (q (p (v x)))) := hUN _ (hVU _ (subset_closure (hWV _
    ((hq (p (v x))).symm ▸ hp _ (hv x)))))
  filter_upwards [(𝒲.isOpen _ (v x).mem).mem_nhds (hv x), hN _ x h1] with y hy hy'
  have h2 := hb (v x) (v y) y hy (hv y)
  linear_combination hy' - h2 + (t x y - t x x) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **Double covers and `Ȟ¹(X; ℤ₂)`**: a paracompact Hausdorff space has only trivial double
covers exactly when `Ȟ¹(X; ℤ₂) = 0`. -/
theorem subsingleton_cohomology_one_iff [ParacompactSpace X] [T2Space X] :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} (ZMod 2)) 1) ↔
      TrivialDoubleCoversOn (univ : Set X) :=
  ⟨trivialDoubleCoversOn_of_subsingleton_cohomology_one, fun h => h.subsingleton_cohomology_one⟩

end TopComb.Cech
