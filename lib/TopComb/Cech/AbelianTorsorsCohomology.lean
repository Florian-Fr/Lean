module

public import TopComb.Cech.AbelianTorsors
public import TopComb.Cech.DoubleCoverCohomology

@[expose] public section

/-!
# Principal bundles with discrete abelian groups and first Čech cohomology

For a paracompact Hausdorff space `X` and a commutative ring `R` with `Ȟ¹(X; R) = 0`, all
principal `R`-bundles over `X` are trivial
(`TopComb.Cech.trivialTorsorsOn_of_subsingleton_cohomology_one`); the converse holds for every
space (`TopComb.Cech.TrivialTorsorsOn.subsingleton_cohomology_one`). For `R = ℤ₂` these are the
statements on double covers of `TopComb.Cech.DoubleCoverCohomology`.
-/

noncomputable section

open Set Filter Topology

namespace TopComb.Smith

open CategoryTheory Limits AbstractSimplicialComplex TauCeti

universe u

variable {R : Type} [CommRing R] {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι}

/-- The `1`-cochain with values `c v w` on the edges `v < w`. -/
def edgeCochainOf (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι)
    (c : ι → ι → R) :
    (relChainComplex K L R).X 1 ⟶ fieldCoeff.{0, u} R :=
  ModuleCat.ofHom (Finsupp.linearCombination R fun e : RelCell K L 1 =>
    (ULift.up (c (e.cell.vertexEmbedding 0) (e.cell.vertexEmbedding 1)) : ULift.{u} R))

theorem cochainHom_edgeCochainOf (c : ι → ι → R) (e : RelCell K L 1) :
    cochainHom (edgeCochainOf K L c) (Finsupp.single e 1) =
      ULift.up (c (e.cell.vertexEmbedding 0) (e.cell.vertexEmbedding 1)) := by
  refine (Finsupp.linearCombination_single _ _ _).trans ?_
  rw [one_smul]

/-- The value of `Smith.edgeCochainOf` on an ordered edge, for antisymmetric values that vanish on
the diagonal. -/
theorem tupleEval_edgeCochainOf {c : ι → ι → R} (hL : ∀ s, s ∉ L) {g : Fin 2 → ι}
    (hs : c (g 1) (g 0) = -c (g 0) (g 1)) (h0 : g 0 = g 1 → c (g 0) (g 1) = 0)
    (hg : Finset.univ.image g ∈ K) :
    tupleEval (edgeCochainOf K L c) g = ULift.up (c (g 0) (g 1)) := by
  by_cases hinj : Function.Injective g
  · obtain ⟨e, σ, rfl⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hg
    rw [tupleEval, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
      map_zsmul, map_zsmul, RelChain.proj_single_of_notMem (hL _), cochainHom_edgeCochainOf]
    simp only [Function.comp_apply]
    have : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      have := σ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      generalize σ 0 = i at *
      generalize σ 1 = j at *
      fin_cases i <;> fin_cases j <;> simp_all
    rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hσ : σ = 1 := by ext i; fin_cases i <;> simp [h, h']
      rw [h, h', hσ, Equiv.Perm.sign_one, Units.val_one, one_smul]
    · have hσ : σ = Equiv.swap 0 1 := by ext i; fin_cases i <;> simp [h, h']
      simp only [Function.comp_apply, h, h'] at hs
      rw [h, h', hσ, Equiv.Perm.sign_swap (by decide), Units.val_neg, Units.val_one, neg_smul,
        one_smul, hs]
      exact congrArg ULift.up (neg_neg _)
  · rw [tupleEval, OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective hinj, map_zero,
      map_zero]
    have : g 0 = g 1 := by
      by_contra h
      refine hinj fun i j hij => ?_
      fin_cases i <;> fin_cases j <;> simp_all
    rw [h0 this]
    rfl

end TopComb.Smith

namespace TopComb.Cech

universe u

open CategoryTheory Limits AbstractSimplicialComplex TauCeti GCovering TauCeti.ChainComplex

variable {R : Type} [CommRing R] {X : Type u} [TopologicalSpace X]

/-- **A class of a nerve that vanishes in Čech cohomology vanishes on a refinement.** -/
theorem exists_cohomologyMap_eq_zero_ring {𝒰 : Covering X} {n : ℕ}
    {y : Smith.relCohomology 𝒰.nerve (𝒰.subnerve .rel ∅) R
      (Smith.fieldCoeff.{0, u} R) n}
    (hy : (toCohomology .rel ∅ (Smith.fieldCoeff.{0, u} R) n 𝒰).hom y = 0) :
    ∃ (𝒲 : Covering X) (p : 𝒲.Vertex → 𝒰.Vertex) (hp : IsProjection 𝒲 𝒰 p),
      (hp.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} R) n).hom y = 0 := by
  have : PreservesColimit
      (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} R) n)
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}) :=
    inferInstance
  have : PreservesColimit
      (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} R) n)
      (forget (ModuleCat.{u} R)) :=
    preservesColimit_of_natIso _ (eqToIso (HasForget₂.forget_comp
      (C := ModuleCat.{u} R) (D := AddCommGrpCat.{u})))
  obtain ⟨𝒲, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists
    (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} R) n)
    (i := 𝒰) (j := 𝒰) y 0).1 (hy.trans (map_zero _).symm)
  obtain ⟨p, hp⟩ := Refines.exists_isProjection (leOfHom f)
  refine ⟨𝒲, p, hp, ?_⟩
  have h : (cohomologyDiagram PUnit.{1} X .rel ∅ (Smith.fieldCoeff.{0, u} R) n).map f =
      hp.cohomologyMap .rel ∅ (Smith.fieldCoeff.{0, u} R) n :=
    cohomologyDiagram_map (homOfLE (leOfHom f)) hp
  rw [← h]
  exact hfg.trans (map_zero _)

/-- **`Ȟ¹(X; R) = 0` makes principal `R`-bundles trivial**, for a paracompact Hausdorff space `X`
and a commutative ring `R`, viewed as a discrete group. The proof is that of
`TopComb.Cech.trivialDoubleCoversOn_of_subsingleton_cohomology_one`: the trivializations over a
locally finite covering `U` differ by locally constant functions; for a shrinking `V` of `U` and
small open sets `W_x ⊆ V` they differ by constants on the intersections of the `W_x`, and these
constants form a cocycle of the nerve of the `W_x`. A cochain it bounds on a refinement corrects the
trivializations to a section. -/
theorem trivialTorsorsOn_of_subsingleton_cohomology_one [ParacompactSpace X] [T2Space X]
    (h : Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} R) 1)) :
    TrivialTorsorsOn R (univ : Set X) := by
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
  let c : 𝒱.Vertex → 𝒱.Vertex → R := fun v w => t (i (q v)) (q v) - t (i (q w)) (q v)
  have hc : ∀ (v w : 𝒱.Vertex) (z : X), z ∈ v.val → z ∈ w.val →
      c v w = t (i (q v)) z - t (i (q w)) z := fun v w z hv hw =>
    ((hWc (q v) z ((hq v).symm ▸ hv) _ (hWV _ ((hq w).symm ▸ hw))).2).symm
  have hc' : ∀ {g : Fin 2 → 𝒱.Vertex}, Finset.univ.image g ∈ 𝒱.nerve →
      Smith.tupleEval (Smith.edgeCochainOf 𝒱.nerve (𝒱.subnerve .rel ∅) c) g =
        ULift.up (c (g 0) (g 1)) := fun {g} hg => by
    obtain ⟨-, x, hx⟩ := mem_nerve.1 hg
    have hx' : ∀ j, x ∈ (g j).val := fun j => mem_iInter₂.1 hx _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j))
    refine Smith.tupleEval_edgeCochainOf (notMem_subnerve_empty 𝒱) ?_ (fun h => ?_) hg
    · rw [hc _ _ x (hx' 0) (hx' 1), hc _ _ x (hx' 1) (hx' 0), neg_sub]
    · rw [← h]
      exact sub_self _
  have hd : (Smith.relChainComplex 𝒱.nerve (𝒱.subnerve .rel ∅) R).d 2 1 ≫
      Smith.edgeCochainOf 𝒱.nerve (𝒱.subnerve .rel ∅) c = 0 := by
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
    rw [Smith.tupleEval_d_edge_ring _ he, hc' (h3 _ _ h1 h2), hc' (h3 _ _ h0 h2),
      hc' (h3 _ _ h0 h1)]
    refine congrArg ULift.up ?_
    change c g₁ g₂ - c g₀ g₂ + c g₀ g₁ = 0
    rw [hc _ _ x h1 h2, hc _ _ x h0 h2, hc _ _ x h0 h1]
    ring
  obtain ⟨a, ha⟩ : ∃ a : (nerveCochainsOf R 𝒱).cycles 1, (nerveCochainsOf R 𝒱).iCycles 1 a =
      Smith.edgeCochainOf 𝒱.nerve (𝒱.subnerve .rel ∅) c :=
    ⟨(nerveCochainsOf R 𝒱).moduleCatCyclesMk _ 2 (by simp) hd,
      HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _⟩
  obtain ⟨𝒲, p, hp, hpa⟩ := exists_cohomologyMap_eq_zero_ring (Subsingleton.elim
    ((toCohomology .rel ∅ (Smith.fieldCoeff.{0, u} R) 1 𝒱).hom
      ((nerveCochainsOf R 𝒱).homologyπ 1 a)) 0)
  obtain ⟨β, hβ⟩ := (Smith.cohomologyMap_homologyπ_eq_zero_iff_ring _ _ a).1 hpa
  rw [ha] at hβ
  -- on the refinement, the cocycle is a coboundary
  let b : 𝒲.Vertex → R := fun v => (Smith.tupleEval β ![v]).down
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
    have h3 := (Smith.tupleEval_map _ _ (Smith.edgeCochainOf 𝒱.nerve (𝒱.subnerve .rel ∅) c)
      ![v, w] hg).symm.trans (h1.trans (Smith.tupleEval_d_vertex_ring β hg))
    have h4 := (congrArg (Smith.tupleEval (Smith.edgeCochainOf 𝒱.nerve (𝒱.subnerve .rel ∅) c))
      h2).symm.trans h3
    rw [hc' hg'] at h4
    rw [← hc _ _ z (hp v hv) (hp w hw)]
    exact congrArg ULift.down h4
  have hv : ∀ x : X, ∃ v : 𝒲.Vertex, x ∈ v.val := fun x => by
    obtain ⟨w, hw, hx⟩ := 𝒲.exists_mem x
    exact ⟨⟨w, hw, x, hx⟩, hx⟩
  choose v hv using hv
  refine ⟨fun x => -(t (i (q (p (v x)))) x + b (v x)), fun x hx => ?_⟩
  have h1 : x ∈ N (i (q (p (v x)))) := hUN _ (hVU _ (subset_closure (hWV _
    ((hq (p (v x))).symm ▸ hp _ (hv x)))))
  filter_upwards [(𝒲.isOpen _ (v x).mem).mem_nhds (hv x), hN _ x h1] with y hy hy'
  have h2 := hb (v x) (v y) y hy (hv y)
  linear_combination h2 - hy'

/-- **Principal bundles and `Ȟ¹(X; R)`**: over a paracompact Hausdorff space `X` all principal
bundles with the discrete group `R` are trivial exactly when `Ȟ¹(X; R) = 0`. -/
theorem subsingleton_cohomology_one_iff_trivialTorsorsOn [ParacompactSpace X] [T2Space X] :
    Subsingleton (cohomology PUnit.{1} X ∅ (Smith.fieldCoeff.{0, u} R) 1) ↔
      TrivialTorsorsOn R (univ : Set X) :=
  ⟨trivialTorsorsOn_of_subsingleton_cohomology_one, fun h => h.subsingleton_cohomology_one⟩

end TopComb.Cech
