module

public import TopComb.Smith.FixedQuotient
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-!
# The sequence of a pair `(K, K|S)` and the fixed complex in the orbit complex

For a simplicial complex `K` and a set `S` of vertices, `K|S` is the full subcomplex on `S`
(TauCeti's `AbstractSimplicialComplex.restrict`, on the subtype `S`, with the induced order), and
`Smith.restrictSubcomplex K S` is the same set of faces as a subcomplex of `K` on the vertex type
of `K`. The inclusion and the projection give a short exact sequence of chain complexes

`0 → C(K|S) → C(K) → C(K, K|S) → 0`

(`Smith.pairShortComplex`, `Smith.pairShortComplex_shortExact`), whose long exact sequence in
homology is Mathlib's (`CategoryTheory.ShortComplex.ShortExact.homology_exact₁`,
`homology_exact₂`, `homology_exact₃`, connecting map `δ`).

Bredon identifies `K^G` with its copy in `K* = K/G` (p. 122). Here: `K^G` is the full subcomplex
of `K*` on the orbits of the fixed vertices (`Smith.fixedOrbits`), by the bijection
`v ↦ v*` (`Smith.fixedOrbitEquiv`), which gives an isomorphism of chain complexes
`C(K^G) ≅ C(K*|fixed orbits)` (`Smith.fixedComplexChainIso`) whose composite with the inclusion
into `C(K*)` is the chain map of `v ↦ v*` (`Smith.fixedComplexChainIso_hom_comp_pairInclusion`).
-/

noncomputable section

open Finset Finsupp CategoryTheory TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Pair

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (S : Set ι)

omit [LinearOrder ι] in
/-- The full subcomplex `K|S` as a subcomplex on the vertex type of `K`: the faces of `K` with
all vertices in `S`. -/
def restrictSubcomplex : PreAbstractSimplicialComplex ι where
  faces := {σ | σ ∈ K ∧ (σ : Set ι) ⊆ S}
  isRelLowerSet_faces := fun {_} hs =>
    ⟨(K.isRelLowerSet_faces hs.1).1, fun {_} hts ht =>
      ⟨(K.isRelLowerSet_faces hs.1).2 hts ht, (Finset.coe_subset.mpr hts).trans hs.2⟩⟩

variable {K S}

omit [LinearOrder ι] in
theorem mem_restrictSubcomplex {σ : Finset ι} :
    σ ∈ restrictSubcomplex K S ↔ σ ∈ K ∧ (σ : Set ι) ⊆ S :=
  Iff.rfl

/-- Faces of `K|S`, with the decidable equality of the order. -/
theorem mem_restrict_iff_image (σ : Finset S) : σ ∈ K.restrict S ↔ σ.image Subtype.val ∈ K := by
  rw [mem_restrict_iff]
  convert Iff.rfl

variable (K S) in
/-- The inclusion `K|S → K` as a simplicial map. -/
def restrictIncl :
    PreAbstractSimplicialComplex.SimplicialMap (K.restrict S).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := (mem_restrict_iff_image σ).mp hσ

@[simp]
theorem coe_restrictIncl : ⇑(restrictIncl K S) = Subtype.val :=
  rfl

variable {n : ℕ}

/-- The cell of `K` of a cell of `K|S`. -/
def inclCell (c : RelCell (K.restrict S) ⊥ n) : RelCell K ⊥ n :=
  ⟨c.cell.map (restrictIncl K S) (by simp), fun h => h.elim⟩

theorem inclCell_cell_val (c : RelCell (K.restrict S) ⊥ n) :
    (inclCell c).cell.1.1 = c.cell.1.1.image Subtype.val := by
  simp only [inclCell, RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  rfl

theorem inclCell_injective : Function.Injective (inclCell (K := K) (S := S) (n := n)) := by
  intro c d h
  refine RelCell.ext (RealizationCell.ext ?_)
  have h' := congrArg (fun e : RelCell K ⊥ n => e.cell.1.1) h
  simp only [inclCell_cell_val] at h'
  exact Finset.image_injective Subtype.val_injective h'

/-- The cells of `K` in `K|S` are the cells of `K|S`. -/
theorem mem_range_inclCell {c : RelCell K ⊥ n}
    (hc : c.cell.1.1 ∈ restrictSubcomplex K S) : c ∈ Set.range (inclCell (S := S)) := by
  have : DecidablePred (· ∈ S) := Classical.decPred _
  have hS : ∀ v ∈ c.cell.1.1, v ∈ S := fun v hv => (mem_restrictSubcomplex.mp hc).2 hv
  let σ : Finset S := c.cell.1.1.subtype (· ∈ S)
  have hσ : σ.image Subtype.val = c.cell.1.1 := by
    simpa [Finset.map_eq_image] using Finset.subtype_map_of_mem hS
  have hmem : σ ∈ K.restrict S := by
    rw [mem_restrict_iff_image, hσ]
    exact c.cell.1.2
  have hcard : σ.card = n + 1 := by
    rw [← c.cell.2, ← hσ, Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨⟨⟨⟨σ, hmem⟩, hcard⟩, fun h => h.elim⟩, RelCell.ext (RealizationCell.ext ?_)⟩
  rw [inclCell_cell_val]
  exact hσ

/-- A cell of `(K, K|S)` as a cell of `K`. -/
def botCell (d : RelCell K (restrictSubcomplex K S) n) : RelCell K ⊥ n :=
  ⟨d.cell, fun h => h.elim⟩

omit [LinearOrder ι] in
theorem botCell_injective : Function.Injective (botCell (K := K) (S := S) (n := n)) :=
  fun _ _ h => RelCell.ext (congrArg (fun e : RelCell K ⊥ n => e.cell) h :)

theorem botCell_notMem_range (d : RelCell K (restrictSubcomplex K S) n) :
    botCell d ∉ Set.range (inclCell (S := S)) := by
  rintro ⟨c, hc⟩
  apply d.notMem
  have h := congrArg (fun e : RelCell K ⊥ n => e.cell.1.1) hc
  simp only [inclCell_cell_val, botCell] at h
  rw [← h, mem_restrictSubcomplex]
  refine ⟨h ▸ d.cell.1.2, ?_⟩
  intro v hv
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
  exact w.2

variable (R : Type v) [Ring R]

theorem restrictInclusion_mapsTo :
    ∀ ⦃s : Finset S⦄, s ∈ (⊥ : PreAbstractSimplicialComplex S) →
      s.image (restrictIncl K S) ∈ (⊥ : PreAbstractSimplicialComplex ι) :=
  fun _ h => h.elim

theorem id_mapsTo_restrictSubcomplex :
    ∀ ⦃s : Finset ι⦄, s ∈ (⊥ : PreAbstractSimplicialComplex ι) →
      s.image (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex) ∈
        restrictSubcomplex K S :=
  fun _ h => h.elim

variable (K S) in
/-- The inclusion `C(K|S) → C(K)`. -/
def pairInclusion : relChainComplex (K.restrict S) ⊥ R ⟶ relChainComplex K ⊥ R :=
  relChainComplexMap R (restrictIncl K S) restrictInclusion_mapsTo

variable (K S) in
/-- The projection `C(K) → C(K, K|S)`. -/
def pairProjection : relChainComplex K ⊥ R ⟶ relChainComplex K (restrictSubcomplex K S) R :=
  relChainComplexMap R
    (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
    id_mapsTo_restrictSubcomplex

/-- The inclusion on chains is `Finsupp.mapDomain` of `Smith.inclCell`. -/
theorem pairInclusion_apply (x : RelChain (K.restrict S) ⊥ R n) :
    RelChain.map R (restrictIncl K S) restrictInclusion_mapsTo n x =
      Finsupp.mapDomain inclCell x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.mapDomain_add]
  | single c r =>
    have hmono : StrictMonoOn (restrictIncl K S) (↑c.cell.1.1 : Set S) := by
      simpa using (Subtype.strictMono_coe _).strictMonoOn _
    rw [RelChain.map_single_of_strictMonoOn _ _ c hmono,
      RelChain.proj_single_of_notMem (L := (⊥ : PreAbstractSimplicialComplex ι)) (fun h => h.elim),
      Finsupp.mapDomain_single]
    rfl

/-- The projection on chains: the coefficient of a cell of `(K, K|S)`. -/
theorem pairProjection_apply (x : RelChain K ⊥ R n) (d : RelCell K (restrictSubcomplex K S) n) :
    RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      id_mapsTo_restrictSubcomplex n x d = x (botCell d) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply]
  | single c r =>
    have hmono : StrictMonoOn
        (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
        (↑c.cell.1.1 : Set ι) := by simpa using strictMono_id.strictMonoOn _
    rw [RelChain.map_single_of_strictMonoOn _ _ c hmono, RealizationCell.map_id,
      RelChain.proj_apply]
    by_cases h : c = botCell d
    · subst h; simp [botCell]
    · have h' : c.cell ≠ d.cell := fun he => h (RelCell.ext he)
      simp [h, h']

theorem pairProjection_pairInclusion (x : RelChain (K.restrict S) ⊥ R n) :
    RelChain.map R (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (id_mapsTo_restrictSubcomplex (S := S)) n
        (RelChain.map R (restrictIncl K S) restrictInclusion_mapsTo n x) = 0 := by
  ext d
  rw [pairProjection_apply, pairInclusion_apply, Finsupp.zero_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (botCell_notMem_range d)

theorem pairInclusion_injective :
    Function.Injective (RelChain.map R (restrictIncl K S) restrictInclusion_mapsTo n) := by
  intro x y h
  rw [pairInclusion_apply, pairInclusion_apply] at h
  exact Finsupp.mapDomain_injective inclCell_injective h

theorem pairProjection_surjective :
    Function.Surjective (RelChain.map R
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (id_mapsTo_restrictSubcomplex (S := S)) n) := by
  intro z
  refine ⟨Finsupp.mapDomain botCell z, ?_⟩
  ext d
  rw [pairProjection_apply]
  exact Finsupp.mapDomain_apply_of_injective botCell_injective _ _

theorem exists_pairInclusion_eq (x : RelChain K ⊥ R n)
    (hx : RelChain.map R
      (PreAbstractSimplicialComplex.SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (id_mapsTo_restrictSubcomplex (S := S)) n x = 0) :
    ∃ y, RelChain.map R (restrictIncl K S) restrictInclusion_mapsTo n y = x := by
  have hsupp : (↑x.support : Set (RelCell K ⊥ n)) ⊆ Set.range (inclCell (S := S) (n := n)) := by
    intro c hc
    by_contra hne
    have hcL : c.cell.1.1 ∉ restrictSubcomplex K S := fun h => hne (mem_range_inclCell h)
    have h0 := congrArg (fun z => z ⟨c.cell, hcL⟩) hx
    simp only [pairProjection_apply, Finsupp.zero_apply] at h0
    exact (Finsupp.mem_support_iff.mp hc) h0
  refine ⟨Finsupp.comapDomain inclCell x inclCell_injective.injOn, ?_⟩
  rw [pairInclusion_apply]
  exact Finsupp.mapDomain_comapDomain _ inclCell_injective x hsupp

variable (K S) in
/-- The sequence of the pair `0 → C(K|S) → C(K) → C(K, K|S) → 0`. -/
def pairShortComplex : ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (pairInclusion K S R) (pairProjection K S R) (by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    ext x
    exact pairProjection_pairInclusion R x)

/-- **The sequence of a pair is short exact.** -/
theorem pairShortComplex_shortExact : (pairShortComplex K S R).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => exists_pairInclusion_eq R x hx
  · rw [ModuleCat.mono_iff_injective]
    exact pairInclusion_injective R
  · rw [ModuleCat.epi_iff_surjective]
    exact pairProjection_surjective R

end Pair

section Bot

/-- Every map sends the empty subcomplex anywhere. -/
theorem bot_mapsTo {α β : Type*} [DecidableEq β] (f : α → β)
    (L' : PreAbstractSimplicialComplex β) :
    ∀ ⦃s : Finset α⦄, s ∈ (⊥ : PreAbstractSimplicialComplex α) → s.image f ∈ L' :=
  fun _ h => h.elim

end Bot

section Fixed

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι) (G : Type*) [Group G]
  [MulAction G ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)]

variable (ι) in
/-- The orbits of the fixed vertices, a set of vertices of `K/G`. -/
def fixedOrbits : Set (MulAction.orbitRel.Quotient G ι) :=
  Set.range fun v : MulAction.fixedPoints G ι => orbitQuotMk G (v : ι)

omit [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)] in
/-- The orbit of a fixed vertex is that vertex. -/
theorem eq_of_orbitQuotMk_eq {v : MulAction.fixedPoints G ι} {w : ι}
    (h : orbitQuotMk G w = orbitQuotMk G (v : ι)) : w = v := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  rw [← hg]
  exact v.2 g

variable (ι) in
/-- The fixed vertices correspond to their orbits, `v ↦ v*`. -/
def fixedOrbitEquiv : MulAction.fixedPoints G ι ≃ fixedOrbits ι G :=
  Equiv.ofBijective (fun v => ⟨orbitQuotMk G (v : ι), v, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (eq_of_orbitQuotMk_eq G (congrArg Subtype.val h)),
      fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩

omit [LinearOrder ι] [LinearOrder (MulAction.orbitRel.Quotient G ι)] in
@[simp]
theorem coe_fixedOrbitEquiv (v : MulAction.fixedPoints G ι) :
    (fixedOrbitEquiv ι G v : MulAction.orbitRel.Quotient G ι) = orbitQuotMk G (v : ι) :=
  rfl

/-- `v ↦ v*` as a simplicial map `K^G → K*|fixed orbits`. -/
def fixedOrbitSimplicialMap :
    PreAbstractSimplicialComplex.SimplicialMap (fixedComplex G K).toPreAbstractSimplicialComplex
      ((K.quotient G).restrict (fixedOrbits ι G)).toPreAbstractSimplicialComplex where
  toFun := fixedOrbitEquiv ι G
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image, Finset.image_image]
    refine mem_quotient_iff_image.mpr ⟨s.image Subtype.val, (mem_restrict_iff_image s).mp hs, ?_⟩
    rw [Finset.image_image]
    rfl

/-- The inverse `v* ↦ v` as a simplicial map `K*|fixed orbits → K^G`. -/
def fixedOrbitSimplicialMapInv :
    PreAbstractSimplicialComplex.SimplicialMap
      ((K.quotient G).restrict (fixedOrbits ι G)).toPreAbstractSimplicialComplex
      (fixedComplex G K).toPreAbstractSimplicialComplex where
  toFun := (fixedOrbitEquiv ι G).symm
  map_face' t ht := by
    rw [mem_toPreAbstractSimplicialComplex, mem_restrict_iff_image] at ht ⊢
    obtain ⟨σ, hσ, hσt⟩ := mem_quotient_iff_image.mp ht
    have hval : ∀ q : fixedOrbits ι G,
        orbitQuotMk G (((fixedOrbitEquiv ι G).symm q : MulAction.fixedPoints G ι) : ι) = q := by
      intro q
      rw [← coe_fixedOrbitEquiv, Equiv.apply_symm_apply]
    convert hσ using 1
    ext w
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨w', hw', hw'q⟩ := Finset.mem_image.mp
        (hσt ▸ Finset.mem_image_of_mem Subtype.val hq)
      rw [← hval q] at hw'q
      rwa [← eq_of_orbitQuotMk_eq G hw'q]
    · intro hw
      obtain ⟨q, hq, hqw⟩ := Finset.mem_image.mp
        (hσt.symm ▸ Finset.mem_image_of_mem (orbitQuotMk G) hw)
      refine ⟨(fixedOrbitEquiv ι G).symm q, ⟨q, hq, rfl⟩, ?_⟩
      exact (eq_of_orbitQuotMk_eq G ((hval q).trans hqw).symm).symm

variable (R : Type v) [Ring R]

/-- **`K^G` is the full subcomplex of `K*` on the fixed orbits** (Bredon, p. 122): the
isomorphism `C(K^G) ≅ C(K*|fixed orbits)` induced by `v ↦ v*`. -/
def fixedComplexChainIso :
    relChainComplex (fixedComplex G K) ⊥ R ≅
      relChainComplex ((K.quotient G).restrict (fixedOrbits ι G)) ⊥ R where
  hom := relChainComplexMap R (fixedOrbitSimplicialMap K G) fun _ h => h.elim
  inv := relChainComplexMap R (fixedOrbitSimplicialMapInv K G) fun _ h => h.elim
  hom_inv_id := by
    rw [← relChainComplexMap_comp R _ _ _ _ (bot_mapsTo _ _)]
    exact relChainComplexMap_id R _ (fun v => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
      exact (fixedOrbitEquiv ι G).symm_apply_apply v) _
  inv_hom_id := by
    rw [← relChainComplexMap_comp R _ _ _ _ (bot_mapsTo _ _)]
    exact relChainComplexMap_id R _ (fun q => by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply]
      exact (fixedOrbitEquiv ι G).apply_symm_apply q) _

/-- The isomorphism followed by the inclusion into `C(K*)` is the chain map of `v ↦ v*`, the
orbit map restricted to `K^G`. -/
theorem fixedComplexChainIso_hom_comp_pairInclusion :
    (fixedComplexChainIso K G R).hom ≫ pairInclusion (K.quotient G) (fixedOrbits ι G) R =
      relChainComplexMap R ((K.quotientProjSimplicialMap G).comp (fixedInclusion K G))
        (bot_mapsTo _ _) := by
  rw [fixedComplexChainIso, pairInclusion, ← relChainComplexMap_comp R _ _ _ _ (bot_mapsTo _ _)]
  congr 1
  exact DFunLike.ext _ _ fun v => by
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply, coe_restrictIncl,
      quotientProjSimplicialMap_apply, coe_fixedInclusion]
    rfl

end Fixed

end TopComb.Smith
