module

public import TopComb.PathResolution.Lifts

/-!
# The path construction is a free resolution

Theorem 2 of arXiv:2512.08652. The domain is the right side of diagram (7), with
differential given by the four blocks of diagram (15). Exactness of the path rows
supplies the simultaneous lift from Appendix A.1 in every grade and dimension.
-/

@[expose] public section

noncomputable section

namespace TopComb.PathResolution.Bifiltration

open BigradedReduction (Grade)

variable {I : Type} {B : Bifiltration I}

namespace Selection

variable (P : B.Selection)

/-- The block differential of diagram (15). -/
def differential :
    (Vec B.shape.Gen × Vec B.shape.Rel) →ₗ[K] (Vec B.shape.Gen × Vec B.shape.Rel) :=
  (P.zeroth.coprod B.shape.incidence).prod (P.correction.coprod P.first)

theorem differential_apply (g : Vec B.shape.Gen) (r : Vec B.shape.Rel) :
    P.differential (g, r) =
      (P.zeroth g + B.shape.incidence r, P.correction g + P.first r) := rfl

/-- The chain complex identity in Appendix A.1 of arXiv:2512.08652. -/
theorem differential_square (x : Vec B.shape.Gen × Vec B.shape.Rel) :
    P.differential (P.differential x) = 0 := by
  obtain ⟨g, r⟩ := x
  rw [differential_apply, differential_apply, map_add, map_add, map_add, map_add,
    incidence_correction, incidence_first, correction_zeroth, correction_incidence]
  exact Prod.ext (twice _) (twice _)

/-- The right side of diagram (7), with `Gᵢ ⊕ Rᵢ₋₁` in degree `i`. -/
def total : Chains (Vec B.shape.Gen × Vec B.shape.Rel) where
  space i s := (B.shape.generators i s).prod (B.shape.relations (i - 1) s)
  mono i _ _ h _ hx :=
    ⟨piece_mono _ _ i h hx.1, piece_mono _ _ (i - 1) h hx.2⟩
  d := P.differential
  lowers hx :=
    ⟨Submodule.add_mem _ (P.zeroth_mem hx.1) (B.shape.incidence_mem hx.2),
      Submodule.add_mem _ (P.correction_mem hx.1) (P.first_mem hx.2)⟩
  square := P.differential_square

/-- Both complexes vanish below the bottom degree in diagram (7). -/
theorem negative (i : ℤ) (hi : i < 0) (s : Grade) :
    P.total.space i s = ⊥ ∧ B.chains.space i s = ⊥ := by
  refine ⟨?_, B.shape.cells_of_neg hi s⟩
  change (B.shape.generators i s).prod (B.shape.relations (i - 1) s) = ⊥
  rw [B.shape.generators_of_neg hi, B.shape.relations_of_neg (by omega), Submodule.prod_bot]

/-- There are only generators in degree zero of diagram (7). -/
theorem degree_zero (s : Grade) :
    P.total.space 0 s = (B.shape.generators 0 s).prod ⊥ := by
  change (B.shape.generators 0 s).prod (B.shape.relations (0 - 1) s) = _
  rw [B.shape.relations_of_neg (by decide)]

/-- Basis labels for the free terms in diagram (7), with the relation degree shifted. -/
abbrev BasisLabel (B : Bifiltration I) (i : ℤ) :=
  Labels B.shape.genDegree (fun r ↦ B.shape.relDegree r + 1) i

/-- Birth of each generator or shifted relation in the total complex. -/
def basisGrade (B : Bifiltration I) (i : ℤ) : BasisLabel B i → Grade :=
  sumBirth _ _ B.shape.birth B.shape.join i

/-- In each chain group the generators and shifted relations give a basis with
the specified birth grades, in the sense of §2 of arXiv:2512.08652. -/
def decomposition (i : ℤ) :
    PersistenceModules.IntervalDecomposition (P.total.group i)
      fun a ↦ Set.Ici (basisGrade B i a) := by
  refine sumDecomposition B.shape.genDegree (fun r ↦ B.shape.relDegree r + 1)
    B.shape.birth B.shape.join i P.total fun s ↦ ?_
  have he : B.shape.relations (i - 1) s =
      piece (fun r ↦ B.shape.relDegree r + 1) B.shape.join i s := by
    unfold Staircase.relations piece available
    simp only [eq_sub_iff_add_eq]
  exact congrArg (B.shape.generators i s).prod he

/-- The chain map `(α, 0)` in diagram (17). -/
def augmentation : ChainMap P.total B.chains where
  map := B.shape.aug.comp (LinearMap.fst _ _ _)
  respects hx := B.shape.aug_mem hx.1
  commutes x := by
    change B.shape.aug (P.zeroth x.1 + B.shape.incidence x.2) =
      B.chains.d (B.shape.aug x.1)
    rw [map_add, Staircase.aug_incidence, add_zero, aug_zeroth]

/-- The preimage in equations (19)–(20) of arXiv:2512.08652. The top two
cycle equations suffice by injectivity of the incidence map. -/
theorem simultaneous_lift {i : ℤ} {s : Grade} {x : Vec I} {g : Vec B.shape.Gen}
    {r : Vec B.shape.Rel} (hx : x ∈ B.shape.cells (i + 1) s)
    (hg : g ∈ B.shape.generators i s) (h : B.chains.d x = B.shape.aug g)
    (hz : P.zeroth g + B.shape.incidence r = 0) :
    ∃ a ∈ B.shape.generators (i + 1) s, ∃ b ∈ B.shape.relations i s,
      B.shape.aug a = x ∧ P.zeroth a + B.shape.incidence b = g ∧
      P.correction a + P.first b = r := by
  obtain ⟨a, ha, he⟩ := (B.shape.exact_row (i + 1) s).2.2 x hx
  have hfa : P.zeroth a ∈ B.shape.generators i s := by simpa using P.zeroth_mem ha
  have hker : B.shape.aug (P.zeroth a + g) = 0 := by
    rw [map_add, aug_zeroth, he, h, twice]
  obtain ⟨b, hb, hp⟩ := ((B.shape.exact_row i s).2.1 _
    (Submodule.add_mem _ hfa hg)).mp hker
  have hy : P.zeroth a + B.shape.incidence b = g := by rw [hp, twice_left]
  refine ⟨a, ha, b, hb, he, hy, B.shape.incidence_injective ?_⟩
  rw [map_add, incidence_correction, incidence_first, ← map_add, hy]
  exact (add_left_cancel (hz.trans (twice (P.zeroth g)).symm)).symm

theorem liftsCycles : P.augmentation.LiftsCycles := by
  rintro i s x ⟨g, r⟩ hx hy he hd
  have hz : P.zeroth g + B.shape.incidence r = 0 := congrArg Prod.fst hd
  obtain ⟨a, ha, b, hb, hα, hg, hr⟩ := P.simultaneous_lift hx hy.1 he hz
  refine ⟨(a, b), ⟨ha, ?_⟩, hα, Prod.ext hg hr⟩
  simpa using hb

/-- Theorem 2 of arXiv:2512.08652. For every allowed choice of facet copies,
the complex of diagram (7) is a free resolution of the input. -/
theorem free_resolution : P.augmentation.IsFreeResolution where
  free i := ⟨BasisLabel B i, basisGrade B i, ⟨P.decomposition i⟩⟩
  quasiIso := P.augmentation.isIso_onHomology P.liftsCycles

end Selection

/-- Theorem 2 of arXiv:2512.08652 with the facet copies selected from the input. -/
theorem path_free_resolution (B : Bifiltration I) :
    B.select.augmentation.IsFreeResolution := B.select.free_resolution

end TopComb.PathResolution.Bifiltration
