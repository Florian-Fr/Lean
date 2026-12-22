module

public import NeuralCodes.ActiveVertices
public import NeuralCodes.BasisImage
public import NeuralCodes.BoundaryBasis
public import NeuralCodes.CompletionSearch
public import NeuralCodes.CycleExposure
public import NeuralCodes.CyclePolygon
public import NeuralCodes.ExposureFamily
public import NeuralCodes.TetraCompletion

/-!
# Completing the presentation complex

For a path-connected two-dimensional complex with perfect fundamental group
whose central extensions split, every basis element of the integral two-cycles
admits a spherical representative. Elementary expansions make all of those
representatives tetrahedron boundaries. Filling them gives an acyclic complex
of dimension at most three without changing simple connectivity.
-/

@[expose] public section

namespace NeuralCodes.Cells

open TopComb TopComb.SetChain TopComb.Nerve

/-- Expose a basis of the integral two-cycles on the active vertices. -/
theorem spherical_basis {X : Cx} (hf : X.faces.Finite) (hd : ∀ s ∈ X, s.card ≤ 3)
    [PathConnectedSpace (Poly X)]
    (hs : ∀ y : Poly X, Rabin.SplitsCentral (FundamentalGroup (Poly X) y)) :
    ∃ (Y : Cx) (T : Set (Finset ℕ)), Small Y ∧ Y.CollapsesTo X ∧ T.Finite ∧
      (∀ t ∈ T, t.card = 4) ∧ (∀ t ∈ T, ∀ s ⊂ t, s ∈ aug Y) ∧ BoundaryBasis (aug Y) T := by
  obtain ⟨hfin, v, hr, hp⟩ := active_data hf hs
  let K := PreCx.toCx X
  let e := OrderEmbedding.subtype (fun x : ℕ => ({x} : Finset ℕ) ∈ X)
  obtain ⟨n, b, hb⟩ := cycle_basis K
  let c : Fin n → Chains := fun i => chainMap ℤ e ((b i).mapDomain Subtype.val)
  have he : K.toPreAbstractSimplicialComplex.map e.toEmbedding = X := PreCx.toCx_map X
  have hc : BasisOn X c := he ▸ basis_image K e hb
  have hx : Small X := ⟨hf, fun t ht => (hd t ht).trans (by decide)⟩
  have step (i : Fin n) (B : Cx) (h : Small B) (le : X ≤ B) :
      ∃ Y : Cx, Small Y ∧ Y.CollapsesTo B ∧ ∃ m, Exposes Y (c i) m := by
    obtain ⟨p, hn, hz, ho⟩ := cycle_polygon K v hr hp (b i) (hb.cycle i)
    exact expose_cycle hz ho hn e.toEmbedding B h (he.le.trans le)
  obtain ⟨Y, hy, hcol, f, hex⟩ := expose_all c hx step
  refine ⟨Y, Set.range f, hy, hcol, Set.finite_range f, ?_, ?_,
    boundary_basis hc hd hy hcol f hex⟩
  · rintro _ ⟨i, rfl⟩
    exact (hex i).card
  · rintro _ ⟨i, rfl⟩
    exact (hex i).proper

/-- Perfectness kills first homology. Filling the basis kills second homology
without creating any third homology. -/
theorem completion {x : Rows} (hx : sparseLists 3 x)
    [PathConnectedSpace (Poly (listComplex x))]
    (hp : ∀ y : Poly (listComplex x), Group.IsPerfect (FundamentalGroup (Poly (listComplex x)) y))
    (hs : ∀ y : Poly (listComplex x),
      Rabin.SplitsCentral (FundamentalGroup (Poly (listComplex x)) y)) : Completion x := by
  obtain ⟨Y, T, hy, hc, hf, ht, hpr, hb⟩ := spherical_basis (faces_finite x) (face_bound x 3 hx) hs
  apply tetra_completion Y hy hc T hf ht hpr hb
  intro j hj hn
  by_cases he : j = 1
  · subst j
    obtain ⟨y⟩ := (inferInstance : Nonempty (Poly (listComplex x)))
    exact hOne_perfect y (hp y)
  exact hZero_above hx (by omega)

/-- Find a complex of dimension at most three by search for the given family. -/
theorem family_reduction {X I : Type} [Primcodable X] [Fintype I] [DecidableEq I]
    [Primcodable I] {k : ℕ} {p : X → Prop} (F : Rabin.Family p I k) :
    ∃ g : X → Rows, Computable g ∧ ∀ x, sparseLists 4 (g x) ∧ (g x).flatten ≠ [] ∧
      (IsContractible (listComplex (g x)) ↔ p x) := by
  obtain ⟨f, hf, he⟩ := realize F
  have hm (x : X) : Completion (f x) := by
    obtain ⟨hx, hconn, hπ, -⟩ := he x
    refine completion hx (fun y => ?_) (fun y => splits_congr (hπ y).some (F.splitting x))
    have := F.perfect x
    exact Group.IsPerfect.ofSurjective (f := (hπ y).some.symm.toMonoidHom)
      (hπ y).some.symm.surjective
  have hv (x : X) : ∃ v : ℕ, ({v} : Finset ℕ) ∈ listComplex (f x) := by
    obtain ⟨-, hconn, hπ, -⟩ := he x
    obtain ⟨-, v, -⟩ := active_data (faces_finite (f x))
      (fun y => splits_congr (hπ y).some (F.splitting x))
    exact ⟨v.val, v.property⟩
  obtain ⟨g, hg, hs⟩ := find_completion hf hm hv
  exact ⟨g, hg, fun x => ⟨(hs x).1, (hs x).2.1, (hs x).2.2.trans (he x).2.2.2⟩⟩

/-- A computable many-one reduction with a uniform dimension bound on the output. -/
theorem contractible_reduction {X : Type} [Primcodable X] {p : X → Prop} (hp : REPred p) :
    ∃ g : X → Rows, Computable g ∧ ∀ x, sparseLists 4 (g x) ∧ (g x).flatten ≠ [] ∧
      (IsContractible (listComplex (g x)) ↔ p x) := by
  obtain ⟨I, hi, hd, hc, k, h⟩ := Rabin.presentation_family
  obtain ⟨F⟩ := h hp
  exact family_reduction F

end NeuralCodes.Cells
