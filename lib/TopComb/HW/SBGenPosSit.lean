module

public import TopComb.HW.FKTScaffold
public import TopComb.HW.FKTW8GP

@[expose] public section

/-!
# Step B by the single ball: the situation of one step

The situation of one step of the single-ball proof of Step B of the PL Haefliger–Weber theorem.

* `GenPosAll K f`: `f` is in general position (`GenPos`) on every pair of
  faces `(T, τ)` of `K` with `τ ⊄ T`.
* `Prop7Sit n d K S σ τ rank f`: the hypotheses of `WeberProp7Stmt` for one step, with general
  position of `f` added: `K` of dimension `≤ n` in the range `3 ≤ n`, `3n + 3 ≤ 2d`; `S` the faces
  of an embedded subcomplex containing every face of `K` of smaller cardinality than `σ ∉ S`;
  `rank` an order of `S` refining proper inclusion; `τ ∈ S` the first face of `S` that does not
  meet `σ` cleanly.
* `Prop7Sit.weberProp7Stmt_of`: a proof of the step for every such situation, together with a
  perturbation into general position, gives `WeberProp7Stmt n d`.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

variable {N d : ℕ}

/-- `f` is in general position on every pair of faces `(T, τ)` of `K` with `τ ⊄ T`. -/
def GenPosAll (K : Cx N) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop :=
  ∀ T ∈ K.faces, ∀ τ ∈ K.faces, ¬ τ ⊆ T → GenPos f T τ

/-- **The situation of one step** of the single-ball proof: the hypotheses of `WeberProp7Stmt`,
with `f` in general position on all pairs of faces. -/
structure Prop7Sit (n d : ℕ) {N : ℕ} (K : Cx N) (S : Set (Finset (Fin (N + 1))))
    (σ τ : Finset (Fin (N + 1))) (rank : Finset (Fin (N + 1)) → ℕ)
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) : Prop where
  range : 3 ≤ n ∧ 3 * n + 3 ≤ 2 * d
  card_le : ∀ η ∈ K.faces, #η ≤ n + 1
  sub : S ⊆ K.faces
  memσ : σ ∈ K.faces
  notMem : σ ∉ S
  low : ∀ η ∈ K.faces, #η < #σ → η ∈ S
  down : ∀ η ∈ S, ∀ η' ⊆ η, η'.Nonempty → η' ∈ S
  rank_inj : InjOn rank S
  rank_mono : ∀ η ∈ S, ∀ η' ∈ S, η' ⊂ η → rank η' < rank η
  inv : WInv K f
  gp : GenPosAll K f
  injS : InjOn f (spaceOf S)
  memτ : τ ∈ S
  bad : ¬ Clean f σ τ
  first : ∀ η ∈ S, rank η < rank τ → Clean f σ η

namespace Prop7Sit

variable {n : ℕ} {K : Cx N} {S : Set (Finset (Fin (N + 1)))} {σ τ : Finset (Fin (N + 1))}
  {rank : Finset (Fin (N + 1)) → ℕ} {f : (Fin (N + 1) → ℝ) → Fin d → ℝ}

theorem memτK (h : Prop7Sit n d K S σ τ rank f) : τ ∈ K.faces := h.sub h.memτ

/-- The double pairs of the situation lie in the open faces, and `σ ∩ τ ≠ ∅`
(`mem_openFace_of_double`). -/
theorem mem_openFace (h : Prop7Sit n d K S σ τ rank f) {x y : Fin (N + 1) → ℝ}
    (hx : x ∈ face σ) (hy : y ∈ face τ) (hxy : f x = f y) (hne : x ≠ y) :
    x ∈ openFace σ ∧ y ∈ openFace τ ∧ (σ ∩ τ).Nonempty :=
  mem_openFace_of_double h.sub h.memσ h.notMem h.low h.down h.rank_mono h.inv h.injS h.memτ
    h.first hx hy hxy hne

/-- The bad pair has a double point. -/
theorem exists_double (h : Prop7Sit n d K S σ τ rank f) :
    ∃ x ∈ face σ, ∃ y ∈ face τ, f x = f y ∧ x ≠ y ∧ f x ∉ f '' face (σ ∩ τ) := by
  obtain ⟨z, ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩, hz⟩ := not_subset.1 h.bad
  refine ⟨x, hx, y, hy, hyx.symm, fun hxy => hz ⟨x, ?_, rfl⟩, hz⟩
  rw [face_inter]
  exact ⟨hx, hxy ▸ hy⟩

end Prop7Sit

/-- **The reduction to one step in general position.** If every situation `Prop7Sit` admits the
step of `WeberProp7Stmt`, and every map with Weber's invariant can be put in general position
keeping the injectivity on `|L|` and on the faces already clean with `σ` (in the form
needed here), then `WeberProp7Stmt n d` holds. -/
theorem Prop7Sit.weberProp7Stmt_of {n d : ℕ}
    (hstep : ∀ (N : ℕ) (K : Cx N) (S : Set (Finset (Fin (N + 1)))) (σ τ : Finset (Fin (N + 1)))
      (rank : Finset (Fin (N + 1)) → ℕ) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
      Prop7Sit n d K S σ τ rank f →
      ∃ f' : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K f' ∧ InjOn f' (spaceOf S) ∧
        ∀ η ∈ S, rank η ≤ rank τ → Clean f' σ η)
    (hgp : ∀ (N : ℕ) (K : Cx N) (S : Set (Finset (Fin (N + 1)))) (σ : Finset (Fin (N + 1)))
      (C : Set (Finset (Fin (N + 1)))) (f : (Fin (N + 1) → ℝ) → Fin d → ℝ),
      S ⊆ K.faces → σ ∈ K.faces → C ⊆ K.faces → WInv K f → InjOn f (spaceOf S) →
      (∀ η ∈ C, Clean f σ η) →
      ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K g ∧ GenPosAll K g ∧ InjOn g (spaceOf S) ∧
        ∀ η ∈ C, Clean g σ η)
    (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) : WeberProp7Stmt n d := by
  intro N K hK S σ hSK hσK hσS hlow hdown rank hinj hmono f hf hfS τ hτS hbad hfirst
  obtain ⟨g, hg, hgp', hgS, hgc⟩ := hgp N K S σ {η | η ∈ S ∧ rank η < rank τ} f hSK hσK
    (fun η hη => hSK hη.1) hf hfS fun η hη => hfirst η hη.1 hη.2
  by_cases hc : Clean g σ τ
  · refine ⟨g, hg, hgS, fun η hη hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact hgc η ⟨hη, hlt⟩
    · rwa [hinj hη hτS heq]
  · exact hstep N K S σ τ rank g ⟨⟨hn, hd⟩, hK, hSK, hσK, hσS, hlow, hdown, hinj, hmono, hg, hgp',
      hgS, hτS, hc, fun η hη hlt => hgc η ⟨hη, hlt⟩⟩

end TopComb.HW
