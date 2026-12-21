module

public import TopComb.HW.SBStep
public import TopComb.HW.SBGenPos
public import TopComb.HW.Statement
public import TopComb.HW.StepA

@[expose] public section

/-!
# Step B by the single ball: the assembly

The assembly of the single-ball proof of Step B.

* `exists_genPos_clean`: the perturbation into general position keeping the injectivity on `|L|`
  and the clean pairs (`gpPerturb` with the families `S` and `{σ, η}`, `clean_iff_injOn_union`),
  in the form taken by `Prop7Sit.weberProp7Stmt_of`.
* `weberProp7Stmt_of_pullback`: `WeberProp7Stmt n d` for `3 ≤ n`, `3n + 3 ≤ 2d`, from the step
  `prop7_core`, the move `ballMoveStmt_of` and Lemma 4 in the cube model
  (`fillEmbStmt_of_signedCut` with Lemma 1, `signedCutBallStmt`).
* `fktStmt_of_prop7`, `fktStmt_of_pullback`: Step B, `FKTStmt n d`, by `exists_plEmb_of_prop7`.
* `weberStmt_of_pullback`: `WeberStmt`, by `weber_of` with Step A (`nondegAEStmt_of_le`).

The two statements `SignedPullbackStmt` (the pullback of a signed function) and
`SimplicialTriStmt` (the simplicial pullback triangulations), are the only hypotheses of the last
three theorems; `HW/SBFinal.lean` discharges them.
-/

noncomputable section

open Set Finset

namespace TopComb.HW

/-- **The perturbation of the step**: a map with Weber's invariant, injective on
`|L|` and clean with `σ` on the faces of `C`, can be put in general position on all pairs of faces
keeping these properties. -/
theorem exists_genPos_clean {N d : ℕ} (K : Cx N) (S : Set (Finset (Fin (N + 1))))
    (σ : Finset (Fin (N + 1))) (C : Set (Finset (Fin (N + 1))))
    (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (hSK : S ⊆ K.faces) (hσK : σ ∈ K.faces)
    (hCK : C ⊆ K.faces) (hf : WInv K f) (hfS : InjOn f (spaceOf S))
    (hc : ∀ η ∈ C, Clean f σ η) :
    ∃ g : (Fin (N + 1) → ℝ) → Fin d → ℝ, WInv K g ∧ GenPosAll K g ∧ InjOn g (spaceOf S) ∧
      ∀ η ∈ C, Clean g σ η := by
  have hsp : ∀ η : Finset (Fin (N + 1)),
      spaceOf ({σ, η} : Set (Finset (Fin (N + 1)))) = face σ ∪ face η := fun η => by
    simp [spaceOf]
  have : Finite C := (Set.toFinite C).to_subtype
  let T : Option C → Set (Finset (Fin (N + 1))) := fun o => o.elim S fun η => {σ, η.1}
  have hTK : ∀ o, T o ⊆ K.faces := by
    rintro (_ | ⟨η, hη⟩)
    · exact hSK
    · exact insert_subset hσK (singleton_subset_iff.2 (hCK hη))
  have hTinj : ∀ o, InjOn f (spaceOf (T o)) := by
    rintro (_ | ⟨η, hη⟩)
    · exact hfS
    · show InjOn f (spaceOf {σ, η})
      rw [hsp]
      exact (clean_iff_injOn_union (hf.2.1 σ hσK) (hf.2.1 η (hCK hη))).1 (hc η hη)
  obtain ⟨g, hg, hgp, hgT, -⟩ := gpPerturb N d K f hf (Option C) T hTK hTinj 1 one_pos
  refine ⟨g, hg, hgp, hgT none, fun η hη => ?_⟩
  have := hgT (some ⟨η, hη⟩)
  change InjOn g (spaceOf {σ, η}) at this
  rw [hsp] at this
  exact (clean_iff_injOn_union (hg.2.1 σ hσK) (hg.2.1 η (hCK hη))).2 this

/-- **Weber's Prop. 7 in the range** (`3 ≤ n`, `3n + 3 ≤ 2d`) by the single-ball proof, with the
two statements `SignedPullbackStmt` and `SimplicialTriStmt` as hypotheses. -/
theorem weberProp7Stmt_of_pullback (hPB : SignedPullbackStmt) (hST : SimplicialTriStmt)
    {n d : ℕ} (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) : WeberProp7Stmt n d :=
  Prop7Sit.weberProp7Stmt_of
    (fun _ _ _ _ _ _ _ h =>
      prop7_core (ballMoveStmt_of (fillEmbStmt_of_signedCut signedCutBallStmt hPB hST)) h)
    (fun _ K S σ C f => exists_genPos_clean K S σ C f) hn hd

/-- **Step B from Weber's Prop. 7.** -/
theorem fktStmt_of_prop7 {n d : ℕ} (h7 : WeberProp7Stmt n d) : FKTStmt n d :=
  fun _ K hK f hpl hinj hdisj => exists_plEmb_of_prop7 h7 K hK f hpl hinj hdisj

/-- **Step B** (`FKTStmt n d`) in the range `3 ≤ n`, `3n + 3 ≤ 2d`, with the two statements
`SignedPullbackStmt`, `SimplicialTriStmt` as hypotheses. -/
theorem fktStmt_of_pullback (hPB : SignedPullbackStmt) (hST : SimplicialTriStmt) {n d : ℕ}
    (hn : 3 ≤ n) (hd : 3 * n + 3 ≤ 2 * d) : FKTStmt n d :=
  fktStmt_of_prop7 (weberProp7Stmt_of_pullback hPB hST hn hd)

/-- **The PL existence statement `WeberStmt`**, from Step A (`nondegAEStmt_of_le`) and Step B,
with `SignedPullbackStmt` and `SimplicialTriStmt` as hypotheses. -/
theorem weberStmt_of_pullback (hPB : SignedPullbackStmt) (hST : SimplicialTriStmt) :
    WeberStmt :=
  weber_of (fun _ _ hn hd => nondegAEStmt_of_le hn hd) fun _ _ hn hd =>
    fktStmt_of_pullback hPB hST hn hd

end TopComb.HW
