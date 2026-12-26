module

public import TopComb.TutteHomotopy.FourthKind

/-!
# Tutte's homotopy theorem for modular cuts

Let `Γ` be a modular cut of a finite geometric lattice `L`, and let `𝒞` be a family of cycles of the
Tutte graph of `Γ` that contains the elementary triangles and the squares of the third and of the
fourth kind.

* `TopComb.TutteHomotopy.homotopic_of_elementary`: any two walks with the same ends in the Tutte
  graph are homotopic.
* `TopComb.TutteHomotopy.homotopic_of_planar`: the squares of the fourth kind are not needed if
  there is no `ThetaFrame`.
* `TopComb.TutteHomotopy.homotopic_of_forall_adj_coatom`: the squares of the fourth kind are not
  needed if no two coatoms outside of `Γ` with an intersection of corank two cover the lattice.

## References

* W. T. Tutte, *A homotopy theorem for matroids. I*, Trans. Amer. Math. Soc. 88 (1958), 144–160.
* M. Baker, T. Jin, O. Lorscheid, *A modern perspective on Tutte's homotopy theorem*,
  arXiv:2601.02582, Theorem 2.12 and Appendix B.
-/

@[expose] public section

open SimpleGraph TopComb.PolygonComplexes

namespace TopComb.TutteHomotopy

variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] [IsUpperModularLattice L]
  [IsAtomistic L] {Γ : Set L} {𝒞 : Set (tutteGraph Γ).Subgraph}

/-- The homotopy theorem follows if there is no counterexample to the lemma on special paths. -/
theorem homotopic_of_no_specialConfig (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞)
    (h : ∀ F W Y F₁ F₂, ¬ SpecialConfig 𝒞 F W Y F₁ F₂) {X Y : OffCoatom Γ}
    (p q : (tutteGraph Γ).Walk X Y) : WalkHomotopic (CellLoop 𝒞) p q := by
  suffices H : ∀ F : L, Indecomposable F → HomotopyOn 𝒞 F by
    obtain ⟨F, hF, hpq⟩ := exists_indecomposable_onFlat (p.append q.reverse)
    have := onFlat_append.1 hpq
    exact cls_eq_iff.1 (H F hF p q this.1 (onFlat_reverse.1 this.2))
  intro F
  induction F using (wellFounded_gt (α := L)).induction with
  | _ F ih =>
  intro hF
  refine homotopyOn_of_covBy hΓ h𝒞 ?_ hF fun G hG hGi => ih G hG.lt hGi
  intro W Y F₁ F₂ hd hr h₁ h₂ r₁ r₂ hF₁ hF₂ le₁ le₂ hne p q hp hq
  by_contra hpq
  have lt₁ : F < F₁ := hF₁.lt_of_ne fun e => hne (eq_of_rk_le (e ▸ hF₂) (by omega))
  have lt₂ : F < F₂ := hF₂.lt_of_ne fun e => hne (eq_of_rk_le (e ▸ hF₁) (by omega)).symm
  refine h F W Y F₁ F₂ ⟨hΓ, fun H hH hFH => ih H hFH hH, hd, hr, hF, h₁, h₂, r₁, r₂, le₁, le₂, lt₁,
    lt₂, hne, fun p' q' hp' hq' e => hpq ?_⟩
  exact ((ih F₁ lt₁ h₁ p p' hp hp').trans e).trans (ih F₂ lt₂ h₂ q' q hq' hq)

/-- **Tutte's homotopy theorem.** Any two walks with the same ends in the Tutte graph of a modular
cut are homotopic with respect to the elementary cycles of the four kinds. -/
theorem homotopic_of_elementary (hΓ : IsModularCut Γ) (h𝒞 : ContainsElementaryCycles Γ 𝒞)
    {X Y : OffCoatom Γ} (p q : (tutteGraph Γ).Walk X Y) : WalkHomotopic (CellLoop 𝒞) p q :=
  homotopic_of_no_specialConfig hΓ h𝒞.toContainsPlanarCycles
    (fun _ _ _ _ _ h => h.false_of_elementary h𝒞) p q

/-- **Tutte's homotopy theorem without squares of the fourth kind.** If there is no
`ThetaFrame`, any two walks with the same ends in the Tutte graph of a modular cut are homotopic
with respect to the elementary cycles of the first three kinds. -/
theorem homotopic_of_planar (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞)
    (h : ∀ (F : L) (b : Fin 3 × Fin 2 → L), ¬ ThetaFrame Γ F b) {X Y : OffCoatom Γ}
    (p q : (tutteGraph Γ).Walk X Y) : WalkHomotopic (CellLoop 𝒞) p q :=
  homotopic_of_no_specialConfig hΓ h𝒞
    (fun F _ _ _ _ h' => let ⟨b, hb, _⟩ := h'.exists_thetaFrame; h F b hb) p q

/-- **The special case without covering pairs.** If no two coatoms outside of `Γ` with an
intersection of corank two cover the lattice, any two walks with the same ends in the Tutte graph
are homotopic with respect to the elementary cycles of the first three kinds. -/
theorem homotopic_of_forall_adj_coatom (hΓ : IsModularCut Γ) (h𝒞 : ContainsPlanarCycles Γ 𝒞)
    (h : ∀ X Y : OffCoatom Γ, X ≠ Y → rk (X.1 ⊓ Y.1) + 2 = rk (⊤ : L) → ¬ Covering X.1 Y.1)
    {X Y : OffCoatom Γ} (p q : (tutteGraph Γ).Walk X Y) : WalkHomotopic (CellLoop 𝒞) p q :=
  homotopic_of_no_specialConfig hΓ h𝒞 (fun _ W Y _ _ h' => h W Y
    (fun e => h'.ne_coatom (congrArg Subtype.val e)) h'.corank_inf h'.covering) p q

end TopComb.TutteHomotopy
