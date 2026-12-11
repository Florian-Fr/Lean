module

public import TopComb.Unknot.CornerC2
public import TopComb.Unknot.PairNbhdStep

@[expose] public section

/-!
# S0 with a pair clause, for general prism collapses

`s0PairStmt` proves the interface `TopComb.S0PairStmt` (PairNbhdStep.lean). LocatedCorner's
staircase splits an elementary prism collapse `X = Y ∪ C` into corner prism collapses with cells
inside `C` (`collapsesIn_corner_of_prismCell`). Each corner step is `supportedC2_corner_pair`
(CornerC2.lean). The steps compose: the neighbourhood functions agree off `W`, and the sublevel
equivalences are the identity off `W` and preserve the common zero set of the `g`.
-/

noncomputable section

open Set Filter Topology TauCeti

namespace TopComb

/-- **S0 with a pair clause** (`S0PairStmt`), for general prism collapses. -/
theorem s0PairStmt : S0PairStmt := by
  intro m P X Y k φ a b hP hc _ hCint κ _ g hg W hWo hCW ψ' hψ'
  obtain ⟨had, hinj, hY, rfl, hCY⟩ := hc
  set C := φ '' prism a b
  have hchain : CollapsesIn (CornerIn fun _ : Unit => C) (Y ∪ C) Y :=
    collapsesIn_corner_of_prismCell had hinj (j := ()) subset_rfl hY hCY
  suffices key : ∀ X' Y' : Set (Fin m → ℝ), CollapsesIn (CornerIn fun _ : Unit => C) X' Y' →
      ∀ ψ' : (Fin m → ℝ) → ℝ, IsNbhdFn P Y' ψ' →
      ∃ ψ : (Fin m → ℝ) → ℝ, IsNbhdFn P X' ψ ∧ (∀ x ∈ P, x ∉ W → ψ x = ψ' x) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : PLEquiv {x ∈ P | ψ x ≤ ε} {x ∈ P | ψ' x ≤ ε},
          (∀ x : {x ∈ P | ψ x ≤ ε}, (x : Fin m → ℝ) ∉ W →
            (Φ.toHomeomorph x : Fin m → ℝ) = x) ∧
          ∀ x : {x ∈ P | ψ x ≤ ε}, ((∀ i, g i (Φ.toHomeomorph x : Fin m → ℝ) = 0) ↔
            ∀ i, g i (x : Fin m → ℝ) = 0) from key _ _ hchain ψ' hψ'
  intro X' Y' h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro ψ' hψ'
    exact ⟨ψ', hψ', fun _ _ _ => rfl, Eventually.of_forall fun ε =>
      ⟨PLEquiv.refl _, fun _ _ => rfl, fun _ => Iff.rfl⟩⟩
  | head hstep _ ih =>
    intro ψ' hψ'
    obtain ⟨ψ₁, hψ₁, hoff₁, hev₁⟩ := ih ψ' hψ'
    obtain ⟨C', K', -, hY', hCY', rfl, ⟨_, hC'⟩, k', φ', a', b', i₀, had', hinj', hdeg', rfl,
      rfl⟩ := hstep
    have hC'C : φ' '' prism a' b' ⊆ C := hC'
    obtain ⟨ψ, hψ, hoff, hev⟩ := supportedC2_corner_pair hP ⟨had', hinj', hY', rfl, hCY'⟩ hdeg'
      (hC'C.trans hCint) (hWo.mem_nhdsSet.2 (hC'C.trans hCW)) g
      (fun p hp c => by
        obtain ⟨q, hq, hqp⟩ := hC'C ⟨p, hp, rfl⟩
        rw [← hqp]; exact hg q hq c) hψ₁
    refine ⟨ψ, hψ, fun x hx hxW => (hoff x ⟨hx, hxW⟩).trans (hoff₁ x hx hxW), ?_⟩
    filter_upwards [hev, hev₁] with ε ⟨Φ, hΦ, hΦg⟩ ⟨Φ₁, hΦ₁, hΦ₁g⟩
    refine ⟨Φ.trans Φ₁, fun x hxW => ?_, fun x => ?_⟩
    · show (Φ₁.toHomeomorph (Φ.toHomeomorph x) : Fin m → ℝ) = x
      rw [hΦ₁ _ (by rw [hΦ x hxW]; exact hxW), hΦ x hxW]
    · show (∀ i, g i (Φ₁.toHomeomorph (Φ.toHomeomorph x) : Fin m → ℝ) = 0) ↔ _
      rw [hΦ₁g, hΦg]

end TopComb
