module

public import TopComb.TopologicalPach.CochainFacet
public import TopComb.TopologicalPach.CochainHit
public import TopComb.TopologicalPach.Blowup

/-! # The coboundary criterion for sharp topological Pach families

A uniformly dense top-dimensional intersection cochain with zero class yields a Pach family
with logarithmic side growth of exponent 1/(d-1). The argument uses the dense pattern lemma
and the sharp hypergraph blow-up theorem.

The geometric hypotheses below are stated separately: a point has a coboundary cochain of
dense support, whose nonzero evaluations certify that the original simplex maps over the
point. No assertion about the existence of that intersection data is built into the proof.
-/

@[expose] public section
noncomputable section
namespace TopComb.TopologicalPach

open Finset Expansion Real

variable {d n s : ℕ}

/-- Maximal size of a box in a nonempty transversal relation. -/
theorem exists_maximal_hasBox (A : Finset (Fin (d+1) → Fin n)) (hA : A.Nonempty) :
    ∃ m : ℕ, 1 ≤ m ∧ HasBox A m ∧ ¬ HasBox A (m+1) := by
  classical
  obtain ⟨a, ha⟩ := hA
  have hone : HasBox A 1 := ⟨fun i _ => a i, fun _ => Function.injective_of_subsingleton _,
    mem_boxArrays.mpr (fun _ => ha)⟩
  let P : Set ℕ := {m | HasBox A m}
  have hb : BddAbove P := ⟨n, fun s hs => by
    obtain ⟨v, hv, _⟩ := hs
    simpa using Fintype.card_le_of_injective (v 0) (hv 0)⟩
  have hm : sSup P ∈ P := Nat.sSup_mem ⟨1, hone⟩ hb
  refine ⟨sSup P, le_csSup hb hone, hm, ?_⟩
  intro hn
  have hle : sSup P + 1 ≤ sSup P := le_csSup hb hn
  omega

/-- The dense-coboundary version of the sharp blow-up bound, for arbitrary finite ring
coefficients. -/
theorem exists_sharp_box_of_facetCoboundary {F : Type*} [Ring F] [Fintype F]
    (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n],
      ∀ β : Fin (d+1) → (Fin d → Fin n) → F,
        δ * (n:ℝ)^(d+1) ≤ #(facetSupport β) →
        ∃ s : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧ HasBox (facetSupport β) s := by
  have hF : 0 < (Fintype.card F:ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  let ε := δ / (Fintype.card F : ℝ)^(d+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨c, hc, h⟩ := sharp_logarithmic_bound hd hε
  refine ⟨c, hc, ?_⟩
  intro n _ β hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨v, hv, hv'⟩ := exists_dense_facetPattern β δ hδ hn
  let A := facetPatternFamily β v
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hε (pow_pos hn' _)).trans_le hv))
  obtain ⟨m, hm, hm', hmno⟩ := exists_maximal_hasBox A hA
  have hl := h n m A (facetPatternFamily_clique β v) hm hv hmno
  refine ⟨m, hl, HasBox.mono ?_ hm'⟩
  intro a ha
  exact (mem_facetSupport β a).mpr (by rwa [signedFacetCoboundary_eq_of_mem ha])

/-- If some point in the target of each map admits a uniformly dense mod-two coboundary
certifying which original simplices cover it, the topological Pach family for that map
has the sharp logarithmic size. The assertion applies to arbitrary target types; all the
geometry is in the dense intersection-cochain criterion. -/
theorem sharp_Pach_of_dense_coboundary (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ {M : Type*}
      (f : (complex d n).Realization → M) (p : M) (z : Finset (Vert d n) → ZMod 2),
      IsCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z →
      δ ≤ (normalizedNorm (multipartite (Fin (d+1)) (Fin n))).norm
        (multipartite (Fin (d+1)) (Fin n)) (d+1) z →
      (∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p) →
      ∃ s : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  let ε := δ / (2:ℝ)^(d+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨c, hc, h⟩ := sharp_logarithmic_bound hd hε
  refine ⟨c, hc, ?_⟩
  intro n _ M f p z hz hz' hhit
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨A, hA, hA', hsupp⟩ := exists_dense_clique_of_coboundary z hδ hz hz'
  have hnonempty : A.Nonempty :=
    card_pos.mp (Nat.cast_pos.mp ((mul_pos hε (pow_pos hn _)).trans_le hA'))
  obtain ⟨m, hm, hm', hmno⟩ := exists_maximal_hasBox A hnonempty
  refine ⟨m, h n m A hA hm hA' hmno, exists_PachFamily_of_hasBox_hitIn (HasBox.mono ?_ hm')⟩
  exact fun a ha => hhit a (hsupp a ha)

end TopComb.TopologicalPach
