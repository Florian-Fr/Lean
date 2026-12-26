module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Skeleton
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TopComb.Tverberg.Tverberg

/-!
# The van Kampen–Flores theorem for realizations of simplicial complexes

`not_injective_realization_skeleton`: the realization of the `d`-skeleton of the simplex with
`2d + 3` vertices has no continuous injective map to `ℝ^{2d}`. This is the case of pairs of disjoint
faces of `TopComb.van_kampen_flores`, read on the realization of the simplicial complex.

## References

* A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, (9.1).
* E. R. van Kampen, *Komplexe in euklidischen Räumen*, Abh. Math. Sem. Univ. Hamburg 9 (1933),
  72–78.
* A. Flores, *Über die Existenz n-dimensionaler Komplexe, die nicht in den R_2n topologisch
  einbettbar sind*, Ergebnisse eines mathematischen Kolloquiums 5 (1933), 17–24.
-/

@[expose] public section

open Set TauCeti TauCeti.SetLike AbstractSimplicialComplex TauCeti.AbstractSimplicialComplex

namespace TopComb.SimplicialTopology

/-- **The van Kampen–Flores theorem.** The `d`-skeleton of the simplex with `2d + 3` vertices has no
continuous injective map to `ℝ^{2d}`. -/
theorem not_injective_realization_skeleton {V : Type*} [Fintype V] {d : ℕ}
    (hV : Fintype.card V = 2 * d + 3)
    (f : C(((⊤ : AbstractSimplicialComplex V).skeleton d).Realization,
      EuclideanSpace ℝ (Fin (2 * d)))) : ¬ Function.Injective f := by
  classical
  intro hinj
  let K := (⊤ : AbstractSimplicialComplex V).skeleton d
  have hfin : K.faces.Finite := Set.toFinite _
  let c : K.Realization → V → ℝ := fun x => x.1
  let e : Fin ((d * 2 + 2) * (2 - 1) + 1) ≃ V :=
    (finCongr (by rw [hV]; omega)).trans (Fintype.equivFin V).symm
  let h : C(range c, Fin (d * 2) → ℝ) :=
    ⟨fun y i => f ((K.realizationHomeomorphRange hfin).symm y) (finCongr (by omega) i), by
      fun_prop⟩
  obtain ⟨H, hH⟩ := h.exists_restrict_eq (K.isClosedEmbedding_realization_coe hfin).isClosed_range
  let F : (Fin ((d * 2 + 2) * (2 - 1) + 1) → ℝ) → Fin (d * 2) → ℝ := fun x => H (x ∘ e.symm)
  have hF : Continuous F := by fun_prop
  obtain ⟨σ, ⟨hσ, hdisj⟩, y, hy⟩ :=
    van_kampen_flores (r := 2) (k := d) Nat.prime_two.isPrimePow F hF.continuousOn
  have key (i : Fin 2) : ∃ p : K.Realization, p.1.support ⊆ (σ i).map e.toEmbedding ∧
      ∀ j, f p (finCongr (by omega) j) = y j := by
    obtain ⟨x, ⟨⟨hx0, hx1⟩, hxσ⟩, hxy⟩ := hy i
    let z : V →₀ ℝ := Finsupp.equivFunOnFinite.symm (x ∘ e.symm)
    have hz (v : V) : z v = x (e.symm v) := rfl
    have hzσ : z.support ⊆ (σ i).map e.toEmbedding := fun v hv => by
      rw [Finsupp.mem_support_iff, hz] at hv
      refine Finset.mem_map.2 ⟨e.symm v, hxσ ?_, by simp⟩
      simpa [supp] using hv
    have hz1 : z.sum (fun _ r => r) = 1 := by
      rw [Finsupp.sum_fintype _ _ (by simp), ← hx1]
      exact Fintype.sum_equiv e.symm _ _ fun v => hz v
    have hzK : z ∈ (standardGeometricComplex K).space := by
      rw [mem_standardGeometricComplex_space_iff]
      refine ⟨fun v => hx0 _, hz1, mem_skeleton.2 ⟨mem_top_iff.2 ?_, ?_⟩⟩
      · rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
        intro h0
        rw [h0] at hz1
        simp at hz1
      · have h1 : (σ i).card ≤ d * (2 - 1) + 1 := (hσ i).2
        have h2 := Finset.card_le_card hzσ
        rw [Finset.card_map] at h2
        omega
    refine ⟨⟨z, hzK⟩, hzσ, fun j => ?_⟩
    have h1 : H (c ⟨z, hzK⟩) = h ⟨c ⟨z, hzK⟩, mem_range_self _⟩ :=
      DFunLike.congr_fun hH ⟨c ⟨z, hzK⟩, mem_range_self _⟩
    have h2 : (K.realizationHomeomorphRange hfin).symm ⟨c ⟨z, hzK⟩, mem_range_self _⟩ =
        ⟨z, hzK⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (K.coe_realizationHomeomorphRange_apply hfin _).symm
    rw [← hxy]
    change _ = H (c ⟨z, hzK⟩) j
    rw [h1]
    change _ = f ((K.realizationHomeomorphRange hfin).symm _) _
    rw [h2]
  obtain ⟨p, hp, hpy⟩ := key 0
  obtain ⟨q, hq, hqy⟩ := key 1
  have hpq : p = q := hinj (PiLp.ext fun i => by
    have := (hpy (finCongr (by omega) i)).trans (hqy (finCongr (by omega) i)).symm
    simpa using this)
  subst hpq
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces (support_mem K p)).1
  exact Finset.disjoint_left.1 ((Finset.disjoint_map _).2 (hdisj 0 1 (by decide))) (hp hv) (hq hv)

end TopComb.SimplicialTopology
