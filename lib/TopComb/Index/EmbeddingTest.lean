module

public import TopComb.Index.Spaces
public import TopComb.Embedding.Spaces

@[expose] public section

/-!
# The deleted join test for embeddings

For a simplicial complex `K ⊆ Δ_N` (`TopComb.Cx N`), the deleted join `K^{*2}_Δ` is the subspace of
`(Δ_N)^{*2}_Δ` of the points `t x ⊕ (1 - t) y` whose two factors are supported on faces of `K`
(`Z2.complexDeletedJoin K`), with the exchange of the factors.

* `Z2.indexLE_complexDeletedJoin_of_mem_aemb`: an almost-embedding `f : |K| → ℝ^d` (points with
  disjoint supports have distinct images, `TopComb.Embedding.AEmb`) gives an odd map
  `K^{*2}_Δ → ℝ^{d+1} ∖ 0`, `t x ⊕ (1 - t) y ↦ (t f(x) - (1 - t) f(y), 2t - 1)` (through a
  continuous extension of `f` to `ℝ^{N+1}`, `TopComb.simplexJoinMap`); so `ind K^{*2}_Δ ≤ d`.
* **U7** (`Z2.aemb_eq_empty_of_not_indexLE`, `Z2.not_isEmbedding_of_not_indexLE`): if
  `ind K^{*2}_Δ ≥ d + 1`, that is `¬ Z2.IndexLE K^{*2}_Δ d`, then `K` has no almost-embedding and
  no embedding in `ℝ^d`.

This is the standard deleted join test; see J. Matoušek, *Using the Borsuk–Ulam Theorem*,
Section 5.8.
-/

noncomputable section
open Set Topology

namespace TopComb.Z2

open _root_.TopComb.Embedding

local notation "E" d:max => EuclideanSpace ℝ (Fin d)

/-- The deleted join `K^{*2}_Δ` of a complex `K ⊆ Δ_N`: the points of `(Δ_N)^{*2}_Δ` whose
nonzero factors are supported on faces of `K`. -/
def complexDeletedJoin {N : ℕ} (K : Cx N) : SubMulAction ℤˣ (SimplexDeletedJoin N) where
  carrier := {z | ∀ i, (supp (z.pt i)).Nonempty → supp (z.pt i) ∈ K.faces}
  smul_mem' u z hz := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hz
    · intro i
      rw [z.pt_neg_one_smul]
      exact hz _

/-- The vector `(v, a)` of `ℝ^{d+1}`, with `a` in the first coordinate. -/
private def consVec {d : ℕ} (p : (Fin d → ℝ) × ℝ) : Fin (d + 1) → ℝ := Fin.cons p.2 p.1

private theorem consVec_neg {d : ℕ} (p : (Fin d → ℝ) × ℝ) : consVec (-p) = -consVec p := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [consVec]

private theorem consVec_eq_zero {d : ℕ} {p : (Fin d → ℝ) × ℝ} (h : consVec p = 0) : p = 0 := by
  have h0 := congrFun h 0
  simp only [consVec, Fin.cons_zero, Pi.zero_apply] at h0
  refine Prod.ext (funext fun j => ?_) h0
  have := congrFun h j.succ
  simpa [consVec] using this

private theorem continuous_consVec (d : ℕ) : Continuous (consVec (d := d)) := by
  refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
  · simpa [consVec] using continuous_snd
  · simp only [consVec, Fin.cons_succ]
    exact (continuous_apply j).comp continuous_fst

/-- **The deleted join test map**: an almost-embedding of `K` in `ℝ^d` gives `ind K^{*2}_Δ ≤ d`. -/
theorem indexLE_complexDeletedJoin_of_mem_aemb {N d : ℕ} (K : Cx N) {f : C(K.space, E d)}
    (hf : f ∈ AEmb K d) : IndexLE (complexDeletedJoin K) d := by
  classical
  let f' : (Fin (N + 1) → ℝ) → Fin d → ℝ := fun x =>
    if hx : x ∈ K.space then WithLp.ofLp (f ⟨x, hx⟩) else 0
  have hf' : ContinuousOn f' K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (PiLp.continuous_ofLp 2 _).comp f.continuous using 1
    funext x
    simp [f', x.property]
  obtain ⟨h, hc, heq⟩ := exists_continuous_extension K.isClosed_space hf'
  let z : complexDeletedJoin K → Fin (N + 1) → ℝ := fun w => w.val.pt 0 - w.val.pt 1
  have hz : Continuous z :=
    (((continuous_apply 0).comp (SimplexDeletedJoin.continuous_pt N)).sub
      ((continuous_apply 1).comp (SimplexDeletedJoin.continuous_pt N))).comp continuous_subtype_val
  refine indexLE_of_forall_ne_zero (f := fun w => consVec (simplexJoinMap h (z w)))
    ((continuous_consVec d).comp ((continuous_simplexJoinMap hc.continuousOn).comp hz))
    (fun w => ?_) (fun w hw => ?_)
  · have : z ((-1 : ℤˣ) • w) = -z w := by
      change ((-1 : ℤˣ) • w.val).pt 0 -
        ((-1 : ℤˣ) • w.val).pt 1 = _
      rw [SimplexDeletedJoin.pt_neg_one_smul, SimplexDeletedJoin.pt_neg_one_smul,
        Equiv.swap_apply_left, Equiv.swap_apply_right, neg_sub]
    rw [this, simplexJoinMap_neg, consVec_neg]
  · set v : SimplexDeletedJoin N := w.val
    have hJ := v.pt_mem
    have hz0 : z w ≠ 0 := fun h0 => by
      have hs := sum_sub_abs_of_mem_J hJ
      have hv (i : Fin (N + 1)) : v.pt 0 i - v.pt 1 i = 0 := congrFun h0 i
      simp [hv] at hs
    obtain ⟨hp, hn, x, ⟨a, ha, rfl⟩, b, hb, hab⟩ := simplexJoinMap_eq_zero hz0 (consVec_eq_zero hw)
    have hpos : posSupp (z w) ⊆ supp (v.pt 0) := fun i hi => by
      have := mem_posSupp.1 hi
      have h1 := hJ.1 1 i
      exact mem_supp.2 (by change 0 < v.pt 0 i - v.pt 1 i at this; linarith)
    have hneg : negSupp (z w) ⊆ supp (v.pt 1) := fun i hi => by
      have := mem_negSupp.1 hi
      have h0 := hJ.1 0 i
      exact mem_supp.2 (by change v.pt 0 i - v.pt 1 i < 0 at this; linarith)
    have hK0 : supp (v.pt 0) ∈ K.faces := w.property 0 (hp.mono hpos)
    have hK1 : supp (v.pt 1) ∈ K.faces := w.property 1 (hn.mono hneg)
    have haK : a ∈ K.space := K.face_subset_space hK0 ⟨ha.1, ha.2.trans hpos⟩
    have hbK : b ∈ K.space := K.face_subset_space hK1 ⟨hb.1, hb.2.trans hneg⟩
    refine hf ⟨a, haK⟩ ⟨b, hbK⟩ ((disjoint_posSupp_negSupp (z w)).mono ha.2 hb.2) ?_
    have h1 := heq haK
    have h2 := heq hbK
    simp only [f', haK, hbK, dite_true] at h1 h2
    apply (WithLp.ofLp_injective 2)
    rw [← h1, ← h2, hab]

/-- **U7, almost-embeddings**: if `ind K^{*2}_Δ ≥ d + 1`, then `K` has no almost-embedding in
`ℝ^d`. -/
theorem aemb_eq_empty_of_not_indexLE {N d : ℕ} (K : Cx N)
    (h : ¬ IndexLE (complexDeletedJoin K) d) : AEmb K d = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hf => h (indexLE_complexDeletedJoin_of_mem_aemb K hf)

/-- **U7**: if `ind K^{*2}_Δ ≥ d + 1`, then `K` does not embed in `ℝ^d`. -/
theorem not_isEmbedding_of_not_indexLE {N d : ℕ} (K : Cx N)
    (h : ¬ IndexLE (complexDeletedJoin K) d) (f : C(K.space, E d)) : ¬ IsEmbedding f :=
  fun hf => h (indexLE_complexDeletedJoin_of_mem_aemb K (embToAemb K d ⟨f, hf⟩).property)

/-- **U7, numerical form**: if `d < ind K^{*2}_Δ`, then `K` does not embed in `ℝ^d`. -/
theorem not_isEmbedding_of_lt_ind {N d : ℕ} (K : Cx N)
    (h : (d : WithBot ℕ∞) < ind (complexDeletedJoin K)) (f : C(K.space, E d)) :
    ¬ IsEmbedding f :=
  not_isEmbedding_of_not_indexLE K (lt_ind_iff.mp h) f

end TopComb.Z2
