module

public import TopComb.Index.Products.StiefelExtension

@[expose] public section

/-!
# Zeros on the restricted frame space

The subspace in Corollary 3.5 of arXiv:1902.00935 consists of orthonormal frames whose
`j`-th vector belongs to the first `n - k + j + 1` coordinate directions, with `j` numbered
from zero. Equivariant extension followed by the coordinate constraints proves the corollary.
-/

noncomputable section

open TopComb

namespace StiefelBU

/-- The subspace `M` of Corollary 3.5 of arXiv:1902.00935. Vector `j` is supported on the first
`n - k + j + 1` coordinates. -/
def restrictedFrameSet (k n : ℕ) : Set (Z2.Stiefel k n) :=
  {f | ∀ (j : Fin k) (t : Fin n), n - k + j.val + 1 ≤ t.val → f.vec j t = 0}

/-- The restricted frame space `M` with its subspace topology. -/
abbrev RestrictedFrame (k n : ℕ) := ↥(restrictedFrameSet k n)

/-- The restricted frame space is closed in the Stiefel manifold. -/
theorem isClosed_restrictedFrameSet (k n : ℕ) : IsClosed (restrictedFrameSet k n) := by
  simp only [restrictedFrameSet, Set.ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_apply t).comp
    ((continuous_apply j).comp (Z2.Stiefel.continuous_vec k n))) continuous_const

/-- The support conditions are invariant under independent changes of vector signs. -/
theorem restrictedFrameSet_negAt {k n : ℕ} {f : Z2.Stiefel k n}
    (hf : f ∈ restrictedFrameSet k n) (i : Fin k) :
    f.negAt i ∈ restrictedFrameSet k n := by
  intro j t ht
  rw [Z2.Stiefel.vec_negAt]
  by_cases hji : j = i
  · subst j
    simp [hf i t ht]
  · simp [hji, hf j t ht]

/-- The action of the `i`-th generator on the restricted frame space. -/
def restrictedNegAt {k n : ℕ} (i : Fin k) (f : RestrictedFrame k n) :
    RestrictedFrame k n := ⟨f.1.negAt i, restrictedFrameSet_negAt f.2 i⟩

/-- Corollary 3.5 of arXiv:1902.00935. Every continuous equivariant map on the restricted
frame space `M` with `n - k` target coordinates for each generator has a zero. -/
theorem corollary_3_5 {k n : ℕ} (hk : k ≤ n)
    (F : RestrictedFrame k n → Fin k × Fin (n - k) → ℝ) (hF : Continuous F)
    (heq : ∀ f i p, F (restrictedNegAt i f) p =
      (if i = p.1 then -1 else 1) * F f p) : ∃ f, F f = 0 := by
  classical
  obtain ⟨g, hg, hgeq, hgF⟩ := Z2.Stiefel.exists_equivariant_extension
    (isClosed_restrictedFrameSet k n) (fun _ hf i => restrictedFrameSet_negAt hf i)
    (fun (p : Fin k × Fin (n - k)) i => if i = p.1 then -1 else 1)
    (by intro p i; split_ifs <;> norm_num) F hF heq
  let G (f : Z2.Stiefel k n) (p : Σ j : Fin k, Fin (n - (j.val + 1))) : ℝ :=
    if ht : p.2.val < n - k then g f (p.1, ⟨p.2.val, ht⟩)
    else f.vec p.1 ⟨p.1.val + 1 + p.2.val, by have := p.2.isLt; omega⟩
  have hG : Continuous G := by
    refine continuous_pi fun p => ?_
    by_cases ht : p.2.val < n - k
    · simpa [G, ht, Function.comp_def] using (continuous_apply (p.1, ⟨p.2.val, ht⟩)).comp hg
    · simpa [G, ht, Function.comp_def] using (continuous_apply
        (⟨p.1.val + 1 + p.2.val, by have := p.2.isLt; omega⟩ : Fin n)).comp
        ((continuous_apply p.1).comp (Z2.Stiefel.continuous_vec k n))
  have hGeq : ∀ f i p, G (f.negAt i) p = (if i = p.1 then -1 else 1) * G f p := by
    intro f i p
    by_cases ht : p.2.val < n - k
    · simpa [G, ht] using hgeq f i (p.1, ⟨p.2.val, ht⟩)
    · by_cases hij : i = p.1
      · subst i
        simp [G, ht, Z2.Stiefel.vec_negAt]
      · simp [G, ht, Z2.Stiefel.vec_negAt, hij, Ne.symm hij]
  obtain ⟨f, hf⟩ := Products.exists_zero_stiefel hk G hG hGeq
  have hmem : f ∈ restrictedFrameSet k n := by
    intro j t ht
    have hj := j.isLt
    have htn := t.isLt
    let q : Fin (n - (j.val + 1)) := ⟨t.val - (j.val + 1), by omega⟩
    have hq : ¬q.val < n - k := by dsimp [q]; omega
    have hz := congrFun hf ⟨j, q⟩
    have htq : (⟨j.val + 1 + q.val, by have := q.isLt; omega⟩ : Fin n) = t := by
      apply Fin.ext
      dsimp [q]
      omega
    simpa [G, hq, htq] using hz
  refine ⟨⟨f, hmem⟩, ?_⟩
  rw [← hgF ⟨f, hmem⟩]
  funext p
  have hj := p.1.isLt
  let q : Fin (n - (p.1.val + 1)) := ⟨p.2.val, by have := p.2.isLt; omega⟩
  have hq : q.val < n - k := p.2.isLt
  have hz := congrFun hf ⟨p.1, q⟩
  simpa [G, q, hq] using hz

end StiefelBU
