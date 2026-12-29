module

public import TopComb.TopologicalPach.SignedMultipartiteCofilling
public import TopComb.TopologicalPach.CochainSharp
public import Mathlib.Order.Prod.Lex.Basic

/-! # The signed dense-coboundary criterion over finite fields -/

@[expose] public section

noncomputable section

open Finset TopComb.Expansion TopComb.SetChain Real

namespace TopComb.TopologicalPach

variable {d n : ℕ}

/-- Use the lexicographic vertex order, so every colorful face is oriented by color. -/
abbrev pachColorOrder (d n : ℕ) : LinearOrder (Vert d n) :=
  inferInstanceAs (LinearOrder (Fin (d+1) ×ₗ Fin n))

theorem pachColorOrder_respects (d n : ℕ) (x y : Vert d n) (h : x.1 < y.1) :
    @LT.lt _ (pachColorOrder d n).toLT x y :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

variable {R : Type} [Field R] [o : LinearOrder (Vert d n)]

/-- The rank of a vertex in a colorful transversal is its color. -/
theorem pos_transversal_color
    (hord : ∀ x y : Vert d n, x.1 < y.1 → @LT.lt _ o.toLT x y)
    (a : Fin (d+1) → Fin n) (i : Fin (d+1)) :
    SetChain.pos (transversal a) (i,a i) = i.val := by
  let _ : Preorder (Vert d n) := o.toPreorder
  let _ : LT (Vert d n) := o.toLT
  let _ : DecidableLT (Vert d n) := o.toDecidableLT
  have hlt (j : Fin (d+1)) : (j,a j) < (i,a i) ↔ j < i := by
    constructor
    · intro h
      by_contra! hj
      rcases lt_or_eq_of_le hj with hji | rfl
      · exact (@lt_asymm _ o.toPreorder _ _ (hord (i,a i) (j,a j) hji)) h
      · exact @lt_irrefl _ o.toPreorder (i,a i) h
    · exact hord (j,a j) (i,a i)
  have he : (transversal a).filter (· < (i,a i)) =
      ((univ : Finset (Fin (d+1))).filter (· < i)).image (fun j => (j,a j)) := by
    ext v
    simp only [mem_filter, transversal, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,hj⟩
      exact ⟨j,(hlt j).mp hj,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,rfl⟩,(hlt j).mpr hj⟩
  rw [SetChain.pos, he, card_image_of_injective _ (fun j k h => congrArg Prod.fst h)]
  simp only [Fin.lt_def]
  rw [Fin.card_filter_val_lt]
  omega

theorem signedFacetCoboundary_eq_signedCobd
    (hord : ∀ x y : Vert d n, x.1 < y.1 → @LT.lt _ o.toLT x y)
    (ψ : Finset (Vert d n) → R) (a : Fin (d+1) → Fin n) :
    signedFacetCoboundary (fun i b => ψ (transversalFacet i b)) a =
      signedCobd R ψ (transversal a) := by
  calc
    _ = ∑ i : Fin (d+1), SetChain.sgn R (transversal a) (i,a i) *
          ψ ((transversal a).erase (i,a i)) := by
      unfold signedFacetCoboundary
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-1 : R)^i.val * ψ (transversalFacet i (Fin.removeNth i a)) = _
      rw [transversalFacet_eq_erase, SetChain.sgn, pos_transversal_color hord a i]
    _ = _ := by
      rw [signedCobd_apply]
      conv_rhs => rw [show transversal a = univ.image (fun i => (i,a i)) from rfl,
        Finset.sum_image (fun i _ j _ h => congrArg Prod.fst h)]
      have hEq : (fun a b : Vert d n => LinearOrder.toDecidableEq a b) =
          (fun a b : Vert d n => instDecidableEqProd a b) := Subsingleton.elim _ _
      rw [hEq]
      rfl

omit o in
private theorem card_signed_top_faces [NeZero n] :
    #(facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1)) = n^(d+1) := by
  classical
  have he : facesFin (multipartite (Fin (d+1)) (Fin n)) (d+1) =
      (univ : Finset (Finset (Vert d n))).filter (fun s => s ∈ complex d n ∧ #s = d+1) := by
    ext s
    simp only [mem_facesFin, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨card_pos.mp (by omega), hs⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hs.2, hc⟩
  rw [he, card_facets]

/-- A dense signed top-dimensional coboundary yields a sharp Pach family, by the
finite-field facet-pattern argument applied to the actual signed primitive. -/
theorem sharp_Pach_of_dense_signed_coboundary [Fintype R] (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∀ [NeZero n], ∀ [o : LinearOrder (Vert d n)],
      ∀ (_hord : ∀ x y : Vert d n, x.1 < y.1 → @LT.lt _ o.toLT x y), ∀ {M : Type*}
      (f : (complex d n).Realization → M) (p : M) (z : Finset (Vert d n) → R),
      IsSignedCoboundary (multipartite (Fin (d+1)) (Fin n)) (d+1) z →
      δ ≤ signedNorm (normalizedNorm (multipartite (Fin (d+1)) (Fin n)))
        (multipartite (Fin (d+1)) (Fin n)) (d+1) z →
      (∀ a : Fin (d+1) → Fin n, z (transversal a) ≠ 0 → a ∈ hitIn f p) →
      ∃ s : ℕ, c * (log n) ^ ((d-1:ℕ):ℝ)⁻¹ ≤ s ∧
        ∃ P : Fin (d+1) → Finset (Fin n), (∀ i, #(P i) = s) ∧
          ∀ a : Fin (d+1) → Fin n, (∀ i, a i ∈ P i) →
            ∃ x, x.val.support ⊆ transversal a ∧ f x = p := by
  classical
  obtain ⟨c,hc,h⟩ := exists_sharp_box_of_facetCoboundary (F := R) hd hδ
  refine ⟨c,hc,?_⟩
  intro n _ _ hord M f p z hz hdense hhit
  obtain ⟨ψ,hψ⟩ := hz
  let β : Fin (d+1) → (Fin d → Fin n) → R := fun i b => ψ (transversalFacet i b)
  have he (a : Fin (d+1) → Fin n) : signedFacetCoboundary β a = z (transversal a) := by
    exact (signedFacetCoboundary_eq_signedCobd hord ψ a).trans
      ((hψ _ (transversal_mem a).2 (card_transversal a)).symm)
  have hcard := card_signed_top_faces (d := d) (n := n)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [signedNorm, normalizedNorm_norm, hcard, card_support_transversals, Nat.cast_pow,
    le_div_iff₀ (by positivity)] at hdense
  have hsupport : facetSupport β = univ.filter (fun a => signedSupportIndicator z (transversal a) ≠ 0) := by
    ext a
    simp [he, signedSupportIndicator_ne_zero]
  have hh : δ * (n:ℝ)^(d+1) ≤ #(facetSupport β) := by rwa [hsupport]
  obtain ⟨s,hs,hbox⟩ := h n β hh
  refine ⟨s,hs,exists_PachFamily_of_hasBox_hitIn (HasBox.mono ?_ hbox)⟩
  intro a ha
  apply hhit a
  rw [← he]
  exact (mem_facetSupport β a).mp ha

end TopComb.TopologicalPach
