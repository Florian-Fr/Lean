module

public import TopComb.ColoredTverberg.Sign
public import TopComb.ColoredTverberg.ColorRows

@[expose] public section

/-! # Cancellation of the two ordinary-color cofaces

The two rows available for an absent ordinary-color vertex are interchanged by a transposition.
The color sign therefore changes sign, while the product-orientation incidence is unchanged.
-/

noncomputable section

open Finset
open scoped Classical

namespace TopComb

variable {r d : ℕ}

/-- Inserting into either of two rows missing a color reverses that color's sign. -/
theorem bmzColorSign_insert_pair
    (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
    (u : Fin ((r - 1) * (d + 1) + 1)) (c : Fin (d + 1))
    {a b : Fin r} (hab : a ≠ b)
    (ha : ∀ k, bmzVertex r d c k ∉ τ a)
    (hb : ∀ k, bmzVertex r d c k ∉ τ b) :
    bmzColorSign r d (insertAt τ a u) c = -bmzColorSign r d (insertAt τ b u) c := by
  have he : bmzColorSign r d (insertAt τ a u) c =
      bmzColorSign r d (tupAct (Equiv.swap a b) (insertAt τ b u)) c := by
    apply bmzColorSign_congr
    intro k i
    by_cases hi : i = a
    · subst i
      simp [insertAt, tupAct_apply, ha, hb]
    by_cases hi' : i = b
    · subst i
      simp [insertAt, tupAct_apply, hab, hab.symm, ha, hb]
    · simp [insertAt, tupAct_apply, hi, hi', Equiv.swap_apply_of_ne_of_ne hi hi']
  rw [he, bmzColorSign_tupAct]
  simp [Equiv.Perm.sign_swap hab]

/-- Other colors are unchanged, so the complete chessboard sign reverses. -/
theorem chessSign_insert_pair
    (τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)))
    (u : Fin ((r - 1) * (d + 1) + 1)) (c : Fin (d + 1))
    (hc : bmzCol r d u = c.castSucc) {a b : Fin r} (hab : a ≠ b)
    (ha : ∀ k, bmzVertex r d c k ∉ τ a)
    (hb : ∀ k, bmzVertex r d c k ∉ τ b) :
    chessSign r d (insertAt τ a u) = -chessSign r d (insertAt τ b u) := by
  have hother : ∀ e ∈ univ.erase c,
      bmzColorSign r d (insertAt τ a u) e = bmzColorSign r d (insertAt τ b u) e := by
    intro e he
    have hne : bmzCol r d u ≠ e.castSucc := by
      rw [hc]
      intro h
      have hce : c = e := Fin.ext (congrArg (fun i : Fin (d + 2) => i.val) h)
      exact (mem_erase.1 he).1 hce.symm
    rw [bmzColorSign_insert_other τ a u e hne, bmzColorSign_insert_other τ b u e hne]
  unfold chessSign
  rw [← prod_erase_mul _ _ (mem_univ c), ← prod_erase_mul _ _ (mem_univ c),
    prod_congr rfl hother, bmzColorSign_insert_pair τ u c hab ha hb]
  ring

/-- The two ordinary-color coface coefficients cancel (the termwise form of E2). -/
theorem bmzSign_insert_pair_cancel
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (hne : ∀ i, (τ i).Nonempty)
    (u : Fin ((r - 1) * (d + 1) + 1)) (hu : ∀ i, u ∉ τ i)
    (c : Fin (d + 1)) (hc : bmzCol r d u = c.castSucc) {a b : Fin r} (hab : a ≠ b)
    (ha : ∀ k, bmzVertex r d c k ∉ τ a)
    (hb : ∀ k, bmzVertex r d c k ∉ τ b) :
    bmzSign r d (insertAt τ a u) * incid (insertAt τ a u) a u +
      bmzSign r d (insertAt τ b u) * incid (insertAt τ b u) b u = 0 := by
  have hs := chessSign_insert_pair τ u c hc hab ha hb
  have hsign (j : Fin r) : bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u =
      (-1 : ℤ) ^ (invCount τ + wpos τ + ∑ i, ((τ i).filter (· < u)).card) *
        chessSign r d (insertAt τ j u) := by
    unfold bmzSign
    calc
      _ = (bmzOrientation (insertAt τ j u) * incid (insertAt τ j u) j u) *
        chessSign r d (insertAt τ j u) := by ring
      _ = _ := by rw [insertAt, BMZOrientation.insertion_mul_incid hne j u hu]
  rw [hsign a, hsign b, hs]
  ring

/-- The sum over all permissible ordinary-color cofaces vanishes (E2). -/
theorem sum_bmzSign_insert_ordinary (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) τ)
    {u : Fin ((r - 1) * (d + 1) + 1)} (hu : cellVerts τ = univ.erase u)
    (c : Fin (d + 1)) (hc : bmzCol r d u = c.castSucc) :
    (∑ j : Fin r, if insert u (τ j) ∈ (bmzCx r d).faces then
      bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u else 0) = 0 := by
  classical
  obtain ⟨a, b, hab, hrows, ha, hb⟩ := exists_two_bmz_cofaces hr h hu c hc
  have hset : univ.filter (fun j => insert u (τ j) ∈ (bmzCx r d).faces) = {a, b} := by
    ext j
    simp [hrows]
  have hun : ∀ j, u ∉ τ j := by
    intro j hj
    have hv := mem_cellVerts.mpr ⟨j, hj⟩
    simp [hu] at hv
  rw [← sum_filter, hset, sum_pair hab]
  exact bmzSign_insert_pair_cancel h.nonempty u hun c hc hab ha hb

/-- Every row can receive the missing singleton-color vertex. -/
theorem bmz_insert_last_mem (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) τ)
    (hu : cellVerts τ = univ.erase (Fin.last ((r - 1) * (d + 1)))) (j : Fin r) :
    insert (Fin.last ((r - 1) * (d + 1))) (τ j) ∈ (bmzCx r d).faces := by
  have hun : Fin.last ((r - 1) * (d + 1)) ∉ τ j := by
    intro hj
    have hv := mem_cellVerts.mpr ⟨j, hj⟩
    simp [hu] at hv
  rw [Cx.rainbow_insert_iff (h.1 j) hun]
  intro v hv hc
  rw [bmzCol_last] at hc
  have he := (bmzCol_eq_last_iff hr).mp hc
  exact hun (he ▸ hv)

/-- The permissible-coface version of E3, in the same form as the E2 sum. -/
theorem sum_bmzSign_insert_last (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) τ)
    (hu : cellVerts τ = univ.erase (Fin.last ((r - 1) * (d + 1)))) :
    (∑ j : Fin r, if insert (Fin.last ((r - 1) * (d + 1))) (τ j) ∈ (bmzCx r d).faces then
      bmzSign r d (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) *
        incid (insertAt τ j (Fin.last ((r - 1) * (d + 1)))) j
          (Fin.last ((r - 1) * (d + 1))) else 0) = (r : ℤ) * bmzStarSign r d τ := by
  classical
  simp only [bmz_insert_last_mem hr h hu, ↓reduceIte]
  exact sum_bmzSign_insert_last_mul_incid h.nonempty h.2.1 hu

/-- The complete coefficient calculation for a codimension-one BMZ face. -/
theorem sum_bmzSign_insert (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) τ)
    {u : Fin ((r - 1) * (d + 1) + 1)} (hu : cellVerts τ = univ.erase u) :
    (∑ j : Fin r, if insert u (τ j) ∈ (bmzCx r d).faces then
      bmzSign r d (insertAt τ j u) * incid (insertAt τ j u) j u else 0) =
        if u = Fin.last ((r - 1) * (d + 1)) then (r : ℤ) * bmzStarSign r d τ else 0 := by
  classical
  by_cases hv : u = Fin.last ((r - 1) * (d + 1))
  · subst u
    simpa only [↓reduceIte] using sum_bmzSign_insert_last hr h hu
  · rw [ite_eq_right hv]
    have hcol : (bmzCol r d u).val < d + 1 := by
      have hn : bmzCol r d u ≠ Fin.last (d + 1) := by
        intro he
        exact hv ((bmzCol_eq_last_iff hr).mp he)
      have hv := (bmzCol r d u).isLt
      have he : (bmzCol r d u).val ≠ d + 1 := by
        intro he
        exact hn (Fin.ext he)
      omega
    let c : Fin (d + 1) := ⟨(bmzCol r d u).val, hcol⟩
    exact sum_bmzSign_insert_ordinary hr h hu c (Fin.ext rfl)

end TopComb
