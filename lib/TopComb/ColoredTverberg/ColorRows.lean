module

public import TopComb.ColoredTverberg.Owner
public import TopComb.ColoredTverberg.Facets

@[expose] public section

/-! # The two cofaces at a missing ordinary-color vertex -/

noncomputable section

open Finset

namespace TopComb

variable {r d N : ℕ}

theorem Cx.rainbow_insert_iff {ι : Type*} {col : Fin (N + 1) → ι}
    {σ : Finset (Fin (N + 1))} (hσ : σ ∈ (Cx.rainbow col).faces)
    {u : Fin (N + 1)} (hu : u ∉ σ) :
    insert u σ ∈ (Cx.rainbow col).faces ↔ ∀ v ∈ σ, col v ≠ col u := by
  constructor
  · intro h v hv he
    have hvu := h.2 (mem_insert_of_mem hv) (mem_insert_self u σ) he
    exact hu (hvu ▸ hv)
  · intro h
    refine ⟨insert_nonempty _ _, ?_⟩
    intro v hv w hw he
    rcases mem_insert.mp hv with hvu | hvs
    · subst v
      rcases mem_insert.mp hw with hwu | hws
      · exact hwu.symm
      · exact (h w hws he.symm).elim
    · rcases mem_insert.mp hw with hwu | hws
      · subst w
        exact (h v hvs he).elim
      · exact hσ.2 hvs hws he

theorem isBMZTop_insertAt_iff (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsBMZCodimOne r d τ) {u : Fin ((r - 1) * (d + 1) + 1)}
    (hu : cellVerts τ = univ.erase u) (j : Fin r) :
    IsBMZTop r d (insertAt τ j u) ↔ insert u (τ j) ∈ (bmzCx r d).faces := by
  constructor
  · intro ht
    simpa using ht.1.1 j
  · exact h.insertAt hr hu

/-- Exactly two rows can receive a missing ordinary-color vertex. -/
theorem exists_two_bmz_cofaces (hr : 2 ≤ r)
    {τ : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))}
    (h : IsPiCell (bmzCx r d) (fun _ => (r - 1) * (d + 1)) τ)
    {u : Fin ((r - 1) * (d + 1) + 1)} (hu : cellVerts τ = univ.erase u)
    (c : Fin (d + 1)) (hc : bmzCol r d u = c.castSucc) :
    ∃ a b : Fin r, a ≠ b ∧
      (∀ j, insert u (τ j) ∈ (bmzCx r d).faces ↔ j = a ∨ j = b) ∧
      (∀ k : Fin (r - 1), bmzVertex r d c k ∉ τ a) ∧
      (∀ k : Fin (r - 1), bmzVertex r d c k ∉ τ b) := by
  classical
  let : NeZero r := ⟨by omega⟩
  let s := (univ.filter (fun v => bmzCol r d v = c.castSucc)).erase u
  let o := s.image (bmzOwner τ)
  let A := univ.filter (fun j : Fin r => ∀ v ∈ τ j, bmzCol r d v ≠ c.castSucc)
  have hun : ∀ j, u ∉ τ j := by
    intro j hj
    have hv := mem_cellVerts.mpr ⟨j, hj⟩
    simp [hu] at hv
  have hscover : ∀ v ∈ s, v ∈ cellVerts τ := by
    intro v hv
    rw [hu]
    exact mem_erase.mpr ⟨(mem_erase.mp hv).1, mem_univ _⟩
  have hsinj : Set.InjOn (bmzOwner τ) (s : Set _) := by
    intro v hv w hw he
    have hv' := bmzOwner_mem (hscover v hv)
    have hw' : w ∈ τ (bmzOwner τ v) := by
      rw [he]
      exact bmzOwner_mem (hscover w hw)
    apply (h.1 (bmzOwner τ v)).2 hv' hw'
    exact (mem_filter.mp (mem_erase.mp hv).2).2.trans
      (mem_filter.mp (mem_erase.mp hw).2).2.symm
  have hA : A = univ \ o := by
    ext j
    simp only [A, mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · intro hj hjo
      obtain ⟨v, hv, hvj⟩ := mem_image.mp hjo
      have hv' : v ∈ τ j := hvj ▸ bmzOwner_mem (hscover v hv)
      exact hj v hv' (mem_filter.mp (mem_erase.mp hv).2).2
    · intro hj v hv hvc
      apply hj
      exact mem_image.mpr ⟨v, mem_erase.mpr ⟨fun he => hun j (he ▸ hv),
        mem_filter.mpr ⟨mem_univ _, hvc⟩⟩, bmzOwner_eq h.2.1 hv⟩
  have hscard : s.card = r - 2 := by
    dsimp only [s]
    have humem : u ∈ univ.filter (fun v => bmzCol r d v = c.castSucc) := by simp [hc]
    rw [card_erase_of_mem humem, card_bmzCol_fiber hr c]
    omega
  have hAcard : A.card = 2 := by
    rw [hA, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      show o.card = s.card from card_image_of_injOn hsinj, hscard]
    omega
  obtain ⟨a, b, hab, habset⟩ := card_eq_two.mp hAcard
  have ha : ∀ v ∈ τ a, bmzCol r d v ≠ c.castSucc := by
    have : a ∈ A := by rw [habset]; simp
    exact (mem_filter.mp this).2
  have hb : ∀ v ∈ τ b, bmzCol r d v ≠ c.castSucc := by
    have : b ∈ A := by rw [habset]; simp
    exact (mem_filter.mp this).2
  refine ⟨a, b, hab, ?_, ?_, ?_⟩
  · intro j
    rw [Cx.rainbow_insert_iff (h.1 j) (hun j), hc]
    calc
      (∀ v ∈ τ j, bmzCol r d v ≠ c.castSucc) ↔ j ∈ A := by simp [A]
      _ ↔ j = a ∨ j = b := by rw [habset]; simp
  · intro k hk
    exact ha _ hk (bmzCol_bmzVertex r d c k)
  · intro k hk
    exact hb _ hk (bmzCol_bmzVertex r d c k)

end TopComb
