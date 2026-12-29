module

public import TopComb.TolerantTverberg.Dimension.DisjunctionLast
public import TopComb.TolerantTverberg.Dimension.Interfaces

@[expose] public section

/-!
# Disjunction in a convex open set

`disjunctionInStmt`: the statement `DisjunctionInStmt` of
`TopComb.TolerantTverberg.Dimension.Interfaces`, the global disjunction theorem for balanced tuples
of the `s`-skeleton with supports in the cores of the faces and images in an open convex set. It is
`Region.exists_disjunction`, where `Oⱼ` is the set of all `p` with `κ < p_v` for all `v ∈ Aⱼ`.
-/

noncomputable section

open Finset TopComb

namespace TopComb.TolerantTverberg.Dimension

variable {r s d : ℕ}

/-- `DisjunctionInStmt` for the dimensions that are needed: `r ≥ 2`, `s ≥ 3`, `s + 2 ≤ d` and
`r s = (r - 1) d`. -/
theorem disjunctionInStmt_of_le (hr : 2 ≤ r) (hs : 3 ≤ s) (hsd : s + 2 ≤ d)
    (hrs : r * s = (r - 1) * d) : DisjunctionInStmt r s d := by
  intro N f hgp hsgp A hA x hx y hy hxs hys κ hκ hxκ hyκ W hW hWc hfW
  have hAK : ∀ i, A i ∈ (skelCard N (s + 1)).faces := fun i =>
    ⟨card_pos.1 (by rw [hA.1 i]; omega), (hA.1 i).le⟩
  have hsum : ∑ _i : Fin r, s = (r - 1) * d := by simpa using hrs
  have hexact : ∀ {B : Fin r → Finset (Fin (N + 1))}, IsTuple (s + 1) B →
      IsExactCell (skelCard N (s + 1)) (fun _ : Fin r => s) B := fun {B} hB =>
    ⟨fun i => ⟨card_pos.1 (by rw [hB.1 i]; omega), (hB.1 i).le⟩, fun _ _ h => hB.2 h, hB.1⟩
  let D : DisjData r d :=
    { dd := fun _ => s, two_le := hr, five_le := by omega, mono := monotone_const,
      le_sub_two := fun _ => hsd, three_le := ⟨⟨0, by omega⟩, hs⟩, sum_eq := hsum, N := N,
      K := skelCard N (s + 1), faces_le := fun ρ hρ => ⟨⟨0, by omega⟩, hρ.2⟩, f := f, gp := hgp,
      sgp := hsgp, σ := A, exact := hexact hA, x := x, y := y, hx := hx, hy := hy,
      sign_x := hxs, sign_y := hys }
  have hcore : ∀ j, core κ (A j) = openFace (A j) ∩ {p | ∀ v ∈ A j, κ < p v} := fun _ => rfl
  let R : Region D :=
    { O := fun j => {p | ∀ v ∈ A j, κ < p v}
      W := W
      isOpen_O := fun j => by
        simp only [Set.ofPred_forall]
        exact isOpen_biInter_finset fun v _ =>
          isOpen_lt continuous_const (continuous_apply v)
      convex_O := fun j => by
        intro p hp q hq a b ha hb hab v hv
        exact convex_Ioi κ (hp v hv) (hq v hv) ha hb hab
      x_mem := fun j => (hxκ j).2
      y_mem := fun j => (hyκ j).2
      isOpen_W := hW
      convex_W := hWc
      maps := fun j p hp => hfW j ⟨p, hp, rfl⟩
      maximal := fun j p hp hpc =>
        ⟨hpc.1, (eq_of_subset_of_card_le hpc.2 (by rw [hA.1 j]; exact hp.2.2.2)).symm⟩ }
  obtain ⟨f', ⟨hgp', hsgp', -, hoff, hA', hsign, -⟩, heq, hmaps⟩ := R.exists_disjunction
  refine ⟨f', hgp', hsgp', heq, fun i => ?_, hA', hsign, fun B hB hπ => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hmaps i hp
  · exact hoff B ((hexact hB).isCell hsum) hπ

/-- `DisjunctionInStmt` for `d = r k`, `s = (r - 1) k` with `r ≥ 2` and `k ≥ 3`. -/
theorem disjunctionInStmt {k e : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) (he : r * k = e + 1) :
    DisjunctionInStmt r ((r - 1) * k) (e + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  simp only [Nat.add_sub_cancel]
  have h1 : (q + 1) * k = q * k + k := by ring
  refine disjunctionInStmt_of_le hr (by nlinarith) (by omega) ?_
  rw [Nat.add_sub_cancel, ← he]
  ring

end TopComb.TolerantTverberg.Dimension
