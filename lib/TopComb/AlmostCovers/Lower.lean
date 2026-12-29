module

public import TopComb.AlmostCovers.Products

@[expose] public section

/-!
# Lower bounds for integral almost covers

Two or three coordinates carry Taylor coefficients. The other coordinates
supply one finite difference each.
-/

noncomputable section

namespace TopComb.AlmostCovers

open Finset

variable {α : Type*} [DecidableEq α]

/-- Adjoin the coordinate if the bit is nonzero. -/
def bitInsert (x : α) (i : ℕ) (S : Finset α) := if i = 0 then S else insert x S

lemma bit_sum (x : α) (i : ℕ) (S : Finset α) (a : α → ℝ)
    (hi : i ≤ 1) (hne : i ≠ 0 → x ∉ S) :
    ∑ j ∈ bitInsert x i S, a j = (∑ j ∈ S, a j) + a x * i := by
  rcases Nat.eq_zero_or_pos i with e | h
  · simp [e, bitInsert]
  · have nx := hne h.ne'
    rw [show i = 1 by omega]
    simp [bitInsert, nx, add_comm]

lemma realize {K t : ℕ} {p : Probe} (hp : usable K t p) (ht : t ≤ 1)
    {x y z : α} (hxy : x ≠ y) (hz : t ≠ 0 → z ≠ x ∧ z ≠ y)
    {S : Finset α} (nx : x ∉ S) (ny : y ∉ S) (nz : z ∉ S) :
    ∃ U : Finset α, U.Nonempty ∧ ∀ a : α → ℝ, value x y z S p a = ∑ i ∈ U, a i := by
  obtain ⟨hx, hy, hzt, pos, _⟩ := hp
  let T := bitInsert x p.x S
  let V := bitInsert y p.y T
  have hT : y ∉ T := by unfold T bitInsert; split <;> simp [ny, hxy.symm]
  have hV (ne : p.z ≠ 0) : z ∉ V := by
    obtain ⟨zx, zy⟩ := hz (by omega)
    unfold V T bitInsert
    split_ifs <;> simp [nz, zx, zy]
  refine ⟨bitInsert z p.z V, ?_, fun a => ?_⟩
  · unfold V T bitInsert
    split_ifs <;> first | exact insert_nonempty _ _ | omega
  · rw [bit_sum _ _ _ _ (hzt.trans ht) hV, bit_sum _ _ _ _ hy (fun _ => hT),
      bit_sum _ _ _ _ hx (fun _ => nx)]
    rfl

lemma Cover.residual [Fintype α] {K D t : ℕ} (C : Formula K D t) (hk : 0 < K)
    (ht : t ≤ 1) {L : List (α → ℝ)} (h : Cover K L) {x y z : α}
    (hxy : x ≠ y) (hz : t ≠ 0 → z ≠ x ∧ z ≠ y)
    (R : Finset α) (nx : x ∉ R) (ny : y ∉ R) (nz : z ∉ R) :
    R.card + D < L.length := by
  apply isolated_degree C x y z R
  · intro S hs p hp
    obtain ⟨U, hU, e⟩ := realize (C.valid p hp) ht hxy hz
      (mt (@hs x) nx) (mt (@hs y) ny) (mt (@hs z) nz)
    apply expansion_zero
    simp_rw [e]
    exact (C.valid p hp).2.2.2.2.trans_le (h.many U hU)
  · intro S _ hs
    apply expansion_zero
    simpa [value, origin, hits] using hk.trans_le (h.many S hs)

variable {n : ℕ} {L : List (Fin n → ℝ)}

lemma lower_three (hn : 2 ≤ n) (h : Cover 3 L) : n + 3 ≤ L.length := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have ne : x ≠ y := by simp [x, y]
  have hh := h.residual formula3 (by decide) (by decide) ne
    (z := x) (by simp) (univ \ {x, y}) (by simp) (by simp) (by simp)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair ne] at hh
  omega

lemma lower_four (hn : 3 ≤ n) (h : Cover 4 L) : n + 5 ≤ L.length := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  let z : Fin n := ⟨2, by omega⟩
  have xy : x ≠ y := by simp [x, y]
  have zx : z ≠ x := by simp [z, x]
  have zy : z ≠ y := by simp [z, y]
  have hh := h.residual formula4 (by decide) (by decide) xy
    (fun _ => ⟨zx, zy⟩) (univ \ {z, x, y}) (by simp) (by simp) (by simp)
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_insert_of_notMem (by simp [zx, zy]), card_pair xy] at hh
  omega

lemma lower_general (hn : 3 ≤ n) {k : ℕ} (hk : 4 ≤ k) (h : Cover k L) :
    n + k + 1 ≤ L.length := by
  induction k, hk using Nat.le_induction generalizing L with
  | base => exact lower_four hn h
  | succ k _ ih =>
    cases L with
    | nil =>
      have := h.many {⟨0, by omega⟩} (singleton_nonempty _)
      simp at this
    | cons a L =>
      have ht : Cover k L := by
        refine ⟨fun b hb => h.valid b (List.mem_cons_of_mem _ hb), fun S hs => ?_⟩
        have m := h.many S hs
        rw [List.countP_cons] at m
        split at m <;> omega
      have := ih ht
      simp only [List.length_cons]
      omega

end TopComb.AlmostCovers
