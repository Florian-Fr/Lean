module

public import TopComb.Connectivity.GlueCover
public import TopComb.Spaces.Chessboard
public import TopComb.Index.Conn

/-!
# Connectivity of chessboard complexes

The chessboard complex `Δ_{m,n}` has as faces the nonempty sets of squares of an `m × n` board
with at most one square in each row and in each column (non-attacking rook placements). It is
`(ν - 1)`-connected for `ν = min {m, n, ⌊(m + n + 1)/3⌋} - 1`, that is,
`conn Δ_{m,n} ≥ min {m, n, ⌊(m + n + 1)/3⌋} - 2`: Theorem 1.1 of J. Shareshian, M. L. Wachs,
*Torsion in the matching complex and chessboard complex*, arXiv:math/0409054, which quotes it from
A. Björner, L. Lovász, S. T. Vrećica, R. T. Živaljević, *Chessboard complexes and matching
complexes*, J. London Math. Soc. (2) 49 (1994). The bound is sharp (Shareshian–Wachs); the
sharpness is not formalized here.

The proof is the standard induction. Let `m ≤ n` and fix a row `a`. The closed stars of the `n`
squares of row `a` cover `Δ_{m,n}`: a placement without a rook in row `a` uses at most `m - 1 < n`
columns, so a rook can be added in row `a`. Each star is a cone, and the intersection of the stars
of `t ≥ 2` squares of row `a` consists of the placements that avoid row `a` and the `t` columns,
the chessboard complex `Δ_{m-1,n-t}`. The gluing lemma for finite covers
(`TopComb.isConnBelow_poly_biSup`, A. Björner, *Topological methods*, Theorem 10.6 (ii)) and the
arithmetic `μ(m - 1, n - t) ≥ μ(m, n) - t + 1` for `μ(m, n) = min {m, n, ⌊(m + n + 1)/3⌋}` and
`2 ≤ t ≤ μ(m, n)` close the induction; for `m > n` the roles of rows and columns are exchanged.

The complexes are precomplexes `TopComb.Chessboard.rookPre e R C` on a vertex type `ι` with an
identification `e : ι ≃ α × β` of the squares with pairs (row, column): the placements in the
rows `R` and columns `C`. Their polyhedra are taken in any complex `K` that contains them.

* `TopComb.Chessboard.rookPre`, `TopComb.Chessboard.rookStar`: placements and closed stars;
* `TopComb.Chessboard.isConnBelow_poly_rookPre`: the connectivity bound for the polyhedron of
  `rookPre e R C`;
* `TopComb.connGE_sigmaCx_zero`: the bound for the chessboard complex `sigmaCx r N 0` with `N + 1`
  rows and `r` columns, `ConnGE |Δ_{N+1,r}| (min {N + 1, r, ⌊(N + r + 2)/3⌋} - 2)`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace Finset

namespace TopComb

namespace Chessboard

/-- The bound `μ(m, n) = min {m, n, ⌊(m + n + 1)/3⌋}`: the chessboard complex `Δ_{m,n}` is
`(μ(m, n) - 2)`-connected. -/
def connBound (m n : ℕ) : ℕ := min m (min n ((m + n + 1) / 3))

theorem connBound_comm (m n : ℕ) : connBound m n = connBound n m := by
  unfold connBound
  rw [show n + m + 1 = m + n + 1 by omega]
  omega

/-- The arithmetic step of the induction: removing a row and `t` columns, `2 ≤ t ≤ μ(m, n)`,
lowers the bound by at most `t - 1`. -/
theorem connBound_step {m n t : ℕ} (hmn : m ≤ n) (ht : 2 ≤ t) (htn : t ≤ n)
    (htμ : t ≤ connBound m n) : connBound m n + 1 ≤ connBound (m - 1) (n - t) + t := by
  unfold connBound at *
  omega

variable {ι α β : Type} (e : ι ≃ α × β)

/-- The rook placements on the rows `R` and the columns `C`: nonempty sets of squares in `R × C`
with at most one square in each row and in each column. -/
def rookPre (R : Finset α) (C : Finset β) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ (∀ v ∈ σ, (e v).1 ∈ R ∧ (e v).2 ∈ C) ∧
    Set.InjOn (fun v => (e v).1) σ ∧ Set.InjOn (fun v => (e v).2) σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hRC, h1, h2⟩
    refine ⟨hne, fun τ hτσ hτne => ⟨hτne, fun v hv => hRC v (hτσ hv), ?_, ?_⟩⟩
    · exact h1.mono (coe_subset.2 hτσ)
    · exact h2.mono (coe_subset.2 hτσ)

variable {e}

theorem mem_rookPre {R : Finset α} {C : Finset β} {σ : Finset ι} :
    σ ∈ rookPre e R C ↔ σ.Nonempty ∧ (∀ v ∈ σ, (e v).1 ∈ R ∧ (e v).2 ∈ C) ∧
      Set.InjOn (fun v => (e v).1) σ ∧ Set.InjOn (fun v => (e v).2) σ :=
  Iff.rfl

theorem rookPre_mono {R R' : Finset α} {C C' : Finset β} (hR : R' ⊆ R) (hC : C' ⊆ C) :
    rookPre e R' C ≤ rookPre e R C ∧ rookPre e R C' ≤ rookPre e R C := by
  refine ⟨fun σ ⟨hne, hRC, h1, h2⟩ => ⟨hne, fun v hv => ⟨hR (hRC v hv).1, (hRC v hv).2⟩, h1, h2⟩,
    fun σ ⟨hne, hRC, h1, h2⟩ => ⟨hne, fun v hv => ⟨(hRC v hv).1, hC (hRC v hv).2⟩, h1, h2⟩⟩

theorem rookPre_le {R R' : Finset α} {C C' : Finset β} (hR : R' ⊆ R) (hC : C' ⊆ C) :
    rookPre e R' C' ≤ rookPre e R C :=
  (rookPre_mono (R := R') subset_rfl hC).2.trans (rookPre_mono (C := C) hR subset_rfl).1

/-- Exchanging rows and columns. -/
theorem rookPre_prodComm (R : Finset α) (C : Finset β) :
    rookPre (e.trans (Equiv.prodComm α β)) C R = rookPre e R C := by
  refine SetLike.ext fun σ => ?_
  simp only [mem_rookPre, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, fun v hv => (h1 v hv).symm, h3, h2⟩,
    fun ⟨h0, h1, h2, h3⟩ => ⟨h0, fun v hv => (h1 v hv).symm, h3, h2⟩⟩

variable [DecidableEq ι]

variable (e) in
/-- The closed star of the square `(a, b)` in `rookPre e R C`: the placements to which a rook on
`(a, b)` can be added. -/
def rookStar (R : Finset α) (C : Finset β) (a : α) (b : β) : PreAbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ insert (e.symm (a, b)) σ ∈ rookPre e R C}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    refine ⟨hne, fun τ hτσ hτne => ⟨hτne, ?_⟩⟩
    exact ((rookPre e R C).isRelLowerSet_faces hσ).2 (insert_subset_insert _ hτσ)
      (insert_nonempty _ _)

theorem rookStar_le (R : Finset α) (C : Finset β) (a : α) (b : β) :
    rookStar e R C a b ≤ rookPre e R C := fun σ ⟨hne, hσ⟩ =>
  ((rookPre e R C).isRelLowerSet_faces hσ).2 (subset_insert _ σ) hne

/-- The closed star of a square of the board is a cone with apex that square. -/
theorem isCone_rookStar {R : Finset α} {C : Finset β} {a : α} {b : β} (ha : a ∈ R) (hb : b ∈ C) :
    (rookStar e R C a b).IsCone (e.symm (a, b)) := by
  refine ⟨⟨singleton_nonempty _, ?_⟩, fun σ ⟨_, hσ⟩ => ⟨insert_nonempty _ _, ?_⟩⟩
  · rw [insert_eq_of_mem (mem_singleton_self _)]
    refine ⟨singleton_nonempty _, fun v hv => ?_, by simp, by simp⟩
    rw [mem_singleton.1 hv, Equiv.apply_symm_apply]
    exact ⟨ha, hb⟩
  · rwa [insert_eq_of_mem (mem_insert_self _ _)]

/-- Adding a rook on `(a, b)` to a placement that avoids row `a` and column `b`. -/
theorem insert_mem_rookPre {R : Finset α} {C : Finset β} {a : α} {b : β} (ha : a ∈ R)
    (hb : b ∈ C) {σ : Finset ι} (hσ : σ ∈ rookPre e R C) (har : ∀ v ∈ σ, (e v).1 ≠ a)
    (hbc : ∀ v ∈ σ, (e v).2 ≠ b) : insert (e.symm (a, b)) σ ∈ rookPre e R C := by
  obtain ⟨_, hRC, h1, h2⟩ := hσ
  have hw : e.symm (a, b) ∉ σ := fun hw => har _ hw (by simp)
  refine ⟨insert_nonempty _ _, fun v hv => ?_, ?_, ?_⟩
  · rcases mem_insert.1 hv with rfl | hv
    · simpa using ⟨ha, hb⟩
    · exact hRC v hv
  · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hw)]
    refine ⟨h1, ?_⟩
    rintro ⟨v, hv, hva⟩
    exact har v hv (by simpa using hva)
  · rw [coe_insert, Set.injOn_insert (by exact_mod_cast hw)]
    refine ⟨h2, ?_⟩
    rintro ⟨v, hv, hvb⟩
    exact hbc v hv (by simpa using hvb)

/-- **The stars of a row cover the board** when there are at most as many rows as columns. -/
theorem rookPre_eq_biSup_rookStar [DecidableEq α] [DecidableEq β] {R : Finset α} {C : Finset β}
    {a : α} (ha : a ∈ R)
    (hRC : #R ≤ #C) : rookPre e R C = ⨆ b ∈ C, rookStar e R C a b := by
  refine SetLike.ext fun σ => ?_
  rw [mem_biSup_iff]
  constructor
  · intro hσ
    obtain ⟨hne, hmem, h1, h2⟩ := hσ
    by_cases hrow : ∃ v ∈ σ, (e v).1 = a
    · obtain ⟨v, hv, hva⟩ := hrow
      refine ⟨(e v).2, (hmem v hv).2, hne, ?_⟩
      have : e.symm (a, (e v).2) = v := by
        rw [Equiv.symm_apply_eq, ← hva]
      rw [this, insert_eq_of_mem hv]
      exact ⟨hne, hmem, h1, h2⟩
    · simp only [not_exists, not_and] at hrow
      -- the placement uses at most `#R - 1 < #C` columns
      have hcard : #σ ≤ #(R.erase a) :=
        card_le_card_of_injOn (fun v => (e v).1)
          (fun v hv => mem_erase.2 ⟨hrow v hv, (hmem v hv).1⟩) h1
      have hcol : #(σ.image fun v => (e v).2) < #C := by
        rw [card_image_of_injOn h2]
        have := card_erase_of_mem ha
        have := hne.card_pos
        omega
      obtain ⟨b, hbC, hb⟩ := exists_mem_notMem_of_card_lt_card hcol
      refine ⟨b, hbC, hne, insert_mem_rookPre ha hbC ⟨hne, hmem, h1, h2⟩ hrow fun v hv h => ?_⟩
      exact hb (mem_image.2 ⟨v, hv, h⟩)
  · rintro ⟨b, -, hσ⟩
    exact rookStar_le R C a b hσ

/-- **Intersections of stars.** The stars of `t ≥ 2` squares of row `a` meet in the placements
that avoid row `a` and the `t` columns. -/
theorem biInf_rookStar [DecidableEq α] [DecidableEq β] {R : Finset α} {C : Finset β} {a : α}
    (ha : a ∈ R) {T : Finset β}
    (hTC : T ⊆ C) (hT : 2 ≤ #T) :
    (⨅ b ∈ T, rookStar e R C a b) = rookPre e (R.erase a) (C \ T) := by
  have hTne : T.Nonempty := card_pos.1 (by omega)
  refine SetLike.ext fun σ => ?_
  rw [mem_biInf_iff _ hTne]
  constructor
  · intro h
    obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := one_lt_card.1 (show 1 < #T by omega)
    obtain ⟨hne, hσ₁⟩ := h b₁ hb₁
    have hσ : σ ∈ rookPre e R C :=
      ((rookPre e R C).isRelLowerSet_faces hσ₁).2 (subset_insert _ σ) hne
    obtain ⟨-, hmem, h1, h2⟩ := hσ
    -- a rook of `σ` in row `a` would be the added rook of every star
    have hrow : ∀ v ∈ σ, (e v).1 ≠ a := by
      intro v hv hva
      have hv₁ : v = e.symm (a, b₁) := (h b₁ hb₁).2.2.2.1 (mem_insert_of_mem hv)
        (mem_insert_self _ _) (by simpa using hva)
      have hv₂ : v = e.symm (a, b₂) := (h b₂ hb₂).2.2.2.1 (mem_insert_of_mem hv)
        (mem_insert_self _ _) (by simpa using hva)
      have := congrArg (fun w => (e w).2) (hv₁.symm.trans hv₂)
      exact hb (by simpa using this)
    refine ⟨hne, fun v hv => ⟨mem_erase.2 ⟨hrow v hv, (hmem v hv).1⟩,
      mem_sdiff.2 ⟨(hmem v hv).2, fun hvT => ?_⟩⟩, h1, h2⟩
    have hvw : v = e.symm (a, (e v).2) := (h _ hvT).2.2.2.2 (mem_insert_of_mem hv)
      (mem_insert_self _ _) (by simp)
    exact hrow v hv (by rw [hvw]; simp)
  · rintro ⟨hne, hmem, h1, h2⟩ b hb
    refine ⟨hne, insert_mem_rookPre ha (hTC hb) ⟨hne, fun v hv => ?_, h1, h2⟩ ?_ ?_⟩
    · exact ⟨mem_of_mem_erase (hmem v hv).1, (mem_sdiff.1 (hmem v hv).2).1⟩
    · exact fun v hv => ne_of_mem_erase (hmem v hv).1
    · exact fun v hv hvb => (mem_sdiff.1 (hmem v hv).2).2 (hvb ▸ hb)

/-- The induction step with the stars of a row, for at most as many rows as columns. -/
theorem isConnBelow_poly_rookPre_of_le [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex ι) {R : Finset α}
    {C : Finset β} (hRC : #R ≤ #C) (hK : rookPre e R C ≤ K.toPreAbstractSimplicialComplex)
    (hμ : 1 ≤ connBound #R #C)
    (ih : ∀ (R' : Finset α) (C' : Finset β), R' ⊆ R → C' ⊆ C → #R' + #C' < #R + #C →
      1 ≤ connBound #R' #C' → IsConnBelow (connBound #R' #C' - 1) (poly K (rookPre e R' C'))) :
    IsConnBelow (connBound #R #C - 1) (poly K (rookPre e R C)) := by
  have hR : R.Nonempty := card_pos.1 (by unfold connBound at hμ; omega)
  have hC : C.Nonempty := card_pos.1 (by unfold connBound at hμ; omega)
  obtain ⟨a, ha⟩ := hR
  rw [rookPre_eq_biSup_rookStar ha hRC]
  refine isConnBelow_poly_biSup K hC fun T hTC hTne hTc => ?_
  rcases Nat.lt_or_ge #T 2 with ht | ht
  · -- one star: a cone
    obtain ⟨b, rfl⟩ := card_eq_one.1 (show #T = 1 by have := hTne.card_pos; omega)
    have hb : b ∈ C := hTC (mem_singleton_self b)
    have : (⨅ i ∈ ({b} : Finset β), rookStar e R C a i) = rookStar e R C a b := by
      refine SetLike.ext fun σ => ?_
      rw [mem_biInf_iff _ (singleton_nonempty b)]
      simp
    rw [this]
    exact isConnBelow_poly_of_isCone K ((rookStar_le R C a b).trans hK) (isCone_rookStar ha hb) _
  · -- `t ≥ 2` stars meet in a smaller chessboard complex
    rw [biInf_rookStar ha hTC ht]
    have hTn : #T ≤ #C := card_le_card hTC
    have hcR : #(R.erase a) = #R - 1 := card_erase_of_mem ha
    have hcC : #(C \ T) = #C - #T := card_sdiff_of_subset hTC
    have hstep := connBound_step hRC ht hTn (by omega)
    rw [← hcR, ← hcC] at hstep
    refine (ih _ _ (erase_subset a R) sdiff_subset (by omega) (by omega)).mono (by omega)

/-- **Connectivity of chessboard complexes** (Björner–Lovász–Vrećica–Živaljević): the polyhedron
of the rook placements on the rows `R` and the columns `C` is `(μ - 2)`-connected for
`μ = min {#R, #C, ⌊(#R + #C + 1)/3⌋} ≥ 1`. Theorem 1.1 of arXiv:math/0409054. -/
theorem isConnBelow_poly_rookPre [DecidableEq α] [DecidableEq β]
    (K : AbstractSimplicialComplex ι) (R : Finset α) (C : Finset β)
    (hK : rookPre e R C ≤ K.toPreAbstractSimplicialComplex) (hμ : 1 ≤ connBound #R #C) :
    IsConnBelow (connBound #R #C - 1) (poly K (rookPre e R C)) := by
  suffices h : ∀ (k : ℕ) {α β : Type} [DecidableEq α] [DecidableEq β] (e : ι ≃ α × β)
      (R : Finset α) (C : Finset β), #R + #C ≤ k →
      rookPre e R C ≤ K.toPreAbstractSimplicialComplex →
      1 ≤ connBound #R #C → IsConnBelow (connBound #R #C - 1) (poly K (rookPre e R C)) from
    h _ e R C le_rfl hK hμ
  intro k
  induction k with
  | zero =>
    intro α β _ _ e R C hk _ hμ
    unfold connBound at hμ
    omega
  | succ k ih =>
    intro α β _ _ e R C hk hK hμ
    rcases le_total #R #C with hRC | hCR
    · refine isConnBelow_poly_rookPre_of_le K hRC hK hμ fun R' C' hR' hC' hlt hμ' => ?_
      exact ih e R' C' (by omega) ((rookPre_le hR' hC').trans hK) hμ'
    · -- exchange rows and columns
      rw [← rookPre_prodComm R C, connBound_comm] at *
      refine isConnBelow_poly_rookPre_of_le K hCR hK hμ fun C' R' hC' hR' hlt hμ' => ?_
      exact ih _ C' R' (by omega) ((rookPre_le hC' hR').trans hK) hμ'

end Chessboard

open Chessboard

/-- The chessboard complex `sigmaCx r N 0` (`N + 1` rows, `r` columns) is the complex of rook
placements on the whole board. -/
theorem sigmaCx_zero_eq_rookPre (r N : ℕ) :
    (sigmaCx r N fun _ => 0).toPreAbstractSimplicialComplex =
      rookPre (Equiv.sigmaEquivProd (Fin (N + 1)) (Fin r)) univ univ := by
  refine SetLike.ext fun σ => ?_
  change σ ∈ sigmaCx r N (fun _ => 0) ↔ _
  rw [mem_sigmaCx, TauCeti.mem_indexedJoin_iff, mem_rookPre]
  simp only [Equiv.sigmaEquivProd_apply, mem_univ, and_self, implies_true, true_and]
  have hfits : Fits (colCount σ) (fun _ => 0) ↔
      Set.InjOn (fun v : (Σ _ : Fin (N + 1), Fin r) => v.2) (σ : Set _) := by
    constructor
    · rintro ⟨π, hπ⟩ v hv w hw hvw
      have hle : colCount σ v.2 ≤ 1 := by simpa using hπ v.2
      have hv' : v ∈ σ.filter fun u => u.2 = v.2 := mem_filter.2 ⟨hv, rfl⟩
      have hw' : w ∈ σ.filter fun u => u.2 = v.2 := mem_filter.2 ⟨hw, hvw.symm⟩
      exact card_le_one.1 hle v hv' w hw'
    · intro h
      refine ⟨1, fun i => ?_⟩
      simp only [zero_add]
      refine card_le_one.2 fun v hv w hw => ?_
      rw [mem_filter] at hv hw
      exact h hv.1 hw.1 (hv.2.trans hw.2.symm)
  rw [hfits]
  constructor
  · rintro ⟨⟨hne, h1⟩, h2⟩
    exact ⟨hne, h1, h2⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨⟨hne, h1⟩, h2⟩

/-- **Connectivity of chessboard complexes** (Björner–Lovász–Vrećica–Živaljević): the chessboard
complex `Δ_{N+1,r}` (`sigmaCx r N 0`, `N + 1` rows and `r` columns) is
`(μ - 2)`-connected for `μ = min {N + 1, r, ⌊(N + 1 + r + 1)/3⌋}`. Theorem 1.1 of
J. Shareshian, M. L. Wachs, arXiv:math/0409054, after A. Björner, L. Lovász, S. T. Vrećica,
R. T. Živaljević, J. London Math. Soc. (2) 49 (1994). -/
theorem connGE_sigmaCx_zero (r N : ℕ) :
    ConnGE (sigmaCx r N fun _ => 0).Realization
      (((min (N + 1) (min r ((N + 1 + r + 1) / 3)) : ℕ) : ℤ) - 2) := by
  set K := sigmaCx r N fun _ => 0
  have hb : min (N + 1) (min r ((N + 1 + r + 1) / 3)) =
      connBound #(univ : Finset (Fin (N + 1))) #(univ : Finset (Fin r)) := by
    simp [connBound]
  rw [hb]
  rcases Nat.eq_zero_or_pos (connBound #(univ : Finset (Fin (N + 1))) #(univ : Finset (Fin r)))
    with h0 | hpos
  · rw [h0]
    exact connGE_of_le_neg_two (by norm_num)
  · have hK : rookPre (Equiv.sigmaEquivProd (Fin (N + 1)) (Fin r)) univ univ ≤
        K.toPreAbstractSimplicialComplex := (sigmaCx_zero_eq_rookPre r N).symm.le
    have h := isConnBelow_poly_rookPre K univ univ hK hpos
    rw [← sigmaCx_zero_eq_rookPre r N, isConnBelow_poly_self_iff] at h
    have := connGE_sub_one_iff.mpr h
    refine this.mono (le_of_eq ?_)
    push_cast [Nat.cast_sub (show 1 ≤ _ from hpos)]
    ring

end TopComb
