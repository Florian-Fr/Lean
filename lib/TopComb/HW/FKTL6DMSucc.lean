module

public import TopComb.HW.FKTL6LinkMove
public import TopComb.HW.FKTL6DM

@[expose] public section

/-!
# The disjoining move of Weber's Lemma 6 for `r ≥ 1`

The disjoining move (DM) of Weber's Lemma 6 ([We67, §6]) for
a common face `σʳ` with `r ≥ 1`:
`Bd = Δ * B ⊆ ∂J` is the join of the PL `(r − 1)`-sphere `Δ = f₁(∂σʳ)` with a ball `B` of the
link sphere, `∂P₀` meets `Bd` in `Q = Δ * A` and `∂Dᵇ` meets `Bd` in a ball `A_q ⊆ B`. The new
ball of `Bd` is again a join `Q' = Δ * A'`: Prop. 4 gives the move `H` of `Bd`, the link step
(`exists_linkMove`: Prop. 5 with Freudenthal, the PWZ step in `(B, A_q)`) a homotopy rel `∂Q` in
`Bd ∖ A_q` from `H|Q` to a PL embedding onto `Δ * A'`, and `exists_newBall_of_linkHomotopy` the
new ball `P₁` of `J`.

* `IsJoinInj.inter_joinSet_right`: `T ∩ (S * X) = X` for `X ⊆ T`.
* `exists_disjoiningMove_succ`: **the disjoining move for `r = k + 1 ≥ 1`**.

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, Lemma 6.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

/-- With unique join coordinates, the right factor meets the join over `X ⊆ T` in `X`. -/
theorem IsJoinInj.inter_joinSet_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S T X : Set V} (h : IsJoinInj S T) (hS : S.Nonempty) (hX : X ⊆ T) :
    T ∩ joinSet S X = X := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ⟨hX hy, Or.inl (Or.inr hy)⟩
  obtain ⟨δ, hδ⟩ := hS
  have hm : ((1 : ℝ) - 1) • δ + (1 : ℝ) • y ∈ joinSet S X := by simpa using hy.2
  exact h.mem_of_mem_joinSet hX hδ hy.1 ⟨zero_le_one, le_rfl⟩ one_ne_zero hm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The disjoining move of Weber's Lemma 6 for `r = k + 1 ≥ 1`** (the move (DM)). Let `Δ` be a
PL `k`-sphere, `(B, A)` a proper `(u + c, j)` ball pair with unique join coordinates in `Δ * B`,
`J` a PL ball of dimension `M + 1`, `M = k + (u + c) + 1`, with `Bd = Δ * B ⊆ ∂J`; let `(J, Dᵇ)` be
a proper `(M + 1, u + 1)` and `(J, P₀)` a proper `(M + 1, P + 1)` ball pair, `P = k + j + 1`, with
`∂P₀ ∩ Bd = Δ * A`, `Bd ∩ ∂Dᵇ = A_q`, `(B, A_q)` a proper `(u + c, u)` ball pair, and
`∂P₀ ∩ ∂Dᵇ` in the interior of `Bd`. In the range `c ≥ 3`, `j + 3 ≤ 2c`, `j + 3 ≤ u + c`,
`u + 2j + 3 ≤ 2(u + c)`, `3j + 3 ≤ 2(u + c)`, `2j + 4 ≤ u + 2c`, `k + 3j + 5 ≤ 2(u + c)` there are
a proper `(u + c, j)` ball `A'` of `B` with `∂A' = ∂A` missing `A_q`, such that `Q' = Δ * A'` is a
proper ball of `Bd` with `∂Q' = ∂(Δ * A)` missing `∂Dᵇ`, and a proper `(M + 1, P + 1)` ball `P₁` of
`J` missing `Dᵇ` with `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'`. -/
theorem exists_disjoiningMove_succ [FiniteDimensional ℝ E] {k u c j : ℕ} (hc : 3 ≤ c)
    (hjc : j + 3 ≤ 2 * c) (hj : j + 3 ≤ u + c) (h2 : u + 2 * j + 3 ≤ 2 * (u + c))
    (h3 : 3 * j + 3 ≤ 2 * (u + c)) (h2' : 2 * j + 4 ≤ u + 2 * c)
    (h3' : k + 3 * j + 5 ≤ 2 * (u + c)) {J Db P₀ Δ B A Aq : Set E} (hΔ : IsPLSphere k Δ)
    (hBA : IsProperBallPair (u + c) j B A) (hBAq : IsProperBallPair (u + c) u B Aq)
    (hinj : IsJoinInj Δ B)
    (hJDb : IsProperBallPair (k + (u + c) + 1 + 1) (u + 1) J Db)
    (hP₀ : IsProperBallPair (k + (u + c) + 1 + 1) (k + j + 1 + 1) J P₀)
    (hBdJ : joinSet Δ B ⊆ plBoundary (k + (u + c) + 1 + 1) J)
    (hP₀Bd : plBoundary (k + j + 1 + 1) P₀ ∩ joinSet Δ B = joinSet Δ A)
    (hAq : joinSet Δ B ∩ plBoundary (u + 1) Db = Aq)
    (hab : plBoundary (k + j + 1 + 1) P₀ ∩ plBoundary (u + 1) Db ⊆
      joinSet Δ B \ plBoundary (k + (u + c) + 1) (joinSet Δ B)) :
    ∃ A' P₁ : Set E, IsProperBallPair (u + c) j B A' ∧ plBoundary j A' = plBoundary j A ∧
      Disjoint A' Aq ∧ IsProperBallPair (k + (u + c) + 1) (k + j + 1) (joinSet Δ B) (joinSet Δ A') ∧
      plBoundary (k + j + 1) (joinSet Δ A') = plBoundary (k + j + 1) (joinSet Δ A) ∧
      Disjoint (joinSet Δ A') (plBoundary (u + 1) Db) ∧
      IsProperBallPair (k + (u + c) + 1 + 1) (k + j + 1 + 1) J P₁ ∧ Disjoint P₁ Db ∧
      plBoundary (k + j + 1 + 1) P₁ =
        (plBoundary (k + j + 1 + 1) P₀ \ joinSet Δ B) ∪ joinSet Δ A' := by
  set Bd := joinSet Δ B with hBddef
  set Q := joinSet Δ A with hQdef
  set Sa := plBoundary (k + j + 1 + 1) P₀ with hSa
  set Sb := plBoundary (u + 1) Db with hSb
  have hΔne := TopComb.IsPLSphere.nonempty hΔ
  have hAB : A ⊆ B := hBA.1.2.2
  have hAqB : Aq ⊆ B := hBAq.1.2.2
  have hinjA : IsJoinInj Δ A := hinj.mono subset_rfl hAB
  have hBd : IsPLBallE (k + (u + c) + 1) Bd := IsPLSphere.joinInt_ball hΔ hBAq.1.1 hinj
  have hQ : IsProperBallPair (k + (u + c) + 1) (k + j + 1) Bd Q :=
    IsProperBallPair.joinSet_sphere hΔ hBA hinj
  have hbdBd : plBoundary (k + (u + c) + 1) Bd = joinSet Δ (plBoundary (u + c) B) :=
    plBoundary_joinSet_sphere hΔ hBAq.1.1 hinj
  have hbdQ : plBoundary (k + j + 1) Q = joinSet Δ (plBoundary j A) :=
    plBoundary_joinSet_sphere hΔ hBA.1.2.1 hinjA
  have hbdAB : plBoundary j A ⊆ plBoundary (u + c) B := fun y hy => by
    rw [← hBA.2] at hy; exact hy.2
  have hAqBd : Aq ⊆ Bd := fun y hy => Or.inl (Or.inr (hAqB hy))
  have hQb : IsProperBallPair (k + (u + c) + 1) u Bd Aq := by
    refine ⟨⟨hBd, hBAq.1.2.1, hAqBd⟩, ?_⟩
    rw [hbdBd, ← hBAq.2]
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      refine ⟨hy, ?_⟩
      have := hinj.inter_joinSet_right hΔne (plBoundary_subset (u + c) B)
      rw [← this]; exact ⟨hAqB hy, hy'⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, Or.inl (Or.inr hy')⟩
  -- 1. Prop. 4
  have hSd : IsPLSphere (k + (u + c) + 1) (plBoundary (k + (u + c) + 1 + 1) J) :=
    hJDb.1.1.isPLSphere_plBoundary
  have hSaSd : Sa ⊆ plBoundary (k + (u + c) + 1 + 1) J := by
    rw [hSa, ← hP₀.2]; exact inter_subset_right
  have hSbSd : Sb ⊆ plBoundary (k + (u + c) + 1 + 1) J := by
    rw [hSb, ← hJDb.2]; exact inter_subset_right
  have hBQ : Bd ∩ Sa = Q := by rw [inter_comm]; exact hP₀Bd
  obtain ⟨H, H', hH, hHfix, hdisj, -, hii⟩ := weberProp4 (d := k + (u + c) + 1)
    (a := k + j + 1) (b := u) (by omega) (by omega) (by omega) hSd hBd hBdJ
    hP₀.1.2.1.isPLSphere_plBoundary hSaSd hJDb.1.2.1.isPLSphere_plBoundary hSbSd
    (hBQ ▸ hQ) (hAq ▸ hQb) hab
  obtain ⟨Da, hDa, hDab, hDaDb⟩ := hii J Db hJDb.1.1 rfl hJDb rfl
  rw [hBQ] at hdisj hDab
  rw [hAq] at hdisj
  -- 2. the link step
  have hQBd : Q ⊆ Bd := hQ.1.2.2
  have hΔbd : Δ ⊆ plBoundary (k + (u + c) + 1) Bd := fun y hy => by
    rw [hbdBd]; exact Or.inl (Or.inl hy)
  have hAqA : Disjoint (plBoundary j A) Aq := by
    rw [Set.disjoint_left]
    intro y hy hyq
    have hyQ : y ∈ Q := Or.inl (Or.inr (plBoundary_subset j A hy))
    have hySa : y ∈ Sa := by rw [← hP₀Bd] at hyQ; exact hyQ.1
    have hySb : y ∈ Sb := by rw [← hAq] at hyq; exact hyq.2
    have hyB : y ∈ plBoundary (k + (u + c) + 1) Bd := by
      rw [hbdBd]; exact Or.inl (Or.inr (hbdAB hy))
    exact (hab ⟨hySa, hySb⟩).2 hyB
  obtain ⟨A', K, hA', hbdA', hA'q, hKc, hKm, hK0, hKfix, hK1pl, hK1i, hK1im⟩ :=
    exists_linkMove hc hjc hj h2 h3 hΔ hBAq hBA hinj hAqA (H := H) (hH.pl.continuousOn.mono hQBd)
      (fun y hy => ⟨hH.maps (hQBd hy), fun hq =>
        Set.disjoint_left.1 hdisj ⟨y, hy, rfl⟩ hq⟩)
      (fun y hy hHy => by
        have h1 := (hH.mem_plBoundary_iff hHfix (hQBd hy)).1 (hΔbd hHy)
        rw [← hHfix y h1]; exact hHy)
      (fun y hy => hHfix y (by rw [hbdBd]; exact joinSet_mono subset_rfl hbdAB hy))
  -- 3. the new ball of `J`
  have e : k + (u + c) + 1 + 1 = u + 1 + (k + c + 1) := by omega
  have hKm' : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) Q (Bd \ plBoundary (u + 1) Db) :=
    fun t ht y hy => ⟨(hKm t ht hy).1, fun hb => (hKm t ht hy).2 (hAq ▸ ⟨(hKm t ht hy).1, hb⟩)⟩
  obtain ⟨P₁, hP₁, hP₁D, hP₁b⟩ := exists_newBall_of_linkHomotopy (u := u + 1)
    (c := k + c + 1) (M := k + (u + c) + 1) (P := k + j + 1) e (by omega) (by omega) (by omega)
    (by omega) (e ▸ hJDb) (e ▸ hP₀) hBd (e ▸ hBdJ) hQ hP₀Bd (fun y hy => (hab hy).1)
    (hH.pl.mono hQBd) (hH.injOn.mono hQBd) (e ▸ hDa) hDab hDaDb hKc hKm' hK0
    (fun t ht y hy => hKfix t ht y (hbdQ ▸ hy)) hK1pl hK1i hK1im
  have hA'B : A' ⊆ B := hA'.1.2.2
  have hQ' := IsProperBallPair.joinSet_sphere hΔ hA' hinj
  refine ⟨A', P₁, hA', hbdA', hA'q, hQ', ?_, ?_, e ▸ hP₁, hP₁D, hP₁b⟩
  · rw [plBoundary_joinSet_sphere hΔ hA'.1.2.1 (hinj.mono subset_rfl hA'B), hbdA', hbdQ]
  · rw [Set.disjoint_left]
    intro y hy hyb
    have hyBd : y ∈ Bd := hQ'.1.2.2 hy
    have hyq : y ∈ Aq := hAq ▸ ⟨hyBd, hyb⟩
    have hyA' : y ∈ A' := by
      rw [← hinj.inter_joinSet_right hΔne hA'B]; exact ⟨hAqB hyq, hy⟩
    exact Set.disjoint_left.1 hA'q hyA' hyq

end TopComb.HW
