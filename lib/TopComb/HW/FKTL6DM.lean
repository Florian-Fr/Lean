module

public import TopComb.HW.FKTL6Span
public import TopComb.HW.FKTProp4

@[expose] public section

/-!
# The disjoining move of Weber's Lemma 6 when the common face is a vertex (`r = 0`)

The disjoining move (DM) of Weber's Lemma 6 ([We67, §6])
produces, inside a ball `Bd ⊆ ∂J`
meeting `∂P₀` in `Q` and `∂Dᵇ` in `Q_b`, a new proper ball `Q'` of `Bd` with `∂Q' = ∂Q` missing
`Q_b`, and a proper ball `P₁` of `J` missing `Dᵇ` with `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'`. For `r ≥ 1`,
`Bd = Δ * B` is a join and `Q'` must be a join `Δ * A'` (Prop. 5 with Freudenthal); this file
proves the case `r = 0`, where `Δ = ∅` and `Bd = B` (steps 1, 3, 4 of the move; step 2
is the identity).

* `IsPLHomeoPair.mem_plBoundary_iff`: a self-homeomorphism of a ball fixing its boundary keeps
  the boundary and the interior.
* `exists_disjoiningMove_zero`: **the disjoining move for `r = 0`**: Prop. 4 gives `H` on `Bd`
  rel `∂` with `H(Q) ∩ Q_b = ∅` and the ball `Dₐ`; the PWZ step in `(Bd, Q_b)` makes `H|Q`
  homotopic rel `∂Q` in `Bd ∖ Q_b` to a PL embedding onto `Q'`; `exists_newBall_of_linkHomotopy`
  gives `P₁`.
-/

noncomputable section

open Set Metric

namespace TopComb.HW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A self-homeomorphism of `Bd` fixing `∂Bd` maps `∂Bd` and only `∂Bd` into `∂Bd`. -/
theorem IsPLHomeoPair.mem_plBoundary_iff {M : ℕ} {Bd : Set E} {H H' : E → E}
    (hH : IsPLHomeoPair Bd Bd H H') (hfix : ∀ y ∈ plBoundary M Bd, H y = y) {x : E}
    (hx : x ∈ Bd) : H x ∈ plBoundary M Bd ↔ x ∈ plBoundary M Bd := by
  constructor
  · intro h
    have h1 : H (H x) = H x := hfix _ h
    have h2 : H x = x := hH.injOn (hH.maps hx) hx h1
    rwa [h2] at h
  · intro h
    rwa [hfix x h]

/-- **The disjoining move of Weber's Lemma 6 for `r = 0`** (the move (DM) when the common
face `σ^r` is a vertex). Let `J` be a PL `(M + 1)`-ball, `M = b + c`, `(J, Dᵇ)` a proper
`(M + 1, b + 1)` and `(J, P₀)` a proper `(M + 1, P + 1)` ball pair, `Bd ⊆ ∂J` a PL `M`-ball
meeting `∂P₀` in a proper `(M, P)` ball `Q` and `∂Dᵇ` in a proper `(M, b)` ball, with
`∂P₀ ∩ ∂Dᵇ` in the interior of `Bd`. In the range `1 ≤ P`, `P + 3 ≤ M`, `b + 3 ≤ M`,
`b + 2P + 3 ≤ 2M`, `3P + 3 ≤ 2M`, `b + 1 + 2(P + 1) + 3 ≤ 2(M + 1)`, `3(P + 1) + 3 ≤ 2(M + 1)`,
there are a proper `(M, P)` ball `Q'` of `Bd` with `∂Q' = ∂Q` missing `∂Dᵇ`, and a proper
`(M + 1, P + 1)` ball `P₁` of `J` missing `Dᵇ` with `∂P₁ = (∂P₀ ∖ Bd) ∪ Q'`. -/
theorem exists_disjoiningMove_zero [FiniteDimensional ℝ E] {M b c P : ℕ} (hM : M = b + c)
    (hP : 1 ≤ P) (hPM : P + 3 ≤ M) (hbM : b + 3 ≤ M) (h2 : b + 2 * P + 3 ≤ 2 * M)
    (h3 : 3 * P + 3 ≤ 2 * M) (h2' : b + 1 + 2 * (P + 1) + 3 ≤ 2 * (M + 1))
    (h3' : 3 * (P + 1) + 3 ≤ 2 * (M + 1)) {J Db P₀ Bd Q : Set E}
    (hJDb : IsProperBallPair (M + 1) (b + 1) J Db) (hP₀ : IsProperBallPair (M + 1) (P + 1) J P₀)
    (hBd : IsPLBallE M Bd) (hBdJ : Bd ⊆ plBoundary (M + 1) J)
    (hQ : IsProperBallPair M P Bd Q) (hP₀Bd : plBoundary (P + 1) P₀ ∩ Bd = Q)
    (hQb : IsProperBallPair M b Bd (Bd ∩ plBoundary (b + 1) Db))
    (hab : plBoundary (P + 1) P₀ ∩ plBoundary (b + 1) Db ⊆ Bd \ plBoundary M Bd) :
    ∃ Q' P₁ : Set E, IsProperBallPair M P Bd Q' ∧ plBoundary P Q' = plBoundary P Q ∧
      Disjoint Q' (plBoundary (b + 1) Db) ∧ IsProperBallPair (M + 1) (P + 1) J P₁ ∧
      Disjoint P₁ Db ∧ plBoundary (P + 1) P₁ = (plBoundary (P + 1) P₀ \ Bd) ∪ Q' := by
  subst hM
  set Sa := plBoundary (P + 1) P₀ with hSa
  set Sb := plBoundary (b + 1) Db with hSb
  set Qb := Bd ∩ Sb with hQbdef
  have hBQ : Bd ∩ Sa = Q := by rw [inter_comm]; exact hP₀Bd
  -- 1. Prop. 4
  have hSd : IsPLSphere (b + c) (plBoundary (b + c + 1) J) := hJDb.1.1.isPLSphere_plBoundary
  have hSaSd : Sa ⊆ plBoundary (b + c + 1) J := by rw [hSa, ← hP₀.2]; exact inter_subset_right
  have hSbSd : Sb ⊆ plBoundary (b + c + 1) J := by rw [hSb, ← hJDb.2]; exact inter_subset_right
  obtain ⟨H, H', hH, hHfix, hdisj, -, hii⟩ := weberProp4 hP hPM hbM hSd hBd hBdJ
    hP₀.1.2.1.isPLSphere_plBoundary hSaSd hJDb.1.2.1.isPLSphere_plBoundary hSbSd
    (hBQ ▸ hQ) hQb hab
  obtain ⟨Da, hDa, hDab, hDaDb⟩ := hii J Db hJDb.1.1 rfl hJDb rfl
  rw [hBQ] at hdisj hDab
  -- 2. the PWZ step in `(Bd, Q_b)` applied to `H` on a parametrization of `Q`
  obtain ⟨e1⟩ := hQ.1.2.1
  obtain ⟨e2⟩ := isPLBall_closedBall P
  obtain ⟨χ, χ', hχ, hχ', hχm, hχ'm, hχi, hχr, hχe, -⟩ := UKCollar.exists_maps' (e2.symm.trans e1)
  have hχbd : ∀ s ∈ closedBall (0 : Fin P → ℝ) 1, χ s ∈ plBoundary P Q ↔ s ∈ sphere 0 1 := by
    intro s hs
    rw [hχe s hs, PLEquiv.image_plBoundary (isPLBall_closedBall P) _ ⟨s, hs⟩,
      plBoundary_closedBall]
  have hQBd : Q ⊆ Bd := hQ.1.2.2
  have hQbd : ∀ y ∈ Q, y ∈ plBoundary (b + c) Bd ↔ y ∈ plBoundary P Q := fun y hy => by
    rw [← hQ.2]; exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
  set g : (Fin P → ℝ) → E := fun s => H (χ s) with hg
  have hgsph : ∀ s ∈ sphere (0 : Fin P → ℝ) 1, g s = χ s := fun s hs => by
    have hs' := (hχbd s (sphere_subset_closedBall hs)).2 hs
    exact hHfix _ ((hQbd _ (hχm (sphere_subset_closedBall hs))).2 hs')
  have hgc : ContinuousOn g (MW.R2.Cube P) :=
    hH.pl.continuousOn.comp hχ.continuousOn (hχm.mono_right hQBd)
  have hgm : MapsTo g (MW.R2.Cube P) (Bd \ Qb) := fun s hs =>
    ⟨hH.maps (hQBd (hχm hs)), fun h => Set.disjoint_left.1 hdisj ⟨χ s, hχm hs, rfl⟩ h⟩
  have hgp : ∀ s ∈ MW.R2.Cube P, g s ∈ plBoundary (b + c) Bd ↔ s ∈ MW.R2.CubeBd P := by
    intro s hs
    rw [hg, hH.mem_plBoundary_iff hHfix (hQBd (hχm hs)), hQbd _ (hχm hs), hχbd s hs]
  have hgpl : TauCeti.IsPLOn g (MW.R2.CubeBd P) :=
    (hχ.mono sphere_subset_closedBall).congr hgsph
  have hgi : InjOn g (MW.R2.CubeBd P) := fun s hs s' hs' h => by
    rw [hgsph s hs, hgsph s' hs'] at h
    rw [← hχi s (sphere_subset_closedBall hs), ← hχi s' (sphere_subset_closedBall hs'), h]
  obtain ⟨g', hA', hA'Qb, hA'b, hg'pl, hg'i, -, G, hGc, hGm, hG0, hG1, hGb⟩ :=
    exists_properBall_of_relMap (u := b) (c := c) hQb (by omega) (by omega) h2 h3 hgc hgm hgp
      hgpl hgi
  set Q' := g' '' MW.R2.Cube P with hQ'
  -- the homotopy on `Q`
  set K : ℝ → E → E := fun t y => G t (χ' y) with hK
  have hχ'Q : ∀ y ∈ Q, χ' y ∈ closedBall (0 : Fin P → ℝ) 1 := fun y hy => hχ'm hy
  have hKc : ContinuousOn (fun q : ℝ × E => K q.1 q.2) (Icc 0 1 ×ˢ Q) := by
    have hin : ContinuousOn (fun q : ℝ × E => (q.1, χ' q.2)) (Icc 0 1 ×ˢ Q) :=
      continuousOn_fst.prodMk (hχ'.continuousOn.comp continuousOn_snd fun q hq => hq.2)
    refine hGc.comp hin ?_
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨ht, hχ'Q y hy⟩
  have hKm : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (K t) Q (Bd \ Sb) := fun t ht y hy => by
    obtain ⟨h1, h2⟩ := hGm t ht (hχ'Q y hy)
    exact ⟨h1, fun h => h2 ⟨h1, h⟩⟩
  have hK0 : EqOn (K 0) H Q := fun y hy => by
    simp only [hK]; rw [hG0 (hχ'Q y hy), hg]; simp only [hχr y hy]
  have hKfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ plBoundary P Q, K t y = y := by
    intro t ht y hy
    have hyQ : y ∈ Q := plBoundary_subset _ _ hy
    have hs : χ' y ∈ sphere (0 : Fin P → ℝ) 1 := by
      rw [← hχbd _ (hχ'Q y hyQ), hχr y hyQ]; exact hy
    simp only [hK]
    rw [hGb t ht hs]
    dsimp only
    rw [hgsph _ hs, hχr y hyQ]
  have hK1e : ∀ y ∈ Q, K 1 y = g' (χ' y) := fun y hy => hG1 (hχ'Q y hy)
  have hK1 : TauCeti.IsPLOn (K 1) Q := (hg'pl.comp hχ' hχ'm).congr hK1e
  have hK1i : InjOn (K 1) Q := fun y hy y' hy' h => by
    rw [hK1e y hy, hK1e y' hy'] at h
    have := congrArg χ (hg'i (hχ'Q y hy) (hχ'Q y' hy') h)
    rwa [hχr y hy, hχr y' hy'] at this
  have hK1Q : K 1 '' Q = Q' := by
    rw [image_congr hK1e, hQ', ← image_image g' χ']
    congr 1
    exact Subset.antisymm hχ'm.image_subset fun s hs => ⟨χ s, hχm hs, hχi s hs⟩
  -- 3. the new ball of `J`
  have e : b + c + 1 = b + 1 + c := by omega
  obtain ⟨P₁, hP₁, hP₁D, hP₁b⟩ := exists_newBall_of_linkHomotopy (u := b + 1) (c := c)
    (M := b + c) (P := P) e (by omega) (by omega) (by omega) (by omega) (e ▸ hJDb) (e ▸ hP₀)
    hBd (e ▸ hBdJ) hQ hP₀Bd (fun y hy => (hab hy).1) (hH.pl.mono hQBd) (hH.injOn.mono hQBd)
    (e ▸ hDa) hDab hDaDb hKc hKm hK0 hKfix hK1 hK1i hK1Q
  have hQ'Bd : Q' ⊆ Bd := hA'.1.2.2
  refine ⟨Q', P₁, hA', ?_, ?_, e ▸ hP₁, hP₁D, hP₁b⟩
  · rw [hA'b, image_congr hgsph]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hχbd s (sphere_subset_closedBall hs)).2 hs
    · intro hy
      have hyQ : y ∈ Q := plBoundary_subset _ _ hy
      refine ⟨χ' y, ?_, hχr y hyQ⟩
      rw [← hχbd _ (hχ'Q y hyQ), hχr y hyQ]; exact hy
  · rw [Set.disjoint_left]
    intro y hy hyb
    exact Set.disjoint_left.1 hA'Qb hy ⟨hQ'Bd hy, hyb⟩

end TopComb.HW
