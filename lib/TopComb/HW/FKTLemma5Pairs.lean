module

public import TopComb.HW.FKTLemma5J

@[expose] public section

/-!
# Step B of Weber's theorem: proper ball pairs in the collar ball `J` (W4, b) and c))

Weber's Lemma 5 b), c) ([We67, §6]) ask that the ball `J = E ∪ κ (D × [0, η])` (the collar
ball taken for Weber's `J`) meets the images `f(τ₂)`, `f(B₂ᵖ)` in proper balls.
Here this is shown for any compact PL `k`-manifold `V` (an image of a face or of Weber's slice)
in which the collar of `∂N` restricts to a collar of `∂N ∩ V`:

* `eventually_weberE_properPair`: for all small `ε`, the relative sublevel ball `E` of
  `exists_weberE` meets `V` in a proper ball, when `C₄ ∩ V` is collapsible and the zero points
  of the neighbourhood function in `V` are PL interior points of `V`
  (`RelRegNbhd.eventually_relSublevel_properPair` for the half collar).
* `isProperBallPair_crossBall_prod`: the model slab pair
  `(crossBall n × [0, η], (crossBall n ∩ ℝᵏ) × [0, η])` is proper.
* `isProperBallPair_slab`: the slab `κ (D × [0, η])` meets `V` in a proper ball when `(D, D ∩ V)`
  is a standard pair and `V` is a product along the half collar.
* `isProperBallPair_union_collar`: **the collar ball meets `V` in a proper ball**, from the
  proper pairs `(E, E ∩ V)`, `(E ∩ L, E ∩ L ∩ V)` and `(D, D ∩ V)` in codimension `≥ 3`: the
  pieces `E_η`, the slab and their common face `κ ((E ∩ L) × η)` (`unionCollar_facts`) are
  glued by Zeeman's Lemma 19 (`IsStdBallPair.union_of_properFace`), after unknotting
  (`MW.unknotBallStmt_all'`).

## References

* [We67] C. Weber, *Plongements de polyèdres dans le domaine métastable*, Comment. Math. Helv. 42
  (1967) 1–27, §6.
-/

noncomputable section

open Set Metric Filter Topology

namespace TopComb.HW

/-! ### Proper pairs in the ball `E` -/

section BallE

variable {d : ℕ}

/-- **The ball `E` meets a collared submanifold in a proper ball** ([We67, §6], (viii) of the proof
of Lemma 5, for b), c)). Let `ψ` be the neighbourhood function of `exists_weberE` for Weber's `C₄`
(PL on the cube `Q = closedBall 0 R`, constant along the lines of the half collar, with zero set
`C₄` on `{G ≥ 1}` and its other zeros down to the bottom of the half collar on the lines over
`C₄ ∩ ∂N`, which lie in the interior of `Q`). Let `V ⊆ Q` be a compact PL `k`-manifold in which
the collar of `∂N` restricts to a two-sided collar of `∂N ∩ V`, such that `C₄ ∩ V` is
collapsible and the zero points of `ψ` in `V` are PL interior points of `V`. Then for all small
`ε`, `(E, E ∩ V)` is a proper `(d, k)` ball pair, `E = weberE G R ψ ε`. -/
theorem eventually_weberE_properPair {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ}
    {m : ℕ} (Φ : TubeFrame a m) {lam δ R : ℝ} (hR0 : 0 < R)
    {κ : (Fin d → ℝ) × ℝ → Fin d → ℝ} {ρ' : (Fin d → ℝ) → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ}
    (hc : RelRegNbhd.IsTwoSidedCollar (closedBall 0 R) {z | Φ.gauge lam δ z = 1} κ ρ' g)
    (hg0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, (0 ≤ g x ↔ 1 ≤ Φ.gauge lam δ x))
    {C : Set (Fin d → ℝ)} (hcol : ∃ z, Collapses C {z}) (hCQ : C ⊆ closedBall 0 R)
    (hCG : ∀ x ∈ C, 1 ≤ Φ.gauge lam δ x)
    {ψ : (Fin d → ℝ) → ℝ} (hψpl : TauCeti.IsPiecewiseAffineOn ψ (closedBall 0 R))
    (hψ0 : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 0 ≤ ψ x)
    (hψZ : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, 1 ≤ Φ.gauge lam δ x → (ψ x = 0 ↔ x ∈ C))
    (hψκ : ∀ y ∈ {z | Φ.gauge lam δ z = 1}, ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      ψ (κ (y, t)) = ψ y)
    (hlow : ∀ x ∈ closedBall (0 : Fin d → ℝ) R, ψ x = 0 → -1 / 2 ≤ g x →
      x ∈ C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0))
    (hint : C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) ⊆
      interior (closedBall 0 R))
    {k : ℕ} {V : Set (Fin d → ℝ)} (hV : IsPLManifold k V) (hVQ : V ⊆ closedBall 0 R)
    (hcV : RelRegNbhd.IsTwoSidedCollar V ({z | Φ.gauge lam δ z = 1} ∩ V) κ ρ' g)
    (hcolV : ∃ z, Collapses (C ∩ V) {z})
    (hintV : ∀ x ∈ V, x ∈ C ∪ κ '' ((C ∩ {z | Φ.gauge lam δ z = 1}) ×ˢ Icc (-1 / 2 : ℝ) 0) →
      IsPLInteriorPoint k V x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsProperBallPair d k (weberE (Φ.gauge lam δ) R ψ ε)
      (weberE (Φ.gauge lam δ) R ψ ε ∩ V) := by
  have hcol' : ∃ x₀ ∈ C, Collapses C {x₀} := by
    obtain ⟨z, hz⟩ := hcol; exact ⟨z, hz.subset (mem_singleton z), hz⟩
  have hcolV' : ∃ x₀ ∈ C ∩ V, Collapses (C ∩ V) {x₀} := by
    obtain ⟨z, hz⟩ := hcolV; exact ⟨z, hz.subset (mem_singleton z), hz⟩
  have h := RelRegNbhd.eventually_relSublevel_properPair (isPLManifold_closedBall hR0) hV hVQ
    hc.half hcV.half hψpl hψ0
    (fun p hp => hψκ p.1 hp.1 (p.2 / 2) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩) hCQ
    (fun x hx => by
      have := (hg0 x (hCQ hx)).2 (hCG x hx)
      show 0 ≤ 2 * g x; linarith)
    (fun x hx h0 => hψZ x hx ((hg0 x hx).1 (by linarith [show 0 ≤ 2 * g x from h0])))
    hcol' hcolV'
    (fun x hx hz h1 => isPLInteriorPoint_of_mem_interior
      (hint (hlow x hx hz (by linarith [show -1 ≤ 2 * g x from h1]))))
    (fun x hx hz h1 => hintV x hx (hlow x (hVQ hx) hz
      (by linarith [show -1 ≤ 2 * g x from h1])))
  filter_upwards [h] with ε hε
  have e1 : {x | x ∈ closedBall (0 : Fin d → ℝ) R ∧ 0 ≤ 2 * g x ∧ ψ x ≤ ε} =
      weberE (Φ.gauge lam δ) R ψ ε := by
    ext x
    refine ⟨fun h => ⟨h.1, (hg0 x h.1).1 (by linarith [h.2.1]), h.2.2⟩,
      fun h => ⟨h.1, by linarith [(hg0 x h.1).2 h.2.1], h.2.2⟩⟩
  have e2 : {x | x ∈ V ∧ 0 ≤ 2 * g x ∧ ψ x ≤ ε} = weberE (Φ.gauge lam δ) R ψ ε ∩ V := by
    ext x
    refine ⟨fun h => ⟨⟨hVQ h.1, (hg0 x (hVQ h.1)).1 (by linarith [h.2.1]), h.2.2⟩, h.1⟩,
      fun h => ⟨h.2, by linarith [(hg0 x h.1.1).2 h.1.2.1], h.1.2.2⟩⟩
  rw [← e2, ← e1]
  exact hε

end BallE

/-! ### The slab pair -/

section Slab

/-- **The model slab pair**: `(crossBall n × [0, η], (crossBall n ∩ ℝᵏ) × [0, η])` is a proper
`(n + 1, k + 1)` ball pair. -/
theorem isProperBallPair_crossBall_prod {n k : ℕ} (hkn : k ≤ n) {η : ℝ} (hη : 0 < η) :
    IsProperBallPair (n + 1) (k + 1) (crossBall n ×ˢ Icc 0 η)
      ((crossBall n ∩ coordSub n k) ×ˢ Icc 0 η) := by
  obtain ⟨hM, hMbd, hMint⟩ := column_facts (isCell_crossBall n)
    ⟨0, zero_mem_interior_crossBall n⟩ hη
  obtain ⟨hX, hXbd, hXint⟩ := column_facts (isCell_crossBall k)
    ⟨0, zero_mem_interior_crossBall k⟩ hη
  set ι : (Fin k → ℝ) × ℝ →L[ℝ] (Fin n → ℝ) × ℝ :=
    (zeroExt hkn).prodMap (ContinuousLinearMap.id ℝ ℝ) with hι
  have hιa : ∀ q, ι q = (zeroExt hkn q.1, q.2) := fun q => rfl
  have hinj : InjOn ι (crossBall k ×ˢ Icc 0 η) := by
    intro q _ q' _ h
    rw [hιa, hιa, Prod.mk.injEq] at h
    have h1 := congrArg (restrictFirst hkn) h.1
    rw [restrictFirst_zeroExt, restrictFirst_zeroExt] at h1
    exact Prod.ext h1 h.2
  have him : ι '' (crossBall k ×ˢ Icc 0 η) = (crossBall n ∩ coordSub n k) ×ˢ Icc 0 η := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hιa]
      refine ⟨⟨?_, zeroExt_mem_coordSub hkn _⟩, hq.2⟩
      rw [mem_crossBall, l1Norm_zeroExt]; exact hq.1
    · rintro ⟨⟨hy1, hy2⟩, ht⟩
      refine ⟨(restrictFirst hkn y.1, y.2), ⟨?_, ht⟩, ?_⟩
      · rw [mem_crossBall, ← l1Norm_zeroExt hkn, zeroExt_restrictFirst hkn hy2]; exact hy1
      · rw [hιa, zeroExt_restrictFirst hkn hy2]
  let e := PLEquiv.ofInjOn' hX.isCompactPolyhedron'
    (TauCeti.isPLOn_continuousAffineMap ι.toContinuousAffineMap _) hinj him
  have hev : ∀ x, (e.toHomeomorph x : (Fin n → ℝ) × ℝ) = ι x := fun x =>
    PLEquiv.ofInjOn'_apply _ _ _ _ x
  have hMA : IsPLBallE (k + 1) ((crossBall n ∩ coordSub n k) ×ˢ Icc 0 η) := hX.of_plEquiv e
  have hMc : IsClosed (crossBall n ×ˢ Icc (0 : ℝ) η) :=
    (isClosed_crossBall n).prod isClosed_Icc
  have hXc : IsClosed (crossBall k ×ˢ Icc (0 : ℝ) η) :=
    (isClosed_crossBall k).prod isClosed_Icc
  refine ⟨⟨hM, hMA, fun y hy => ⟨hy.1.1, hy.2⟩⟩, ?_⟩
  rw [hMbd, PLEquiv.plBoundary_target hX e, hXbd, frontier, hMc.closure_eq, hMint]
  ext y
  constructor
  · rintro ⟨hyA, -, hyi⟩
    rw [← him] at hyA
    obtain ⟨q, hq, rfl⟩ := hyA
    refine ⟨⟨q, hq⟩, ⟨by rw [hXc.closure_eq]; exact hq, ?_⟩, ?_⟩
    · rw [hXint]
      rintro ⟨h1, h2⟩
      refine hyi ⟨?_, h2⟩
      rw [interior_crossBall] at h1 ⊢
      show l1Norm (zeroExt hkn q.1) < 1
      rw [l1Norm_zeroExt]; exact h1
    · rw [hev]
  · rintro ⟨q, ⟨-, hqi⟩, rfl⟩
    rw [hev]
    have hq := q.2
    refine ⟨by rw [← him]; exact ⟨q, hq, rfl⟩, ?_, ?_⟩
    · refine ⟨?_, hq.2⟩
      show l1Norm (zeroExt hkn (q : (Fin k → ℝ) × ℝ).1) ≤ 1
      rw [l1Norm_zeroExt]; exact hq.1
    · rintro ⟨h1, h2⟩
      refine hqi ?_
      rw [hXint]
      refine ⟨?_, h2⟩
      rw [interior_crossBall] at h1 ⊢
      have : l1Norm (zeroExt hkn (q : (Fin k → ℝ) × ℝ).1) < 1 := h1
      rwa [l1Norm_zeroExt] at this

variable {m : ℕ} {Q L : Set (Fin (m + 2) → ℝ)} {κ : (Fin (m + 2) → ℝ) × ℝ → Fin (m + 2) → ℝ}
  {ρ : (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℝ) × ℝ} {g : (Fin (m + 2) → ℝ) → ℝ}

/-- **The slab pair** ([We67, §6], the collar part of `J`). Let `κ` be a two-sided collar of `L`,
`(D, D ∩ V)` a standard `(m + 1, k)` ball pair with `D ⊆ L`, and `V` a product along the half
collar. Then `(κ (D × [0, η]), κ (D × [0, η]) ∩ V)` is a proper `(m + 2, k + 1)` ball pair for
`0 < η ≤ 1/2`. -/
theorem isProperBallPair_slab (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g) {k : ℕ}
    {D V : Set (Fin (m + 2) → ℝ)} (hDV : IsStdBallPair (m + 1) k D (D ∩ V)) (hDL : D ⊆ L)
    (hV : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ V ↔ y ∈ V)) {η : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) :
    IsProperBallPair (m + 2) (k + 1) (κ '' (D ×ˢ Icc 0 η)) (κ '' (D ×ˢ Icc 0 η) ∩ V) := by
  obtain ⟨hkm, -, eD, heD⟩ := hDV
  have hmod := isProperBallPair_crossBall_prod hkm hη
  have hIη : Icc (0 : ℝ) η ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hκinj : InjOn κ (L ×ˢ Icc (-1 : ℝ) 1) := fun p hp p' hp' h => by
    rw [← hc.ρκ p hp, ← hc.ρκ p' hp', h]
  obtain ⟨fD, gD, hfD, -, hfDm, hgDm, hgfD, hfgD, hfDe, -⟩ := UKCollar.exists_maps' eD
  have hfst : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => q.1)
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _).congr
      fun _ _ => rfl
  have hsnd : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => q.2)
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    (TauCeti.isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ (Fin (m + 1) → ℝ) ℝ).toContinuousAffineMap _).congr
      fun _ _ => rfl
  have hfDpa := hfD.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional
    (isCompact_crossBall (m + 1))
  have hmapsP : MapsTo (fun q : (Fin (m + 1) → ℝ) × ℝ => (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) (L ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨hDL (hfDm hq.1), hIη hq.2⟩
  have hPpl : TauCeti.IsPiecewiseAffineOn (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) :=
    hc.plκ.comp ((hfDpa.comp hfst fun q hq => hq.1).prodMk hsnd) hmapsP
  have hfDinj : InjOn fD (crossBall (m + 1)) := fun x hx x' hx' h => by
    rw [← hgfD x hx, ← hgfD x' hx', h]
  have hfDim : fD '' crossBall (m + 1) = D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hfDm hx
    · intro hy
      exact ⟨gD y, hgDm hy, hfgD y hy⟩
  have hPinj : InjOn (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2))
      (crossBall (m + 1) ×ˢ Icc 0 η) := fun q hq q' hq' h => by
    have := hκinj (hmapsP hq) (hmapsP hq') h
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (hfDinj hq.1 hq'.1 this.1) this.2
  have hPim : (fun q : (Fin (m + 1) → ℝ) × ℝ => κ (fD q.1, q.2)) ''
      (crossBall (m + 1) ×ˢ Icc 0 η) = κ '' (D ×ˢ Icc 0 η) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨(fD q.1, q.2), ⟨hfDm hq.1, hq.2⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      rw [← hfDim] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  let eP := PLEquiv.ofInjOn' hmod.1.1.isCompactPolyhedron' hPpl.isPLOn hPinj hPim
  refine hmod.of_pairPLHomeomorphic inter_subset_left ⟨eP, fun q => ?_⟩
  rw [PLEquiv.ofInjOn'_apply]
  obtain ⟨q, hq⟩ := q
  simp only
  have hyL : fD q.1 ∈ L := hDL (hfDm hq.1)
  have hV' := hV _ hyL q.2 ⟨hq.2.1, hq.2.2.trans hη2⟩
  have hmem : κ (fD q.1, q.2) ∈ κ '' (D ×ˢ Icc 0 η) := ⟨_, ⟨hfDm hq.1, hq.2⟩, rfl⟩
  have hD' := heD ⟨q.1, hq.1⟩
  rw [← hfDe q.1 hq.1] at hD'
  constructor
  · rintro ⟨-, hκV⟩
    exact ⟨⟨hq.1, hD'.1 ⟨hfDm hq.1, hV'.1 hκV⟩⟩, hq.2⟩
  · rintro ⟨⟨-, hx⟩, -⟩
    exact ⟨hmem, hV'.2 (hD'.2 hx).2⟩

/-- **The collar ball meets `V` in a proper ball** ([We67, §6], b), c) of Lemma 5 for the collar
ball `J = E ∪ κ (D × [0, η])`). In the situation of `unionCollar_facts`, let
`V` be a product along the half collar such that `(E, E ∩ V)`, `(E ∩ L, E ∩ L ∩ V)` and
`(D, D ∩ V)` are proper ball pairs of codimension `≥ 3`. Then `(J, J ∩ V)` is a proper
`(m + 2, k + 1)` ball pair. -/
theorem isProperBallPair_union_collar (hc : RelRegNbhd.IsTwoSidedCollar Q L κ ρ g)
    {E D : Set (Fin (m + 2) → ℝ)} (hE : IsPLBallE (m + 2) E) (hEQ : E ⊆ Q)
    (hEg : ∀ x ∈ E, 0 ≤ g x) (hEprod : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ E ↔ y ∈ E))
    (hE' : IsPLBallE (m + 1) (E ∩ L)) (hD : IsPLBallE (m + 1) D) (hDL : D ⊆ L)
    (hED : E ∩ L ⊆ D) {η : ℝ} (hη : 0 < η) (hη2 : η < 1 / 2) {V : Set (Fin (m + 2) → ℝ)}
    (hV : ∀ y ∈ L, ∀ t ∈ Icc (0 : ℝ) (1 / 2), (κ (y, t) ∈ V ↔ y ∈ V)) {k : ℕ}
    (hk : k + 4 ≤ m + 2) (hEV : IsProperBallPair (m + 2) (k + 1) E (E ∩ V))
    (hE'V : IsProperBallPair (m + 1) k (E ∩ L) (E ∩ L ∩ V))
    (hDV : IsProperBallPair (m + 1) k D (D ∩ V)) :
    IsProperBallPair (m + 2) (k + 1) (E ∪ κ '' (D ×ˢ Icc 0 η))
      ((E ∪ κ '' (D ×ˢ Icc 0 η)) ∩ V) := by
  obtain ⟨-, ⟨eΘ, heΘ⟩, -, hFball, hinter, hFEη, hFP, hJeq, -, -, -⟩ :=
    unionCollar_facts hc hE hEQ hEg hEprod hE' hD hDL hED hη hη2 hV
  -- the piece `E_η`
  have h₁ : IsStdBallPair (m + 2) (k + 1) (E ∩ {x | η ≤ g x}) (E ∩ {x | η ≤ g x} ∩ V) := by
    refine MW.unknotBallStmt_all' (k + 1) (m + 2) (by omega) _ _ _
      (hEV.of_pairPLHomeomorphic inter_subset_left ⟨eΘ, fun x => ?_⟩)
    have h1 := heΘ x
    exact ⟨fun h => ⟨x.2, h1.1 h.2⟩, fun h => ⟨(eΘ.toHomeomorph x).2, h1.2 h.2⟩⟩
  set Eη := E ∩ {x | η ≤ g x} with hEη
  set P := κ '' (D ×ˢ Icc 0 η) with hP
  set F := κ '' ((E ∩ L) ×ˢ ({η} : Set ℝ)) with hF
  have hIη : Icc (0 : ℝ) η ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hκinj : InjOn κ (L ×ˢ Icc (-1 : ℝ) 1) := fun p hp p' hp' h => by
    rw [← hc.ρκ p hp, ← hc.ρκ p' hp', h]
  -- the slab
  have h₂ : IsStdBallPair (m + 2) (k + 1) P (P ∩ V) :=
    MW.unknotBallStmt_all' (k + 1) (m + 2) (by omega) _ _ _
      (isProperBallPair_slab hc (MW.unknotBallStmt_all' k (m + 1) (by omega) _ _ _ hDV) hDL hV
        hη hη2.le)
  -- the face
  have hFEη' : F ⊆ Eη := hinter ▸ inter_subset_left
  have hFP' : F ⊆ P := hinter ▸ inter_subset_right
  have hFpair : IsProperBallPair (m + 1) k F (F ∩ (Eη ∩ V)) := by
    have hE'p := hE'.isCompactPolyhedron'
    have hpl : TauCeti.IsPLOn (fun y => κ (y, η)) (E ∩ L) :=
      (hc.plκ.comp ((TauCeti.isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.id ℝ (Fin (m + 2) → ℝ)).toContinuousAffineMap _).prodMk
        (TauCeti.isPiecewiseAffineOn_const _ _))
        fun y (hy : y ∈ E ∩ L) => ⟨hy.2, hIη ⟨hη.le, le_rfl⟩⟩).isPLOn
    have hinj : InjOn (fun y => κ (y, η)) (E ∩ L) := fun y hy y' hy' h => by
      have := hκinj ⟨hy.2, hIη ⟨hη.le, le_rfl⟩⟩ ⟨hy'.2, hIη ⟨hη.le, le_rfl⟩⟩ h
      exact congrArg Prod.fst this
    have him : (fun y => κ (y, η)) '' (E ∩ L) = F := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨(y, η), ⟨hy, rfl⟩, rfl⟩
      · rintro ⟨⟨y, t⟩, ⟨hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    refine hE'V.of_pairPLHomeomorphic inter_subset_left
      ⟨PLEquiv.ofInjOn' hE'p hpl hinj him, fun y => ?_⟩
    rw [PLEquiv.ofInjOn'_apply]
    have hyL : (y : Fin (m + 2) → ℝ) ∈ L := y.2.2
    have hκF : κ ((y : Fin (m + 2) → ℝ), η) ∈ F := ⟨(y, η), ⟨y.2, rfl⟩, rfl⟩
    constructor
    · rintro ⟨-, -, h⟩
      exact ⟨y.2, (hV _ hyL η ⟨hη.le, hη2.le⟩).1 h⟩
    · rintro ⟨-, h⟩
      exact ⟨hκF, hFEη' hκF, (hV _ hyL η ⟨hη.le, hη2.le⟩).2 h⟩
  have hFD : F ∩ (P ∩ V) = F ∩ (Eη ∩ V) := by
    ext z
    exact ⟨fun h => ⟨h.1, hFEη' h.1, h.2.2⟩, fun h => ⟨h.1, hFP' h.1, h.2.2⟩⟩
  have hU := IsStdBallPair.union_of_properFace (m := m) (n := k + 1) (by omega) (by omega)
    (MW.unknotBallStmt_all' k) UKCollar.ballComplementStmt h₁ h₂ hFpair hFD hFEη hFP hinter
  rw [hJeq, union_inter_distrib_right]
  exact hU.isProperBallPair

end Slab

end TopComb.HW
