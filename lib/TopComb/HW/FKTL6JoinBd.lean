module

public import TopComb.HW.FKTL6Join
public import TopComb.Unknot.RelExtension
public import TopComb.Unknot.BallLocal
public import TopComb.MW.Main.Unknotting

@[expose] public section

/-!
# Boundaries of internal joins, and join ball pairs (input of Weber's Lemma 6)

Weber's Lemma 6 ([We67, §6]) moves the ball pair `(Δ * B, Δ * A)` inside `∂N = Δ * S`, where
`Δ = f₁(∂σ^r)` is a PL `(r-1)`-sphere, `B` a PL ball in the link sphere `S` and `A ⊆ B` a proper
ball (`TopComb.HW.joinSet`, the internal join). This file shows that these joins are proper ball
pairs, through the cross-polytope model of `RelExtension.lean`:
`crossBall (n + c) = crossBall n * crossSphere c` (`joinCoords`, `appendLM`).

* `joinSet_comm`, `mem_joinSet_iff`, `joinSet_mono`: elementary facts on internal joins.
* `IsJoinInj.mono`, `IsJoinInj.symm`, `IsJoinInj.inter_joinSet`: unique join coordinates pass to
  subsets and to the swapped join, and then joins over two subsets meet in the join over the
  intersection.
* `exists_joinChart`: **the join chart**: for PL charts `crossBall n ≅ T`, `crossSphere c ≅ S`
  and unique join coordinates, `crossBall (n + c) ≅ T * S` by
  `(a, b) ↦ (1 - t) eT(a / (1 - t)) + t eS(b / t)` with `t = |b|₁`.
* `plBoundary_joinSet_ball`, `plBoundary_joinSet_sphere`: **the boundary of a join**: for a PL
  `p`-sphere `S` and a PL `n`-ball `T` with unique join coordinates,
  `∂(S * T) = S * ∂T` (and `S * T` is a PL `(p + n + 1)`-ball).
* `IsProperBallPair.joinSet_sphere`: `(S * T, S * A)` is a proper ball pair if `(T, A)` is;
  `IsProperBallPair.joinSet_sphere_std`: it is standard in codimension `≥ 3` (Zeeman).
* `TubeFrame.isJoinInj_base`: in Weber's neighbourhood, `∂Δ_λ * A` has unique join coordinates
  for every subset `A` of the link sphere.
-/

noncomputable section

open Set

namespace TopComb.HW

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The internal join is symmetric. -/
theorem joinSet_comm (A B : Set V) : joinSet A B = joinSet B A := by
  have h : ∀ A B : Set V, joinSet A B ⊆ joinSet B A := by
    intro A B x hx
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨b, hb, mem_iUnion₂.2 ⟨a, ha, by rwa [segment_symm]⟩⟩)
  exact (h A B).antisymm (h B A)

/-- The internal join is monotone in both arguments. -/
theorem joinSet_mono {A A' B B' : Set V} (hA : A ⊆ A') (hB : B ⊆ B') :
    joinSet A B ⊆ joinSet A' B' := by
  intro x hx
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl (hA hx))
  · exact Or.inl (Or.inr (hB hx))
  · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 hx
    exact Or.inr (mem_iUnion₂.2 ⟨a, hA ha, mem_iUnion₂.2 ⟨b, hB hb, hx⟩⟩)

/-- Points of an internal join with a nonempty right factor: the right factor, or
`(1 - t) a + t b`. -/
theorem mem_joinSet_iff {A B : Set V} (hB : B.Nonempty) {x : V} :
    x ∈ joinSet A B ↔
      x ∈ B ∨ ∃ a ∈ A, ∃ b ∈ B, ∃ t ∈ Icc (0 : ℝ) 1, x = (1 - t) • a + t • b := by
  constructor
  · rintro ((hx | hx) | hx)
    · obtain ⟨b, hb⟩ := hB
      exact Or.inr ⟨x, hx, b, hb, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact Or.inl hx
    · obtain ⟨a, ha, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨b, hb, s, t, hs, ht, hst, rfl⟩ := mem_iUnion₂.1 hx
      exact Or.inr ⟨a, ha, b, hb, t, ⟨ht, by linarith⟩, by rw [show 1 - t = s by linarith]⟩
  · rintro (hx | ⟨a, ha, b, hb, t, ht, rfl⟩)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (mem_iUnion₂.2 ⟨a, ha, mem_iUnion₂.2
        ⟨b, hb, 1 - t, t, by linarith [ht.2], ht.1, by ring, rfl⟩⟩)

/-- Unique join coordinates pass to subsets. -/
theorem IsJoinInj.mono {A A' B B' : Set V} (h : IsJoinInj A B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    IsJoinInj A' B' :=
  InjOn.mono (by rintro _ ⟨x, hx, y, hy, t, ht, rfl⟩; exact ⟨x, hA hx, y, hB hy, t, ht, rfl⟩) h

/-- Unique join coordinates pass to the swapped join. -/
theorem IsJoinInj.symm {A B : Set V} (h : IsJoinInj A B) : IsJoinInj B A := by
  rintro _ ⟨y, hy, x, hx, t, ht, rfl⟩ _ ⟨y', hy', x', hx', t', ht', rfl⟩ he
  rw [joinSum_joinPt, joinSum_joinPt] at he
  have key := h ⟨x, hx, y, hy, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
    ⟨x', hx', y', hy', 1 - t', ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, rfl⟩
    (by rw [joinSum_joinPt, joinSum_joinPt, sub_sub_cancel, sub_sub_cancel, add_comm, he,
      add_comm])
  simp only [TopComb.joinPt, Prod.mk.injEq, sub_sub_cancel] at key ⊢
  obtain ⟨h1, h2, h3⟩ := key
  exact ⟨h2, h1, by linarith⟩

/-- **Joins over two subsets meet in the join over the intersection** when the join
coordinates are unique. -/
theorem IsJoinInj.inter_joinSet {T S A A' : Set V} (h : IsJoinInj T S) (hS : S.Nonempty)
    (hA : A ⊆ T) (hA' : A' ⊆ T) : joinSet A S ∩ joinSet A' S = joinSet (A ∩ A') S := by
  refine Subset.antisymm ?_ (subset_inter (joinSet_mono inter_subset_left subset_rfl)
    (joinSet_mono inter_subset_right subset_rfl))
  rintro x ⟨hx, hx'⟩
  rw [mem_joinSet_iff hS] at hx hx' ⊢
  rcases hx with hx | ⟨a, ha, b, hb, t, ht, rfl⟩
  · exact Or.inl hx
  rcases hx' with hx' | ⟨a', ha', b', hb', t', ht', he⟩
  · exact Or.inl hx'
  have key := h ⟨a, hA ha, b, hb, t, ht, rfl⟩ ⟨a', hA' ha', b', hb', t', ht', rfl⟩
    (by rw [joinSum_joinPt, joinSum_joinPt]; exact he)
  simp only [TopComb.joinPt, Prod.mk.injEq] at key
  obtain ⟨h1, -, h3⟩ := key
  subst h3
  rcases eq_or_ne t 1 with rfl | ht1
  · left
    simpa using hb
  · have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
    have haa : a = a' := smul_right_injective V h1t h1
    subst haa
    exact Or.inr ⟨a, ⟨ha, ha'⟩, b, hb, t, ht, rfl⟩

end General

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem isCompact_crossSphere (c : ℕ) : IsCompact (crossSphere c) :=
  (isCompact_crossBall c).of_isClosed_subset (isClosed_eq continuous_l1Norm continuous_const)
    crossSphere_subset_crossBall

theorem l1Norm_append_joinPt {n c : ℕ} (a : Fin n → ℝ) (b : Fin c → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    l1Norm (Fin.append ((1 - t) • a) (t • b)) = (1 - t) * l1Norm a + t * l1Norm b := by
  rw [l1Norm_append, l1Norm_smul, l1Norm_smul, abs_of_nonneg (sub_nonneg.2 ht.2),
    abs_of_nonneg ht.1]

/-- Every point of `crossBall (n + c)` is `((1 - t) a, t b)` with `a` in `crossBall n`, `b` in
`crossSphere c` and `0 ≤ t ≤ 1`. -/
theorem exists_append_joinPt {n c : ℕ} (hc : 0 < c) {z : Fin (n + c) → ℝ}
    (hz : z ∈ crossBall (n + c)) :
    ∃ a ∈ crossBall n, ∃ b ∈ crossSphere c, ∃ t ∈ Icc (0 : ℝ) 1,
      z = Fin.append ((1 - t) • a) (t • b) := by
  obtain ⟨a, ha, b, hb, t, ht, hκ⟩ := joinCoords_mem hc hz
  refine ⟨a, ha, b, hb, t, ht, ?_⟩
  rw [← appendLM_joinCoords z, hκ]
  rfl

/-- **The join chart.** PL charts `crossBall n ≅ T` and `crossSphere c ≅ S` with unique join
coordinates give a PL homeomorphism `crossBall (n + c) ≅ T * S` (internal join) carrying
`((1 - t) a, t b)` to `(1 - t) eT(a) + t eS(b)`. -/
theorem exists_joinChart {n c : ℕ} (hc : 0 < c) {T S : Set V} (eT : PLEquiv (crossBall n) T)
    (eS : PLEquiv (crossSphere c) S) (hinj : IsJoinInj T S) :
    ∃ Λ : PLEquiv (crossBall (n + c)) (joinSet T S),
      ∀ (z : crossBall (n + c)) (a : crossBall n) (b : crossSphere c) (t : ℝ),
        t ∈ Icc (0 : ℝ) 1 → (z : Fin (n + c) → ℝ) = Fin.append ((1 - t) • (a : Fin n → ℝ))
          (t • (b : Fin c → ℝ)) →
        (Λ.toHomeomorph z : V) =
          (1 - t) • (eT.toHomeomorph a : V) + t • (eS.toHomeomorph b : V) := by
  obtain ⟨f, f', hf, -, hfm, hf'm, hff', hf'f, hfe, -⟩ := UKCollar.exists_maps' eT
  obtain ⟨g, g', hg, -, hgm, hg'm, hgg', hg'g, hge, -⟩ := UKCollar.exists_maps' eS
  set JS := TopComb.joinSet (crossBall n) (crossSphere c)
  set jm := TopComb.joinMap f g
  set Λf : (Fin (n + c) → ℝ) → V := fun z => joinSum (jm (joinCoords n c z)) with hΛf
  have hjm : TauCeti.IsPLOn jm JS :=
    isPLOn_joinMap hf (isCompact_crossBall n) hg (isCompact_crossSphere c)
  have hjmm : MapsTo jm JS (TopComb.joinSet T S) := mapsTo_joinMap hfm hgm
  have hjinv : LeftInvOn (TopComb.joinMap f' g') jm JS := leftInvOn_joinMap hff' hgg'
  have hval : ∀ a ∈ crossBall n, ∀ b ∈ crossSphere c, ∀ t ∈ Icc (0 : ℝ) 1,
      Λf (Fin.append ((1 - t) • a) (t • b)) = (1 - t) • f a + t • g b := by
    intro a ha b hb t ht
    have hmem : TopComb.joinPt a b t ∈ JS := ⟨a, ha, b, hb, t, ht, rfl⟩
    have := joinCoords_appendLM hmem
    simp only [hΛf]
    rw [show Fin.append ((1 - t) • a) (t • b) = appendLM n c (TopComb.joinPt a b t) from rfl,
      this]
    show joinSum (TopComb.joinMap f g (TopComb.joinPt a b t)) = _
    rw [joinMap_joinPt, joinSum_joinPt]
  have hPL : TauCeti.IsPLOn Λf (crossBall (n + c)) :=
    ((TauCeti.isPLOn_continuousAffineMap
      (joinSum : V × V × ℝ →L[ℝ] V).toContinuousAffineMap univ).comp hjm
        (fun _ _ => mem_univ _)).comp (isPLOn_joinCoords _) (fun z hz => joinCoords_mem hc hz)
  have hInj : InjOn Λf (crossBall (n + c)) := by
    intro z hz z' hz' he
    have hw := joinCoords_mem hc hz
    have hw' := joinCoords_mem hc hz'
    have h1 : jm (joinCoords n c z) = jm (joinCoords n c z') := hinj (hjmm hw) (hjmm hw') he
    have h2 : joinCoords n c z = joinCoords n c z' := by
      rw [← hjinv hw, ← hjinv hw', h1]
    rw [← appendLM_joinCoords z, ← appendLM_joinCoords z', h2]
  have hT : T.Nonempty := ⟨_, (eT.toHomeomorph ⟨0, zero_mem_crossBall n⟩).2⟩
  have hS : S.Nonempty := by
    obtain ⟨b, hb⟩ := crossSphere_nonempty hc
    exact ⟨_, (eS.toHomeomorph ⟨b, hb⟩).2⟩
  have hIm : Λf '' crossBall (n + c) = joinSet T S := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      rw [joinSet_eq_image hT hS]
      exact ⟨_, hjmm (joinCoords_mem hc hz), rfl⟩
    · intro y hy
      rw [joinSet_eq_image hT hS] at hy
      obtain ⟨_, ⟨x, hx, s, hs, t, ht, rfl⟩, rfl⟩ := hy
      refine ⟨Fin.append ((1 - t) • f' x) (t • g' s),
        appendLM_mem (w := TopComb.joinPt (f' x) (g' s) t) ⟨_, hf'm hx, _, hg'm hs, t, ht, rfl⟩,
        ?_⟩
      rw [hval _ (hf'm hx) _ (hg'm hs) t ht, hf'f x hx, hg'g s hs, joinSum_joinPt]
  refine ⟨PLEquiv.ofInjOn' (isCompactPolyhedron_crossBall _) hPL hInj hIm, ?_⟩
  intro z a b t ht hz
  rw [PLEquiv.ofInjOn'_apply, hz, hval _ a.2 _ b.2 t ht, hfe _ a.2, hge _ b.2]

end Chart

section Boundary

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The boundary of the join of a PL ball and a PL sphere** with unique join coordinates:
`T * S` is a PL ball and `∂(T * S) = ∂T * S`. -/
theorem plBoundary_joinSet_ball {n p : ℕ} {T S : Set V} (hT : IsPLBallE n T)
    (hS : IsPLSphere p S) (hinj : IsJoinInj T S) :
    IsPLBallE (n + (p + 1)) (joinSet T S) ∧
      plBoundary (n + (p + 1)) (joinSet T S) = joinSet (plBoundary n T) S := by
  obtain ⟨e₁⟩ := isPLBall_crossBall n
  obtain ⟨e₂⟩ := hT
  obtain ⟨e₃⟩ := isPLSphere_crossSphere p
  obtain ⟨e₄⟩ := hS
  set eT := e₁.symm.trans e₂
  set eS := e₃.symm.trans e₄
  obtain ⟨Λ, hΛ⟩ := exists_joinChart (Nat.succ_pos p) eT eS hinj
  refine ⟨(isPLBall_crossBall (n + (p + 1))).of_plEquiv Λ, ?_⟩
  have hS0 : S.Nonempty := by
    obtain ⟨b, hb⟩ := crossSphere_nonempty (Nat.succ_pos p)
    exact ⟨_, (eS.toHomeomorph ⟨b, hb⟩).2⟩
  have hmem : ∀ a ∈ crossBall n, ∀ b ∈ crossSphere (p + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      Fin.append ((1 - t) • a) (t • b) ∈ crossBall (n + (p + 1)) := fun a ha b hb t ht =>
    appendLM_mem (w := TopComb.joinPt a b t) ⟨a, ha, b, hb, t, ht, rfl⟩
  rw [Λ.plBoundary_target (isPLBall_crossBall _), plBoundary_crossBall]
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, t, ht, hzab⟩ := exists_append_joinPt (Nat.succ_pos p) z.2
    rw [hΛ z ⟨a, ha⟩ ⟨b, hb⟩ t ht hzab]
    have hl : (1 - t) * l1Norm a + t * 1 = 1 := by
      have h := mem_crossSphere.1 hz
      rwa [hzab, l1Norm_append_joinPt a b ht, mem_crossSphere.1 hb] at h
    rw [mem_joinSet_iff hS0]
    rcases eq_or_ne t 1 with rfl | ht1
    · left
      simp
    · right
      have ha1 : l1Norm a = 1 := by
        have h1t : (1 - t) ≠ 0 := sub_ne_zero.2 (Ne.symm ht1)
        have : (1 - t) * l1Norm a = (1 - t) * 1 := by linarith
        exact mul_left_cancel₀ h1t this
      refine ⟨_, ?_, _, (eS.toHomeomorph ⟨b, hb⟩).2, t, ht, rfl⟩
      refine (eT.image_plBoundary (isPLBall_crossBall n) ⟨a, ha⟩).2 ?_
      rw [plBoundary_crossBall]
      exact mem_crossSphere.2 ha1
  · intro hy
    rw [mem_joinSet_iff hS0] at hy
    rcases hy with hy | ⟨u, hu, s, hs, t, ht, rfl⟩
    · set b := eS.toHomeomorph.symm ⟨y, hy⟩
      have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hz := hmem 0 (zero_mem_crossBall n) b b.2 1 ht1
      refine ⟨⟨_, hz⟩, ?_, ?_⟩
      · rw [mem_crossSphere, l1Norm_append_joinPt _ _ ht1, mem_crossSphere.1 b.2]
        ring
      · rw [hΛ ⟨_, hz⟩ ⟨0, zero_mem_crossBall n⟩ b 1 ht1 rfl]
        simp [b]
    · have huT : u ∈ T := plBoundary_subset n T hu
      set a := eT.toHomeomorph.symm ⟨u, huT⟩
      set b := eS.toHomeomorph.symm ⟨s, hs⟩
      have ha : (a : Fin n → ℝ) ∈ crossSphere n := by
        rw [← plBoundary_crossBall]
        exact (PLEquiv.symm_mem_plBoundary (isPLBall_crossBall n) eT ⟨u, huT⟩).2 hu
      have hz := hmem a a.2 b b.2 t ht
      refine ⟨⟨_, hz⟩, ?_, ?_⟩
      · rw [mem_crossSphere, l1Norm_append_joinPt _ _ ht, mem_crossSphere.1 b.2,
          mem_crossSphere.1 ha]
        ring
      · rw [hΛ ⟨_, hz⟩ a b t ht rfl]
        simp [a, b]

/-- **The boundary of the join of a PL sphere and a PL ball** with unique join coordinates:
`∂(S * T) = S * ∂T` (Weber's `∂(Δ * B) = Δ * ∂B`). -/
theorem plBoundary_joinSet_sphere {p n : ℕ} {S T : Set V} (hS : IsPLSphere p S)
    (hT : IsPLBallE n T) (hinj : IsJoinInj S T) :
    plBoundary (p + n + 1) (joinSet S T) = joinSet S (plBoundary n T) := by
  rw [joinSet_comm S T, joinSet_comm S, show p + n + 1 = n + (p + 1) by omega]
  exact (plBoundary_joinSet_ball hT hS hinj.symm).2

/-- **Joins with a sphere preserve proper ball pairs**: if `(T, A)` is a proper `(n, k)` ball
pair and `S * T` has unique join coordinates, `(S * T, S * A)` is a proper
`(p + n + 1, p + k + 1)` ball pair. -/
theorem IsProperBallPair.joinSet_sphere {p n k : ℕ} {S T A : Set V} (hS : IsPLSphere p S)
    (hTA : IsProperBallPair n k T A) (hinj : IsJoinInj S T) :
    IsProperBallPair (p + n + 1) (p + k + 1) (joinSet S T) (joinSet S A) := by
  obtain ⟨⟨hT, hA, hAT⟩, hbd⟩ := hTA
  have hinjA : IsJoinInj S A := hinj.mono subset_rfl hAT
  refine ⟨⟨IsPLSphere.joinInt_ball hS hT hinj, IsPLSphere.joinInt_ball hS hA hinjA,
    joinSet_mono subset_rfl hAT⟩, ?_⟩
  rw [plBoundary_joinSet_sphere hS hT hinj, plBoundary_joinSet_sphere hS hA hinjA,
    joinSet_comm S A, joinSet_comm S, joinSet_comm S,
    hinj.symm.inter_joinSet (TopComb.IsPLSphere.nonempty hS) hAT (plBoundary_subset n T), hbd]

end Boundary

/-- **Join ball pairs are standard in codimension `≥ 3`** (Zeeman's unknotting of ball pairs). -/
theorem IsProperBallPair.joinSet_sphere_std {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p n k : ℕ} {S T A : Set V} (hS : IsPLSphere p S)
    (hTA : IsProperBallPair n k T A) (hinj : IsJoinInj S T) (hk : k + 3 ≤ n) :
    IsStdBallPair (p + n + 1) (p + k + 1) (joinSet S T) (joinSet S A) :=
  MW.unknotBallStmt_all' (p + k + 1) (p + n + 1) (by omega) V _ _
    (IsProperBallPair.joinSet_sphere hS hTA hinj)

namespace TubeFrame

variable {d : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → Fin d → ℝ} {m : ℕ}
  (Φ : TubeFrame a m)

/-- **`∂Δ_λ * A` has unique join coordinates** for every subset `A` of the link sphere: the
transversal part `t ω(z)` of `(1 - t) x + t z` determines `t` (its norm is `t δ`) and then `z`. -/
theorem isJoinInj_base {lam δ : ℝ} (hδ : 0 < δ) {A : Set (Fin d → ℝ)} (hA : A ⊆ Φ.link δ) :
    IsJoinInj (Φ.base lam) A := by
  rintro _ ⟨x, hx, z, hz, t, ht, rfl⟩ _ ⟨x', hx', z', hz', t', ht', rfl⟩ he
  rw [joinSum_joinPt, joinSum_joinPt] at he
  have hω : t • Φ.ω z = t' • Φ.ω z' := by
    have h := congrArg Φ.ω he
    rwa [Convex.combo_affine_apply (by ring), Convex.combo_affine_apply (by ring), hx.1, hx'.1,
      smul_zero, smul_zero, zero_add, zero_add] at h
  have htt : t = t' := by
    have h := congrArg norm hω
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg ht'.1, (hA hz).2,
      (hA hz').2] at h
    exact mul_right_cancel₀ hδ.ne' h
  subst htt
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [sub_zero, one_smul, zero_smul, add_zero] at he
    simp [TopComb.joinPt, he]
  · have hzz : z = z' := Φ.eq_of_coords _ _ (fun i => by rw [(hA hz).1 i, (hA hz').1 i])
      (smul_right_injective _ ht0 hω)
    subst hzz
    have h1 : (1 - t) • x = (1 - t) • x' := add_right_cancel he
    simp only [TopComb.joinPt, h1]

end TubeFrame

end TopComb.HW
