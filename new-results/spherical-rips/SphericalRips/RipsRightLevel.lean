import SphericalRips.RipsRightTrans
import SphericalRips.RipsPentAdm

/-!
# Leaving a rigid critical bound in the non-merging law spaces

Manuscript, Proposition `prop:right`: *let `ζ_n < t < t + δ < ζ_{n-1}` and suppose that no
stationary diameter lies in `(t, t + δ)`. Then `B_N(t) ↪ B_N(b)` is a homotopy equivalence for
every `N` and every `b ∈ (t, t + δ)`.* The manuscript proves this with Hardt's triviality theorem.
Here it is proved, without any semialgebraic input, for a **rigid** critical bound: an admissible
condition `C₀` such that the tuples failing `C₀` at the bound `t` are exactly the copies of a
rigid configuration `X` (`RigidModel`), no stationary configuration with property `C₀` has
diameter in `[t, t + δ)`, and the statement is for the non-merging law spaces `B'_N`.

* `exists_level_near`: by compactness, at closed bounds slightly above `t` every tuple failing
  `C₀` is within `δ` of a copy of `X`;
* `exists_pairData_right`: for every `N` there is `b_N > t` such that for `b ∈ (t, b_N]` the pairs
  `(E_N(t), A_N(t)) ↪ (E_N(b), A_N(b))` have equivariant homotopy-equivalence data: descent for
  the part with property `C₀`, the collapse onto `X` and a sandwich for the rest
  (module `RipsRightTrans`), glued over the open and closed condition `C₀`;
* `bLaw_right_rigid`: **the proposition**: `B'_N(t) ↪ B'_N(b)` is a homotopy equivalence for
  every `N` and `b ∈ (t, t + δ)` (pushout induction, then descent from `b_N` to `b` as in the
  manuscript).
-/

noncomputable section

open Finset Topology Filter Real
open scoped RealInnerProductSpace

namespace SphericalRips.Law

variable {m q N : ℕ} {αt : ℝ} {C₀ : Finset (Eu m) → Prop} {X : Fin q → Eu m}

/-! ## Compactness -/

theorem isCompact_bandTup (α : ℝ) : IsCompact (bandTup m (Fin N) α) := by
  refine (isCompact_univ_pi fun _ : Fin N => isCompact_sphere (0 : Eu m) 1).of_isClosed_subset
    (isClosed_bandTup α) fun x hx => ?_
  simp only [Set.mem_pi, Set.mem_univ, mem_sphere_iff_norm, sub_zero, forall_const]
  exact hx.1

/-- **Tuples failing `C₀` right of a rigid bound are near models.** -/
theorem exists_level_near (hM : RigidModel m q αt C₀ X) {αmax : ℝ} (hlt : αt < αmax)
    (hband : BandParam m αmax) (hadm : CAdm m N αmax C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ α₁, αt < α₁ ∧ α₁ ≤ αmax ∧ ∀ y ∈ bandTup m (Fin N) α₁, FullPosSpan y →
      ¬ C₀ (univ.image y) → NearModel X δ y := by
  set K := {x : Fin N → Eu m | x ∈ bandTup m (Fin N) αmax ∧ FullPosSpan x ∧
    ¬ C₀ (univ.image x)}
  have hK : IsClosed K := (cAdm_not C₀ hband hadm).cClosed
  set lev : ℕ → ℝ := fun k => αt + (αmax - αt) / (k + 1)
  have hlev_gt : ∀ k, αt < lev k := fun k => by
    simp only [lev]; have : 0 < (αmax - αt) / (k + 1) := by positivity
    linarith
  have hlev_le : ∀ k, lev k ≤ αmax := fun k => by
    simp only [lev]
    have : (αmax - αt) / (k + 1) ≤ αmax - αt :=
      div_le_self (by linarith) (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    linarith
  have hlev_anti : Antitone lev := fun k k' hkk' => by
    simp only [lev]
    have : (αmax - αt) / (k' + 1) ≤ (αmax - αt) / (k + 1) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
            linarith)
    linarith
  set V : ℕ → Set (Fin N → Eu m) := fun k => bandTup m (Fin N) (lev k) ∩ K
  have hVc : ∀ k, IsClosed (V k) := fun k => (isClosed_bandTup _).inter hK
  have hVk : ∀ k, IsCompact (V k) := fun k =>
    (isCompact_bandTup (lev k)).of_isClosed_subset (hVc k) Set.inter_subset_left
  have hanti : ∀ k k', k ≤ k' → V k' ⊆ V k := fun k k' h x hx =>
    ⟨bandTup_mono (hlev_anti h) hx.1, hx.2⟩
  have hdir : Directed (· ⊇ ·) V := fun i j =>
    ⟨max i j, hanti _ _ (le_max_left _ _), hanti _ _ (le_max_right _ _)⟩
  have hU : {x : Fin N → Eu m | NearModel X δ x} ∈ 𝓝ˢ (⋂ k, V k) := by
    refine (isOpen_nearModel δ).mem_nhdsSet.mpr fun y hy => ?_
    have hy' : ∀ k, y ∈ V k := Set.mem_iInter.mp hy
    have hyt : y ∈ bandTup m (Fin N) αt := by
      refine ⟨(hy' 0).1.1, fun i j hij => ?_⟩
      by_contra hc
      push Not at hc
      obtain ⟨k, hk⟩ := exists_nat_gt ((αmax - αt) / (-αt - ⟪y i, y j⟫))
      have hpos : 0 < -αt - ⟪y i, y j⟫ := by linarith
      have h1 := (hy' k).1.2 i j hij
      have h2 : (αmax - αt) / (k + 1) < -αt - ⟪y i, y j⟫ := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at hk
        nlinarith
      simp only [lev] at h1
      linarith
    obtain ⟨L, c, hc, hL⟩ := hM.classify y hyt (hy' 0).2.2.1 (hy' 0).2.2.2
    exact ⟨L, c, IsModel.nearAt hδ hc hL⟩
  obtain ⟨k, hk⟩ := exists_subset_nhds_of_isCompact' hdir hVk hVc hU
  refine ⟨lev k, hlev_gt k, hlev_le k, fun y hy hF hC => hk ⟨hy, ?_⟩⟩
  exact ⟨bandTup_mono (hlev_le k) hy, hF, hC⟩

/-! ## Pair data right of a rigid bound -/

section Right

variable {n : ℕ}

theorem neg_cos_le' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < π) : -cos a ≤ -cos b :=
  neg_cos_le_of_le ha.le hab hb.le

/-- **Pair data right of a rigid critical bound** for one number of labels. -/
theorem exists_pairData_right (hn : 1 ≤ n) {t b₂ : ℝ} (ht : zeta n < t) (htb : t < b₂)
    (hb₂ : b₂ < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop} {X : Fin q → Eu (n + 1)}
    (hM : RigidModel (n + 1) q (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b ≤ b₂ → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D ≤ b₂ → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D ≤ b₂ → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ b₁, t < b₁ ∧ b₁ < b₂ ∧ ∀ b, t < b → b ≤ b₁ → ∀ h : -cos t ≤ -cos b,
      Nonempty (PairData (n + 1) N (-cos t) (-cos b) (fun _ => True) h) := by
  have ht0 := pos_of_zeta_lt ht
  have hb₂π := lt_pi_of_lt_zeta hb₂
  have hαt : BandParam (n + 1) (-cos t) := bandParam_of_mem hn ht (htb.trans hb₂)
  have hα₂ : BandParam (n + 1) (-cos b₂) := bandParam_of_mem hn (ht.trans htb) hb₂
  have hlt : -cos t < -cos b₂ :=
    neg_lt_neg (cos_lt_cos_of_nonneg_of_le_pi ht0.le hb₂π.le htb)
  set η := min (1 / 4) ((-cos b₂ - -cos t) / 8) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : η ≤ (-cos b₂ - -cos t) / 8 := min_le_right _ _
  obtain ⟨δ, hR⟩ := exists_snapRad hM.spans N hη
  obtain ⟨α₁, hα₁gt, -, hnear⟩ := exists_level_near hM hlt hα₂ (hadm N b₂ htb.le le_rfl) hR.1
  set α₁' := min α₁ (-cos t + 4 * η)
  have hα₁' : -cos t < α₁' := lt_min hα₁gt (by linarith)
  have hev : ∀ᶠ b in 𝓝[>] t, -cos b < α₁' ∧ b < b₂ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    exact ((continuous_cos.neg.tendsto t).eventually (gt_mem_nhds hα₁')).and
      (gt_mem_nhds htb)
  obtain ⟨b₁, ⟨hb₁α, hb₁b₂⟩, hb₁t⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨b₁, hb₁t, hb₁b₂, fun b htb' hbb₁ h => ?_⟩
  have hbb₂ : b ≤ b₂ := hbb₁.trans hb₁b₂.le
  have hbπ : b < π := hbb₂.trans_lt hb₂π
  have hαb : BandParam (n + 1) (-cos b) :=
    bandParam_of_mem hn (ht.trans htb') (hbb₂.trans_lt hb₂)
  have hαbα : -cos b ≤ α₁' :=
    (neg_cos_le' (ht0.trans htb') hbb₁ (hb₁b₂.trans hb₂π)).trans hb₁α.le
  have h₂ : -cos b ≤ -cos b₂ := neg_cos_le' (ht0.trans htb') hbb₂ hb₂π
  have hadm₂ := hadm N b₂ htb.le le_rfl
  have H : SnapHyp (n + 1) q N (-cos t) (-cos b) (-cos b₂) δ η C₀ X :=
    { model := hM
      rad := hR
      eta := hη1
      room := by have := min_le_right α₁ (-cos t + 4 * η); linarith
      band₁ := hαb
      band₂ := hα₂
      adm₂ := hadm₂
      near := fun z => hnear _ (bandTup_mono (hαbα.trans (min_le_left _ _)) z.2.1)
        ((fullPosSpan_iff_exists_isBal (hαb.noSmall z.2.1 univ)).mpr ⟨_, z.2.2.2⟩) z.2.2.1 }
  obtain ⟨LJ⟩ := nonempty_labDescent (n := n) (N := N) (C := fun S => ¬ C₀ S)
    (ht0.trans htb') hbb₂ hb₂π hα₂ (cAdm_not C₀ hα₂ hadm₂)
    fun D h1 h2 hD => hst D (htb'.trans_le h1) h2 hD.stationaryDiam
  have J : PairData (n + 1) N (-cos b) (-cos b₂) (fun S => ¬ C₀ S) h₂ :=
    PairData.ofLabDescent LJ hαb hα₂
  obtain ⟨L1⟩ := nonempty_labDescent (n := n) (N := N) (C := C₀) ht0 htb'.le hbπ hαb
    (hadm N b htb'.le hbb₂) fun D h1 h2 => hstC N D h1 (h2.trans hbb₂)
  exact ⟨PairData.union hαt hαb (hadm N t le_rfl htb.le) (hadm N b htb'.le hbb₂)
    (PairData.ofLabDescent L1 hαt hαb) (pairDataSnap H hαt h h₂ J)⟩

/-- The same, uniformly for all numbers of labels up to `N`. -/
theorem exists_pairData_right_le (hn : 1 ≤ n) {t b₂ : ℝ} (ht : zeta n < t) (htb : t < b₂)
    (hb₂ : b₂ < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop} {X : Fin q → Eu (n + 1)}
    (hM : RigidModel (n + 1) q (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b ≤ b₂ → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D ≤ b₂ → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D ≤ b₂ → ¬ StationaryDiam n D) (N : ℕ) :
    ∃ b₁, t < b₁ ∧ b₁ < b₂ ∧ ∀ N' ≤ N, ∀ b, t < b → b ≤ b₁ → ∀ h : -cos t ≤ -cos b,
      Nonempty (PairData (n + 1) N' (-cos t) (-cos b) (fun _ => True) h) := by
  induction N with
  | zero =>
    obtain ⟨b₁, h1, h2, h3⟩ := exists_pairData_right hn ht htb hb₂ hM hadm hstC hst 0
    exact ⟨b₁, h1, h2, fun N' hN' => by rw [Nat.le_zero.mp hN']; exact h3⟩
  | succ N ih =>
    obtain ⟨b₁, h1, h2, h3⟩ := ih
    obtain ⟨b₁', h1', h2', h3'⟩ := exists_pairData_right hn ht htb hb₂ hM hadm hstC hst (N + 1)
    refine ⟨min b₁ b₁', lt_min h1 h1', (min_le_left _ _).trans_lt h2,
      fun N' hN' b hb hbb h => ?_⟩
    rcases Nat.le_succ_iff.mp hN' with hN' | rfl
    · exact h3 N' hN' b hb (hbb.trans (min_le_left _ _)) h
    · exact h3' b hb (hbb.trans (min_le_right _ _)) h

theorem BLaw.mono_comp {m N : ℕ} {α α' α'' : ℝ} {C : Finset (Eu m) → Prop} (h : α ≤ α')
    (h' : α' ≤ α'') :
    (BLaw.mono (m := m) (N := N) (C := C) h').comp (BLaw.mono h) = BLaw.mono (h.trans h') := by
  ext q
  induction q using BLaw.ind with
  | h z => rfl

/-- **Proposition `prop:right` at a rigid critical bound** (non-merging law spaces). Let
`ζ_n < t < t + ε < ζ_{n-1}`, let `C₀` be admissible at every closed bound in `[t, t + ε)` with no
stationary configuration with property `C₀` of diameter in `[t, t + ε)`, let the tuples failing
`C₀` at the bound `t` be exactly the copies of the rigid configuration `X` (`RigidModel`), and let
no stationary diameter lie in `(t, t + ε)`. Then `B'_N(t) ↪ B'_N(b)` is a homotopy equivalence
for every `N` and every `b ∈ (t, t + ε)`. -/
theorem bLaw_right_rigid (hn : 1 ≤ n) {t ε : ℝ} (ht : zeta n < t)
    (htε : t + ε < zeta (n - 1)) {C₀ : Finset (Eu (n + 1)) → Prop} {X : Fin q → Eu (n + 1)}
    (hM : RigidModel (n + 1) q (-cos t) C₀ X)
    (hadm : ∀ N b, t ≤ b → b < t + ε → CAdm (n + 1) N (-cos b) C₀)
    (hstC : ∀ N D, t ≤ D → D < t + ε → ¬ StationaryC n N C₀ D)
    (hst : ∀ D, t < D → D < t + ε → ¬ StationaryDiam n D) (N : ℕ) {b : ℝ} (htb : t < b)
    (hb : b < t + ε) :
    ∃ e : ContinuousMap.HomotopyEquiv (BLaw (n + 1) N (-cos t) fun _ => True)
      (BLaw (n + 1) N (-cos b) fun _ => True),
      e.toFun = BLaw.mono (neg_cos_le' (pos_of_zeta_lt ht) htb.le
        (lt_pi_of_lt_zeta (hb.trans htε))) := by
  have ht0 := pos_of_zeta_lt ht
  set b₂ := t + ε / 2
  have htb₂ : t < b₂ := by simp only [b₂]; linarith
  have hb₂ε : b₂ < t + ε := by simp only [b₂]; linarith
  obtain ⟨b₁, hb₁t, hb₁b₂, hD⟩ := exists_pairData_right_le hn ht htb₂ (hb₂ε.trans htε) hM
    (fun N b h1 h2 => hadm N b h1 (h2.trans_lt hb₂ε))
    (fun N D h1 h2 => hstC N D h1 (h2.trans_lt hb₂ε))
    (fun D h1 h2 => hst D h1 (h2.trans_lt hb₂ε)) N
  set c := min b₁ b
  have hct : t < c := lt_min hb₁t htb
  have hcb : c ≤ b := min_le_right _ _
  have hbπ : b < π := lt_pi_of_lt_zeta (hb.trans htε)
  have hαt : BandParam (n + 1) (-cos t) := bandParam_of_mem hn ht ((by linarith : t < t + ε).trans
    htε)
  have hαc : BandParam (n + 1) (-cos c) :=
    bandParam_of_mem hn (ht.trans hct) ((hcb.trans_lt hb).trans htε)
  have hαb : BandParam (n + 1) (-cos b) := bandParam_of_mem hn (ht.trans htb) (hb.trans htε)
  have h₁ : -cos t ≤ -cos c := neg_cos_le' ht0 hct.le (hcb.trans_lt hbπ)
  have h₂ : -cos c ≤ -cos b := neg_cos_le' (ht0.trans hct) hcb hbπ
  obtain ⟨e₁, he₁⟩ := exists_bLaw_homotopyEquiv_of_pairData hαt hαc h₁
    (fun _ _ _ _ => trivial) N (fun N' _ => cClosed_true _ hαt) (fun N' _ => cClosed_true _ hαc)
    fun N' hN' => hD N' hN' c hct (min_le_left _ _) h₁
  obtain ⟨e₂, he₂⟩ := bLaw_descent_true (n := n) (ht0.trans hct) hcb hbπ hαc hαb
    (fun D h1 h2 => hst D (hct.trans_le h1) (h2.trans_lt hb)) N
  refine ⟨e₁.trans e₂, ?_⟩
  change e₂.toFun.comp e₁.toFun = _
  rw [he₁, he₂, BLaw.mono_comp]

end Right

end SphericalRips.Law
