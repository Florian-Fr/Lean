module

public import ZeroSumRamsey.BoxSphere
public import TopComb.Kneser.UniformDefect
public import TopComb.Kneser.Product
public import TopComb.Kneser.CyclicSphere
public import TopComb.Spaces.JoinLift
public import TopComb.Prescribable.Complex

/-!
# Lemma 4.1 and Theorem 1.3

* `isCompact_boxCx`: the box complex is compact.
* `not_exists_boxMap_of_colorabilityDefect`: Lemma 4.1 without the hypothesis that `F` is upward
  closed, for actions of `ℤ/p` on `S^{m−2}` given by representations free away from `0`. The
  proof uses join coordinates in place of barycentric subdivisions. From `cd^p(F) ≥ m`, Lemma 4.5
  of arXiv:1710.09434 (`TopComb.tcdWitness_colorabilityDefect`) gives the complex
  `Σ = Cx.ofMissing F` on `N + 1` vertices and a map `Σ → ℝ^d` without `p` pairwise disjoint faces
  whose images meet, with `m + (p − 1)(d + 1) ≤ N + 1`; its test map is a nonvanishing
  equivariant map `Σ^{*p}_Δ → W_p^{⊕(d+1)}`. A box map `h : B(KG^p(F)) → U ∖ 0` gives the
  constraint `φ(x) = s(x) h(z(x)/s(x))` on `(Δ_N)^{*p}_Δ`, where `z(x)_{g,B} = min_{v ∈ B} x_g(v)`
  and `s(x) = ∑ z(x)`: `z(x)/s(x)` lies in the box complex since the parts of `x` are disjoint, and
  `φ(x) = 0` exactly when no part of `x` contains a member of `F`, that is, on `Σ^{*p}_Δ`. The
  pair (extended test map, `φ`) is a nonvanishing equivariant map from the `(N − 1)`-connected
  deleted join to a representation of dimension at most `N`, free away from `0`; this contradicts
  Dold's theorem.
* `lemma_4_1`: Lemma 4.1 as printed (for upward-closed `F`).
-/

@[expose] public section

noncomputable section

open Finset TopComb

namespace ZeroSumRamsey

/-! ## Compactness of the box complex -/

section Compact

variable {ι V : Type*} [Fintype ι] [Fintype V] [DecidableEq V]

theorem isClosed_boxCx (H : Set (Finset V)) : IsClosed (boxCx ι H) := by
  have hcoord : ∀ i v, Continuous fun x : ι → V → ℝ => x i v :=
    fun i v => (continuous_apply v).comp (continuous_apply i)
  have h1 : IsClosed {x : ι → V → ℝ | ∀ i v, 0 ≤ x i v} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun v =>
      isClosed_le continuous_const (hcoord i v)
  have h2 : IsClosed {x : ι → V → ℝ | ∑ i, ∑ v, x i v = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun v _ => hcoord i v)
      continuous_const
  have h3 : IsClosed {x : ι → V → ℝ | (∀ i, (supp (x i)).Nonempty) →
      ∀ a : ι → V, (∀ i, a i ∈ supp (x i)) → univ.image a ∈ H} := by
    refine isClosed_of_closure_subset fun x hx _ a ha => ?_
    let O : Set (ι → V → ℝ) := {y | ∀ i, y i (a i) ≠ 0}
    have hO : IsOpen O := by
      simp only [O, Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (hcoord i (a i)) continuous_const
    obtain ⟨y, hyO, hy⟩ := mem_closure_iff.mp hx O hO fun i => mem_supp.mp (ha i)
    exact hy (fun i => ⟨a i, mem_supp.mpr (hyO i)⟩) a fun i => mem_supp.mpr (hyO i)
  exact h1.inter (h2.inter h3)

/-- The box complex is compact. -/
theorem isCompact_boxCx (H : Set (Finset V)) : IsCompact (boxCx ι H) := by
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_boxCx H) ?_
  intro x hx i _ v _
  refine ⟨hx.1 i v, ?_⟩
  rw [← hx.2.1]
  exact (single_le_sum (fun v _ => hx.1 i v) (mem_univ v)).trans
    (single_le_sum (f := fun i => ∑ v, x i v) (fun i _ => sum_nonneg fun v _ => hx.1 i v)
      (mem_univ i))

end Compact

/-! ## The constraint given by a box-complex map -/

section Constraint

variable {p n N : ℕ} [hp : Fact p.Prime] {F : Set (Finset (Fin n))}

/-- A member of `F`, as a subset of the `N + 1 ≥ n` vertices. -/
def liftMember (hn : n ≤ N + 1) (B : F) : Finset (Fin (N + 1)) :=
  (B : Finset (Fin n)).map (Fin.castLEEmb hn)

theorem liftMember_nonempty (hn : n ≤ N + 1) (hF : ∅ ∉ F) (B : F) :
    (liftMember hn B).Nonempty := by
  rw [liftMember, map_nonempty, nonempty_iff_ne_empty]
  exact fun h => hF (h ▸ B.2)

variable (p) in
/-- The weights `z(x)_{g,B} = min_{v ∈ B} x_g(v)` of the box-complex point attached to a point `x`
of the deleted join `(Δ_N)^{*p}_Δ`; the parts of `x` are indexed by `Fin p ≃ ℤ/p`. -/
def boxWeights (hn : n ≤ N + 1) (hF : ∅ ∉ F) (x : Fin p → Fin (N + 1) → ℝ) :
    Multiplicative (ZMod p) → F → ℝ :=
  fun g B => (liftMember hn B).inf' (liftMember_nonempty hn hF B)
    (x (cyclicLabelEquiv hp.out.pos g))

theorem continuous_boxWeights (hn : n ≤ N + 1) (hF : ∅ ∉ F) :
    Continuous (boxWeights p hn hF) := by
  refine continuous_pi fun g => continuous_pi fun B => ?_
  exact Continuous.finset_inf'_apply _ fun v _ =>
    (continuous_apply v).comp (continuous_apply _)

theorem boxWeights_nonneg (hn : n ≤ N + 1) (hF : ∅ ∉ F) {x : Fin p → Fin (N + 1) → ℝ}
    (hx : ∀ i v, 0 ≤ x i v) (g : Multiplicative (ZMod p)) (B : F) :
    0 ≤ boxWeights p hn hF x g B :=
  le_inf' _ _ fun v _ => hx _ v

theorem boxWeights_pos_iff (hn : n ≤ N + 1) (hF : ∅ ∉ F) (x : Fin p → Fin (N + 1) → ℝ)
    (g : Multiplicative (ZMod p)) (B : F) :
    0 < boxWeights p hn hF x g B ↔ ∀ v ∈ liftMember hn B, 0 < x (cyclicLabelEquiv hp.out.pos g) v :=
  lt_inf'_iff _

theorem cyclicLabelPerm_symm_apply (g g' : Multiplicative (ZMod p)) :
    (cyclicLabelPerm hp.out.pos g).symm (cyclicLabelEquiv hp.out.pos g') =
      cyclicLabelEquiv hp.out.pos (g⁻¹ * g') := by
  apply (cyclicLabelPerm hp.out.pos g).injective
  rw [Equiv.apply_symm_apply, cyclicLabelPerm_apply, Equiv.symm_apply_apply, mul_inv_cancel_left]

theorem boxWeights_tupAct (hn : n ≤ N + 1) (hF : ∅ ∉ F) (g : Multiplicative (ZMod p))
    (x : Fin p → Fin (N + 1) → ℝ) :
    boxWeights p hn hF (tupAct (cyclicLabelPerm hp.out.pos g) x) =
      partShift g (boxWeights p hn hF x) := by
  funext g' B
  simp only [boxWeights, partShift_apply, tupAct_apply, cyclicLabelPerm_symm_apply]

/-- For `x` in the deleted join with `s(x) > 0`, the point `z(x)/s(x)` lies in the box complex of
`KG^p(F)`: the parts of `x` are disjoint, so the members chosen in different parts are disjoint. -/
theorem boxWeights_smul_mem_boxCx [Fintype F] (hn : n ≤ N + 1) (hF : ∅ ∉ F)
    {x : Fin p → Fin (N + 1) → ℝ} (hx : x ∈ J p N)
    (hs : 0 < ∑ g, ∑ B, boxWeights p hn hF x g B) :
    (∑ g, ∑ B, boxWeights p hn hF x g B)⁻¹ • boxWeights p hn hF x ∈
      boxCx (Multiplicative (ZMod p)) (kgHyperedges p F) := by
  set S := ∑ g, ∑ B, boxWeights p hn hF x g B with hS
  have hz0 := boxWeights_nonneg hn hF hx.1
  refine ⟨fun g B => mul_nonneg (inv_nonneg.mpr hs.le) (hz0 g B), ?_, fun _ a ha => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have hpos : ∀ g, ∀ v ∈ liftMember hn (a g), 0 < x (cyclicLabelEquiv hp.out.pos g) v := by
    intro g
    rw [← boxWeights_pos_iff hn hF]
    have h := mem_supp.mp (ha g)
    simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, inv_eq_zero, not_or] at h
    exact lt_of_le_of_ne (hz0 g (a g)) (Ne.symm h.2)
  have hdisj : ∀ g g', g ≠ g' → Disjoint ((a g : Finset (Fin n))) (a g') := by
    intro g g' hgg'
    refine disjoint_left.mpr fun u hu hu' => ?_
    have h1 := hpos g _ (mem_map_of_mem (Fin.castLEEmb hn) hu)
    have h2 := hpos g' _ (mem_map_of_mem (Fin.castLEEmb hn) hu')
    exact disjoint_left.mp (hx.2.2 _ _ ((cyclicLabelEquiv hp.out.pos).injective.ne hgg'))
      (mem_supp.mpr h1.ne') (mem_supp.mpr h2.ne')
  have hinj : Function.Injective a := by
    intro g g' hgg'
    by_contra hne
    have h := hdisj g g' hne
    rw [hgg', disjoint_self, bot_eq_empty] at h
    exact hF (h ▸ (a g').2)
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_multiplicative, ZMod.card]
  · intro A hA B hB hAB
    obtain ⟨g, -, rfl⟩ := mem_image.mp hA
    obtain ⟨g', -, rfl⟩ := mem_image.mp hB
    exact hdisj g g' fun h => hAB (h ▸ rfl)

/-- If all the weights vanish, no part of `x` contains a member of `F`: `x` lies in the deleted
join of the complex `Σ = Cx.ofMissing F`. -/
theorem mem_deletedJoin_of_boxWeights [Fintype F] (hn : n ≤ N + 1) (hF : ∅ ∉ F)
    {x : Fin p → Fin (N + 1) → ℝ} (hx : x ∈ J p N)
    (hs : ∑ g, ∑ B, boxWeights p hn hF x g B = 0) :
    x ∈ deletedJoin p (Cx.ofMissing (liftFamily hn F)) := by
  have hz0 := boxWeights_nonneg hn hF hx.1
  refine mem_deletedJoin.mpr ⟨hx, fun i hi => Cx.mem_ofMissing.mpr ⟨hi, fun τ hτ hsub => ?_⟩⟩
  obtain ⟨B, hB, rfl⟩ := (mem_liftFamily hn).mp hτ
  set g := (cyclicLabelEquiv hp.out.pos).symm i
  have hpos : 0 < boxWeights p hn hF x g ⟨B, hB⟩ := by
    rw [boxWeights_pos_iff]
    intro v hv
    have := mem_supp.mp (hsub hv)
    simp only [g, Equiv.apply_symm_apply]
    exact lt_of_le_of_ne (hx.1 i v) (Ne.symm this)
  have hle : boxWeights p hn hF x g ⟨B, hB⟩ ≤ ∑ g, ∑ B, boxWeights p hn hF x g B :=
    (single_le_sum (f := fun B => boxWeights p hn hF x g B) (fun B _ => hz0 g B)
      (mem_univ _)).trans
    (single_le_sum (f := fun g => ∑ B, boxWeights p hn hF x g B)
      (fun g _ => sum_nonneg fun B _ => hz0 g B) (mem_univ g))
  linarith

end Constraint

/-! ## Lemma 4.1 -/

section Lemma41

variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
/-- The cyclic shift of `W_p^{⊕c}` as a real representation of `ℤ/p`. -/
def wsubRep (c : ℕ) : Representation ℝ (Multiplicative (ZMod p)) (Wsub p c) where
  toFun g := (WsubPermutation (cyclicLabelPerm hp.out.pos g)).toLinearEquiv.toLinearMap
  map_one' := by
    ext y : 1
    simp [map_one]
  map_mul' g g' := by
    ext y : 1
    simp [map_mul]

theorem wsubRep_apply (c : ℕ) (g : Multiplicative (ZMod p)) (y : Wsub p c) :
    ((wsubRep p c g y : Wsub p c) : Fin p → Fin c → ℝ) = tupAct (cyclicLabelPerm hp.out.pos g) y :=
  rfl

/-- **Lemma 4.1**, without the hypothesis that `F` is upward closed, for actions of `ℤ/p` on
`S^{m−2}` given by real representations of dimension `m − 1` that are free away from `0`; a map
to `S(U)` is recorded as a map to `U ∖ 0`. -/
theorem not_exists_boxMap_of_colorabilityDefect {m n : ℕ} (hm : 2 ≤ m)
    {F : Set (Finset (Fin n))} [Fintype F] (hF : ∅ ∉ F)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (ρ : Representation ℝ (Multiplicative (ZMod p)) U)
    (hfree : ∀ g u, u ≠ 0 → ρ g u = u → g = 1) (hdim : Module.finrank ℝ U = m - 1)
    (hcd : m ≤ colorabilityDefect p F) :
    ¬ ∃ h : (Multiplicative (ZMod p) → F → ℝ) → U,
      ContinuousOn h (boxCx _ (kgHyperedges p F)) ∧
      (∀ x ∈ boxCx _ (kgHyperedges p F), h x ≠ 0) ∧
      ∀ g, ∀ x ∈ boxCx _ (kgHyperedges p F), h (partShift g x) = ρ g (h x) := by
  rintro ⟨h, hhc, hh0, hhe⟩
  have hp2 := hp.out.two_le
  have hp0 : 0 < p := hp.out.pos
  obtain ⟨N, d, hn, f, hw, hf, hno⟩ := (tcdWitness_colorabilityDefect hp2 hF).mono hcd
  set K := Cx.ofMissing (liftFamily hn F) with hK
  -- The test map of the map `Σ → ℝ^d` without `p`-fold coincidences.
  have hno' : NoCoincidence K (fun _ : Fin p => N) f := fun σ hσ hσK hm => hno σ hσK hσ.2 hm
  obtain ⟨T, hT⟩ := exists_srMap_SigmaK_of_PiK (by omega) K (isSrMap_testPi_PiK hf hno')
  -- The constraint `φ(x) = s(x) h(z(x)/s(x))`.
  let z := boxWeights p hn hF
  let s : (Fin p → Fin (N + 1) → ℝ) → ℝ := fun x => ∑ g, ∑ B, z x g B
  let φ : (Fin p → Fin (N + 1) → ℝ) → U := fun x =>
    if 0 < s x then s x • h ((s x)⁻¹ • z x) else 0
  have hsc : Continuous s := continuous_finsetSum _ fun g _ => continuous_finsetSum _ fun B _ =>
    (continuous_apply B).comp ((continuous_apply g).comp (continuous_boxWeights hn hF))
  have hs0 : ∀ x ∈ J p N, 0 ≤ s x := fun x hx =>
    sum_nonneg fun g _ => sum_nonneg fun B _ => boxWeights_nonneg hn hF hx.1 g B
  obtain ⟨C, hC⟩ := (isCompact_boxCx (ι := Multiplicative (ZMod p))
    (kgHyperedges p F)).exists_bound_of_continuousOn hhc
  have hφc : ContinuousOn φ (J p N) := by
    refine continuousOn_ite_pos_smul hsc.continuousOn hs0 ?_
      fun x hx hpos => hC _ (boxWeights_smul_mem_boxCx hn hF hx hpos)
    refine hhc.comp (((hsc.continuousOn (s := {x | x ∈ J p N ∧ 0 < s x})).inv₀
      fun x hx => hx.2.ne').smul
      (continuous_boxWeights hn hF).continuousOn) fun x hx => ?_
    exact boxWeights_smul_mem_boxCx hn hF hx.1 hx.2
  have hφ0 : ∀ x ∈ deletedJoin p (Cx.full N), φ x = 0 → x ∈ deletedJoin p K := by
    intro x hx h0
    have hxJ := (mem_deletedJoin.mp hx).1
    by_cases hpos : 0 < s x
    · exfalso
      have hy := boxWeights_smul_mem_boxCx hn hF hxJ hpos
      simp only [φ, ite_eq_left hpos] at h0
      exact smul_ne_zero hpos.ne' (hh0 _ hy) h0
    · exact mem_deletedJoin_of_boxWeights hn hF hxJ (le_antisymm (not_lt.mp hpos) (hs0 x hxJ))
  have hsT : ∀ (g : Multiplicative (ZMod p)) x,
      s (tupAct (cyclicLabelPerm hp0 g) x) = s x := by
    intro g x
    simp only [s, z, boxWeights_tupAct, partShift_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun _ => rfl
  have hφe : ∀ (g : Multiplicative (ZMod p)), ∀ x ∈ J p N,
      φ (tupAct (cyclicLabelPerm hp0 g) x) = ρ g (φ x) := by
    intro g x hx
    have hzT : (s x)⁻¹ • z (tupAct (cyclicLabelPerm hp0 g) x) = partShift g ((s x)⁻¹ • z x) := by
      simp only [z, boxWeights_tupAct]
      rfl
    by_cases hpos : 0 < s x
    · simp only [φ, hsT, ite_eq_left hpos, hzT, map_smul]
      rw [hhe g _ (boxWeights_smul_mem_boxCx hn hF hx hpos)]
    · simp only [φ, hsT, ite_eq_right hpos, map_zero]
  -- The extension of the test map, paired with the constraint.
  let E := Wsub p (d + 1)
  have : TietzeExtension.{0} E := TietzeExtension.of_homeo
    (ContinuousLinearEquiv.ofFinrankEq (show Module.finrank ℝ E =
      Module.finrank ℝ (Fin (Module.finrank ℝ E) → ℝ) by rw [Module.finrank_fin_fun])).toHomeomorph
  let ρE := (WsubPermutation (r := p) (c := d + 1)).comp (cyclicLabelPerm hp0)
  let prW : (Fin p → Fin (d + 1) → ℝ) → E := fun y => ⟨pr y, mem_Wsub.2 (pr_mem_W y)⟩
  have hprW : Continuous prW := continuous_pr.subtype_mk _
  obtain ⟨Fx, hFc, hFe, -, hFne⟩ := exists_deletedJoinMap_of_constraint (cyclicLabelPerm hp0) ρE
    (L := Cx.full N) φ hφ0 (prW ∘ T) (hprW.comp_continuousOn hT.continuousOn)
    (fun g x hx => Subtype.ext (by
      change pr (T (tupAct (cyclicLabelPerm hp0 g) x)) = tupAct (cyclicLabelPerm hp0 g) (pr (T x))
      rw [hT.equivariant _ hx, pr_tupAct]))
    (fun x hx h0 => (hT.mapsTo hx).2 (by
      have h1 := congrArg Subtype.val h0
      change pr (T x) = 0 at h1
      rwa [pr_of_mem_W (hT.mapsTo hx).1] at h1))
  -- Dold's theorem on the join `[p]^{*(N+1)}`.
  have hN : 1 ≤ N := by
    have : 1 ≤ (p - 1) * (d + 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  let _ : MulAction (Multiplicative (ZMod p)) (Fin p) :=
    MulAction.compHom (Fin p) (cyclicLabelPerm hp0)
  let _ := (joinCx p N).realizationMulAction (Multiplicative (ZMod p))
  have : ContinuousConstSMul (Multiplicative (ZMod p)) (joinCx p N).Realization :=
    (joinCx p N).continuousConstSMul_realization _
  have hconn : TopologicalSpace.IsNConnected (N - 1) (joinCx p N).Realization :=
    isConnBelow_succ_iff_isNConnected.mp (by
      rw [Nat.sub_add_cancel hN]
      exact isConnBelow_joinCx (by omega))
  let ρV := Representation.prod (wsubRep p (d + 1)) ρ
  have hfreeV : ∀ (g : Multiplicative (ZMod p)) (v : E × U), v ≠ 0 → ρV g v = v → g = 1 := by
    rintro g ⟨w, u⟩ hv hfix
    by_contra hg
    have hw0 : w = 0 := Subtype.ext (eq_zero_of_cyclic_fixed_W hp.out hg (mem_Wsub.1 w.2)
      (congrArg Subtype.val (congrArg Prod.fst hfix)))
    have hu0 : u = 0 := by
      by_contra hu
      exact hg (hfree g u hu (congrArg Prod.snd hfix))
    exact hv (by rw [hw0, hu0]; rfl)
  have hdimV : Module.finrank ℝ (E × U) ≤ N - 1 + 1 := by
    rw [Module.finrank_prod, finrank_Wsub (by omega), hdim]
    omega
  obtain ⟨t, ht⟩ := exists_eq_zero_of_freeRepresentation ρV hfreeV hdimV hconn
    (Φ := fun t => (Fx (joinToJ t), φ (joinToJ t)))
    ((hFc.comp continuous_joinToJ).prodMk (hφc.comp_continuous continuous_joinToJ joinToJ_mem_J))
    (fun g t => by
      have hgt := joinToJ_eq_tupAct g t (g • t)
        ((joinCx p N).realizationMulAction_smul_val g t)
      have hπ : MulAction.toPerm g = cyclicLabelPerm hp0 g := Equiv.ext fun _ => rfl
      rw [hπ] at hgt
      simp only [hgt]
      refine Prod.ext ?_ ?_
      · exact hFe g _
      · exact hφe g _ (joinToJ_mem_J t))
  exact hFne _ (mem_deletedJoin.mpr ⟨joinToJ_mem_J t, fun i hi => hi⟩) ht

/-- **Lemma 4.1.** Let `p` be a prime, `m ≥ 2`, and let `ℤ/p` act on `S^{m−2}` as the unit sphere
of a real `(m − 1)`-dimensional representation `U`, freely away from `0`. Let `F` be an upward
closed set system with `∅ ∉ F` and `cd^p(F) ≥ m`. Then there is no `ℤ/p`-equivariant map
`B(KG^p(F)) → S^{m−2}`; a map to `S(U)` is recorded as a map to `U ∖ 0`. Upward closure is not
used (`not_exists_boxMap_of_colorabilityDefect`). -/
theorem lemma_4_1 {m n : ℕ} (hm : 2 ≤ m) (F : Set (Finset (Fin n))) [Fintype F] (hF : ∅ ∉ F)
    (_hup : ∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    (ρ : Representation ℝ (Multiplicative (ZMod p)) U)
    (hfree : ∀ g u, u ≠ 0 → ρ g u = u → g = 1) (hdim : Module.finrank ℝ U = m - 1)
    (hcd : m ≤ colorabilityDefect p F) :
    ¬ ∃ h : (Multiplicative (ZMod p) → F → ℝ) → U,
      ContinuousOn h (boxCx _ (kgHyperedges p F)) ∧
      (∀ x ∈ boxCx _ (kgHyperedges p F), h x ≠ 0) ∧
      ∀ g, ∀ x ∈ boxCx _ (kgHyperedges p F), h (partShift g x) = ρ g (h x) :=
  not_exists_boxMap_of_colorabilityDefect hm hF ρ hfree hdim hcd

end Lemma41

/-! ## Theorem 1.3 -/

section Theorem13

/-- Theorem 1.3 for a prime `p`: Lemma 4.1 for `m = 2p − 1` and `U = ℂ^{p−1}` with the action of
the roots of unity, then Theorem 1.1 for `KG^p(F)`. -/
theorem theorem_1_3_prime {p m : ℕ} [hp : Fact p.Prime] (F : Set (Finset (Fin m))) (hF : ∅ ∉ F)
    (hcd : 2 * p - 1 ≤ colorabilityDefect p F) (c : F → ZMod p) :
    ∃ A : Fin p → F, Function.Injective A ∧
      (∀ i j, i ≠ j → Disjoint (A i : Finset (Fin m)) (A j)) ∧ ∑ i, c (A i) = 0 := by
  classical
  have hp2 := hp.out.two_le
  obtain ⟨e, he, hsum⟩ := theorem_1_1 (kgHyperedges p F) (fun e he => he.1) (by
    rintro ⟨f, hfc, hfs, hfe⟩
    refine not_exists_boxMap_of_colorabilityDefect (m := 2 * p - 1) (by omega) hF (rootRep p)
      rootRep_free (by rw [finrank_euclideanSpace_complex]; omega) hcd
      ⟨f, hfc, fun x hx h0 => ?_, hfe⟩
    have := hfs hx
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this) c
  let σ : e ≃ Fin p := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact he.1)
  refine ⟨fun i => σ.symm i, fun i j h => σ.symm.injective (Subtype.ext h), fun i j hij => ?_, ?_⟩
  · exact he.2 _ (σ.symm i).2 _ (σ.symm j).2 fun h => hij (σ.symm.injective (Subtype.ext h))
  · rw [← hsum, ← Finset.sum_coe_sort e]
    exact Equiv.sum_comp σ.symm (fun y : e => c y)

/-- Theorem 1.3 for integer-valued colorings: if `cd^n(F) ≥ 2n − 1`, then for every
`c : 2^[m] → ℤ` there are `n` pairwise disjoint members of `F` whose values have sum divisible
by `n`. Strong induction on `n`: the prime case is `theorem_1_3_prime`; for `n = p q` with `p`
prime, Kříž's estimate `TopComb.colorabilityDefect_mul_le` gives `cd^p(Γ) ≥ 2p − 1` for
`Γ = {E | cd^q_E(F) ≥ 2q − 1}`, the case `q` gives `q` disjoint members of `F` inside each
`E ∈ Γ` with sum divisible by `q`, and the case `p` for `Γ`, with the quotients as colors, gives
`p` disjoint sets `E`. -/
theorem exists_disjoint_dvd_sum {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ} (F : Set (Finset (Fin m))), ∅ ∉ F → 2 * n - 1 ≤ colorabilityDefect n F →
      ∀ c : Finset (Fin m) → ℤ, ∃ A : Fin n → Finset (Fin m), (∀ i, A i ∈ F) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧ (n : ℤ) ∣ ∑ i, c (A i) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro m F hF hcd c
  by_cases hprime : n.Prime
  · have : Fact n.Prime := ⟨hprime⟩
    obtain ⟨A, -, hAd, hA⟩ := theorem_1_3_prime F hF hcd fun B => (c B : ZMod n)
    refine ⟨fun i => A i, fun i => (A i).2, hAd, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    exact hA
  -- `n = p q` with `p` prime and `2 ≤ q < n`.
  set p := n.minFac with hp_def
  have hpp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hpq⟩ := Nat.minFac_dvd n
  have hp2 := hpp.two_le
  have hq2 : 2 ≤ q := by
    rcases Nat.lt_or_ge q 2 with h | h
    · interval_cases q
      · omega
      · rw [mul_one] at hpq
        exact absurd (hpq ▸ hpp) hprime
    · exact h
  have hqn : q < n := by
    rw [hpq]
    nlinarith
  have hpn : p < n := by
    rw [hpq]
    nlinarith
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
  -- The family `Γ` of ground sets with large restricted defect.
  let Γ : Set (Finset (Fin m)) := {E | 2 * (q' + 2) - 2 < colorabilityDefectOn (q' + 2) E F}
  have hΓ0 : ∅ ∉ Γ := by
    intro h
    have h₀ := colorabilityDefectOn_le_card (q' + 2) (∅ : Finset (Fin m)) F
    change 2 * (q' + 2) - 2 < colorabilityDefectOn (q' + 2) ∅ F at h
    simp only [card_empty] at h₀
    omega
  have hΓcd : 2 * p - 1 ≤ colorabilityDefect p Γ := by
    have hle := colorabilityDefect_mul_le (p := p) (q := q' + 2) (b := 2 * (q' + 2) - 2) hF
    rw [← hpq] at hle
    have h1 : p * (2 * (q' + 2) - 2) = 2 * (p * q') + 2 * p := by
      rw [show 2 * (q' + 2) - 2 = 2 * q' + 2 by omega]
      ring
    have h2 : n = p * q' + 2 * p := by rw [hpq]; ring
    change colorabilityDefect n F ≤ colorabilityDefect p Γ + p * (2 * (q' + 2) - 2) at hle
    omega
  -- Inside each `E ∈ Γ`, `q` disjoint members of `F` with sum divisible by `q`.
  have hloc : ∀ E ∈ Γ, ∃ D : Fin (q' + 2) → Finset (Fin m), (∀ j, D j ∈ F) ∧ (∀ j, D j ⊆ E) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ ((q' + 2 : ℕ) : ℤ) ∣ ∑ j, c (D j) := by
    intro E hE
    let emb := (E.orderEmbOfFin rfl).toEmbedding
    obtain ⟨B, hB, hBd, hBq⟩ := ih (q' + 2) hqn (by omega) (restrictFamily F E)
      (empty_not_mem_restrictFamily hF E)
      (by
        have hE' : 2 * (q' + 2) - 2 < colorabilityDefectOn (q' + 2) E F := hE
        rw [colorabilityDefect_restrictFamily hF E]
        omega)
      (fun σ => c (σ.map emb))
    exact ⟨fun j => (B j).map emb, hB, fun j => map_orderEmbOfFin_subset E (B j),
      fun i j hij => (disjoint_map emb).mpr (hBd i j hij), hBq⟩
  choose! D hDF hDE hDd hDq using hloc
  -- The case `p` for `Γ`, colored by the quotients.
  obtain ⟨A, hAΓ, hAd, hAp⟩ := ih p hpn hp2 Γ hΓ0 hΓcd
    (fun E => (∑ j, c (D E j)) / ((q' + 2 : ℕ) : ℤ))
  let Df : Fin (p * (q' + 2)) → Finset (Fin m) := fun x =>
    D (A (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
  have hDf : ∀ x y, x ≠ y → Disjoint (Df x) (Df y) := by
    intro x y hxy
    by_cases hi : (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1
    · have hj : (finProdFinEquiv.symm x).2 ≠ (finProdFinEquiv.symm y).2 := fun hj =>
        hxy (finProdFinEquiv.symm.injective (Prod.ext hi hj))
      have h := hDd _ (hAΓ (finProdFinEquiv.symm x).1) _ _ hj
      simpa only [Df, ← hi] using h
    · exact (hAd _ _ hi).mono (hDE _ (hAΓ _) _) (hDE _ (hAΓ _) _)
  have hsum : ∑ x, c (Df x) = ((q' + 2 : ℕ) : ℤ) *
      ∑ i, (∑ j, c (D (A i) j)) / ((q' + 2 : ℕ) : ℤ) := by
    rw [mul_sum]
    calc ∑ x, c (Df x) = ∑ z : Fin p × Fin (q' + 2), c (D (A z.1) z.2) :=
          finProdFinEquiv.symm.sum_comp (fun z : Fin p × Fin (q' + 2) => c (D (A z.1) z.2))
      _ = ∑ i, ∑ j, c (D (A i) j) := Fintype.sum_prod_type _
      _ = _ := sum_congr rfl fun i _ => (Int.mul_ediv_cancel' (hDq _ (hAΓ i))).symm
  rw [hpq]
  refine ⟨Df, fun x => hDF _ (hAΓ _) _, hDf, ?_⟩
  rw [hsum, Nat.cast_mul, mul_comm (p : ℤ)]
  exact mul_dvd_mul_left _ hAp

/-- **Theorem 1.3.** Let `n ≥ 2` and let `F` be a set system with `∅ ∉ F` and
`cd^n(F) ≥ 2n − 1`. Then every `ℤ/n`-coloring of `KG^n(F)` has a zero-sum hyperedge: `n` distinct,
pairwise disjoint members of `F` whose colors sum to `0`. -/
theorem theorem_1_3 {n m : ℕ} (hn : 2 ≤ n) (F : Set (Finset (Fin m))) (hF : ∅ ∉ F)
    (hcd : 2 * n - 1 ≤ colorabilityDefect n F) (c : F → ZMod n) :
    ∃ A : Fin n → F, Function.Injective A ∧
      (∀ i j, i ≠ j → Disjoint (A i : Finset (Fin m)) (A j)) ∧ ∑ i, c (A i) = 0 := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A, hAF, hAd, hAn⟩ := exists_disjoint_dvd_sum hn F hF hcd
    fun σ => if h : σ ∈ F then ((c ⟨σ, h⟩).val : ℤ) else 0
  refine ⟨fun i => ⟨A i, hAF i⟩, fun i j h => ?_, hAd, ?_⟩
  · by_contra hij
    have hd := hAd i j hij
    rw [show A i = A j from congrArg Subtype.val h, disjoint_self, bot_eq_empty] at hd
    exact hF (hd ▸ hAF j)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum] at hAn
    rw [← hAn]
    refine sum_congr rfl fun i _ => ?_
    simp [hAF i]

/-- The zero-sum matchings after Theorem 1.3: for `k ≥ 1` and `m ≥ n(k + 1) − 1`, every
`ℤ/n`-coloring of the `k`-element subsets of `[m]` has `n` pairwise disjoint `k`-sets whose colors
sum to `0`, since `cd^n` of the `k`-sets is `m − n(k − 1) ≥ 2n − 1`. -/
theorem theorem_1_3_matching {n k m : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hm : n * (k + 1) - 1 ≤ m)
    (c : {s : Finset (Fin m) // s.card = k} → ZMod n) :
    ∃ A : Fin n → {s : Finset (Fin m) // s.card = k}, Function.Injective A ∧
      (∀ i j, i ≠ j → Disjoint (A i : Finset (Fin m)) (A j)) ∧ ∑ i, c (A i) = 0 := by
  have hF : ∅ ∉ kSets m k := by
    rw [mem_kSets, card_empty]
    omega
  refine theorem_1_3 hn (kSets m k) hF ?_ c
  rw [colorabilityDefect_kSets n m hk]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 : n * (k' + 1 + 1) = n * k' + 2 * n := by ring
  have h2 : n * (k' + 1 - 1) = n * k' := by rw [Nat.add_sub_cancel]
  omega

/-- The Erdős–Ginzburg–Ziv theorem, recovered from the zero-sum matchings with `k = 1`. -/
theorem theorem_1_3_egz {n : ℕ} (hn : 2 ≤ n) (a : Fin (2 * n - 1) → ZMod n) :
    ∃ s : Finset (Fin (2 * n - 1)), s.card = n ∧ ∑ i ∈ s, a i = 0 := by
  classical
  have hone : ∀ t : {s : Finset (Fin (2 * n - 1)) // s.card = 1},
      ∃ i, (t : Finset (Fin (2 * n - 1))) = {i} :=
    fun t => card_eq_one.mp t.2
  choose pt hpt using hone
  obtain ⟨A, hAinj, hAd, hA⟩ := theorem_1_3_matching (k := 1) hn le_rfl (by omega)
    fun t => a (pt t)
  have hptinj : Function.Injective fun i => pt (A i) := by
    intro i j h
    by_contra hij
    have hd := hAd i j hij
    rw [hpt (A i), hpt (A j), disjoint_singleton] at hd
    exact hd h
  refine ⟨univ.image fun i => pt (A i), ?_, ?_⟩
  · rw [card_image_of_injective _ hptinj, card_univ, Fintype.card_fin]
  · rw [sum_image fun i _ j _ h => hptinj h]
    exact hA

end Theorem13

end ZeroSumRamsey
