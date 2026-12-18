module

public import TopComb.Cohomology.Grassmann.ExactHeight
public import TopComb.Cohomology.Grassmann.FlagPlane

public section

/-!
# Rank and corank monotonicity for orientation heights

An ambient linear injection induces an equivariant map of orientation covers.
Orthogonal complementation exchanges rank and corank, giving monotonicity in
both parameters and extending the rank-two lower bound.
-/

noncomputable section
namespace TopComb.Geometry

open TauCeti Topology
open scoped MatrixGroups

/-- The height of the orientation cover of `Grᵣ(ℝᴺ)`. -/
abbrev grassmannOrientationHeight (r : ℕ+) (N : ℕ) : WithBot ℕ∞ :=
  letI := grassmannOrientationSigns r N
  Z2.ht (finiteOrientedGrassmannian r N)

variable {r s : ℕ+} {N M : ℕ}

/-- The height detects a single ordinary power, including the zeroth one. -/
theorem le_grassmannOrientationHeight_iff {d : ℕ} (hr : r.val ≤ N) :
    (d : WithBot ℕ∞) ≤ grassmannOrientationHeight r N ↔
      Height.mono (grassmannOrientationClass r N) d ≠ 0 := by
  let := grassmannOrientationSigns r N
  have hp := grassmann_orientation_principal r N
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian r N) := ⟨hp.continuous_const_smul⟩
  let := hp.isCancelSMul
  have hb := (finiteGrassmannian.nonempty_iff_le (𝕜 := ℝ)).mpr hr
  have ht : Nonempty (finiteOrientedGrassmannian r N) :=
    hb.map (fun V => (hp.surjective V).choose)
  rw [grassmannOrientationHeight, Z2.le_ht_iff, Z2.heightGE_iff_of_cover hp]
  constructor
  · rintro ⟨_, h⟩
    cases d with
    | zero => exact Height.one_ne_zero
    | succ j => exact h j (Nat.lt_succ_self _)
  · intro h
    refine ⟨ht, fun j hj hz => h ?_⟩
    have he : Height.mono (grassmannOrientationClass r N) (j+1) = 0 := hz
    apply Height.cupAction_injective
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Height.cupAction_mono, pow_add, ← Height.cupAction_mono, he,
      Height.cupAction_zero, zero_mul, Height.cupAction_zero]

section Map

variable (f : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ)) (hf : Function.Injective f)

private lemma frame_map_smul (A : GL (Fin r) ℝ) (x : finiteFullRankFrame ℝ r N) :
    finiteFullRankFrame.map f hf (A • x) = A • finiteFullRankFrame.map f hf x := by
  apply Subtype.ext
  funext i
  simp only [finiteFullRankFrame.coe_map, finiteFullRankFrame.coe_smul, Function.comp_apply,
    map_sum, map_smul]

private def orientedMapRep (r : ℕ+) :
    C(finiteOrthonormalFrame ℝ r N, finiteOrientedGrassmannian r M) :=
  ⟨fun x => finiteOrientedGrassmannian.orientedFrameSpan
      (finiteFullRankFrame.map f hf x.toFullRankFrame),
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      ((finiteFullRankFrame.continuous_map f hf f.continuous_of_finiteDimensional).comp
        finiteOrthonormalFrame.continuous_toFullRankFrame)⟩

private def spanQ (r : ℕ+) (N : ℕ) :
    C(finiteOrthonormalFrame ℝ r N, finiteOrientedGrassmannian r N) :=
  ⟨fun x => finiteOrientedGrassmannian.orientedFrameSpan x.toFullRankFrame,
    finiteOrientedGrassmannian.continuous_orientedFrameSpan.comp
      finiteOrthonormalFrame.continuous_toFullRankFrame⟩

private lemma spanQ_quotient : IsQuotientMap (spanQ r N) :=
  finiteOrientedGrassmannian.isQuotientMap_orientedFrameSpan_toFullRankFrame

private lemma orientedMapRep_proj (x : finiteOrthonormalFrame ℝ r N) :
    (orientedMapRep f hf r x).proj = finiteGrassmannian.map f hf (spanQ r N x).proj :=
  (finiteOrientedGrassmannian.proj_orientedFrameSpan (r := r) _).trans
    ((finiteGrassmannian.frameSpan_map _ _ _).trans (congrArg (finiteGrassmannian.map f hf)
      (finiteOrientedGrassmannian.proj_orientedFrameSpan (r := r) _).symm))

private lemma orientedMapRep_eq_iff (x y : finiteOrthonormalFrame ℝ r N)
    (h : (spanQ r N x).proj = (spanQ r N y).proj) :
    orientedMapRep f hf r x = orientedMapRep f hf r y ↔ spanQ r N x = spanQ r N y := by
  have he : finiteGrassmannian.frameSpan x.toFullRankFrame =
      finiteGrassmannian.frameSpan y.toFullRankFrame := by
    simpa only [spanQ, ContinuousMap.coe_mk, finiteOrientedGrassmannian.proj_orientedFrameSpan]
      using h
  obtain ⟨A, ha⟩ := finiteGrassmannian.frameSpan_eq_frameSpan_iff.mp he
  dsimp only [orientedMapRep, spanQ, ContinuousMap.coe_mk]
  rw [← ha, frame_map_smul, eq_comm,
    finiteOrientedGrassmannian.orientedFrameSpan_smul_eq_iff, eq_comm (a := _)
      (b := finiteOrientedGrassmannian.orientedFrameSpan (r := r) (A • x.toFullRankFrame)),
    finiteOrientedGrassmannian.orientedFrameSpan_smul_eq_iff]

private lemma orientedMapRep_factors (r : ℕ+) :
    Function.FactorsThrough (orientedMapRep f hf r) (spanQ r N) := by
  intro x y h
  exact (orientedMapRep_eq_iff f hf x y (congrArg VectorBundleOrientationCover.proj h)).mpr h

/-- An ambient linear injection carries oriented planes to oriented image planes. -/
def orientedPlaneMap (r : ℕ+) : C(finiteOrientedGrassmannian r N,
    finiteOrientedGrassmannian r M) :=
  spanQ_quotient.lift _ (orientedMapRep_factors f hf r)

private lemma orientedPlaneMap_spanQ (x : finiteOrthonormalFrame ℝ r N) :
    orientedPlaneMap f hf r (spanQ r N x) = orientedMapRep f hf r x :=
  DFunLike.congr_fun (spanQ_quotient.lift_comp _ (orientedMapRep_factors f hf r)) x

theorem orientedPlaneMap_proj (x : finiteOrientedGrassmannian r N) :
    (orientedPlaneMap f hf r x).proj = finiteGrassmannian.map f hf x.proj := by
  obtain ⟨x, rfl⟩ := spanQ_quotient.surjective x
  rw [orientedPlaneMap_spanQ, orientedMapRep_proj]

theorem orientedPlaneMap_deck (x : finiteOrientedGrassmannian r N) :
    orientedPlaneMap f hf r (VectorBundleOrientationCover.deck x) =
      VectorBundleOrientationCover.deck (orientedPlaneMap f hf r x) := by
  have he : (orientedPlaneMap f hf r (VectorBundleOrientationCover.deck x)).proj =
      (orientedPlaneMap f hf r x).proj := by
    rw [orientedPlaneMap_proj, orientedPlaneMap_proj, VectorBundleOrientationCover.proj_deck]
  refine (VectorBundleOrientationCover.eq_or_eq_deck (by simp) he).resolve_left ?_
  obtain ⟨y, hy⟩ := spanQ_quotient.surjective (VectorBundleOrientationCover.deck x)
  have hp := VectorBundleOrientationCover.proj_deck x
  have hn := VectorBundleOrientationCover.deck_ne_self x
  rw [← hy] at hp hn ⊢
  obtain ⟨z, rfl⟩ := spanQ_quotient.surjective x
  rw [orientedPlaneMap_spanQ, orientedPlaneMap_spanQ, orientedMapRep_eq_iff f hf y z hp]
  exact hn

include f hf in
/-- Monotonicity along ambient embeddings. -/
theorem grassmannOrientationHeight_le_of_injective (r : ℕ+) :
    grassmannOrientationHeight r N ≤ grassmannOrientationHeight r M := by
  let := grassmannOrientationSigns r N
  let := grassmannOrientationSigns r M
  have hN := grassmann_orientation_principal r N
  have hM := grassmann_orientation_principal r M
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian r N) := ⟨hN.continuous_const_smul⟩
  let _ : ContinuousConstSMul ℤˣ (finiteOrientedGrassmannian r M) := ⟨hM.continuous_const_smul⟩
  let := hN.isCancelSMul
  let := hM.isCancelSMul
  apply Z2.ht_le_of_equivariantMap
  exact ⟨orientedPlaneMap f hf r, fun g p => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [one_smul, one_smul]
    · exact orientedPlaneMap_deck f hf p⟩

end Map

/-- Increasing the ambient dimension increases the orientation height weakly. -/
theorem grassmannOrientationHeight_ambient (r : ℕ+) (h : N ≤ M) :
    grassmannOrientationHeight r N ≤ grassmannOrientationHeight r M :=
  grassmannOrientationHeight_le_of_injective
    (Function.ExtendByZero.linearMap ℝ ℝ (Fin.castLE h))
    (Function.extend_injective (Fin.castLE_injective h) 0) r

/-- The orientation height increases weakly with both rank and corank. -/
theorem grassmannOrientationHeight_mono (hr : r ≤ s) (hc : N - r.val ≤ M - s.val)
    (hs : s.val ≤ M) : grassmannOrientationHeight r N ≤ grassmannOrientationHeight s M := by
  change r.val ≤ s.val at hr
  by_cases h : s.val = M
  · subst M
    simp only [Nat.sub_self, Nat.le_zero] at hc
    apply (grassmannOrientationHeight_ambient r (show N ≤ r.val by omega)).trans
    exact le_of_eq ((grassmann_orientation_ht_fullRank r).trans
      (grassmann_orientation_ht_fullRank s).symm)
  let c : ℕ+ := ⟨M - s.val, by omega⟩
  have h1 : N ≤ r.val + c.val := by dsimp [c]; omega
  have h2 : r.val + c.val ≤ M := by dsimp [c]; omega
  have h3 : s.val + c.val = M := by dsimp [c]; omega
  calc
    grassmannOrientationHeight r N ≤ grassmannOrientationHeight r (r.val + c.val) :=
      grassmannOrientationHeight_ambient r h1
    _ = grassmannOrientationHeight c (r.val + c.val) := grassmann_orientation_ht_dual rfl
    _ ≤ grassmannOrientationHeight c M := grassmannOrientationHeight_ambient c h2
    _ = grassmannOrientationHeight s M := (grassmann_orientation_ht_dual h3).symm

/-- A binary lower bound from rank two. Either the rank or the corank can supply the
large coordinate block as long as both are at least two. -/
theorem grassmannOrientationHeight_lower (k : ℕ) (hr : 2 ≤ r.val) (hc : 2 ≤ N - r.val)
    (hk : 2^k ≤ max r.val (N - r.val) + 1) :
    ((2 * 2^k - 2 : ℕ) : WithBot ℕ∞) ≤ grassmannOrientationHeight r N := by
  have hlow (s : ℕ+) (hs : 2 ≤ s.val) (hN : s.val ≤ N) (h : 2^k ≤ N - s.val + 1) :
      ((2 * 2^k - 2 : ℕ) : WithBot ℕ∞) ≤ grassmannOrientationHeight s N := by
    let d := (N - s.val) + 2
    have hd : 2 ≤ d := by dsimp [d]; omega
    have he : (2 : ℕ+) ≤ s := hs
    refine le_trans ?_ (grassmannOrientationHeight_mono (r := 2) (N := d) he ?_ hN)
    · apply (le_grassmannOrientationHeight_iff hd).mpr
      exact mono_grassmannOrientationClass_two_ne_zero k d (by dsimp [d]; omega)
    · change d - 2 ≤ _
      exact Nat.sub_le_iff_le_add.mpr le_rfl
  rcases le_total r.val (N - r.val) with h | h
  · rw [max_eq_right h] at hk
    exact hlow r hr (by omega) hk
  · rw [max_eq_left h] at hk
    let s : ℕ+ := ⟨N - r.val, by omega⟩
    have he : r.val + s.val = N := by dsimp [s]; omega
    exact (hlow s hc (by omega) (by omega)).trans (grassmann_orientation_ht_dual he).symm.le

/-- The strongest binary bound obtained by varying the rank-two sub-Grassmannian. -/
theorem grassmannOrientationHeight_log_lower (hr : 2 ≤ r.val) (hc : 2 ≤ N - r.val) :
    ((2 * 2^(Nat.log 2 (max r.val (N - r.val) + 1)) - 2 : ℕ) : WithBot ℕ∞) ≤
      grassmannOrientationHeight r N :=
  grassmannOrientationHeight_lower _ hr hc (Nat.pow_log_le_self _ (by omega))

end TopComb.Geometry
