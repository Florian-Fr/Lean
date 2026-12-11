module

public import TopComb.MW.LML.FixedHandleTranslation
public import TopComb.MW.LML.FixedHandleGauge

@[expose] public section

/-! # Recognizing a closed half of the fixed-sheet neighborhood -/

noncomputable section
open Set Metric Filter Topology TauCeti

namespace TopComb.MW.LinearFrame.LML
local notation "V" => fun n : ℕ => Fin n → ℝ
variable {n : ℕ} {f ψ : V n → ℝ}

private theorem translated_threshold {a b w ε : ℝ} (he : 0 < ε) (hw : w ∈ Icc 0 1)
    (h : |a-b| ≤ ε → w=1) : (a+ε*w ≤ b+ε ↔ a ≤ b) ∧ (a+ε*w = b+ε ↔ a=b) := by
  by_cases small : |a-b| ≤ ε
  · simp [h small]
  have hlow := mul_nonneg he.le hw.1
  have hup := mul_le_of_le_one_right he.le hw.2
  rcases lt_or_ge a b with lt|ge
  · rw [abs_of_nonpos (sub_nonpos.2 lt.le)] at small
    exact ⟨iff_of_true (by linarith) lt.le,iff_of_false (by linarith) lt.ne⟩
  · rw [abs_of_nonneg (sub_nonneg.2 ge)] at small
    exact ⟨iff_of_false (by linarith) (by linarith),iff_of_false (by linarith) (by linarith)⟩

/-- The shifted half is an ordinary ambient neighborhood of the clipped
collapsible spine. A small translation identifies it with the exact half,
including its entire boundary. -/
theorem eventually_relativeHandleHalf {m : ℕ} {M S O : Set (V n)} {μ : V n → ℝ}
    (hM : IsPLManifold m M) (sub : M ⊆ Cube n) (mask : ∀ z ∈ Cube n, z∈M ↔ μ z=0)
    (hψ : IsNbhdFn M S ψ) (inside : S ⊆ M) (interiorS : ∀ x∈S, IsPLInteriorPoint m M x)
    (hf : TauCeti.IsPLOn f M) (t : ℝ)
    (col : ∃ p ∈ S ∩ {z | f z ≤ t}, Collapses (S ∩ {z | f z ≤ t}) {p})
    (H : HandleMotion f (fun z => (ψ z,μ z))) (op : IsOpen O) (cover : S ∩ {z | f z=t} ⊆ O)
    (unit : ∀ z ∈ O, H.weight z=1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let N := {z ∈ M | ψ z ≤ ε}
      let B := N ∩ {z | f z ≤ t}
      IsPLBallE m B ∧ ∀ z ∈ B, z ∈ plBoundary m B ↔ ψ z=ε ∨ f z=t := by
  let χ (z : V n) := max (ψ z) (f z-t)
  let Z := S ∩ {z | f z ≤ t}
  have hc := isPLBall_closedBall m
  have hg := Cap.isPLOn_sub hf (Cap.isPLOn_const t _)
  have χpl : TauCeti.IsPLOn χ M := isPLOn_max hψ.1 hg
  have χnn (z) (hz : z ∈ M) : 0 ≤ χ z := (hψ.2.1 z hz).trans (le_max_left _ _)
  have ze (z) (hz : z ∈ M) : χ z=0 ↔ z ∈ Z := by
    change max (ψ z) (f z-t)=0 ↔ z∈S ∧ f z≤t
    rw [← hψ.2.2 z hz]
    constructor
    · intro h
      have a := max_le_iff.1 h.le
      exact ⟨le_antisymm a.1 (hψ.2.1 z hz),sub_nonpos.1 a.2⟩
    · rintro ⟨a,b⟩
      rw [a,max_eq_left (sub_nonpos.2 b)]
  have ball := collapsibleSublevelBall supportedC2Stmt hM col (inter_subset_left.trans inside)
    (fun z hz => interiorS z hz.1) (χpl.isPiecewiseAffineOn_of_isCompact_of_finiteDimensional hM.1.isCompact) χnn ze
  let ρ (z : V n) := max (ψ z) |f z-t|
  have ρc : ContinuousOn ρ M := (isPLOn_max hψ.1 ((isPLOn_abs univ).comp hg (mapsTo_univ _ _))).continuousOn
  have close := eventually_sublevel_subset hM.1.isCompact ρc (fun z hz =>
    (hψ.2.1 z hz).trans (le_max_left _ _)) op (fun z hz e => cover (by
      have u := max_le_iff.1 e.le
      exact ⟨(hψ.2.2 z hz).1 (le_antisymm u.1 (hψ.2.1 z hz)),sub_eq_zero.1 (abs_nonpos_iff.1 u.2)⟩))
  obtain ⟨δ,hδ,trans⟩ := H.exists_translation
  filter_upwards [ball,close,Ioo_mem_nhdsGT (lt_min hδ H.pos)] with ε hb hnear hε
  let N := {z ∈ M | ψ z ≤ ε}
  let B := N ∩ {z | f z ≤ t}
  let C := {z ∈ M | χ z ≤ ε}
  obtain ⟨U,ev⟩ := trans ε ((abs_of_pos hε.1).symm ▸ hε.2.trans_le (min_le_left _ _))
  have sh (x : Cube n) : f (U.toHomeomorph x) = f x+ε*H.weight x ∧ ψ (U.toHomeomorph x)=ψ x ∧
      μ (U.toHomeomorph x)=μ x := by
    rw [ev]
    have r := H.shift _ ((abs_of_pos hε.1).symm ▸ hε.2.trans_le (min_le_right _ _)) x
    exact ⟨r.1,congrArg Prod.fst r.2,congrArg Prod.snd r.2⟩
  have compare (x : Cube n) (hm : x.val∈M) (h : ψ x ≤ ε) := translated_threshold (a:=f x) (b:=t) hε.1 (H.unit x)
    (fun small => unit _ (hnear ⟨hm,max_le h small⟩))
  have maps : U.MapsPair B C := by
    intro x
    change (U.toHomeomorph x).val ∈ M ∧ max (ψ _) (f _-t) ≤ ε ↔ (x.val ∈ M ∧ ψ x≤ε) ∧ f x≤t
    have mx : (U.toHomeomorph x).val∈M ↔ x.val∈M := by rw [mask _ (U.toHomeomorph x).2,mask _ x.2,(sh x).2.2]
    rw [mx,max_le_iff,(sh x).2.1,(sh x).1,and_assoc]
    exact and_congr_right fun hm => and_congr_right fun h => (by constructor <;> intro le <;> linarith :
      f x+ε*H.weight x-t≤ε ↔ f x+ε*H.weight x≤t+ε).trans (compare x hm h).1
  let R := U.restrictPair (show B ⊆ Cube n from fun _ h => sub h.1.1) (show C ⊆ Cube n from fun _ h => sub h.1) maps
  have rv (z : B) : (R.toHomeomorph z : V n) = U.toHomeomorph ⟨z,sub z.2.1.1⟩ := PLEquiv.restrictPair_apply _ _ _ _ _
  obtain ⟨g,gpl,gi,gim,gb⟩ := hb
  let E := PLEquiv.ofInjOn' hc.isCompactPolyhedron' gpl.isPLOn gi gim
  have cball : IsPLBallE m C := hc.of_plEquiv E
  have cbd (w) (hw : w∈C) : w∈plBoundary m C ↔ χ w=ε := by
    obtain ⟨x,hx,rfl⟩ := gim.ge hw
    have eg (x : Cube m) : (E.toHomeomorph x : V n)=g x := PLEquiv.ofInjOn'_apply _ _ _ _ x
    rw [← eg ⟨x,hx⟩,E.image_plBoundary hc,plBoundary_closedBall,eg]
    exact (gb x hx).symm
  have bball := cball.of_plEquiv R.symm
  refine ⟨bball,fun z hz => ?_⟩
  let x : B := ⟨z,hz⟩
  let u : Cube n := ⟨z,sub hz.1.1⟩
  change x.val∈plBoundary m B ↔ _
  rw [← R.image_plBoundary bball x,cbd _ (R.toHomeomorph x).2,rv]
  change max (ψ (U.toHomeomorph u)) (f (U.toHomeomorph u)-t)=ε ↔ _
  rw [(sh u).1,(sh u).2.1]
  have bound := (compare u hz.1.1 hz.1.2).1.2 hz.2
  have eq := (compare u hz.1.1 hz.1.2).2
  have maxed : max (ψ u) (f u+ε*H.weight u-t)=ε ↔ ψ u=ε ∨ f u+ε*H.weight u=t+ε := by
    rw [max_eq_iff]
    constructor
    · rintro (⟨a,_⟩|⟨a,_⟩)
      · exact Or.inl a
      · exact Or.inr (by linarith)
    · rintro (a|a)
      · exact Or.inl ⟨a,by linarith⟩
      · have b : f u+ε*H.weight u-t=ε := by linarith
        exact Or.inr ⟨b,b.symm ▸ (show ψ u ≤ ε from hz.1.2)⟩
  exact maxed.trans (or_congr_right eq)

/-- The first angular cut uses the original fixed-sheet cube as its carrier. -/
theorem eventually_fixedHandleHalf {S O : Set (V n)} (hψ : IsNbhdFn (Cube n) S ψ)
    (inside : S ⊆ ball 0 1) (hf : TauCeti.IsPLOn f (Cube n)) (t : ℝ)
    (col : ∃ p ∈ S ∩ {z | f z ≤ t}, Collapses (S ∩ {z | f z ≤ t}) {p})
    (H : HandleMotion f ψ) (op : IsOpen O) (cover : S ∩ {z | f z=t} ⊆ O)
    (unit : ∀ z ∈ O, H.weight z=1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      let N := {z ∈ Cube n | ψ z ≤ ε}
      let B := N ∩ {z | f z ≤ t}
      IsPLBallE n B ∧ ∀ z ∈ B, z ∈ plBoundary n B ↔ ψ z=ε ∨ f z=t := by
  have hc := isPLBall_closedBall n
  have ints (z) (hz : z∈S) : IsPLInteriorPoint n (Cube n) z := by
    refine ⟨Cube n,subset_rfl,hc,self_mem_nhdsWithin,?_⟩
    rw [plBoundary_closedBall,mem_sphere_zero_iff_norm]
    exact (mem_ball_zero_iff.1 (inside hz)).ne
  exact eventually_relativeHandleHalf (μ:=fun _ => 0) hc.isPLManifold subset_rfl (fun _ hz => iff_of_true hz rfl)
    hψ (inside.trans ball_subset_closedBall) ints hf t col (H.mapGauge (fun a => (a,(0:ℝ)))) op cover unit

end TopComb.MW.LinearFrame.LML
