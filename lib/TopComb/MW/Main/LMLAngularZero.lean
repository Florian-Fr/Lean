module

public import TopComb.MW.Main.LMLAngularFixedChart
public import TopComb.MW.Main.LMLSplitMarkedPair

@[expose] public section

/-!
# The last angular cut on an arbitrary wall

At angular dimension zero, an interior height separates the two marked disks.
Each disk is proper in its half and disjoint from the common wall. The
two-disk extension therefore applies inside the final wall of an iterated cut.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti TopComb.MW.LML

local notation "V" => fun n : ℕ => Fin n → ℝ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {q a β : ℕ} {r t : ℝ} {B : Set E} {ψ : E → ℝ} {f : V 1 × V q → E}

/-- A coordinate cut between the two poles gives an actual two-disk division
on a ball of any intrinsic dimension, including a wall of an earlier cut. -/
theorem IsProperRibbon.angularZeroDivision (hf : IsProperRibbon 0 q (a+1) r B f)
    (hr : 0 < r) (ht : t ∈ Ioo (-1) 1) (G : LevelCutGeometry a B ψ t)
    (height : ∀ z ∈ ribbonDomain 0 q r, ψ (f z) = angularHeight 0 z.1) :
    Nonempty (DividedRibbon (a+1) q r B f) := by
  let H (b : Bool) := cutSide B ψ t (!b)
  let parameter (b : Bool) := (ContinuousAffineMap.const ℝ (V q) (ZeroSphere.pole b)).prod
    (r • ContinuousAffineMap.id ℝ (V q))
  let D (b : Bool) := (f ∘ parameter b) '' Cube q
  have par (b : Bool) : MapsTo (parameter b) (Cube q) (ribbonDomain 0 q r) := by
    intro y hy
    refine ⟨ZeroSphere.pole_mem b,mem_closedBall_zero_iff.2 ?_⟩
    change ‖r • y‖ ≤ r
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hr.le
  let e (b : Bool) : PLEquiv (Cube q) (D b) := PLEquiv.ofInjOn' (isCell_cube q).isCompactPolyhedron
    (hf.pl.isPLOn.comp (isPLOn_continuousAffineMap (parameter b) _) (par b)) (fun _ hx _ hy eq =>
      smul_right_injective (V q) hr.ne' (congrArg (fun z : V 1 × V q => z.2) (hf.inj (par b hx) (par b hy) eq))) rfl
  have ev (b : Bool) (y : Cube q) : ((e b).toHomeomorph y : E) = f (ZeroSphere.pole b,r • y.val) :=
    (show ((e b).toHomeomorph y : E) = (f ∘ parameter b) y from PLEquiv.ofInjOn'_apply _ _ _ _ y)
  have hD (b : Bool) {z} (hz : z ∈ D b) : z ∈ B ∧ ψ z = (if b then 1 else -1) := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact ⟨hf.mapsTo (par b hy),height _ (par b hy)⟩
  have incl (b : Bool) : D b ⊆ H b := by
    intro z hz
    obtain ⟨hm,he⟩ := hD b hz
    refine ⟨hm,?_⟩
    cases b
    · exact he ▸ ht.1.le
    · exact he ▸ ht.2.le
  have sep (b : Bool) {z} (hz : z ∈ D b) : ψ z ≠ t := by
    rw [(hD b hz).2]
    cases b
    · exact ht.1.ne
    · exact ht.2.ne'
  have pairs (b : Bool) : IsProperBallPair (a+1) q (H b) (D b) := by
    refine ⟨⟨G.side_ball _,(isPLBall_closedBall _).of_plEquiv (e b),incl b⟩,?_⟩
    ext z
    by_cases hz : z ∈ D b
    · obtain ⟨y,he⟩ := (e b).toHomeomorph.surjective ⟨z,hz⟩
      have eq : ((e b).toHomeomorph y : E) = z := congrArg Subtype.val he
      have hb : f (ZeroSphere.pole b,r • y.val) ∈ plBoundary (a+1) B ↔ ‖r • y.val‖ = r :=
        hf.boundary (ZeroSphere.pole b,r • y.val) (par b y.2)
      rw [mem_inter_iff,and_iff_right hz,G.boundary (!b) z (incl b hz),or_iff_left (sep b hz),← eq,
        (e b).image_plBoundary (isPLBall_closedBall _),plBoundary_closedBall,ev,hb,
        norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm]
      constructor <;> intro h <;> nlinarith
    · exact iff_of_false (fun h => hz h.1) (fun h => hz (plBoundary_subset _ _ h))
  have cut : H false ∩ H true = cutLevel B ψ t := by
    ext z
    exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.1,h.2.ge⟩⟩
  refine ⟨⟨H,D,e,?_,pairs,by simpa only [cut,Nat.add_one_sub_one] using G.face_ball,?_,?_,ev⟩⟩
  · ext z
    exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),fun hz =>
      (le_total (ψ z) t).elim (fun h => Or.inl ⟨hz,h⟩) (fun h => Or.inr ⟨hz,h⟩)⟩
  · intro b z hz
    have hm : z ∈ H b := by cases b <;> first | exact hz.1 | exact hz.2
    exact (G.boundary (!b) _ hm).2 (Or.inr (cut.le hz).2)
  · exact fun b => disjoint_left.2 fun _ hz hd => sep b hd (cut.le hz).2

/-- The terminal chart realizes both whole disk parametrizations inside the
specified ambient ball. No surgery datum on that wall is needed. -/
theorem exists_zeroBoxExtension (hd : 1+(q+β) = a+1) (hr : 0 < r) (ht : t ∈ Ioo (-1) 1)
    (hq : 0 < q) (hc : q+3 ≤ a+1) (hf : IsProperRibbon 0 q (a+1) r B f)
    (G : LevelCutGeometry a B ψ t)
    (height : ∀ z ∈ ribbonDomain 0 q r, ψ (f z) = angularHeight 0 z.1) :
    ∃ H : PLEquiv (ribbonBox 0 q β r) B, ∀ z (hz : z ∈ ribbonDomain 0 q r),
      (H.toHomeomorph ⟨ribbonInclusion 0 q β z,(isProperRibbon_inclusion 0 q β hr).mapsTo hz⟩ : E) = f z := by
  obtain ⟨R⟩ := hf.angularZeroDivision hr ht G height
  have model : ∃ L : DividedRibbon (a+1) q r (ribbonBox 0 q β r) (ribbonInclusion 0 q β),
      L.half = modelSplitHalf q β r := hd ▸ exists_modelDividedRibbon_with_halves q β hr
  obtain ⟨L,hL⟩ := model
  obtain ⟨w,wh⟩ := L.match_commonFace (by omega) hr hL R (fun b => L.matchesHalf_of_proper R hq hc b)
  obtain ⟨H,Hd⟩ := L.exists_ribbonEquiv R w wh
  refine ⟨H, ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  let b := ZeroSphere.side x
  have ex : ZeroSphere.pole b = x := ZeroSphere.pole_side hx
  let u := r⁻¹ • y
  have hu : u ∈ Cube q := by
    rw [Cube,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,inv_mul_le_iff₀ hr,mul_one]
    exact mem_closedBall_zero_iff.1 hy
  have eu : r • u = y := smul_inv_smul₀ hr.ne' _
  have v := L.param_eq b ⟨u,hu⟩
  have j := R.param_eq b ⟨u,hu⟩
  rw [ex,eu] at v j
  let z := (L.param b).toHomeomorph ⟨u,hu⟩
  let p : ribbonBox 0 q β r := ⟨z,L.half_sub b ((L.proper b).1.2.2 z.2)⟩
  have eq : p = ⟨ribbonInclusion 0 q β (x,y),(isProperRibbon_inclusion 0 q β hr).mapsTo ⟨hx,hy⟩⟩ := Subtype.ext v
  exact (congrArg (fun w => (H.toHomeomorph w : E)) eq).symm.trans ((Hd b ⟨u,hu⟩).trans j)

end TopComb.MW.LinearFrame.LML
