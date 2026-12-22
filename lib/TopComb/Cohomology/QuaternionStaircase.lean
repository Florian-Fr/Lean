module

public import TopComb.Cohomology.QuaternionRelative

/-!
# Comparison through the gap between two cohomology spheres

We start with a top mod-two class on X. The intervening cohomology groups
of X and F vanish, so we can successively lift through the quaternion
complex, keeping both coordinates zero on F. Upon reaching the degree of
F, the restriction operator on the quaternion complex still maps to a
boundary on F if the gap is nonzero modulo four. Below that degree the
cyclic lifts can then be continued to the bottom.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology

namespace TopComb.QuaternionAction

open Volovikov.Periodicity BorelCyclicDegrees BorelEuler

variable {X : Type} [TopologicalSpace X] [MulAction Q X] [ContinuousConstSMul Q X]
    {F : SubMulAction Q X} {i n r : ℕ}

theorem step_twice (x : Co X i) : step qz (step qz x) = 0 := by
  rw [step,step,act_add,act_mul,show qz * qz = 1 by decide,act_one,add_comm (actQ qz x) x,twice]

theorem step_closed {x : Co X (i+1)} {y : Co X i} (he : dC y = step qz x) :
    dC (step qz y) = 0 := by
  rw [step,dC_add,←act_d,he]
  exact step_twice x

theorem res_step_zero {x : Co X i} (hx : res F x = 0) : res F (step qz x) = 0 := by
  rw [step,res_add,res_act,hx,act_zero,add_zero]

omit [ContinuousConstSMul Q X] in
theorem zero_of_negligible {x : Co X 0} (hx : negligible 0 x)
    (h : res F x = 0) [Nonempty F] : x = 0 := by
  obtain ⟨c,rfl⟩ := hx
  have hc : c • one (p := 2) (TopCat.of F) = 0 := by
    have he : res F (c • one (p := 2) (TopCat.of X)) = c • one (TopCat.of F) :=
      (map_smul (pullC (incl F) 0) c _).trans (congrArg (c • ·) (pbC_one _))
    exact he.symm.trans h
  have hne : one (p := 2) (TopCat.of F) ≠ 0 := by
    intro h'
    have e := congrArg (fun v => val v (TopCat.toSSetObj₀Equiv.symm (Classical.arbitrary F))) h'
    simp only [val_one,val_zero] at e
    exact one_ne_zero e
  rw [(smul_eq_zero.mp hc).resolve_right hne,zero_smul]

theorem descent_below (hX : IsSphere 2 X n) (hF : IsSphere 2 F r)
    (hin : i < n) (hir : i ≤ r) {x : Co X i} (hx : res F x = 0) (hd : dC (step qz x) = 0) :
    Descent F i x := by
  induction i with
  | zero =>
    have := hF.nonempty
    exact ⟨hx,zero_of_negligible (hX.negligible_below hin _ hd) (res_step_zero hx)⟩
  | succ i ih =>
    obtain ⟨y,hy⟩ := hX.negligible_below hin _ hd
    have hdy : dC (res F y) = 0 := by rw [← res_d,hy,res_step_zero hx]
    obtain ⟨z,hz,he,-⟩ := normalize F (hF.negligible_below (by omega) _ hdy)
    exact ⟨hx,z,he.trans hy,ih (by omega) (by omega) hz (step_closed (he.trans hy))⟩

theorem descent_above (hX : IsSphere 2 X n) (hF : IsSphere 2 F r)
    (s : Column) (hir : r < i) (hin : i ≤ n) (hgap : ¬ 4 ∣ s.index + (i - r))
    (v : Co X i × Co X i) (hv : resPair F v = 0) (hd : Both (horizontal s v)) :
    Descent F i (restrictQ s v) := by
  induction i generalizing s with
  | zero => omega
  | succ i ih =>
    have hr : res F (restrictQ s v) = 0 := by rw [res_restrict,hv,restrict_zero]
    obtain ⟨w,hw⟩ := exists_next _ hd
    have hwF : vertical (resPair F w) = 0 := by
      rw [← resPair_vertical,hw,resPair_horizontal,hv,horizontal_zero]
    have he : dC (restrictQ s.next w) = step qz (restrictQ s v) := by
      rw [vertical_restrict,hw,(operator_identities s v).2]
    have hmod := s.index_next
    rw [Nat.ModEq] at hmod
    rcases eq_or_lt_of_le (show r ≤ i by omega) with rfl | hgt
    · have hs : s.next ≠ .a := by
        intro h
        rw [h,Column.index] at hmod
        omega
      have hn : negligible r (res F (restrictQ s.next w)) := by
        rw [res_restrict]
        exact negligible_restrict hF _ hs hwF
      obtain ⟨z,hz,he',-⟩ := normalize F hn
      exact ⟨hr,z,he'.trans he,descent_below hX hF (by omega) le_rfl hz
        (step_closed (he'.trans he))⟩
    · have hb : Both (resPair F w) :=
        ⟨negligible_off hF hgt.ne' (congrArg Prod.fst hwF),
          negligible_off hF hgt.ne' (congrArg Prod.snd hwF)⟩
      obtain ⟨z,hz,hzt⟩ := normalize_pair F hb
      have hz' := hzt.trans hw
      refine ⟨hr,restrictQ s.next z,?_,ih s.next hgt (by omega) (by omega) z hz
        (next_both hX (by omega) s hz')⟩
      rw [vertical_restrict,hz',(operator_identities s v).2]

/-- Unless the gap is divisible by four, a nonzero top class has a
relative cyclic staircase vanishing on the smaller sphere. -/
theorem exists_descent (hX : IsSphere 2 X n) (hF : IsSphere 2 F r) (hle : r ≤ n)
    (hgap : ¬ 4 ∣ n - r) :
    ∃ x : Co X n, dC x = 0 ∧ ¬ negligible n x ∧ Descent F n x := by
  obtain ⟨u,hu⟩ := hX.exists_orientation
  obtain ⟨v,rfl⟩ := (constants 2 X n).mkQ_surjective u
  obtain ⟨z,rfl⟩ := (cochains 2 (TopCat.of X)).moduleCat_homologyπ_surjective n v
  let y : Co X n := (cochains 2 (TopCat.of X)).iCycles n z
  have hy : ¬ negligible n y := fun h => hu ((negligible_iff z).mp h)
  have hdy : dC y = 0 := (cochains 2 (TopCat.of X)).moduleCat_d_iCycles_apply _ (n+1) z
  have hdy' : dC (res F y) = 0 := by rw [← res_d,hdy,res_zero]
  obtain ⟨x,hx,he,hn⟩ := normalize F (negligible_off hF (by omega) hdy')
  have hdx := he.trans hdy
  refine ⟨x,hdx,fun h => hy ?_,descent_above hX hF .a (by omega) le_rfl
    (by simpa [Column.index]) (x,0) (Prod.ext hx (res_zero F)) ?_⟩
  · simpa only [sub_add_cancel] using negligible_add hn h
  · exact ⟨negligible_step hX qi hdx,negligible_step hX qj hdx⟩

end TopComb.QuaternionAction
