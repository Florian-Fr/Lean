module

public import TopComb.Hom.PathComponents
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The homomorphisms from a pentagon to a triangle

The complex `Hom(C₅, K₃)` is the disjoint union of two cycles with `15` vertices and `15` edges:
`Hom(C₅, K₃) ≅ S¹ ⊔ S¹` (`HomComplex.pentagonTriangleHomeomorph`). A cycle runs through the
homomorphisms `pentagonTriangle ε n`, `n ∈ ℤ/15`. The step from `n` to `n + 1` changes the colour of
the vertex `n mod 5` by `-1` for `ε = true`, and by `1` for `ε = false`; all other colours stay the
same.

## References

* D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008: Section 19.3.4, Example 1,
  p. 341.
-/

@[expose] public section

open Finset Topology

namespace TopComb

/-! ### Piecewise linear interpolation on the real line -/

/-- The function on the real line that is affine on the intervals `[n, n + 1]` and has the values
`a n` at the integers `n`. -/
noncomputable def intInterpolate (a : ℤ → ℝ) (t : ℝ) : ℝ :=
  (1 - Int.fract t) * a ⌊t⌋ + Int.fract t * a (⌊t⌋ + 1)

theorem intInterpolate_add (a : ℤ → ℝ) (n : ℤ) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) :
    intInterpolate a (n + θ) = (1 - θ) * a n + θ * a (n + 1) := by
  rcases h₁.lt_or_eq with h | rfl
  · have hf : ⌊(n : ℝ) + θ⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor <;> linarith
    rw [intInterpolate, Int.fract, hf]
    ring_nf
  · have hf : ⌊(n : ℝ) + 1⌋ = n + 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [intInterpolate, Int.fract, hf]
    push_cast
    ring_nf

theorem continuous_intInterpolate (a : ℤ → ℝ) : Continuous (intInterpolate a) := by
  have hlf : LocallyFinite fun n : ℤ => Set.Icc (n : ℝ) (n + 1) := fun x => by
    refine ⟨Set.Ioo (⌊x⌋ - 1) (⌊x⌋ + 2), Ioo_mem_nhds (by linarith [Int.floor_le x])
      (by linarith [Int.lt_floor_add_one x]), (Set.finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset ?_⟩
    rintro n ⟨y, ⟨h₁, h₂⟩, h₃, h₄⟩
    have h₅ : ((⌊x⌋ - 1 : ℤ) : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h₆ : ((n : ℤ) : ℝ) < ((⌊x⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have h₅ := Int.cast_lt.mp h₅
    have h₆ := Int.cast_lt.mp h₆
    constructor <;> omega
  refine hlf.continuous (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr
    ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩) (fun _ => isClosed_Icc) fun n => ?_
  refine ContinuousOn.congr (f := fun t => (1 - (t - n)) * a n + (t - n) * a (n + 1)) (by fun_prop)
    fun t ht => ?_
  have := intInterpolate_add a n (sub_nonneg.mpr ht.1) (by linarith [ht.2])
  rwa [add_sub_cancel] at this

theorem intInterpolate_periodic {a : ℤ → ℝ} {N : ℕ} (h : Function.Periodic a N) :
    Function.Periodic (intInterpolate a) N := fun t => by
  rw [intInterpolate, Int.fract_add_natCast, Int.floor_add_natCast, h, add_right_comm, h,
    intInterpolate]

namespace HomComplex

/-! ### The homomorphisms on the two cycles -/

/-- The `n`-th homomorphism on the cycle `ε` of `Hom(C₅, K₃)`. -/
def pentagonTriangle (ε : Bool) (n : ZMod 15) (v : Fin 5) : Fin 3 :=
  Fin.ofNat 3 ((if ε then 1 else 2) * (v.val + 2 * ((n.val + 4 - v.val) / 5)))

private theorem adj_pentagonTriangle : ∀ (ε : Bool) (n : ZMod 15) (u v : Fin 5),
    (SimpleGraph.cycleGraph 5).Adj u v →
      pentagonTriangle ε n u ≠ pentagonTriangle ε n v ∧
      pentagonTriangle ε n u ≠ pentagonTriangle ε (n + 1) v ∧
      pentagonTriangle ε (n + 1) u ≠ pentagonTriangle ε n v ∧
      pentagonTriangle ε (n + 1) u ≠ pentagonTriangle ε (n + 1) v := by
  decide +kernel

private theorem pentagonTriangle_step : ∀ (ε : Bool) (n : ZMod 15), ∃ v : Fin 5,
    pentagonTriangle ε n v ≠ pentagonTriangle ε (n + 1) v ∧
      ∀ u, u ≠ v → pentagonTriangle ε n u = pentagonTriangle ε (n + 1) u := by
  decide +kernel

private theorem pentagonTriangle_injective : ∀ (ε : Bool) (n : ZMod 15) (ε' : Bool) (n' : ZMod 15),
    (∀ v, pentagonTriangle ε n v = pentagonTriangle ε' n' v) → ε = ε' ∧ n = n' := by
  decide +kernel

private theorem pentagonTriangle_edge_injective : ∀ (ε : Bool) (n : ZMod 15) (ε' : Bool)
    (n' : ZMod 15), (∀ v, (pentagonTriangle ε n v = pentagonTriangle ε' n' v ∨
      pentagonTriangle ε n v = pentagonTriangle ε' (n' + 1) v) ∧
      (pentagonTriangle ε (n + 1) v = pentagonTriangle ε' n' v ∨
      pentagonTriangle ε (n + 1) v = pentagonTriangle ε' (n' + 1) v)) → ε = ε' ∧ n = n' := by
  decide +kernel

/-- The sets `S v` are contained in the supports of an edge of one of the two cycles. -/
private def InEdge (S : Fin 5 → Finset (Fin 3)) : Prop := ∃ (ε : Bool) (n : ZMod 15), ∀ v,
  S v ⊆ {pentagonTriangle ε n v, pentagonTriangle ε (n + 1) v}

private instance (S : Fin 5 → Finset (Fin 3)) : Decidable (InEdge S) :=
  inferInstanceAs (Decidable (∃ (ε : Bool) (n : ZMod 15), ∀ v,
    S v ⊆ {pentagonTriangle ε n v, pentagonTriangle ε (n + 1) v}))

private theorem exists_pentagonTriangle_edge : ∀ S₀ : Finset (Fin 3), S₀.Nonempty →
    ∀ S₁ : Finset (Fin 3), S₁.Nonempty ∧ Disjoint S₀ S₁ →
    ∀ S₂ : Finset (Fin 3), S₂.Nonempty ∧ Disjoint S₁ S₂ →
    ∀ S₃ : Finset (Fin 3), S₃.Nonempty ∧ Disjoint S₂ S₃ →
    ∀ S₄ : Finset (Fin 3), S₄.Nonempty ∧ Disjoint S₃ S₄ ∧ Disjoint S₄ S₀ →
      InEdge ![S₀, S₁, S₂, S₃, S₄] := by
  decide +kernel

/-! ### The two cycles -/

/-- The coordinates of the closed path through the homomorphisms `pentagonTriangle ε n`. -/
noncomputable def pentagonTrianglePt (ε : Bool) (t : ℝ) (v : Fin 5) (w : Fin 3) : ℝ :=
  intInterpolate (fun n => if pentagonTriangle ε n v = w then 1 else 0) t

private theorem pentagonTrianglePt_add (ε : Bool) (n : ℤ) {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (v : Fin 5) (w : Fin 3) : pentagonTrianglePt ε (n + θ) v w =
      (1 - θ) * (if pentagonTriangle ε n v = w then 1 else 0) +
        θ * (if pentagonTriangle ε (n + 1) v = w then 1 else 0) := by
  rw [pentagonTrianglePt, intInterpolate_add _ n h₀ h₁]
  push_cast
  rfl

private theorem pentagonTrianglePt_eq (ε : Bool) (t : ℝ) (v : Fin 5) (w : Fin 3) :
    pentagonTrianglePt ε t v w =
      (1 - Int.fract t) * (if pentagonTriangle ε ⌊t⌋ v = w then 1 else 0) +
        Int.fract t * (if pentagonTriangle ε (⌊t⌋ + 1) v = w then 1 else 0) := by
  have := pentagonTrianglePt_add ε ⌊t⌋ (Int.fract_nonneg t) (Int.fract_lt_one t).le v w
  rwa [Int.floor_add_fract] at this

private theorem pentagonTrianglePt_ne_zero {ε : Bool} {t : ℝ} {v : Fin 5} {w : Fin 3}
    (h : pentagonTrianglePt ε t v w ≠ 0) :
    w = pentagonTriangle ε ⌊t⌋ v ∨ w = pentagonTriangle ε (⌊t⌋ + 1) v := by
  by_contra! hc
  rw [pentagonTrianglePt_eq, ite_eq_right hc.1.symm, ite_eq_right hc.2.symm] at h
  simp at h

/-- The closed path in `Hom(C₅, K₃)` through the homomorphisms `pentagonTriangle ε n`. -/
noncomputable def pentagonTrianglePath (ε : Bool) (t : ℝ) :
    HomSp (SimpleGraph.cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj :=
  HomSp.mk (pentagonTrianglePt ε t) (by
    refine ⟨fun v w => ?_, fun v => ?_, fun a b hab u w hu hw => ?_⟩
    · rw [pentagonTrianglePt_eq]
      have h₀ := Int.fract_nonneg t
      have h₁ := (Int.fract_lt_one t).le
      split_ifs <;> linarith
    · simp only [pentagonTrianglePt_eq, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
      ring
    · have := adj_pentagonTriangle ε ⌊t⌋ a b hab
      rcases pentagonTrianglePt_ne_zero hu with rfl | rfl <;>
        rcases pentagonTrianglePt_ne_zero hw with rfl | rfl
      exacts [this.1, this.2.1, this.2.2.1, this.2.2.2])

@[simp] theorem pt_pentagonTrianglePath (ε : Bool) (t : ℝ) :
    (pentagonTrianglePath ε t).pt = pentagonTrianglePt ε t := HomSp.pt_mk _ _

theorem continuous_pentagonTrianglePath (ε : Bool) : Continuous (pentagonTrianglePath ε) :=
  HomSp.continuous_of_continuous_pt <| by
    simp only [pt_pentagonTrianglePath]
    exact continuous_pi fun v => continuous_pi fun w => continuous_intInterpolate _

theorem periodic_pentagonTrianglePath (ε : Bool) :
    Function.Periodic (pentagonTrianglePath ε) (15 : ℝ) := fun t => by
  refine HomSp.ext ?_
  simp only [pt_pentagonTrianglePath]
  funext v w
  refine intInterpolate_periodic (N := 15) (fun n => ?_) t
  have : ((n + (15 : ℕ) : ℤ) : ZMod 15) = n := by
    push_cast
    exact (congrArg ((n : ZMod 15) + ·) (ZMod.natCast_self 15)).trans (add_zero _)
  simp only [this]

/-- The map from two circles of length `15` to `Hom(C₅, K₃)`. -/
noncomputable def pentagonTriangleMap : C(Bool × AddCircle (15 : ℝ),
    HomSp (SimpleGraph.cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj) where
  toFun p := (periodic_pentagonTrianglePath p.1).lift p.2
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun ε =>
    continuous_coinduced_dom.mpr (continuous_pentagonTrianglePath ε)

private theorem pentagonTrianglePath_inj {ε ε' : Bool} {t t' : ℝ}
    (h : pentagonTrianglePath ε t = pentagonTrianglePath ε' t') :
    ε = ε' ∧ (t : AddCircle (15 : ℝ)) = t' := by
  have h (v : Fin 5) (w : Fin 3) : pentagonTrianglePt ε t v w = pentagonTrianglePt ε' t' v w := by
    have := congrArg HomSp.pt h
    rw [pt_pentagonTrianglePath, pt_pentagonTrianglePath] at this
    rw [this]
  -- the values of the first homomorphism, and of the second one between two integers
  have hfst (ε : Bool) (t : ℝ) (v : Fin 5) :
      pentagonTrianglePt ε t v (pentagonTriangle ε ⌊t⌋ v) ≠ 0 := by
    rw [pentagonTrianglePt_eq, ite_eq_left rfl]
    have h₀ := Int.fract_nonneg t
    have h₁ := Int.fract_lt_one t
    split_ifs <;> linarith
  have hsnd (ε : Bool) {t : ℝ} (ht : Int.fract t ≠ 0) (v : Fin 5) :
      pentagonTrianglePt ε t v (pentagonTriangle ε (⌊t⌋ + 1) v) ≠ 0 := by
    rw [pentagonTrianglePt_eq, ite_eq_left rfl]
    have h₀ := lt_of_le_of_ne (Int.fract_nonneg t) ht.symm
    have h₁ := Int.fract_lt_one t
    split_ifs <;> linarith
  have hzero (ε : Bool) {t : ℝ} (ht : Int.fract t = 0) {v : Fin 5} {w : Fin 3}
      (hw : pentagonTrianglePt ε t v w ≠ 0) : w = pentagonTriangle ε ⌊t⌋ v := by
    by_contra hc
    rw [pentagonTrianglePt_eq, ht, ite_eq_right (Ne.symm hc)] at hw
    simp at hw
  -- an integer and a point between two integers have different images
  have hmix (ε ε' : Bool) (t t' : ℝ)
      (h : ∀ v w, pentagonTrianglePt ε t v w = pentagonTrianglePt ε' t' v w)
      (ht : Int.fract t = 0) (ht' : Int.fract t' ≠ 0) : False := by
    obtain ⟨v, hv, -⟩ := pentagonTriangle_step ε' ⌊t'⌋
    exact hv ((hzero ε ht ((h v _).trans_ne (hfst ε' t' v))).trans
      (hzero ε ht ((h v _).trans_ne (hsnd ε' ht' v))).symm)
  have hmain : ε = ε' ∧ (⌊t⌋ : ZMod 15) = ⌊t'⌋ ∧ Int.fract t = Int.fract t' := by
    by_cases ht : Int.fract t = 0 <;> by_cases ht' : Int.fract t' = 0
    · obtain ⟨h₁, h₂⟩ := pentagonTriangle_injective ε ⌊t⌋ ε' ⌊t'⌋ fun v =>
        hzero ε' ht' ((h v _).symm.trans_ne (hfst ε t v))
      exact ⟨h₁, h₂, ht.trans ht'.symm⟩
    · exact (hmix ε ε' t t' h ht ht').elim
    · exact (hmix ε' ε t' t (fun v w => (h v w).symm) ht' ht).elim
    · obtain ⟨rfl, h₂⟩ := pentagonTriangle_edge_injective ε ⌊t⌋ ε' ⌊t'⌋ fun v =>
        ⟨pentagonTrianglePt_ne_zero ((h v _).symm.trans_ne (hfst ε t v)),
          pentagonTrianglePt_ne_zero ((h v _).symm.trans_ne (hsnd ε ht v))⟩
      refine ⟨rfl, h₂, ?_⟩
      obtain ⟨v, hv, -⟩ := pentagonTriangle_step ε ⌊t⌋
      have := h v (pentagonTriangle ε (⌊t⌋ + 1) v)
      rw [pentagonTrianglePt_eq, pentagonTrianglePt_eq, ← h₂, ite_eq_right hv,
        ite_eq_left rfl] at this
      simpa using this
  refine ⟨hmain.1, ?_⟩
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 15).mp hmain.2.1
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩)
  have hk : (⌊t'⌋ : ℝ) - ⌊t⌋ = 15 * k := by exact_mod_cast hk
  have h₁ := Int.floor_add_fract t
  have h₂ := Int.floor_add_fract t'
  rw [zsmul_eq_mul]
  linarith [hmain.2.2]

theorem pentagonTriangleMap_injective : Function.Injective pentagonTriangleMap := by
  rintro ⟨ε, t⟩ ⟨ε', t'⟩
  induction t using QuotientAddGroup.induction_on
  induction t' using QuotientAddGroup.induction_on
  exact fun h => Prod.ext (pentagonTrianglePath_inj h).1 (pentagonTrianglePath_inj h).2

theorem pentagonTriangleMap_surjective : Function.Surjective pentagonTriangleMap := by
  classical
  intro x
  let S (v : Fin 5) : Finset (Fin 3) := univ.filter fun w => x.pt v w ≠ 0
  have hS (v : Fin 5) : (S v).Nonempty :=
    let ⟨w, hw⟩ := x.exists_pt_ne_zero v
    ⟨w, by simpa [S] using hw⟩
  have hd {a b : Fin 5} (hab : (SimpleGraph.cycleGraph 5).Adj a b) : Disjoint (S a) (S b) :=
    disjoint_left.mpr fun w ha hb =>
      x.rel hab (mem_filter.mp ha).2 (mem_filter.mp hb).2 rfl
  obtain ⟨ε, n, hn⟩ := exists_pentagonTriangle_edge (S 0) (hS 0) (S 1) ⟨hS 1, hd (by decide)⟩ (S 2)
    ⟨hS 2, hd (by decide)⟩ (S 3) ⟨hS 3, hd (by decide)⟩ (S 4)
    ⟨hS 4, hd (by decide), hd (by decide)⟩
  have hn (v : Fin 5) (w : Fin 3) (hw : x.pt v w ≠ 0) :
      w = pentagonTriangle ε n v ∨ w = pentagonTriangle ε (n + 1) v := by
    have h5 : (![S 0, S 1, S 2, S 3, S 4] : Fin 5 → Finset (Fin 3)) v = S v := by
      fin_cases v <;> rfl
    have hwS : w ∈ S v := mem_filter.mpr ⟨mem_univ w, hw⟩
    rw [← h5] at hwS
    simpa using hn v hwS
  obtain ⟨v₀, hv₀, hv⟩ := pentagonTriangle_step ε n
  let θ := x.pt v₀ (pentagonTriangle ε (n + 1) v₀)
  have h₀ : 0 ≤ θ := x.pt_nonneg _ _
  have h₁ : θ ≤ 1 := by
    rw [← x.sum_pt v₀]
    exact single_le_sum (fun w _ => x.pt_nonneg v₀ w) (mem_univ _)
  refine ⟨(ε, (((n.val : ℤ) + θ : ℝ) : AddCircle (15 : ℝ))), HomSp.ext ?_⟩
  change (pentagonTrianglePath ε _).pt = _
  rw [pt_pentagonTrianglePath]
  have hcast : (((n.val : ℤ)) : ZMod 15) = n := by simp
  have hpt (v : Fin 5) (w : Fin 3) (h₁ : w ≠ pentagonTriangle ε n v)
      (h₂ : w ≠ pentagonTriangle ε (n + 1) v) : x.pt v w = 0 := by
    by_contra hw
    exact (hn v w hw).elim h₁ h₂
  funext v w
  rw [pentagonTrianglePt_add ε _ h₀ h₁, hcast]
  have hsum := x.sum_pt v
  by_cases hvv : v = v₀
  · subst hvv
    have : ∑ u, x.pt v u = x.pt v (pentagonTriangle ε n v) + θ := by
      rw [← sum_pair hv₀]
      refine (sum_subset (subset_univ _) fun u _ hu => ?_).symm
      simp only [mem_insert, mem_singleton, not_or] at hu
      exact hpt v u hu.1 hu.2
    rw [hsum] at this
    by_cases hw : w = pentagonTriangle ε n v
    · subst hw
      rw [ite_eq_left rfl, ite_eq_right hv₀.symm]
      linarith
    · by_cases hw' : w = pentagonTriangle ε (n + 1) v
      · subst hw'
        rw [ite_eq_right hv₀, ite_eq_left rfl]
        ring
      · rw [ite_eq_right (Ne.symm hw), ite_eq_right (Ne.symm hw'), hpt v w hw hw']
        ring
  · rw [← hv v hvv]
    have : ∑ u, x.pt v u = x.pt v (pentagonTriangle ε n v) :=
      sum_eq_single_of_mem _ (mem_univ _) fun u _ hu => hpt v u hu (hv v hvv ▸ hu)
    by_cases hw : w = pentagonTriangle ε n v
    · subst hw
      rw [ite_eq_left rfl, ← this, hsum]
      ring
    · rw [ite_eq_right (Ne.symm hw), hpt v w hw (hv v hvv ▸ hw)]
      ring

/-- **The complex `Hom(C₅, K₃)` is the disjoint union of two circles.** -/
noncomputable def pentagonTriangleHomeomorph : Bool × Circle ≃ₜ
    HomSp (SimpleGraph.cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj :=
  have : Fact ((0 : ℝ) < 15) := ⟨by norm_num⟩
  ((Homeomorph.refl Bool).prodCongr (AddCircle.homeomorphCircle (T := 15) (by norm_num))).symm.trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective pentagonTriangleMap
      ⟨pentagonTriangleMap_injective, pentagonTriangleMap_surjective⟩)
      pentagonTriangleMap.continuous)

/-- The complex `Hom(C₅, K₃)` is not connected. -/
theorem not_pathConnectedSpace_pentagonTriangle : ¬ PathConnectedSpace
    (HomSp (SimpleGraph.cycleGraph 5).Adj (⊤ : SimpleGraph (Fin 3)).Adj) := fun _ => by
  have : PathConnectedSpace (Bool × Circle) :=
    pentagonTriangleHomeomorph.symm.surjective.pathConnectedSpace
      pentagonTriangleHomeomorph.symm.continuous
  have : PathConnectedSpace Bool :=
    (Prod.fst_surjective (α := Bool) (β := Circle)).pathConnectedSpace continuous_fst
  exact Bool.false_ne_true ((isPreconnected_univ (α := Bool)).subsingleton trivial trivial)

end HomComplex

end TopComb
