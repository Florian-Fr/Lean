module

public import TopComb.Probability.RandomGraph.TorsionMinimalCocycles
public import TopComb.Expansion.RandomComplex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Isolated ridges give linearly independent cohomology classes

Let `Y = Y_d(n, p)` be the random complex of Linial and Meshulam. A ridge, that is a set with `d`
elements, is isolated if it is contained in no facet of `Y`. The indicator function of an isolated
ridge is a cocycle.

* `coboundary_single_eq_zero`: the indicator function of an isolated ridge is a cocycle;
* `eq_zero_of_private`: if every isolated ridge lies in a set with `d + 1` elements that contains no
  other isolated ridge, then a combination of these cocycles whose coboundary vanishes on all sets
  with `d + 1` elements is zero;
* `real_no_private_le`: this condition fails with probability at most
  `n^d d^(n - d) (1 - p)^{binom (n - d) 2}`;
* `tendsto_isolatedRidgesIndependent`: if `d ≥ 1` and `n p → ∞`, then, with probability tending to
  one, the classes of these cocycles are linearly independent in the cohomology of `Y` in degree
  `d - 1`, for coefficients in every commutative ring.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Topology TopComb.SetChain TopComb.Expansion

namespace TopComb.LinialMeshulam

/-- A set `r` with `d` elements that is contained in no facet of `Y`. -/
def IsIsolatedRidge {V : Type*} (d : ℕ) (Y : Set (Finset V)) (r : Finset V) : Prop :=
  #r = d ∧ ∀ t ∈ Y, #t = d + 1 → ¬ r ⊆ t

/-- The classes of the indicator functions of the isolated ridges of `Y` are linearly independent
in the cohomology in degree `d - 1`, for coefficients in every commutative ring: if a combination
`x` of these functions is on all ridges equal to a coboundary, then `x = 0`. The complex contains
all sets with at most `d` elements. -/
def IsolatedRidgesIndependent.{u} {V : Type*} [LinearOrder V] (d : ℕ) (Y : Set (Finset V)) :
    Prop :=
  ∀ (R : Type u) [CommRing R] (x : Finset V → R), (∀ r, x r ≠ 0 → IsIsolatedRidge d Y r) →
    (∃ ψ : Finset V → R, ∀ r, #r = d → x r = coboundary ψ r) → x = 0

/-- Every isolated ridge lies in a set with `d + 1` elements that contains no other isolated
ridge. -/
def HasPrivateFacets {V : Type*} [DecidableEq V] (d : ℕ) (Y : Set (Finset V)) : Prop :=
  ∀ r, IsIsolatedRidge d Y r → ∃ v ∉ r, ∀ u ∈ r, ¬ IsIsolatedRidge d Y ((insert v r).erase u)

section Deterministic

variable {V : Type*} [LinearOrder V] {d : ℕ} {Y : Set (Finset V)}

/-- The indicator function of an isolated ridge is a cocycle. -/
theorem coboundary_single_eq_zero {R : Type*} [CommRing R] {r : Finset V}
    (hr : IsIsolatedRidge d Y r) {t : Finset V} (ht : t ∈ Y) (htd : #t = d + 1) :
    coboundary (fun s => if s = r then (1 : R) else 0) t = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have h : t.erase v ≠ r := fun h => hr.2 t ht htd (h ▸ Finset.erase_subset v t)
  dsimp only
  rw [ite_eq_right h, mul_zero]

/-- If every isolated ridge has a private facet, then a combination of the indicator functions of
isolated ridges with vanishing coboundary is zero. -/
theorem eq_zero_of_private {R : Type*} [CommRing R] (hY : HasPrivateFacets d Y) {x : Finset V → R}
    (hx : ∀ r, x r ≠ 0 → IsIsolatedRidge d Y r) (h : ∀ t, #t = d + 1 → coboundary x t = 0) :
    x = 0 := by
  ext r
  by_contra hr
  obtain ⟨v, hv, hpriv⟩ := hY r (hx r hr)
  have h1 := h (insert v r) (by rw [Finset.card_insert_of_notMem hv, (hx r hr).1])
  rw [coboundary, Finset.sum_eq_single_of_mem v (mem_insert_self v r), Finset.erase_insert hv] at h1
  · refine hr ?_
    have h2 := congrArg (sgn R (insert v r) v * ·) h1
    simpa only [← mul_assoc, sgn_sq, one_mul, mul_zero, Pi.zero_apply] using h2
  · intro u hu huv
    have h2 : x ((insert v r).erase u) = 0 := by
      by_contra h3
      exact hpriv u (Finset.mem_of_mem_insert_of_ne hu huv) (hx _ h3)
    rw [h2, mul_zero]

theorem isolatedRidgesIndependent_of_private (hY : HasPrivateFacets d Y) :
    IsolatedRidgesIndependent d Y := by
  rintro R _ x hx ⟨ψ, hψ⟩
  refine eq_zero_of_private hY hx fun t ht => ?_
  rw [coboundary_congr hψ ht, coboundary_coboundary]

end Deterministic

section Random

variable {V : Type} [LinearOrder V] [Fintype V] {d : ℕ}

/-- The facets that are absent if `r` and the ridges `(v ∪ r) \ {f v}` are isolated. -/
theorem exists_absent_facets {r : Finset V} (hr : #r = d) (hd : 1 ≤ d)
    (f : {v // v ∉ r} → {u // u ∈ r}) :
    ∃ B : Finset (Finset V), #B = (Fintype.card V - d).choose 2 ∧ (∀ t ∈ B, #t = d + 1) ∧
      ∀ Y : Set (Finset V), (∀ v, IsIsolatedRidge d Y ((insert v.1 r).erase (f v))) →
        ∀ t ∈ B, t ∉ Y := by
  classical
  obtain ⟨u₀, hu₀⟩ : r.Nonempty := Finset.card_pos.1 (by omega)
  have hchoice (e : Finset V) : ∃ v, e.Nonempty → v ∈ e := by
    by_cases he : e.Nonempty
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨u₀, fun h => (he h).elim⟩
  choose m hm using hchoice
  let g : V → V := fun v => if hv : v ∉ r then f ⟨v, hv⟩ else u₀
  have hg (v : V) : g v ∈ r := by
    by_cases hv : v ∉ r
    · simp only [g, dite_eq_left hv]
      exact (f _).2
    · simp only [g, dite_eq_right hv]
      exact hu₀
  let F : Finset V → Finset V := fun e => e ∪ r.erase (g (m e))
  have hE {e : Finset V} (he : e ∈ powersetCard 2 rᶜ) : Disjoint e r ∧ #e = 2 := by
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 he
    exact ⟨Finset.disjoint_left.2 fun v hv => Finset.mem_compl.1 (h1 hv), h2⟩
  refine ⟨(powersetCard 2 rᶜ).image F, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_compl, hr]
    intro e he e' he' h
    have h1 {e : Finset V} (he : e ∈ powersetCard 2 rᶜ) : F e \ r = e := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 (Finset.erase_subset _ _),
        Finset.union_empty, Finset.sdiff_eq_self_of_disjoint (hE he).1]
    rw [← h1 he, ← h1 he']
    exact congrArg (· \ r) h
  · intro t ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.card_union_of_disjoint ((hE he).1.mono_right (Finset.erase_subset _ _)), (hE he).2,
      Finset.card_erase_of_mem (hg _), hr]
    omega
  · intro Y hY t ht htY
    have hcard : #t = d + 1 := by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
      rw [Finset.card_union_of_disjoint ((hE he).1.mono_right (Finset.erase_subset _ _)),
        (hE he).2, Finset.card_erase_of_mem (hg _), hr]
      omega
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 ht
    have hme : m e ∈ e := hm e (Finset.card_pos.1 (by rw [(hE he).2]; norm_num))
    have hmr : m e ∉ r := Finset.disjoint_left.1 (hE he).1 hme
    refine (hY ⟨m e, hmr⟩).2 _ htY hcard fun w hw => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw
    rcases Finset.mem_insert.1 h2 with rfl | h3
    · exact Finset.mem_union_left _ hme
    · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨?_, h3⟩)
      simpa only [g, dite_eq_left hmr] using h1

/-- Some isolated ridge has no private facet with probability at most
`n^d d^(n - d) (1 - p)^{binom (n - d) 2}`. -/
theorem real_no_private_le (hd : 1 ≤ d) (p : unitInterval) :
    (linialMeshulam V d p).real {Y | ¬ HasPrivateFacets d Y} ≤
      (Fintype.card V : ℝ) ^ d * (d : ℝ) ^ (Fintype.card V - d) *
        (1 - p : ℝ) ^ (Fintype.card V - d).choose 2 := by
  classical
  have h0 : (0 : ℝ) ≤ 1 - p := by linarith [p.2.2]
  let E : (r : Finset V) → ({v // v ∉ r} → {u // u ∈ r}) → Set (Set (Finset V)) := fun r f =>
    {Y | ∀ v, IsIsolatedRidge d Y ((insert v.1 r).erase (f v))}
  have hsub : {Y : Set (Finset V) | ¬ HasPrivateFacets d Y} ⊆
      ⋃ r ∈ (univ : Finset V).powersetCard d, ⋃ f, E r f := by
    intro Y hY
    have hY' : ¬ HasPrivateFacets d Y := hY
    rw [HasPrivateFacets] at hY'
    push Not at hY'
    obtain ⟨r, hr, h⟩ := hY'
    choose! g hg using h
    refine Set.mem_iUnion₂.2 ⟨r, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hr.1⟩,
      Set.mem_iUnion.2 ⟨fun v => ⟨g v, (hg v v.2).1⟩, fun v => (hg v v.2).2⟩⟩
  have hE (r : Finset V) (hr : #r = d) (f) : (linialMeshulam V d p).real (E r f) ≤
      (1 - p : ℝ) ^ (Fintype.card V - d).choose 2 := by
    obtain ⟨B, hB, hBd, h⟩ := exists_absent_facets hr hd f
    rw [← hB, ← linialMeshulam_real_avoid p hBd]
    exact measureReal_mono fun Y hY => h Y hY
  have hU (r : Finset V) (hr : #r = d) : (linialMeshulam V d p).real (⋃ f, E r f) ≤
      (d : ℝ) ^ (Fintype.card V - d) * (1 - p : ℝ) ^ (Fintype.card V - d).choose 2 := by
    refine (measureReal_iUnion_fintype_le _).trans
      ((Finset.sum_le_sum fun f _ => hE r hr f).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hr, nsmul_eq_mul,
      Fintype.card_subtype_compl, Fintype.card_coe, hr, Nat.cast_pow]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun r hr => hU r (Finset.mem_powersetCard.1 hr).2).trans ?_))
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Nat.choose_le_pow _ _

/-- The bound in `real_no_private_le` tends to zero if `n p → ∞`. -/
theorem tendsto_no_private_bound (hd : 1 ≤ d) (p : ℕ → unitInterval)
    (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ d * (d : ℝ) ^ (n - d) * (1 - p n : ℝ) ^ (n - d).choose 2)
      atTop (𝓝 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlogn : ∀ᶠ n : ℕ in atTop, (d : ℝ) * Real.log n ≤ n := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (inv_pos.2 hd0)
    filter_upwards [h1] with n hn
    have h2 : ‖Real.log (n : ℝ)‖ ≤ (d : ℝ)⁻¹ * ‖(n : ℝ)‖ := hn
    rw [Real.norm_of_nonneg (Real.log_natCast_nonneg n), Real.norm_of_nonneg (Nat.cast_nonneg n),
      inv_mul_eq_div, le_div_iff₀ hd0] at h2
    linarith
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hlim
  · have : (0 : ℝ) ≤ 1 - p n := by linarith [(p n).2.2]
    positivity
  · filter_upwards [htop.eventually_ge_atTop (4 * (Real.log d + 2)), hlogn,
      eventually_ge_atTop (4 * d + 4)] with n h1 h2 h3
    have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hp := (p n).2.1
    have e1 : (n : ℝ) ^ d = Real.exp (d * Real.log n) := by
      rw [Real.exp_nat_mul, Real.exp_log hn]
    have e2 : (d : ℝ) ^ (n - d) ≤ Real.exp (n * Real.log d) := by
      rw [Real.exp_nat_mul, Real.exp_log hd0]
      exact pow_le_pow_right₀ (by exact_mod_cast hd) (Nat.sub_le _ _)
    have h4 : (n : ℝ) ^ 2 / 4 ≤ ((n - d).choose 2 : ℕ) := by
      rw [Nat.cast_choose_two ℝ, Nat.cast_sub (by omega)]
      have h5 : 4 * (d : ℝ) + 4 ≤ n := by exact_mod_cast h3
      nlinarith [mul_nonneg hn.le hd0.le]
    have e3 : (1 - p n : ℝ) ^ (n - d).choose 2 ≤ Real.exp (-((n : ℝ) ^ 2 / 4 * p n)) := by
      have h5 : (1 - p n : ℝ) ≤ Real.exp (-(p n : ℝ)) := by
        linarith [Real.add_one_le_exp (-(p n : ℝ))]
      refine (pow_le_pow_left₀ (by linarith [(p n).2.2]) h5 _).trans ?_
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_right h4 hp]
    have h0 : (0 : ℝ) ≤ (1 - p n : ℝ) ^ (n - d).choose 2 :=
      pow_nonneg (by linarith [(p n).2.2]) _
    calc _ ≤ Real.exp (d * Real.log n) * Real.exp (n * Real.log d) *
          Real.exp (-((n : ℝ) ^ 2 / 4 * p n)) := by
          rw [e1]
          gcongr
      _ = Real.exp (d * Real.log n + n * Real.log d - (n : ℝ) ^ 2 / 4 * p n) := by
          rw [← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ ≤ Real.exp (-(n : ℝ)) := by
          rw [Real.exp_le_exp]
          have h6 : (n : ℝ) ^ 2 / 4 * p n = n * (n * p n) / 4 := by ring
          rw [h6]
          have h7 := mul_le_mul_of_nonneg_left h1 hn.le
          linarith

/-- **Isolated ridges give linearly independent classes.** Let `d ≥ 1` and `n p → ∞`. With
probability tending to one, the classes of the indicator functions of the isolated ridges of
`Y_d(n, p)` are linearly independent in the cohomology in degree `d - 1`, for coefficients in every
commutative ring, in particular in every field. -/
theorem tendsto_isolatedRidgesIndependent.{u} (hd : 1 ≤ d) (p : ℕ → unitInterval)
    (htop : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop) :
    Tendsto (fun n : ℕ => (linialMeshulam (Fin n) d (p n)).real
      {Y | IsolatedRidgesIndependent.{u} d Y}) atTop (𝓝 1) := by
  have h1 := (tendsto_no_private_bound hd p htop).const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
    fun n => measureReal_le_one
  have h2 := real_no_private_le (V := Fin n) hd (p n)
  rw [Fintype.card_fin] at h2
  have h3 : (linialMeshulam (Fin n) d (p n)).real {Y | HasPrivateFacets d Y} =
      1 - (linialMeshulam (Fin n) d (p n)).real {Y | ¬ HasPrivateFacets d Y} := by
    rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    congr 1
    ext Y
    simp
  have h4 : (linialMeshulam (Fin n) d (p n)).real {Y | HasPrivateFacets d Y} ≤
      (linialMeshulam (Fin n) d (p n)).real {Y | IsolatedRidgesIndependent.{u} d Y} :=
    measureReal_mono fun Y hY => isolatedRidgesIndependent_of_private hY
  dsimp only
  linarith

end Random

end TopComb.LinialMeshulam
