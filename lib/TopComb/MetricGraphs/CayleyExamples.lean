module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import TopComb.MetricGluing.IntrinsicSpace
public import TopComb.MetricGraphs.Cayley
public import TopComb.MetricGraphs.Recognition
public import TopComb.MetricGraphs.WordMetricExamples

/-!
# Cayley graphs of `ℤ` and `ℤ / m`

`exists_isometryEquiv_cayleySpace`: a length space that consists of the images of the elements of a
group `G` and of simple curves of length `1` from the image of `g` to the image of `g * s`, with
disjoint interiors, is isometric to the Cayley graph. It follows that the metric Cayley graphs of
the following groups and generators are isometric to the following spaces, such that the elements of
the groups are the evident points:

* `ℤ` with the generator `1`: the real line (`exists_isometryEquiv_int`);
* `ℤ / m` with the generator `1`: the circle of length `m` (`exists_isometryEquiv_zmod`).

The square and triangular grids are in `TopComb.MetricGraphs.PlaneGrids`.

## References

* D. Burago, Y. Burago, S. Ivanov, *A Course in Metric Geometry*, AMS, 2001, Exercise 3.2.19.
-/

@[expose] public section

noncomputable section

open Set Filter TauCeti Metric Multiplicative TopComb.LengthStructures TopComb.MetricGluing
open scoped ENNReal NNReal Topology

namespace TopComb.MetricGraphs

/-! ### Length spaces that are Cayley graphs -/

section General

variable {G : Type*} [Group G] {S : Set G} {X : Type*} [EMetricSpace X]

/-- **Length spaces that are Cayley graphs.** Let `X` be a length space, `Λ` an injective map from a
group to `X`, and for each `g` and each generator `s` let there be a curve of length `1` from `Λ g`
to `Λ (g * s)`. Suppose that the curves have no self-intersections and do not meet each other or the
points `Λ g` except at their ends, and that they cover `X`. If `S` is finite and only finitely many
points `Λ g` have distance less than `2` from any given point, then `X` is isometric to the Cayley
graph. -/
theorem exists_isometryEquiv_cayleySpace [IsLengthSpace X] (hS : S.Finite) {Λ : G → X}
    (hΛ : Λ.Injective) {γ : G × S → ℝ → X} (hc : ∀ e, ContinuousOn (γ e) (Icc 0 1))
    (h0 : ∀ e, γ e 0 = Λ e.1) (h1 : ∀ e, γ e 1 = Λ (e.1 * e.2))
    (hlen : ∀ e, eVariationOn (γ e) (Icc 0 1) = 1)
    (hinj : ∀ e e', ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ e s = γ e' t → e = e' ∧ s = t)
    (hdisj : ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ g, γ e s ≠ Λ g)
    (hcov : ∀ x, ∃ e, x ∈ γ e '' Icc 0 1) (hfin : ∀ x, {g | edist x (Λ g) < 2}.Finite) :
    ∃ Φ : CayleySpace S ≃ᵢ X, (∀ g, Φ (CayleySpace.vertex S g) = Λ g) ∧
      ∀ e, (fun t => Φ (.point _ _ e t)) '' Icc 0 1 = γ e '' Icc 0 1 := by
  have := hS.to_subtype
  have hball (x : X) : eball x 1 ∈ 𝓝 x := eball_mem_nhds x one_pos
  have hV' : LocallyFinite fun g => ({Λ g} : Set X) := by
    refine fun x => ⟨_, hball x, (hfin x).subset ?_⟩
    rintro g ⟨_, rfl, h⟩
    rw [mem_eball, edist_comm] at h
    exact h.trans ENNReal.one_lt_two
  have hV : LocallyFinite fun v : range Λ => ({(v : X)} : Set X) := by
    have h2 := hV'.comp_injective (Equiv.ofInjective Λ hΛ).symm.injective
    convert h2 using 2 with v
    rw [Function.comp_apply, Equiv.apply_ofInjective_symm hΛ]
  have hE : LocallyFinite fun e => γ e '' Icc 0 1 := by
    refine fun x => ⟨_, hball x, ((hfin x).prod (finite_univ (α := S))).subset ?_⟩
    rintro e ⟨_, ⟨t, ht, rfl⟩, h⟩
    refine ⟨?_, trivial⟩
    rw [mem_eball, edist_comm] at h
    have h2 : edist (γ e t) (Λ e.1) ≤ 1 := by
      rw [← h0 e, ← hlen e]
      exact eVariationOn.edist_le _ ht (left_mem_Icc.2 zero_le_one)
    calc edist x (Λ e.1) ≤ edist x (γ e t) + edist (γ e t) (Λ e.1) := edist_triangle _ _ _
      _ < 1 + 1 := ENNReal.add_lt_add_of_lt_of_le (h2.trans_lt ENNReal.one_lt_top).ne h h2
      _ = 2 := one_add_one_eq_two
  have hL (e : G × S) : curveLength γ e = 1 := by rw [curveLength, hlen e, ENNReal.toNNReal_one]
  have h0' (e : G × S) : γ e 0 ∈ range Λ := ⟨_, (h0 e).symm⟩
  have h1' (e : G × S) : γ e 1 ∈ range Λ := ⟨_, (h1 e).symm⟩
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_isometryEquiv_curveGraph hV hE hc h0' h1'
    (fun e => (hlen e).trans_ne ENNReal.one_ne_top) hinj
    (fun e s hs => by rintro ⟨g, hg⟩; exact hdisj e s hs g hg.symm)
    (fun x _ => mem_iUnion.2 (hcov x))
  have hends (e : G × S) (b : Bool) : (curveGraph h0' h1').ends (Equiv.refl _ e) (b ^^ false) =
      Equiv.ofInjective Λ hΛ ((cayleyMultigraph S).ends e b) := by
    refine Subtype.ext ?_
    cases b
    · exact h0 e
    · exact h1 e
  let Ψ : CayleySpace S ≃ᵢ MetricGraph (curveGraph h0' h1') (curveLength γ) :=
    MetricGraph.isometryEquiv _ _ (Equiv.ofInjective Λ hΛ) (.refl _) (fun _ => false) hL hends
  refine ⟨Ψ.trans Φ, fun g => hΦ _, fun e => ?_⟩
  rw [← hΦ' e, hL e]
  refine image_congr fun t ht => ?_
  exact congrArg Φ (MetricGraph.map_point (Γ := cayleyMultigraph S) (Γ' := curveGraph h0' h1')
    (ℓ := fun _ => 1) (hℓ := hL) (h := hends) e ht)

end General

/-! ### The integers -/

/-- **The Cayley graph of `ℤ`** with the generator `1` is the real line. -/
theorem exists_isometryEquiv_int :
    ∃ Φ : CayleySpace ({ofAdd 1} : Set (Multiplicative ℤ)) ≃ᵢ ℝ,
      ∀ n, Φ (CayleySpace.vertex _ n) = (n.toAdd : ℝ) := by
  have hiso (a : ℝ) : Isometry fun t : ℝ => a + t := isometry_add_left a
  refine (exists_isometryEquiv_cayleySpace (X := ℝ) (finite_singleton (ofAdd (1 : ℤ)))
    (Λ := fun n => (n.toAdd : ℝ)) (γ := fun e t => (e.1.toAdd : ℝ) + t)
    (fun m n h => toAdd.injective (Int.cast_injective h))
    (fun e => (hiso _).continuous.continuousOn) (fun e => add_zero _) ?_ (fun e => ?_) ?_ ?_
    (fun x => ?_) (fun x => ?_)).imp fun Φ h => h.1
  · rintro ⟨n, _, rfl⟩
    simp
  · have h2 := eVariationOn_comp_isometry (hiso e.1.toAdd) id (Icc 0 1)
    rw [eVariationOn_id_Icc] at h2
    simpa using h2
  · rintro ⟨m, _, rfl⟩ ⟨n, _, rfl⟩ s hs t ht h
    simp only at h
    have h1 : m.toAdd = n.toAdd := by
      have h2 := congrArg Int.floor h
      rwa [Int.floor_intCast_add, Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ⟨hs.1.le, hs.2⟩,
        Int.floor_eq_zero_iff.2 ⟨ht.1.le, ht.2⟩, add_zero, add_zero] at h2
    obtain rfl := toAdd.injective h1
    exact ⟨rfl, add_left_cancel h⟩
  · rintro ⟨m, _, rfl⟩ s hs n h
    simp only at h
    have h1 : (m.toAdd : ℝ) < n.toAdd := by linarith [hs.1]
    have h2 : (n.toAdd : ℝ) < m.toAdd + 1 := by linarith [hs.2]
    have h3 : m.toAdd < n.toAdd := by exact_mod_cast h1
    have h4 : n.toAdd < m.toAdd + 1 := by exact_mod_cast h2
    omega
  · exact ⟨(ofAdd ⌊x⌋, ⟨_, rfl⟩), Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
      Int.floor_add_fract x⟩
  · refine ((finite_Icc ⌊x - 2⌋ ⌈x + 2⌉).preimage toAdd.injective.injOn).subset fun n hn => ?_
    have h1 : |x - n.toAdd| < 2 := by
      rw [mem_ofPred_eq, edist_dist, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_lt_ofReal_iff two_pos,
        Real.dist_eq] at hn
      exact hn
    rw [abs_lt] at h1
    refine ⟨?_, ?_⟩
    · have := Int.floor_le (x - 2)
      exact_mod_cast (show ((⌊x - 2⌋ : ℤ) : ℝ) ≤ n.toAdd by linarith)
    · have := Int.le_ceil (x + 2)
      exact_mod_cast (show ((n.toAdd : ℤ) : ℝ) ≤ ⌈x + 2⌉ by linarith)

/-! ### The finite cyclic groups -/

/-- The circle of length `|p|` is a length space. -/
theorem isLengthSpace_addCircle (p : ℝ) : IsLengthSpace (AddCircle p) := by
  refine IsLengthSpace.of_exists_eVariationOn_lt fun x y c hc => ?_
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  -- A representative of the difference with the smallest absolute value.
  obtain ⟨d, hd, hd'⟩ : ∃ d : ℝ, ((a + d : ℝ) : AddCircle p) = b ∧
      |d| = dist (a : AddCircle p) b := by
    refine ⟨b - a - round (p⁻¹ * (b - a)) * p, ?_, ?_⟩
    · refine (sub_eq_zero.1 ?_).symm
      rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      exact ⟨round (p⁻¹ * (b - a)), by rw [zsmul_eq_mul]; ring⟩
    · rw [dist_comm, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
  have hL : LipschitzWith |d|.toNNReal fun t : ℝ => ((a + d * t : ℝ) : AddCircle p) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_add_left_eq_sub, ← mul_sub,
      Real.coe_toNNReal _ (abs_nonneg _), Real.dist_eq, ← abs_mul]
    exact QuotientAddGroup.norm_mk_le_norm
  refine ⟨_, ⟨hL.continuous.continuousOn, by simp, by simpa using hd⟩, lt_of_le_of_lt ?_ hc⟩
  refine ((hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc 0 1)
    (mapsTo_univ _ _)).trans_eq ?_
  rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
  exact (congrArg ENNReal.ofReal hd').trans (edist_dist _ _).symm

section ZMod

variable {m : ℕ} [NeZero m]

private theorem coe_val_add_one (k : ZMod m) :
    (((k + 1).val : ℝ) : AddCircle (m : ℝ)) = ((k.val + 1 : ℝ) : AddCircle (m : ℝ)) := by
  refine (sub_eq_zero.1 ?_).symm
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have h : (k + 1).val = (k.val + 1) % m := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  refine ⟨(((k.val + 1) / m : ℕ) : ℤ), ?_⟩
  have h2 : (((k.val + 1) % m + m * ((k.val + 1) / m) : ℕ) : ℝ) = ((k.val + 1 : ℕ) : ℝ) := by
    rw [Nat.mod_add_div]
  rw [h, zsmul_eq_mul, Int.cast_natCast]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h2
  linarith

/-- Two numbers in `[0, m)` with the same class are equal. -/
private theorem eq_of_coe_eq {x y : ℝ} (hx : x ∈ Ico 0 (m : ℝ)) (hy : y ∈ Ico 0 (m : ℝ))
    (h : (x : AddCircle (m : ℝ)) = y) : x = y := by
  have : Fact (0 < (m : ℝ)) := ⟨by exact_mod_cast NeZero.pos m⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (m : ℝ)) (a := 0) (by rwa [zero_add])
    (by rwa [zero_add])).1 h

/-- **The Cayley graph of `ℤ / m`** with the generator `1` is the circle of length `m`, for `m ≥ 1`.
For `m = 1` it has one vertex and one loop, for `m = 2` two edges between two vertices. -/
theorem exists_isometryEquiv_zmod :
    ∃ Φ : CayleySpace ({ofAdd 1} : Set (Multiplicative (ZMod m))) ≃ᵢ AddCircle (m : ℝ),
      ∀ k, Φ (CayleySpace.vertex _ k) = ((k.toAdd.val : ℝ) : AddCircle (m : ℝ)) := by
  have := isLengthSpace_addCircle (m : ℝ)
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast NeZero.one_le (n := m)
  have hval (k : ZMod m) : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast ZMod.val_lt k
  have hval0 (k : ZMod m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  have hL (a : ℝ) : LipschitzWith 1 fun t : ℝ => ((a + t : ℝ) : AddCircle (m : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_add_left_eq_sub, NNReal.coe_one, one_mul,
      Real.dist_eq]
    exact QuotientAddGroup.norm_mk_le_norm
  -- A curve on an interval of length `1 / 2` is a shortest path.
  have hhalf (a s : ℝ) : ENNReal.ofReal (1 / 2) ≤ eVariationOn
      (fun t : ℝ => ((a + t : ℝ) : AddCircle (m : ℝ))) (Icc s (s + 1 / 2)) := by
    refine le_trans (le_of_eq ?_) (eVariationOn.edist_le _ (left_mem_Icc.2 (by norm_num))
      (right_mem_Icc.2 (by norm_num)))
    rw [edist_comm, edist_dist, dist_eq_norm, ← AddCircle.coe_sub, add_sub_add_left_eq_sub,
      add_sub_cancel_left, (AddCircle.norm_coe_eq_abs_iff _ (by positivity)).2]
    · rw [abs_of_nonneg (by norm_num)]
    · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
      linarith
  have hint {k : ZMod m} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (k.val : ℝ) + t ∈ Ico 0 (m : ℝ) :=
    ⟨by linarith [hval0 k, ht.1], by linarith [hval k, ht.2]⟩
  refine (exists_isometryEquiv_cayleySpace (X := AddCircle (m : ℝ))
    (finite_singleton (ofAdd (1 : ZMod m)))
    (Λ := fun k => ((k.toAdd.val : ℝ) : AddCircle (m : ℝ)))
    (γ := fun e t => ((e.1.toAdd.val + t : ℝ) : AddCircle (m : ℝ)))
    (fun k k' h => ?_) (fun e => (hL _).continuous.continuousOn) (fun e => by simp) ?_
    (fun e => le_antisymm ?_ ?_) ?_ ?_ (fun x => ?_)
    (fun x => toFinite _)).imp fun Φ h => h.1
  · refine toAdd.injective (ZMod.val_injective m ?_)
    exact_mod_cast eq_of_coe_eq (m := m) ⟨hval0 _, by linarith [hval k.toAdd]⟩
      ⟨hval0 _, by linarith [hval k'.toAdd]⟩ h
  · rintro ⟨k, _, rfl⟩
    exact (coe_val_add_one k.toAdd).symm
  · refine (((hL _).lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc 0 1)
      (mapsTo_univ _ _)).trans_eq ?_
    rw [eVariationOn_id_Icc]
    simp
  · have h1 := eVariationOn.Icc_add_Icc
      (fun t : ℝ => ((e.1.toAdd.val + t : ℝ) : AddCircle (m : ℝ))) (s := univ)
      (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at h1
    rw [← h1]
    have h2 := add_le_add (hhalf e.1.toAdd.val 0) (hhalf e.1.toAdd.val (1 / 2))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h2
    norm_num at h2 ⊢
    exact h2
  · rintro ⟨k, _, rfl⟩ ⟨k', _, rfl⟩ s hs t ht h
    have h1 := eq_of_coe_eq (hint hs) (hint ht) h
    have h2 : k.toAdd.val = k'.toAdd.val := by
      have h2 : (k.toAdd.val : ℝ) < k'.toAdd.val + 1 := by linarith [hs.1, ht.2]
      have h3 : (k'.toAdd.val : ℝ) < k.toAdd.val + 1 := by linarith [hs.2, ht.1]
      have h4 : k.toAdd.val < k'.toAdd.val + 1 := by exact_mod_cast h2
      have h5 : k'.toAdd.val < k.toAdd.val + 1 := by exact_mod_cast h3
      omega
    obtain rfl := toAdd.injective (ZMod.val_injective m h2)
    exact ⟨rfl, add_left_cancel h1⟩
  · rintro ⟨k, _, rfl⟩ s hs k' h
    have h1 := eq_of_coe_eq (hint hs) ⟨hval0 _, by linarith [hval k'.toAdd]⟩ h
    have h2 : (k.toAdd.val : ℝ) < k'.toAdd.val := by linarith [hs.1]
    have h3 : (k'.toAdd.val : ℝ) < k.toAdd.val + 1 := by linarith [hs.2]
    have h4 : k.toAdd.val < k'.toAdd.val := by exact_mod_cast h2
    have h5 : k'.toAdd.val < k.toAdd.val + 1 := by exact_mod_cast h3
    omega
  · have : Fact (0 < (m : ℝ)) := ⟨by linarith⟩
    obtain ⟨y, hy, rfl⟩ := AddCircle.coe_image_Ico_eq (m : ℝ) 0 ▸ mem_univ x
    rw [zero_add] at hy
    have h1 : ⌊y⌋₊ < m := (Nat.floor_lt hy.1).2 hy.2
    refine ⟨(ofAdd (⌊y⌋₊ : ZMod m), ⟨_, rfl⟩), y - ⌊y⌋₊,
      ⟨sub_nonneg.2 (Nat.floor_le hy.1), by linarith [Nat.lt_floor_add_one y]⟩, ?_⟩
    simp only [toAdd_ofAdd, ZMod.val_cast_of_lt h1, add_sub_cancel]

end ZMod

end TopComb.MetricGraphs
