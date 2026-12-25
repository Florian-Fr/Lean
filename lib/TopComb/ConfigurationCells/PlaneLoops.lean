module

public import TopComb.ConfigurationCells.Bound
public import TopComb.ConfigurationCells.SignClass

@[expose] public section

/-!
# Loops of four points in the plane

For distinct points `q`, `r` outside of the unit circle, the sets `{u, -u, q, r}`, `|u| = 1`, form a
loop in `F(ℝ², 4)/𝔖₄`, parametrized by `ℝP¹`.

* `loop`, `loopIn`: the family of these loops, and a loop in a subspace;
* `eq_zero_of_loopIn`: if `H¹(A; 𝔽₂)` has dimension at most one, the restriction to a loop in `A` is
  injective in degree one;
* `path_mem_lowCells`: two paths of parameters whose loops lie in the charts of the cells `l` with
  `l 0 = 0` or `l 2 = 0`; the ends of the paths lie in the union of the chart of the open cell and
  one chart of codimension one (`loop_mem_zero`, `loop_mem_one`, `loop_mem_one'`, `loop_mem_two`).
-/

noncomputable section

namespace TopComb.ConfigurationCells

open Module Topology
open TopComb.Height (F R H)
open TopComb.Geometry (Vec Conf UnorderedEuclidean antipodalClass)
open TopComb.Examples (Sphere RP projection)

/-! ### Loops of two opposite points -/

/-- Pairs of distinct points outside of the unit circle. -/
abbrev OuterPair : Type :=
  {b : Vec 2 × Vec 2 // 1 < b.1 0 ^ 2 + b.1 1 ^ 2 ∧ 1 < b.2 0 ^ 2 + b.2 1 ^ 2 ∧ b.1 ≠ b.2}

theorem sphere_sq (u : Sphere 1) : u.1 0 ^ 2 + u.1 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) u.1
  rw [mem_sphere_zero_iff_norm.mp u.2, Fin.sum_univ_two] at h
  simpa using h.symm

/-- The points `u`, `-u`, `b.1`, `b.2`. -/
def loopTuple (u : Sphere 1) (b : OuterPair) : Tuple 2 3 := ![u.1, -u.1, b.1.1, b.1.2]

theorem loopTuple_injective (u : Sphere 1) (b : OuterPair) :
    Function.Injective (loopTuple u b) := by
  obtain ⟨⟨q, r⟩, hq, hr, hqr⟩ := b
  have hu := sphere_sq u
  have h₀ : u.1 ≠ -u.1 := fun h ↦ by
    have h0 : u.1 0 = -u.1 0 := congrArg (· 0) h
    have h1 : u.1 1 = -u.1 1 := congrArg (· 1) h
    nlinarith
  have hne (v : Vec 2) (hv : 1 < v 0 ^ 2 + v 1 ^ 2) : u.1 ≠ v ∧ -u.1 ≠ v := by
    constructor <;> rintro rfl <;> simp only [PiLp.neg_apply, neg_sq] at hv <;> exact hv.ne' hu
  have h₁ := hne q hq
  have h₂ := hne r hr
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact absurd h (by first
        | exact h₀ | exact h₀.symm | exact h₁.1 | exact h₁.2 | exact h₂.1 | exact h₂.2
        | exact h₁.1.symm | exact h₁.2.symm | exact h₂.1.symm | exact h₂.2.symm
        | exact hqr | exact hqr.symm)

/-- The family of loops of configurations. -/
def loopConf : C(Sphere 1 × OuterPair, Conf 2 4) :=
  ⟨fun p ↦ ⟨loopTuple p.1 p.2, loopTuple_injective p.1 p.2⟩, by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    fin_cases i <;> simp only [loopTuple] <;> dsimp <;> fun_prop⟩

theorem loopTuple_neg (u : Sphere 1) (b : OuterPair) :
    loopTuple (-u) b = loopTuple u b ∘ Equiv.swap 0 1 := by
  funext i
  fin_cases i
  exacts [rfl, neg_neg u.1, rfl, rfl]

theorem isQuotientMap_family :
    IsQuotientMap ((projection 1).prodMap (ContinuousMap.id OuterPair)) :=
  (IsOpenQuotientMap.prodMap (f := projection 1) (g := id)
    ⟨TauCeti.RealProjectiveSpace.mk_surjective 1, (projection 1).continuous,
      (TauCeti.RealProjectiveSpace.isCoveringMap_mk 1).isOpenMap⟩ .id).isQuotientMap

theorem factorsThrough_loopConf : Function.FactorsThrough ((proj 2 3).comp loopConf)
    ((projection 1).prodMap (ContinuousMap.id OuterPair)) := by
  rintro ⟨u, b⟩ ⟨v, c⟩ h
  obtain rfl : b = c := congrArg Prod.snd h
  rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 1 u v).mp (congrArg Prod.fst h) with h | h
  · rw [h]
  · subst h
    exact proj_eq_iff.mpr ⟨Equiv.swap 0 1, loopTuple_neg v b⟩

/-- The family of loops of sets of points, parametrized by `ℝP¹`. -/
def loop : C(RP 1 × OuterPair, UnorderedEuclidean 2 4) :=
  isQuotientMap_family.lift ((proj 2 3).comp loopConf) factorsThrough_loopConf

theorem loop_projection (u : Sphere 1) (b : OuterPair) :
    loop (projection 1 u, b) = proj 2 3 (loopConf (u, b)) :=
  DFunLike.congr_fun (isQuotientMap_family.lift_comp _ factorsThrough_loopConf) (u, b)

variable {A : Set (UnorderedEuclidean 2 4)}

/-- The loop with parameter `b`, as a map to a subspace that contains it. -/
def loopIn (b : OuterPair) (h : ∀ z, loop (z, b) ∈ A) : C(RP 1, A) :=
  ⟨fun z ↦ ⟨loop (z, b), h z⟩, by fun_prop⟩

/-- Each loop is detected by the sign class. -/
theorem exists_loopIn_ne_zero (b : OuterPair) (h : ∀ z, loop (z, b) ∈ A) :
    ∃ w : H A 1, Postnikov.pull (loopIn b h) R 1 w ≠ 0 := by
  let ι : C(A, UnorderedEuclidean 2 4) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨Postnikov.pull ((signMap 3).comp ι) R 1 (antipodalClass 1), fun h₀ ↦ ?_⟩
  rw [← Postnikov.pull_comp (loopIn b h) ((signMap 3).comp ι)] at h₀
  have := pull_signMap (loopConf.comp ⟨fun u ↦ (u, b), by fun_prop⟩) (ι.comp (loopIn b h))
    (fun u ↦ (loop_projection u b).symm) (Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1))
    fun u ↦ loopTuple_neg u b
  exact antipodalClass_ne_zero (this.symm.trans h₀)

/-- If `H¹(A; 𝔽₂)` has dimension at most one, a class in it that vanishes on a loop is zero. -/
theorem eq_zero_of_loopIn (hf : Module.Finite F (H A 1)) (hA : finrank F (H A 1) ≤ 1)
    (b : OuterPair) (h : ∀ z, loop (z, b) ∈ A) {x : H A 1}
    (hx : Postnikov.pull (loopIn b h) R 1 x = 0) : x = 0 := by
  obtain ⟨w, hw⟩ := exists_loopIn_ne_zero b h
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hA
  obtain ⟨c, rfl⟩ := hv x
  obtain ⟨c', rfl⟩ := hv w
  rcases eq_or_ne c 0 with rfl | hc
  · exact zero_smul _ v
  · refine absurd ?_ hw
    rw [map_smul] at hx ⊢
    rw [(smul_eq_zero_iff_right hc).mp hx, smul_zero]

/-- Two loops that are joined by a path of parameters in `A` give the same map in cohomology. -/
theorem pull_loopIn_eq (b : C(unitInterval, OuterPair)) (h : ∀ t z, loop (z, b t) ∈ A) (i : ℕ) :
    Postnikov.pull (loopIn (b 0) (h 0)) R i = Postnikov.pull (loopIn (b 1) (h 1)) R i :=
  Postnikov.pull_homotopic ⟨⟨⟨fun p ↦ ⟨loop (p.2, b p.1), h p.1 p.2⟩, by fun_prop⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩⟩ R i

/-! ### Positions of the loops -/

/-- A set of four points with a numbering that increases in the first coordinate, except possibly
for the points `k`, `k + 1` with the same first coordinate and increasing second coordinate. -/
theorem mem_chartUnion_pair (x : Conf 2 4) (k : Fin 3)
    (h : ∀ j ≠ k, x.1 j.castSucc 0 < x.1 j.succ 0) (hk : x.1 k.castSucc 0 < x.1 k.succ 0 ∨
      x.1 k.castSucc 0 = x.1 k.succ 0 ∧ x.1 k.castSucc 1 < x.1 k.succ 1) :
    proj 2 3 x ∈ chartUnion {Pi.single k 1, 0} := by
  rcases hk with hk | ⟨hk, hk'⟩
  · refine Set.mem_iUnion₂.mpr ⟨0, by simp, cellSet_subset_chartSet 0 ⟨x, fun j ↦ ⟨?_, ?_⟩, rfl⟩⟩
    · exact fun m hm ↦ absurd hm (Fin.not_lt_zero m)
    · rcases eq_or_ne j k with rfl | hj
      · exact hk
      · exact h j hj
  · refine Set.mem_iUnion₂.mpr ⟨Pi.single k 1, by simp,
      cellSet_subset_chartSet _ ⟨x, fun j ↦ ?_, rfl⟩⟩
    rcases eq_or_ne j k with rfl | hj
    · rw [Pi.single_eq_same]
      exact ⟨fun m hm ↦ (Fin.lt_one_iff m).mp hm ▸ hk, hk'⟩
    · rw [Pi.single_eq_of_ne hj]
      exact ⟨fun m hm ↦ absurd hm (Fin.not_lt_zero m), h j hj⟩

/-- The cells `l` with `l 0 = 0` or `l 2 = 0`. -/
def lowCells : Finset (Fin 3 → Fin 2) := Finset.univ.filter fun l ↦ l 0 = 0 ∨ l 2 = 0

/-- If one of the points of a set has the greatest or the smallest first coordinate, the set lies in
a cell with `l 2 = 0` or `l 0 = 0`. -/
theorem mem_lowCells (p : Conf 2 4) (j : Fin 4)
    (h : (∀ i ≠ j, p.1 i 0 < p.1 j 0) ∨ ∀ i ≠ j, p.1 j 0 < p.1 i 0) :
    proj 2 3 p ∈ chartUnion lowCells := by
  obtain ⟨l, q, hq, hqp⟩ := exists_mem_cell p
  refine Set.mem_iUnion₂.mpr ⟨l, ?_, cellSet_subset_chartSet l ⟨q, hq, hqp⟩⟩
  obtain ⟨σ, hσ⟩ := proj_eq_iff.mp hqp
  have hq' (i) : q.1 i 0 = p.1 (σ i) 0 := by rw [hσ]; rfl
  have hstep (k : Fin 3) : q.1 k.castSucc 0 ≤ q.1 k.succ 0 := by
    rcases Nat.eq_zero_or_pos (l k).1 with h0 | h0
    · have := (hq k).2
      rw [show l k = 0 from Fin.ext h0] at this
      exact this.le
    · exact ((hq k).1 0 h0).le
  have hmono : Monotone fun i ↦ q.1 i 0 := Fin.monotone_iff_le_succ.mpr hstep
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ l, ?_⟩
  by_contra hl
  obtain ⟨hl₀, hl₂⟩ := not_or.mp hl
  have he₀ : q.1 0 0 = q.1 1 0 := (hq 0).1 0 (Fin.pos_iff_ne_zero.mpr hl₀)
  have he₂ : q.1 2 0 = q.1 3 0 := (hq 2).1 0 (Fin.pos_iff_ne_zero.mpr hl₂)
  have hj : q.1 (σ.symm j) 0 = p.1 j 0 := by rw [hq', Equiv.apply_symm_apply]
  rcases h with h | h
  · have key (i) (hi : q.1 i 0 = q.1 3 0) : σ i = j := by
      by_contra hne
      have := h _ hne
      rw [← hq', hi, ← hj] at this
      exact absurd (hmono (Fin.le_last _)) (not_le.mpr this)
    exact absurd (σ.injective ((key 2 he₂).trans (key 3 rfl).symm)) (by decide)
  · have key (i) (hi : q.1 0 0 = q.1 i 0) : σ i = j := by
      by_contra hne
      have := h _ hne
      rw [← hq', ← hi, ← hj] at this
      exact absurd (hmono (Fin.zero_le _)) (not_le.mpr this)
    exact absurd (σ.injective ((key 0 rfl).trans (key 1 he₀).symm)) (by decide)

/-- A point with the given coordinates. -/
abbrev pt (a b : ℝ) : Vec 2 := !₂[a, b]

/-- The half circle of radius `5` together with the point `(10 e, 0)`, for `e = ±1`. -/
def path (e : ℝ) (he : e ^ 2 = 1) : C(unitInterval, OuterPair) :=
  ⟨fun t ↦ ⟨(pt (5 * Real.cos (Real.pi * t)) (5 * Real.sin (Real.pi * t)), pt (10 * e) 0), by
      have h := Real.cos_sq_add_sin_sq (Real.pi * t)
      refine ⟨?_, ?_, fun h' ↦ ?_⟩
      · change 1 < (5 * Real.cos (Real.pi * t)) ^ 2 + (5 * Real.sin (Real.pi * t)) ^ 2
        nlinarith
      · change 1 < (10 * e) ^ 2 + 0 ^ 2
        nlinarith
      · have h₀ : 5 * Real.cos (Real.pi * t) = 10 * e := congrArg (· 0) h'
        have h₁ : Real.cos (Real.pi * t) = 2 * e := by linarith
        rw [h₁] at h
        nlinarith [sq_nonneg (Real.sin (Real.pi * t))]⟩,
    by fun_prop⟩

theorem sphere_abs (u : Sphere 1) : -1 ≤ u.1 0 ∧ u.1 0 ≤ 1 := by
  have := sphere_sq u
  constructor <;> nlinarith [sq_nonneg (u.1 1)]

theorem loopTuple_path (e : ℝ) (he : e ^ 2 = 1) (t : unitInterval) (u : Sphere 1) (i : Fin 4) :
    loopTuple u (path e he t) i 0 =
      ![u.1 0, -u.1 0, 5 * Real.cos (Real.pi * t), 10 * e] i := by
  fin_cases i <;> rfl

theorem path_mem_lowCells (e : ℝ) (he : e ^ 2 = 1) (t : unitInterval) (z : RP 1) :
    loop (z, path e he t) ∈ chartUnion lowCells := by
  obtain ⟨u, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 1 z
  change loop (projection 1 u, path e he t) ∈ _
  rw [loop_projection]
  have hu := sphere_abs u
  have hc := Real.cos_le_one (Real.pi * t)
  have hc' := Real.neg_one_le_cos (Real.pi * t)
  refine mem_lowCells _ 3 ?_
  have h (i : Fin 4) (hi : i ≠ 3) : -5 ≤ loopTuple u (path e he t) i 0 ∧
      loopTuple u (path e he t) i 0 ≤ 5 := by
    rw [loopTuple_path]
    fin_cases i <;> simp at hi ⊢ <;> constructor <;> linarith
  have h₃ : loopTuple u (path e he t) 3 0 = 10 * e := rfl
  have he' : (e - 1) * (e + 1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp he' with h₄ | h₄
  · refine .inl fun i hi ↦ ?_
    change loopTuple u (path e he t) i 0 < loopTuple u (path e he t) 3 0
    have := h i hi
    linarith
  · refine .inr fun i hi ↦ ?_
    change loopTuple u (path e he t) 3 0 < loopTuple u (path e he t) i 0
    have := h i hi
    linarith

/-- A loop lies in the union of two charts if `u` and `-u` are neighbours in the lexicographic order
of its points and the first coordinates of the others are different. -/
theorem loop_mem (k : Fin 3) (s : Fin 4 → Fin 4) (hs : Function.Bijective s)
    (h₀ : s k.castSucc = 0) (h₁ : s k.succ = 1) (b : OuterPair)
    (h : ∀ u : Sphere 1, -1 ≤ u.1 0 → u.1 0 ≤ 0 → ∀ j ≠ k,
      loopTuple u b (s j.castSucc) 0 < loopTuple u b (s j.succ) 0) (z : RP 1) :
    loop (z, b) ∈ chartUnion {Pi.single k 1, 0} := by
  have key (u : Sphere 1) (hu : u.1 0 < 0 ∨ u.1 0 = 0 ∧ u.1 1 < 0) :
      loop (projection 1 u, b) ∈ chartUnion {Pi.single k 1, 0} := by
    have hp : proj 2 3 (loopConf (u, b)) =
        proj 2 3 ⟨loopTuple u b ∘ s, (loopTuple_injective u b).comp hs.1⟩ :=
      (proj_eq_iff.mpr ⟨Equiv.ofBijective s hs, rfl⟩).symm
    rw [loop_projection, hp]
    refine mem_chartUnion_pair _ k (h u (sphere_abs u).1 (hu.elim le_of_lt fun h ↦ h.1.le)) ?_
    change loopTuple u b (s k.castSucc) 0 < loopTuple u b (s k.succ) 0 ∨
      loopTuple u b (s k.castSucc) 0 = loopTuple u b (s k.succ) 0 ∧
        loopTuple u b (s k.castSucc) 1 < loopTuple u b (s k.succ) 1
    rw [h₀, h₁]
    change u.1 0 < -u.1 0 ∨ u.1 0 = -u.1 0 ∧ u.1 1 < -u.1 1
    rcases hu with hu | ⟨hu, hu'⟩
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  obtain ⟨u, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 1 z
  have hu := sphere_sq u
  by_cases h' : u.1 0 < 0 ∨ u.1 0 = 0 ∧ u.1 1 < 0
  · exact key u h'
  · rw [← TauCeti.RealProjectiveSpace.mk_neg 1 u]
    refine key (-u) ?_
    change -u.1 0 < 0 ∨ -u.1 0 = 0 ∧ -u.1 1 < 0
    simp only [not_or, not_and, not_lt] at h'
    rcases eq_or_lt_of_le h'.1 with h0 | h0
    · refine .inr ⟨by linarith, ?_⟩
      have h1 := h'.2 h0.symm
      have : u.1 1 ≠ 0 := by
        intro h1
        rw [← h0, h1] at hu
        norm_num at hu
      exact neg_lt_zero.mpr (lt_of_le_of_ne h1 this.symm)
    · exact .inl (by linarith)

theorem loop_mem_zero (z : RP 1) :
    loop (z, path 1 (one_pow 2) 0) ∈ chartUnion {Pi.single 0 1, 0} := by
  refine loop_mem 0 ![0, 1, 2, 3] (by decide) rfl rfl _ (fun u hu hu' j hj ↦ ?_) z
  rw [loopTuple_path, loopTuple_path]
  fin_cases j <;> simp at hj ⊢ <;> linarith

theorem loop_mem_one (z : RP 1) :
    loop (z, path 1 (one_pow 2) 1) ∈ chartUnion {Pi.single 1 1, 0} := by
  refine loop_mem 1 ![2, 0, 1, 3] (by decide) rfl rfl _ (fun u hu hu' j hj ↦ ?_) z
  rw [loopTuple_path, loopTuple_path]
  fin_cases j <;> simp at hj ⊢ <;> linarith

theorem loop_mem_one' (z : RP 1) :
    loop (z, path (-1) neg_one_sq 0) ∈ chartUnion {Pi.single 1 1, 0} := by
  refine loop_mem 1 ![3, 0, 1, 2] (by decide) rfl rfl _ (fun u hu hu' j hj ↦ ?_) z
  rw [loopTuple_path, loopTuple_path]
  fin_cases j <;> simp at hj ⊢ <;> linarith

theorem loop_mem_two (z : RP 1) :
    loop (z, path (-1) neg_one_sq 1) ∈ chartUnion {Pi.single 2 1, 0} := by
  refine loop_mem 2 ![3, 2, 0, 1] (by decide) rfl rfl _ (fun u hu hu' j hj ↦ ?_) z
  rw [loopTuple_path, loopTuple_path]
  fin_cases j <;> simp at hj ⊢ <;> linarith

end TopComb.ConfigurationCells
