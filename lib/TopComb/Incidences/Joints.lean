module

public import TopComb.Incidences.JointsOfCurves
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Joints of lines

A *joint* of a set `L` of lines in `d`-space is a point that lies on at least `d` lines of `L`, not
all in a common hyperplane. By a theorem of H. Kaplan, M. Sharir and E. Shustin, the largest number
of joints of `n` lines in `ℝᵈ` is of order `n^{d/(d-1)}`.

* `TopComb.IsJoint L a`: the point `a` is a joint of the lines in `L`;
* `TopComb.isJoint_iff_iSup_direction_eq_top`: the directions of the lines through `a` span the
  space;
* `TopComb.IsJointOfRank s L a`: these directions span a space of dimension at least `s`;
* `TopComb.ncard_isJointOfRank_pow_le`, `TopComb.ncard_isJoint_pow_le`: the number `m` of joints
  satisfies `m^{d-1} ≤ 2ᵈ d! nᵈ`, over every field of characteristic zero, and similarly for the
  joints of rank `s`;
* `TopComb.ncard_isJoint_le_rpow`: `m ≤ (2ᵈ d!)^{1/(d-1)} n^{d/(d-1)}`;
* `TopComb.exists_lines_pow_le_ncard_isJoint`: the lines of a grid with `kᵈ` joints;
* `TopComb.maxJoints d n`: the largest number of joints of `n` lines in `ℝᵈ`;
* `TopComb.maxJoints_isTheta`: **the theorem of Kaplan, Sharir and Shustin**.

## References

* H. Kaplan, M. Sharir, E. Shustin, *On lines and joints*, arXiv:0906.0558.
-/

@[expose] public section

open Finset Module Submodule

namespace TopComb

variable {K : Type*} [Field K] {d s : ℕ}

/-! ### Joints -/

/-- A *joint* of a finite set `L` of lines in `Kᵈ`: a point that lies on at least `d` lines of `L`,
not all in a common hyperplane. -/
def IsJoint (L : Finset (AffineSubspace K (Fin d → K))) (a : Fin d → K) : Prop :=
  (∃ T ⊆ L, #T = d ∧ ∀ ℓ ∈ T, a ∈ ℓ) ∧
    ¬ ∃ H : AffineSubspace K (Fin d → K), finrank K H.direction + 1 = d ∧
      ∀ ℓ ∈ L, a ∈ ℓ → ℓ ≤ H

/-- A *joint of rank `s`* of a finite set `L` of lines in `Kᵈ`: a point such that the directions of
the lines of `L` through it span a space of dimension at least `s`. -/
def IsJointOfRank (s : ℕ) (L : Finset (AffineSubspace K (Fin d → K))) (a : Fin d → K) : Prop :=
  s ≤ finrank K (⨆ ℓ ∈ L, ⨆ _ : a ∈ ℓ, ℓ.direction : Submodule K (Fin d → K))

/-- A line through `a` with direction spanned by `v` has the parametrization `t ↦ a + t v`. -/
private theorem exists_param {ℓ : AffineSubspace K (Fin d → K)} (h : finrank K ℓ.direction = 1) :
    ∃ a v : Fin d → K, ℓ.direction = span K {v} ∧
      ∀ x, x ∈ ℓ ↔ ∃ t : K, ∀ j, a j + t * v j = x j := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h |>.imp fun v hv => hv
  have hne : ℓ ≠ ⊥ := by
    rintro rfl
    rw [AffineSubspace.direction_bot, finrank_bot] at h
    omega
  obtain ⟨a, ha⟩ := (AffineSubspace.nonempty_iff_ne_bot ℓ).2 hne
  have hdir : ℓ.direction = span K {(v : Fin d → K)} := by
    refine le_antisymm (fun w hw => ?_) ((span_singleton_le_iff_mem _ _).2 v.2)
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    exact mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
  refine ⟨a, v, hdir, fun x => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem ha]
  refine (hdir ▸ mem_span_singleton : x -ᵥ a ∈ ℓ.direction ↔ _).trans ?_
  refine exists_congr fun t => ?_
  rw [vsub_eq_sub, eq_sub_iff_add_eq', funext_iff]
  rfl

/-- The joints of rank `s` of a set of lines, in terms of parametrizations of the lines. -/
private theorem exists_param_isCurveJoint {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) :
    ∃ F : AffineSubspace K (Fin d → K) → Fin d → Polynomial K,
      (∀ ℓ ∈ L, ∀ j, (F ℓ j).natDegree ≤ 1) ∧ (∀ ℓ ∈ L, ∀ x, (∃ t, ∀ j, (F ℓ j).eval t = x j) →
        x ∈ ℓ) ∧ (∀ ℓ j t t', (F ℓ j).derivative.eval t = (F ℓ j).derivative.eval t') ∧
      ∀ s a, IsJointOfRank s L a → IsCurveJoint s F L a := by
  choose! b v hdir hmem using fun ℓ hℓ => exists_param (hL ℓ hℓ)
  refine ⟨fun ℓ => PolynomialMethod.lineParam (b ℓ) (v ℓ),
    fun ℓ _ j => PolynomialMethod.natDegree_lineParam_le _ _ _,
    fun ℓ hℓ x hx => (hmem ℓ hℓ x).2 (by simpa using hx),
    fun ℓ j t t' => by simp, fun s a ha => ?_⟩
  set D : Set (Fin d → K) := {w | ∃ ℓ ∈ L, a ∈ ℓ ∧ v ℓ = w} with hD
  have hspan : (⨆ ℓ ∈ L, ⨆ _ : a ∈ ℓ, ℓ.direction : Submodule K (Fin d → K)) = span K D := by
    refine le_antisymm (iSup₂_le fun ℓ hℓ => iSup_le fun haℓ => ?_) (span_le.2 ?_)
    · rw [hdir ℓ hℓ, span_singleton_le_iff_mem]
      exact subset_span ⟨ℓ, hℓ, haℓ, rfl⟩
    · rintro _ ⟨ℓ, hℓ, haℓ, rfl⟩
      refine mem_iSup_of_mem ℓ (mem_iSup_of_mem hℓ (mem_iSup_of_mem haℓ ?_))
      rw [hdir ℓ hℓ]
      exact mem_span_singleton_self _
  rw [IsJointOfRank, hspan] at ha
  obtain ⟨f, hf, -, hli⟩ := exists_fun_fin_finrank_span_eq K D
  choose c hc hac hcv using hf
  have hpt := fun k => (hmem _ (hc k) a).1 (hac k)
  choose t ht using hpt
  refine ⟨fun k => c (Fin.castLE ha k), fun k => t (Fin.castLE ha k), fun k => ⟨hc _, fun j => ?_⟩,
    ?_⟩
  · rw [PolynomialMethod.eval_lineParam, ht]
  · convert hli.comp _ (Fin.castLE_injective ha) using 2 with k
    funext j
    rw [PolynomialMethod.eval_derivative_lineParam, hcv]
    rfl

/-- A joint of rank `s` lies on `s` different lines of the set. -/
theorem IsJointOfRank.exists_subset_card_eq {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) {a : Fin d → K} (h : IsJointOfRank s L a) :
    ∃ T ⊆ L, #T = s ∧ ∀ ℓ ∈ T, a ∈ ℓ := by
  classical
  obtain ⟨F, -, hF, hF', hj⟩ := exists_param_isCurveJoint hL
  obtain ⟨c, t, h1, h2⟩ := hj s a h
  have hc : Function.Injective c := fun k k' hk => h2.injective (funext fun j => by
    rw [hk]
    exact hF' _ _ _ _)
  refine ⟨univ.image c, image_subset_iff.2 fun k _ => (h1 k).1, ?_, ?_⟩
  · rw [card_image_of_injective _ hc, card_univ, Fintype.card_fin]
  · intro ℓ hℓ
    obtain ⟨k, -, rfl⟩ := mem_image.1 hℓ
    exact hF _ (h1 k).1 a ⟨t k, (h1 k).2⟩

/-- A point is a joint if and only if the directions of the lines through it span the space. -/
theorem isJoint_iff_iSup_direction_eq_top {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) {a : Fin d → K} :
    IsJoint L a ↔ (⨆ ℓ ∈ L, ⨆ _ : a ∈ ℓ, ℓ.direction : Submodule K (Fin d → K)) = ⊤ := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hne
    obtain ⟨f, hf, hle⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine h ⟨AffineSubspace.mk' a (LinearMap.ker f), ?_, fun ℓ hℓ haℓ x hx => ?_⟩
    · rw [AffineSubspace.direction_mk', Dual.finrank_ker_add_one_of_ne_zero hf, finrank_fin_fun]
    · rw [AffineSubspace.mem_mk']
      refine hle (mem_iSup_of_mem ℓ (mem_iSup_of_mem hℓ (mem_iSup_of_mem haℓ ?_)))
      exact AffineSubspace.vsub_mem_direction hx haℓ
  · intro h
    refine ⟨IsJointOfRank.exists_subset_card_eq hL ?_, ?_⟩
    · rw [IsJointOfRank, h, finrank_top, finrank_fin_fun]
    · rintro ⟨H, hH, hle⟩
      have : (⊤ : Submodule K (Fin d → K)) ≤ H.direction := by
        rw [← h]
        exact iSup₂_le fun ℓ hℓ => iSup_le fun haℓ =>
          AffineSubspace.direction_le (hle ℓ hℓ haℓ)
      rw [top_le_iff.1 this, finrank_top, finrank_fin_fun] at hH
      omega

/-- The joints are the joints of rank `d`. -/
theorem isJoint_iff_isJointOfRank {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) {a : Fin d → K} :
    IsJoint L a ↔ IsJointOfRank d L a := by
  rw [isJoint_iff_iSup_direction_eq_top hL]
  constructor
  · intro h
    rw [IsJointOfRank, h, finrank_top, finrank_fin_fun]
  · intro h
    refine eq_top_of_finrank_eq (le_antisymm (finrank_le _) ?_)
    rwa [finrank_fin_fun]

/-! ### The upper bound -/

section Upper

variable [CharZero K]

/-- The bound for finite sets of joints of rank `s`. -/
theorem card_pow_le_of_isJointOfRank (hs : 2 ≤ s) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) {S : Finset (Fin d → K)}
    (hS : ∀ a ∈ S, IsJointOfRank s L a) : #S ^ (s - 1) ≤ 2 ^ s * s.factorial * #L ^ s := by
  obtain ⟨F, hF, -, -, hj⟩ := exists_param_isCurveJoint hL
  simpa using card_pow_le_of_isCurveJoint hs (n := fun _ => 1) hF fun a ha => hj s a (hS a ha)

/-- For `s ≥ 2`, finitely many lines have finitely many joints of rank `s`. -/
theorem finite_isJointOfRank (hs : 2 ≤ s) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) : {a | IsJointOfRank s L a}.Finite := by
  by_contra h
  obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq h (2 ^ s * s.factorial * #L ^ s + 1)
  have h1 := card_pow_le_of_isJointOfRank hs hL fun a ha => hS ha
  have h2 := Nat.le_self_pow (n := s - 1) (by omega) #S
  omega

/-- **The number of joints of rank `s`** (Extension (2) of H. Kaplan, M. Sharir and E. Shustin, *On
lines and joints*, arXiv:0906.0558): for `s ≥ 2` and `n` lines in `Kᵈ`, the number `m` of the points
in which the directions of the lines span a space of dimension at least `s` satisfies
`m^{s-1} ≤ 2ˢ s! nˢ`. -/
theorem ncard_isJointOfRank_pow_le (hs : 2 ≤ s) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) :
    {a | IsJointOfRank s L a}.ncard ^ (s - 1) ≤ 2 ^ s * s.factorial * #L ^ s := by
  have hfin := finite_isJointOfRank hs hL
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_pow_le_of_isJointOfRank hs hL fun a ha => by simpa using ha

/-- **The number of joints** (Theorem 1 of H. Kaplan, M. Sharir and E. Shustin, *On lines and
joints*, arXiv:0906.0558, the upper bound): for `d ≥ 2` the number `m` of joints of `n` lines in
`Kᵈ`, where `K` is a field of characteristic zero, satisfies `m^{d-1} ≤ 2ᵈ d! nᵈ`. -/
theorem ncard_isJoint_pow_le (hd : 2 ≤ d) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) :
    {a | IsJoint L a}.ncard ^ (d - 1) ≤ 2 ^ d * d.factorial * #L ^ d := by
  have : {a | IsJoint L a} = {a | IsJointOfRank d L a} :=
    Set.ext fun a => isJoint_iff_isJointOfRank hL
  rw [this]
  exact ncard_isJointOfRank_pow_le hd hL

/-- Finitely many lines have finitely many joints. -/
theorem finite_isJoint (hd : 2 ≤ d) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) : {a | IsJoint L a}.Finite :=
  (finite_isJointOfRank hd hL).subset fun _ ha => (isJoint_iff_isJointOfRank hL).1 ha

private theorem le_rpow_of_pow_le {m C n s : ℕ} (hs : 2 ≤ s) (h : m ^ (s - 1) ≤ C * n ^ s) :
    (m : ℝ) ≤ (C : ℝ) ^ (1 / (s - 1) : ℝ) * (n : ℝ) ^ (s / (s - 1) : ℝ) := by
  have hs1 : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs0 : (0 : ℝ) < s - 1 := by
    rw [← hs1]
    exact_mod_cast (by omega : 0 < s - 1)
  have h1 : (m : ℝ) ^ (s - 1 : ℝ) ≤ C * (n : ℝ) ^ (s : ℝ) := by
    rw [← hs1, Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast h
  calc (m : ℝ) = ((m : ℝ) ^ (s - 1 : ℝ)) ^ (1 / (s - 1) : ℝ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hs0.ne', Real.rpow_one]
    _ ≤ (C * (n : ℝ) ^ (s : ℝ)) ^ (1 / (s - 1) : ℝ) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div]

/-- **The number of joints**, with real exponents: `n` lines in `Kᵈ`, `d ≥ 2`, have at most
`(2ᵈ d!)^{1/(d-1)} n^{d/(d-1)}` joints (Theorem 1 of H. Kaplan, M. Sharir and E. Shustin, *On lines
and joints*, arXiv:0906.0558). -/
theorem ncard_isJoint_le_rpow (hd : 2 ≤ d) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) :
    ({a | IsJoint L a}.ncard : ℝ) ≤
      ((2 ^ d * d.factorial : ℕ) : ℝ) ^ (1 / (d - 1) : ℝ) * (#L : ℝ) ^ (d / (d - 1) : ℝ) :=
  le_rpow_of_pow_le hd (ncard_isJoint_pow_le hd hL)

/-- The joints of rank `s` of `n` lines, with real exponents: there are at most
`(2ˢ s!)^{1/(s-1)} n^{s/(s-1)}` (Extension (2) of H. Kaplan, M. Sharir and E. Shustin, *On lines and
joints*, arXiv:0906.0558). -/
theorem ncard_isJointOfRank_le_rpow (hs : 2 ≤ s) {L : Finset (AffineSubspace K (Fin d → K))}
    (hL : ∀ ℓ ∈ L, finrank K ℓ.direction = 1) :
    ({a | IsJointOfRank s L a}.ncard : ℝ) ≤
      ((2 ^ s * s.factorial : ℕ) : ℝ) ^ (1 / (s - 1) : ℝ) * (#L : ℝ) ^ (s / (s - 1) : ℝ) :=
  le_rpow_of_pow_le hs (ncard_isJointOfRank_pow_le hs hL)

end Upper

/-! ### The grid -/

section Lower

variable [CharZero K]

/-- The line through `a` that is parallel to the axis `i`. -/
private def axisLine (i : Fin d) (a : Fin d → K) : AffineSubspace K (Fin d → K) :=
  AffineSubspace.mk' a (span K {Pi.single i 1})

omit [CharZero K] in
private theorem finrank_axisLine (i : Fin d) (a : Fin d → K) :
    finrank K (axisLine i a).direction = 1 := by
  rw [axisLine, AffineSubspace.direction_mk', finrank_span_singleton]
  simp

omit [CharZero K] in
private theorem mem_axisLine {i : Fin d} {a x : Fin d → K} (h : ∀ j, j ≠ i → x j = a j) :
    x ∈ axisLine i a := by
  rw [axisLine, AffineSubspace.mem_mk', mem_span_singleton]
  refine ⟨x i - a i, funext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, h j hj]

omit [CharZero K] in
private theorem infinite_lines [Infinite K] (hd : 2 ≤ d) :
    {ℓ : AffineSubspace K (Fin d → K) | finrank K ℓ.direction = 1}.Infinite := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  refine Set.infinite_of_injective_forall_mem (f := fun c : K => axisLine i (Pi.single j c))
    (fun c c' h => ?_) fun c => finrank_axisLine _ _
  have h1 : Pi.single j c ∈ axisLine i (Pi.single j c' : Fin d → K) := by
    rw [← show axisLine i (Pi.single j c) = axisLine i (Pi.single j c' : Fin d → K) from h]
    exact AffineSubspace.self_mem_mk' _ _
  rw [axisLine, AffineSubspace.mem_mk', mem_span_singleton] at h1
  obtain ⟨t, ht⟩ := h1
  have := congrFun ht j
  simp only [Pi.smul_apply, vsub_eq_sub, Pi.sub_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne hij.symm, smul_zero] at this
  exact (sub_eq_zero.1 this.symm)

/-- **The grid** (H. Kaplan, M. Sharir and E. Shustin, *On lines and joints*, arXiv:0906.0558). For
`d ≥ 2` and `n ≥ d k^{d-1}` there are `n` lines in `Kᵈ` with at least `kᵈ` joints: the lines
parallel to the axes through the points of a grid with `kᵈ` points, and further lines. -/
theorem exists_lines_pow_le_ncard_isJoint (hd : 2 ≤ d) {k n : ℕ} (hn : d * k ^ (d - 1) ≤ n) :
    ∃ L : Finset (AffineSubspace K (Fin d → K)), #L = n ∧
      (∀ ℓ ∈ L, finrank K ℓ.direction = 1) ∧ k ^ d ≤ {a | IsJoint L a}.ncard := by
  classical
  have : Infinite K := Infinite.of_injective ((↑) : ℕ → K) Nat.cast_injective
  let g : (Σ i : Fin d, {j // j ≠ i} → Fin k) → AffineSubspace K (Fin d → K) := fun p =>
    axisLine p.1 fun j => if h : j ≠ p.1 then ((p.2 ⟨j, h⟩ : ℕ) : K) else 0
  let L₀ := univ.image g
  have hc₀ : #L₀ ≤ n := by
    refine card_image_le.trans (le_trans ?_ hn)
    simp [Fintype.card_subtype_compl]
  obtain ⟨L₁, hL₁, hc₁⟩ := ((infinite_lines (K := K) hd).sdiff
    L₀.finite_toSet).exists_subset_card_eq (n - #L₀)
  have hdisj : Disjoint L₀ L₁ := disjoint_right.2 fun ℓ hℓ => fun h => (hL₁ hℓ).2 h
  have hL : ∀ ℓ ∈ L₀ ∪ L₁, finrank K ℓ.direction = 1 := by
    intro ℓ hℓ
    rcases mem_union.1 hℓ with hℓ | hℓ
    · obtain ⟨p, -, rfl⟩ := mem_image.1 hℓ
      exact finrank_axisLine _ _
    · exact (hL₁ hℓ).1
  refine ⟨L₀ ∪ L₁, by rw [card_union_of_disjoint hdisj]; omega, hL, ?_⟩
  let P : Finset (Fin d → K) := univ.image fun (x : Fin d → Fin k) j => ((x j : ℕ) : K)
  have hP : #P = k ^ d := by
    rw [card_image_of_injective, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    intro x y hxy
    funext j
    exact Fin.ext (Nat.cast_injective (congrFun hxy j))
  rw [← hP, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun a ha => ?_) (finite_isJoint hd hL)
  obtain ⟨x, -, rfl⟩ := mem_image.1 (mem_coe.1 ha)
  refine (isJoint_iff_iSup_direction_eq_top hL).2 (eq_top_iff.2 ?_)
  rw [← (Pi.basisFun K (Fin d)).span_eq, span_le]
  rintro _ ⟨i, rfl⟩
  refine mem_iSup_of_mem (g ⟨i, fun j => x j⟩) (mem_iSup_of_mem
    (mem_union_left _ (mem_image_of_mem _ (mem_univ _))) (mem_iSup_of_mem ?_ ?_))
  · exact mem_axisLine fun j hj => by simp [hj]
  · simp only [g, axisLine, AffineSubspace.direction_mk', Pi.basisFun_apply]
    exact mem_span_singleton_self _

end Lower

/-! ### The order of magnitude -/

/-- The largest number of joints of a set of `n` lines in `ℝᵈ`. -/
noncomputable def maxJoints (d n : ℕ) : ℕ :=
  sSup {m | ∃ L : Finset (AffineSubspace ℝ (Fin d → ℝ)), #L = n ∧
    (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ {a | IsJoint L a}.ncard = m}

private theorem bddAbove_joints (hd : 2 ≤ d) (n : ℕ) :
    BddAbove {m | ∃ L : Finset (AffineSubspace ℝ (Fin d → ℝ)), #L = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ {a | IsJoint L a}.ncard = m} := by
  refine ⟨2 ^ d * d.factorial * n ^ d, ?_⟩
  rintro m ⟨L, rfl, hL, rfl⟩
  exact (Nat.le_self_pow (by omega) _).trans (ncard_isJoint_pow_le hd hL)

/-- The number of joints of `n` lines in `ℝᵈ` is at most `maxJoints d n`. -/
theorem ncard_isJoint_le_maxJoints (hd : 2 ≤ d) {L : Finset (AffineSubspace ℝ (Fin d → ℝ))}
    (hL : ∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) : {a | IsJoint L a}.ncard ≤ maxJoints d #L :=
  le_csSup (bddAbove_joints hd _) ⟨L, rfl, hL, rfl⟩

/-- The maximum in the definition of `maxJoints` is attained. -/
theorem exists_ncard_isJoint_eq_maxJoints (hd : 2 ≤ d) (n : ℕ) :
    ∃ L : Finset (AffineSubspace ℝ (Fin d → ℝ)), #L = n ∧
      (∀ ℓ ∈ L, finrank ℝ ℓ.direction = 1) ∧ {a | IsJoint L a}.ncard = maxJoints d n := by
  refine Nat.sSup_mem ?_ (bddAbove_joints hd n)
  obtain ⟨L, h1, h2, -⟩ := exists_lines_pow_le_ncard_isJoint (K := ℝ) hd (k := 0) (n := n)
    (by rw [zero_pow (by omega)]; exact Nat.zero_le _)
  exact ⟨_, L, h1, h2, rfl⟩

/-- **Upper bound** for the largest number of joints of `n` lines in `ℝᵈ`. -/
theorem maxJoints_le_rpow (hd : 2 ≤ d) (n : ℕ) : (maxJoints d n : ℝ) ≤
    ((2 ^ d * d.factorial : ℕ) : ℝ) ^ (1 / (d - 1) : ℝ) * (n : ℝ) ^ (d / (d - 1) : ℝ) := by
  obtain ⟨L, rfl, hL, h⟩ := exists_ncard_isJoint_eq_maxJoints hd n
  rw [← h]
  exact ncard_isJoint_le_rpow hd hL

/-- **Lower bound** for the largest number of joints of `n ≥ d` lines in `ℝᵈ`. -/
theorem rpow_le_maxJoints (hd : 2 ≤ d) {n : ℕ} (hn : d ≤ n) :
    ((1 / 2) ^ d * (1 / d : ℝ) ^ (d / (d - 1) : ℝ)) * (n : ℝ) ^ (d / (d - 1) : ℝ) ≤
      maxJoints d n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hd2 : (0 : ℝ) < d - 1 := by
    rw [← hd1]
    exact_mod_cast (by omega : 0 < d - 1)
  set x : ℝ := (n / d : ℝ) ^ (1 / (d - 1) : ℝ) with hx
  have hnd : (1 : ℝ) ≤ n / d := (one_le_div hd0).2 (by exact_mod_cast hn)
  have hx1 : 1 ≤ x := Real.one_le_rpow hnd (by positivity)
  set k := ⌊x⌋₊ with hk
  have hkx : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hk1 : 1 ≤ k := Nat.one_le_floor_iff _ |>.2 hx1
  have hk2 : x / 2 ≤ k := by
    have h1 := Nat.lt_floor_add_one x
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hkn : d * k ^ (d - 1) ≤ n := by
    have h1 : (k : ℝ) ^ (d - 1) ≤ n / d := by
      calc (k : ℝ) ^ (d - 1) ≤ x ^ (d - 1) := by gcongr
        _ = n / d := by
          rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hd1,
            one_div_mul_cancel hd2.ne', Real.rpow_one]
    rw [le_div_iff₀ hd0] at h1
    have : ((d * k ^ (d - 1) : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨L, hLn, hL, hle⟩ := exists_lines_pow_le_ncard_isJoint (K := ℝ) hd hkn
  have h1 : ((k ^ d : ℕ) : ℝ) ≤ maxJoints d n := by
    rw [← hLn]
    exact_mod_cast hle.trans (ncard_isJoint_le_maxJoints hd hL)
  refine le_trans ?_ h1
  calc (1 / 2) ^ d * (1 / d : ℝ) ^ (d / (d - 1) : ℝ) * (n : ℝ) ^ (d / (d - 1) : ℝ)
      = (x / 2) ^ d := by
        rw [div_pow x, hx, ← Real.rpow_mul_natCast (by positivity), one_div_mul_eq_div,
          div_eq_mul_one_div (n : ℝ), Real.mul_rpow (by positivity) (by positivity), one_div_pow]
        ring
    _ ≤ (k : ℝ) ^ d := by gcongr
    _ = _ := by push_cast; rfl

/-- **Theorem 1 of Kaplan, Sharir and Shustin** (*On lines and joints*, arXiv:0906.0558). The
largest number of joints of a set of `n` lines in `ℝᵈ` is `Θ(n^{d/(d-1)})`. The paper assumes
`d ≥ 3`; the theorem holds for `d = 2` as well. -/
theorem maxJoints_isTheta (hd : 2 ≤ d) :
    (fun n : ℕ => (maxJoints d n : ℝ)) =Θ[Filter.atTop]
      fun n : ℕ => (n : ℝ) ^ (d / (d - 1) : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  constructor
  · refine Asymptotics.IsBigO.of_bound (((2 ^ d * d.factorial : ℕ) : ℝ) ^ (1 / (d - 1) : ℝ))
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact maxJoints_le_rpow hd n
  · have hc : (0 : ℝ) < (1 / 2) ^ d * (1 / d : ℝ) ^ (d / (d - 1) : ℝ) := by positivity
    refine Asymptotics.IsBigO.of_bound ((1 / 2) ^ d * (1 / d : ℝ) ^ (d / (d - 1) : ℝ))⁻¹ ?_
    filter_upwards [Filter.eventually_ge_atTop d] with n hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact rpow_le_maxJoints hd hn

end TopComb
