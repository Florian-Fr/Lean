module

public import TopComb.EquivariantHomotopy.RelativeHomotopySets.HomotopyLifting

/-!
# The mapping path space of an equivariant homotopy equivalence

Let `p : Y → Z` be a `G`-homotopy equivalence with inverse `q` and `G`-homotopies `α : id ≃ q p` and
`β : p q ≃ id`. The mapping path space of `p` consists of the pairs `(y, ω)` with a path `ω` from
`p y` to `z`. It contracts over `Z`, equivariantly, to the section `z ↦ (q z, β z)`
(`TopComb.nonempty_liftContraction_of_equiv`).

For the contraction let `λ` be the loop at `p y` which first runs through `p α (y)` and then through
`β (p y)`. The path `ω` is homotopic to `λ λ⁻¹ ω`. With `ω' = λ⁻¹ ω` the naturality of `β` replaces
`λ ω'` by `p α (y)`, `p q ω'`, `β z`. Now the starting point slides along `α (y)` and `q ω'` to
`q z`.
-/

public section

noncomputable section

open Set Topology unitInterval TauCeti

namespace TopComb

/-- The projection of the real line to the unit interval. -/
private def clip (r : ℝ) : I := projIcc 0 1 zero_le_one r

private theorem continuous_clip : Continuous clip :=
  continuous_projIcc (h := zero_le_one)

private theorem clip_zero {r : ℝ} (h : r ≤ 0) : clip r = 0 := projIcc_of_le_left _ h

private theorem clip_one {r : ℝ} (h : 1 ≤ r) : clip r = 1 := projIcc_of_right_le _ h

private theorem clip_coe (r : I) : clip r = r := projIcc_val _ r

private theorem clip_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clip r : ℝ) = r :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h0, h1⟩)

variable {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]

namespace EquivalenceContraction

variable (p : C(Y, Z)) (α : C(I × Y, Y)) (β : C(I × Z, Z))

/-- The loop `λ` at `p y`. -/
private def loop (y : Y) (r : I) : Z :=
  if (r : ℝ) ≤ 1 / 2 then p (α (clip (2 * r), y)) else β (clip (2 * r - 1), p y)

/-- The path `λ⁻¹ ω`. -/
private def corrected (m : MappingPathSpace p) (v : I) : Z :=
  if (v : ℝ) ≤ 1 / 2 then loop p α β m.val.1 (σ (clip (2 * v))) else m.val.2 (clip (2 * v - 1))

/-- The time in the loop `λ` along `λ λ⁻¹`. -/
private def foldTime (s : I) : I :=
  clip (min (min (s : ℝ) (1 / 2) + 2 * max 0 ((s : ℝ) - 1 / 2)) (7 - 8 * s))

private def path1 (z : I × MappingPathSpace p × I) : Z :=
  z.2.1.val.2 (clip ((1 + 7 * (z.1 : ℝ)) * z.2.2 - 7 * z.1))

private def path2 (z : I × MappingPathSpace p × I) : Z :=
  if (z.2.2 : ℝ) ≤ 7 / 8 then loop p α β z.2.1.val.1 (clip ((z.1 : ℝ) * foldTime z.2.2))
  else z.2.1.val.2 (clip (8 * z.2.2 - 7))

private def path3 (z : I × MappingPathSpace p × I) : Z :=
  if (z.2.2 : ℝ) ≤ 1 / 2 then p (α (clip (2 * z.2.2), z.2.1.val.1)) else
    β (clip ((1 - (z.1 : ℝ)) * clip (4 * z.2.2 - 2) + z.1 * clip (4 * z.2.2 - 3)),
      corrected p α β z.2.1
        (clip ((1 - (z.1 : ℝ)) * clip (4 * z.2.2 - 3) + z.1 * clip (4 * z.2.2 - 2))))

private def path4 (z : I × MappingPathSpace p × I) : Z :=
  if (z.2.2 : ℝ) ≤ 1 / 2 then p (α (max z.1 (clip (2 * z.2.2)), z.2.1.val.1)) else
    β (clip (4 * z.2.2 - 3), corrected p α β z.2.1 (clip (4 * z.2.2 - 2)))

private def path5 (z : I × MappingPathSpace p × I) : Z :=
  β (clip (4 * z.2.2 - 3), corrected p α β z.2.1 (max z.1 (clip (4 * z.2.2 - 2))))

variable {p α β} {q : C(Z, Y)} (hα0 : ∀ y, α (0, y) = y) (hα1 : ∀ y, α (1, y) = q (p y))
  (hβ0 : ∀ z, β (0, z) = p (q z)) (hβ1 : ∀ z, β (1, z) = z)

include hα0 in
private theorem loop_zero (y : Y) : loop p α β y 0 = p y := by
  rw [loop, ite_eq_left (by norm_num), clip_zero (by simp), hα0]

include hβ1 in
private theorem loop_one (y : Y) : loop p α β y 1 = p y := by
  rw [loop, ite_eq_right (by norm_num), clip_one (by norm_num), hβ1]

include hα1 hβ0 in
private theorem continuous_loop : Continuous fun z : Y × I ↦ loop p α β z.1 z.2 := by
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun z hz ↦ ?_
  · exact p.continuous.comp (α.continuous.comp
      ((continuous_clip.comp (by fun_prop)).prodMk continuous_fst))
  · exact β.continuous.comp ((continuous_clip.comp (by fun_prop)).prodMk (by fun_prop))
  · rw [hz, clip_one (by norm_num), clip_zero (by norm_num), hα1, hβ0]

include hβ1 in
private theorem corrected_zero (m : MappingPathSpace p) : corrected p α β m 0 = p m.val.1 := by
  rw [corrected, ite_eq_left (by norm_num), clip_zero (by simp), symm_zero, loop_one hβ1]

private theorem corrected_one (m : MappingPathSpace p) : corrected p α β m 1 = m.val.2 1 := by
  rw [corrected, ite_eq_right (by norm_num), clip_one (by norm_num)]

include hα0 hα1 hβ0 in
private theorem continuous_corrected :
    Continuous fun z : MappingPathSpace p × I ↦ corrected p α β z.1 z.2 := by
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun z hz ↦ ?_
  · exact (continuous_loop hα1 hβ0).comp ((continuous_fst.subtype_val.fst).prodMk
      (continuous_symm.comp (continuous_clip.comp (by fun_prop))))
  · exact continuous_fst.subtype_val.snd.eval (continuous_clip.comp (by fun_prop))
  · rw [hz, clip_one (by norm_num), clip_zero (by norm_num), symm_one, loop_zero hα0]
    exact z.1.property.symm

private theorem continuous_foldTime : Continuous foldTime := continuous_clip.comp (by fun_prop)

private theorem coe_foldTime {s : I} (h : (s : ℝ) ≤ 7 / 8) : (foldTime s : ℝ) =
    min (min (s : ℝ) (1 / 2) + 2 * max 0 ((s : ℝ) - 1 / 2)) (7 - 8 * s) := by
  have h0 := s.2.1
  refine clip_of_mem (le_min ?_ (by linarith)) ?_
  · have h1 := le_max_left (0 : ℝ) ((s : ℝ) - 1 / 2)
    have h2 : (0 : ℝ) ≤ min (s : ℝ) (1 / 2) := le_min h0 (by norm_num)
    linarith
  · rcases le_total (s : ℝ) (3 / 4) with h1 | h1
    · refine (min_le_left _ _).trans ?_
      have h2 := min_le_right (s : ℝ) (1 / 2)
      have h3 : max 0 ((s : ℝ) - 1 / 2) ≤ 1 / 4 := max_le (by norm_num) (by linarith)
      linarith
    · exact (min_le_right _ _).trans (by linarith)

private theorem continuous_path1 : Continuous (path1 p) :=
  continuous_snd.fst.subtype_val.snd.eval (continuous_clip.comp (by fun_prop))

include hα0 hα1 hβ0 in
private theorem continuous_path2 : Continuous (path2 p α β) := by
  have h := continuous_foldTime
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun z hz ↦ ?_
  · exact (continuous_loop hα1 hβ0).comp ((continuous_snd.fst.subtype_val.fst).prodMk
      (continuous_clip.comp (by fun_prop)))
  · exact continuous_snd.fst.subtype_val.snd.eval (continuous_clip.comp (by fun_prop))
  · have h1 : (foldTime z.2.2 : ℝ) = 0 := by
      rw [coe_foldTime hz.le, hz]
      norm_num
    rw [h1, mul_zero, hz, clip_zero le_rfl, clip_zero (by norm_num), loop_zero hα0]
    exact z.2.1.property.symm

include hα0 hα1 hβ0 hβ1 in
private theorem continuous_path3 : Continuous (path3 p α β) := by
  have h := continuous_clip
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun z hz ↦ ?_
  · exact p.continuous.comp (α.continuous.comp
      ((continuous_clip.comp (by fun_prop)).prodMk continuous_snd.fst.subtype_val.fst))
  · exact β.continuous.comp ((continuous_clip.comp (by fun_prop)).prodMk
      ((continuous_corrected hα0 hα1 hβ0).comp (continuous_snd.fst.prodMk
        (continuous_clip.comp (by fun_prop)))))
  · rw [hz, clip_one (r := 2 * (1 / 2)) (by norm_num), clip_zero (r := 4 * (1 / 2) - 2)
      (by norm_num), clip_zero (r := 4 * (1 / 2) - 3) (by norm_num), hα1]
    simp only [Icc.coe_zero, mul_zero, add_zero]
    rw [clip_zero le_rfl, corrected_zero hβ1, hβ0]

include hα0 hα1 hβ0 hβ1 in
private theorem continuous_path4 : Continuous (path4 p α β) := by
  refine continuous_if_le (by fun_prop) continuous_const (Continuous.continuousOn ?_)
    (Continuous.continuousOn ?_) fun z hz ↦ ?_
  · exact p.continuous.comp (α.continuous.comp ((continuous_fst.max
      (continuous_clip.comp (by fun_prop))).prodMk continuous_snd.fst.subtype_val.fst))
  · exact β.continuous.comp ((continuous_clip.comp (by fun_prop)).prodMk
      ((continuous_corrected hα0 hα1 hβ0).comp (continuous_snd.fst.prodMk
        (continuous_clip.comp (by fun_prop)))))
  · rw [hz, clip_one (r := 2 * (1 / 2)) (by norm_num), clip_zero (r := 4 * (1 / 2) - 2)
      (by norm_num), clip_zero (r := 4 * (1 / 2) - 3) (by norm_num),
      max_eq_right (show z.1 ≤ 1 from le_one'), hα1, corrected_zero hβ1, hβ0]

include hα0 hα1 hβ0 in
private theorem continuous_path5 : Continuous (path5 p α β) :=
  β.continuous.comp ((continuous_clip.comp (by fun_prop)).prodMk
    ((continuous_corrected hα0 hα1 hβ0).comp (continuous_snd.fst.prodMk
      (continuous_fst.max (continuous_clip.comp (by fun_prop))))))

/-! ### The matching of the five steps -/

private theorem path1_zero (m : MappingPathSpace p) (s : I) : path1 p (0, m, s) = m.val.2 s := by
  simp [path1, clip_coe]

include hα0 in
private theorem path2_zero (m : MappingPathSpace p) (s : I) :
    path2 p α β (0, m, s) = path1 p (1, m, s) := by
  have h : (1 + 7 * ((1 : I) : ℝ)) * s - 7 * ((1 : I) : ℝ) = 8 * s - 7 := by
    rw [Icc.coe_one]
    ring
  rw [path1, path2, h]
  split_ifs with hs
  · rw [Icc.coe_zero, zero_mul, clip_zero le_rfl, loop_zero hα0,
      clip_zero (by linarith)]
    exact m.property.symm
  · rfl

include hβ1 in
private theorem path3_zero (m : MappingPathSpace p) (s : I) :
    path3 p α β (0, m, s) = path2 p α β (1, m, s) := by
  have h (a b : I) : clip ((1 - ((0 : I) : ℝ)) * a + ((0 : I) : ℝ) * b) = a := by
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, clip_coe]
  have h' (a : I) : clip (((1 : I) : ℝ) * a) = a := by rw [Icc.coe_one, one_mul, clip_coe]
  rw [path2, path3, h, h, h']
  dsimp only
  by_cases h1 : (s : ℝ) ≤ 1 / 2
  · have hf : (foldTime s : ℝ) = s := by
      rw [coe_foldTime (by linarith), min_eq_left h1, max_eq_left (by linarith), mul_zero, add_zero,
        min_eq_left (by linarith)]
    rw [ite_eq_left h1, ite_eq_left (by linarith), loop, hf, ite_eq_left h1]
  rw [ite_eq_right h1]
  by_cases h2 : (s : ℝ) ≤ 3 / 4
  · have hf : (foldTime s : ℝ) = 2 * s - 1 / 2 := by
      rw [coe_foldTime (by linarith), min_eq_right (show (1 / 2 : ℝ) ≤ s by linarith),
        max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    rw [ite_eq_left (by linarith), loop, hf, ite_eq_right (by linarith),
      clip_zero (r := 4 * (s : ℝ) - 3) (by linarith), corrected_zero hβ1]
    congr 3
    ring
  rw [clip_one (r := 4 * (s : ℝ) - 2) (by linarith), hβ1, corrected,
    clip_of_mem (r := 4 * (s : ℝ) - 3) (by linarith) (by linarith [s.2.2])]
  by_cases h3 : (s : ℝ) ≤ 7 / 8
  · have hf : foldTime s = σ (clip (2 * (4 * (s : ℝ) - 3))) := by
      refine Subtype.ext ?_
      rw [coe_foldTime h3, coe_symm_eq, clip_of_mem (by linarith) (by linarith),
        min_eq_right (show (1 / 2 : ℝ) ≤ s by linarith), max_eq_right (by linarith),
        min_eq_right (by linarith)]
      ring
    rw [ite_eq_left (by linarith), ite_eq_left h3, hf]
  · rw [ite_eq_right (by linarith), ite_eq_right h3]
    congr 2
    ring

private theorem path4_zero (m : MappingPathSpace p) (s : I) :
    path4 p α β (0, m, s) = path3 p α β (1, m, s) := by
  have h (a b : I) : clip ((1 - ((1 : I) : ℝ)) * a + ((1 : I) : ℝ) * b) = b := by
    rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, clip_coe]
  rw [path4, path3, h, h]
  dsimp only
  rw [max_eq_right (show 0 ≤ clip (2 * (s : ℝ)) from nonneg')]

include hα1 hβ0 hβ1 in
private theorem path5_zero (m : MappingPathSpace p) (s : I) :
    path5 p α β (0, m, s) = path4 p α β (1, m, s) := by
  rw [path5, path4]
  dsimp only
  rw [max_eq_right (show 0 ≤ clip (4 * (s : ℝ) - 2) from nonneg')]
  split_ifs with hs
  · rw [clip_zero (r := 4 * (s : ℝ) - 3) (by linarith),
      clip_zero (r := 4 * (s : ℝ) - 2) (by linarith), corrected_zero hβ1, hβ0,
      max_eq_left (show clip (2 * (s : ℝ)) ≤ 1 from le_one'), hα1]
  · rfl

private theorem path5_one (m : MappingPathSpace p) (s : I) :
    path5 p α β (1, m, s) = β (clip (4 * s - 3), m.val.2 1) := by
  rw [path5]
  dsimp only
  rw [max_eq_left (show clip (4 * (s : ℝ) - 2) ≤ 1 from le_one'), corrected_one]

/-! ### Starting points and endpoints -/

private theorem path1_ends (b : I) (m : MappingPathSpace p) :
    path1 p (b, m, 0) = p m.val.1 ∧ path1 p (b, m, 1) = m.val.2 1 := by
  have hb := b.2.1
  refine ⟨?_, ?_⟩
  · rw [path1, clip_zero (by simp only [Icc.coe_zero]; linarith)]
    exact m.property
  · rw [path1, clip_one (by simp only [Icc.coe_one]; linarith)]

include hα0 in
private theorem path2_ends (b : I) (m : MappingPathSpace p) :
    path2 p α β (b, m, 0) = p m.val.1 ∧ path2 p α β (b, m, 1) = m.val.2 1 := by
  refine ⟨?_, ?_⟩
  · have hf : (foldTime 0 : ℝ) = 0 := by
      rw [coe_foldTime (by norm_num)]
      norm_num
    rw [path2, ite_eq_left (by norm_num), hf, mul_zero, clip_zero le_rfl, loop_zero hα0]
  · rw [path2, ite_eq_right (by norm_num), clip_one (by norm_num)]

include hα0 hβ1 in
private theorem path3_ends (b : I) (m : MappingPathSpace p) :
    path3 p α β (b, m, 0) = p m.val.1 ∧ path3 p α β (b, m, 1) = m.val.2 1 := by
  refine ⟨?_, ?_⟩
  · rw [path3, ite_eq_left (by norm_num), clip_zero (by simp), hα0]
  · rw [path3, ite_eq_right (by norm_num), clip_one (r := 4 * ((1 : I) : ℝ) - 2) (by norm_num),
      clip_one (r := 4 * ((1 : I) : ℝ) - 3) (by norm_num), clip_one (by simp), hβ1, corrected_one]

include hβ1 in
private theorem path4_ends (b : I) (m : MappingPathSpace p) :
    path4 p α β (b, m, 0) = p (α (b, m.val.1)) ∧ path4 p α β (b, m, 1) = m.val.2 1 := by
  refine ⟨?_, ?_⟩
  · rw [path4, ite_eq_left (by norm_num), clip_zero (by simp),
      max_eq_left (show 0 ≤ b from nonneg')]
  · rw [path4, ite_eq_right (by norm_num), clip_one (r := 4 * ((1 : I) : ℝ) - 2) (by norm_num),
      clip_one (r := 4 * ((1 : I) : ℝ) - 3) (by norm_num), hβ1, corrected_one]

include hβ0 hβ1 in
private theorem path5_ends (b : I) (m : MappingPathSpace p) :
    path5 p α β (b, m, 0) = p (q (corrected p α β m b)) ∧
      path5 p α β (b, m, 1) = m.val.2 1 := by
  refine ⟨?_, ?_⟩
  · rw [path5, clip_zero (r := 4 * ((0 : I) : ℝ) - 3) (by norm_num),
      clip_zero (r := 4 * ((0 : I) : ℝ) - 2) (by norm_num), max_eq_left (show 0 ≤ b from nonneg'),
      hβ0]
  · rw [path5, clip_one (r := 4 * ((1 : I) : ℝ) - 2) (by norm_num),
      clip_one (r := 4 * ((1 : I) : ℝ) - 3) (by norm_num), max_eq_right (show b ≤ 1 from le_one'),
      hβ1, corrected_one]

/-! ### Equivariance -/

section Equivariance

variable {G : Type*} [Group G] [MulAction G Y] [MulAction G Z] [ContinuousConstSMul G Z]
  (hp : ∀ (g : G) y, p (g • y) = g • p y)
  (hαG : ∀ (g : G) t y, α (t, g • y) = g • α (t, y))
  (hβG : ∀ (g : G) t z, β (t, g • z) = g • β (t, z))

omit [ContinuousConstSMul G Z] in
include hp hαG hβG in
private theorem loop_smul (g : G) (y : Y) (r : I) :
    loop p α β (g • y) r = g • loop p α β y r := by
  rw [loop, loop]
  split_ifs
  · rw [hαG, hp]
  · rw [hp, hβG]

include hαG hβG in
private theorem corrected_smul (g : G) (m : MappingPathSpace p) (v : I) :
    corrected p α β (smulPath p hp g m) v = g • corrected p α β m v := by
  rw [corrected, corrected]
  split_ifs
  · exact loop_smul hp hαG hβG g _ _
  · rfl

include hαG hβG in
private theorem path2_smul (g : G) (b : I) (m : MappingPathSpace p) (s : I) :
    path2 p α β (b, smulPath p hp g m, s) = g • path2 p α β (b, m, s) := by
  rw [path2, path2]
  split_ifs
  · exact loop_smul hp hαG hβG g _ _
  · rfl

include hαG hβG in
private theorem path3_smul (g : G) (b : I) (m : MappingPathSpace p) (s : I) :
    path3 p α β (b, smulPath p hp g m, s) = g • path3 p α β (b, m, s) := by
  rw [path3, path3]
  split_ifs
  · exact (congrArg p (hαG g _ _)).trans (hp g _)
  · rw [corrected_smul hp hαG hβG, hβG]

include hαG hβG in
private theorem path4_smul (g : G) (b : I) (m : MappingPathSpace p) (s : I) :
    path4 p α β (b, smulPath p hp g m, s) = g • path4 p α β (b, m, s) := by
  rw [path4, path4]
  split_ifs
  · exact (congrArg p (hαG g _ _)).trans (hp g _)
  · rw [corrected_smul hp hαG hβG, hβG]

include hαG hβG in
private theorem path5_smul (g : G) (b : I) (m : MappingPathSpace p) (s : I) :
    path5 p α β (b, smulPath p hp g m, s) = g • path5 p α β (b, m, s) := by
  rw [path5, path5, corrected_smul hp hαG hβG, hβG]

end Equivariance

end EquivalenceContraction

open EquivalenceContraction in
/-- **Equivariant homotopy equivalences.** Let `p : Y → Z` be a `G`-homotopy equivalence with
`G`-homotopy inverse `q` and `G`-homotopies `α : id ≃ q p` and `β : p q ≃ id`. Then the mapping path
space of `p` contracts over `Z` equivariantly to a section. The contraction does not depend on the
point of the parameter space `E`. -/
theorem nonempty_liftContraction_of_equiv {G : Type*} [Group G] [MulAction G Y] [MulAction G Z]
    [ContinuousConstSMul G Z] {p : C(Y, Z)}
    (hp : ∀ (g : G) y, p (g • y) = g • p y) {q : C(Z, Y)} (hq : ∀ (g : G) z, q (g • z) = g • q z)
    (α : C(I × Y, Y)) (hαG : ∀ (g : G) t y, α (t, g • y) = g • α (t, y))
    (hα0 : ∀ y, α (0, y) = y) (hα1 : ∀ y, α (1, y) = q (p y)) (β : C(I × Z, Z))
    (hβG : ∀ (g : G) t z, β (t, g • z) = g • β (t, z)) (hβ0 : ∀ z, β (0, z) = p (q z))
    (hβ1 : ∀ z, β (1, z) = z) (E : Type*) [TopologicalSpace E] [MulAction G E] :
    Nonempty (LiftContraction p hp E) := by
  let P := MappingPathSpace p
  let mk (a : I × P → Y) (w : I × P × I → Z) (ha : Continuous a) (hw : Continuous w)
      (h : ∀ b m, w (b, m, 0) = p (a (b, m))) : C(I × P, P) :=
    ⟨fun z ↦ ⟨(a z, ⟨fun s ↦ w (z.1, z.2, s), by fun_prop⟩), h z.1 z.2⟩, by
      refine (ha.prodMk ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact hw.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))⟩
  let Q (f : C(P, P)) : Prop := (∀ m, (f m).val.2 1 = m.val.2 1) ∧
    ∀ (g : G) m, f (smulPath p hp g m) = smulPath p hp g (f m)
  have hcor := continuous_corrected (p := p) hα0 hα1 hβ0
  have hy : Continuous fun z : I × P ↦ z.2.val.1 := continuous_snd.subtype_val.fst
  let H₁ := mk (fun z ↦ z.2.val.1) (path1 p) hy continuous_path1 fun b m ↦ (path1_ends b m).1
  let H₂ := mk (fun z ↦ z.2.val.1) (path2 p α β) hy (continuous_path2 hα0 hα1 hβ0)
    fun b m ↦ (path2_ends hα0 b m).1
  let H₃ := mk (fun z ↦ z.2.val.1) (path3 p α β) hy (continuous_path3 hα0 hα1 hβ0 hβ1)
    fun b m ↦ (path3_ends hα0 hβ1 b m).1
  let H₄ := mk (fun z ↦ α (z.1, z.2.val.1)) (path4 p α β) (α.continuous.comp
    (continuous_fst.prodMk hy)) (continuous_path4 hα0 hα1 hβ0 hβ1) fun b m ↦ (path4_ends hβ1 b m).1
  let H₅ := mk (fun z ↦ q (corrected p α β z.2 z.1)) (path5 p α β) (q.continuous.comp
    (hcor.comp continuous_swap)) (continuous_path5 hα0 hα1 hβ0) fun b m ↦ (path5_ends hβ0 hβ1 b m).1
  let at' (H : C(I × P, P)) (b : I) : C(P, P) := H.comp ⟨fun m ↦ (b, m), by fun_prop⟩
  let W (H H' : C(I × P, P)) (h : ∀ m, H' (0, m) = H (1, m)) (hQ : ∀ b, Q (at' H b)) :
      ContinuousMap.HomotopyWith (at' H 0) (at' H' 0) Q :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun m ↦ (h m).symm
      prop' := hQ }
  have h12 (m : P) : H₂ (0, m) = H₁ (1, m) := Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s ↦ path2_zero hα0 m s))
  have h23 (m : P) : H₃ (0, m) = H₂ (1, m) := Subtype.ext (Prod.ext rfl
    (ContinuousMap.ext fun s ↦ path3_zero hβ1 m s))
  have h34 (m : P) : H₄ (0, m) = H₃ (1, m) := Subtype.ext (Prod.ext (hα0 _)
    (ContinuousMap.ext fun s ↦ path4_zero m s))
  have h45 (m : P) : H₅ (0, m) = H₄ (1, m) := Subtype.ext (Prod.ext
    ((congrArg q (corrected_zero hβ1 m)).trans (hα1 _).symm)
    (ContinuousMap.ext fun s ↦ path5_zero hα1 hβ0 hβ1 m s))
  have hQ₁ (b : I) : Q (at' H₁ b) := ⟨fun m ↦ (path1_ends b m).2, fun _ _ ↦ rfl⟩
  have hQ₂ (b : I) : Q (at' H₂ b) := ⟨fun m ↦ (path2_ends hα0 b m).2, fun g m ↦
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ path2_smul hp hαG hβG g b m s))⟩
  have hQ₃ (b : I) : Q (at' H₃ b) := ⟨fun m ↦ (path3_ends hα0 hβ1 b m).2, fun g m ↦
    Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun s ↦ path3_smul hp hαG hβG g b m s))⟩
  have hQ₄ (b : I) : Q (at' H₄ b) := ⟨fun m ↦ (path4_ends hβ1 b m).2, fun g m ↦
    Subtype.ext (Prod.ext (hαG g b _) (ContinuousMap.ext fun s ↦ path4_smul hp hαG hβG g b m s))⟩
  have hQ₅ (b : I) : Q (at' H₅ b) := ⟨fun m ↦ (path5_ends hβ0 hβ1 b m).2, fun g m ↦
    Subtype.ext (Prod.ext ((congrArg q (corrected_smul hp hαG hβG g m b)).trans (hq g _))
      (ContinuousMap.ext fun s ↦ path5_smul hp hαG hβG g b m s))⟩
  let W₅ : ContinuousMap.HomotopyWith (at' H₅ 0) (at' H₅ 1) Q :=
    { toFun := H₅
      continuous_toFun := H₅.continuous
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      prop' := hQ₅ }
  let K := (((W H₁ H₂ h12 hQ₁).trans (W H₂ H₃ h23 hQ₂)).trans
    ((W H₃ H₄ h34 hQ₃).trans (W H₄ H₅ h45 hQ₄))).trans W₅
  let s : C(Z, P) := ⟨fun z ↦ ⟨(q z, ⟨fun s ↦ β (clip (4 * s - 3), z), β.continuous.comp
      ((continuous_clip.comp (by fun_prop)).prodMk continuous_const)⟩), by
        change β (clip (4 * ((0 : I) : ℝ) - 3), z) = _
        rw [clip_zero (by norm_num), hβ0]⟩, by
    refine (q.continuous.prodMk ?_).subtype_mk _
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact β.continuous.comp ((continuous_clip.comp (by fun_prop)).prodMk continuous_fst)⟩
  have hK1 (m : P) : K (1, m) = s (m.val.2 1) := (K.map_one_left m).trans
    (Subtype.ext (Prod.ext (congrArg q (corrected_one m))
      (ContinuousMap.ext fun t ↦ path5_one m t)))
  exact ⟨{
    toFun := ⟨fun z ↦ K (z.1, z.2.2), K.continuous.comp
      (continuous_fst.prodMk continuous_snd.snd)⟩
    section' := s
    endpoint_section := fun z ↦ by
      change β (clip (4 * ((1 : I) : ℝ) - 3), z) = _
      rw [clip_one (by norm_num), hβ1]
    map_smul := fun g t _ m ↦ (K.prop' t).2 g m
    map_zero := fun _ m ↦ (K.map_zero_left m).trans (Subtype.ext (Prod.ext rfl
      (ContinuousMap.ext fun t ↦ path1_zero m t)))
    map_one := fun _ m m' h ↦ by
      change K (1, m) = K (1, m')
      rw [hK1, hK1, h]
    endpoint := fun t _ m ↦ (K.prop' t).1 m }⟩

end TopComb
