module

public import VietorisThickening.Coupling
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# The good cover `M_𝒰` of a Vietoris thickening: Section 3 of arXiv:2206.08812

For a cover `𝒰 = (U i)_{i : ι}` of `X` by nonempty sets, the sets `M_{U i}` of laws supported in
`U i` cover the Vietoris thickening `𝒱^m(𝒰)` (`iUnion_mCover`). An intersection of finitely many
of them is `M` of the intersection of the `U i` (`iInter_mCover`), which is contractible when it is
nonempty (`contractibleSpace_iInter_mCover`), by the linear homotopy to a Dirac mass
(`contractibleSpace_M`). So `M_𝒰` is a good cover with the nerve of `𝒰` (`nerve_mCover`). It need
not be open: if `x ∈ U i`, `y ∉ U i` and `{x, y}` lies in a set of the cover, the laws
`(1 − ε) δ_x + ε δ_y ∉ M_{U i}` converge to `δ_x ∈ M_{U i}` (`not_isOpen_mCover`, the paper's
footnote).

The general tools: two maps into a set of laws that contains their linear homotopy are homotopic
(`homotopic_of_mix`), and a set of laws inside the thickening `K^m` of a complex is homeomorphic to
its preimage in `K^m` (`preimageHomeomorph`).
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability unitInterval

namespace VietorisThickening

variable {X : Type*} [MetricSpace X]

/-- Two maps into a set `S` of finite laws are homotopic in `S` when their linear homotopy stays
in `S`. -/
theorem homotopic_of_mix {Z : Type*} [TopologicalSpace Z] {S : Set (FiniteProbability X)}
    (f g : C(Z, S)) (h : ∀ z (t : I), mix t (f z).1 (g z).1 ∈ S) : f.Homotopic g := by
  have hc : Continuous fun q : I × Z => mix q.1 (f q.2).1 (g q.2).1 := by
    have h1 : Continuous fun q : I × Z => (q.1, (f q.2).1, (g q.2).1) :=
      continuous_fst.prodMk ((continuous_subtype_val.comp (f.continuous.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
    have h2 := (FiniteProbability.continuous_mix (X := X)).comp h1
    exact h2
  exact ⟨{ toFun := fun q => ⟨mix q.1 (f q.2).1 (g q.2).1, h q.2 q.1⟩
           continuous_toFun := hc.subtype_mk _
           map_zero_left := fun z => Subtype.ext (mix_zero _ _)
           map_one_left := fun z => Subtype.ext (mix_one _ _) }⟩

/-- A set of laws containing a Dirac mass and the linear homotopy from each of its laws to that
Dirac mass is contractible. -/
theorem contractibleSpace_of_mix_dirac {S : Set (FiniteProbability X)} {y : X}
    (hy : dirac y ∈ S) (h : ∀ μ ∈ S, ∀ t : I, mix t μ (dirac y) ∈ S) : ContractibleSpace S := by
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨⟨_, hy⟩, homotopic_of_mix _ _ fun μ t => h μ.1 μ.2 t⟩

/-- `M_Y` is contractible for nonempty `Y`. -/
theorem contractibleSpace_M {Y : Set X} (hY : Y.Nonempty) : ContractibleSpace (M Y) := by
  obtain ⟨y, hy⟩ := hY
  refine contractibleSpace_of_mix_dirac (dirac_mem_M.mpr hy) fun μ hμ t => ?_
  refine (support_mix_subset t μ (dirac y)).trans (union_subset hμ ?_)
  simpa [FiniteProbability.support_dirac] using hy

section Preimage

variable {S' : Type*} [SetLike S' (Finset X)] {K : S'}

/-- A set of laws whose supports are faces of `K` is homeomorphic to its preimage in `K^m`. -/
def preimageHomeomorph (S : Set (FiniteProbability X)) (hS : ∀ μ ∈ S, μ.weights.support ∈ K) :
    (Subtype.val ⁻¹' S : Set (ComplexThickening K)) ≃ₜ S where
  toFun μ := ⟨μ.1.1, μ.2⟩
  invFun μ := ⟨⟨μ.1, hS μ.1 μ.2⟩, μ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem contractibleSpace_preimage {S : Set (FiniteProbability X)}
    (hS : ∀ μ ∈ S, μ.weights.support ∈ K) [ContractibleSpace S] :
    ContractibleSpace (Subtype.val ⁻¹' S : Set (ComplexThickening K)) :=
  (preimageHomeomorph S hS).toHomotopyEquiv.contractibleSpace

end Preimage

variable {ι : Type*}

omit [MetricSpace X] in
/-- The sets `M_{U i}` inside the Vietoris thickening. -/
def mCover (U : ι → Set X) (hU : ⋃ i, U i = univ) (i : ι) : Set (Thickening U hU) :=
  Subtype.val ⁻¹' M (U i)

omit [MetricSpace X] in
theorem mem_mCover {U : ι → Set X} {hU : ⋃ i, U i = univ} {i : ι} {μ : Thickening U hU} :
    μ ∈ mCover U hU i ↔ (μ.1.weights.support : Set X) ⊆ U i := Iff.rfl

omit [MetricSpace X] in
/-- The sets `M_{U i}` cover `𝒱^m(𝒰)`. -/
theorem iUnion_mCover (U : ι → Set X) (hU : ⋃ i, U i = univ) : ⋃ i, mCover U hU i = univ :=
  eq_univ_of_forall fun μ => mem_iUnion.mpr (μ.2.2.imp fun _ hi => hi)

omit [MetricSpace X] in
/-- An intersection of the sets `M_{U i}` is `M` of the intersection. -/
theorem iInter_mCover (U : ι → Set X) (hU : ⋃ i, U i = univ) (s : Finset ι) :
    ⋂ i ∈ s, mCover U hU i = Subtype.val ⁻¹' M (⋂ i ∈ s, U i) := by
  ext μ
  simp [mem_mCover, mem_M, subset_iInter_iff]

omit [MetricSpace X] in
/-- A law supported in a set of the cover is a point of the Vietoris thickening. -/
theorem support_mem_of_mem_M {U : ι → Set X} {hU : ⋃ i, U i = univ} {Y : Set X} {i : ι}
    (hY : Y ⊆ U i) {μ : FiniteProbability X} (hμ : μ ∈ M Y) :
    μ.weights.support ∈ vietorisComplex U hU :=
  ⟨μ.support_nonempty, i, hμ.trans hY⟩

/-- A nonempty intersection of finitely many (at least one) of the sets `M_{U i}` is contractible:
`M_𝒰` is a good cover. -/
theorem contractibleSpace_iInter_mCover (U : ι → Set X) (hU : ⋃ i, U i = univ) {s : Finset ι}
    (hs : s.Nonempty) (h : (⋂ i ∈ s, mCover U hU i).Nonempty) :
    ContractibleSpace (⋂ i ∈ s, mCover U hU i : Set (Thickening U hU)) := by
  obtain ⟨i, hi⟩ := hs
  have hsub : (⋂ j ∈ s, U j) ⊆ U i := biInter_subset_of_mem hi
  have hne : (⋂ j ∈ s, U j).Nonempty := by
    obtain ⟨μ, hμ⟩ := h
    rw [iInter_mCover] at hμ
    obtain ⟨x, hx⟩ := μ.1.support_nonempty
    exact ⟨x, hμ hx⟩
  have := contractibleSpace_M hne
  rw [iInter_mCover]
  exact contractibleSpace_preimage fun μ hμ => support_mem_of_mem_M hsub hμ

omit [MetricSpace X] in
/-- The nerve of `M_𝒰` is the nerve of `𝒰`. -/
theorem nerve_mCover (U : ι → Set X) (hU : ⋃ i, U i = univ) (hne : ∀ i, (U i).Nonempty)
    (hne' : ∀ i, (mCover U hU i).Nonempty) :
    AbstractSimplicialComplex.nerve (mCover U hU) hne' = AbstractSimplicialComplex.nerve U hne := by
  ext s
  change s.Nonempty ∧ (⋂ i ∈ s, mCover U hU i).Nonempty ↔ s.Nonempty ∧ (⋂ i ∈ s, U i).Nonempty
  refine and_congr_right fun hs => ?_
  obtain ⟨i, hi⟩ := hs
  rw [iInter_mCover]
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨x, hx⟩ := μ.1.support_nonempty
    exact ⟨x, hμ hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨dirac x, support_mem_of_mem_M (biInter_subset_of_mem hi) (dirac_mem_M.mpr hx)⟩,
      dirac_mem_M.mpr hx⟩

/-- The footnote of Section 3: `M_{U i}` is not open in `𝒱^m(𝒰)` when a set of the cover contains a
point `x ∈ U i` and a point `y ∉ U i`. -/
theorem not_isOpen_mCover {U : ι → Set X} {hU : ⋃ i, U i = univ} {i j : ι} {x y : X}
    (hx : x ∈ U i) (hy : y ∉ U i) (hxj : x ∈ U j) (hyj : y ∈ U j) :
    ¬ IsOpen (mCover U hU i) := by
  classical
  intro hopen
  have hface : ∀ t : I, (mix t (dirac x) (dirac y)).weights.support ∈ vietorisComplex U hU :=
    fun t => ⟨(mix t (dirac x) (dirac y)).support_nonempty, j,
      (support_mix_subset t _ _).trans (union_subset (by simpa using hxj) (by simpa using hyj))⟩
  let δx : Thickening U hU := ⟨dirac x, by simpa using hface 0⟩
  have hδx : δx ∈ mCover U hU i := dirac_mem_M.mpr hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen δx hδx
  -- the law `(1 − t) δ_x + t δ_y` with `t d(x, y) < ε`
  have hxy : 0 < dist x y + 1 := by positivity
  set t : ℝ := min (1 / 2) (ε / (2 * (dist x y + 1))) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let tI : I := ⟨t, ht0.le, ht1⟩
  let ν : Thickening U hU := ⟨mix tI (dirac x) (dirac y), hface tI⟩
  have hdist : dist ν δx < ε := by
    have hνδ : dist ν δx = dist (mix tI (dirac x) (dirac y)) (mix 0 (dirac x) (dirac y)) := by
      rw [mix_zero]; rfl
    rw [hνδ]
    refine (dist_mix_le_abs_sub tI 0 _ _).trans_lt ?_
    rw [dist_dirac, Set.Icc.coe_zero, sub_zero, abs_of_pos ht0]
    calc t * dist x y ≤ ε / (2 * (dist x y + 1)) * (dist x y + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) dist_nonneg (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hνmem := hball (mem_ball.mpr hdist)
  have hy' : y ∈ (mix tI (dirac x) (dirac y)).weights.support := by
    rw [Finsupp.mem_support_iff, weights_mix]
    by_cases hxy' : x = y
    · exact absurd (hxy' ▸ hx) hy
    · simp [hxy', tI, ht0.ne']
  exact hy (hνmem hy')

end VietorisThickening
