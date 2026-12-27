module

public import TopComb.ConvexEquipartitions.BoundaryZeros
public import TopComb.ConvexEquipartitions.ModelMapExistence

@[expose] public section

/-!
# Equivariant maps from configuration spaces to `W_n^{⊕(d-1)}`: the prime powers

Let `n` be a power of a prime and `d ≥ 2`.

* `exists_eq_zero_of_family`: a continuous equivariant family `(w, a)` of maps from the complex of
  cells to `W_n^{⊕(d-1)} × ℝ` with the parameter `s ∈ [0, 1]` has a zero if `a` is negative for
  `s = 0` and positive for `s = 1`. The family is changed to one with constant ends
  (`(s (1 - s) w, a / (|a| + s (1 - s)))`), which is a map on the suspension (`suspMap`), and
  `exists_eq_zero_of_suspComplex` applies.
* `not_exists_isSrMap_conf_Wne`, `not_exists_isSrMap_conf_SW`: there is no equivariant map from the
  space of `n` different points of `ℝ^d` to `W_n^{⊕(d-1)} ∖ 0` or to its unit sphere.

With the maps of `ModelMapExistence` for the other `n` this is **Theorem 1.2 of Blagojević and
Ziegler**: for `d ≥ 2` and `n ≥ 2` an equivariant map exists if and only if `n` is not a prime power
(`exists_isSrMap_conf_Wne_iff`, `exists_isSrMap_conf_SW_iff`, and for points with coordinates
`Fin d → ℝ` `exists_isSrMap_injective_Wne_iff`, `exists_isSrMap_injective_SW_iff`).

## References

* P. V. M. Blagojević, G. M. Ziegler, *Convex equipartitions via equivariant obstruction theory*,
  Israel J. Math. 200 (2014), 49–77.
-/

noncomputable section

open Set TopComb.TopObstruction

namespace TopComb.ConvexEquipartitions

open SuspCell

variable {c d n : ℕ}

theorem isCompact_realization_cellComplex (d n : ℕ) : IsCompact (Realization (cellComplex d n)) :=
  isCompact_realization (freeCx_cellComplex (d := d) (n := n)).nonempty freeCx_cellComplex.down

/-! ## Maps on the suspension -/

/-- The sum of the coordinates of the cells. -/
def cellMass (q : SuspCell d n → ℝ) : ℝ := ∑ u, q (cell u)

/-- The height of a point of the suspension: `0` at the pole `false` and `1` at the pole `true`. -/
def suspHeight (q : SuspCell d n → ℝ) : ℝ := (1 + q (pole true) - q (pole false)) / 2

/-- The projection of the suspension without the poles to the complex of cells. -/
def cellPart (q : SuspCell d n → ℝ) : Cell d n → ℝ := fun u => q (cell u) / cellMass q

theorem continuous_cellMass : Continuous (cellMass : (SuspCell d n → ℝ) → ℝ) := by
  unfold cellMass
  fun_prop

theorem continuous_suspHeight : Continuous (suspHeight : (SuspCell d n → ℝ) → ℝ) := by
  unfold suspHeight
  fun_prop

theorem cellMass_pAct (g : Equiv.Perm (Fin n)) (q : SuspCell d n → ℝ) :
    cellMass (AKS.pAct g q) = cellMass q :=
  Equiv.sum_comp (MulAction.toPerm g⁻¹ : Equiv.Perm (Cell d n)) fun u => q (cell u)

theorem suspHeight_pAct (g : Equiv.Perm (Fin n)) (q : SuspCell d n → ℝ) :
    suspHeight (AKS.pAct g q) = suspHeight q := rfl

theorem cellPart_pAct (g : Equiv.Perm (Fin n)) (q : SuspCell d n → ℝ) :
    cellPart (AKS.pAct g q) = AKS.pAct g (cellPart q) := by
  funext u
  change q (cell (g⁻¹ • u)) / cellMass (AKS.pAct g q) = q (cell (g⁻¹ • u)) / cellMass q
  rw [cellMass_pAct]

theorem suspHeight_mem_Icc {q : SuspCell d n → ℝ} (hq : q ∈ Realization (suspComplex d n)) :
    suspHeight q ∈ Icc (0 : ℝ) 1 := by
  have h1 := hq.2.1
  rw [SuspCell.sum_eq, Fintype.sum_bool] at h1
  have h2 : 0 ≤ ∑ u, q (cell u) := Finset.sum_nonneg fun u _ => hq.1 _
  have h3 := hq.1 (pole true)
  have h4 := hq.1 (pole false)
  constructor <;> unfold suspHeight <;> linarith

/-- The points of mass `0` are the poles. -/
theorem suspHeight_of_cellMass_eq_zero {q : SuspCell d n → ℝ}
    (hq : q ∈ Realization (suspComplex d n)) (h : cellMass q = 0) :
    suspHeight q = 0 ∨ suspHeight q = 1 := by
  have h1 := hq.2.1
  rw [SuspCell.sum_eq, Fintype.sum_bool] at h1
  unfold cellMass at h
  unfold suspHeight
  by_cases ht : q (pole true) = 0
  · left; linarith
  · by_cases hf : q (pole false) = 0
    · right; linarith
    · have := hq.2.2.2.2 true false (mem_supp.2 ht) (mem_supp.2 hf)
      simp at this

theorem cellPart_mem_realization {q : SuspCell d n → ℝ} (hq : q ∈ Realization (suspComplex d n))
    (h : cellMass q ≠ 0) : cellPart q ∈ Realization (cellComplex d n) := by
  have h0 : 0 ≤ cellMass q := Finset.sum_nonneg fun u _ => hq.1 _
  have h1 : ∑ u, cellPart q u = 1 := by
    unfold cellPart
    rw [← Finset.sum_div]
    exact div_self h
  refine ⟨fun u => div_nonneg (hq.1 _) h0, h1, ?_, ?_⟩
  · by_contra! h2
    refine one_ne_zero (h1.symm.trans (Finset.sum_eq_zero fun u _ => ?_))
    exact notMem_supp.1 (by rw [h2]; exact Finset.notMem_empty u)
  · intro u hu v hv _
    have key : ∀ w, w ∈ supp (cellPart q) → cell w ∈ supp q := fun w hw =>
      mem_supp.2 fun h2 => mem_supp.1 hw (by simp [cellPart, h2])
    exact hq.2.2.2.1 u v (key u (Finset.mem_coe.1 hu)) (key v (Finset.mem_coe.1 hv))

/-- The map on the suspension of the complex of cells given by a family `H` of maps on the complex
with the values `(0, -1)` and `(0, 1)` at the ends. -/
def suspMap (H : (Cell d n → ℝ) × ℝ → Wsub n c × ℝ) (q : SuspCell d n → ℝ) : Wsub n c × ℝ :=
  if cellMass q = 0 then (0, 2 * suspHeight q - 1) else H (cellPart q, suspHeight q)

theorem continuousOn_suspMap {H : (Cell d n → ℝ) × ℝ → Wsub n c × ℝ}
    (hH : ContinuousOn H (Realization (cellComplex d n) ×ˢ Icc 0 1))
    (h0 : ∀ q ∈ Realization (cellComplex d n), H (q, 0) = (0, -1))
    (h1 : ∀ q ∈ Realization (cellComplex d n), H (q, 1) = (0, 1)) :
    ContinuousOn (suspMap H) (Realization (suspComplex d n)) := by
  intro q hq
  by_cases hm : cellMass q = 0
  · have hval : suspMap H q = (0, 2 * suspHeight q - 1) := ite_eq_left hm
    have hend : ∀ p ∈ Realization (cellComplex d n),
        H (p, suspHeight q) = (0, 2 * suspHeight q - 1) := fun p hp => by
      rcases suspHeight_of_cellMass_eq_zero hq hm with h | h <;> rw [h]
      · rw [h0 p hp]; norm_num
      · rw [h1 p hp]; norm_num
    have hu := ((isCompact_realization_cellComplex d n).prod isCompact_Icc)
      |>.uniformContinuousOn_of_continuous hH
    rw [Metric.uniformContinuousOn_iff] at hu
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hu⟩ := hu ε hε
    obtain ⟨η, hη, hc⟩ := Metric.continuousAt_iff.1
      ((continuous_suspHeight (d := d) (n := n)).continuousAt (x := q))
      (min δ (ε / 2)) (by positivity)
    refine ⟨η, hη, fun x hx hxq => ?_⟩
    have hd := hc hxq
    rw [hval]
    by_cases hx0 : cellMass x = 0
    · rw [suspMap, ite_eq_left hx0, Prod.dist_eq, dist_self]
      refine max_lt hε ?_
      have h2 := hd.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at h2 ⊢
      rw [show 2 * suspHeight x - 1 - (2 * suspHeight q - 1) = 2 * (suspHeight x - suspHeight q) by
        ring, abs_mul, abs_two]
      linarith
    · have hp := cellPart_mem_realization hx hx0
      rw [suspMap, ite_eq_right hx0, ← hend _ hp]
      refine hu _ ⟨hp, suspHeight_mem_Icc hx⟩ _ ⟨hp, suspHeight_mem_Icc hq⟩ ?_
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ (hd.trans_le (min_le_left _ _))
  · have hev : ∀ᶠ x in nhds q, cellMass x ≠ 0 :=
      continuous_cellMass.continuousAt.eventually_ne hm
    have hc : ContinuousAt (fun x : SuspCell d n → ℝ => (cellPart x, suspHeight x)) q := by
      refine ContinuousAt.prodMk (continuousAt_pi.2 fun u => ?_) continuous_suspHeight.continuousAt
      exact (continuous_apply _).continuousAt.div continuous_cellMass.continuousAt hm
    have hS : {x | cellMass x ≠ 0} ∈ nhdsWithin q (Realization (suspComplex d n)) :=
      nhdsWithin_le_nhds hev
    have h2 : ContinuousWithinAt (fun x => H (cellPart x, suspHeight x))
        (Realization (suspComplex d n) ∩ {x | cellMass x ≠ 0}) q :=
      (hH _ ⟨cellPart_mem_realization hq hm, suspHeight_mem_Icc hq⟩).comp (t := _)
        (f := fun x : SuspCell d n → ℝ => (cellPart x, suspHeight x)) hc.continuousWithinAt
        fun x hx => ⟨cellPart_mem_realization hx.1 hx.2, suspHeight_mem_Icc hx.1⟩
    refine ((continuousWithinAt_inter' hS).1 h2).congr_of_eventuallyEq ?_ (ite_eq_right hm)
    filter_upwards [hS] with x hx using ite_eq_right hx

/-! ## Zeros of equivariant families -/

/-- The action of the permutations on `W_n^{⊕c} × ℝ`, trivial on the line. -/
def wsubLineRep (n c : ℕ) : Equiv.Perm (Fin n) →* ((Wsub n c × ℝ) ≃L[ℝ] (Wsub n c × ℝ)) where
  toFun g := (AKS.wsubRep g).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  map_one' := by
    refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    rw [map_one]
    rfl
  map_mul' g h := by
    refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    rw [map_mul]
    rfl

theorem wsubLineRep_apply (g : Equiv.Perm (Fin n)) (x : Wsub n c × ℝ) :
    wsubLineRep n c g x = (AKS.wsubRep g x.1, x.2) := rfl

/-- **Zeros of equivariant families with constant ends.** -/
theorem exists_eq_zero_of_constant_ends (hn : IsPrimePow n) (hc : 1 ≤ c)
    {H : (Cell (c + 1) n → ℝ) × ℝ → Wsub n c × ℝ}
    (hH : ContinuousOn H (Realization (cellComplex (c + 1) n) ×ˢ Icc 0 1))
    (hHe : ∀ g : Equiv.Perm (Fin n), ∀ q ∈ Realization (cellComplex (c + 1) n),
      ∀ s ∈ Icc (0 : ℝ) 1, H (AKS.pAct g q, s) = wsubLineRep n c g (H (q, s)))
    (h0 : ∀ q ∈ Realization (cellComplex (c + 1) n), H (q, 0) = (0, -1))
    (h1 : ∀ q ∈ Realization (cellComplex (c + 1) n), H (q, 1) = (0, 1)) :
    ∃ q ∈ Realization (cellComplex (c + 1) n), ∃ s ∈ Icc (0 : ℝ) 1, H (q, s) = 0 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := hn
  obtain ⟨q, hq, h⟩ := exists_eq_zero_of_suspComplex hp.nat_prime hk.ne' rfl hc
    (wsubLineRep _ c) (LinearEquiv.refl ℝ _) (fun _ _ _ => rfl) (continuousOn_suspMap hH h0 h1)
    (fun g q hq => by
      unfold suspMap
      rw [cellMass_pAct, suspHeight_pAct, cellPart_pAct]
      split_ifs with hm
      · rw [wsubLineRep_apply, map_zero]
      · exact hHe g _ (cellPart_mem_realization hq hm) _ (suspHeight_mem_Icc hq))
    ⟨1, one_pos, by
      rw [suspMap, ite_eq_left (by simp [cellMass])]
      simp [suspHeight]⟩
    ⟨1, one_pos, by
      rw [suspMap, ite_eq_left (by simp [cellMass])]
      simp [suspHeight]; norm_num⟩
  by_cases hm : cellMass q = 0
  · rw [suspMap, ite_eq_left hm] at h
    have h2 : 2 * suspHeight q - 1 = 0 := congrArg Prod.snd h
    rcases suspHeight_of_cellMass_eq_zero hq hm with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
  · rw [suspMap, ite_eq_right hm] at h
    exact ⟨_, cellPart_mem_realization hq hm, _, suspHeight_mem_Icc hq, h⟩

/-- **Zeros of equivariant families on the complex of cells.** Let `n` be a prime power and `c ≥ 1`,
and let `w` and `a` be continuous on the product of the complex of cells of `F(ℝ^{c+1}, n)` and
`[0, 1]`, `w` equivariant with values in `W_n^{⊕c}` and `a` invariant with real values. If `a` is
negative at the time `0` and positive at the time `1`, then `w` and `a` have a common zero. -/
theorem exists_eq_zero_of_family (hn : IsPrimePow n) (hc : 1 ≤ c)
    {w : (Cell (c + 1) n → ℝ) × ℝ → Fin n → Fin c → ℝ} {a : (Cell (c + 1) n → ℝ) × ℝ → ℝ}
    (hw : ContinuousOn w (Realization (cellComplex (c + 1) n) ×ˢ Icc 0 1))
    (ha : ContinuousOn a (Realization (cellComplex (c + 1) n) ×ˢ Icc 0 1))
    (hwW : ∀ x, w x ∈ W n c)
    (hwe : ∀ g : Equiv.Perm (Fin n), ∀ q ∈ Realization (cellComplex (c + 1) n),
      ∀ s ∈ Icc (0 : ℝ) 1, w (AKS.pAct g q, s) = tupAct g (w (q, s)))
    (hae : ∀ g : Equiv.Perm (Fin n), ∀ q ∈ Realization (cellComplex (c + 1) n),
      ∀ s ∈ Icc (0 : ℝ) 1, a (AKS.pAct g q, s) = a (q, s))
    (h0 : ∀ q ∈ Realization (cellComplex (c + 1) n), a (q, 0) < 0)
    (h1 : ∀ q ∈ Realization (cellComplex (c + 1) n), 0 < a (q, 1)) :
    ∃ q ∈ Realization (cellComplex (c + 1) n), ∃ s ∈ Icc (0 : ℝ) 1,
      w (q, s) = 0 ∧ a (q, s) = 0 := by
  have hpos : ∀ x ∈ Realization (cellComplex (c + 1) n) ×ˢ Icc (0 : ℝ) 1,
      0 < |a x| + x.2 * (1 - x.2) := by
    rintro ⟨q, s⟩ ⟨hq, hs0, hs1⟩
    have hs : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.2 hs1)
    rcases hs0.eq_or_lt with h | h
    · obtain rfl : (0 : ℝ) = s := h
      exact add_pos_of_pos_of_nonneg (abs_pos.2 (h0 q hq).ne) hs
    · rcases hs1.eq_or_lt with h' | h'
      · obtain rfl : s = 1 := h'
        exact add_pos_of_pos_of_nonneg (abs_pos.2 (h1 q hq).ne') hs
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (mul_pos h (sub_pos.2 h'))
  let w' : (Cell (c + 1) n → ℝ) × ℝ → Wsub n c := fun x => ⟨w x, mem_Wsub.2 (hwW x)⟩
  have hw' : ContinuousOn w' (Realization (cellComplex (c + 1) n) ×ˢ Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.2 hw
  obtain ⟨q, hq, s, hs, h⟩ := exists_eq_zero_of_constant_ends hn hc
    (H := fun x => ((x.2 * (1 - x.2)) • w' x, a x / (|a x| + x.2 * (1 - x.2))))
    (((by fun_prop : Continuous fun x : (Cell (c + 1) n → ℝ) × ℝ =>
      x.2 * (1 - x.2)).continuousOn.smul hw').prodMk
      (ha.div (ha.abs.add (by fun_prop)) fun x hx => (hpos x hx).ne'))
    (fun g q hq s hs => by
      rw [wsubLineRep_apply]
      refine Prod.ext ?_ ?_
      · have h2 : w' (AKS.pAct g q, s) = AKS.wsubRep g (w' (q, s)) :=
          Subtype.ext (hwe g q hq s hs)
        exact (congrArg _ h2).trans (map_smul (AKS.wsubRep g) (s * (1 - s)) (w' (q, s))).symm
      · simp only [hae g q hq s hs])
    (fun q hq => by
      have h2 := h0 q hq
      refine Prod.ext (by simp) ?_
      simp only [zero_mul, add_zero, abs_of_neg h2]
      rw [div_neg, div_self h2.ne])
    (fun q hq => by
      have h2 := h1 q hq
      refine Prod.ext (by simp) ?_
      simp only [sub_self, mul_zero, add_zero, abs_of_pos h2]
      exact div_self h2.ne')
  have ha0 : a (q, s) = 0 := by
    have h2 : a (q, s) / (|a (q, s)| + s * (1 - s)) = 0 := congrArg Prod.snd h
    exact (div_eq_zero_iff.1 h2).resolve_right (hpos (q, s) ⟨hq, hs⟩).ne'
  refine ⟨q, hq, s, hs, ?_, ha0⟩
  have h2 : (s * (1 - s)) • w' (q, s) = 0 := congrArg Prod.fst h
  have h3 := hpos (q, s) ⟨hq, hs⟩
  rw [ha0, abs_zero, zero_add] at h3
  exact congrArg Subtype.val ((smul_eq_zero.1 h2).resolve_left h3.ne')

/-! ## Theorem 1.2 of Blagojević and Ziegler -/

/-- For a prime power `n` and `d ≥ 2` there is no equivariant map from the complex of the cells of
`F(ℝ^d, n)` to `W_n^{⊕(d-1)} ∖ 0`. -/
theorem not_exists_isSrMap_cellComplex_Wne (hn : IsPrimePow n) (hd : 2 ≤ d) :
    ¬∃ f : (Cell d n → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap AKS.pAct tupAct (Realization (cellComplex d n)) (Wne n (d - 1)) f := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 1 := ⟨d - 1, by omega⟩
  rintro ⟨f, hf, hfW, hfe⟩
  obtain ⟨q, hq, s, -, h, -⟩ := exists_eq_zero_of_family (c := c) hn (by omega)
    (w := fun x => pr (f x.1)) (a := fun x => 2 * x.2 - 1)
    (continuous_pr.comp_continuousOn (hf.comp continuousOn_fst fun x hx => hx.1)) (by fun_prop)
    (fun x => pr_mem_W _) (fun g q hq s _ => by simp only [hfe g q hq, pr_tupAct])
    (fun _ _ _ _ _ => rfl) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
  exact (hfW hq).2 ((pr_of_mem_W (hfW hq).1).symm.trans h)

/-- **Nonexistence for prime powers** (Theorem 1.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex
equipartitions via equivariant obstruction theory*, Israel J. Math. 200 (2014), arXiv:1202.5504),
for points with coordinates `Fin d → ℝ`: if `d ≥ 2` and `n` is a prime power, there is no
`𝔖_n`-map from the space of `n` different points of `ℝ^d` to `W_n^{⊕(d-1)} ∖ 0`. -/
theorem not_exists_isSrMap_injective_Wne (hn : IsPrimePow n) (hd : 2 ≤ d) :
    ¬∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f :=
  fun h => not_exists_isSrMap_cellComplex_Wne hn hd (exists_isSrMap_injective_iff.1 h)

/-- The coordinates give an equivariant map from the injective maps `Fin n → Fin d → ℝ` to the
configuration space `Conf n d`. -/
theorem isSrMap_coordinates_conf : IsSrMap tupAct tupAct
    {x : Fin n → Fin d → ℝ | Function.Injective x}
    {x : Configuration.Tuple n d | Function.Injective x} fun x a => WithLp.toLp 2 (x a) :=
  ⟨by fun_prop, fun _ hx => (WithLp.toLp_injective 2).comp hx, fun _ _ _ => rfl⟩

/-- **Nonexistence for prime powers** (Theorem 1.2 of P. V. M. Blagojević and G. M. Ziegler, *Convex
equipartitions via equivariant obstruction theory*, Israel J. Math. 200 (2014), arXiv:1202.5504): if
`d ≥ 2` and `n` is a prime power, there is no `𝔖_n`-map from the space of `n` different points of
`ℝ^d` to `W_n^{⊕(d-1)} ∖ 0`. -/
theorem not_exists_isSrMap_conf_Wne (hn : IsPrimePow n) (hd : 2 ≤ d) :
    ¬∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f :=
  fun ⟨_, hf⟩ => not_exists_isSrMap_injective_Wne hn hd ⟨_, hf.comp isSrMap_coordinates_conf⟩

/-- **Nonexistence for prime powers** (Theorem 1.2 of arXiv:1202.5504), with the unit sphere of
`W_n^{⊕(d-1)}`: there is no `𝔖_n`-map from the space of `n` different points of `ℝ^d` to it. -/
theorem not_exists_isSrMap_conf_SW (hn : IsPrimePow n) (hd : 2 ≤ d) :
    ¬∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f :=
  fun h => not_exists_isSrMap_conf_Wne hn hd (exists_srMap_SW_iff.1 h)

/-- **Theorem 1.2** of P. V. M. Blagojević and G. M. Ziegler, *Convex equipartitions via equivariant
obstruction theory*, Israel J. Math. 200 (2014) (arXiv:1202.5504): for `d ≥ 2` and `n ≥ 2` there is
an `𝔖_n`-map from the space of `n` different points of `ℝ^d` to the unit sphere of `W_n^{⊕(d-1)}` if
and only if `n` is not a prime power. -/
theorem exists_isSrMap_conf_SW_iff (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f) ↔ ¬IsPrimePow n :=
  ⟨fun h hnp => not_exists_isSrMap_conf_SW hnp hd h, fun hnp => exists_isSrMap_conf_SW hn hnp hd⟩

/-- **Theorem 1.2** of arXiv:1202.5504 with the target `W_n^{⊕(d-1)} ∖ 0`. -/
theorem exists_isSrMap_conf_Wne_iff (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ f : Configuration.Tuple n d → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f) ↔ ¬IsPrimePow n :=
  ⟨fun h hnp => not_exists_isSrMap_conf_Wne hnp hd h, fun hnp => exists_isSrMap_conf_Wne hn hnp hd⟩

/-- **Theorem 1.2** of arXiv:1202.5504 with the target `W_n^{⊕(d-1)} ∖ 0`, for points with
coordinates `Fin d → ℝ`. -/
theorem exists_isSrMap_injective_Wne_iff (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (Wne n (d - 1)) f) ↔ ¬IsPrimePow n :=
  ⟨fun h hnp => not_exists_isSrMap_injective_Wne hnp hd h,
    fun hnp => exists_isSrMap_injective_Wne hn hnp hd⟩

/-- **Theorem 1.2** of arXiv:1202.5504, for points with coordinates `Fin d → ℝ`. -/
theorem exists_isSrMap_injective_SW_iff (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (∃ f : (Fin n → Fin d → ℝ) → Fin n → Fin (d - 1) → ℝ,
      IsSrMap tupAct tupAct {x | Function.Injective x} (SW n (d - 1)) f) ↔ ¬IsPrimePow n :=
  exists_srMap_SW_iff.trans (exists_isSrMap_injective_Wne_iff hn hd)

end TopComb.ConvexEquipartitions

end
