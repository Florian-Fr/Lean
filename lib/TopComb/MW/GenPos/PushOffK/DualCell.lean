module

public import TopComb.MW.GenPos.PushOffK.Coord
public import TopComb.PLMfd.Cone

@[expose] public section

/-!
# Dual cells in barycentric coordinates

A finite simplicial complex is described by its vertex type `V` and a predicate `F` on finsets
(the faces). Its coordinate realization `TopComb.MW.PushOffK.Xs F` consists of the nonnegative vectors
summing to one whose support is a face. A subcomplex spanned by a vertex set `W` (a full
subcomplex) is `TopComb.MW.PushOffK.Dom F W`: the points supported in `W`.

For a point `z`, `amax z` is the set of coordinates where `z` is maximal. The **dual cell** of a
face `σ` is `dual σ = {z | σ ⊆ amax z}`, its **open part** is `odual σ = {z | amax z = σ}`, and
its **frontier** is `bdual σ = {z | σ ⊂ amax z}`, the union of the dual cells of the larger faces.

## Main results

* `TopComb.MW.PushOffK.dual_eq_cone`: `dual σ` is the cone from the barycentre `bary σ` on
  `bdual σ` (`TopComb.MW.PushOffK.isConeInjective_bdual`).
* `TopComb.MW.PushOffK.isCompactPolyhedron_dual`, `TopComb.MW.PushOffK.isCompactPolyhedron_bdual`.
* `TopComb.MW.PushOffK.dimLE_dual`, `TopComb.MW.PushOffK.dimLE_bdual`: if the faces in `W` have at most
  `k + 1` vertices, then `dim dual σ ≤ k + 1 - #σ` and `dim bdual σ ≤ k - #σ`.
-/

noncomputable section

open Set Module TopComb Finset TauCeti

namespace TopComb.MW.PushOffK

variable {V : Type*} [Fintype V]

/-- The support of a coordinate vector. -/
def supp (z : V → ℝ) : Finset V := univ.filter fun x => z x ≠ 0

/-- `F` is closed under nonempty subsets. -/
def IsFaces (F : Finset V → Prop) : Prop := ∀ σ τ, F τ → σ ⊆ τ → σ.Nonempty → F σ

/-- The coordinate realization of the complex with faces `F`. -/
def Xs (F : Finset V → Prop) : Set (V → ℝ) :=
  {z | (∀ x, 0 ≤ z x) ∧ ∑ x, z x = 1 ∧ F (supp z)}

/-- The full subcomplex spanned by `W`. -/
def Dom (F : Finset V → Prop) (W : Finset V) : Set (V → ℝ) := {z | z ∈ Xs F ∧ SuppIn z W}

/-- The coordinates where `z` is maximal. -/
def amax (z : V → ℝ) : Finset V := univ.filter fun x => ∀ y, z y ≤ z x

/-- The dual cell of `σ`. -/
def dual (F : Finset V → Prop) (W σ : Finset V) : Set (V → ℝ) := {z | z ∈ Dom F W ∧ σ ⊆ amax z}

/-- The open dual cell of `σ`. -/
def odual (F : Finset V → Prop) (W σ : Finset V) : Set (V → ℝ) :=
  {z | z ∈ Dom F W ∧ amax z = σ}

/-- The frontier of the dual cell of `σ`. -/
def bdual (F : Finset V → Prop) (W σ : Finset V) : Set (V → ℝ) := {z | z ∈ Dom F W ∧ σ ⊂ amax z}

/-- The barycentre of `σ`. -/
def bary [DecidableEq V] (σ : Finset V) : V → ℝ := fun x => if x ∈ σ then (σ.card : ℝ)⁻¹ else 0

variable {F : Finset V → Prop} {W : Finset V}

theorem mem_supp {z : V → ℝ} {x : V} : x ∈ supp z ↔ z x ≠ 0 := by simp [supp]

theorem mem_amax {z : V → ℝ} {x : V} : x ∈ amax z ↔ ∀ y, z y ≤ z x := by simp [amax]

theorem subset_amax_iff {z : V → ℝ} {σ : Finset V} : σ ⊆ amax z ↔ ∀ v ∈ σ, ∀ y, z y ≤ z v :=
  ⟨fun h _ hv => mem_amax.1 (h hv), fun h v hv => mem_amax.2 (h v hv)⟩

theorem suppIn_supp (z : V → ℝ) : SuppIn z (supp z) := fun x hx => by
  by_contra h; exact hx (mem_supp.2 h)

theorem supp_subset_of_suppIn {z : V → ℝ} {ρ : Finset V} (h : SuppIn z ρ) : supp z ⊆ ρ :=
  fun x hx => by by_contra h'; exact mem_supp.1 hx (h x h')

theorem sum_eq_sum_of_suppIn {z : V → ℝ} {ρ : Finset V} (h : SuppIn z ρ) :
    ∑ x, z x = ∑ x ∈ ρ, z x :=
  (Finset.sum_subset (subset_univ ρ) fun x _ hx => h x hx).symm

/-- At a point of `Xs`, the maximum is positive, so `amax z ⊆ supp z`. -/
theorem amax_subset_supp {z : V → ℝ} (hz : z ∈ Xs F) : amax z ⊆ supp z := by
  intro x hx
  rw [mem_supp]
  intro h0
  have hle : ∀ y, z y ≤ 0 := fun y => h0 ▸ mem_amax.1 hx y
  have : ∑ y, z y ≤ 0 := Finset.sum_nonpos fun y _ => hle y
  linarith [hz.2.1]

theorem amax_nonempty {z : V → ℝ} (hz : z ∈ Xs F) : (amax z).Nonempty := by
  have hne : (univ : Finset V).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hz.2.1
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image univ z hne
  exact ⟨x, mem_amax.2 fun y => hx y (mem_univ y)⟩

theorem supp_nonempty {z : V → ℝ} (hz : z ∈ Xs F) : (supp z).Nonempty :=
  (amax_nonempty hz).mono (amax_subset_supp hz)

/-- The maximal set of a point of `Dom F W` is a face in `W`. -/
theorem amax_face (hF : IsFaces F) {z : V → ℝ} (hz : z ∈ Dom F W) :
    F (amax z) ∧ amax z ⊆ W ∧ (amax z).Nonempty :=
  ⟨hF _ _ hz.1.2.2 (amax_subset_supp hz.1) (amax_nonempty hz.1),
    (amax_subset_supp hz.1).trans (supp_subset_of_suppIn hz.2), amax_nonempty hz.1⟩

theorem odual_subset_dual {σ : Finset V} : odual F W σ ⊆ dual F W σ :=
  fun _ hz => ⟨hz.1, hz.2.ge⟩

theorem bdual_subset_dual {σ : Finset V} : bdual F W σ ⊆ dual F W σ :=
  fun _ hz => ⟨hz.1, hz.2.le⟩

theorem dual_eq_odual_union_bdual {σ : Finset V} :
    dual F W σ = odual F W σ ∪ bdual F W σ := by
  ext z
  constructor
  · rintro ⟨hz, hσ⟩
    rcases hσ.eq_or_ssubset with h | h
    · exact .inl ⟨hz, h.symm⟩
    · exact .inr ⟨hz, h⟩
  · rintro (h | h)
    · exact odual_subset_dual h
    · exact bdual_subset_dual h

theorem not_mem_bdual_of_mem_odual {σ : Finset V} {z : V → ℝ} (hz : z ∈ odual F W σ) :
    z ∉ bdual F W σ := fun h => by
  have := h.2
  rw [hz.2] at this
  exact (lt_irrefl _ this)

theorem dual_anti {σ τ : Finset V} (h : σ ⊆ τ) : dual F W τ ⊆ dual F W σ :=
  fun _ hz => ⟨hz.1, h.trans hz.2⟩

theorem mem_dual_amax {z : V → ℝ} (hz : z ∈ Dom F W) : z ∈ odual F W (amax z) := ⟨hz, rfl⟩

/-! ### The barycentre -/

section Bary

variable [DecidableEq V]

omit [Fintype V] in
theorem bary_of_mem {σ : Finset V} {x : V} (hx : x ∈ σ) : bary σ x = (σ.card : ℝ)⁻¹ := by
  simp [bary, hx]

omit [Fintype V] in
theorem bary_of_notMem {σ : Finset V} {x : V} (hx : x ∉ σ) : bary σ x = 0 := by
  simp [bary, hx]

theorem sum_bary {σ : Finset V} (hσ : σ.Nonempty) : ∑ x, bary σ x = 1 := by
  rw [sum_eq_sum_of_suppIn (ρ := σ) fun x hx => bary_of_notMem hx,
    Finset.sum_congr rfl fun x hx => bary_of_mem hx]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have : (σ.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hσ).ne'
  field_simp

theorem supp_bary {σ : Finset V} (hσ : σ.Nonempty) : supp (bary σ) = σ := by
  have hc : (σ.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast (Finset.card_pos.2 hσ).ne')
  ext x
  rw [mem_supp]
  by_cases hx : x ∈ σ
  · simp [bary_of_mem hx, hc, hx]
  · simp [bary_of_notMem hx, hx]

omit [Fintype V] in
theorem bary_nonneg (σ : Finset V) (x : V) : 0 ≤ bary σ x := by
  unfold bary; split_ifs <;> positivity

theorem amax_bary {σ : Finset V} (hσ : σ.Nonempty) : amax (bary σ) = σ := by
  have hpos : 0 < (σ.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Finset.card_pos.2 hσ)
  ext x
  rw [mem_amax]
  by_cases hx : x ∈ σ
  · simp only [hx, iff_true]
    intro y
    rw [bary_of_mem hx]
    by_cases hy : y ∈ σ
    · rw [bary_of_mem hy]
    · rw [bary_of_notMem hy]; exact hpos.le
  · simp only [hx, iff_false, not_forall, not_le]
    obtain ⟨y, hy⟩ := hσ
    exact ⟨y, by rw [bary_of_mem hy, bary_of_notMem hx]; exact hpos⟩

/-- The barycentre of a face in `W` lies in its open dual cell. -/
theorem bary_mem_odual {σ : Finset V} (hσF : F σ) (hσW : σ ⊆ W) (hσ : σ.Nonempty) :
    bary σ ∈ odual F W σ :=
  ⟨⟨⟨bary_nonneg σ, sum_bary hσ, (supp_bary hσ).symm ▸ hσF⟩,
    fun _ hx => bary_of_notMem fun h => hx (hσW h)⟩, amax_bary hσ⟩

/-! ### Convexity -/

/-- A point `t e + (1 - t) b` with `e` in `dual σ` and `b` its barycentre lies in `dual σ`. -/
theorem cone_mem_dual (hF : IsFaces F) {σ : Finset V} (hσ : σ.Nonempty) {e : V → ℝ}
    (he : e ∈ dual F W σ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • e + (1 - t) • bary σ ∈ dual F W σ := by
  obtain ⟨⟨⟨he0, he1, heF⟩, heW⟩, heσ⟩ := he
  have hσe : σ ⊆ supp e := heσ.trans (amax_subset_supp ⟨he0, he1, heF⟩)
  set x := t • e + (1 - t) • bary σ
  have hx : ∀ y, x y = t * e y + (1 - t) * bary σ y := fun y => rfl
  have hsupp : supp x ⊆ supp e := by
    intro y hy
    rw [mem_supp] at hy ⊢
    intro hey
    apply hy
    rw [hx, hey, bary_of_notMem fun h => (mem_supp.1 (hσe h)) hey]
    ring
  have hnn : ∀ y, 0 ≤ x y := fun y => by
    rw [hx]; have := he0 y; have := bary_nonneg σ y; nlinarith [ht.1, ht.2]
  have hsum : ∑ y, x y = 1 := by
    simp only [hx, Finset.sum_add_distrib, ← Finset.mul_sum, he1, sum_bary hσ]; ring
  have hxne : (supp x).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∀ y, x y = 0 := fun y => by
      by_contra hy; have := mem_supp.2 hy; rw [h] at this; exact Finset.notMem_empty _ this
    simp [this] at hsum
  refine ⟨⟨⟨hnn, hsum, hF _ _ heF hsupp hxne⟩, fun y hy => ?_⟩, ?_⟩
  · rw [hx, heW y hy, bary_of_notMem fun h => hy (supp_subset_of_suppIn heW (hσe h))]
    ring
  · rw [subset_amax_iff] at heσ ⊢
    intro v hv y
    rw [hx, hx]
    have h1 := heσ v hv y
    have h2 : bary σ y ≤ bary σ v := by
      rw [bary_of_mem hv]
      by_cases hy : y ∈ σ
      · rw [bary_of_mem hy]
      · rw [bary_of_notMem hy]; positivity
    nlinarith [ht.1, ht.2]


/-! ### The cone structure -/

/-- **Cone coordinates in a dual cell.** A point of `dual σ` other than the barycentre is
`t e + (1 - t) bary σ` with `e` on the frontier `bdual σ`. -/
theorem exists_cone_rep (hF : IsFaces F) {σ : Finset V} (hσ : σ.Nonempty) {z : V → ℝ}
    (hz : z ∈ dual F W σ) (hzb : z ≠ bary σ) :
    ∃ e ∈ bdual F W σ, ∃ t ∈ Icc (0 : ℝ) 1, z = t • e + (1 - t) • bary σ := by
  obtain ⟨⟨⟨hz0, hz1, hzF⟩, hzW⟩, hzσ⟩ := hz
  rw [subset_amax_iff] at hzσ
  obtain ⟨v₀, hv₀⟩ := hσ
  set δ := z v₀
  have hzv : ∀ v ∈ σ, z v = δ := fun v hv => le_antisymm (hzσ v₀ hv₀ v) (hzσ v hv v₀)
  have hc : (0 : ℝ) < σ.card := by exact_mod_cast Finset.card_pos.2 ⟨v₀, hv₀⟩
  -- some coordinate off `σ` is positive
  obtain ⟨u₀, hu₀σ, hu₀⟩ : ∃ u, u ∉ σ ∧ 0 < z u := by
    by_contra hcon
    push Not at hcon
    have hoff : ∀ u, u ∉ σ → z u = 0 := fun u hu => le_antisymm (hcon u hu) (hz0 u)
    have hsum : (σ.card : ℝ) * δ = 1 := by
      rw [← hz1, sum_eq_sum_of_suppIn (ρ := σ) hoff, Finset.sum_congr rfl hzv]
      simp
    apply hzb
    funext x
    by_cases hx : x ∈ σ
    · rw [hzv x hx, bary_of_mem hx]
      field_simp
      linarith
    · rw [hoff x hx, bary_of_notMem hx]
  set O := univ.filter fun u => u ∉ σ
  have hO : O.Nonempty := ⟨u₀, by simp [O, hu₀σ]⟩
  set m' := O.sup' hO z
  obtain ⟨u₁, hu₁O, hu₁⟩ := Finset.exists_mem_eq_sup' hO z
  have hu₁σ : u₁ ∉ σ := by simpa [O] using hu₁O
  have hle : ∀ u, u ∉ σ → z u ≤ m' := fun u hu => Finset.le_sup' z (by simp [O, hu])
  have hm'pos : 0 < m' := lt_of_lt_of_le hu₀ (hle u₀ hu₀σ)
  have hm1 : m' = z u₁ := hu₁
  have hm'δ : m' ≤ δ := by rw [hm1]; exact hzσ v₀ hv₀ u₁
  -- the sum splits over `σ` and its complement
  have hsplit : (σ.card : ℝ) * δ + ∑ u ∈ O, z u = 1 := by
    rw [← hz1, ← Finset.sum_filter_add_sum_filter_not univ (fun x => x ∈ σ)]
    congr 1
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_congr rfl hzv]
    simp
  have hOsum : z u₁ ≤ ∑ u ∈ O, z u :=
    Finset.single_le_sum (fun u _ => hz0 u) hu₁O
  set μ := 1 + σ.card * (m' - δ)
  have hμpos : 0 < μ := by
    have : 1 - σ.card * δ ≥ m' := by rw [hm1]; linarith
    simp only [μ]; nlinarith
  have hμ1 : μ ≤ 1 := by simp only [μ]; nlinarith
  set e := bary σ + μ⁻¹ • (z - bary σ)
  have heσ' : ∀ x ∈ σ, e x = μ⁻¹ * m' := by
    intro x hx
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [bary_of_mem hx, hzv x hx]
    field_simp
    simp only [μ]
    ring
  have heo : ∀ x, x ∉ σ → e x = μ⁻¹ * z x := by
    intro x hx
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [bary_of_notMem hx]
    ring
  have hepos : 0 < μ⁻¹ := inv_pos.2 hμpos
  have he0 : ∀ x, 0 ≤ e x := fun x => by
    by_cases hx : x ∈ σ
    · rw [heσ' x hx]; exact mul_nonneg hepos.le hm'pos.le
    · rw [heo x hx]; exact mul_nonneg hepos.le (hz0 x)
  have he1 : ∑ x, e x = 1 := by
    simp only [e, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib, hz1, sum_bary ⟨v₀, hv₀⟩, sub_self, mul_zero,
      add_zero]
  have hesupp : supp e ⊆ supp z := by
    intro x hx
    rw [mem_supp] at hx ⊢
    by_cases hxσ : x ∈ σ
    · rw [hzv x hxσ]; linarith
    · rw [heo x hxσ] at hx
      intro h0; apply hx; rw [h0, mul_zero]
  have heσ : ∀ v ∈ σ, ∀ y, e y ≤ e v := by
    intro v hv y
    rw [heσ' v hv]
    by_cases hy : y ∈ σ
    · rw [heσ' y hy]
    · rw [heo y hy]; exact mul_le_mul_of_nonneg_left (hle y hy) hepos.le
  refine ⟨e, ⟨⟨⟨he0, he1, ?_⟩, fun x hx => ?_⟩, ?_⟩, μ, ⟨hμpos.le, hμ1⟩, ?_⟩
  · have hne : (supp e).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∀ x, e x = 0 := fun x => by
        by_contra hx; have := mem_supp.2 hx; rw [h] at this; exact Finset.notMem_empty _ this
      simp [this] at he1
    exact hF _ _ hzF hesupp hne
  · have hxσ : x ∉ σ := fun h => hx (supp_subset_of_suppIn hzW
      (by rw [mem_supp, hzv x h]; linarith))
    rw [heo x hxσ, hzW x hx, mul_zero]
  · refine Finset.ssubset_iff_of_subset (subset_amax_iff.2 heσ) |>.2 ⟨u₁, ?_, hu₁σ⟩
    rw [mem_amax]
    intro y
    have := heσ v₀ hv₀ y
    rwa [heσ' v₀ hv₀, hm1, ← heo u₁ hu₁σ] at this
  · simp only [e]
    rw [smul_add, smul_smul, mul_inv_cancel₀ hμpos.ne', one_smul]
    module

/-- **The frontier of a dual cell is seen injectively from the barycentre.** -/
theorem isConeInjective_bdual {σ : Finset V} (hσ : σ.Nonempty) :
    IsConeInjective (bary σ) (bdual F W σ) := by
  intro e he e' he' t ht t' ht' h
  obtain ⟨v, hv⟩ := hσ
  obtain ⟨u, hu, huσ⟩ := Finset.exists_of_ssubset he.2
  obtain ⟨u', hu', hu'σ⟩ := Finset.exists_of_ssubset he'.2
  have hev : ∀ y, e y ≤ e v := mem_amax.1 (he.2.le hv)
  have he'v : ∀ y, e' y ≤ e' v := mem_amax.1 (he'.2.le hv)
  have heu : e u = e v := le_antisymm (hev u) (mem_amax.1 hu v)
  have he'u : e' u' = e' v := le_antisymm (he'v u') (mem_amax.1 hu' v)
  have hx := fun y => congrFun h y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx
  have h1 := hx u
  have h2 := hx u'
  have h3 := hx v
  rw [bary_of_notMem huσ] at h1
  rw [bary_of_notMem hu'σ] at h2
  rw [bary_of_mem hv] at h3
  have hA : t * e v ≤ t' * e' v := by
    rw [← heu]; nlinarith [he'v u, ht'.1]
  have hB : t' * e' v ≤ t * e v := by
    rw [← he'u]; nlinarith [hev u', ht.1]
  have hc : (0 : ℝ) < (σ.card : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Finset.card_pos.2 ⟨v, hv⟩)
  have htt : t = t' := by
    have : (1 - t) * (σ.card : ℝ)⁻¹ = (1 - t') * (σ.card : ℝ)⁻¹ := by linarith
    have := mul_right_cancel₀ hc.ne' this
    linarith
  subst htt
  by_cases ht0 : t = 0
  · exact .inl ⟨ht0, ht0⟩
  · refine .inr ⟨rfl, ?_⟩
    have := congrArg (fun x => t⁻¹ • (x - (1 - t) • bary σ)) h
    simpa [smul_smul, inv_mul_cancel₀ ht0] using this

theorem bary_notMem_bdual {σ : Finset V} (hσ : σ.Nonempty) : bary σ ∉ bdual F W σ := fun h => by
  have := h.2
  rw [amax_bary hσ] at this
  exact lt_irrefl _ this

/-- **A dual cell is the cone from its barycentre on its frontier.** -/
theorem dual_eq_cone (hF : IsFaces F) {σ : Finset V} (hσF : F σ) (hσW : σ ⊆ W)
    (hσ : σ.Nonempty) : dual F W σ = insert (bary σ) (coneSet (bary σ) (bdual F W σ)) := by
  ext z
  constructor
  · intro hz
    by_cases hzb : z = bary σ
    · exact .inl hzb
    · obtain ⟨e, he, t, ht, rfl⟩ := exists_cone_rep hF hσ hz hzb
      exact .inr ⟨e, he, t, ht, rfl⟩
  · rintro (rfl | ⟨e, he, t, ht, rfl⟩)
    · exact odual_subset_dual (bary_mem_odual hσF hσW hσ)
    · exact cone_mem_dual hF hσ (bdual_subset_dual he) ht

/-! ### Polyhedra and dimensions -/

/-- The coordinate functional `z ↦ z x`. -/
def coordCAM (x : V) : (V → ℝ) →ᴬ[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).toContinuousAffineMap

omit [Fintype V] [DecidableEq V] in
theorem coordCAM_apply (x : V) (z : V → ℝ) : coordCAM x z = z x := rfl

/-- The sum functional. -/
def sumCAM : (V → ℝ) →ᴬ[ℝ] ℝ :=
  (∑ x, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℝ) x).toContinuousAffineMap

omit [DecidableEq V] in
theorem sumCAM_apply (z : V → ℝ) : sumCAM z = ∑ x, z x := by
  simp [sumCAM]

/-- The cell of `dual σ` in the simplex of `τ`. -/
def dualCell (τ σ : Finset V) : Set (V → ℝ) :=
  {z | (∀ x, 0 ≤ z x) ∧ SuppIn z τ ∧ ∑ x, z x = 1 ∧ ∀ v ∈ σ, ∀ y, z y ≤ z v}

omit [DecidableEq V] in
theorem isConvexPolyhedron_nonneg : IsConvexPolyhedron {z : V → ℝ | ∀ x, 0 ≤ z x} := by
  convert isConvexPolyhedron_setOf_forall (fun x : V => -coordCAM x) using 1
  ext z
  simp only [mem_ofPred_eq, ContinuousAffineMap.neg_apply, coordCAM_apply, neg_nonpos]

omit [DecidableEq V] in
theorem isConvexPolyhedron_suppIn (τ : Finset V) : IsConvexPolyhedron {z : V → ℝ | SuppIn z τ} := by
  convert (isConvexPolyhedron_setOf_forall (fun x : {x // x ∉ τ} => coordCAM (x : V))).inter
    (isConvexPolyhedron_setOf_forall (fun x : {x // x ∉ τ} => -coordCAM (x : V))) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.neg_apply, coordCAM_apply,
    neg_nonpos, SuppIn, Subtype.forall]
  exact ⟨fun h => ⟨fun x hx => (h x hx).le, fun x hx => (h x hx).ge⟩,
    fun h x hx => le_antisymm (h.1 x hx) (h.2 x hx)⟩

omit [DecidableEq V] in
theorem isConvexPolyhedron_sum : IsConvexPolyhedron {z : V → ℝ | ∑ x, z x = 1} := by
  convert (isConvexPolyhedron_setOf_le (sumCAM - ContinuousAffineMap.const ℝ (V → ℝ) (1 : ℝ))).inter
    (isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ (V → ℝ) (1 : ℝ) - sumCAM)) using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, ContinuousAffineMap.sub_apply, sumCAM_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, sub_nonpos]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

omit [DecidableEq V] in
theorem isConvexPolyhedron_max (σ : Finset V) :
    IsConvexPolyhedron {z : V → ℝ | ∀ v ∈ σ, ∀ y, z y ≤ z v} := by
  convert isConvexPolyhedron_setOf_forall (fun p : σ × V => coordCAM p.2 - coordCAM (p.1 : V))
    using 1
  ext z
  simp only [mem_ofPred_eq, ContinuousAffineMap.sub_apply, coordCAM_apply, sub_nonpos,
    Prod.forall, Subtype.forall]

omit [DecidableEq V] in
theorem isCell_dualCell (τ σ : Finset V) : IsConvexCell (dualCell τ σ) := by
  have hcp : IsConvexPolyhedron (dualCell τ σ) := by
    convert ((isConvexPolyhedron_nonneg (V := V)).inter (isConvexPolyhedron_suppIn τ)).inter
      (isConvexPolyhedron_sum.inter (isConvexPolyhedron_max σ)) using 1
    ext z
    simp only [dualCell, mem_ofPred_eq, mem_inter_iff]
    tauto
  refine ⟨hcp, ?_⟩
  refine Metric.isCompact_of_isClosed_isBounded hcp.isClosed
    (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1) |>.subset ?_)
  rintro z ⟨h0, -, h1, -⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x
  rw [Real.norm_of_nonneg (h0 x)]
  calc z x ≤ ∑ y, z y := Finset.single_le_sum (fun y _ => h0 y) (mem_univ x)
    _ = 1 := h1

/-- The faces of `F` in `W`, as a finset. -/
def facesIn (F : Finset V → Prop) (W : Finset V) : Finset (Finset V) :=
  open Classical in univ.powerset.filter fun τ => F τ ∧ τ ⊆ W

theorem mem_facesIn {τ : Finset V} : τ ∈ facesIn F W ↔ F τ ∧ τ ⊆ W := by
  classical
  simp [facesIn]

theorem dual_eq_iUnion (hF : IsFaces F) (σ : Finset V) :
    dual F W σ = ⋃ τ ∈ facesIn F W, dualCell τ σ := by
  ext z
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨⟨h0, h1, hF'⟩, hW⟩, hσ⟩
    exact ⟨supp z, mem_facesIn.2 ⟨hF', supp_subset_of_suppIn hW⟩, h0, suppIn_supp z, h1,
      subset_amax_iff.1 hσ⟩
  · rintro ⟨τ, hτ, h0, hτz, h1, hσ⟩
    obtain ⟨hτF, hτW⟩ := mem_facesIn.1 hτ
    have hX : z ∈ Xs F := by
      refine ⟨h0, h1, hF _ _ hτF (supp_subset_of_suppIn hτz) ?_⟩
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have : ∀ x, z x = 0 := fun x => by
        by_contra hx; have := mem_supp.2 hx; rw [h] at this; exact Finset.notMem_empty _ this
      simp [this] at h1
    exact ⟨⟨hX, fun x hx => hτz x fun h => hx (hτW h)⟩, subset_amax_iff.2 hσ⟩

theorem isCompactPolyhedron_dual (hF : IsFaces F) (σ : Finset V) :
    IsCompactPolyhedron (dual F W σ) := by
  rw [dual_eq_iUnion hF]
  refine isCompactPolyhedron_iff_cells.2 ⟨(fun τ => dualCell τ σ) '' (facesIn F W : Set _),
    (finite_toSet _).image _, ?_, ?_⟩
  · rintro _ ⟨τ, -, rfl⟩; exact isCell_dualCell τ σ
  · rw [sUnion_image]; rfl

theorem bdual_eq_iUnion (σ : Finset V) :
    bdual F W σ = ⋃ u : {u // u ∉ σ}, dual F W (insert (u : V) σ) := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hz, hσ⟩
    obtain ⟨u, hu, huσ⟩ := Finset.exists_of_ssubset hσ
    exact ⟨⟨u, huσ⟩, hz, Finset.insert_subset hu hσ.le⟩
  · rintro ⟨⟨u, huσ⟩, hz, hsub⟩
    exact ⟨hz, Finset.ssubset_iff_of_subset ((Finset.subset_insert u σ).trans hsub) |>.2
      ⟨u, hsub (Finset.mem_insert_self u σ), huσ⟩⟩

theorem isCompactPolyhedron_bdual (hF : IsFaces F) (σ : Finset V) :
    IsCompactPolyhedron (bdual F W σ) := by
  rw [bdual_eq_iUnion]
  exact IsCompactPolyhedron.iUnion fun u => isCompactPolyhedron_dual hF _

theorem dimLE_dual (hF : IsFaces F) {k : ℕ} (hk : ∀ τ, F τ → τ ⊆ W → τ.card ≤ k + 1)
    (σ : Finset V) : DimLE (dual F W σ) ((k : ℤ) + 1 - σ.card) := by
  rw [dual_eq_iUnion hF]
  refine DimLE.biUnion (finite_toSet _) fun τ hτ => ?_
  obtain ⟨hτF, hτW⟩ := mem_facesIn.1 hτ
  by_cases hστ : σ ⊆ τ
  · refine (dimLE_slab hστ (S := dualCell τ σ) fun z hz => ⟨hz.2.1, hz.2.2.1,
      fun x hx y hy => le_antisymm (hz.2.2.2 y hy x) (hz.2.2.2 x hx y)⟩).mono subset_rfl ?_
    have := hk τ hτF hτW
    omega
  · -- the cell is empty
    obtain ⟨v, hvσ, hvτ⟩ := Finset.not_subset.1 hστ
    refine (dimLE_empty _).mono (fun z hz => ?_) le_rfl
    exfalso
    obtain ⟨h0, hτz, h1, hσz⟩ := hz
    have hzv := hτz v hvτ
    have : ∀ y, z y = 0 := fun y => le_antisymm (hzv ▸ hσz v hvσ y) (h0 y)
    simp [this] at h1

theorem dimLE_bdual (hF : IsFaces F) {k : ℕ} (hk : ∀ τ, F τ → τ ⊆ W → τ.card ≤ k + 1)
    (σ : Finset V) : DimLE (bdual F W σ) ((k : ℤ) - σ.card) := by
  rw [bdual_eq_iUnion]
  refine (DimLE.biUnion (s := (univ : Set {u // u ∉ σ}))
    (S := fun u => dual F W (insert (u : V) σ)) finite_univ fun u _ =>
    (dimLE_dual hF hk _).mono subset_rfl ?_).mono (fun z hz => ?_) le_rfl
  · rw [Finset.card_insert_of_notMem u.2]
    push_cast
    omega
  · obtain ⟨u, hu⟩ := mem_iUnion.1 hz
    exact mem_biUnion (mem_univ u) hu

end Bary

end TopComb.MW.PushOffK
