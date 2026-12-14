module

public import VietorisThickening.Basic

@[expose] public section

/-!
# Linear homotopies and partial couplings: Lemmas 2.1 and 2.2 of arXiv:2206.08812

* Lemma 2.1 (`lemma_2_1`): if `f : A → 𝒫_fin(X)` is continuous on a set `A` of finitely supported
  probability laws, then `(μ, t) ↦ (1 − t)μ + t f(μ)` is continuous on `A × [0, 1]`. It follows
  from the joint continuity of convex combinations in the first Wasserstein metric
  (`TopComb.FiniteProbability.continuous_mix`).
* Lemma 2.2 (`lemma_2_2`, the partial coupling lemma): a partial transport plan `c` between `μ`
  and `ν` (nonnegative, with row sums at most the masses of `μ` and column sums at most the masses
  of `ν`) of total mass `c` bounds
  `d_W(μ, ν) ≤ ∑ c_{ij} d(x_i, y_j) + (1 − c) diam(supp μ ∪ supp ν)`. The proof completes `c` to
  a transport plan by `c̃_{ij} = c_{ij} + (a_i − ∑_j c_{ij})(b_j − ∑_i c_{ij}) / (1 − c)`, as in
  the paper; when `c = 1` the plan `c` is already a transport plan (the residues vanish). The
  diameter may be replaced by any bound `D` on the distances between `supp μ` and `supp ν`
  (`dist_le_cost_add_mul`).
-/

noncomputable section

open Set Metric TopComb TopComb.FiniteProbability unitInterval

namespace VietorisThickening

variable {X : Type*}

section Lemma21

variable [MetricSpace X]

/-- **Lemma 2.1.** Linear homotopies to a continuous map are continuous. -/
theorem lemma_2_1 {A : Set (FiniteProbability X)} {f : FiniteProbability X → FiniteProbability X}
    (hf : ContinuousOn f A) :
    ContinuousOn (fun q : FiniteProbability X × I => mix q.2 q.1 (f q.1)) (A ×ˢ univ) := by
  have h1 : ContinuousOn (fun q : FiniteProbability X × I => f q.1) (A ×ˢ univ) :=
    hf.comp continuousOn_fst fun _ hq => (mem_prod.mp hq).1
  have h : ContinuousOn (fun q : FiniteProbability X × I => (q.2, q.1, f q.1)) (A ×ˢ univ) :=
    continuousOn_snd.prodMk (continuousOn_fst.prodMk h1)
  have h2 := (FiniteProbability.continuous_mix (X := X)).comp_continuousOn h
  exact h2

end Lemma21

namespace FiniteProbability

/-! ### Row and column sums -/

/-- A row sum of a finitely supported matrix, over any finite set of columns that contains the
second coordinates of its support. -/
theorem mapDomain_fst_apply {Y : Type*} {w : (X × Y) →₀ ℝ} {t : Finset Y}
    (ht : ∀ p ∈ w.support, p.2 ∈ t) (x : X) :
    w.mapDomain Prod.fst x = ∑ y ∈ t, w (x, y) := by
  classical
  have hsub : w.support ⊆ w.support.image Prod.fst ×ˢ t := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, ht p hp⟩
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_of_support_subset w hsub _ (by simp),
    Finset.sum_product]
  simp only [Finsupp.single_apply]
  by_cases hx : x ∈ w.support.image Prod.fst
  · rw [Finset.sum_eq_single x (fun b _ hb => Finset.sum_eq_zero fun _ _ => by simp [hb])
      (fun h => absurd hx h)]
    simp
  · rw [Finset.sum_eq_zero fun b hb => Finset.sum_eq_zero fun _ _ => by
      simp only [ite_eq_right_iff]
      rintro rfl
      exact absurd hb hx]
    refine (Finset.sum_eq_zero fun y _ => Finsupp.notMem_support_iff.mp fun h => hx ?_).symm
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

/-- A column sum of a finitely supported matrix. -/
theorem mapDomain_snd_apply {Y : Type*} {w : (X × Y) →₀ ℝ} {s : Finset X}
    (hs : ∀ p ∈ w.support, p.1 ∈ s) (y : Y) :
    w.mapDomain Prod.snd y = ∑ x ∈ s, w (x, y) := by
  classical
  have hw : w.mapDomain Prod.snd = (w.mapDomain Prod.swap).mapDomain Prod.fst := by
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [hw, mapDomain_fst_apply (t := s) (fun p hp => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact hs q hq) y]
  exact Finset.sum_congr rfl fun x _ =>
    Finsupp.mapDomain_apply_of_injective Prod.swap_injective w (x, y)

/-- The total of a law is the sum of its masses over its support. -/
theorem sum_weights (μ : FiniteProbability X) : ∑ x ∈ μ.weights.support, μ.weights x = 1 :=
  μ.total

/-! ### Partial couplings -/

/-- A partial transport plan between `μ` and `ν`: a nonnegative finitely supported matrix whose row
sums are at most the masses of `μ` and whose column sums are at most the masses of `ν`. -/
structure PartialCoupling (μ ν : FiniteProbability X) where
  weights : (X × X) →₀ ℝ
  nonneg : ∀ p, 0 ≤ weights p
  fst_le : ∀ x, weights.mapDomain Prod.fst x ≤ μ.weights x
  snd_le : ∀ y, weights.mapDomain Prod.snd y ≤ ν.weights y

namespace PartialCoupling

variable {μ ν : FiniteProbability X}

/-- The transported mass `∑ c_{ij}`. -/
def mass (c : PartialCoupling μ ν) : ℝ := c.weights.sum fun _ t => t

variable [MetricSpace X] in
/-- The cost `∑ c_{ij} d(x_i, y_j)`. -/
def cost (c : PartialCoupling μ ν) : ℝ := c.weights.sum fun p t => t * dist p.1 p.2

/-- A transport plan is a partial transport plan of mass one. -/
def ofCoupling (π : Coupling μ ν) : PartialCoupling μ ν where
  weights := π.weights
  nonneg := π.nonneg
  fst_le x := by rw [π.fst_eq]
  snd_le y := by rw [π.snd_eq]

theorem mapDomain_nonneg (c : PartialCoupling μ ν) {Y : Type*} (f : X × X → Y) (y : Y) :
    0 ≤ c.weights.mapDomain f y :=
  Finsupp.mapDomain_nonneg c.nonneg y

/-- A partial plan lives on `supp μ × supp ν`. -/
theorem fst_mem_support (c : PartialCoupling μ ν) {p : X × X} (hp : p ∈ c.weights.support) :
    p.1 ∈ μ.weights.support := by
  classical
  refine Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hp ?_
  have hrow := c.fst_le p.1
  rw [h0, mapDomain_fst_apply (t := c.weights.support.image Prod.snd)
    (fun q hq => Finset.mem_image_of_mem _ hq)] at hrow
  have hle : c.weights (p.1, p.2) ≤ 0 := hrow.trans' (Finset.single_le_sum
    (f := fun y => c.weights (p.1, y)) (fun y _ => c.nonneg _) (Finset.mem_image_of_mem _ hp))
  exact le_antisymm hle (c.nonneg _)

theorem snd_mem_support (c : PartialCoupling μ ν) {p : X × X} (hp : p ∈ c.weights.support) :
    p.2 ∈ ν.weights.support := by
  classical
  refine Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hp ?_
  have hcol := c.snd_le p.2
  rw [h0, mapDomain_snd_apply (s := c.weights.support.image Prod.fst)
    (fun q hq => Finset.mem_image_of_mem _ hq)] at hcol
  have hle : c.weights (p.1, p.2) ≤ 0 := hcol.trans' (Finset.single_le_sum
    (f := fun x => c.weights (x, p.2)) (fun x _ => c.nonneg _) (Finset.mem_image_of_mem _ hp))
  exact le_antisymm hle (c.nonneg _)

theorem mass_eq_sum_fst (c : PartialCoupling μ ν) :
    c.mass = ∑ x ∈ μ.weights.support, c.weights.mapDomain Prod.fst x := by
  classical
  rw [mass, ← Finsupp.sum_mapDomain_index (h := fun _ t => t) (fun _ => rfl) (fun _ _ _ => rfl)]
  refine Finsupp.sum_of_support_subset _ (fun x hx => ?_) _ (fun _ _ => rfl)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact c.fst_mem_support hp

theorem mass_eq_sum_snd (c : PartialCoupling μ ν) :
    c.mass = ∑ y ∈ ν.weights.support, c.weights.mapDomain Prod.snd y := by
  classical
  rw [mass, ← Finsupp.sum_mapDomain_index (h := fun _ t => t) (fun _ => rfl) (fun _ _ _ => rfl)]
  refine Finsupp.sum_of_support_subset _ (fun y hy => ?_) _ (fun _ _ => rfl)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hy)
  exact c.snd_mem_support hp

theorem mass_le_one (c : PartialCoupling μ ν) : c.mass ≤ 1 := by
  rw [mass_eq_sum_fst, ← sum_weights μ]
  exact Finset.sum_le_sum fun x _ => c.fst_le x

theorem mass_nonneg (c : PartialCoupling μ ν) : 0 ≤ c.mass :=
  Finset.sum_nonneg fun p _ => c.nonneg p

variable [MetricSpace X] in
theorem cost_nonneg (c : PartialCoupling μ ν) : 0 ≤ c.cost :=
  Finset.sum_nonneg fun p _ => mul_nonneg (c.nonneg p) dist_nonneg

/-- The masses of `μ` that `c` does not move, `a_i − ∑_j c_{ij}`. -/
def resFst (c : PartialCoupling μ ν) : X →₀ ℝ := μ.weights - c.weights.mapDomain Prod.fst

/-- The masses of `ν` that `c` does not fill, `b_j − ∑_i c_{ij}`. -/
def resSnd (c : PartialCoupling μ ν) : X →₀ ℝ := ν.weights - c.weights.mapDomain Prod.snd

theorem resFst_nonneg (c : PartialCoupling μ ν) (x : X) : 0 ≤ c.resFst x :=
  sub_nonneg.mpr (c.fst_le x)

theorem resSnd_nonneg (c : PartialCoupling μ ν) (y : X) : 0 ≤ c.resSnd y :=
  sub_nonneg.mpr (c.snd_le y)

theorem resFst_support (c : PartialCoupling μ ν) : c.resFst.support ⊆ μ.weights.support := by
  intro x hx
  refine Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hx ?_
  have := c.mapDomain_nonneg Prod.fst x
  have := c.fst_le x
  simp only [resFst, Finsupp.coe_sub, Pi.sub_apply, h0]
  linarith

theorem resSnd_support (c : PartialCoupling μ ν) : c.resSnd.support ⊆ ν.weights.support := by
  intro x hx
  refine Finsupp.mem_support_iff.mpr fun h0 => Finsupp.mem_support_iff.mp hx ?_
  have := c.mapDomain_nonneg Prod.snd x
  have := c.snd_le x
  simp only [resSnd, Finsupp.coe_sub, Pi.sub_apply, h0]
  linarith

theorem sum_resFst (c : PartialCoupling μ ν) :
    ∑ x ∈ μ.weights.support, c.resFst x = 1 - c.mass := by
  simp [resFst, Finset.sum_sub_distrib, sum_weights, mass_eq_sum_fst]

theorem sum_resSnd (c : PartialCoupling μ ν) :
    ∑ y ∈ ν.weights.support, c.resSnd y = 1 - c.mass := by
  simp [resSnd, Finset.sum_sub_distrib, sum_weights, mass_eq_sum_snd]

/-- The product of the residues, `(a_i − ∑_j c_{ij})(b_j − ∑_i c_{ij})`. -/
def resProd (c : PartialCoupling μ ν) : (X × X) →₀ ℝ :=
  Finsupp.onFinset (μ.weights.support ×ˢ ν.weights.support)
    (fun p => c.resFst p.1 * c.resSnd p.2) fun _ hp => Finset.mem_product.mpr
      ⟨c.resFst_support (Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hp)),
        c.resSnd_support (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hp))⟩

theorem resProd_apply (c : PartialCoupling μ ν) (p : X × X) :
    c.resProd p = c.resFst p.1 * c.resSnd p.2 := rfl

theorem resProd_support (c : PartialCoupling μ ν) :
    c.resProd.support ⊆ μ.weights.support ×ˢ ν.weights.support :=
  Finsupp.support_onFinset_subset

/-- The completion `c̃ = c + (1 − c)⁻¹ (a − ∑_j c)(b − ∑_i c)` of a partial plan. -/
def completion (c : PartialCoupling μ ν) : Coupling μ ν where
  weights := c.weights + (1 - c.mass)⁻¹ • c.resProd
  nonneg p := add_nonneg (c.nonneg p) (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr c.mass_le_one))
    (mul_nonneg (c.resFst_nonneg _) (c.resSnd_nonneg _)))
  fst_eq := by
    ext x
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.add_apply, Finsupp.smul_apply,
      mapDomain_fst_apply (t := ν.weights.support)
        (fun p hp => (Finset.mem_product.mp (c.resProd_support hp)).2) x]
    simp only [resProd_apply, ← Finset.mul_sum, sum_resSnd, smul_eq_mul]
    have hres : (1 - c.mass)⁻¹ * (c.resFst x * (1 - c.mass)) = c.resFst x := by
      rcases eq_or_ne (1 - c.mass) 0 with h | h
      · have hzero : c.resFst x = 0 := by
          by_cases hx : x ∈ μ.weights.support
          · have hs := c.sum_resFst
            rw [h] at hs
            exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => c.resFst_nonneg y).mp hs x hx
          · exact Finsupp.notMem_support_iff.mp fun h' => hx (c.resFst_support h')
        simp [hzero]
      · field_simp
    rw [hres, resFst, Finsupp.coe_sub, Pi.sub_apply]
    ring
  snd_eq := by
    ext y
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.add_apply, Finsupp.smul_apply,
      mapDomain_snd_apply (s := μ.weights.support)
        (fun p hp => (Finset.mem_product.mp (c.resProd_support hp)).1) y]
    simp only [resProd_apply, ← Finset.sum_mul, sum_resFst, smul_eq_mul]
    have hres : (1 - c.mass)⁻¹ * ((1 - c.mass) * c.resSnd y) = c.resSnd y := by
      rcases eq_or_ne (1 - c.mass) 0 with h | h
      · have hzero : c.resSnd y = 0 := by
          by_cases hy : y ∈ ν.weights.support
          · have hs := c.sum_resSnd
            rw [h] at hs
            exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => c.resSnd_nonneg x).mp hs y hy
          · exact Finsupp.notMem_support_iff.mp fun h' => hy (c.resSnd_support h')
        simp [hzero]
      · field_simp
    rw [hres, resSnd, Finsupp.coe_sub, Pi.sub_apply]
    ring

/-- The completed plan dominates the partial plan, `c_{ij} ≤ c̃_{ij}`. -/
theorem le_completion (c : PartialCoupling μ ν) (p : X × X) :
    c.weights p ≤ c.completion.weights p :=
  le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr c.mass_le_one))
    (mul_nonneg (c.resFst_nonneg _) (c.resSnd_nonneg _)))

variable [MetricSpace X] in
/-- The cost of the completion is at most `cost c + (1 − c) D` when `D` bounds the distances from
`supp μ` to `supp ν`. -/
theorem cost_completion_le (c : PartialCoupling μ ν) {D : ℝ}
    (hD : ∀ x ∈ μ.weights.support, ∀ y ∈ ν.weights.support, dist x y ≤ D) :
    c.completion.cost ≤ c.cost + (1 - c.mass) * D := by
  have hm := sub_nonneg.mpr c.mass_le_one
  change (c.weights + (1 - c.mass)⁻¹ • c.resProd).sum (fun p t => t * dist p.1 p.2) ≤ _
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_smul_index' (by simp)]
  refine add_le_add (le_refl _) ?_
  rw [Finsupp.sum_of_support_subset _ c.resProd_support _ (by simp), Finset.sum_product]
  calc ∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support,
        (1 - c.mass)⁻¹ * c.resProd (x, y) * dist (x, y).1 (x, y).2
      ≤ ∑ x ∈ μ.weights.support, ∑ y ∈ ν.weights.support,
        (1 - c.mass)⁻¹ * (c.resFst x * c.resSnd y) * D :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
          mul_le_mul_of_nonneg_left (hD x hx y hy) (mul_nonneg (inv_nonneg.mpr hm)
            (mul_nonneg (c.resFst_nonneg _) (c.resSnd_nonneg _)))
    _ = (1 - c.mass)⁻¹ * (1 - c.mass) * (1 - c.mass) * D := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sum_resSnd]
        rw [sum_resFst]
    _ ≤ (1 - c.mass) * D := by
        rcases eq_or_ne (1 - c.mass) 0 with h | h
        · simp [h]
        · rw [inv_mul_cancel₀ h, one_mul]

end PartialCoupling

variable [MetricSpace X] in
/-- The partial coupling estimate with any bound `D` on the distances between the supports. -/
theorem dist_le_cost_add_mul {μ ν : FiniteProbability X} (c : PartialCoupling μ ν) {D : ℝ}
    (hD : ∀ x ∈ μ.weights.support, ∀ y ∈ ν.weights.support, dist x y ≤ D) :
    dist μ ν ≤ c.cost + (1 - c.mass) * D :=
  (dist_le_cost c.completion).trans (c.cost_completion_le hD)

end FiniteProbability

open FiniteProbability

variable [MetricSpace X]

/-- **Lemma 2.2** (partial coupling lemma). -/
theorem lemma_2_2 {μ ν : FiniteProbability X} (c : PartialCoupling μ ν) :
    dist μ ν ≤ c.cost + (1 - c.mass) *
      diam ((μ.weights.support : Set X) ∪ ν.weights.support) :=
  dist_le_cost_add_mul c fun _ hx _ hy => dist_le_diam_of_mem
    ((μ.weights.support.finite_toSet.union ν.weights.support.finite_toSet).isBounded)
    (Or.inl hx) (Or.inr hy)

end VietorisThickening
