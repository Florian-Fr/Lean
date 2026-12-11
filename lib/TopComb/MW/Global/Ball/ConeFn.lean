module

public import TopComb.RegNbhd.ConeNbhd

@[expose] public section

/-!
# Cone functions: cones over finite unions of simplices (Ball package, B1)

Let `a ∈ ℝ^d` and let `T` be a finite family of affinely independent sets `s`, none of whose affine
spans contains `a`. The cone from `a` over `⋃ s ∈ T, conv s`, with the apex added, is the zero set
of a PL function `ρ ≥ 0` all of whose sublevel sets `{ρ ≤ ε}` (`ε > 0`) are `a` plus a star body
with a homogeneous PL gauge, positive off `0` (`exists_cone_fn`). Hence each `{ρ ≤ ε}` is a PL
ball with interior `{ρ < ε}` (`RegNbhd.isPLBall_gauge`).

Route: the cone over one simplex `conv s` is the simplex `conv (insert a s)`, the zero set of a
wedge function at the apex `a` (`RegNbhd.wedgeFn`, for the `#s` linearly independent vectors
`v − a`, `v ∈ s`). Take the minimum over `T` and over one degenerate wedge whose zero set is `{a}`.
This generalizes `RegNbhd.exists_coneDisk_fn` (bases that are segments) to bases of any dimension.
-/

noncomputable section

open Set Finset TopComb TopComb.RegNbhd

namespace TopComb.MW

variable {d : ℕ}

/-- The vectors from a point off the affine span of an affinely independent set to its points
are linearly independent. -/
theorem linearIndependent_sub_of_notMem_affineSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) {a : E}
    (ha : a ∉ affineSpan ℝ (s : Set E)) : LinearIndependent ℝ fun v : s => (v : E) - a := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : ∑ v : s, g v • (v : E) = (∑ v : s, g v) • a := by
    have : ∑ v : s, g v • ((v : E) - a) = ∑ v : s, g v • (v : E) - (∑ v : s, g v) • a := by
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [this] at hg
    exact sub_eq_zero.1 hg
  by_cases hS : ∑ v : s, g v = 0
  · rw [hS, zero_smul] at hsum
    rw [affineIndependent_iff_of_fintype] at hs
    refine hs g hS ?_
    rw [Finset.weightedVSub_eq_linear_combination _ hS]
    simpa using hsum
  · exfalso
    apply ha
    set w : s → ℝ := fun v => (∑ v : s, g v)⁻¹ * g v
    have hw : ∑ v : s, w v = 1 := by
      simp only [w, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS
    have hmem := affineCombination_mem_affineSpan (k := ℝ) hw ((↑) : s → E)
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hmem
    have : ∑ v : s, w v • (v : E) = a := by
      have h1 : ∑ v : s, w v • (v : E) = (∑ v : s, g v)⁻¹ • ∑ v : s, g v • (v : E) := by
        simp only [w, Finset.smul_sum, smul_smul]
      rw [h1, hsum, smul_smul, inv_mul_cancel₀ hS, one_smul]
    rw [this] at hmem
    exact affineSpan_mono ℝ (by simp) hmem

/-- The cone over the convex hull of an affinely independent set, from a point off its affine
span, with the apex added, is the zero set of a wedge function. -/
theorem exists_wedge_coneOver_convexHull (a : Fin d → ℝ) (s : Finset (Fin d → ℝ))
    (hs : AffineIndependent ℝ ((↑) : s → Fin d → ℝ)) (ha : a ∉ affineSpan ℝ (s : Set _)) :
    ∃ (k : ℕ) (L : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)), ∀ x,
      wedgeFn L k a x = 0 ↔ x ∈ insert a (coneOver a (convexHull ℝ (s : Set (Fin d → ℝ)))) := by
  classical
  set k := s.card
  set e : Fin k ≃ s := s.equivFin.symm
  set u : Fin k → Fin d → ℝ := fun i => (e i : Fin d → ℝ) - a
  have hu : LinearIndependent ℝ u :=
    (linearIndependent_sub_of_notMem_affineSpan hs ha).comp e e.injective
  have hkd : k ≤ d := by simpa using hu.fintype_card_le_finrank
  obtain ⟨B, hB⟩ := exists_linearEquiv_castLE hkd hu
  refine ⟨k, B.symm, fun x => ?_⟩
  rw [wedgeFn_eq_zero_iff B.symm hkd (u := u) (fun i => by rw [← hB i]; simp) a x]
  -- sums over `Fin k` are sums over `s`
  have hsumE : ∀ c : Fin k → ℝ, ∑ i, c i • u i = ∑ v : s, c (e.symm v) • ((v : Fin d → ℝ) - a) :=
    fun c => (e.symm.sum_comp fun i => c i • u i).symm.trans (by simp [u])
  constructor
  · rintro ⟨c, hc0, hc1, rfl⟩
    set t := ∑ i, c i
    rcases (Finset.sum_nonneg fun i _ => hc0 i).eq_or_lt with ht | ht
    · have hc : ∀ i, c i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc0 i).1 ht.symm i (Finset.mem_univ _)
      left
      simp [hc]
    · right
      set w : (Fin d → ℝ) → ℝ := fun v => if hv : v ∈ s then c (e.symm ⟨v, hv⟩) / t else 0
      have hwv : ∀ v : s, w v = c (e.symm v) / t := fun v => by simp [w]
      have hw0 : ∀ y ∈ s, 0 ≤ w y := fun y hy => by
        rw [hwv ⟨y, hy⟩]
        exact div_nonneg (hc0 _) ht.le
      have hwsum : ∑ y ∈ s, w y = 1 := by
        rw [← Finset.sum_coe_sort s]
        simp only [hwv]
        rw [← Finset.sum_div, e.symm.sum_comp (fun i => c i)]
        exact div_self ht.ne'
      set z := s.centerMass w id
      have hz : z ∈ convexHull ℝ (s : Set (Fin d → ℝ)) := by
        rw [Finset.convexHull_eq]
        exact ⟨w, hw0, hwsum, rfl⟩
      refine ⟨z, hz, t, ⟨ht.le, hc1⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module', hsumE]
      have hzexp : z = ∑ v ∈ s, w v • v := by
        simp [z, Finset.centerMass, hwsum]
      have : t • (z - a) = ∑ v : s, c (e.symm v) • ((v : Fin d → ℝ) - a) := by
        rw [hzexp, ← Finset.sum_coe_sort s]
        have h1 : ∑ v : s, w v • (v : Fin d → ℝ) - a = ∑ v : s, w v • ((v : Fin d → ℝ) - a) := by
          have hw1 : ∑ v : s, w v = 1 := by rwa [Finset.sum_coe_sort s w]
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [h1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hwv v, smul_smul, mul_div_cancel₀ _ ht.ne']
      rw [this]
      abel
  · rintro (rfl | ⟨z, hz, t, ht, rfl⟩)
    · exact ⟨0, fun _ => le_rfl, by simp, by simp⟩
    · rw [Finset.convexHull_eq] at hz
      obtain ⟨w, hw0, hwsum, rfl⟩ := hz
      refine ⟨fun i => t * w (e i), fun i => mul_nonneg ht.1 (hw0 _ (e i).2), ?_, ?_⟩
      · rw [← Finset.mul_sum]
        have : ∑ i, w (e i : Fin d → ℝ) = 1 := by
          rw [e.sum_comp (fun v : s => w v), Finset.sum_coe_sort s w, hwsum]
        rw [this, mul_one]
        exact ht.2
      · rw [AffineMap.lineMap_apply_module', hsumE]
        simp only [Equiv.apply_symm_apply]
        have hc : s.centerMass w id = ∑ v ∈ s, w v • v := by
          simp [Finset.centerMass, hwsum]
        rw [hc, ← Finset.sum_coe_sort s]
        have hw1 : ∑ v : s, w v = 1 := by rwa [Finset.sum_coe_sort s w]
        have : ∑ v : s, w v • (v : Fin d → ℝ) - a = ∑ v : s, w v • ((v : Fin d → ℝ) - a) := by
          simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [this, Finset.smul_sum]
        simp only [smul_smul]
        abel

/-- **Cone functions.** The cone from `a` over a finite union of simplices whose affine spans
miss `a`, with the apex added, is the zero set of a PL function `ρ ≥ 0` whose sublevel sets are
`a` plus star bodies with homogeneous PL gauges. -/
theorem exists_cone_fn (a : Fin d → ℝ) (T : Finset (Finset (Fin d → ℝ)))
    (hT : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → Fin d → ℝ))
    (ha : ∀ s ∈ T, a ∉ affineSpan ℝ (s : Set (Fin d → ℝ))) :
    ∃ ρ : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn ρ univ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ x, ρ x = 0 ↔
        x ∈ insert a (coneOver a (⋃ s ∈ T, convexHull ℝ (s : Set (Fin d → ℝ))))) ∧
      ∀ ε, 0 < ε → ∃ γ : (Fin d → ℝ) → ℝ, TauCeti.IsPiecewiseAffineOn γ univ ∧
        (∀ (t : ℝ) x, 0 ≤ t → γ (t • x) = t * γ x) ∧ (∀ x, x ≠ 0 → 0 < γ x) ∧
        {x | ρ x ≤ ε} = {x | γ (x - a) ≤ 1} ∧ {x | ρ x < ε} = {x | γ (x - a) < 1} := by
  classical
  -- one wedge per simplex, and the empty simplex (zero set `{a}`)
  have hT' : ∀ s ∈ insert ∅ T, AffineIndependent ℝ ((↑) : s → Fin d → ℝ) ∧
      a ∉ affineSpan ℝ (s : Set (Fin d → ℝ)) := by
    intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨affineIndependent_of_subsingleton ℝ _, by simpa using AffineSubspace.notMem_bot ℝ (Fin d → ℝ) a⟩
    · exact ⟨hT s hs, ha s hs⟩
  set I := insert ∅ T
  choose k L hkL using fun s : I => exists_wedge_coneOver_convexHull a s (hT' s s.2).1
    (hT' s s.2).2
  have hIne : (Finset.univ : Finset I).Nonempty := ⟨⟨∅, Finset.mem_insert_self _ _⟩, mem_univ _⟩
  -- the zero set of the minimum
  have hcone : ∀ x, x ∈ insert a (coneOver a (⋃ s ∈ T, convexHull ℝ (s : Set (Fin d → ℝ)))) ↔
      ∃ s : I, x ∈ insert a (coneOver a (convexHull ℝ (s : Set (Fin d → ℝ)))) := by
    intro x
    constructor
    · rintro (rfl | ⟨z, hz, t, ht, rfl⟩)
      · exact ⟨⟨∅, Finset.mem_insert_self _ _⟩, Set.mem_insert _ _⟩
      · obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
        exact ⟨⟨s, Finset.mem_insert_of_mem hs⟩, Or.inr ⟨z, hzs, t, ht, rfl⟩⟩
    · rintro ⟨⟨s, hs⟩, rfl | ⟨z, hz, t, ht, rfl⟩⟩
      · exact Set.mem_insert _ _
      · rcases Finset.mem_insert.1 hs with rfl | hs
        · simp at hz
        · exact Or.inr ⟨z, Set.mem_iUnion₂.2 ⟨s, hs, hz⟩, t, ht, rfl⟩
  set ρ : (Fin d → ℝ) → ℝ := fun x => (Finset.univ : Finset I).inf' hIne
    fun s => wedgeFn (L s) (k s) a x
  refine ⟨ρ, isPiecewiseAffineOn_inf' _ hIne _ fun s => isPiecewiseAffineOn_wedgeFn _ _ _ _,
    fun x => (Finset.le_inf'_iff hIne _).2 fun s _ => wedgeFn_nonneg _ _ _ _, fun x => ?_,
    fun ε hε => ?_⟩
  · rw [hcone]
    constructor
    · intro h
      obtain ⟨s, -, hs⟩ := (Finset.inf'_le_iff hIne).1 h.le
      exact ⟨s, (hkL s x).1 (le_antisymm hs (wedgeFn_nonneg _ _ _ _))⟩
    · rintro ⟨s, hs⟩
      refine le_antisymm ?_ ((Finset.le_inf'_iff hIne _).2 fun s _ => wedgeFn_nonneg _ _ _ _)
      exact (Finset.inf'_le_iff hIne).2 ⟨s, Finset.mem_univ _, ((hkL s x).2 hs).le⟩
  · set γ : (Fin d → ℝ) → ℝ := fun v => (Finset.univ : Finset I).inf' hIne
      fun s => wedgeGauge (L s) (k s) ε v
    refine ⟨γ, isPiecewiseAffineOn_inf' _ hIne _ fun s => isPiecewiseAffineOn_wedgeGauge _ _ _,
      fun t v ht => ?_, fun v hv => (Finset.lt_inf'_iff hIne).2 fun s _ =>
        wedgeGauge_pos _ _ hε hv, ?_, ?_⟩
    · simp only [γ, wedgeGauge_smul _ _ ht]
      exact ((Finset.univ : Finset I).apply_inf'_eq_inf'_comp hIne (fun y => t * y)
        fun x y => mul_min_of_nonneg x y ht).symm
    · ext x
      simp only [mem_ofPred_eq, ρ, γ, Finset.inf'_le_iff, Finset.mem_univ, true_and]
      exact exists_congr fun s => wedgeFn_le_iff _ _ _ hε x
    · ext x
      simp only [mem_ofPred_eq, ρ, γ, Finset.inf'_lt_iff, Finset.mem_univ, true_and]
      exact exists_congr fun s => wedgeFn_lt_iff _ _ _ hε x

end TopComb.MW
