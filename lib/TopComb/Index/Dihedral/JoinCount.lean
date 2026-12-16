module

public import TopComb.Index.Dihedral.Theta0

@[expose] public section

/-!
# Counting the zeros of the joined map over the eight top cells

The `D₄`-CW structure on the join `(S^n)^{*2}` of arXiv:1509.02959 (Theorem 3.11 there) has one
free orbit of top cells, the eight open sectors `{0 < ±x₀ < ±y₀}` and `{0 < ±y₀ < ±x₀}`, the
images of `θ₀ = {0 < x₀ < y₀}` (`cell₀`). Their complement in the join, the union of the cells of
dimension at most `2n`, is `joinSkeleton n = {x₀ y₀ (x₀² − y₀²) = 0}`.

* `ncard_joinZeros_eq`: if the joined map of a `D₄`-map has no zeros on `joinSkeleton n` and
  finitely many zeros on the join (`joinZeros`), their number is eight times the number of zeros
  in `θ₀`. The antipodal maps of the two factors and the swap halve the zero set three times
  (`ncard_eq_two_mul_ncard_inter`): to `x₀ > 0`, then `y₀ > 0`, then `x₀ < y₀`.
* `odd_ncard_cell₀`: if, moreover, the joined map is a local homeomorphism on the join at each
  of its zeros and has odd degree on `θ₀` in the angle chart, the number of its zeros in `θ₀` is
  odd. The chart maps the cell domain onto `θ₀` (`exists_chart₀_eq`) injectively, so the joined
  map in the chart is a local homeomorphism at its zeros, and `TopComb.odd_brouwerDegree_iff`
  applies.
-/

noncomputable section

open Set Real Topology TauCeti

namespace TopComb.Dihedral

variable {n m e : ℕ}

/-- The union of the cells of dimension at most `2n` of the `D₄`-CW structure on the join of
arXiv:1509.02959 (Theorem 3.11 there): the complement of the eight open top cells
`{0 < ±x₀ < ±y₀}`, `{0 < ±y₀ < ±x₀}`, that is, the points `z = (x, y)` of the join with
`x₀ y₀ (x₀² − y₀²) = 0`. -/
def joinSkeleton (n : ℕ) : Set (Amb n) :=
  {z | jn z = 1 ∧ z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) = 0}

/-- The zeros of the joined map on the join. -/
def joinZeros (F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ) (G : Pt n → Fin 2 → Fin e → ℝ) :
    Set (Amb n) := {z | jn z = 1 ∧ joinMap F G z = 0}

/-- The top cell `θ₀ = {0 < x₀ < y₀}` of the join. -/
def cell₀ (n : ℕ) : Set (Amb n) := {z | jn z = 1 ∧ 0 < z 0 0 ∧ z 0 0 < z 1 0}

/-- **Halving a finite set** by an involution `σ` that preserves it and exchanges a part `P` with
its complement: `|Z| = 2 |Z ∩ P|`. -/
theorem ncard_eq_two_mul_ncard_inter {α : Type*} {Z P : Set α} {σ : α → α}
    (hσ : Function.Involutive σ) (hZ : Z.Finite) (hσZ : ∀ z ∈ Z, σ z ∈ Z)
    (hcov : ∀ z ∈ Z, z ∉ P → σ z ∈ P) (hdisj : ∀ z ∈ Z, z ∈ P → σ z ∉ P) :
    Z.ncard = 2 * (Z ∩ P).ncard := by
  have hU : Z = (Z ∩ P) ∪ σ '' (Z ∩ P) := by
    ext z
    constructor
    · intro hz
      by_cases hp : z ∈ P
      · exact Or.inl ⟨hz, hp⟩
      · exact Or.inr ⟨σ z, ⟨hσZ z hz, hcov z hz hp⟩, hσ z⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact h.1
      · exact hσZ y hy.1
  have hD : Disjoint (Z ∩ P) (σ '' (Z ∩ P)) := by
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨y, hy, rfl⟩ := hz'
    exact hdisj y hy.1 hy.2 hz.2
  have hf : (Z ∩ P).Finite := hZ.subset inter_subset_left
  calc Z.ncard = ((Z ∩ P) ∪ σ '' (Z ∩ P)).ncard := by rw [← hU]
    _ = 2 * (Z ∩ P).ncard := by
      rw [ncard_union_eq hD hf (hf.image σ), ncard_image_of_injective _ hσ.injective, two_mul]

/-- The zeros of the joined map of a `D₄`-map are invariant under the antipodal maps. -/
theorem update_neg_mem_joinZeros {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) {z : Amb n} (hz : z ∈ joinZeros F G)
    (i : Fin 2) : Function.update z i (-z i) ∈ joinZeros F G := by
  refine ⟨?_, ?_⟩
  · have h := hz.1
    simp only [jn, norm_update_neg] at h ⊢
    exact h
  · rw [joinMap_update_neg hFG, hz.2, map_zero]

/-- The zeros of the joined map of a `D₄`-map are invariant under the swap. -/
theorem comp_swap_mem_joinZeros {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) {z : Amb n} (hz : z ∈ joinZeros F G) :
    z ∘ Equiv.swap 0 1 ∈ joinZeros F G := by
  refine ⟨?_, ?_⟩
  · have h := hz.1
    simp only [jn, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h ⊢
    linarith
  · rw [joinMap_comp_swap hFG, hz.2, map_zero]

/-- **The count over the eight top cells.** If the joined map of a `D₄`-map has finitely many
zeros on the join and none on `joinSkeleton n`, their number is eight times the number of zeros
in the top cell `θ₀`. -/
theorem ncard_joinZeros_eq {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) (hfin : (joinZeros F G).Finite)
    (hskel : ∀ z ∈ joinSkeleton n, joinMap F G z ≠ 0) :
    (joinZeros F G).ncard = 8 * (joinZeros F G ∩ cell₀ n).ncard := by
  set Z := joinZeros F G
  have hne : ∀ z ∈ Z, z 0 0 ≠ 0 ∧ z 1 0 ≠ 0 ∧ z 0 0 ≠ z 1 0 := by
    intro z hz
    have h : z 0 0 * z 1 0 * (z 0 0 ^ 2 - z 1 0 ^ 2) ≠ 0 := fun h => hskel z ⟨hz.1, h⟩ hz.2
    refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> rw [h0] <;> ring
  -- the antipodal map of the first factor: `x₀ > 0`
  set P₁ : Set (Amb n) := {z | 0 < z 0 0}
  have h₁ : Z.ncard = 2 * (Z ∩ P₁).ncard := by
    refine ncard_eq_two_mul_ncard_inter (σ := fun z => Function.update z 0 (-z 0))
      (fun z => by ext1 i; fin_cases i <;> simp) hfin
      (fun z hz => update_neg_mem_joinZeros hFG hz 0) (fun z hz hz' => ?_) (fun z _ hz' => ?_)
    · have := (hne z hz).1
      simp only [P₁, mem_ofPred_eq, not_lt] at hz' ⊢
      simp only [Function.update_self, PiLp.neg_apply]
      exact neg_pos.2 (lt_of_le_of_ne hz' this)
    · simp only [P₁, mem_ofPred_eq, not_lt] at hz' ⊢
      simp only [Function.update_self, PiLp.neg_apply]
      linarith
  -- the antipodal map of the second factor: `y₀ > 0`
  set P₂ : Set (Amb n) := {z | 0 < z 1 0}
  have h₂ : (Z ∩ P₁).ncard = 2 * (Z ∩ P₁ ∩ P₂).ncard := by
    refine ncard_eq_two_mul_ncard_inter (σ := fun z => Function.update z 1 (-z 1))
      (fun z => by ext1 i; fin_cases i <;> simp) (hfin.subset inter_subset_left)
      (fun z hz => ⟨update_neg_mem_joinZeros hFG hz.1 1, ?_⟩) (fun z hz hz' => ?_)
      (fun z _ hz' => ?_)
    · have := hz.2
      simp only [P₁, mem_ofPred_eq] at this ⊢
      simpa using this
    · have := (hne z hz.1).2.1
      simp only [P₂, mem_ofPred_eq, not_lt] at hz' ⊢
      simp only [Function.update_self, PiLp.neg_apply]
      exact neg_pos.2 (lt_of_le_of_ne hz' this)
    · simp only [P₂, mem_ofPred_eq] at hz' ⊢
      simp only [Function.update_self, PiLp.neg_apply]
      linarith
  -- the swap: `x₀ < y₀`
  set P₃ : Set (Amb n) := {z | z 0 0 < z 1 0}
  have h₃ : (Z ∩ P₁ ∩ P₂).ncard = 2 * (Z ∩ P₁ ∩ P₂ ∩ P₃).ncard := by
    refine ncard_eq_two_mul_ncard_inter (σ := fun z => z ∘ Equiv.swap 0 1)
      (fun z => by ext1 i; fin_cases i <;> simp) (hfin.subset fun z hz => hz.1.1)
      (fun z hz => ⟨⟨comp_swap_mem_joinZeros hFG hz.1.1, ?_⟩, ?_⟩) (fun z hz hz' => ?_)
      (fun z _ hz' => ?_)
    · simpa [P₁, P₂] using hz.2
    · simpa [P₁, P₂] using hz.1.2
    · have := (hne z hz.1.1).2.2
      simp only [P₃, mem_ofPred_eq, not_lt] at hz' ⊢
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact lt_of_le_of_ne hz' (Ne.symm this)
    · simp only [P₃, mem_ofPred_eq] at hz' ⊢
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith
  have hcell : Z ∩ P₁ ∩ P₂ ∩ P₃ = Z ∩ cell₀ n := by
    ext z
    simp only [mem_inter_iff, P₁, P₂, P₃, mem_ofPred_eq, cell₀]
    constructor
    · rintro ⟨⟨⟨hz, h1⟩, _⟩, h3⟩
      exact ⟨hz, hz.1, h1, h3⟩
    · rintro ⟨hz, _, h1, h3⟩
      exact ⟨⟨⟨hz, h1⟩, h1.trans h3⟩, h3⟩
  rw [h₁, h₂, h₃, hcell]
  ring

/-- **An odd count on `θ₀` from an odd degree.** If the joined map of a `D₄`-map has finitely many
zeros on the join, is a local homeomorphism on the join at each of them, and has odd degree on
`θ₀` in the angle chart (read through a linear identification `ι` of the target), then it has an
odd number of zeros in `θ₀`. -/
theorem odd_ncard_cell₀ {F : Pt n → Fin m → (Fin 2 → ZMod 2) → ℝ}
    {G : Pt n → Fin 2 → Fin e → ℝ} (hFG : IsD4Map F G) (ι : Tgt m e ≃L[ℝ] Dom n)
    (hfin : (joinZeros F G).Finite)
    (hloc : IsLocalHomeomorphOn (fun z : {z : Amb n // jn z = 1} => joinMap F G z)
      {z | joinMap F G z = 0})
    (hodd : Odd (brouwerDegree (fun u => ι (joinMap F G (chart₀ u))) (cellDom₀ n) 0)) :
    Odd (joinZeros F G ∩ cell₀ n).ncard := by
  set f : Dom n → Dom n := fun u => ι (joinMap F G (chart₀ u))
  have hfc : Continuous f :=
    ι.continuous.comp ((continuous_joinMap hFG.continuous_F hFG.continuous_G).comp
      continuous_chart₀)
  set Zu := {u ∈ cellDom₀ n | f u = 0}
  have hf0 : ∀ u, f u = 0 ↔ joinMap F G (chart₀ u) = 0 := fun u => ι.map_eq_zero_iff
  have himg : chart₀ '' Zu = joinZeros F G ∩ cell₀ n := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu, hfu⟩, rfl⟩
      have hJ : jn (chart₀ u) = 1 := jn_chart₀ hu.2.2.le
      obtain ⟨c1, c2⟩ := chart₀_mem_cell hu
      exact ⟨⟨hJ, (hf0 u).1 hfu⟩, hJ, c1, c2⟩
    · rintro ⟨hz, hzc⟩
      obtain ⟨hzJ, ha, hab⟩ := hzc
      obtain ⟨u, hu, rfl⟩ := exists_chart₀_eq hzJ ha hab
      exact ⟨u, ⟨hu, (hf0 u).2 hz.2⟩, rfl⟩
  have hinjZ : InjOn chart₀ Zu := chart₀_injOn.mono fun u hu => hu.1
  have hfinZ : Zu.Finite := by
    refine Set.Finite.of_finite_image ?_ hinjZ
    rw [himg]
    exact hfin.subset inter_subset_left
  have hcard : Zu.ncard = (joinZeros F G ∩ cell₀ n).ncard := by
    rw [← himg, hinjZ.ncard_image]
  have hlocZ : IsLocalHomeomorphOn f Zu := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    intro u hu
    have hJ : jn (chart₀ u) = 1 := jn_chart₀ hu.1.2.2.le
    obtain ⟨E, hE, hEf⟩ := hloc ⟨chart₀ u, hJ⟩ ((hf0 u).1 hu.2)
    obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.1 E.open_source
    set V := cellDom₀ n ∩ chart₀ ⁻¹' O
    have hV : IsOpen V := isOpen_cellDom₀.inter (hO.preimage continuous_chart₀)
    have hinjV : InjOn f V := by
      intro v hv v' hv' h
      have hJv : jn (chart₀ v) = 1 := jn_chart₀ hv.1.2.2.le
      have hJv' : jn (chart₀ v') = 1 := jn_chart₀ hv'.1.2.2.le
      have hs : (⟨chart₀ v, hJv⟩ : {z : Amb n // jn z = 1}) ∈ E.source := by
        rw [← hOE]; exact hv.2
      have hs' : (⟨chart₀ v', hJv'⟩ : {z : Amb n // jn z = 1}) ∈ E.source := by
        rw [← hOE]; exact hv'.2
      have h1 := congrFun hEf ⟨chart₀ v, hJv⟩
      have h2 := congrFun hEf ⟨chart₀ v', hJv'⟩
      have hEq : E ⟨chart₀ v, hJv⟩ = E ⟨chart₀ v', hJv'⟩ := by
        rw [← h1, ← h2]; exact ι.injective h
      exact chart₀_injOn hv.1 hv'.1 (congrArg Subtype.val (E.injOn hs hs' hEq))
    have hE' := hE
    rw [← hOE] at hE'
    refine ⟨V, hV.mem_nhds ⟨hu.1, hE'⟩, ?_⟩
    exact hV.isOpenEmbedding_domRestrict_of_continuousOn_of_injOn (E := Dom n) (F := Dom n)
      hfc.continuousOn hinjV rfl
  rw [← hcard]
  exact (odd_brouwerDegree_iff isOpen_cellDom₀ hfc.continuousOn hfinZ hlocZ).1 hodd

end TopComb.Dihedral
