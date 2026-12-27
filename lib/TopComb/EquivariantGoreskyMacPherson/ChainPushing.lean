module

public import TopComb.EquivariantGoreskyMacPherson.PairMaps

/-!
# The pieces of the cone model that do not lie above a flat

Let `W` be a system of subspaces indexed by a finite lattice `L` with `W ⊤ = V`
(`TopComb.FlatSystem`), and let `x ∈ L`. The set `belowSet x` consists of the elements that lie
below some `b` with `x ≤ b < ⊤`. The model of the system is the disjoint union of its pieces over
the elements `z ∈ L`. For `z` that does not satisfy `x ≤ z`, the cohomology of the piece over `z`
relative to the part over `belowSet x` vanishes
(`TopComb.FlatSystem.subsingleton_fibre_belowSet`). For the proof, a chain
`a₁ < … < a_k` is moved to the chain `a₁ ⊔ x ≤ … ≤ a_k ⊔ x`, beginning with the largest element
(`TopComb.FlatSystem.raise`), and then to the vertex `z ⊔ x`.
-/

@[expose] public section

noncomputable section

open Set Topology CategoryTheory
open scoped OnePoint unitInterval

namespace TopComb.FlatSystem

open Cech EquivariantGM

section Raise

variable {L : Type} [Lattice L] [Fintype L] (x : L)

/-- The sum of the values of `s` at the elements above `a`. -/
def massAbove (s : L → ℝ) (a : L) : ℝ :=
  open Classical in ∑ b ∈ Finset.univ.filter (a < ·), s b

/-- The part of the value `s a` that is moved at the time `t`. -/
def movedMass (t : ℝ) (s : L → ℝ) (a : L) : ℝ := min (s a) (max 0 (t - massAbove s a))

/-- **Moving a chain above `x`**: at the time `t`, the total mass `t` of the function `s`, counted
from the largest elements of its support, is moved from the elements `a` to the elements
`a ⊔ x`. -/
def raise (t : ℝ) (s : L → ℝ) (b : L) : ℝ :=
  open Classical in (s b - movedMass t s b) + ∑ a ∈ Finset.univ.filter (· ⊔ x = b), movedMass t s a

variable {x} {t : ℝ} {s : L → ℝ}

theorem massAbove_nonneg (hs : ∀ a, 0 ≤ s a) (a : L) : 0 ≤ massAbove s a :=
  Finset.sum_nonneg fun b _ => hs b

theorem movedMass_nonneg (hs : ∀ a, 0 ≤ s a) (a : L) : 0 ≤ movedMass t s a :=
  le_min (hs a) (le_max_left _ _)

theorem movedMass_le (a : L) : movedMass t s a ≤ s a := min_le_left _ _

theorem raise_nonneg (hs : ∀ a, 0 ≤ s a) (b : L) : 0 ≤ raise x t s b :=
  add_nonneg (sub_nonneg.2 (movedMass_le b)) (Finset.sum_nonneg fun a _ => movedMass_nonneg hs a)

/-- An element of the support of the moved function is an element whose mass is not completely
moved, or of the form `a ⊔ x` for an element `a` with moved mass. -/
theorem raise_ne_zero {b : L} (h : raise x t s b ≠ 0) :
    s b - movedMass t s b ≠ 0 ∨ ∃ a, a ⊔ x = b ∧ movedMass t s a ≠ 0 := by
  classical
  by_contra! hc
  refine h ?_
  rw [raise, hc.1, zero_add]
  refine Finset.sum_eq_zero fun a ha => hc.2 a ?_
  simpa using ha

/-- If the mass of `a` is moved partially and the mass of `b` not completely, then `b ≤ a` or the
two elements are not comparable. -/
theorem not_lt_of_moved (hs : ∀ a, 0 ≤ s a) {a b : L} (ha : movedMass t s a ≠ 0)
    (hb : s b - movedMass t s b ≠ 0) : ¬ a < b := by
  classical
  intro hab
  have h₁ : massAbove s a < t := by
    by_contra! h
    refine ha ?_
    rw [movedMass, max_eq_left (by linarith), min_eq_right (hs a)]
  have h₂ : t - massAbove s b < s b := by
    by_contra! h
    refine hb ?_
    rw [movedMass, min_eq_left (h.trans (le_max_right _ _)), sub_self]
  have h₃ : massAbove s b + s b ≤ massAbove s a := by
    rw [massAbove, massAbove, add_comm, ← Finset.sum_insert (by simp)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun c _ _ => hs c
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc.elim (fun h => h ▸ hab) fun h => hab.trans h
  linarith

/-- The support of the moved function is a chain. -/
theorem raise_chain (hs : ∀ a, 0 ≤ s a) (hc : ∀ a b, s a ≠ 0 → s b ≠ 0 → a ≤ b ∨ b ≤ a) (a b : L)
    (ha : raise x t s a ≠ 0) (hb : raise x t s b ≠ 0) : a ≤ b ∨ b ≤ a := by
  have h₁ : ∀ {c}, s c - movedMass t s c ≠ 0 → s c ≠ 0 := fun {c} h h' => h (by
    rw [h', zero_sub, neg_eq_zero]
    exact le_antisymm (h' ▸ movedMass_le c) (movedMass_nonneg hs c))
  have h₂ : ∀ {c}, movedMass t s c ≠ 0 → s c ≠ 0 := fun {c} h h' => h
    (le_antisymm (h' ▸ movedMass_le c) (movedMass_nonneg hs c))
  have key : ∀ {c d}, s c - movedMass t s c ≠ 0 → movedMass t s d ≠ 0 → c ≤ d ⊔ x := by
    intro c d hc' hd
    rcases hc c d (h₁ hc') (h₂ hd) with h | h
    · exact h.trans le_sup_left
    · rcases h.lt_or_eq with h | rfl
      · exact absurd h (not_lt_of_moved hs hd hc')
      · exact le_sup_left
  rcases raise_ne_zero ha with ha' | ⟨a, rfl, ha'⟩ <;>
    rcases raise_ne_zero hb with hb' | ⟨b, rfl, hb'⟩
  · exact hc a b (h₁ ha') (h₁ hb')
  · exact Or.inl (key ha' hb')
  · exact Or.inr (key hb' ha')
  · exact (hc a b (h₂ ha') (h₂ hb')).imp (sup_le_sup_right · x) (sup_le_sup_right · x)

/-- The elements of the support of the moved function are elements of the support, or of the form
`a ⊔ x` for an element of the support. -/
theorem exists_of_raise_ne_zero (hs : ∀ a, 0 ≤ s a) {b : L} (h : raise x t s b ≠ 0) :
    ∃ a, s a ≠ 0 ∧ (b = a ∨ b = a ⊔ x) := by
  rcases raise_ne_zero h with hm | ⟨a, rfl, hm⟩
  · refine ⟨b, fun h' => hm ?_, Or.inl rfl⟩
    rw [h', zero_sub, neg_eq_zero]
    exact le_antisymm (h' ▸ movedMass_le b) (movedMass_nonneg hs b)
  · exact ⟨a, fun h' => hm (le_antisymm (h' ▸ movedMass_le a) (movedMass_nonneg hs a)), Or.inr rfl⟩

/-- The sum of the values does not change. -/
theorem sum_raise : ∑ b, raise x t s b = ∑ b, s b := by
  classical
  simp only [raise]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_fiberwise (s := Finset.univ) (g := fun a => a ⊔ x) (f := movedMass t s)]
  ring

theorem raise_zero (hs : ∀ a, 0 ≤ s a) : raise x 0 s = s := by
  have h : ∀ a, movedMass 0 s a = 0 := fun a => by
    rw [movedMass, max_eq_left (by linarith [massAbove_nonneg hs a]), min_eq_right (hs a)]
  funext b
  simp [raise, h]

/-- At the time `1` the support of the moved function consists of elements above `x`. -/
theorem le_of_raise_one_ne_zero (hs : ∀ a, 0 ≤ s a) (h₁ : ∑ a, s a ≤ 1) {b : L}
    (h : raise x 1 s b ≠ 0) : x ≤ b := by
  classical
  have hm : ∀ a, movedMass 1 s a = s a := fun a => by
    have : s a + massAbove s a ≤ 1 := by
      refine le_trans ?_ h₁
      rw [massAbove, ← Finset.sum_insert (by simp)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hs c
    exact min_eq_left (le_trans (by linarith) (le_max_right _ _))
  rcases raise_ne_zero h with h | ⟨a, rfl, -⟩
  · rw [hm, sub_self] at h
    exact absurd rfl h
  · exact le_sup_right

variable (x) in
theorem continuous_raise : Continuous fun q : ℝ × (L → ℝ) => raise x q.1 q.2 := by
  unfold raise movedMass massAbove
  fun_prop

end Raise

variable {L V : Type} [Lattice L] [Fintype L] [OrderTop L] [NormedAddCommGroup V]
  [NormedSpace ℝ V] (A : FlatSystem L V)

/-- The elements that lie below an element `b` with `x ≤ b < ⊤`. -/
def belowSet (x : L) : Set L := {a | ∃ b, x ≤ b ∧ b < ⊤ ∧ a ≤ b}

omit [Fintype L] in
theorem isLowerSet_belowSet (x : L) : IsLowerSet (belowSet x) :=
  fun _ _ h ⟨b, h₁, h₂, h₃⟩ => ⟨b, h₁, h₂, h.trans h₃⟩

omit [Fintype L] in
theorem belowSet_subset_Iio (x : L) : belowSet x ⊆ Iio ⊤ := fun _ ⟨_, _, h₂, h₃⟩ => h₃.trans_lt h₂

omit [Fintype L] in
theorem belowSet_anti {x y : L} (h : x ≤ y) : belowSet y ⊆ belowSet x :=
  fun _ ⟨b, h₁, h₂, h₃⟩ => ⟨b, h.trans h₁, h₂, h₃⟩

omit [Fintype L] in
theorem mem_belowSet_of_le {x a : L} (h : x ≤ a) (ha : a < ⊤) : a ∈ belowSet x :=
  ⟨a, h, ha, le_rfl⟩

omit [Fintype L] in
theorem sup_mem_belowSet {x a : L} (h : a ∈ belowSet x) : a ⊔ x ∈ belowSet x :=
  let ⟨b, h₁, h₂, h₃⟩ := h
  ⟨b, h₁, h₂, sup_le h₃ h₁⟩

/-- The piece of the model over the element `z`. -/
def fibre (z : L) : Set A.model := {p | p.1.1 = z}

omit [OrderTop L] in
/-- The moved points belong to the model. -/
theorem raise_mem_model (x : L) (t : ℝ) (p : A.model) :
    (p.1.1, p.1.2.1, raise x t p.1.2.2) ∈ A.model := by
  obtain ⟨⟨z, v, s⟩, h, hs⟩ := p
  refine ⟨⟨h.mem, raise_nonneg h.nonneg, fun a ha => ?_, raise_chain h.nonneg h.chain⟩, ?_⟩
  · obtain ⟨b, hb, rfl | rfl⟩ := exists_of_raise_ne_zero h.nonneg ha
    · exact h.lt a hb
    · exact (h.lt b hb).trans_le le_sup_left
  · rw [size]
    dsimp only
    rw [sum_raise]
    exact hs

omit [OrderTop L] in
/-- The deformation to a vertex above the element of the point and comparable to the elements of the
support stays in the model. -/
theorem push_mem_model_of_le {K : L} {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) {p : L × V × (L → ℝ)}
    (hp : p ∈ A.model) (hK : p.1 < K) (hs : ∀ a, p.2.2 a ≠ 0 → K ≤ a) : push K t p ∈ A.model := by
  classical
  have ht : 0 ≤ 1 - t := sub_nonneg.2 h₁
  refine ⟨⟨Submodule.smul_mem _ _ hp.1.mem, fun a => ?_, fun a ha => ?_, fun a b ha hb => ?_⟩, ?_⟩
  · refine add_nonneg (mul_nonneg ht (hp.1.nonneg a)) (mul_nonneg h₀ ?_)
    rw [Pi.single_apply]
    split_ifs <;> norm_num
  · rcases push_ne_zero ha with ha | rfl
    · exact hp.1.lt a ha
    · exact hK
  · rcases push_ne_zero ha with ha' | rfl <;> rcases push_ne_zero hb with hb' | rfl
    · exact hp.1.chain a b ha' hb'
    · exact Or.inr (hs a ha')
    · exact Or.inl (hs b hb')
    · exact Or.inl le_rfl
  · rw [size_push _ _ h₁]
    have : size p ≤ 1 := hp.2
    nlinarith

variable [FiniteDimensional ℝ V] [TopologicalSpace L] [DiscreteTopology L]

omit [OrderTop L] [FiniteDimensional ℝ V] in
theorem isClosed_fibre (z : L) : IsClosed (A.fibre z) :=
  (isClosed_discrete {z}).preimage (continuous_fst.comp continuous_subtype_val)

/-- **The pieces that do not lie above `x`**: for `z` with `¬ x ≤ z`, the cohomology of the piece of
the model over `z` relative to the part over `belowSet x` vanishes. -/
theorem subsingleton_fibre_belowSet {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ)
    {x z : L} (h : ¬ x ≤ z) :
    Subsingleton (cohomology PUnit.{1} (A.fibre z) (Subtype.val ⁻¹' A.part (belowSet x)) M n) := by
  have hcl := A.isClosed_fibre z
  have : CompactSpace (A.fibre z) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hz : z < z ⊔ x := lt_of_le_of_ne le_sup_left fun h' => h (h' ▸ le_sup_right)
  set B : Set (A.fibre z) := Subtype.val ⁻¹' A.part (belowSet x) with hB
  -- the first homotopy
  let H₁ : C(I × A.fibre z, A.fibre z) :=
    ⟨fun q => ⟨⟨_, A.raise_mem_model x q.1 q.2.1⟩, q.2.2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h₁ := (continuous_raise x).comp (f := fun q : I × A.fibre z =>
        ((q.1 : ℝ), q.2.1.1.2.2)) (by fun_prop)
      exact Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) h₁)⟩
  have hB₁ : ∀ (t : I) (p : A.fibre z), p ∈ B → H₁ (t, p) ∈ B := by
    rintro t ⟨p, hp⟩ (h' | ⟨h₁, h₂⟩)
    · refine Or.inl ?_
      change ‖p.1.2.1‖ + ∑ a, raise x t p.1.2.2 a = 1
      rw [sum_raise]
      exact h'
    · refine Or.inr ⟨h₁, fun a ha => ?_⟩
      obtain ⟨b, hb, rfl | rfl⟩ := exists_of_raise_ne_zero p.2.1.nonneg ha
      · exact h₂ a hb
      · exact sup_mem_belowSet (h₂ b hb)
  let f : C(A.fibre z, A.fibre z) := ⟨fun p => H₁ (1, p), by fun_prop⟩
  have hf : ∀ (p : A.fibre z) (a : L), (f p).1.1.2.2 a ≠ 0 → z ⊔ x ≤ a := fun p a ha => by
    have hsum : ∑ a, p.1.1.2.2 a ≤ 1 := by
      have h₁ : size p.1.1 ≤ 1 := p.1.2.2
      have h₂ := norm_nonneg p.1.1.2.1
      rw [size] at h₁
      linarith
    refine sup_le ?_ (le_of_raise_one_ne_zero p.1.2.1.nonneg hsum ha)
    exact p.2 ▸ ((f p).1.2.1.lt a ha).le
  -- the second homotopy
  have hz' : ∀ p : A.fibre z, (f p).1.1.1 < z ⊔ x := fun p => by
    have : (f p).1.1.1 = z := (f p).2
    rwa [this]
  let H₂ : C(I × A.fibre z, A.fibre z) :=
    ⟨fun q => ⟨⟨push (z ⊔ x) q.1 (f q.2).1.1, A.push_mem_model_of_le q.1.2.1 q.1.2.2 (f q.2).1.2
        (hz' q.2) (hf q.2)⟩, (f q.2).2⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      unfold push
      fun_prop⟩
  have hB₂ : ∀ (t : I) (p : A.fibre z), p ∈ B → H₂ (t, p) ∈ B := by
    intro t p hp
    rcases hB₁ 1 p hp with h' | ⟨h₁, h₂⟩
    · refine Or.inl ?_
      change size (push (z ⊔ x) (t : ℝ) (f p).1.1) = 1
      rw [size_push _ _ t.2.2, show size (f p).1.1 = 1 from h']
      ring
    · refine Or.inr ⟨h₁, fun a ha => ?_⟩
      rcases push_ne_zero ha with ha | rfl
      · exact h₂ a ha
      · have : z ∈ belowSet x := by
          have h₃ : (f p).1.1.1 = z := (f p).2
          exact h₃ ▸ h₁
        exact sup_mem_belowSet this
  let g : C(A.fibre z, A.fibre z) := ⟨fun p => H₂ (1, p), by fun_prop⟩
  have hg : ∀ p, g p ∈ B := fun p => Or.inl (by
    change size (push (z ⊔ x) ((1 : I) : ℝ) (f p).1.1) = 1
    rw [size_push _ _ (1 : I).2.2]
    simp)
  have e₁ := cohomologyMap_eq_of_homotopy (f₀ := ContinuousMap.id _) (f₁ := f) .rel M n
    { toContinuousMap := H₁
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by
        change (p.1.1.1, p.1.1.2.1, raise x ((0 : I) : ℝ) p.1.1.2.2) = p.1.1
        rw [Icc.coe_zero, raise_zero p.1.2.1.nonneg]))
      map_one_left := fun p => rfl } (A := B) (B := B) hB₁ (fun _ h => h) (hB₁ 1)
  have e₂ := cohomologyMap_eq_of_homotopy (f₀ := f) (f₁ := g) .rel M n
    { toContinuousMap := H₂
      map_zero_left := fun p => Subtype.ext (Subtype.ext (by
        change push (z ⊔ x) ((0 : I) : ℝ) (f p).1.1 = (f p).1.1
        simp [push]))
      map_one_left := fun p => rfl } (A := B) (B := B) hB₂ (hB₁ 1) (hB₂ 1)
  have hu := subsingleton_cohomology_of_eq_univ (G := PUnit.{1})
    (rfl : (univ : Set (A.fibre z)) = univ) .rel M n
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have h₁ : w = pairPull M n (ContinuousMap.id _) (mapsTo_id B) w :=
    (pairPull_id (fun _ => rfl) _ w).symm
  have h₂ : pairPull M n (ContinuousMap.id _) (mapsTo_id B) w = pairPull M n g (hB₂ 1) w :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e₁.trans e₂)) w
  have h₃ : pairPull M n (ContinuousMap.id _) (subset_univ B) (pairPull M n g (A := univ)
      (fun p _ => hg p) w) = pairPull M n g (hB₂ 1) w :=
    pairPull_pairPull (fun _ => rfl) _ _ _ w
  rw [h₁, h₂, ← h₃, Subsingleton.elim (pairPull M n g (A := univ) (fun p _ => hg p) w) 0, map_zero]

end TopComb.FlatSystem
