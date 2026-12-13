module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
public import TopComb.Index.JoinMaps

@[expose] public section

/-!
# Coordinates and quotient maps for finite simplicial joins

The interpolation `SimplicialJoin.point` puts weights `1 - t` and `t` on the two
factors of a simplicial join. For nonempty finite complexes it is a quotient map;
its fibers identify the unused factor at each endpoint.

The coordinates realize the join construction of J. Matoušek,
*Using the Borsuk–Ulam Theorem*, Section 4.2.
-/

noncomputable section

open Set Topology AbstractSimplicialComplex

namespace TopComb.SimplicialJoin

open SphereJoin (Interval)

variable {α β : Type*} [Fintype α] [Fintype β]
variable (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)

/-- The interpolation parameters for the realization of a simplicial join. -/
abbrev Parameters := K.Realization × L.Realization × Interval

/-- The barycentric coordinates sum to one, as a sum over the finite vertex type. -/
theorem sum_coords {ι : Type*} [Fintype ι]
    (M : AbstractSimplicialComplex ι) (x : M.Realization) : ∑ i, x.1 i = 1 := by
  have h := Realization.sum_eq_one M x
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h

/-- The point of the join with barycentric weights `1 - t` and `t`. -/
def point (p : Parameters K L) : (K.join L).Realization := by
  classical
  let f := Finsupp.sumElim ((1 - p.2.2.val) • p.1.val) (p.2.2.val • p.2.1.val)
  have hsum : f.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
    simp only [f, Finsupp.sumElim_inl, Finsupp.sumElim_inr, Finsupp.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, sum_coords, mul_one, sub_add_cancel]
  refine ⟨f, TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, hsum, ?_⟩⟩
  · rintro (i | j)
    · exact mul_nonneg (sub_nonneg.mpr p.2.2.property.2) (Realization.nonneg K p.1 i)
    · exact mul_nonneg p.2.2.property.1 (Realization.nonneg L p.2.1 j)
  · have hface := AbstractSimplicialComplex.disjSum_mem_join
      (support_mem K p.1) (support_mem L p.2.1)
    apply (K.join L).isRelLowerSet_faces.mem_of_le hface
    · exact Finset.disjSum_mono Finsupp.support_smul Finsupp.support_smul
    · apply Finsupp.support_nonempty_iff.mpr
      intro h
      simp [h] at hsum

@[simp] theorem point_inl (p : Parameters K L) (i : α) :
    (point K L p).val (Sum.inl i) = (1 - p.2.2.val) * p.1.val i := rfl

@[simp] theorem point_inr (p : Parameters K L) (j : β) :
    (point K L p).val (Sum.inr j) = p.2.2.val * p.2.1.val j := rfl

/-- Interpolation is continuous in the weak realizations of finite complexes. -/
theorem continuous_point : Continuous (point K L) := by
  have he := ((K.join L).isClosedEmbedding_realization_coe (Set.toFinite _)).isEmbedding
  apply he.continuous_iff.mpr
  apply continuous_pi
  rintro (i | j)
  · change Continuous fun p : Parameters K L => (1 - p.2.2.val) * p.1.val i
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd.snd)).mul
      (((continuous_apply i).comp (continuous_realization_coe K)).comp continuous_fst)
  · change Continuous fun p : Parameters K L => p.2.2.val * p.2.1.val j
    exact (continuous_subtype_val.comp continuous_snd.snd).mul
      (((continuous_apply j).comp (continuous_realization_coe L)).comp continuous_snd.fst)

/-- At the left endpoint the right coordinate is forgotten. -/
theorem point_zero (x : K.Realization) (y y' : L.Realization) (t : Interval)
    (ht : t.val = 0) : point K L (x, y, t) = point K L (x, y', t) := by
  apply Subtype.ext
  ext (i | j) <;> simp [ht]

/-- At the right endpoint the left coordinate is forgotten. -/
theorem point_one (x x' : K.Realization) (y : L.Realization) (t : Interval)
    (ht : t.val = 1) : point K L (x, y, t) = point K L (x', y, t) := by
  apply Subtype.ext
  ext (i | j) <;> simp [ht]

/-- Total barycentric mass on the left vertex set. -/
def leftMass (z : (K.join L).Realization) : ℝ := ∑ i, z.val (Sum.inl i)

/-- Total barycentric mass on the right vertex set. -/
def rightMass (z : (K.join L).Realization) : ℝ := ∑ j, z.val (Sum.inr j)

omit [Fintype β] in
theorem leftMass_nonneg (z : (K.join L).Realization) : 0 ≤ leftMass K L z :=
  Finset.sum_nonneg fun i _ => Realization.nonneg (K.join L) z (Sum.inl i)

omit [Fintype α] in
theorem rightMass_nonneg (z : (K.join L).Realization) : 0 ≤ rightMass K L z :=
  Finset.sum_nonneg fun j _ => Realization.nonneg (K.join L) z (Sum.inr j)

theorem mass_add (z : (K.join L).Realization) : leftMass K L z + rightMass K L z = 1 := by
  rw [leftMass, rightMass, ← Fintype.sum_sum_type]
  exact sum_coords (K.join L) z

@[simp] theorem leftMass_point (p : Parameters K L) :
    leftMass K L (point K L p) = 1 - p.2.2.val := by
  simp only [leftMass, point_inl, ← Finset.mul_sum, sum_coords, mul_one]

@[simp] theorem rightMass_point (p : Parameters K L) :
    rightMass K L (point K L p) = p.2.2.val := by
  simp only [rightMass, point_inr, ← Finset.mul_sum, sum_coords, mul_one]

/-- Equality of interpolation points determines the parameter and each uncollapsed factor. -/
theorem parameters_of_eq {p q : Parameters K L} (h : point K L p = point K L q) :
    p.2.2.val = q.2.2.val ∧ (p.2.2.val < 1 → p.1 = q.1) ∧
      (0 < p.2.2.val → p.2.1 = q.2.1) := by
  have ht : p.2.2.val = q.2.2.val := by
    simpa using congrArg (rightMass K L) h
  refine ⟨ht, ?_, ?_⟩
  · intro hp
    apply Subtype.ext
    ext i
    have hi := congrArg (fun z : (K.join L).Realization => z.val (Sum.inl i)) h
    simp only [point_inl, ← ht] at hi
    exact mul_left_cancel₀ (sub_pos.mpr hp).ne' hi
  · intro hp
    apply Subtype.ext
    ext j
    have hj := congrArg (fun z : (K.join L).Realization => z.val (Sum.inr j)) h
    simp only [point_inr, ← ht] at hj
    exact mul_left_cancel₀ hp.ne' hj

/-- Normalize nonnegative face coordinates of positive total mass. -/
def normalize {ι : Type*} [Fintype ι] (M : AbstractSimplicialComplex ι)
    (f : ι →₀ ℝ) (hn : ∀ i, 0 ≤ f i) (hs : 0 < ∑ i, f i) (hf : f.support ∈ M) :
    M.Realization := by
  classical
  refine ⟨(∑ i, f i)⁻¹ • f,
    TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact fun i => mul_nonneg (inv_nonneg.mpr hs.le) (hn i)
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  · rwa [Finsupp.support_smul_eq (inv_ne_zero hs.ne')]

@[simp] theorem normalize_apply {ι : Type*} [Fintype ι] (M : AbstractSimplicialComplex ι)
    (f : ι →₀ ℝ) (hn : ∀ i, 0 ≤ f i) (hs : 0 < ∑ i, f i) (hf : f.support ∈ M)
    (i : ι) : (normalize M f hn hs hf).val i = (∑ j, f j)⁻¹ * f i := rfl

/-- Restriction of join coordinates to the left vertex set. -/
def leftPart (z : (K.join L).Realization) : α →₀ ℝ :=
  z.val.comapDomain Sum.inl Sum.inl_injective.injOn

/-- Restriction of join coordinates to the right vertex set. -/
def rightPart (z : (K.join L).Realization) : β →₀ ℝ :=
  z.val.comapDomain Sum.inr Sum.inr_injective.injOn

omit [Fintype α] [Fintype β] in
@[simp] theorem leftPart_apply (z : (K.join L).Realization) (i : α) :
    leftPart K L z i = z.val (Sum.inl i) := rfl

omit [Fintype α] [Fintype β] in
@[simp] theorem rightPart_apply (z : (K.join L).Realization) (j : β) :
    rightPart K L z j = z.val (Sum.inr j) := rfl

omit [Fintype β] in
theorem leftPart_face (z : (K.join L).Realization) (h : 0 < leftMass K L z) :
    (leftPart K L z).support ∈ K := by
  classical
  have he : (leftPart K L z).support = z.val.support.toLeft := by
    ext i
    simp
  rw [he]
  have hface := (AbstractSimplicialComplex.mem_join_iff.mp (support_mem (K.join L) z)).2.1
  apply hface.resolve_left
  intro hz
  have hf : leftPart K L z = 0 := Finsupp.support_eq_empty.mp (he.trans hz)
  have hs : leftMass K L z = 0 := by
    change ∑ i, leftPart K L z i = 0
    simp [hf]
  linarith

omit [Fintype α] in
theorem rightPart_face (z : (K.join L).Realization) (h : 0 < rightMass K L z) :
    (rightPart K L z).support ∈ L := by
  classical
  have he : (rightPart K L z).support = z.val.support.toRight := by
    ext j
    simp
  rw [he]
  have hface := (AbstractSimplicialComplex.mem_join_iff.mp (support_mem (K.join L) z)).2.2
  apply hface.resolve_left
  intro hz
  have hf : rightPart K L z = 0 := Finsupp.support_eq_empty.mp (he.trans hz)
  have hs : rightMass K L z = 0 := by
    change ∑ j, rightPart K L z j = 0
    simp [hf]
  linarith

/-- Every point of the join of nonempty finite complexes has interpolation coordinates. -/
theorem point_surjective [Nonempty α] [Nonempty β] : Function.Surjective (point K L) := by
  intro z
  let a := leftMass K L z
  let b := rightMass K L z
  have ha : 0 ≤ a := leftMass_nonneg K L z
  have hb : 0 ≤ b := rightMass_nonneg K L z
  have hab : a + b = 1 := mass_add K L z
  let t : Interval := ⟨b, hb, by linarith⟩
  have ht : 1 - t.val = a := by change 1 - b = a; linarith
  have hleft : ∃ x : K.Realization, ∀ i, a * x.val i = z.val (Sum.inl i) := by
    rcases ha.eq_or_lt with ha | ha
    · let x := K.vertex (Classical.arbitrary α)
      refine ⟨x, fun i => ?_⟩
      have hz : z.val (Sum.inl i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => Realization.nonneg (K.join L) z (Sum.inl j))).mp ha.symm i
            (Finset.mem_univ i)
      rw [← ha, zero_mul, hz]
    · let x := normalize K (leftPart K L z)
        (fun i => Realization.nonneg (K.join L) z (Sum.inl i)) ha (leftPart_face K L z ha)
      refine ⟨x, fun i => ?_⟩
      change a * (a⁻¹ * z.val (Sum.inl i)) = z.val (Sum.inl i)
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hright : ∃ y : L.Realization, ∀ j, b * y.val j = z.val (Sum.inr j) := by
    rcases hb.eq_or_lt with hb | hb
    · let y := L.vertex (Classical.arbitrary β)
      refine ⟨y, fun j => ?_⟩
      have hz : z.val (Sum.inr j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Realization.nonneg (K.join L) z (Sum.inr i))).mp hb.symm j
            (Finset.mem_univ j)
      rw [← hb, zero_mul, hz]
    · let y := normalize L (rightPart K L z)
        (fun j => Realization.nonneg (K.join L) z (Sum.inr j)) hb (rightPart_face K L z hb)
      refine ⟨y, fun j => ?_⟩
      change b * (b⁻¹ * z.val (Sum.inr j)) = z.val (Sum.inr j)
      rw [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  obtain ⟨x, hx⟩ := hleft
  obtain ⟨y, hy⟩ := hright
  refine ⟨(x, y, t), Subtype.ext ?_⟩
  ext (i | j)
  · simpa only [point_inl, ht] using hx i
  · exact hy j

/-- The interpolation parameters present the realization of a nonempty finite join as a quotient. -/
theorem isQuotientMap_point [Nonempty α] [Nonempty β] : IsQuotientMap (point K L) :=
  (continuous_point K L).isClosedMap.isQuotientMap
    (continuous_point K L) (point_surjective K L)

end TopComb.SimplicialJoin
