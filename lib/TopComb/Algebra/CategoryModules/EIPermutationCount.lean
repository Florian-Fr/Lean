module

public import TopComb.Algebra.CategoryModules.EIPermutation

/-!
# Weighted traces for permutation matrices

We compare the diagonal coefficients of two products of equivariant matrices.
One basis is free and the other has finite stabilizers. In each pair of orbits
the two sums have the same terms with multiplicity given by the stabilizer
order. The group may be infinite and the coefficient ring may have torsion.
-/

@[expose] public section

universe u

namespace TopComb.PermutationLift

open scoped Classical

variable {G X Y I J : Type u} [Group G] [MulAction G X] [MulAction G Y]

/-- The finite fibre over a translate of `b` consists of one copy of its stabilizer. -/
theorem trace_fibre_card (a : X) (b : Y) (e : X → G)
    (hi : Function.Injective (fun k : G ↦ k • a))
    (hf : Finite (MulAction.stabilizer G b))
    (he : ∀ k : G, e (k • a) = k)
    (l : Finset X) (hl : ∀ v ∈ l, e v • a = v)
    (z : Y) (hz : ∃ g : G, g • b = z)
    (hfull : ∀ k : G, k⁻¹ • b = z → k • a ∈ l) :
    (l.filter fun v ↦ (e v)⁻¹ • b = z).card = Nat.card (MulAction.stabilizer G b) := by
  let _ := Fintype.ofFinite (MulAction.stabilizer G b)
  obtain ⟨g, rfl⟩ := hz
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun h _ ↦ (h.val * g⁻¹) • a) ?_ ?_ ?_
  · intro h _
    have hfix : h.val⁻¹ • b = b := MulAction.mem_stabilizer_iff.mp
      ((MulAction.stabilizer G b).inv_mem h.property)
    have htrans : (h.val * g⁻¹)⁻¹ • b = g • b := by
      rw [mul_inv_rev, inv_inv, mul_smul, hfix]
    exact Finset.mem_filter.mpr ⟨hfull _ htrans, by rw [he, htrans]⟩
  · intro h _ k _ hhk
    exact Subtype.ext (mul_right_cancel (hi hhk))
  · intro v hv
    obtain ⟨hv, hv'⟩ := Finset.mem_filter.mp hv
    have hst : e v * g ∈ MulAction.stabilizer G b := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hv', smul_inv_smul]
    refine ⟨⟨_, hst⟩, Finset.mem_univ _, ?_⟩
    change (e v * g * g⁻¹) • a = v
    rw [mul_inv_cancel_right, hl v hv]

variable {A : Type u} [CommRing A]

/-- Contribution from a single orbit to a diagonal coefficient. -/
noncomputable def orbitBlock (P : X → Y →₀ A) (Q : Y → X →₀ A)
    (a : X) (s : Y → J) (j : J) : A :=
  ∑ w ∈ (P a).support with s w = j, P a w * Q w a

/-- Summing the orbit contributions gives the full diagonal coefficient. -/
theorem sum_orbitBlock [Fintype J] (P : X → Y →₀ A) (Q : Y → X →₀ A)
    (a : X) (s : Y → J) :
    ∑ j, orbitBlock P Q a s j = Finsupp.linearCombination A Q (P a) a := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_fiberwise (P a).support s (fun w ↦ P a w * Q w a)

/-- The trace summand can be translated to either orbit representative. -/
theorem trace_translate (a : X) (b : Y) (g : G)
    (P : X → Y →₀ A) (Q : Y → X →₀ A)
    (hp : Equivariant G P) (hq : Equivariant G Q) :
    Q b (g • a) * P (g • a) b = P a (g⁻¹ • b) * Q (g⁻¹ • b) a := by
  have h₁ := hp g a (g⁻¹ • b)
  have h₂ := hq g (g⁻¹ • b) a
  rw [smul_inv_smul] at h₁ h₂
  rw [h₁, h₂, mul_comm]

/-- The two orbit contributions differ by the order of the stabilizer of `b`. -/
theorem orbitBlock_count (a : X) (b : Y) (i : I) (j : J)
    (r : X → I) (s : Y → J) (e : X → G)
    (hr : ∀ v, r v = i → e v • a = v) (hr' : ∀ g : G, r (g • a) = i)
    (hs : ∀ w, s w = j ↔ ∃ g : G, g • b = w)
    (hi : Function.Injective (fun k : G ↦ k • a))
    (hf : Finite (MulAction.stabilizer G b))
    (P : X → Y →₀ A) (Q : Y → X →₀ A)
    (hp : Equivariant G P) (hq : Equivariant G Q) :
    orbitBlock Q P b r i =
      (Nat.card (MulAction.stabilizer G b) : A) * orbitBlock P Q a s j := by
  let u := fun v ↦ Q b v * P v b
  let w := fun z ↦ P a z * Q z a
  let l := ((Q b).support.filter fun v ↦ r v = i).filter fun v ↦ u v ≠ 0
  let t := ((P a).support.filter fun z ↦ s z = j).filter fun z ↦ w z ≠ 0
  let f := fun v ↦ (e v)⁻¹ • b
  have he (g : G) : e (g • a) = g := hi (hr _ (hr' g))
  have hl (v : X) (hv : v ∈ l) : e v • a = v :=
    hr v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hu (v : X) (hv : v ∈ l) : u v = w (f v) := by
    have h := trace_translate a b (e v) P Q hp hq
    rw [hl v hv] at h
    exact h
  have hm (v : X) (hv : v ∈ l) : f v ∈ t := by
    have hne := (Finset.mem_filter.mp hv).2
    rw [hu v hv] at hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_,
      (hs _).mpr ⟨(e v)⁻¹, rfl⟩⟩, hne⟩
    exact Finsupp.mem_support_iff.mpr fun h ↦ hne (by simp [w, h])
  have hc (z : Y) (hz : z ∈ t) :
      (l.filter fun v ↦ f v = z).card = Nat.card (MulAction.stabilizer G b) := by
    obtain ⟨hz, hne⟩ := Finset.mem_filter.mp hz
    refine trace_fibre_card a b e hi hf he l hl z ((hs z).mp (Finset.mem_filter.mp hz).2) ?_
    intro g hg
    have hne' : u (g • a) ≠ 0 := by
      change Q b (g • a) * P (g • a) b ≠ 0
      rw [trace_translate a b g P Q hp hq, hg]
      exact hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, hr' g⟩, hne'⟩
    exact Finsupp.mem_support_iff.mpr fun h ↦ hne' (by simp [u, h])
  calc
    _ = ∑ v ∈ l, u v := (Finset.sum_filter_ne_zero _).symm
    _ = ∑ z ∈ t, ∑ v ∈ l with f v = z, u v :=
      (Finset.sum_fiberwise_of_maps_to (g := f) hm u).symm
    _ = ∑ z ∈ t, (Nat.card (MulAction.stabilizer G b) : A) * w z := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [← hc z hz, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hu v (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2]
    _ = _ := by
      rw [← Finset.mul_sum]
      exact congrArg _ (Finset.sum_filter_ne_zero (f := w) _)

variable [Fintype I] [Fintype J]

/-- Weighted trace identity for a free basis and a basis with finite stabilizers.
The weights are integers, so no stabilizer orders need be units in the ring. -/
theorem weighted_trace (x : I → X) (y : J → Y)
    (hx : Function.Bijective (fun p : I × G ↦ p.2 • x p.1))
    (hy : ∀ b, ∃ j, ∃ g : G, g • y j = b)
    (hy' : ∀ j k (g : G), g • y j = y k → j = k)
    (hf : ∀ j, Finite (MulAction.stabilizer G (y j)))
    (d : ℕ) (n : J → ℕ) (hn : ∀ j, d = n j * Nat.card (MulAction.stabilizer G (y j)))
    (A : Type u) [CommRing A] (P : X → Y →₀ A) (Q : Y → X →₀ A)
    (hp : Equivariant G P) (hq : Equivariant G Q) :
    (∑ i, (d : A) * Finsupp.linearCombination A Q (P (x i)) (x i)) =
      ∑ j, (n j : A) * Finsupp.linearCombination A P (Q (y j)) (y j) := by
  let E : I × G ≃ X := Equiv.ofBijective _ hx
  let r := fun a : X ↦ (E.symm a).1
  let e := fun a : X ↦ (E.symm a).2
  let s := fun b : Y ↦ (hy b).choose
  have hs (w : Y) (j : J) : s w = j ↔ ∃ g : G, g • y j = w := by
    obtain ⟨g, hg⟩ : ∃ g : G, g • y (s w) = w := (hy w).choose_spec
    refine ⟨fun h ↦ ⟨g, by rw [← h]; exact hg⟩, ?_⟩
    rintro ⟨k, hk⟩
    apply hy' _ _ (k⁻¹ * g)
    rw [mul_smul, hg, ← hk, inv_smul_smul]
  have hr (i : I) (v : X) (h : r v = i) : e v • x i = v := by
    rw [← h]
    exact E.apply_symm_apply v
  have hr' (i : I) (g : G) : r (g • x i) = i := congrArg Prod.fst (E.symm_apply_apply (i,g))
  have hin (i : I) : Function.Injective (fun g : G ↦ g • x i) := by
    intro g h he
    exact congrArg Prod.snd (show (i,g) = (i,h) from hx.1 he)
  calc
    _ = ∑ i, ∑ j, (d : A) * orbitBlock P Q (x i) s j := by
      simp_rw [← Finset.mul_sum, sum_orbitBlock]
    _ = ∑ j, ∑ i, (d : A) * orbitBlock P Q (x i) s j := Finset.sum_comm
    _ = ∑ j, ∑ i, (n j : A) * orbitBlock Q P (y j) r i := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [orbitBlock_count (x i) (y j) i j r s e (hr i) (hr' i) (fun w ↦ hs w j)
        (hin i) (hf j) P Q hp hq, hn j, Nat.cast_mul, mul_assoc]
    _ = _ := by simp_rw [← Finset.mul_sum, sum_orbitBlock]

end TopComb.PermutationLift
