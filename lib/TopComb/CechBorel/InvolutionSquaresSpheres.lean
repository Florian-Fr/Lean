module

public import TopComb.Cech.OrbitCylinderQuotient
public import TopComb.Cech.OrbitMaps
public import TopComb.CechBorel.InvolutionSquaresCylinder
public import TopComb.CechBorel.InvolutionSquaresPairs

/-!
# Equivariant maps between spheres with involutions, relative to the mapping cylinder

Let `φ : S → Y` be an equivariant map between compact Hausdorff spaces with actions of a group of
order two, and let `ψ : S' → Y'` be the restriction of `φ` to the fixed point sets.

* `CechBorel.fixedCylinderHomeomorph`: the mapping cylinder of `ψ` is the fixed point set of the
  mapping cylinder of `φ`.
* `CechBorel.involution_cylinder_pair`: let `S`, `Y`, `S'`, `Y'` be homeomorphic to the unit spheres
  of `ℝᵐ⁺ᵏ`, `ℝᵐ⁺¹`, `ℝᵉ`, `ℝ^{e'}` with `k > 0`, and let `Sqᵏ` be nonzero on `Ȟᵐ(M_φ, S; ℤ₂)`. Then
  the numbers `e`, `e'` satisfy one of four relations; this is Theorem VII.11.1 of G. E. Bredon,
  *Introduction to Compact Transformation Groups* (Academic Press, 1972), p. 425, for the pair
  `(M_φ, S)`, and the common step of the proofs of Theorems VII.11.2, 11.3 and 11.4 (pp. 427–428).
-/

@[expose] public section

noncomputable section

open CategoryTheory TopComb.Smith TopComb.Cech Module Set
open TauCeti TauCeti.MappingCylinder TopComb.MappingCylinder
open scoped Pointwise

namespace TopComb.CechBorel

section FixedCylinder

variable {G : Type} [Group G] {S Y S' Y' : Type} [TopologicalSpace S] [TopologicalSpace Y]
  [TopologicalSpace S'] [TopologicalSpace Y'] [MulAction G S] [MulAction G Y]
  [ContinuousConstSMul G S] [ContinuousConstSMul G Y] (φ : EquivariantMap G S Y) (ψ : C(S', Y'))
  {a : C(S', S)} {b : C(Y', Y)} (ha : Function.Injective a) (hb : Function.Injective b)
  (ha' : range a = MulAction.fixedPoints G S) (hb' : range b = MulAction.fixedPoints G Y)
  (h : ∀ x, φ.toContinuousMap (a x) = b (ψ x))

include ha hb in
omit [ContinuousConstSMul G S] [ContinuousConstSMul G Y] in
theorem cylMap_injective :
    Function.Injective (MappingCylinder.cylMap (f := ψ) (g := φ.toContinuousMap) a b h) := by
  intro x y hxy
  rcases eq_mkBase_or_eq_mkCyl x with ⟨x, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases eq_mkBase_or_eq_mkCyl y with ⟨y, rfl⟩ | ⟨q, hq, rfl⟩
  · rw [MappingCylinder.cylMap_mkBase, MappingCylinder.cylMap_mkBase] at hxy
    exact congrArg _ (hb (mkBase_injective hxy))
  · rw [MappingCylinder.cylMap_mkBase, MappingCylinder.cylMap_mkCyl] at hxy
    exact absurd hxy.symm (mkCyl_ne_mkBase (p := (q.1, a q.2)) hq _)
  · rw [MappingCylinder.cylMap_mkBase, MappingCylinder.cylMap_mkCyl] at hxy
    exact absurd hxy (mkCyl_ne_mkBase (p := (p.1, a p.2)) hp _)
  · rw [MappingCylinder.cylMap_mkCyl, MappingCylinder.cylMap_mkCyl] at hxy
    have h1 := eq_of_mkCyl_eq (f := φ.toContinuousMap) (p := (q.1, a q.2)) (q := (p.1, a p.2)) hq
      hxy
    have h2 : p = q := Prod.ext (congrArg (fun z : unitInterval × S => z.1) h1)
      (ha (congrArg (fun z : unitInterval × S => z.2) h1))
    exact congrArg _ h2

include ha' hb' in
theorem range_cylMap : range (MappingCylinder.cylMap (f := ψ) (g := φ.toContinuousMap) a b h) =
    MulAction.fixedPoints G (MappingCylinder φ.toContinuousMap) := by
  ext m
  constructor
  · rintro ⟨x, rfl⟩ g
    induction x using ind with
    | cyl q =>
      rw [MappingCylinder.cylMap_mkCyl, smul_mkCyl]
      exact congrArg (fun z => mkCyl φ.toContinuousMap (q.1, z)) ((ha'.le ⟨q.2, rfl⟩) g)
    | base y =>
      rw [MappingCylinder.cylMap_mkBase, smul_mkBase]
      exact congrArg (mkBase φ.toContinuousMap) ((hb'.le ⟨y, rfl⟩) g)
  · intro hm
    rcases eq_mkBase_or_eq_mkCyl m with ⟨y, rfl⟩ | ⟨p, hp, rfl⟩
    · have hy : y ∈ MulAction.fixedPoints G Y := fun g =>
        mkBase_injective ((smul_mkBase g y).symm.trans (hm g))
      obtain ⟨y', rfl⟩ := hb'.ge hy
      exact ⟨mkBase ψ y', MappingCylinder.cylMap_mkBase _ _ _ _⟩
    · have hx : p.2 ∈ MulAction.fixedPoints G S := fun g => congrArg Prod.snd
        (eq_of_mkCyl_eq (f := φ.toContinuousMap) (p := p) (q := (p.1, g • p.2)) hp
          ((smul_mkCyl g p.1 p.2).symm.trans (hm g)))
      obtain ⟨x', hx'⟩ := ha'.ge hx
      refine ⟨mkCyl ψ (p.1, x'), (MappingCylinder.cylMap_mkCyl _ _ _ _).trans ?_⟩
      rw [hx']

variable [CompactSpace S'] [CompactSpace Y'] [T2Space S] [T2Space Y]

/-- **The mapping cylinder of the map of the fixed point sets is the fixed point set of the mapping
cylinder.** -/
def fixedCylinderHomeomorph : MappingCylinder ψ ≃ₜ
    MulAction.fixedPoints G (MappingCylinder φ.toContinuousMap) :=
  have : CompactSpace (MappingCylinder ψ) := MappingCylinder.compactSpace ψ
  ((MappingCylinder.cylMap (f := ψ) (g := φ.toContinuousMap) a b h).continuous.isClosedEmbedding
    (cylMap_injective φ ψ ha hb h)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_cylMap φ ψ ha' hb' h))

theorem fixedCylinderHomeomorph_preimage :
    fixedCylinderHomeomorph φ ψ ha hb ha' hb' h ⁻¹'
      (Subtype.val ⁻¹' range (incl φ.toContinuousMap)) = range (incl ψ) :=
  cylMap_preimage_range_incl (f := ψ) (g := φ.toContinuousMap) a b h

end FixedCylinder

section Cases

variable {G : Type} [Group G] (hG : Nat.card G = 2) {S Y S' Y' : Type} [TopologicalSpace S]
  [TopologicalSpace Y] [TopologicalSpace S'] [TopologicalSpace Y'] [CompactSpace S] [CompactSpace Y]
  [T2Space S] [T2Space Y] [MulAction G S] [MulAction G Y]
  [ContinuousConstSMul G S] [ContinuousConstSMul G Y] (φ : EquivariantMap G S Y) (ψ : C(S', Y'))
  {a : C(S', S)} {b : C(Y', Y)} (ha : Function.Injective a) (hb : Function.Injective b)
  (ha' : range a = MulAction.fixedPoints G S) (hb' : range b = MulAction.fixedPoints G Y)
  (h : ∀ x, φ.toContinuousMap (a x) = b (ψ x)) {m k e e' : ℕ} (hk : 0 < k)
  (hS : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + k))) 1)
  (hY : Y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
  (hS' : S' ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin e)) 1)
  (hY' : Y' ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin e')) 1)
  (hSq : Cech.sq (range (incl φ.toContinuousMap)) k m (m + k) (Nat.add_comm k m) ≠ 0)

include hS' hY' in
/-- `Sqʳ` is zero on `Ȟᵉ(M_ψ, S'; ℤ₂)` for `r > 0`, if `S'` is the unit sphere of `ℝᵉ` and `Y'` is
the unit sphere of `ℝ^{e'}`, `e' ≠ e + 1`: the classes come from the top degree of `S'`. -/
theorem sq_cylinder_source_eq_zero {r : ℕ} (hr : 0 < r) (he : e' ≠ e + 1) :
    Cech.sq (range (incl ψ)) r e (e + r) (Nat.add_comm r e) = 0 := by
  have : CompactSpace S' := hS'.symm.compactSpace
  have : CompactSpace Y' := hY'.symm.compactSpace
  have : T2Space S' := hS'.symm.t2Space
  have : T2Space Y' := hY'.symm.t2Space
  rcases e with - | n
  · exact Cech.sq_eq_zero _ hr
  · have hz : ∀ {Z : Type} [TopologicalSpace Z] {d i : ℕ}
        (_ : Z ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1), i ≠ 0 → i + 1 ≠ d →
        Subsingleton (PairGroup (ZMod 2) Z ∅ i) := fun h h0 h1 => by
      obtain ⟨h2, h3⟩ := finrank_sphere h _
      refine Module.finrank_zero_iff.1 (h3.trans ?_)
      rw [sphereRank, ite_eq_right h0, ite_eq_right h1]
      exact ite_self _
    have h₁ : Subsingleton (PairGroup (ZMod 2) (MappingCylinder ψ) ∅ (n + 1)) :=
      have := hz (i := n + 1) hY' (Nat.succ_ne_zero n) he.symm
      (bijective_mkBase ψ (fieldCoeff.{0, 0} (ZMod 2)) (n + 1)).1.subsingleton
    have h₂ : Subsingleton (PairGroup (ZMod 2) (range (incl ψ)) ∅ (n + r)) :=
      hz (i := n + r) ((faceHomeomorph ψ).symm.trans hS') (by omega) (by omega)
    have h₃ := Cech.sq_eq_zero_of_subsingleton (A := range (incl ψ)) (i := r) (n := n) (m := n + r)
      isClosedEmbedding_incl.isClosed_range (by omega) h₁ h₂
    have key : ∀ {m m' : ℕ} (h : r + (n + 1) = m) (h' : r + (n + 1) = m'),
        Cech.sq (range (incl ψ)) r (n + 1) m h = 0 →
          Cech.sq (range (incl ψ)) r (n + 1) m' h' = 0 := by
      intro m m' h h' h0
      subst h
      subst h'
      exact h0
    exact key _ _ h₃

include hG ha hb ha' hb' h hk hS hY hS' hY' hSq in
/-- **The mapping cylinder of an equivariant map between spheres with involutions**: let `φ : S → Y`
be equivariant with the restriction `ψ : S' → Y'` to the fixed point sets, where `S`, `Y`, `S'`,
`Y'` are the unit spheres of `ℝᵐ⁺ᵏ`, `ℝᵐ⁺¹`, `ℝᵉ`, `ℝ^{e'}`. If `Sqᵏ` is nonzero on
`Ȟᵐ(M_φ, S; ℤ₂)`, `k > 0`, then `e' = p + 1` and one of the following holds:

* `e = p + k` or `p = e + k`;
* `e, p ≤ m` and `e`, `p` differ by `k + 2 k i` for some `i > 0`;
* `e ≤ m`, `e = p + r` with `2 r = k`, and `Sqʳ` is nonzero on `Ȟᵖ(M_ψ, S'; ℤ₂)`. -/
theorem involution_cylinder_pair : ∃ p, e' = p + 1 ∧
    (e = p + k ∨ p = e + k ∨
      (e ≤ m ∧ p ≤ m ∧ ∃ i, 0 < i ∧ (e = p + (k + 2 * k * i) ∨ p = e + (k + 2 * k * i))) ∨
      (e ≤ m ∧ ∃ r, 2 * r = k ∧ e = p + r ∧
        Cech.sq (range (incl ψ)) r p (p + r) (Nat.add_comm r p) ≠ 0)) := by
  have : CompactSpace S' := hS'.symm.compactSpace
  have : CompactSpace Y' := hY'.symm.compactSpace
  have : T2Space S' := hS'.symm.t2Space
  have : T2Space Y' := hY'.symm.t2Space
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : CompactSpace (MappingCylinder φ.toContinuousMap) := MappingCylinder.compactSpace _
  have hX : Finitistic (MappingCylinder φ.toContinuousMap) := finitistic_of_compactSpace
  have hA : IsClosed (range (incl φ.toContinuousMap)) := isClosedEmbedding_incl.isClosed_range
  have hA' := smul_range_incl_subset φ
  -- the groups of the pair `(M_φ, S)`
  have hb₁ := finrank_cylinder_le φ.toContinuousMap hS hY
  have := fun i => (hb₁ i).1
  have hne : ∀ x, (Cech.sq (range (incl φ.toContinuousMap)) k m (m + k)
      (Nat.add_comm k m)).hom x ≠ 0 → x ≠ 0 := fun x hx h0 => hx (by rw [h0, map_zero])
  obtain ⟨x, hx⟩ : ∃ x, (Cech.sq (range (incl φ.toContinuousMap)) k m (m + k)
      (Nat.add_comm k m)).hom x ≠ 0 := by
    by_contra hcon
    refine hSq (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact not_not.1 fun h0 => hcon ⟨x, h0⟩
  have hp : ∀ {i : ℕ} (z : PairGroup (ZMod 2) (MappingCylinder φ.toContinuousMap)
      (range (incl φ.toContinuousMap)) i), z ≠ 0 → 1 ≤ finrank (ZMod 2) (PairGroup (ZMod 2)
        (MappingCylinder φ.toContinuousMap) (range (incl φ.toContinuousMap)) i) := fun z hz =>
    have : Nontrivial _ := ⟨⟨z, 0, hz⟩⟩
    Module.finrank_pos
  have hfr : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder φ.toContinuousMap)
      (range (incl φ.toContinuousMap)) i) = if i = m ∨ i = m + k then 1 else 0 := fun i => by
    have h1 := (hb₁ i).2
    by_cases h2 : i = m
    · subst h2
      have h3 := hp x (hne x hx)
      rw [ite_eq_right (by omega), ite_eq_left rfl] at h1
      rw [ite_eq_left (Or.inl rfl)]
      omega
    · by_cases h3 : i = m + k
      · subst h3
        have h4 := hp _ hx
        rw [ite_eq_left rfl, ite_eq_right (by omega)] at h1
        rw [ite_eq_left (Or.inr rfl)]
        omega
      · rw [ite_eq_right h3, ite_eq_right (by omega)] at h1
        rw [ite_eq_right (by omega)]
        omega
  have hrk : ∀ i, Module.rank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder φ.toContinuousMap)
      (range (incl φ.toContinuousMap)) i) = if i = m ∨ i = m + k then 1 else 0 := fun i => by
    rw [← Module.finrank_eq_rank, hfr i]
    split_ifs
    · exact Nat.cast_one
    · exact Nat.cast_zero
  -- the groups of the pair of the fixed point sets
  let H := fixedCylinderHomeomorph φ ψ ha hb ha' hb' h
  have hH := fixedCylinderHomeomorph_preimage φ ψ ha hb ha' hb' h
  let ε := fun i =>
    (cohomologyIsoOfHomeomorph .rel (fieldCoeff.{0, 0} (ZMod 2)) i H hH).toLinearEquiv
  have hb₂ := finrank_cylinder_le ψ hS' hY'
  have hfin := fun i => (hb₂ i).1
  have hfin' := fun i => Module.Finite.equiv (ε i).symm
  have hF₁ := fun i => (ε i).finrank_eq
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{0} 2 hG
  obtain ⟨hT, -⟩ := exists_square_lift hG hX hA hA' hrk hSq W
  have hsum := (sum_finrank_fixed_eq_iff 2 hG _ hA hA' hX (m + k) (fun i hi =>
    Module.finrank_zero_iff.1 ((hfr i).trans (ite_eq_right (by omega))))).2 hT
  have hsum₁ : ∑ i ∈ Finset.range (m + k + 1), finrank (ZMod 2) (PairGroup (ZMod 2)
      (MappingCylinder φ.toContinuousMap) (range (incl φ.toContinuousMap)) i) = 2 := by
    rw [Finset.sum_congr rfl fun i _ => hfr i, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul, mul_one, show (Finset.range (m + k + 1)).filter
        (fun i => i = m ∨ i = m + k) = {m, m + k} from ?_, Finset.card_pair (by omega)]
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum₂ : ∑ i ∈ Finset.range (m + k + 1), finrank (ZMod 2) (PairGroup (ZMod 2)
      (MappingCylinder ψ) (range (incl ψ)) i) = 2 :=
    (Finset.sum_congr rfl fun i _ => (hF₁ i).symm).trans (hsum.trans hsum₁)
  have hbound : ∀ d, ∑ i ∈ Finset.range (m + k + 1), (if i = d then 1 else 0) =
      if d < m + k + 1 then 1 else 0 := fun d => by
    rw [Finset.sum_ite_eq' (Finset.range (m + k + 1)) d (fun _ => 1)]
    simp only [Finset.mem_range]
  obtain ⟨p, rfl⟩ : ∃ p, e' = p + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have h1 : ∑ i ∈ Finset.range (m + k + 1), finrank (ZMod 2) (PairGroup (ZMod 2)
        (MappingCylinder ψ) (range (incl ψ)) i) ≤
          ∑ i ∈ Finset.range (m + k + 1), (if i = e then 1 else 0) :=
      Finset.sum_le_sum fun i _ => (hb₂ i).2.trans (by
        rw [ite_eq_right (show ¬ i + 1 = e' by omega), add_zero])
    rw [hbound, hsum₂] at h1
    split_ifs at h1 <;> omega
  have hb₃ : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder ψ) (range (incl ψ)) i) ≤
      (if i = e then 1 else 0) + if i = p then 1 else 0 := fun i => (hb₂ i).2.trans (by
    simp only [Nat.add_right_cancel_iff, le_refl])
  have h2 : ∑ i ∈ Finset.range (m + k + 1), ((if i = e then 1 else 0) + if i = p then 1 else 0) =
      (if e < m + k + 1 then 1 else 0) + if p < m + k + 1 then 1 else 0 := by
    rw [Finset.sum_add_distrib, hbound, hbound]
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (m + k + 1)) => hb₃ i
  rw [hsum₂, h2] at h3
  have he : e < m + k + 1 := by split_ifs at h3 <;> omega
  have hp' : p < m + k + 1 := by split_ifs at h3 <;> omega
  rw [ite_eq_left he, ite_eq_left hp'] at h2
  have h4 := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.range (m + k + 1)) => hb₃ i).1
    (hsum₂.trans h2.symm)
  have h5 : ∀ i, finrank (ZMod 2) (PairGroup (ZMod 2) (MappingCylinder ψ) (range (incl ψ)) i) =
      (if i = e then 1 else 0) + if i = p then 1 else 0 := fun i => by
    by_cases hi : i < m + k + 1
    · exact h4 i (Finset.mem_range.2 hi)
    · refine le_antisymm (hb₃ i) ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact Nat.zero_le _
  have hpe : p ≠ e := by
    rintro rfl
    refine not_involution_square_single hG hX hA hA' hrk hSq hk p fun i hi => ?_
    refine Module.finrank_zero_iff.1 ((hF₁ i).trans ((h5 i).trans ?_))
    rw [ite_eq_right hi]
  have hF : ∀ q r, 0 < r → (q = p ∧ q + r = e ∨ q = e ∧ q + r = p) → ∀ i, Module.rank (ZMod 2)
      (PairGroup (ZMod 2) (MulAction.fixedPoints G (MappingCylinder φ.toContinuousMap))
        (Subtype.val ⁻¹' range (incl φ.toContinuousMap)) i) =
          if i = q ∨ i = q + r then 1 else 0 := fun q r hr hq i => by
    rw [← Module.finrank_eq_rank, hF₁ i, h5 i]
    have h6 : (if i = e then 1 else 0) + (if i = p then 1 else 0) =
        if i = q ∨ i = q + r then 1 else 0 := by
      split_ifs <;> omega
    rw [h6]
    split_ifs
    · exact Nat.cast_one
    · exact Nat.cast_zero
  have hsq : ∀ q r, Cech.sq (Subtype.val ⁻¹' range (incl φ.toContinuousMap) :
      Set (MulAction.fixedPoints G (MappingCylinder φ.toContinuousMap))) r q (q + r)
        (Nat.add_comm r q) ≠ 0 → Cech.sq (range (incl ψ)) r q (q + r) (Nat.add_comm r q) ≠ 0 := by
    intro q r h0 h1
    refine h0 (ModuleCat.hom_ext (LinearMap.ext fun z => ?_))
    refine (ε (q + r)).injective ((Cech.cohomologyMap_sq H.continuous hH.ge r q (q + r)
      (Nat.add_comm r q) z).trans ?_)
    rw [h1]
    exact (map_zero (ε (q + r))).symm
  refine ⟨p, rfl, ?_⟩
  rcases lt_or_gt_of_ne hpe with hlt | hlt
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hkr : k = r + 1
    · exact Or.inl (by omega)
    · obtain ⟨h6, h7, h8⟩ := involution_square_pair hG hX hA hA' hrk hSq
        (hF p (r + 1) (Nat.succ_pos r) (Or.inl ⟨rfl, by omega⟩)) hkr
      rcases lt_or_gt_of_ne hkr with h9 | h9
      · obtain ⟨i, hi, h10⟩ := h8 h9
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, i, hi, Or.inl (by omega)⟩))
      · obtain ⟨h10, h11⟩ := h7 h9
        exact Or.inr (Or.inr (Or.inr ⟨by omega, r + 1, h10, by omega, hsq _ _ h11⟩))
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    by_cases hkr : k = r + 1
    · exact Or.inr (Or.inl (by omega))
    · obtain ⟨h6, h7, h8⟩ := involution_square_pair hG hX hA hA' hrk hSq
        (hF e (r + 1) (Nat.succ_pos r) (Or.inr ⟨rfl, by omega⟩)) hkr
      rcases lt_or_gt_of_ne hkr with h9 | h9
      · obtain ⟨i, hi, h10⟩ := h8 h9
        exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, i, hi, Or.inr (by omega)⟩))
      · obtain ⟨h10, h11⟩ := h7 h9
        exact absurd (sq_cylinder_source_eq_zero ψ hS' hY' (Nat.succ_pos r) (by omega))
          (hsq _ _ h11)

end Cases

end TopComb.CechBorel
