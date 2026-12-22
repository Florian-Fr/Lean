module

public import TopComb.TransformationGroups.CollaringGlue
public import Mathlib.Topology.PartitionOfUnity

/-!
# The collaring theorem

Theorem V.1.4 of G. E. Bredon, *Introduction to Compact Transformation Groups* (Academic Press,
1972), p. 228: a closed subspace `B` of a paracompact structured space `X` which is locally
collared in `X` is collared in `X`.

The proof in the book glues normal local collars along a well ordering of a locally finite cover.
Here the induction runs over `ℕ`: a partition of unity `φ` subordinate to the images of normalized
local collars gives the open sets `W_S = {x | φ_i(x) > 1 - Σ_{j ∈ S} φ_j(x) for i ∈ S}` for
finite sets `S` of indices. These cover `X`, form a locally finite family, and sets `W_S` with
the same number of elements are disjoint (the construction of J. Milnor used for numerable
covers). The collars over the sets `W_S ∩ B` with `|S| = n + 1` combine to a collar over their
disjoint union, and the `n`-th step glues it to the collar built so far by Lemma V.1.3. Near each
point of `B` only finitely many steps change the collar, so the collars converge.

* `TopComb.Collaring.exists_isCollarOn_iUnion`: tame collars over open sets of `B` whose images lie
  in a locally finite family of disjoint open sets combine to a tame collar of the union;
* `TopComb.Collaring.milnorSet`: the sets `W_S`;
* `TopComb.Collaring.exists_isCollarOn_univ`: the collaring theorem.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function

namespace TopComb

namespace Collaring

variable {X : Type*} [TopologicalSpace X] {B : Set X}

/-! ### Disjoint unions of collars -/

/-- **Collars over disjoint pieces combine.** Tame collars `H_i` of open sets `D_i ⊆ B` whose images
lie in pairwise disjoint open sets `W_i`, forming a locally finite family, give a tame collar of
`⋃ D_i` that agrees with `H_i` over `D_i`. -/
theorem exists_isCollarOn_iUnion {ι : Type*} {D : ι → Set B} {H : ι → B × Ico (0 : ℝ) 1 → X}
    {W : ι → Set X} (hH : ∀ i, IsCollarOn (D i) (H i)) (tH : ∀ i, IsTameOn (D i) (H i))
    (hHW : ∀ i, H i '' (D i ×ˢ univ) ⊆ W i) (hdisj : Pairwise (Disjoint on W))
    (hlf : LocallyFinite W) :
    ∃ H' : B × Ico (0 : ℝ) 1 → X, IsCollarOn (⋃ i, D i) H' ∧ IsTameOn (⋃ i, D i) H' ∧
      ∀ i, ∀ p ∈ D i ×ˢ (univ : Set (Ico (0 : ℝ) 1)), H' p = H i p := by
  classical
  have hDW : ∀ i, ∀ y ∈ D i, (y : X) ∈ W i := fun i y hy =>
    hHW i ⟨(y, zeroJ), ⟨hy, trivial⟩, (hH i).apply_zero y hy⟩
  have huniq : ∀ i j, ∀ y, y ∈ D i → y ∈ D j → i = j := fun i j y hi hj => by
    by_contra hij
    exact (hdisj hij).le_bot ⟨hDW i y hi, hDW j y hj⟩
  set H' : B × Ico (0 : ℝ) 1 → X := fun p =>
    if h : ∃ i, p.1 ∈ D i then H h.choose p else p.1
  have hagree : ∀ i, ∀ p : B × Ico (0 : ℝ) 1, p.1 ∈ D i → H' p = H i p := fun i p hp => by
    have h : ∃ i, p.1 ∈ D i := ⟨i, hp⟩
    simp only [H', dite_eq_left h]
    rw [huniq _ _ _ h.choose_spec hp]
  have hdom : IsOpen ((⋃ i, D i) ×ˢ (univ : Set (Ico (0 : ℝ) 1))) :=
    (isOpen_iUnion fun i => (hH i).isOpen).prod isOpen_univ
  have hH' : IsCollarOn (⋃ i, D i) H' := by
    refine ⟨⟨hdom, fun p hp => ?_, fun p hp q hq hpq => ?_, fun V hV hVo => ?_⟩,
      isOpen_iUnion fun i => (hH i).isOpen, fun a ha => ?_⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      have hmem : D i ×ˢ (univ : Set (Ico (0 : ℝ) 1)) ∈ 𝓝 p :=
        (hH i).isOpen_prod.mem_nhds ⟨hi, trivial⟩
      refine (((hH i).continuousOn.continuousAt hmem).congr ?_).continuousWithinAt
      filter_upwards [hmem] with q hq
      exact (hagree i q hq.1).symm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
      rw [hagree i p hi, hagree j q hj] at hpq
      have hij : i = j := by
        by_contra hij
        refine (hdisj hij).le_bot ⟨hHW i (mem_image_of_mem _ ⟨hi, trivial⟩), ?_⟩
        rw [hpq]
        exact hHW j (mem_image_of_mem _ ⟨hj, trivial⟩)
      subst hij
      exact (hH i).injOn ⟨hi, trivial⟩ ⟨hj, trivial⟩ hpq
    · have hV' : H' '' V = ⋃ i, H i '' (V ∩ D i ×ˢ univ) := by
        ext x
        simp only [mem_image, mem_iUnion]
        constructor
        · rintro ⟨p, hpV, rfl⟩
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hpV).1
          exact ⟨i, p, ⟨hpV, hi, trivial⟩, (hagree i p hi).symm⟩
        · rintro ⟨i, p, ⟨hpV, hi, -⟩, rfl⟩
          exact ⟨p, hpV, hagree i p hi⟩
      rw [hV']
      exact isOpen_iUnion fun i => (hH i).isOpen_image _ inter_subset_right
        (hVo.inter (hH i).isOpen_prod)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 ha
      rw [hagree i (a, zeroJ) hi]
      exact (hH i).apply_zero a hi
  refine ⟨H', hH', fun b => ?_, fun i p hp => hagree i p hp.1⟩
  by_cases hb : b ∈ ⋃ i, D i
  · exact hH'.isTameAt hb
  obtain ⟨R, hR, hRf⟩ := hlf b
  have hfin : ∀ y : B, (y : X) ∈ R → ∀ i, y ∈ D i → i ∈ {i | (W i ∩ R).Nonempty} :=
    fun y hy i hi => ⟨y, hDW i y hi, hy⟩
  refine ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩
  · filter_upwards [(eventually_all_finite hRf).2 fun i _ => (tH i b).1 Q hQ, hR]
      with x hx hxR p hp hpx s hs
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp.1
    rw [hagree i p hi] at hpx
    have hiR : i ∈ {i | (W i ∩ R).Nonempty} :=
      ⟨x, hpx ▸ hHW i (mem_image_of_mem _ ⟨hi, trivial⟩), hxR⟩
    rw [hagree i (p.1, s) hi]
    exact hx i hiR p ⟨hi, trivial⟩ hpx s hs
  · have hall : ∀ᶠ p in 𝓝 (b, zeroJ), ∀ i ∈ {i | (W i ∩ R).Nonempty},
        p ∈ D i ×ˢ (univ : Set (Ico (0 : ℝ) 1)) → H i p ∈ Q :=
      (eventually_all_finite hRf).2 fun i _ => eventually_nhdsWithin_iff.1 ((tH i b).2 hQ)
    have hRb : ∀ᶠ p in 𝓝 (b, zeroJ), ((p.1 : B) : X) ∈ R :=
      ((continuous_subtype_val.comp continuous_fst).tendsto (b, zeroJ)).eventually hR
    show H' ⁻¹' Q ∈ 𝓝[(⋃ i, D i) ×ˢ univ] (b, zeroJ)
    filter_upwards [nhdsWithin_le_nhds hall, nhdsWithin_le_nhds hRb, self_mem_nhdsWithin]
      with p hp hpR hpD
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpD.1
    rw [mem_preimage, hagree i p hi]
    exact hp i (hfin p.1 hpR i hi) ⟨hi, trivial⟩

/-! ### Milnor's sets `W_S` -/

section Milnor

variable {Z ι : Type*} [TopologicalSpace Z] (φ : PartitionOfUnity ι Z univ)

/-- The set `W_S = {x | φ_i(x) > 1 - Σ_{j ∈ S} φ_j(x) for all i ∈ S}`. -/
def milnorSet (S : Finset ι) : Set Z := {x | ∀ i ∈ S, 1 - ∑ j ∈ S, φ j x < φ i x}

/-- A map whose cozero set is `W_S`. -/
def milnorFun (S : Finset ι) (x : Z) : ℝ := ∏ i ∈ S, max 0 (φ i x + ∑ j ∈ S, φ j x - 1)

variable {φ}

theorem continuous_milnorFun (S : Finset ι) : Continuous (milnorFun φ S) :=
  continuous_finsetProd _ fun i _ => continuous_const.max
    (((φ i).continuous.add (continuous_finsetSum _ fun j _ => (φ j).continuous)).sub
      continuous_const)

theorem milnorFun_nonneg (S : Finset ι) (x : Z) : 0 ≤ milnorFun φ S x :=
  Finset.prod_nonneg fun _ _ => le_max_left _ _

theorem milnorFun_pos_iff {S : Finset ι} {x : Z} : 0 < milnorFun φ S x ↔ x ∈ milnorSet φ S := by
  constructor
  · intro h i hi
    by_contra hle
    refine h.ne' (Finset.prod_eq_zero hi (max_eq_left ?_))
    linarith [not_lt.1 hle]
  · intro h
    exact Finset.prod_pos fun i hi => lt_max_of_lt_right (by linarith [h i hi])

theorem isOpen_milnorSet (S : Finset ι) : IsOpen (milnorSet φ S) := by
  have : milnorSet φ S = {x | 0 < milnorFun φ S x} := by ext x; exact milnorFun_pos_iff.symm
  rw [this]
  exact isOpen_lt continuous_const (continuous_milnorFun S)

theorem sum_le_one (S : Finset ι) (x : Z) : ∑ j ∈ S, φ j x ≤ 1 := by
  classical
  calc ∑ j ∈ S, φ j x ≤ ∑ j ∈ S ∪ φ.finsupport x, φ j x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun j _ _ => φ.nonneg j x
    _ = 1 := φ.sum_finsupport' (mem_univ x) Finset.subset_union_right

theorem pos_of_mem_milnorSet {S : Finset ι} {x : Z} (hx : x ∈ milnorSet φ S) {i : ι}
    (hi : i ∈ S) : 0 < φ i x := by
  linarith [hx i hi, sum_le_one (φ := φ) S x]

theorem le_of_mem_milnorSet {S : Finset ι} {x : Z} {j : ι} (hj : j ∉ S) :
    φ j x ≤ 1 - ∑ i ∈ S, φ i x := by
  classical
  have := sum_le_one (φ := φ) (insert j S) x
  rw [Finset.sum_insert hj] at this
  linarith

/-- **Sets `W_S` with the same number of elements are disjoint.** -/
theorem disjoint_milnorSet {S T : Finset ι} (hST : S ≠ T) (hcard : S.card = T.card) :
    Disjoint (milnorSet φ S) (milnorSet φ T) := by
  rw [Set.disjoint_left]
  intro x hS hT
  obtain ⟨i, hiS, hiT⟩ : ∃ i ∈ S, i ∉ T := by
    by_contra h
    push Not at h
    exact hST (Finset.eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨j, hjT, hjS⟩ : ∃ j ∈ T, j ∉ S := by
    by_contra h
    push Not at h
    exact hST (Finset.eq_of_subset_of_card_le h hcard.le).symm
  have h1 := hS i hiS
  have h2 := hT j hjT
  have h3 := le_of_mem_milnorSet (φ := φ) (x := x) hjS
  have h4 := le_of_mem_milnorSet (φ := φ) (x := x) hiT
  linarith

/-- **The sets `W_S` cover the space.** -/
theorem mem_milnorSet_finsupport (x : Z) : x ∈ milnorSet φ (φ.finsupport x) := by
  intro i hi
  rw [φ.sum_finsupport (mem_univ x), sub_self]
  exact lt_of_le_of_ne (φ.nonneg i x) (Ne.symm ((φ.mem_finsupport x).1 hi))

theorem finsupport_nonempty (x : Z) : (φ.finsupport x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := φ.sum_finsupport (mem_univ x)
  rw [h, Finset.sum_empty] at this
  exact zero_ne_one this

/-- **The sets `W_S` form a locally finite family.** -/
theorem locallyFinite_milnorSet : LocallyFinite fun S : Finset ι => milnorSet φ S := by
  intro x
  obtain ⟨N, hN, hNf⟩ := φ.locallyFinite x
  refine ⟨N, hN, ((hNf.finite_subsets).preimage Finset.coe_injective.injOn).subset ?_⟩
  rintro S ⟨y, hyS, hyN⟩ i hi
  exact ⟨y, (pos_of_mem_milnorSet hyS hi).ne', hyN⟩

theorem milnorSet_subset_tsupport {S : Finset ι} {i : ι} (hi : i ∈ S) :
    milnorSet φ S ⊆ tsupport (φ i) :=
  fun _ hx => subset_tsupport _ (pos_of_mem_milnorSet hx hi).ne'

end Milnor

/-! ### The collaring theorem -/

theorem isCollarOn_empty (H : B × Ico (0 : ℝ) 1 → X) : IsCollarOn (∅ : Set B) H :=
  ⟨⟨by simp, by simp, by simp, fun V hV _ => by
    rw [empty_prod, subset_empty_iff] at hV; rw [hV, image_empty]; exact isOpen_empty⟩,
    isOpen_empty, fun _ h => h.elim⟩

theorem isTameOn_empty (H : B × Ico (0 : ℝ) 1 → X) : IsTameOn (∅ : Set B) H := fun _ =>
  ⟨fun _ _ => Eventually.of_forall fun _ p hp => hp.1.elim, by
    rw [empty_prod, nhdsWithin_empty]; exact tendsto_bot⟩

/-- The collar after `n` steps of the induction in the proof of the collaring theorem. -/
structure CollarStep {S : Type*} (s : X → S) (L : ℕ → Set B) (n : ℕ) (ρ : B → ℝ)
    (H : B × Ico (0 : ℝ) 1 → X) : Prop where
  cont : Continuous ρ
  nonneg : ∀ y, 0 ≤ ρ y
  pos_iff : ∀ y, 0 < ρ y ↔ ∃ k ≤ n, y ∈ L k
  collar : IsCollarOn {y | 0 < ρ y} H
  tame : IsTameOn {y | 0 < ρ y} H
  pres : PreservesStructureOn s {y | 0 < ρ y} H

/-- **The collaring theorem** (Bredon, *Introduction to Compact Transformation Groups*,
Theorem V.1.4, p. 228). Let `X` be paracompact Hausdorff, `s : X → S` a structure, and `B ⊆ X`
closed. If every point of `B` has an open neighbourhood in `B` with a collar preserving the
structure, then `B` has a collar preserving the structure. -/
theorem exists_isCollarOn_univ [T2Space X] [ParacompactSpace X] (hB : IsClosed B) {S : Type*}
    (s : X → S) (hloc : ∀ b : B, ∃ U : Set B, b ∈ U ∧ ∃ k : B × Ico (0 : ℝ) 1 → X,
      IsCollarOn U k ∧ PreservesStructureOn s U k) :
    ∃ H : B × Ico (0 : ℝ) 1 → X, IsCollarOn (univ : Set B) H ∧
      PreservesStructureOn s univ H := by
  classical
  have : ParacompactSpace B := hB.isClosedEmbedding_subtypeVal.paracompactSpace
  -- normalized local collars
  have hnorm : ∀ b : B, ∃ U : Set B, ∃ h : B × Ico (0 : ℝ) 1 → X, b ∈ U ∧ IsCollarOn U h ∧
      IsTameOn U h ∧ PreservesStructureOn s U h ∧
      ∀ p ∈ U ×ˢ (univ : Set (Ico (0 : ℝ) 1)), ∀ hx : h p ∈ B, (⟨h p, hx⟩ : B) ∈ U := by
    intro b
    obtain ⟨U, hbU, k, hk, hks⟩ := hloc b
    obtain ⟨μ, -, -, -, hμb, hμU, hcol, htame, hB'⟩ := exists_isTameOn_scale hB hk hbU
    exact ⟨{y | 0 < μ y}, k ∘ scale μ, hμb, hcol, htame,
      fun p hp => hks _ ⟨hμU hp.1, trivial⟩, hB'⟩
  choose U h hbU hU tU sU hUB using hnorm
  -- the cover of `X` by the images and `X - B`
  set U' : Option B → Set B := fun o => o.elim ∅ U
  set h' : Option B → B × Ico (0 : ℝ) 1 → X := fun o => o.elim (fun p => p.1) h
  set O : Option B → Set X := fun o => o.elim Bᶜ fun b => h b '' (U b ×ˢ univ)
  have hU' : ∀ o, IsCollarOn (U' o) (h' o) := fun o => by
    cases o with
    | none => exact isCollarOn_empty _
    | some b => exact hU b
  have tU' : ∀ o, IsTameOn (U' o) (h' o) := fun o => by
    cases o with
    | none => exact isTameOn_empty _
    | some b => exact tU b
  have sU' : ∀ o, PreservesStructureOn s (U' o) (h' o) := fun o => by
    cases o with
    | none => exact fun p hp => hp.1.elim
    | some b => exact sU b
  have hO : ∀ o, IsOpen (O o) := fun o => by
    cases o with
    | none => exact hB.isOpen_compl
    | some b => exact (hU b).isOpen_range
  have hOB : ∀ o, ∀ y : B, (y : X) ∈ O o → y ∈ U' o := fun o y hy => by
    cases o with
    | none => exact absurd y.2 hy
    | some b =>
      obtain ⟨p, hp, hpy⟩ := hy
      have := hUB b p hp (hpy ▸ y.2)
      rwa [show (⟨h b p, hpy ▸ y.2⟩ : B) = y from Subtype.ext hpy] at this
  have hcov : univ ⊆ ⋃ o, O o := fun x _ => by
    by_cases hx : x ∈ B
    · exact mem_iUnion.2 ⟨some ⟨x, hx⟩, (hU _).mem_range (hbU _)⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ O hO hcov
  set W : Finset (Option B) → Set X := milnorSet φ
  set D : Finset (Option B) → Set B := fun S => Subtype.val ⁻¹' W S
  have hDo : ∀ S, IsOpen (D S) := fun S => (isOpen_milnorSet S).preimage continuous_subtype_val
  have hDU : ∀ S o, o ∈ S → D S ⊆ U' o := fun S o ho y hy =>
    hOB o y ((milnorSet_subset_tsupport ho).trans (hφ o) hy)
  -- the collars over the pieces `W_S ∩ B`
  have hpiece : ∀ S : Finset (Option B), S.Nonempty → ∃ G : B × Ico (0 : ℝ) 1 → X,
      IsCollarOn (D S) G ∧ IsTameOn (D S) G ∧ G '' (D S ×ˢ univ) ⊆ W S ∧
      PreservesStructureOn s (D S) G := by
    intro S hS
    obtain ⟨o, ho⟩ := hS
    have hρ : Continuous (milnorFun φ S ∘ Subtype.val : B → ℝ) :=
      (continuous_milnorFun S).comp continuous_subtype_val
    have hN : IsOpen ((U' o ×ˢ (univ : Set (Ico (0 : ℝ) 1))) ∩ h' o ⁻¹' W S) :=
      (hU' o).continuousOn.isOpen_inter_preimage (hU' o).isOpen_prod (isOpen_milnorSet S)
    have hDρ : ∀ y : B, y ∈ D S ↔ 0 < (milnorFun φ S ∘ Subtype.val) y := fun y =>
      milnorFun_pos_iff.symm
    obtain ⟨ν, hνc, hν0, hν1, hνρ, hνsub⟩ := exists_spindle_subset hρ hN fun y hy => by
      have hyD : y ∈ D S := (hDρ y).2 hy
      refine ⟨⟨hDU S o ho hyD, trivial⟩, ?_⟩
      rw [mem_preimage, (hU' o).apply_zero y (hDU S o ho hyD)]
      exact hyD
    have hνD : ∀ y, 0 < ν y ↔ y ∈ D S := fun y => (hνρ y).trans (hDρ y).symm
    refine ⟨h' o ∘ scale ν, (hU' o).scale (hDo S) (hDU S o ho) hνc.continuousOn
      (fun y hy => (hνD y).2 hy) (fun y _ => hν1 y),
      fun b => (tU' o b).comp_scale (hDU S o ho) (fun y _ => hν0 y) fun y _ => hν1 y, ?_,
      fun p hp => sU' o _ ⟨hDU S o ho hp.1, trivial⟩⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (hνsub (scale_mem_spindle ((hνD _).2 hp.1) (hν1 _))).2
  choose G hG tG hGW sG using hpiece
  -- the layers: disjoint unions over the sets `S` with `n + 1` elements
  set L : ℕ → Set B := fun n => ⋃ S : {S : Finset (Option B) // S.card = n + 1}, D S.1
  have hSne : ∀ n (S : {S : Finset (Option B) // S.card = n + 1}), S.1.Nonempty := fun n S =>
    Finset.card_pos.1 (by rw [S.2]; exact Nat.succ_pos n)
  have hlayer : ∀ n, ∃ H' : B × Ico (0 : ℝ) 1 → X, IsCollarOn (L n) H' ∧ IsTameOn (L n) H' ∧
      PreservesStructureOn s (L n) H' := by
    intro n
    obtain ⟨H', hH', tH', aH'⟩ := exists_isCollarOn_iUnion
      (D := fun S : {S : Finset (Option B) // S.card = n + 1} => D S.1)
      (H := fun S => G S.1 (hSne n S)) (W := fun S => W S.1) (fun S => hG S.1 (hSne n S))
      (fun S => tG S.1 (hSne n S)) (fun S => hGW S.1 (hSne n S))
      (fun S T hST => disjoint_milnorSet (fun h => hST (Subtype.ext h)) (S.2.trans T.2.symm))
      (locallyFinite_milnorSet.comp_injective Subtype.val_injective)
    refine ⟨H', hH', tH', fun p hp => ?_⟩
    obtain ⟨S, hS⟩ := mem_iUnion.1 hp.1
    rw [aH' S p ⟨hS, trivial⟩]
    exact sG S.1 (hSne n S) p ⟨hS, trivial⟩
  choose Hl hHl tHl sHl using hlayer
  -- cozero functions of the layers
  set ρl : ℕ → B → ℝ := fun n y =>
    ∑ᶠ S : {S : Finset (Option B) // S.card = n + 1}, milnorFun φ S.1 y
  have hρlc : ∀ n, Continuous (ρl n) := fun n =>
    continuous_finsum (fun S => (continuous_milnorFun _).comp continuous_subtype_val)
      ((locallyFinite_milnorSet.comp_injective Subtype.val_injective).preimage_continuous
        continuous_subtype_val |>.subset fun S y hy =>
          milnorFun_pos_iff.1 (lt_of_le_of_ne (milnorFun_nonneg _ _) (Ne.symm hy)))
  have hρl0 : ∀ n y, 0 ≤ ρl n y := fun n y => finsum_nonneg fun S => milnorFun_nonneg _ _
  have hρlpos : ∀ n y, 0 < ρl n y ↔ y ∈ L n := by
    intro n y
    constructor
    · intro hy
      by_contra hyL
      refine hy.ne' (finsum_eq_zero_of_forall_eq_zero fun S => ?_)
      refine le_antisymm (not_lt.1 fun h => hyL ?_) (milnorFun_nonneg _ _)
      exact mem_iUnion.2 ⟨S, milnorFun_pos_iff.1 h⟩
    · intro hy
      obtain ⟨S₀, hS₀⟩ := mem_iUnion.1 hy
      have : ρl n y = milnorFun φ S₀.1 y := by
        refine finsum_eq_single _ S₀ fun T hT => ?_
        refine le_antisymm (not_lt.1 fun h => ?_) (milnorFun_nonneg _ _)
        exact (disjoint_milnorSet (fun h => hT (Subtype.ext h)) (T.2.trans S₀.2.symm)).le_bot
          ⟨milnorFun_pos_iff.1 h, hS₀⟩
      rw [this]
      exact milnorFun_pos_iff.2 hS₀
  have hLeq : ∀ n, {y | 0 < ρl n y} = L n := fun n => Set.ext (hρlpos n)
  -- one step of the induction: glue the next layer by Lemma V.1.3
  have step : ∀ n ρ H, CollarStep s L n ρ H → ∃ ρ' H', CollarStep s L (n + 1) ρ' H' ∧
      ∀ p : B × Ico (0 : ℝ) 1, 0 < ρ p.1 → p.1 ∉ L (n + 1) → H' p = H p := by
    intro n ρ H hst
    obtain ⟨H', hH', tH', aH', -, sH'⟩ := exists_glue (A := {y | 0 < ρ y}) hst.collar
      (hHl (n + 1)) hst.tame (tHl (n + 1)) hst.cont (hρlc (n + 1)) hst.nonneg (hρl0 (n + 1))
      (fun y => Iff.rfl) (fun y => (hρlpos (n + 1) y).symm)
    have heq : {y | 0 < ρ y + ρl (n + 1) y} = {y | 0 < ρ y} ∪ L (n + 1) := by
      ext y
      simp only [mem_ofPred_eq, mem_union, ← hρlpos]
      constructor
      · intro h
        by_contra h'
        push Not at h'
        linarith
      · rintro (h | h) <;> linarith [hst.nonneg y, hρl0 (n + 1) y]
    refine ⟨fun y => ρ y + ρl (n + 1) y, H', ⟨hst.cont.add (hρlc _),
      fun y => add_nonneg (hst.nonneg y) (hρl0 _ y), fun y => ?_, heq ▸ hH', heq ▸ tH',
      heq ▸ sH' s hst.pres (sHl (n + 1))⟩, fun p hp hpL => aH' p ⟨⟨hp, hpL⟩, trivial⟩⟩
    have h1 := Set.ext_iff.1 heq y
    simp only [mem_ofPred_eq, mem_union] at h1
    rw [h1, hst.pos_iff]
    constructor
    · rintro (⟨k, hk, hy⟩ | hy)
      · exact ⟨k, hk.trans (Nat.le_succ n), hy⟩
      · exact ⟨n + 1, le_rfl, hy⟩
    · rintro ⟨k, hk, hy⟩
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact Or.inl ⟨k, Nat.lt_succ_iff.1 hk, hy⟩
      · exact Or.inr hy
  choose ρs Hs hs hag using step
  have base : CollarStep s L 0 (ρl 0) (Hl 0) :=
    ⟨hρlc 0, hρl0 0, fun y => (hρlpos 0 y).trans
      ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => Nat.le_zero.1 hk ▸ h⟩,
      (hLeq 0).symm ▸ hHl 0, (hLeq 0).symm ▸ tHl 0, (hLeq 0).symm ▸ sHl 0⟩
  let seq : (n : ℕ) → {x : (B → ℝ) × (B × Ico (0 : ℝ) 1 → X) // CollarStep s L n x.1 x.2} :=
    fun n => Nat.rec ⟨(ρl 0, Hl 0), base⟩
      (fun n x => ⟨(ρs n x.1.1 x.1.2 x.2, Hs n x.1.1 x.1.2 x.2), hs _ _ _ _⟩) n
  set Hn : ℕ → B × Ico (0 : ℝ) 1 → X := fun n => (seq n).1.2
  have hst : ∀ n, CollarStep s L n (seq n).1.1 (Hn n) := fun n => (seq n).2
  have hagree : ∀ n (p : B × Ico (0 : ℝ) 1), 0 < (seq n).1.1 p.1 → p.1 ∉ L (n + 1) →
      Hn (n + 1) p = Hn n p := fun n p => hag n _ _ (seq n).2 p
  -- every point lies in some layer, and near each point only finitely many layers occur
  have hcovL : ∀ y : B, ∃ k, y ∈ L k := fun y => by
    have hpos := Finset.card_pos.2 (finsupport_nonempty (φ := φ) (y : X))
    refine ⟨(φ.finsupport (y : X)).card - 1, mem_iUnion.2 ⟨⟨φ.finsupport (y : X), ?_⟩,
      mem_milnorSet_finsupport (y : X)⟩⟩
    omega
  have hloc : ∀ y : B, ∃ N : Set B, IsOpen N ∧ y ∈ N ∧ ∃ m : ℕ,
      ∀ z ∈ N, ∀ k, z ∈ L k → k < m := fun y => by
    obtain ⟨R, hR, hRf⟩ := locallyFinite_milnorSet (φ := φ) (y : X)
    refine ⟨Subtype.val ⁻¹' interior R, isOpen_interior.preimage continuous_subtype_val,
      mem_interior_iff_mem_nhds.2 hR, hRf.toFinset.sup Finset.card, fun z hz k hk => ?_⟩
    obtain ⟨S, hS⟩ := mem_iUnion.1 hk
    have hmem : S.1 ∈ hRf.toFinset := hRf.mem_toFinset.2 ⟨z, hS, interior_subset hz⟩
    have := Finset.le_sup (f := Finset.card) hmem
    rw [S.2] at this
    omega
  choose Nb hNo hyN m hm using hloc
  have hpos : ∀ y, ∀ z ∈ Nb y, ∀ k, m y ≤ k → 0 < (seq k).1.1 z := fun y z hz k hk => by
    obtain ⟨j, hj⟩ := hcovL z
    exact ((hst k).pos_iff z).2 ⟨j, ((hm y z hz j hj).trans_le hk).le, hj⟩
  have hstable : ∀ y, ∀ z ∈ Nb y, ∀ t, ∀ k, m y ≤ k → Hn k (z, t) = Hn (m y) (z, t) := by
    intro y z hz t k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [hagree k (z, t) (hpos y z hz k hk) fun h => ?_, ih]
      have := hm y z hz (k + 1) h
      omega
  set Hf : B × Ico (0 : ℝ) 1 → X := fun p => Hn (m p.1) p
  have hHf : ∀ p : B × Ico (0 : ℝ) 1, ∀ n, m p.1 ≤ n → Hf p = Hn n p := fun p n hn =>
    (hstable p.1 p.1 (hyN p.1) p.2 n hn).symm
  have hHfN : ∀ y, ∀ p : B × Ico (0 : ℝ) 1, p.1 ∈ Nb y → Hf p = Hn (m y) p := fun y p hp => by
    rw [hHf p (max (m y) (m p.1)) (le_max_right _ _)]
    exact hstable y p.1 hp p.2 _ (le_max_left _ _)
  have hNsub : ∀ y, Nb y ×ˢ (univ : Set (Ico (0 : ℝ) 1)) ⊆
      {z | 0 < (seq (m y)).1.1 z} ×ˢ univ := fun y p hp =>
    ⟨hpos y p.1 hp.1 (m y) le_rfl, trivial⟩
  refine ⟨Hf, ⟨⟨isOpen_univ.prod isOpen_univ, fun p _ => ?_, fun p _ q _ hpq => ?_,
    fun V _ hVo => ?_⟩, isOpen_univ, fun a _ => ?_⟩, fun p _ => ?_⟩
  · have hmem : Nb p.1 ×ˢ (univ : Set (Ico (0 : ℝ) 1)) ∈ 𝓝 p :=
      ((hNo p.1).prod isOpen_univ).mem_nhds ⟨hyN p.1, trivial⟩
    have hc := (hst (m p.1)).collar.continuousOn.continuousAt
      ((hst (m p.1)).collar.isOpen_prod.mem_nhds (hNsub p.1 ⟨hyN p.1, trivial⟩))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hmem] with q hq
    exact (hHfN p.1 q hq.1).symm
  · set n := max (m p.1) (m q.1)
    rw [hHf p n (le_max_left _ _), hHf q n (le_max_right _ _)] at hpq
    exact (hst n).collar.injOn ⟨hpos p.1 p.1 (hyN p.1) n (le_max_left _ _), trivial⟩
      ⟨hpos q.1 q.1 (hyN q.1) n (le_max_right _ _), trivial⟩ hpq
  · have hV : Hf '' V = ⋃ y, Hn (m y) '' (V ∩ Nb y ×ˢ univ) := by
      ext x
      simp only [mem_image, mem_iUnion]
      constructor
      · rintro ⟨p, hpV, rfl⟩
        exact ⟨p.1, p, ⟨hpV, hyN p.1, trivial⟩, (hHfN p.1 p (hyN p.1)).symm⟩
      · rintro ⟨y, p, ⟨hpV, hp, -⟩, rfl⟩
        exact ⟨p, hpV, hHfN y p hp⟩
    rw [hV]
    exact isOpen_iUnion fun y => (hst (m y)).collar.isOpen_image _
      (inter_subset_right.trans (hNsub y)) (hVo.inter ((hNo y).prod isOpen_univ))
  · exact (hst (m a)).collar.apply_zero a (hpos a a (hyN a) (m a) le_rfl)
  · exact (hst (m p.1)).pres p ⟨hpos p.1 p.1 (hyN p.1) _ le_rfl, trivial⟩

/-- **The collaring theorem for TauCeti collars** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem V.1.4, p. 228). Let `X` be a paracompact Hausdorff space with a
structure `s : X → S`, and `B ⊆ X` closed. If every point of `B` has an open neighbourhood `U` in
`B` with a collar `c : U × [0, 1) → X` preserving the structure, then `B` has a collar
`c : B × [0, 1) → X` preserving the structure. -/
theorem exists_isCollar_of_locally [T2Space X] [ParacompactSpace X] (hB : IsClosed B)
    {S : Type*} (s : X → S)
    (hloc : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ c : U × Ico (0 : ℝ) 1 → X,
      TauCeti.IsCollar (fun u : U => ((u : B) : X)) c ∧ ∀ p, s (c p) = s ((p.1 : B) : X)) :
    ∃ c : B × Ico (0 : ℝ) 1 → X, TauCeti.IsCollar (Subtype.val : B → X) c ∧
      ∀ p, s (c p) = s (p.1 : X) := by
  obtain ⟨H, hH, hs⟩ := exists_isCollarOn_univ hB s fun b => by
    obtain ⟨U, hU, hbU, c, hc, hcs⟩ := hloc b
    refine ⟨U, hbU, extendCollar U c, isCollarOn_extendCollar hU hc, fun p hp => ?_⟩
    rw [show extendCollar U c p = c (⟨p.1, hp.1⟩, p.2) from extendCollar_apply c (⟨p.1, hp.1⟩, p.2)]
    exact hcs _
  exact ⟨H, hH.isCollar_univ, fun p => hs p ⟨trivial, trivial⟩⟩

/-- **Local collars from open embeddings.** Let `k : Y × [0, 1) → X` be an open embedding whose
zero level lies in `B` and which meets `B` only in its zero level. Then the points `k(y, 0)` form
an open set `U` of `B` with a collar `K` such that each `K(b, t)` is `k(y, t)` for the `y` with
`k(y, 0) = b`. -/
theorem exists_isCollarOn_of_isOpenEmbedding {Y : Type*} [TopologicalSpace Y]
    {k : Y × Ico (0 : ℝ) 1 → X} (hk : IsOpenEmbedding k) (hkB : ∀ y, k (y, zeroJ) ∈ B)
    (hBk : ∀ p, k p ∈ B → p.2 = zeroJ) :
    ∃ U : Set B, (∀ y, (⟨k (y, zeroJ), hkB y⟩ : B) ∈ U) ∧ ∃ K : B × Ico (0 : ℝ) 1 → X,
      IsCollarOn U K ∧ ∀ p ∈ U ×ˢ (univ : Set (Ico (0 : ℝ) 1)), ∃ y,
        K p = k (y, p.2) ∧ (p.1 : X) = k (y, zeroJ) := by
  set U : Set B := Subtype.val ⁻¹' range k
  have hU : IsOpen U := hk.isOpen_range.preimage continuous_subtype_val
  set E := hk.isEmbedding.toHomeomorph
  set σ : U → Y := fun u => (E.symm ⟨((u : B) : X), u.2⟩).1
  have hσ : ∀ u : U, k (σ u, zeroJ) = ((u : B) : X) := fun u => by
    have h1 : k (E.symm ⟨((u : B) : X), u.2⟩) = ((u : B) : X) :=
      congrArg Subtype.val (E.apply_symm_apply ⟨((u : B) : X), u.2⟩)
    have h2 : (E.symm ⟨((u : B) : X), u.2⟩).2 = zeroJ := hBk _ (by rw [h1]; exact (u : B).2)
    calc k (σ u, zeroJ) = k (E.symm ⟨((u : B) : X), u.2⟩) := by rw [← h2]
      _ = _ := h1
  have hσinv : ∀ y, σ ⟨⟨k (y, zeroJ), hkB y⟩, ⟨(y, zeroJ), rfl⟩⟩ = y := fun y => by
    change (E.symm ⟨k (y, zeroJ), _⟩).1 = y
    rw [show (⟨k (y, zeroJ), _⟩ : range k) = E (y, zeroJ) from rfl, E.symm_apply_apply]
  have hσc : Continuous σ := continuous_fst.comp (E.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  set F : U ≃ₜ Y :=
    { toFun := σ
      invFun := fun y => ⟨⟨k (y, zeroJ), hkB y⟩, ⟨(y, zeroJ), rfl⟩⟩
      left_inv := fun u => Subtype.ext (Subtype.ext (hσ u))
      right_inv := hσinv
      continuous_toFun := hσc
      continuous_invFun := ((hk.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
        _).subtype_mk _ }
  set c : U × Ico (0 : ℝ) 1 → X := fun p => k (σ p.1, p.2)
  have hc : TauCeti.IsCollar (fun u : U => ((u : B) : X)) c :=
    ⟨hk.comp (F.prodCongr (Homeomorph.refl _)).isOpenEmbedding, fun u => hσ u⟩
  refine ⟨U, fun y => ⟨(y, zeroJ), rfl⟩, extendCollar U c, isCollarOn_extendCollar hU hc,
    fun p hp => ⟨σ ⟨p.1, hp.1⟩, ?_, (hσ ⟨p.1, hp.1⟩).symm⟩⟩
  exact extendCollar_apply c (⟨p.1, hp.1⟩, p.2)

end Collaring

end TopComb
