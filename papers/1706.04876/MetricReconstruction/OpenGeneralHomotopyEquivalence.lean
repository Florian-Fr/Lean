module

public import MetricReconstruction.OpenHomotopyEquivalence
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.AlgebraicTopology.Homotopy.Whitehead

@[expose] public section

/-!
# Open barycentric comparison on metric spaces

A metric space has an open basis made of countably many disjoint families.
Finite unions of basis elements are grouped by the families they use and by
their cardinality. If a union uses at most `k` families and `m` basis
elements, a finite intersection in that group is already tested by at most
`(m + 1)^k` of its members. This permits summable mass deficits in the
good-cover construction.
-/

noncomputable section

open AbstractSimplicialComplex Metric Real Set TopComb TopologicalSpace TauCeti
open scoped Classical ContinuousMap Topology

namespace MetricReconstruction

universe u

private theorem exists_small_hitting_subfamily {ι L : Type u} (A : ι → Finset L)
    (k m : ℕ) (τ : Finset ι) (hA : ∀ i ∈ τ, (A i).card ≤ m) :
    ∃ T ⊆ τ, T.card ≤ (m + 1) ^ k ∧
      ∀ B : Finset L, B.card ≤ k →
        (∀ i ∈ T, ∃ a ∈ A i, a ∈ B) → ∀ i ∈ τ, ∃ a ∈ A i, a ∈ B := by
  induction k generalizing τ with
  | zero =>
      by_cases hτ : τ.Nonempty
      · obtain ⟨i, hi⟩ := hτ
        refine ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simp, fun B hB hhit j hj => ?_⟩
        obtain ⟨b, _, hb⟩ := hhit i (Finset.mem_singleton_self i)
        have hB0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hB)
        simp [hB0] at hb
      · exact ⟨τ, subset_rfl, by simp [Finset.not_nonempty_iff_eq_empty.mp hτ],
          fun _ _ h => h⟩
  | succ k ih =>
      by_cases hτ : τ.Nonempty
      · obtain ⟨i, hi⟩ := hτ
        let τ' (a : A i) := τ.filter (fun j => (a : L) ∉ A j)
        choose T hsub hcard hhit using fun a : A i =>
          ih (τ' a) (fun j hj => hA j (Finset.mem_filter.mp hj).1)
        let S := insert i ((A i).attach.biUnion T)
        have hS : S ⊆ τ := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hi
          · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.mp hj
            exact (Finset.mem_filter.mp (hsub a ha)).1
        refine ⟨S, hS, ?_, ?_⟩
        · have hcard' := Finset.card_biUnion_le_card_mul (A i).attach T ((m + 1) ^ k)
            (fun a _ => hcard a)
          rw [Finset.card_attach] at hcard'
          have hbound : 1 ≤ (m + 1) ^ k := Nat.one_le_pow _ _ (by omega)
          calc
            S.card ≤ ((A i).attach.biUnion T).card + 1 := Finset.card_insert_le _ _
            _ ≤ m * (m + 1) ^ k + 1 :=
              Nat.add_le_add_right (hcard'.trans (Nat.mul_le_mul_right _ (hA i hi))) 1
            _ ≤ (m + 1) ^ (k + 1) := by
              rw [pow_succ', Nat.add_mul, one_mul]
              exact Nat.add_le_add_left hbound _
        · intro B hB hSB j hj
          obtain ⟨a, ha, haB⟩ := hSB i (Finset.mem_insert_self _ _)
          by_cases haj : a ∈ A j
          · exact ⟨a, haj, haB⟩
          have hB' : (B.erase a).card ≤ k := by
            rw [Finset.card_erase_of_mem haB]
            omega
          have hTB (p : ι) (hp : p ∈ T ⟨a, ha⟩) : ∃ b ∈ A p, b ∈ B.erase a := by
            have hpS : p ∈ S := Finset.mem_insert_of_mem
              (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, by simp, hp⟩)
            obtain ⟨b, hb, hbB⟩ := hSB p hpS
            have haP := (Finset.mem_filter.mp (hsub ⟨a, ha⟩ hp)).2
            exact ⟨b, hb, Finset.mem_erase.mpr ⟨fun e => haP (e ▸ hb), hbB⟩⟩
          obtain ⟨b, hb, hbB⟩ := hhit ⟨a, ha⟩ (B.erase a) hB' hTB
            j (Finset.mem_filter.mpr ⟨hj, haj⟩)
          exact ⟨b, hb, Finset.mem_of_mem_erase hbB⟩
      · exact ⟨τ, subset_rfl, by simp [Finset.not_nonempty_iff_eq_empty.mp hτ],
          fun _ _ h => h⟩

variable {X : Type u} [MetricSpace X]

/-- A metric space has a basis given by countably many pairwise disjoint families of open sets.
The families use a well-order of a fixed-radius ball cover and small balls around first-member
points. -/
theorem exists_disjoint_open_basis_families (X : Type u) [MetricSpace X] :
    ∃ U : (ℕ × ℕ) → X → Set X,
      (∀ n a, IsOpen (U n a)) ∧
      (∀ n, Pairwise fun a b => Disjoint (U n a) (U n b)) ∧
      ∀ O : Set X, IsOpen O → ∀ x ∈ O, ∃ n a, x ∈ U n a ∧ U n a ⊆ O := by
  let s (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  let B (m : ℕ) (a : X) := ball a (s m)
  let First (m : ℕ) (a : X) : Set X :=
    {x | x ∈ B m a ∧ ∀ b, WellOrderingRel b a → x ∉ B m b}
  let C (m n : ℕ) (a : X) : Set X :=
    {x | x ∈ First m a ∧ ball x (s n) ⊆ B m a}
  let U (c : ℕ × ℕ) (a : X) : Set X := ⋃ x ∈ C c.1 c.2 a, ball x (s c.2 / 3)
  have hsub (m n : ℕ) (a : X) : U (m, n) a ⊆ B m a := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact hy.2 (ball_subset_ball (by linarith [hs n]) hxy)
  refine ⟨U, fun c a => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball,
    fun c a b hab => ?_, fun O hO x hx => ?_⟩
  · have helper (a b : X) (hab : WellOrderingRel a b) : Disjoint (U c a) (U c b) := by
      refine disjoint_left.mpr fun x hxa hxb => ?_
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxa
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxb
      have hqp : q ∈ ball p (s c.2) := by
        rw [mem_ball]
        linarith [dist_triangle q x p, mem_ball.mp hxp, mem_ball.mp hxq, dist_comm q x, hs c.2]
      exact hq.1.2 a hab (hp.2 hqp)
    rcases trichotomous_of WellOrderingRel a b with h | h | h
    · exact helper a b h
    · exact (hab h).elim
    · exact (helper b a h).symm
  · obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO x hx
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    obtain ⟨a, ha, hamin⟩ := WellOrderingRel.isWellOrder.wf.has_min {a | x ∈ B m a}
      ⟨x, mem_ball_self (hs m)⟩
    have hxa : dist x a < s m := mem_ball.mp ha
    have hmargin : 0 < s m - dist x a := sub_pos.mpr hxa
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hmargin (show (1 / 2 : ℝ) < 1 by norm_num)
    have hxC : x ∈ C m n a := by
      refine ⟨⟨ha, fun b h hb => hamin b hb h⟩, fun y hy => ?_⟩
      exact mem_ball.mpr (by linarith [dist_triangle y x a, mem_ball.mp hy])
    refine ⟨(m, n), a, mem_iUnion₂.mpr ⟨x, hxC, mem_ball_self (by positivity [hs n])⟩,
      (hsub m n a).trans (fun y hy => hεO ?_)⟩
    exact mem_ball.mpr (by linarith [dist_triangle y a x, mem_ball.mp hy, dist_comm a x])

section

abbrev Color := ℕ × ℕ

private def groupBudget (g : Finset Color × ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ Encodable.encode g / 2

private theorem sum_groupBudget_le_one (G : Finset (Finset Color × ℕ)) :
    ∑ g ∈ G, groupBudget g ≤ 1 := by
  let f (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ n / 2
  have hf : Summable f := summable_geometric_two.div_const 2
  have htotal : ∑' n, f n = 1 := by
    simp only [f, tsum_div_const, tsum_geometric_two]
    norm_num
  have h := hf.sum_le_tsum (G.image Encodable.encode) (by intro n hn; dsimp [f]; positivity)
  rw [Finset.sum_image (fun _ _ _ _ h => Encodable.encode_injective h), htotal] at h
  exact h

omit [MetricSpace X] in
private theorem budgeted_subfamilies_of_disjoint_colors {ι : Type u}
    (U : Color → X → Set X)
    (hdisjoint : ∀ c, Pairwise fun a b => Disjoint (U c a) (U c b))
    (A : ι → Finset (Color × X)) (τ : Finset ι) (hτ : τ.Nonempty) :
    ∃ T ⊆ τ, T.Nonempty ∧
      (⋂ i ∈ T, ⋃ a ∈ A i, U a.1 a.2) ⊆ (⋂ i ∈ τ, ⋃ a ∈ A i, U a.1 a.2) ∧
      (∑ i ∈ T, groupBudget ((A i).image Prod.fst, (A i).card) /
        ((A i).card + 1) ^ ((A i).image Prod.fst).card) ≤ 1 := by
  let lab (i : ι) : Finset Color × ℕ := ((A i).image Prod.fst, (A i).card)
  let G := τ.image lab
  let F (g : G) := τ.filter (fun i => lab i = g)
  let V (i : ι) := ⋃ a ∈ A i, U a.1 a.2
  have hG (g : G) : (F g).Nonempty := by
    obtain ⟨i, hi, hg⟩ := Finset.mem_image.mp g.2
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hg⟩⟩
  have hlab (g : G) (i : ι) (hi : i ∈ F g) : lab i = g :=
    (Finset.mem_filter.mp hi).2
  have hcard (g : G) (i : ι) (hi : i ∈ F g) : (A i).card = (g : Finset Color × ℕ).2 :=
    congrArg Prod.snd (hlab g i hi)
  have hcolor (g : G) (i : ι) (hi : i ∈ F g) :
      (A i).image Prod.fst = (g : Finset Color × ℕ).1 :=
    congrArg Prod.fst (hlab g i hi)
  have hcompress (g : G) :
      ∃ T ⊆ F g, T.Nonempty ∧
        (⋂ i ∈ T, V i) ⊆ (⋂ i ∈ F g, V i) ∧
        (∑ i ∈ T, groupBudget (lab i) / ((A i).card + 1) ^ ((A i).image Prod.fst).card) ≤
          groupBudget g := by
    let k := (g : Finset Color × ℕ).1.card
    let m := (g : Finset Color × ℕ).2
    obtain ⟨T, hT, hTc, hhit⟩ := exists_small_hitting_subfamily A k m (F g)
      (fun i hi => (hcard g i hi).le)
    have hTne : T.Nonempty := by
      by_contra hn
      have hT0 := Finset.not_nonempty_iff_eq_empty.mp hn
      obtain ⟨i, hi⟩ := hG g
      obtain ⟨j, hj, hj0⟩ := hhit ∅ (by simp) (by simp [hT0]) i hi
      exact Finset.notMem_empty j hj0
    refine ⟨T, hT, hTne, ?_, ?_⟩
    · intro x hx
      let B := ((F g).biUnion A).filter (fun a => x ∈ U a.1 a.2)
      have hB (a : Color × X) (ha : a ∈ B) : a.1 ∈ (g : Finset Color × ℕ).1 := by
        obtain ⟨i, hi, hai⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
        rw [← hcolor g i hi]
        exact Finset.mem_image_of_mem _ hai
      have hBinj : Set.InjOn Prod.fst (↑B : Set (Color × X)) := by
        rintro ⟨c, a⟩ ha ⟨d, b⟩ hb hcd
        change c = d at hcd
        subst d
        by_contra hab
        have hab' : a ≠ b := fun h => hab (congrArg (Prod.mk c) h)
        exact disjoint_left.mp (hdisjoint c hab') (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp hb).2
      have hBk : B.card ≤ k := by
        rw [← Finset.card_image_of_injOn hBinj]
        exact Finset.card_le_card (fun c hc => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
          exact hB a ha)
      have hBT (i : ι) (hi : i ∈ T) : ∃ a ∈ A i, a ∈ B := by
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (mem_iInter₂.mp hx i hi)
        refine ⟨a, ha, Finset.mem_filter.mpr ⟨?_, hxa⟩⟩
        exact Finset.mem_biUnion.mpr ⟨i, hT hi, ha⟩
      refine mem_iInter₂.mpr fun i hi => ?_
      obtain ⟨a, ha, hBa⟩ := hhit B hBk hBT i hi
      exact mem_iUnion₂.mpr ⟨a, ha, (Finset.mem_filter.mp hBa).2⟩
    · have hg0 : 0 ≤ groupBudget (g : Finset Color × ℕ) := by dsimp [groupBudget]; positivity
      have hc : (T.card : ℝ) ≤ (m + 1 : ℝ) ^ k := by exact_mod_cast hTc
      calc
        (∑ i ∈ T, groupBudget (lab i) / ((A i).card + 1) ^ ((A i).image Prod.fst).card) =
            ∑ _i ∈ T, groupBudget g / (m + 1) ^ k :=
          Finset.sum_congr rfl fun i hi => by
            rw [hlab g i (hT hi), hcard g i (hT hi), hcolor g i (hT hi)]
        _ = (T.card : ℝ) * groupBudget g / (m + 1) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
        _ ≤ groupBudget g := (div_le_iff₀ (by positivity)).mpr (by
          rw [mul_comm (groupBudget (g : Finset Color × ℕ))]
          exact mul_le_mul_of_nonneg_right hc hg0)
  choose T hT hTne hhit hbudget using hcompress
  let S := G.attach.biUnion T
  have hTlab (g : G) (i : ι) (hi : i ∈ T g) := hlab g i (hT g hi)
  have hd : (↑G.attach : Set G).PairwiseDisjoint T := by
    intro a ha b hb hab
    exact Finset.disjoint_left.mpr fun i hi hj =>
      hab (Subtype.ext ((hTlab a i hi).symm.trans (hTlab b i hj)))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hT g hg)).1
  · obtain ⟨i, hi⟩ := hτ
    let g : G := ⟨lab i, Finset.mem_image_of_mem _ hi⟩
    obtain ⟨j, hj⟩ := hTne g
    exact ⟨j, Finset.mem_biUnion.mpr ⟨g, by simp, hj⟩⟩
  · intro x hx
    refine mem_iInter₂.mpr fun i hi => ?_
    let g : G := ⟨lab i, Finset.mem_image_of_mem _ hi⟩
    have hTg : x ∈ ⋂ j ∈ T g, V j := mem_iInter₂.mpr fun j hj =>
      mem_iInter₂.mp hx j (Finset.mem_biUnion.mpr ⟨g, by simp, hj⟩)
    exact mem_iInter₂.mp (hhit g hTg) i (Finset.mem_filter.mpr ⟨hi, rfl⟩)
  · dsimp only [S]
    rw [Finset.sum_biUnion hd]
    change (∑ g ∈ G.attach, ∑ i ∈ T g,
      groupBudget (lab i) / ((A i).card + 1) ^ ((A i).image Prod.fst).card) ≤ 1
    exact (Finset.sum_le_sum fun g _ => hbudget g).trans
      ((Finset.sum_attach G groupBudget).le.trans (sum_groupBudget_le_one G))

end

/-- Every open face enlargement condition gives a good cover of the metric thickening.
A bounded number of disjoint basis families gives a finite subfamily witnessing an
intersection, with a bound depending on the number of pieces used. -/
theorem exists_goodCover_thickening_of_open_face_enlargements
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    ∃ (ι : Type u) (W : ι → Set (ComplexThickening K)),
      (∀ i, IsOpen (W i)) ∧ (∀ i, (W i).Nonempty) ∧ (⋃ i, W i = univ) ∧
        ∀ τ : Finset ι, τ.Nonempty → (⋂ i ∈ τ, W i).Nonempty →
          ContractibleSpace ↥(⋂ i ∈ τ, W i) := by
  obtain ⟨U, hUo, hUd, hUbase⟩ := exists_disjoint_open_basis_families X
  let V (A : Finset (Color × X)) : Set X := ⋃ a ∈ A, U a.1 a.2
  let ι := {A : Finset (Color × X) // (V A).Nonempty ∧
    ∀ σ : Finset X, σ.Nonempty → (↑σ : Set X) ⊆ V A → σ ∈ K}
  let ℓ (i : ι) :=
    1 - groupBudget ((i.1.image Prod.fst), i.1.card) / (i.1.card + 1) ^ (i.1.image Prod.fst).card
  have hcover (σ : Finset X) (hσ : σ ∈ K) : ∃ i : ι, (↑σ : Set X) ⊆ V i.1 := by
    obtain ⟨O, hO, hσO, hface⟩ := hopen σ hσ
    have hchoose (x : σ) : ∃ a : Color × X, (x : X) ∈ U a.1 a.2 ∧ U a.1 a.2 ⊆ O := by
      obtain ⟨n, a, hx, ha⟩ := hUbase O hO x (hσO x.2)
      exact ⟨⟨n, a⟩, hx, ha⟩
    choose a ha hsub using hchoose
    let A := σ.attach.image a
    have hσA : (↑σ : Set X) ⊆ V A := fun x hx =>
      mem_iUnion₂.mpr
        ⟨a ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, by simp, rfl⟩, ha _⟩
    have hAO : V A ⊆ O := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hb
      exact hsub z hxb
    have hne := (K.isRelLowerSet_faces hσ).1.to_set.mono hσA
    exact ⟨⟨A, hne, fun T hT hTA => hface T hT (hTA.trans hAO)⟩, hσA⟩
  refine ⟨ι, ?_⟩
  refine exists_goodCover_thickening_of_budgeted_subfamilies K hD hdiam (fun i : ι => V i.1)
    (fun i => isOpen_iUnion fun a => isOpen_iUnion fun _ => hUo a.1 a.2)
    (fun i => i.2.1) (fun i => i.2.2) hcover ℓ (fun i => ?_) (fun τ hτ => ?_)
  · exact sub_lt_self _ (by dsimp [groupBudget]; positivity)
  · simpa only [ℓ, sub_sub_cancel] using
      budgeted_subfamilies_of_disjoint_colors U hUd (fun i : ι => i.1) τ hτ

/-- The metric thickening has CW type when every face has an open enlargement at the same
scale and the face diameters have a uniform bound. -/
theorem cwType_thickening_of_open_face_enlargements
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    CWType (ComplexThickening K) := by
  obtain ⟨ι, W, hWo, hWne, hWcov, hWgood⟩ :=
    exists_goodCover_thickening_of_open_face_enlargements K hD hdiam hopen
  exact cwType_thickening_of_goodCover W hWo hWne hWcov hWgood

/-- The canonical barycentric map is a homotopy equivalence when each face has an open
enlargement at the same scale and the face diameters have a uniform bound. -/
theorem toThickening_homotopyEquiv_of_open_face_enlargements
    (K : AbstractSimplicialComplex X) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ σ : Finset X, σ ∈ K → ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ D)
    (hopen : ∀ σ : Finset X, σ ∈ K → ∃ U : Set X, IsOpen U ∧ (↑σ : Set X) ⊆ U ∧
      ∀ τ : Finset X, τ.Nonempty → (↑τ : Set X) ⊆ U → τ ∈ K) :
    ∃ e : K.Realization ≃ₕ ComplexThickening K,
      e.toFun = ComplexThickening.toThickening K := by
  let := cwType_realization K
  let := cwType_thickening_of_open_face_enlargements K hD hdiam hopen
  have h := toThickening_isWeakHomotopyEquivalence_of_open_face_cover K hD hdiam hopen
  exact ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

/-- At every positive open Rips scale on a metric space, the canonical barycentric map from the
weak realization to the metric thickening is a homotopy equivalence. -/
theorem toThickening_openRips_homotopyEquiv {r : ℝ} (hr : 0 < r) :
    ∃ e : (vietorisRipsLtComplex X hr).Realization ≃ₕ
      ComplexThickening (vietorisRipsLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (vietorisRipsLtComplex X hr) :=
  toThickening_homotopyEquiv_of_open_face_enlargements _ hr.le
    (fun _ hσ => dist_le_of_mem_vietorisRipsLt hσ) (open_face_cover_vietorisRipsLt hr)

/-- At every positive open Čech scale on a metric space, the canonical barycentric map from the
weak realization to the metric thickening is a homotopy equivalence. -/
theorem toThickening_openCech_homotopyEquiv {r : ℝ} (hr : 0 < r) :
    ∃ e : (cechLtComplex X hr).Realization ≃ₕ ComplexThickening (cechLtComplex X hr),
      e.toFun = ComplexThickening.toThickening (cechLtComplex X hr) :=
  toThickening_homotopyEquiv_of_open_face_enlargements _ (show 0 ≤ 2 * r by positivity)
    (fun _ hσ => dist_le_of_mem_cechLt hσ) (open_face_cover_cechLt hr)

end MetricReconstruction
